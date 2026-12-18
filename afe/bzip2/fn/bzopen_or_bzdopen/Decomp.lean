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
# Decompiled `LowIR` + Translation Certificate for `bzopen_or_bzdopen` (`.text.bzopen_or_bzdopen`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Bzip2ProofLib.Decomp.bzopen_or_bzdopen

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift Bzip2ProofLib.Atoms.Bzlib

-- SymId 0: BZ2_bzReadOpen (6 args -> 1 rets)
-- SymId 1: BZ2_bzWriteOpen (5 args -> 1 rets)
-- SymId 2: __ctype_b_loc (0 args -> 1 rets)
-- SymId 3: fclose (1 args -> 1 rets)
-- SymId 4: fdopen (2 args -> 1 rets)
-- SymId 5: fopen (2 args -> 1 rets)
-- SymId 6: strlen (1 args -> 1 rets)
-- SymId 7: stdout (0 args -> 0 rets)
-- SymId 8: stdin (0 args -> 0 rets)

private def bzopen_or_bzdopen_blkBytes_0 : List (BitVec 8) :=
  [0xfd#8, 0x7b#8, 0xba#8, 0xa9#8, 0xfc#8, 0x0b#8, 0x00#8, 0xf9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0xfa#8, 0x67#8, 0x02#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x03#8, 0xa9#8, 0xf6#8, 0x57#8, 0x04#8, 0xa9#8, 0xf4#8, 0x4f#8, 0x05#8, 0xa9#8, 0xff#8, 0x07#8, 0x40#8, 0xd1#8, 0xff#8, 0x83#8, 0x0e#8, 0xd1#8, 0xff#8, 0x23#8, 0x00#8, 0x79#8, 0xff#8, 0x07#8, 0x00#8, 0xf9#8, 0x62#8, 0x0c#8, 0x00#8, 0xb4#8]

@[expose] def bzopen_or_bzdopen_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex (.sp) 0xffffffffffffffa0#64) },
      { inst := .str .X64 (.gpr 28#5) (.Offset (.sp) 0x10#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 29#5) (.sp) 0#12 false },
      { inst := .stp .W64 (.gpr 26#5) (.gpr 25#5) (.Offset (.sp) 0x20#64) },
      { inst := .stp .W64 (.gpr 24#5) (.gpr 23#5) (.Offset (.sp) 0x30#64) },
      { inst := .stp .W64 (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0x40#64) },
      { inst := .stp .W64 (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x50#64) },
      { inst := .addSubImm .W64 .SUB (.sp) (.sp) 1#12 true },
      { inst := .addSubImm .W64 .SUB (.sp) (.sp) 928#12 false },
      { inst := .str .H16 (.xzr) (.Offset (.sp) 0x10#64) },
      { inst := .str .X64 (.xzr) (.Offset (.sp) 0x8#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 2#5) 0x18c#64 } }

private def bzopen_or_bzdopen_blkBytes_1 : List (BitVec 8) :=
  [0xf6#8, 0x03#8, 0x03#8, 0x2a#8, 0xf7#8, 0x03#8, 0x02#8, 0xaa#8, 0xf5#8, 0x03#8, 0x01#8, 0x2a#8, 0xf4#8, 0x03#8, 0x00#8, 0xaa#8, 0xf9#8, 0x03#8, 0x1f#8, 0x2a#8, 0xf3#8, 0x03#8, 0x1f#8, 0x2a#8, 0x38#8, 0x01#8, 0x80#8, 0x52#8, 0x03#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def bzopen_or_bzdopen_blk_1 : FnMachBlock :=
  { startOff := 48,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 22#5) (.xzr) (.gpr 3#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 23#5) (.xzr) (.gpr 2#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 21#5) (.xzr) (.gpr 1#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 20#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 25#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 19#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 24#5) 0x9#16 0 }
    ],
    term := some { inst := .b 0xc#64 } }

private def bzopen_or_bzdopen_blkBytes_2 : List (BitVec 8) :=
  [0x33#8, 0x00#8, 0x80#8, 0x52#8, 0xf7#8, 0x06#8, 0x00#8, 0x91#8]

@[expose] def bzopen_or_bzdopen_blk_2 : FnMachBlock :=
  { startOff := 80,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 19#5) 0x1#16 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 23#5) (.gpr 23#5) 1#12 false }
    ],
    term := none }

private def bzopen_or_bzdopen_blkBytes_3 : List (BitVec 8) :=
  [0xfa#8, 0x02#8, 0x40#8, 0x39#8, 0x5f#8, 0xcb#8, 0x01#8, 0x71#8, 0x0d#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def bzopen_or_bzdopen_blk_3 : FnMachBlock :=
  { startOff := 88,
    insts := [
      { inst := .ldr .W32 .B8 false (.gpr 26#5) (.Offset (.gpr 23#5) 0x0#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 26#5) 114#12 false }
    ],
    term := some { inst := .bCond .LE 0x20#64 } }

private def bzopen_or_bzdopen_blkBytes_4 : List (BitVec 8) :=
  [0x5f#8, 0xcf#8, 0x01#8, 0x71#8, 0x40#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def bzopen_or_bzdopen_blk_4 : FnMachBlock :=
  { startOff := 100,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 26#5) 115#12 false }
    ],
    term := some { inst := .bCond .EQ 0xffffffffffffffe8#64 } }

private def bzopen_or_bzdopen_blkBytes_5 : List (BitVec 8) :=
  [0x5f#8, 0xdf#8, 0x01#8, 0x71#8, 0x21#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def bzopen_or_bzdopen_blk_5 : FnMachBlock :=
  { startOff := 108,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 26#5) 119#12 false }
    ],
    term := some { inst := .bCond .NE 0x24#64 } }

private def bzopen_or_bzdopen_blkBytes_6 : List (BitVec 8) :=
  [0x39#8, 0x00#8, 0x80#8, 0x52#8, 0xf7#8, 0x06#8, 0x00#8, 0x91#8, 0xf7#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def bzopen_or_bzdopen_blk_6 : FnMachBlock :=
  { startOff := 116,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 25#5) 0x1#16 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 23#5) (.gpr 23#5) 1#12 false }
    ],
    term := some { inst := .b 0xffffffffffffffdc#64 } }

private def bzopen_or_bzdopen_blkBytes_7 : List (BitVec 8) :=
  [0x81#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def bzopen_or_bzdopen_blk_7 : FnMachBlock :=
  { startOff := 128,
    insts := [
    ],
    term := some { inst := .bCond .NE 0x10#64 } }

private def bzopen_or_bzdopen_blkBytes_8 : List (BitVec 8) :=
  [0xf9#8, 0x03#8, 0x1f#8, 0x2a#8, 0xf7#8, 0x06#8, 0x00#8, 0x91#8, 0xf3#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def bzopen_or_bzdopen_blk_8 : FnMachBlock :=
  { startOff := 132,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 25#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 23#5) (.gpr 23#5) 1#12 false }
    ],
    term := some { inst := .b 0xffffffffffffffcc#64 } }

private def bzopen_or_bzdopen_blkBytes_9 : List (BitVec 8) :=
  [0x3a#8, 0x01#8, 0x00#8, 0x34#8]

@[expose] def bzopen_or_bzdopen_blk_9 : FnMachBlock :=
  { startOff := 144,
    insts := [
    ],
    term := some { inst := .cbz .W32 false (.gpr 26#5) 0x24#64 } }

private def bzopen_or_bzdopen_blkBytes_10 : List (BitVec 8) :=
  [0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x09#8, 0x00#8, 0x40#8, 0xf9#8, 0x48#8, 0xc3#8, 0x00#8, 0x51#8, 0xf7#8, 0x06#8, 0x00#8, 0x91#8, 0x29#8, 0x59#8, 0x7a#8, 0x78#8, 0x3f#8, 0x01#8, 0x15#8, 0x72#8, 0x18#8, 0x03#8, 0x88#8, 0x1a#8, 0xea#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def bzopen_or_bzdopen_blk_10 : FnMachBlock :=
  { startOff := 148,
    insts := [
      { inst := .bl 0x0#64, reloc := .call26 2 (.sym "__ctype_b_loc" false) 0 1 },
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .addSubImm .W32 .SUB (.gpr 8#5) (.gpr 26#5) 48#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 23#5) (.gpr 23#5) 1#12 false },
      { inst := .ldr .W32 .H16 false (.gpr 9#5) (.RegOffset (.gpr 9#5) (.gpr 26#5) .UXTW 1) },
      { inst := .logicalImm .W32 .ANDS (.xzr) (.gpr 9#5) 0x80000000800#64 },
      { inst := .condSelect .W32 .CSEL (.gpr 24#5) (.gpr 24#5) (.gpr 8#5) .EQ }
    ],
    term := some { inst := .b 0xffffffffffffffa8#64 } }

private def bzopen_or_bzdopen_blkBytes_11 : List (BitVec 8) :=
  [0xe0#8, 0x23#8, 0x00#8, 0x91#8, 0xf7#8, 0x23#8, 0x00#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x3f#8, 0x03#8, 0x00#8, 0x71#8, 0xe8#8, 0x0e#8, 0x80#8, 0x52#8, 0x49#8, 0x0e#8, 0x80#8, 0x52#8, 0x28#8, 0x01#8, 0x88#8, 0x1a#8, 0xe8#8, 0x6a#8, 0x20#8, 0x78#8, 0xe0#8, 0x23#8, 0x00#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x48#8, 0x0c#8, 0x80#8, 0x52#8, 0xe8#8, 0x6a#8, 0x20#8, 0x78#8, 0xf6#8, 0x00#8, 0x00#8, 0x34#8]

@[expose] def bzopen_or_bzdopen_blk_11 : FnMachBlock :=
  { startOff := 180,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.sp) 8#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 23#5) (.sp) 8#12 false },
      { inst := .bl 0x0#64, reloc := .call26 6 (.sym "strlen" false) 1 1 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 25#5) 0#12 false },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x77#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x72#16 0 },
      { inst := .condSelect .W32 .CSEL (.gpr 8#5) (.gpr 9#5) (.gpr 8#5) .EQ },
      { inst := .str .H16 (.gpr 8#5) (.RegOffset (.gpr 23#5) (.gpr 0#5) .UXTX 0) },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.sp) 8#12 false },
      { inst := .bl 0x0#64, reloc := .call26 6 (.sym "strlen" false) 1 1 },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x62#16 0 },
      { inst := .str .H16 (.gpr 8#5) (.RegOffset (.gpr 23#5) (.gpr 0#5) .UXTX 0) }
    ],
    term := some { inst := .cbz .W32 false (.gpr 22#5) 0x1c#64 } }

private def bzopen_or_bzdopen_blkBytes_12 : List (BitVec 8) :=
  [0xe1#8, 0x23#8, 0x00#8, 0x91#8, 0xe0#8, 0x03#8, 0x15#8, 0x2a#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8]

@[expose] def bzopen_or_bzdopen_blk_12 : FnMachBlock :=
  { startOff := 232,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 1#5) (.sp) 8#12 false },
      { inst := .logicalShift .W32 .ORR (.gpr 0#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 4 (.sym "fdopen" false) 2 1 }
    ],
    term := none }

private def bzopen_or_bzdopen_blkBytes_13 : List (BitVec 8) :=
  [0xf4#8, 0x03#8, 0x00#8, 0xaa#8, 0x34#8, 0x02#8, 0x00#8, 0xb5#8]

@[expose] def bzopen_or_bzdopen_blk_13 : FnMachBlock :=
  { startOff := 244,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 20#5) (.xzr) (.gpr 0#5) .LSL 0 }
    ],
    term := some { inst := .cbz .W64 true (.gpr 20#5) 0x44#64 } }

private def bzopen_or_bzdopen_blkBytes_14 : List (BitVec 8) :=
  [0x2f#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def bzopen_or_bzdopen_blk_14 : FnMachBlock :=
  { startOff := 252,
    insts := [
    ],
    term := some { inst := .b 0xbc#64 } }

private def bzopen_or_bzdopen_blkBytes_15 : List (BitVec 8) :=
  [0xf4#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def bzopen_or_bzdopen_blk_15 : FnMachBlock :=
  { startOff := 256,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 20#5) 0x1c#64 } }

private def bzopen_or_bzdopen_blkBytes_16 : List (BitVec 8) :=
  [0x88#8, 0x02#8, 0x40#8, 0x39#8, 0xa8#8, 0x00#8, 0x00#8, 0x34#8]

@[expose] def bzopen_or_bzdopen_blk_16 : FnMachBlock :=
  { startOff := 260,
    insts := [
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.Offset (.gpr 20#5) 0x0#64) }
    ],
    term := some { inst := .cbz .W32 false (.gpr 8#5) 0x14#64 } }

private def bzopen_or_bzdopen_blkBytes_17 : List (BitVec 8) :=
  [0xe1#8, 0x23#8, 0x00#8, 0x91#8, 0xe0#8, 0x03#8, 0x14#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xf7#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def bzopen_or_bzdopen_blk_17 : FnMachBlock :=
  { startOff := 268,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 1#5) (.sp) 8#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 5 (.sym "fopen" false) 2 1 }
    ],
    term := some { inst := .b 0xffffffffffffffdc#64 } }

private def bzopen_or_bzdopen_blkBytes_18 : List (BitVec 8) :=
  [0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x00#8, 0x91#8, 0x3f#8, 0x03#8, 0x00#8, 0x71#8, 0x09#8, 0x00#8, 0x00#8, 0x90#8, 0x29#8, 0x01#8, 0x00#8, 0x91#8, 0x28#8, 0x01#8, 0x88#8, 0x9a#8, 0x14#8, 0x01#8, 0x40#8, 0xf9#8, 0x14#8, 0x04#8, 0x00#8, 0xb4#8]

@[expose] def bzopen_or_bzdopen_blk_18 : FnMachBlock :=
  { startOff := 284,
    insts := [
      { inst := .nop, reloc := .adrpAdd 7 (.sym "stdout" false) 0 (.gpr 8#5) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 25#5) 0#12 false },
      { inst := .nop, reloc := .adrpAdd 8 (.sym "stdin" false) 0 (.gpr 9#5) },
      { inst := .condSelect .W64 .CSEL (.gpr 8#5) (.gpr 9#5) (.gpr 8#5) .EQ },
      { inst := .ldr .W64 .X64 false (.gpr 20#5) (.Offset (.gpr 8#5) 0x0#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 20#5) 0x80#64 } }

private def bzopen_or_bzdopen_blkBytes_19 : List (BitVec 8) :=
  [0xb9#8, 0x01#8, 0x00#8, 0x34#8]

@[expose] def bzopen_or_bzdopen_blk_19 : FnMachBlock :=
  { startOff := 316,
    insts := [
    ],
    term := some { inst := .cbz .W32 false (.gpr 25#5) 0x34#64 } }

private def bzopen_or_bzdopen_blkBytes_20 : List (BitVec 8) :=
  [0x1f#8, 0x07#8, 0x00#8, 0x71#8, 0x29#8, 0x01#8, 0x80#8, 0x52#8, 0xa0#8, 0x73#8, 0x00#8, 0x91#8, 0x08#8, 0xc7#8, 0x9f#8, 0x1a#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8, 0xe3#8, 0x03#8, 0x1f#8, 0x2a#8, 0x1f#8, 0x25#8, 0x00#8, 0x71#8, 0xc4#8, 0x03#8, 0x80#8, 0x52#8, 0x02#8, 0xb1#8, 0x89#8, 0x1a#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xa0#8, 0x02#8, 0x00#8, 0xb5#8]

@[expose] def bzopen_or_bzdopen_blk_20 : FnMachBlock :=
  { startOff := 320,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 24#5) 1#12 false },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x9#16 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 29#5) 28#12 false },
      { inst := .condSelect .W32 .CSINC (.gpr 8#5) (.gpr 24#5) (.xzr) .GT },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 3#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 9#12 false },
      { inst := .moveWide .W32 .MOVZ (.gpr 4#5) 0x1e#16 0 },
      { inst := .condSelect .W32 .CSEL (.gpr 2#5) (.gpr 8#5) (.gpr 9#5) .LT },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym "BZ2_bzWriteOpen" false) 5 1 }
    ],
    term := some { inst := .cbz .W64 true (.gpr 0#5) 0x54#64 } }

private def bzopen_or_bzdopen_blkBytes_21 : List (BitVec 8) :=
  [0x09#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def bzopen_or_bzdopen_blk_21 : FnMachBlock :=
  { startOff := 364,
    insts := [
    ],
    term := some { inst := .b 0x24#64 } }

private def bzopen_or_bzdopen_blkBytes_22 : List (BitVec 8) :=
  [0xa0#8, 0x73#8, 0x00#8, 0x91#8, 0xe4#8, 0x63#8, 0x00#8, 0x91#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8, 0xe2#8, 0x03#8, 0x1f#8, 0x2a#8, 0xe3#8, 0x03#8, 0x13#8, 0x2a#8, 0xe5#8, 0x03#8, 0x1f#8, 0x2a#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x80#8, 0x01#8, 0x00#8, 0xb5#8]

@[expose] def bzopen_or_bzdopen_blk_22 : FnMachBlock :=
  { startOff := 368,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 29#5) 28#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 4#5) (.sp) 24#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 2#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 3#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 5#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym "BZ2_bzReadOpen" false) 6 1 }
    ],
    term := some { inst := .cbz .W64 true (.gpr 0#5) 0x30#64 } }

private def bzopen_or_bzdopen_blkBytes_23 : List (BitVec 8) :=
  [0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x40#8, 0xf9#8, 0x9f#8, 0x02#8, 0x08#8, 0xeb#8, 0x00#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def bzopen_or_bzdopen_blk_23 : FnMachBlock :=
  { startOff := 400,
    insts := [
      { inst := .adr true (.gpr 8#5) 0x0#64, reloc := .adrpPage 8 (.sym "stdin" false) (0) (.gpr 8#5) },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 8#5) 0x0#64), reloc := .ldstLo12 8 (.sym "stdin" false) (0) .ldst64Lo12 },
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 20#5) (.gpr 8#5) .LSL 0 }
    ],
    term := some { inst := .bCond .EQ 0x20#64 } }

private def bzopen_or_bzdopen_blkBytes_24 : List (BitVec 8) :=
  [0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x40#8, 0xf9#8, 0x9f#8, 0x02#8, 0x08#8, 0xeb#8, 0x80#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def bzopen_or_bzdopen_blk_24 : FnMachBlock :=
  { startOff := 416,
    insts := [
      { inst := .adr true (.gpr 8#5) 0x0#64, reloc := .adrpPage 7 (.sym "stdout" false) (0) (.gpr 8#5) },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 8#5) 0x0#64), reloc := .ldstLo12 7 (.sym "stdout" false) (0) .ldst64Lo12 },
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 20#5) (.gpr 8#5) .LSL 0 }
    ],
    term := some { inst := .bCond .EQ 0x10#64 } }

private def bzopen_or_bzdopen_blkBytes_25 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x14#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8]

@[expose] def bzopen_or_bzdopen_blk_25 : FnMachBlock :=
  { startOff := 432,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 3 (.sym "fclose" false) 1 1 }
    ],
    term := none }

private def bzopen_or_bzdopen_blkBytes_26 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x1f#8, 0xaa#8]

@[expose] def bzopen_or_bzdopen_blk_26 : FnMachBlock :=
  { startOff := 440,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.xzr) .LSL 0 }
    ],
    term := none }

private def bzopen_or_bzdopen_blkBytes_27 : List (BitVec 8) :=
  [0xff#8, 0x07#8, 0x40#8, 0x91#8, 0xff#8, 0x83#8, 0x0e#8, 0x91#8, 0xf4#8, 0x4f#8, 0x45#8, 0xa9#8, 0xfc#8, 0x0b#8, 0x40#8, 0xf9#8, 0xf6#8, 0x57#8, 0x44#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x43#8, 0xa9#8, 0xfa#8, 0x67#8, 0x42#8, 0xa9#8, 0xfd#8, 0x7b#8, 0xc6#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def bzopen_or_bzdopen_blk_27 : FnMachBlock :=
  { startOff := 444,
    insts := [
      { inst := .addSubImm .W64 .ADD (.sp) (.sp) 1#12 true },
      { inst := .addSubImm .W64 .ADD (.sp) (.sp) 928#12 false },
      { inst := .ldp .W64 false (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x50#64) },
      { inst := .ldr .W64 .X64 false (.gpr 28#5) (.Offset (.sp) 0x10#64) },
      { inst := .ldp .W64 false (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0x40#64) },
      { inst := .ldp .W64 false (.gpr 24#5) (.gpr 23#5) (.Offset (.sp) 0x30#64) },
      { inst := .ldp .W64 false (.gpr 26#5) (.gpr 25#5) (.Offset (.sp) 0x20#64) },
      { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex (.sp) 0x60#64) }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

@[expose] def bzopen_or_bzdopenMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [(.sym "BZ2_bzReadOpen" false, 6, 1), (.sym "BZ2_bzWriteOpen" false, 5, 1), (.sym "__ctype_b_loc" false, 0, 1), (.sym "fclose" false, 1, 1), (.sym "fdopen" false, 2, 1), (.sym "fopen" false, 2, 1), (.sym "strlen" false, 1, 1), (.sym "stdout" false, 0, 0), (.sym "stdin" false, 0, 0)],
    blocks := (List.append [bzopen_or_bzdopen_blk_0, bzopen_or_bzdopen_blk_1, bzopen_or_bzdopen_blk_2, bzopen_or_bzdopen_blk_3, bzopen_or_bzdopen_blk_4, bzopen_or_bzdopen_blk_5, bzopen_or_bzdopen_blk_6, bzopen_or_bzdopen_blk_7, bzopen_or_bzdopen_blk_8, bzopen_or_bzdopen_blk_9, bzopen_or_bzdopen_blk_10, bzopen_or_bzdopen_blk_11, bzopen_or_bzdopen_blk_12, bzopen_or_bzdopen_blk_13] [bzopen_or_bzdopen_blk_14, bzopen_or_bzdopen_blk_15, bzopen_or_bzdopen_blk_16, bzopen_or_bzdopen_blk_17, bzopen_or_bzdopen_blk_18, bzopen_or_bzdopen_blk_19, bzopen_or_bzdopen_blk_20, bzopen_or_bzdopen_blk_21, bzopen_or_bzdopen_blk_22, bzopen_or_bzdopen_blk_23, bzopen_or_bzdopen_blk_24, bzopen_or_bzdopen_blk_25, bzopen_or_bzdopen_blk_26, bzopen_or_bzdopen_blk_27]) }

@[expose] def bzopen_or_bzdopen_blockIns_c0 : List FnBlockInHint := [
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64)], hasFlags := false },
  { spOff := (-5120), symLocs := [(.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x26), (.slot 4, .savedCallee .x25), (.slot 5, .savedCallee .x24), (.slot 6, .savedCallee .x23), (.slot 7, .savedCallee .x22), (.slot 8, .savedCallee .x21), (.slot 9, .savedCallee .x20), (.slot 10, .savedCallee .x19)], ssaLocs := [(.gpr 3#5, .i64), (.gpr 2#5, .i64), (.gpr 1#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
  { spOff := (-5120), symLocs := [(.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x26), (.slot 4, .savedCallee .x25), (.slot 5, .savedCallee .x24), (.slot 6, .savedCallee .x23), (.slot 7, .savedCallee .x22), (.slot 8, .savedCallee .x21), (.slot 9, .savedCallee .x20), (.slot 10, .savedCallee .x19)], ssaLocs := [(.gpr 23#5, .i64), (.gpr 25#5, .i64), (.gpr 22#5, .i64), (.gpr 24#5, .i64), (.gpr 20#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-5120), symLocs := [(.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x26), (.slot 4, .savedCallee .x25), (.slot 5, .savedCallee .x24), (.slot 6, .savedCallee .x23), (.slot 7, .savedCallee .x22), (.slot 8, .savedCallee .x21), (.slot 9, .savedCallee .x20), (.slot 10, .savedCallee .x19)], ssaLocs := [(.gpr 23#5, .i64), (.gpr 25#5, .i64), (.gpr 22#5, .i64), (.gpr 24#5, .i64), (.gpr 20#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-5120), symLocs := [(.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x26), (.slot 4, .savedCallee .x25), (.slot 5, .savedCallee .x24), (.slot 6, .savedCallee .x23), (.slot 7, .savedCallee .x22), (.slot 8, .savedCallee .x21), (.slot 9, .savedCallee .x20), (.slot 10, .savedCallee .x19)], ssaLocs := [(.gpr 26#5, .i64), (.gpr 23#5, .i64), (.gpr 24#5, .i64), (.gpr 25#5, .i64), (.gpr 22#5, .i64), (.gpr 20#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-5120), symLocs := [(.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x26), (.slot 4, .savedCallee .x25), (.slot 5, .savedCallee .x24), (.slot 6, .savedCallee .x23), (.slot 7, .savedCallee .x22), (.slot 8, .savedCallee .x21), (.slot 9, .savedCallee .x20), (.slot 10, .savedCallee .x19)], ssaLocs := [(.gpr 26#5, .i64), (.gpr 23#5, .i64), (.gpr 24#5, .i64), (.gpr 25#5, .i64), (.gpr 22#5, .i64), (.gpr 20#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-5120), symLocs := [(.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x26), (.slot 4, .savedCallee .x25), (.slot 5, .savedCallee .x24), (.slot 6, .savedCallee .x23), (.slot 7, .savedCallee .x22), (.slot 8, .savedCallee .x21), (.slot 9, .savedCallee .x20), (.slot 10, .savedCallee .x19)], ssaLocs := [(.gpr 23#5, .i64), (.gpr 22#5, .i64), (.gpr 24#5, .i64), (.gpr 20#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-5120), symLocs := [(.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x26), (.slot 4, .savedCallee .x25), (.slot 5, .savedCallee .x24), (.slot 6, .savedCallee .x23), (.slot 7, .savedCallee .x22), (.slot 8, .savedCallee .x21), (.slot 9, .savedCallee .x20), (.slot 10, .savedCallee .x19)], ssaLocs := [(.gpr 26#5, .i64), (.gpr 23#5, .i64), (.gpr 25#5, .i64), (.gpr 22#5, .i64), (.gpr 24#5, .i64), (.gpr 20#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64)], hasFlags := true },
  { spOff := (-5120), symLocs := [(.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x26), (.slot 4, .savedCallee .x25), (.slot 5, .savedCallee .x24), (.slot 6, .savedCallee .x23), (.slot 7, .savedCallee .x22), (.slot 8, .savedCallee .x21), (.slot 9, .savedCallee .x20), (.slot 10, .savedCallee .x19)], ssaLocs := [(.gpr 23#5, .i64), (.gpr 22#5, .i64), (.gpr 24#5, .i64), (.gpr 20#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-5120), symLocs := [(.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x26), (.slot 4, .savedCallee .x25), (.slot 5, .savedCallee .x24), (.slot 6, .savedCallee .x23), (.slot 7, .savedCallee .x22), (.slot 8, .savedCallee .x21), (.slot 9, .savedCallee .x20), (.slot 10, .savedCallee .x19)], ssaLocs := [(.gpr 26#5, .i64), (.gpr 25#5, .i64), (.gpr 22#5, .i64), (.gpr 23#5, .i64), (.gpr 24#5, .i64), (.gpr 20#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-5120), symLocs := [(.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x26), (.slot 4, .savedCallee .x25), (.slot 5, .savedCallee .x24), (.slot 6, .savedCallee .x23), (.slot 7, .savedCallee .x22), (.slot 8, .savedCallee .x21), (.slot 9, .savedCallee .x20), (.slot 10, .savedCallee .x19)], ssaLocs := [(.gpr 26#5, .i64), (.gpr 23#5, .i64), (.gpr 24#5, .i64), (.gpr 25#5, .i64), (.gpr 22#5, .i64), (.gpr 20#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-5120), symLocs := [(.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x26), (.slot 4, .savedCallee .x25), (.slot 5, .savedCallee .x24), (.slot 6, .savedCallee .x23), (.slot 7, .savedCallee .x22), (.slot 8, .savedCallee .x21), (.slot 9, .savedCallee .x20), (.slot 10, .savedCallee .x19)], ssaLocs := [(.gpr 25#5, .i64), (.gpr 22#5, .i64), (.gpr 20#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 24#5, .i64)], hasFlags := false },
  { spOff := (-5120), symLocs := [(.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x26), (.slot 4, .savedCallee .x25), (.slot 5, .savedCallee .x24), (.slot 6, .savedCallee .x23), (.slot 7, .savedCallee .x22), (.slot 8, .savedCallee .x21), (.slot 9, .savedCallee .x20), (.slot 10, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 25#5, .i64), (.gpr 19#5, .i64), (.gpr 24#5, .i64)], hasFlags := false },
  { spOff := (-5120), symLocs := [(.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x26), (.slot 4, .savedCallee .x25), (.slot 5, .savedCallee .x24), (.slot 6, .savedCallee .x23), (.slot 7, .savedCallee .x22), (.slot 8, .savedCallee .x21), (.slot 9, .savedCallee .x20), (.slot 10, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 25#5, .i64), (.gpr 19#5, .i64), (.gpr 24#5, .i64)], hasFlags := false },
  { spOff := (-5120), symLocs := [(.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x26), (.slot 4, .savedCallee .x25), (.slot 5, .savedCallee .x24), (.slot 6, .savedCallee .x23), (.slot 7, .savedCallee .x22), (.slot 8, .savedCallee .x21), (.slot 9, .savedCallee .x20), (.slot 10, .savedCallee .x19)], ssaLocs := [], hasFlags := false },
  { spOff := (-5120), symLocs := [(.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x26), (.slot 4, .savedCallee .x25), (.slot 5, .savedCallee .x24), (.slot 6, .savedCallee .x23), (.slot 7, .savedCallee .x22), (.slot 8, .savedCallee .x21), (.slot 9, .savedCallee .x20), (.slot 10, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.gpr 25#5, .i64), (.gpr 19#5, .i64), (.gpr 24#5, .i64)], hasFlags := false }
]

@[expose] def bzopen_or_bzdopen_blockIns_c1 : List FnBlockInHint := [
  { spOff := (-5120), symLocs := [(.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x26), (.slot 4, .savedCallee .x25), (.slot 5, .savedCallee .x24), (.slot 6, .savedCallee .x23), (.slot 7, .savedCallee .x22), (.slot 8, .savedCallee .x21), (.slot 9, .savedCallee .x20), (.slot 10, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.gpr 25#5, .i64), (.gpr 19#5, .i64), (.gpr 24#5, .i64)], hasFlags := false },
  { spOff := (-5120), symLocs := [(.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x26), (.slot 4, .savedCallee .x25), (.slot 5, .savedCallee .x24), (.slot 6, .savedCallee .x23), (.slot 7, .savedCallee .x22), (.slot 8, .savedCallee .x21), (.slot 9, .savedCallee .x20), (.slot 10, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.gpr 25#5, .i64), (.gpr 19#5, .i64), (.gpr 24#5, .i64)], hasFlags := false },
  { spOff := (-5120), symLocs := [(.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x26), (.slot 4, .savedCallee .x25), (.slot 5, .savedCallee .x24), (.slot 6, .savedCallee .x23), (.slot 7, .savedCallee .x22), (.slot 8, .savedCallee .x21), (.slot 9, .savedCallee .x20), (.slot 10, .savedCallee .x19)], ssaLocs := [(.gpr 25#5, .i64), (.gpr 19#5, .i64), (.gpr 24#5, .i64)], hasFlags := false },
  { spOff := (-5120), symLocs := [(.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x26), (.slot 4, .savedCallee .x25), (.slot 5, .savedCallee .x24), (.slot 6, .savedCallee .x23), (.slot 7, .savedCallee .x22), (.slot 8, .savedCallee .x21), (.slot 9, .savedCallee .x20), (.slot 10, .savedCallee .x19)], ssaLocs := [(.gpr 25#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64), (.gpr 24#5, .i64)], hasFlags := false },
  { spOff := (-5120), symLocs := [(.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x26), (.slot 4, .savedCallee .x25), (.slot 5, .savedCallee .x24), (.slot 6, .savedCallee .x23), (.slot 7, .savedCallee .x22), (.slot 8, .savedCallee .x21), (.slot 9, .savedCallee .x20), (.slot 10, .savedCallee .x19)], ssaLocs := [(.gpr 24#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-5120), symLocs := [(.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x26), (.slot 4, .savedCallee .x25), (.slot 5, .savedCallee .x24), (.slot 6, .savedCallee .x23), (.slot 7, .savedCallee .x22), (.slot 8, .savedCallee .x21), (.slot 9, .savedCallee .x20), (.slot 10, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
  { spOff := (-5120), symLocs := [(.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x26), (.slot 4, .savedCallee .x25), (.slot 5, .savedCallee .x24), (.slot 6, .savedCallee .x23), (.slot 7, .savedCallee .x22), (.slot 8, .savedCallee .x21), (.slot 9, .savedCallee .x20), (.slot 10, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-5120), symLocs := [(.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x26), (.slot 4, .savedCallee .x25), (.slot 5, .savedCallee .x24), (.slot 6, .savedCallee .x23), (.slot 7, .savedCallee .x22), (.slot 8, .savedCallee .x21), (.slot 9, .savedCallee .x20), (.slot 10, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
  { spOff := (-5120), symLocs := [(.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x26), (.slot 4, .savedCallee .x25), (.slot 5, .savedCallee .x24), (.slot 6, .savedCallee .x23), (.slot 7, .savedCallee .x22), (.slot 8, .savedCallee .x21), (.slot 9, .savedCallee .x20), (.slot 10, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
  { spOff := (-5120), symLocs := [(.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x26), (.slot 4, .savedCallee .x25), (.slot 5, .savedCallee .x24), (.slot 6, .savedCallee .x23), (.slot 7, .savedCallee .x22), (.slot 8, .savedCallee .x21), (.slot 9, .savedCallee .x20), (.slot 10, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-5120), symLocs := [(.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x26), (.slot 4, .savedCallee .x25), (.slot 5, .savedCallee .x24), (.slot 6, .savedCallee .x23), (.slot 7, .savedCallee .x22), (.slot 8, .savedCallee .x21), (.slot 9, .savedCallee .x20), (.slot 10, .savedCallee .x19)], ssaLocs := [], hasFlags := false },
  { spOff := (-5120), symLocs := [(.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x26), (.slot 4, .savedCallee .x25), (.slot 5, .savedCallee .x24), (.slot 6, .savedCallee .x23), (.slot 7, .savedCallee .x22), (.slot 8, .savedCallee .x21), (.slot 9, .savedCallee .x20), (.slot 10, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false }
]

@[expose] def bzopen_or_bzdopenHints : FnHints :=
  { layout := {
      frameSize := 5120,
      maxCalleeStack := 0,
      regions := [.pad 0 8, .alloca 0 8 5016, .slot 0 5024 8, .slot 1 5032 8, .slot 2 5040 8, .pad 5048 4, .alloca 1 5052 4, .slot 3 5056 8, .slot 4 5064 8, .slot 5 5072 8, .slot 6 5080 8, .slot 7 5088 8, .slot 8 5096 8, .slot 9 5104 8, .slot 10 5112 8] },
    blockIns := (List.append bzopen_or_bzdopen_blockIns_c0 bzopen_or_bzdopen_blockIns_c1),
    retRegs := [(.gpr 0#5, .i64)] }

-- Block 0 (%0=x0, %1=x1, %2=x2, %3=x3)
@[expose] def bzopen_or_bzdopen_ir_0 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 8) [],  -- %4
      .pure (.const32 0x0#32) [],  -- %5
      .store .H16 1 0,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %6
      .pure (.const64 0x0#64) [],  -- %7
      .store .X64 1 0  -- effect
    ],
    term := .condBr (.eqZero64 5) 26 [] 1 [4, 5, 6, 7] }

-- Block 1 (%0=x3, %1=x2, %2=x1, %3=x0)
@[expose] def bzopen_or_bzdopen_ir_1 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %4
      .pure .trunc64to32 [4],  -- %5
      .pure .or32 [1, 0],  -- %6
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [0, 6],  -- %8
      .pure (.const32 0x0#32) [],  -- %9
      .pure .trunc64to32 [7],  -- %10
      .pure .or32 [1, 0],  -- %11
      .pure (.const64 0x0#64) [],  -- %12
      .pure .or64 [0, 9],  -- %13
      .pure (.const32 0x0#32) [],  -- %14
      .pure (.const32 0x0#32) [],  -- %15
      .pure .or32 [1, 0],  -- %16
      .pure (.const32 0x0#32) [],  -- %17
      .pure (.const32 0x0#32) [],  -- %18
      .pure .or32 [1, 0],  -- %19
      .pure (.const32 0x9#32) [],  -- %20
      .pure .zext32to64 [4],  -- %21
      .pure .zext32to64 [15],  -- %22
      .pure .zext32to64 [2],  -- %23
      .pure .zext32to64 [12],  -- %24
      .pure .zext32to64 [5]  -- %25
    ],
    term := .jump 3 [17, 4, 3, 2, 12, 1, 0] }

-- Block 2 (%0=x23, %1=x25, %2=x22, %3=x24, %4=x20, %5=x21)
@[expose] def bzopen_or_bzdopen_ir_2 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x1#32) [],  -- %6
      .pure (.const64 0x1#64) [],  -- %7
      .pure .add64 [7, 0],  -- %8
      .pure .zext32to64 [2]  -- %9
    ],
    term := .jump 3 [1, 8, 7, 6, 5, 4, 0] }

-- Block 3 (%0=x23, %1=x25, %2=x22, %3=x24, %4=x20, %5=x21, %6=x19)
@[expose] def bzopen_or_bzdopen_ir_3 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .B8 false false 6,  -- %7
      .pure (.const32 0x72#32) [],  -- %8
      .pure .sub32 [1, 0],  -- %9
      .pure .subFlags32 [2, 1],  -- %10
      .pure .zext32to64 [3],  -- %11
      .pure .zext32to64 [4]  -- %12
    ],
    term := .condBr (.flags .LE 2) 7 [1, 12, 11, 10, 9, 8, 7, 6, 2] 4 [0, 12, 9, 11, 10, 8, 7, 6] }

-- Block 4 (%0=x26, %1=x23, %2=x24, %3=x25, %4=x22, %5=x20, %6=x21, %7=x19)
@[expose] def bzopen_or_bzdopen_ir_4 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [7],  -- %8
      .pure (.const32 0x73#32) [],  -- %9
      .pure .sub32 [1, 0],  -- %10
      .pure .subFlags32 [2, 1]  -- %11
    ],
    term := .condBr (.flags .EQ 0) 2 [10, 8, 7, 9, 6, 5] 5 [11, 10, 9, 8, 7, 6, 5, 4] }

-- Block 5 (%0=x26, %1=x23, %2=x24, %3=x25, %4=x22, %5=x20, %6=x21, %7=x19)
@[expose] def bzopen_or_bzdopen_ir_5 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [7],  -- %8
      .pure (.const32 0x77#32) [],  -- %9
      .pure .sub32 [1, 0],  -- %10
      .pure .subFlags32 [2, 1]  -- %11
    ],
    term := .condBr (.flags .NE 0) 10 [11, 10, 9, 8, 7, 6, 5, 4] 6 [10, 7, 9, 6, 5, 4] }

-- Block 6 (%0=x23, %1=x22, %2=x24, %3=x20, %4=x21, %5=x19)
@[expose] def bzopen_or_bzdopen_ir_6 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x1#32) [],  -- %6
      .pure (.const64 0x1#64) [],  -- %7
      .pure .add64 [7, 0],  -- %8
      .pure .zext32to64 [2]  -- %9
    ],
    term := .jump 3 [1, 0, 8, 7, 6, 5, 4] }

-- Block 7 (%0=x26, %1=x23, %2=x25, %3=x22, %4=x24, %5=x20, %6=x21, %7=x19, %8=flags)
@[expose] def bzopen_or_bzdopen_ir_7 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .flags],
    ops := [
    ],
    term := .condBr (.flags .NE 0) 9 [8, 6, 5, 7, 4, 3, 2, 1] 8 [7, 5, 4, 3, 2, 1] }

-- Block 8 (%0=x23, %1=x22, %2=x24, %3=x20, %4=x21, %5=x19)
@[expose] def bzopen_or_bzdopen_ir_8 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %6
      .pure (.const32 0x0#32) [],  -- %7
      .pure .or32 [1, 0],  -- %8
      .pure (.const64 0x1#64) [],  -- %9
      .pure .add64 [9, 0],  -- %10
      .pure .zext32to64 [2]  -- %11
    ],
    term := .jump 3 [1, 0, 10, 9, 8, 7, 6] }

-- Block 9 (%0=x26, %1=x25, %2=x22, %3=x23, %4=x24, %5=x20, %6=x21, %7=x19)
@[expose] def bzopen_or_bzdopen_ir_9 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [7]  -- %8
    ],
    term := .condBr (.eqZero32 0) 11 [7, 6, 3, 2, 1, 4] 10 [8, 5, 4, 7, 6, 3, 2, 1] }

-- Block 10 (%0=x26, %1=x23, %2=x24, %3=x25, %4=x22, %5=x20, %6=x21, %7=x19)
@[expose] def bzopen_or_bzdopen_ir_10 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .call 2 [] 1,  -- %8
      .load .X64 false true 0,  -- %9
      .pure .trunc64to32 [9],  -- %10
      .pure (.const32 0x30#32) [],  -- %11
      .pure .sub32 [1, 0],  -- %12
      .pure (.const64 0x1#64) [],  -- %13
      .pure .add64 [12, 0],  -- %14
      .pure .trunc64to32 [14],  -- %15
      .pure .zext32to64 [0],  -- %16
      .pure (.shl64Imm 1) [0],  -- %17
      .pure .add64 [8, 0],  -- %18
      .load .H16 false false 0,  -- %19
      .pure (.const32 0x800#32) [],  -- %20
      .pure .and32 [1, 0],  -- %21
      .pure .andFlags32 [2, 1],  -- %22
      .pure .trunc64to32 [20],  -- %23
      .pure (.csel32 .EQ) [0, 11, 1],  -- %24
      .pure .zext32to64 [0]  -- %25
    ],
    term := .jump 3 [11, 22, 21, 0, 20, 19, 18] }

-- Block 11 (%0=x25, %1=x22, %2=x20, %3=x21, %4=x19, %5=x24)
@[expose] def bzopen_or_bzdopen_ir_11 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 0) [],  -- %6
      .call 6 [0] 1,  -- %7
      .pure .trunc64to32 [7],  -- %8
      .pure (.const32 0x0#32) [],  -- %9
      .pure .sub32 [1, 0],  -- %10
      .pure .subFlags32 [2, 1],  -- %11
      .pure (.const32 0x77#32) [],  -- %12
      .pure (.const32 0x72#32) [],  -- %13
      .pure (.csel32 .EQ) [0, 1, 2],  -- %14
      .pure (.allocaAddr 0 0) [],  -- %15
      .pure .add64 [0, 8],  -- %16
      .store .H16 0 2,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %17
      .call 6 [0] 1,  -- %18
      .pure (.const32 0x62#32) [],  -- %19
      .pure (.allocaAddr 0 0) [],  -- %20
      .pure .add64 [0, 2],  -- %21
      .store .H16 0 2,  -- effect
      .pure .trunc64to32 [20]  -- %22
    ],
    term := .condBr (.eqZero32 0) 15 [20, 22, 18, 17] 12 [19, 22, 18, 17] }

-- Block 12 (%0=x21, %1=x25, %2=x19, %3=x24)
@[expose] def bzopen_or_bzdopen_ir_12 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %4
      .pure .trunc64to32 [4],  -- %5
      .pure .or32 [1, 0],  -- %6
      .pure .zext32to64 [0],  -- %7
      .pure (.allocaAddr 0 0) [],  -- %8
      .call 4 [1, 0] 1  -- %9
    ],
    term := .jump 13 [0, 8, 7, 6] }

-- Block 13 (%0=x0, %1=x25, %2=x19, %3=x24)
@[expose] def bzopen_or_bzdopen_ir_13 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %4
      .pure .or64 [0, 4]  -- %5
    ],
    term := .condBr (.neZero64 0) 19 [4, 0, 3, 2] 14 [] }

-- Block 14 (no params)
@[expose] def bzopen_or_bzdopen_ir_14 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .jump 26 [] }

-- Block 15 (%0=x20, %1=x25, %2=x19, %3=x24)
@[expose] def bzopen_or_bzdopen_ir_15 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 3) 18 [2, 1, 0] 16 [3, 2, 1, 0] }

-- Block 16 (%0=x20, %1=x25, %2=x19, %3=x24)
@[expose] def bzopen_or_bzdopen_ir_16 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .load .B8 false false 3  -- %4
    ],
    term := .condBr (.eqZero32 0) 18 [3, 2, 1] 17 [4, 3, 2, 1] }

-- Block 17 (%0=x20, %1=x25, %2=x19, %3=x24)
@[expose] def bzopen_or_bzdopen_ir_17 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %4
      .pure .or64 [0, 4],  -- %5
      .pure (.allocaAddr 0 0) [],  -- %6
      .call 5 [1, 0] 1  -- %7
    ],
    term := .jump 13 [0, 6, 5, 4] }

-- Block 18 (%0=x25, %1=x19, %2=x24)
@[expose] def bzopen_or_bzdopen_ir_18 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.symAddr 7 0) [],  -- %3
      .pure .trunc64to32 [3],  -- %4
      .pure (.const32 0x0#32) [],  -- %5
      .pure .sub32 [1, 0],  -- %6
      .pure .subFlags32 [2, 1],  -- %7
      .pure (.symAddr 8 0) [],  -- %8
      .pure (.csel64 .EQ) [0, 5, 1],  -- %9
      .load .X64 false true 0  -- %10
    ],
    term := .condBr (.eqZero64 0) 26 [] 19 [10, 0, 9, 8] }

-- Block 19 (%0=x25, %1=x20, %2=x19, %3=x24)
@[expose] def bzopen_or_bzdopen_ir_19 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [3]  -- %4
    ],
    term := .condBr (.eqZero32 0) 22 [3, 2] 20 [1, 3] }

-- Block 20 (%0=x24, %1=x20)
@[expose] def bzopen_or_bzdopen_ir_20 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure .trunc64to32 [1],  -- %2
      .pure (.const32 0x1#32) [],  -- %3
      .pure .sub32 [1, 0],  -- %4
      .pure .subFlags32 [2, 1],  -- %5
      .pure (.const32 0x9#32) [],  -- %6
      .pure .trunc64to32 [6],  -- %7
      .pure (.const32 0x0#32) [],  -- %8
      .pure (.csinc32 .GT) [1, 0, 3],  -- %9
      .pure (.const64 0x0#64) [],  -- %10
      .pure .or64 [0, 9],  -- %11
      .pure (.const32 0x0#32) [],  -- %12
      .pure (.const32 0x0#32) [],  -- %13
      .pure .or32 [1, 0],  -- %14
      .pure (.const32 0x9#32) [],  -- %15
      .pure .sub32 [6, 0],  -- %16
      .pure .subFlags32 [7, 1],  -- %17
      .pure (.const32 0x1e#32) [],  -- %18
      .pure (.csel32 .LT) [9, 12, 1],  -- %19
      .pure (.allocaAddr 1 0) [],  -- %20
      .pure .zext32to64 [1],  -- %21
      .pure .zext32to64 [7],  -- %22
      .pure .zext32to64 [4],  -- %23
      .call 1 [3, 12, 2, 1, 0] 1  -- %24
    ],
    term := .condBr (.neZero64 0) 27 [0] 21 [23, 0] }

-- Block 21 (%0=x20, %1=x0)
@[expose] def bzopen_or_bzdopen_ir_21 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
    ],
    term := .jump 23 [1, 0] }

-- Block 22 (%0=x20, %1=x19)
@[expose] def bzopen_or_bzdopen_ir_22 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %2
      .pure .or64 [0, 2],  -- %3
      .pure (.const32 0x0#32) [],  -- %4
      .pure (.const32 0x0#32) [],  -- %5
      .pure .or32 [1, 0],  -- %6
      .pure (.const32 0x0#32) [],  -- %7
      .pure .trunc64to32 [6],  -- %8
      .pure .or32 [1, 0],  -- %9
      .pure (.const32 0x0#32) [],  -- %10
      .pure (.const32 0x0#32) [],  -- %11
      .pure .or32 [1, 0],  -- %12
      .pure (.allocaAddr 1 0) [],  -- %13
      .pure .zext32to64 [7],  -- %14
      .pure .zext32to64 [5],  -- %15
      .pure (.allocaAddr 0 16) [],  -- %16
      .pure .zext32to64 [4],  -- %17
      .call 0 [4, 14, 3, 2, 1, 0] 1  -- %18
    ],
    term := .condBr (.neZero64 0) 27 [0] 23 [18, 0] }

-- Block 23 (%0=x20, %1=x0)
@[expose] def bzopen_or_bzdopen_ir_23 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.symAddr 8 0) [],  -- %2
      .load .X64 false true 0,  -- %3
      .pure .sub64 [3, 0],  -- %4
      .pure .subFlags64 [4, 1]  -- %5
    ],
    term := .condBr (.flags .EQ 0) 27 [4] 24 [5, 4] }

-- Block 24 (%0=x20, %1=x0)
@[expose] def bzopen_or_bzdopen_ir_24 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.symAddr 7 0) [],  -- %2
      .load .X64 false true 0,  -- %3
      .pure .sub64 [3, 0],  -- %4
      .pure .subFlags64 [4, 1]  -- %5
    ],
    term := .condBr (.flags .EQ 0) 27 [4] 25 [5] }

-- Block 25 (%0=x20)
@[expose] def bzopen_or_bzdopen_ir_25 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %1
      .pure .or64 [0, 1],  -- %2
      .call 3 [0] 1  -- %3
    ],
    term := .jump 26 [] }

-- Block 26 (no params)
@[expose] def bzopen_or_bzdopen_ir_26 : BasicBlock :=
  { params := [],
    ops := [
      .pure (.const64 0x0#64) [],  -- %0
      .pure (.const64 0x0#64) [],  -- %1
      .pure .or64 [1, 0]  -- %2
    ],
    term := .jump 27 [0] }

-- Block 27 (%0=x0)
@[expose] def bzopen_or_bzdopen_ir_27 : BasicBlock :=
  { params := [.i64],
    ops := [
    ],
    term := .ret [0] }

@[expose] def bzopen_or_bzdopenIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64, .i64, .i64, .i64],
    retTys := [.i64],
    allocas := [5016, 4],
    blocks := (List.append [bzopen_or_bzdopen_ir_0, bzopen_or_bzdopen_ir_1, bzopen_or_bzdopen_ir_2, bzopen_or_bzdopen_ir_3, bzopen_or_bzdopen_ir_4, bzopen_or_bzdopen_ir_5, bzopen_or_bzdopen_ir_6, bzopen_or_bzdopen_ir_7, bzopen_or_bzdopen_ir_8, bzopen_or_bzdopen_ir_9, bzopen_or_bzdopen_ir_10, bzopen_or_bzdopen_ir_11, bzopen_or_bzdopen_ir_12, bzopen_or_bzdopen_ir_13] [bzopen_or_bzdopen_ir_14, bzopen_or_bzdopen_ir_15, bzopen_or_bzdopen_ir_16, bzopen_or_bzdopen_ir_17, bzopen_or_bzdopen_ir_18, bzopen_or_bzdopen_ir_19, bzopen_or_bzdopen_ir_20, bzopen_or_bzdopen_ir_21, bzopen_or_bzdopen_ir_22, bzopen_or_bzdopen_ir_23, bzopen_or_bzdopen_ir_24, bzopen_or_bzdopen_ir_25, bzopen_or_bzdopen_ir_26, bzopen_or_bzdopen_ir_27]) }

private def bzopen_or_bzdopenBlockOffs : List Nat := (List.append [0, 48, 80, 88, 100, 108, 116, 128, 132, 144, 148, 180, 232, 244] [252, 256, 260, 268, 284, 316, 320, 364, 368, 400, 416, 432, 440, 444])

private def bzopen_or_bzdopenChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  (List.append [([], bzopen_or_bzdopen_blkBytes_0), ([], bzopen_or_bzdopen_blkBytes_1), ([], bzopen_or_bzdopen_blkBytes_2), ([], bzopen_or_bzdopen_blkBytes_3), ([], bzopen_or_bzdopen_blkBytes_4), ([], bzopen_or_bzdopen_blkBytes_5), ([], bzopen_or_bzdopen_blkBytes_6), ([], bzopen_or_bzdopen_blkBytes_7), ([], bzopen_or_bzdopen_blkBytes_8), ([], bzopen_or_bzdopen_blkBytes_9), ([], bzopen_or_bzdopen_blkBytes_10), ([], bzopen_or_bzdopen_blkBytes_11), ([], bzopen_or_bzdopen_blkBytes_12), ([], bzopen_or_bzdopen_blkBytes_13)] [([], bzopen_or_bzdopen_blkBytes_14), ([], bzopen_or_bzdopen_blkBytes_15), ([], bzopen_or_bzdopen_blkBytes_16), ([], bzopen_or_bzdopen_blkBytes_17), ([], bzopen_or_bzdopen_blkBytes_18), ([], bzopen_or_bzdopen_blkBytes_19), ([], bzopen_or_bzdopen_blkBytes_20), ([], bzopen_or_bzdopen_blkBytes_21), ([], bzopen_or_bzdopen_blkBytes_22), ([], bzopen_or_bzdopen_blkBytes_23), ([], bzopen_or_bzdopen_blkBytes_24), ([], bzopen_or_bzdopen_blkBytes_25), ([], bzopen_or_bzdopen_blkBytes_26), ([], bzopen_or_bzdopen_blkBytes_27)])

private def bzopen_or_bzdopenTail : List (BitVec 8) := []

private theorem bzopen_or_bzdopen_meta_ok :
    checkFnCertMeta bzopen_or_bzdopenAtom bzopen_or_bzdopenMachCFG bzopen_or_bzdopenHints bzopen_or_bzdopenIR bzopen_or_bzdopenChunks bzopen_or_bzdopenTail bzopen_or_bzdopenBlockOffs = true := by
  decide +kernel

private theorem bzopen_or_bzdopen_blk0_mach :
    checkFnMachBlockBytes bzopen_or_bzdopenAtom.relocs bzopen_or_bzdopen_blkBytes_0 bzopen_or_bzdopen_blk_0 = true := by
  decide +kernel
private theorem bzopen_or_bzdopen_blk0_lift :
    (liftFnBlockFast bzopen_or_bzdopenBlockOffs bzopen_or_bzdopenHints 0 bzopen_or_bzdopen_blk_0 == some bzopen_or_bzdopen_ir_0) = true := by
  decide +kernel
private theorem bzopen_or_bzdopen_blk1_mach :
    checkFnMachBlockBytes bzopen_or_bzdopenAtom.relocs bzopen_or_bzdopen_blkBytes_1 bzopen_or_bzdopen_blk_1 = true := by
  decide +kernel
private theorem bzopen_or_bzdopen_blk1_lift :
    (liftFnBlockFast bzopen_or_bzdopenBlockOffs bzopen_or_bzdopenHints 1 bzopen_or_bzdopen_blk_1 == some bzopen_or_bzdopen_ir_1) = true := by
  decide +kernel
private theorem bzopen_or_bzdopen_blk2_mach :
    checkFnMachBlockBytes bzopen_or_bzdopenAtom.relocs bzopen_or_bzdopen_blkBytes_2 bzopen_or_bzdopen_blk_2 = true := by
  decide +kernel
private theorem bzopen_or_bzdopen_blk2_lift :
    (liftFnBlockFast bzopen_or_bzdopenBlockOffs bzopen_or_bzdopenHints 2 bzopen_or_bzdopen_blk_2 == some bzopen_or_bzdopen_ir_2) = true := by
  decide +kernel
private theorem bzopen_or_bzdopen_blk3_mach :
    checkFnMachBlockBytes bzopen_or_bzdopenAtom.relocs bzopen_or_bzdopen_blkBytes_3 bzopen_or_bzdopen_blk_3 = true := by
  decide +kernel
private theorem bzopen_or_bzdopen_blk3_lift :
    (liftFnBlockFast bzopen_or_bzdopenBlockOffs bzopen_or_bzdopenHints 3 bzopen_or_bzdopen_blk_3 == some bzopen_or_bzdopen_ir_3) = true := by
  decide +kernel
private theorem bzopen_or_bzdopen_blk4_mach :
    checkFnMachBlockBytes bzopen_or_bzdopenAtom.relocs bzopen_or_bzdopen_blkBytes_4 bzopen_or_bzdopen_blk_4 = true := by
  decide +kernel
private theorem bzopen_or_bzdopen_blk4_lift :
    (liftFnBlockFast bzopen_or_bzdopenBlockOffs bzopen_or_bzdopenHints 4 bzopen_or_bzdopen_blk_4 == some bzopen_or_bzdopen_ir_4) = true := by
  decide +kernel
private theorem bzopen_or_bzdopen_blk5_mach :
    checkFnMachBlockBytes bzopen_or_bzdopenAtom.relocs bzopen_or_bzdopen_blkBytes_5 bzopen_or_bzdopen_blk_5 = true := by
  decide +kernel
private theorem bzopen_or_bzdopen_blk5_lift :
    (liftFnBlockFast bzopen_or_bzdopenBlockOffs bzopen_or_bzdopenHints 5 bzopen_or_bzdopen_blk_5 == some bzopen_or_bzdopen_ir_5) = true := by
  decide +kernel
private theorem bzopen_or_bzdopen_blk6_mach :
    checkFnMachBlockBytes bzopen_or_bzdopenAtom.relocs bzopen_or_bzdopen_blkBytes_6 bzopen_or_bzdopen_blk_6 = true := by
  decide +kernel
private theorem bzopen_or_bzdopen_blk6_lift :
    (liftFnBlockFast bzopen_or_bzdopenBlockOffs bzopen_or_bzdopenHints 6 bzopen_or_bzdopen_blk_6 == some bzopen_or_bzdopen_ir_6) = true := by
  decide +kernel
private theorem bzopen_or_bzdopen_blk7_mach :
    checkFnMachBlockBytes bzopen_or_bzdopenAtom.relocs bzopen_or_bzdopen_blkBytes_7 bzopen_or_bzdopen_blk_7 = true := by
  decide +kernel
private theorem bzopen_or_bzdopen_blk7_lift :
    (liftFnBlockFast bzopen_or_bzdopenBlockOffs bzopen_or_bzdopenHints 7 bzopen_or_bzdopen_blk_7 == some bzopen_or_bzdopen_ir_7) = true := by
  decide +kernel
private theorem bzopen_or_bzdopen_blk8_mach :
    checkFnMachBlockBytes bzopen_or_bzdopenAtom.relocs bzopen_or_bzdopen_blkBytes_8 bzopen_or_bzdopen_blk_8 = true := by
  decide +kernel
private theorem bzopen_or_bzdopen_blk8_lift :
    (liftFnBlockFast bzopen_or_bzdopenBlockOffs bzopen_or_bzdopenHints 8 bzopen_or_bzdopen_blk_8 == some bzopen_or_bzdopen_ir_8) = true := by
  decide +kernel
private theorem bzopen_or_bzdopen_blk9_mach :
    checkFnMachBlockBytes bzopen_or_bzdopenAtom.relocs bzopen_or_bzdopen_blkBytes_9 bzopen_or_bzdopen_blk_9 = true := by
  decide +kernel
private theorem bzopen_or_bzdopen_blk9_lift :
    (liftFnBlockFast bzopen_or_bzdopenBlockOffs bzopen_or_bzdopenHints 9 bzopen_or_bzdopen_blk_9 == some bzopen_or_bzdopen_ir_9) = true := by
  decide +kernel
private theorem bzopen_or_bzdopen_blk10_mach :
    checkFnMachBlockBytes bzopen_or_bzdopenAtom.relocs bzopen_or_bzdopen_blkBytes_10 bzopen_or_bzdopen_blk_10 = true := by
  decide +kernel
private theorem bzopen_or_bzdopen_blk10_lift :
    (liftFnBlockFast bzopen_or_bzdopenBlockOffs bzopen_or_bzdopenHints 10 bzopen_or_bzdopen_blk_10 == some bzopen_or_bzdopen_ir_10) = true := by
  decide +kernel
private theorem bzopen_or_bzdopen_blk11_mach :
    checkFnMachBlockBytes bzopen_or_bzdopenAtom.relocs bzopen_or_bzdopen_blkBytes_11 bzopen_or_bzdopen_blk_11 = true := by
  decide +kernel
private theorem bzopen_or_bzdopen_blk11_lift :
    (liftFnBlockFast bzopen_or_bzdopenBlockOffs bzopen_or_bzdopenHints 11 bzopen_or_bzdopen_blk_11 == some bzopen_or_bzdopen_ir_11) = true := by
  decide +kernel
private theorem bzopen_or_bzdopen_blk12_mach :
    checkFnMachBlockBytes bzopen_or_bzdopenAtom.relocs bzopen_or_bzdopen_blkBytes_12 bzopen_or_bzdopen_blk_12 = true := by
  decide +kernel
private theorem bzopen_or_bzdopen_blk12_lift :
    (liftFnBlockFast bzopen_or_bzdopenBlockOffs bzopen_or_bzdopenHints 12 bzopen_or_bzdopen_blk_12 == some bzopen_or_bzdopen_ir_12) = true := by
  decide +kernel
private theorem bzopen_or_bzdopen_blk13_mach :
    checkFnMachBlockBytes bzopen_or_bzdopenAtom.relocs bzopen_or_bzdopen_blkBytes_13 bzopen_or_bzdopen_blk_13 = true := by
  decide +kernel
private theorem bzopen_or_bzdopen_blk13_lift :
    (liftFnBlockFast bzopen_or_bzdopenBlockOffs bzopen_or_bzdopenHints 13 bzopen_or_bzdopen_blk_13 == some bzopen_or_bzdopen_ir_13) = true := by
  decide +kernel
private theorem bzopen_or_bzdopen_blk14_mach :
    checkFnMachBlockBytes bzopen_or_bzdopenAtom.relocs bzopen_or_bzdopen_blkBytes_14 bzopen_or_bzdopen_blk_14 = true := by
  decide +kernel
private theorem bzopen_or_bzdopen_blk14_lift :
    (liftFnBlockFast bzopen_or_bzdopenBlockOffs bzopen_or_bzdopenHints 14 bzopen_or_bzdopen_blk_14 == some bzopen_or_bzdopen_ir_14) = true := by
  decide +kernel
private theorem bzopen_or_bzdopen_blk15_mach :
    checkFnMachBlockBytes bzopen_or_bzdopenAtom.relocs bzopen_or_bzdopen_blkBytes_15 bzopen_or_bzdopen_blk_15 = true := by
  decide +kernel
private theorem bzopen_or_bzdopen_blk15_lift :
    (liftFnBlockFast bzopen_or_bzdopenBlockOffs bzopen_or_bzdopenHints 15 bzopen_or_bzdopen_blk_15 == some bzopen_or_bzdopen_ir_15) = true := by
  decide +kernel
private theorem bzopen_or_bzdopen_blk16_mach :
    checkFnMachBlockBytes bzopen_or_bzdopenAtom.relocs bzopen_or_bzdopen_blkBytes_16 bzopen_or_bzdopen_blk_16 = true := by
  decide +kernel
private theorem bzopen_or_bzdopen_blk16_lift :
    (liftFnBlockFast bzopen_or_bzdopenBlockOffs bzopen_or_bzdopenHints 16 bzopen_or_bzdopen_blk_16 == some bzopen_or_bzdopen_ir_16) = true := by
  decide +kernel
private theorem bzopen_or_bzdopen_blk17_mach :
    checkFnMachBlockBytes bzopen_or_bzdopenAtom.relocs bzopen_or_bzdopen_blkBytes_17 bzopen_or_bzdopen_blk_17 = true := by
  decide +kernel
private theorem bzopen_or_bzdopen_blk17_lift :
    (liftFnBlockFast bzopen_or_bzdopenBlockOffs bzopen_or_bzdopenHints 17 bzopen_or_bzdopen_blk_17 == some bzopen_or_bzdopen_ir_17) = true := by
  decide +kernel
private theorem bzopen_or_bzdopen_blk18_mach :
    checkFnMachBlockBytes bzopen_or_bzdopenAtom.relocs bzopen_or_bzdopen_blkBytes_18 bzopen_or_bzdopen_blk_18 = true := by
  decide +kernel
private theorem bzopen_or_bzdopen_blk18_lift :
    (liftFnBlockFast bzopen_or_bzdopenBlockOffs bzopen_or_bzdopenHints 18 bzopen_or_bzdopen_blk_18 == some bzopen_or_bzdopen_ir_18) = true := by
  decide +kernel
private theorem bzopen_or_bzdopen_blk19_mach :
    checkFnMachBlockBytes bzopen_or_bzdopenAtom.relocs bzopen_or_bzdopen_blkBytes_19 bzopen_or_bzdopen_blk_19 = true := by
  decide +kernel
private theorem bzopen_or_bzdopen_blk19_lift :
    (liftFnBlockFast bzopen_or_bzdopenBlockOffs bzopen_or_bzdopenHints 19 bzopen_or_bzdopen_blk_19 == some bzopen_or_bzdopen_ir_19) = true := by
  decide +kernel
private theorem bzopen_or_bzdopen_blk20_mach :
    checkFnMachBlockBytes bzopen_or_bzdopenAtom.relocs bzopen_or_bzdopen_blkBytes_20 bzopen_or_bzdopen_blk_20 = true := by
  decide +kernel
private theorem bzopen_or_bzdopen_blk20_lift :
    (liftFnBlockFast bzopen_or_bzdopenBlockOffs bzopen_or_bzdopenHints 20 bzopen_or_bzdopen_blk_20 == some bzopen_or_bzdopen_ir_20) = true := by
  decide +kernel
private theorem bzopen_or_bzdopen_blk21_mach :
    checkFnMachBlockBytes bzopen_or_bzdopenAtom.relocs bzopen_or_bzdopen_blkBytes_21 bzopen_or_bzdopen_blk_21 = true := by
  decide +kernel
private theorem bzopen_or_bzdopen_blk21_lift :
    (liftFnBlockFast bzopen_or_bzdopenBlockOffs bzopen_or_bzdopenHints 21 bzopen_or_bzdopen_blk_21 == some bzopen_or_bzdopen_ir_21) = true := by
  decide +kernel
private theorem bzopen_or_bzdopen_blk22_mach :
    checkFnMachBlockBytes bzopen_or_bzdopenAtom.relocs bzopen_or_bzdopen_blkBytes_22 bzopen_or_bzdopen_blk_22 = true := by
  decide +kernel
private theorem bzopen_or_bzdopen_blk22_lift :
    (liftFnBlockFast bzopen_or_bzdopenBlockOffs bzopen_or_bzdopenHints 22 bzopen_or_bzdopen_blk_22 == some bzopen_or_bzdopen_ir_22) = true := by
  decide +kernel
private theorem bzopen_or_bzdopen_blk23_mach :
    checkFnMachBlockBytes bzopen_or_bzdopenAtom.relocs bzopen_or_bzdopen_blkBytes_23 bzopen_or_bzdopen_blk_23 = true := by
  decide +kernel
private theorem bzopen_or_bzdopen_blk23_lift :
    (liftFnBlockFast bzopen_or_bzdopenBlockOffs bzopen_or_bzdopenHints 23 bzopen_or_bzdopen_blk_23 == some bzopen_or_bzdopen_ir_23) = true := by
  decide +kernel
private theorem bzopen_or_bzdopen_blk24_mach :
    checkFnMachBlockBytes bzopen_or_bzdopenAtom.relocs bzopen_or_bzdopen_blkBytes_24 bzopen_or_bzdopen_blk_24 = true := by
  decide +kernel
private theorem bzopen_or_bzdopen_blk24_lift :
    (liftFnBlockFast bzopen_or_bzdopenBlockOffs bzopen_or_bzdopenHints 24 bzopen_or_bzdopen_blk_24 == some bzopen_or_bzdopen_ir_24) = true := by
  decide +kernel
private theorem bzopen_or_bzdopen_blk25_mach :
    checkFnMachBlockBytes bzopen_or_bzdopenAtom.relocs bzopen_or_bzdopen_blkBytes_25 bzopen_or_bzdopen_blk_25 = true := by
  decide +kernel
private theorem bzopen_or_bzdopen_blk25_lift :
    (liftFnBlockFast bzopen_or_bzdopenBlockOffs bzopen_or_bzdopenHints 25 bzopen_or_bzdopen_blk_25 == some bzopen_or_bzdopen_ir_25) = true := by
  decide +kernel
private theorem bzopen_or_bzdopen_blk26_mach :
    checkFnMachBlockBytes bzopen_or_bzdopenAtom.relocs bzopen_or_bzdopen_blkBytes_26 bzopen_or_bzdopen_blk_26 = true := by
  decide +kernel
private theorem bzopen_or_bzdopen_blk26_lift :
    (liftFnBlockFast bzopen_or_bzdopenBlockOffs bzopen_or_bzdopenHints 26 bzopen_or_bzdopen_blk_26 == some bzopen_or_bzdopen_ir_26) = true := by
  decide +kernel
private theorem bzopen_or_bzdopen_blk27_mach :
    checkFnMachBlockBytes bzopen_or_bzdopenAtom.relocs bzopen_or_bzdopen_blkBytes_27 bzopen_or_bzdopen_blk_27 = true := by
  decide +kernel
private theorem bzopen_or_bzdopen_blk27_lift :
    (liftFnBlockFast bzopen_or_bzdopenBlockOffs bzopen_or_bzdopenHints 27 bzopen_or_bzdopen_blk_27 == some bzopen_or_bzdopen_ir_27) = true := by
  decide +kernel

theorem bzopen_or_bzdopen_decompiled :
    checkFnDecompiled bzopen_or_bzdopenAtom bzopen_or_bzdopenMachCFG bzopen_or_bzdopenHints bzopen_or_bzdopenIR = true :=
  checkFnDecompiled_of_perBlock bzopen_or_bzdopenChunks bzopen_or_bzdopenTail bzopen_or_bzdopenBlockOffs bzopen_or_bzdopen_meta_ok
    (ListForall2.append (.cons bzopen_or_bzdopen_blk0_mach (.cons bzopen_or_bzdopen_blk1_mach (.cons bzopen_or_bzdopen_blk2_mach (.cons bzopen_or_bzdopen_blk3_mach (.cons bzopen_or_bzdopen_blk4_mach (.cons bzopen_or_bzdopen_blk5_mach (.cons bzopen_or_bzdopen_blk6_mach (.cons bzopen_or_bzdopen_blk7_mach (.cons bzopen_or_bzdopen_blk8_mach (.cons bzopen_or_bzdopen_blk9_mach (.cons bzopen_or_bzdopen_blk10_mach (.cons bzopen_or_bzdopen_blk11_mach (.cons bzopen_or_bzdopen_blk12_mach (.cons bzopen_or_bzdopen_blk13_mach .nil)))))))))))))) (.cons bzopen_or_bzdopen_blk14_mach (.cons bzopen_or_bzdopen_blk15_mach (.cons bzopen_or_bzdopen_blk16_mach (.cons bzopen_or_bzdopen_blk17_mach (.cons bzopen_or_bzdopen_blk18_mach (.cons bzopen_or_bzdopen_blk19_mach (.cons bzopen_or_bzdopen_blk20_mach (.cons bzopen_or_bzdopen_blk21_mach (.cons bzopen_or_bzdopen_blk22_mach (.cons bzopen_or_bzdopen_blk23_mach (.cons bzopen_or_bzdopen_blk24_mach (.cons bzopen_or_bzdopen_blk25_mach (.cons bzopen_or_bzdopen_blk26_mach (.cons bzopen_or_bzdopen_blk27_mach .nil)))))))))))))))
    (ListForall2.append_zipIdx 14 (.cons bzopen_or_bzdopen_blk0_lift (.cons bzopen_or_bzdopen_blk1_lift (.cons bzopen_or_bzdopen_blk2_lift (.cons bzopen_or_bzdopen_blk3_lift (.cons bzopen_or_bzdopen_blk4_lift (.cons bzopen_or_bzdopen_blk5_lift (.cons bzopen_or_bzdopen_blk6_lift (.cons bzopen_or_bzdopen_blk7_lift (.cons bzopen_or_bzdopen_blk8_lift (.cons bzopen_or_bzdopen_blk9_lift (.cons bzopen_or_bzdopen_blk10_lift (.cons bzopen_or_bzdopen_blk11_lift (.cons bzopen_or_bzdopen_blk12_lift (.cons bzopen_or_bzdopen_blk13_lift .nil)))))))))))))) (.cons bzopen_or_bzdopen_blk14_lift (.cons bzopen_or_bzdopen_blk15_lift (.cons bzopen_or_bzdopen_blk16_lift (.cons bzopen_or_bzdopen_blk17_lift (.cons bzopen_or_bzdopen_blk18_lift (.cons bzopen_or_bzdopen_blk19_lift (.cons bzopen_or_bzdopen_blk20_lift (.cons bzopen_or_bzdopen_blk21_lift (.cons bzopen_or_bzdopen_blk22_lift (.cons bzopen_or_bzdopen_blk23_lift (.cons bzopen_or_bzdopen_blk24_lift (.cons bzopen_or_bzdopen_blk25_lift (.cons bzopen_or_bzdopen_blk26_lift (.cons bzopen_or_bzdopen_blk27_lift .nil)))))))))))))))

theorem bzopen_or_bzdopen_all64 : bzopen_or_bzdopenHints.allBlockIn64 = true := by
  decide +kernel

theorem bzopen_or_bzdopen_relocs_eq : bzopen_or_bzdopenAtom.relocs = [{ offset := 0x94, kind := .call26, target := .sym "__ctype_b_loc" false, addend := 0 }, { offset := 0xbc, kind := .call26, target := .sym "strlen" false, addend := 0 }, { offset := 0xd8, kind := .call26, target := .sym "strlen" false, addend := 0 }, { offset := 0xf0, kind := .call26, target := .sym "fdopen" false, addend := 0 }, { offset := 0x114, kind := .call26, target := .sym "fopen" false, addend := 0 }, { offset := 0x11c, kind := .adrpHi21, target := .sym "stdout" false, addend := 0 }, { offset := 0x120, kind := .addLo12, target := .sym "stdout" false, addend := 0 }, { offset := 0x128, kind := .adrpHi21, target := .sym "stdin" false, addend := 0 }, { offset := 0x12c, kind := .addLo12, target := .sym "stdin" false, addend := 0 }, { offset := 0x164, kind := .call26, target := .sym "BZ2_bzWriteOpen" false, addend := 0 }, { offset := 0x188, kind := .call26, target := .sym "BZ2_bzReadOpen" false, addend := 0 }, { offset := 0x190, kind := .adrpHi21, target := .sym "stdin" false, addend := 0 }, { offset := 0x194, kind := .ldst64Lo12, target := .sym "stdin" false, addend := 0 }, { offset := 0x1a0, kind := .adrpHi21, target := .sym "stdout" false, addend := 0 }, { offset := 0x1a4, kind := .ldst64Lo12, target := .sym "stdout" false, addend := 0 }, { offset := 0x1b4, kind := .call26, target := .sym "fclose" false, addend := 0 }] := rfl

-- Call/tail-call relocation offsets by target:
--   .sym "BZ2_bzReadOpen" false => [0x188]
--   .sym "BZ2_bzWriteOpen" false => [0x164]
--   .sym "__ctype_b_loc" false => [0x94]
--   .sym "fclose" false => [0x1b4]
--   .sym "fdopen" false => [0xf0]
--   .sym "fopen" false => [0x114]
--   .sym "strlen" false => [0xbc, 0xd8]
theorem bzopen_or_bzdopen_noVen (pl : LinkPlacement) {sym : TargetRef}
    (hven : ∀ off ∈ [0x94, 0xbc, 0xd8, 0xf0, 0x114, 0x164, 0x188, 0x1b4], pl.veneerAt bzopen_or_bzdopenAtom.id off = none) :
    ∀ r ∈ bzopen_or_bzdopenAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt bzopen_or_bzdopenAtom.id r.offset = none := by
  intro r hr hkind _
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hall : (bzopen_or_bzdopenAtom.relocs.all fun r =>
      !(r.kind == .call26 || r.kind == .jump26) || ([0x94, 0xbc, 0xd8, 0xf0, 0x114, 0x164, 0x188, 0x1b4].contains r.offset)) = true := by
    decide +kernel
  have hmem := List.all_eq_true.mp hall r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h] at hnot
  · exact hcon

theorem bzopen_or_bzdopen_noVen_at (pl : LinkPlacement) {sym : TargetRef} (offs : List Nat)
    (hven : ∀ off ∈ offs, pl.veneerAt bzopen_or_bzdopenAtom.id off = none)
    (hoffs : (bzopen_or_bzdopenAtom.relocs.all fun r =>
      !((r.kind == .call26 || r.kind == .jump26) && (r.target == sym)) || offs.contains r.offset) = true := by decide +kernel) :
    ∀ r ∈ bzopen_or_bzdopenAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt bzopen_or_bzdopenAtom.id r.offset = none := by
  intro r hr hkind hsym
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hmem := List.all_eq_true.mp hoffs r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h, hsym] at hnot
  · exact hcon

end Bzip2ProofLib.Decomp.bzopen_or_bzdopen
