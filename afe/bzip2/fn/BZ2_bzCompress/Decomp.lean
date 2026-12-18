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
# Decompiled `LowIR` + Translation Certificate for `bzCompress` (`.text.BZ2_bzCompress`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Bzip2ProofLib.Decomp.BZ2_bzCompress

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift Bzip2ProofLib.Atoms.Bzlib

-- SymId 0: atom:handle_compressAtomId (1 args -> 1 rets)
-- SymId 1: atom:isempty_RLAtomId (1 args -> 1 rets)

private def bzCompress_blkBytes_0 : List (BitVec 8) :=
  [0xc0#8, 0x01#8, 0x00#8, 0xb4#8]

@[expose] def bzCompress_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 0#5) 0x38#64 } }

private def bzCompress_blkBytes_1 : List (BitVec 8) :=
  [0xfd#8, 0x7b#8, 0xbe#8, 0xa9#8, 0xf3#8, 0x0b#8, 0x00#8, 0xf9#8, 0x13#8, 0x18#8, 0x40#8, 0xf9#8, 0xe8#8, 0x03#8, 0x00#8, 0xaa#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0x93#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def bzCompress_blk_1 : FnMachBlock :=
  { startOff := 4,
    insts := [
      { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex (.sp) 0xffffffffffffffe0#64) },
      { inst := .str .X64 (.gpr 19#5) (.Offset (.sp) 0x10#64) },
      { inst := .ldr .W64 .X64 false (.gpr 19#5) (.Offset (.gpr 0#5) 0x30#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 8#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 29#5) (.sp) 0#12 false }
    ],
    term := some { inst := .cbz .W64 false (.gpr 19#5) 0x10#64 } }

private def bzCompress_blkBytes_2 : List (BitVec 8) :=
  [0x69#8, 0x02#8, 0x40#8, 0xf9#8, 0x3f#8, 0x01#8, 0x08#8, 0xeb#8, 0xe0#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def bzCompress_blk_2 : FnMachBlock :=
  { startOff := 28,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 19#5) 0x0#64) },
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 9#5) (.gpr 8#5) .LSL 0 }
    ],
    term := some { inst := .bCond .EQ 0x1c#64 } }

private def bzCompress_blkBytes_3 : List (BitVec 8) :=
  [0x20#8, 0x00#8, 0x80#8, 0x12#8]

@[expose] def bzCompress_blk_3 : FnMachBlock :=
  { startOff := 40,
    insts := [
      { inst := .moveWide .W32 .MOVN (.gpr 0#5) 0x1#16 0 }
    ],
    term := none }

private def bzCompress_blkBytes_4 : List (BitVec 8) :=
  [0xf3#8, 0x0b#8, 0x40#8, 0xf9#8, 0xfd#8, 0x7b#8, 0xc2#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def bzCompress_blk_4 : FnMachBlock :=
  { startOff := 44,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 19#5) (.Offset (.sp) 0x10#64) },
      { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex (.sp) 0x20#64) }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

private def bzCompress_blkBytes_5 : List (BitVec 8) :=
  [0x20#8, 0x00#8, 0x80#8, 0x12#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def bzCompress_blk_5 : FnMachBlock :=
  { startOff := 56,
    insts := [
      { inst := .moveWide .W32 .MOVN (.gpr 0#5) 0x1#16 0 }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

private def bzCompress_blkBytes_6 : List (BitVec 8) :=
  [0x6a#8, 0x0a#8, 0x40#8, 0xb9#8, 0xe0#8, 0x03#8, 0x1f#8, 0x2a#8, 0x05#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def bzCompress_blk_6 : FnMachBlock :=
  { startOff := 64,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 19#5) 0x8#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 0#5) (.xzr) (.xzr) .LSL 0 }
    ],
    term := some { inst := .b 0x14#64 } }

private def bzCompress_blkBytes_7 : List (BitVec 8) :=
  [0x6a#8, 0x00#8, 0x80#8, 0x52#8]

@[expose] def bzCompress_blk_7 : FnMachBlock :=
  { startOff := 76,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 10#5) 0x3#16 0 }
    ],
    term := none }

private def bzCompress_blkBytes_8 : List (BitVec 8) :=
  [0x0b#8, 0x09#8, 0x40#8, 0xb9#8, 0x6a#8, 0x0a#8, 0x00#8, 0xb9#8, 0x6b#8, 0x12#8, 0x00#8, 0xb9#8]

@[expose] def bzCompress_blk_8 : FnMachBlock :=
  { startOff := 80,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.gpr 8#5) 0x8#64) },
      { inst := .str .W32 (.gpr 10#5) (.Offset (.gpr 19#5) 0x8#64) },
      { inst := .str .W32 (.gpr 11#5) (.Offset (.gpr 19#5) 0x10#64) }
    ],
    term := none }

private def bzCompress_blkBytes_9 : List (BitVec 8) :=
  [0x5f#8, 0x09#8, 0x00#8, 0x71#8, 0xe1#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def bzCompress_blk_9 : FnMachBlock :=
  { startOff := 92,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 10#5) 2#12 false }
    ],
    term := some { inst := .bCond .NE 0x1c#64 } }

private def bzCompress_blkBytes_10 : List (BitVec 8) :=
  [0x3f#8, 0x04#8, 0x00#8, 0x71#8, 0x20#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def bzCompress_blk_10 : FnMachBlock :=
  { startOff := 100,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 1#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0xffffffffffffffe4#64 } }

private def bzCompress_blkBytes_11 : List (BitVec 8) :=
  [0x3f#8, 0x08#8, 0x00#8, 0x71#8, 0xa1#8, 0x04#8, 0x00#8, 0x54#8]

@[expose] def bzCompress_blk_11 : FnMachBlock :=
  { startOff := 108,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 1#5) 2#12 false }
    ],
    term := some { inst := .bCond .NE 0x94#64 } }

private def bzCompress_blkBytes_12 : List (BitVec 8) :=
  [0x8a#8, 0x00#8, 0x80#8, 0x52#8, 0xf6#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def bzCompress_blk_12 : FnMachBlock :=
  { startOff := 116,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 10#5) 0x4#16 0 }
    ],
    term := some { inst := .b 0xffffffffffffffd8#64 } }

private def bzCompress_blkBytes_13 : List (BitVec 8) :=
  [0x5f#8, 0x05#8, 0x00#8, 0x71#8, 0xe0#8, 0x03#8, 0x00#8, 0x54#8]

@[expose] def bzCompress_blk_13 : FnMachBlock :=
  { startOff := 124,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0x7c#64 } }

private def bzCompress_blkBytes_14 : List (BitVec 8) :=
  [0x5f#8, 0x0d#8, 0x00#8, 0x71#8, 0x20#8, 0x02#8, 0x00#8, 0x54#8]

@[expose] def bzCompress_blk_14 : FnMachBlock :=
  { startOff := 132,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 10#5) 3#12 false }
    ],
    term := some { inst := .bCond .EQ 0x44#64 } }

private def bzCompress_blkBytes_15 : List (BitVec 8) :=
  [0x5f#8, 0x11#8, 0x00#8, 0x71#8, 0xe1#8, 0xfc#8, 0xff#8, 0x54#8]

@[expose] def bzCompress_blk_15 : FnMachBlock :=
  { startOff := 140,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 10#5) 4#12 false }
    ],
    term := some { inst := .bCond .NE 0xffffffffffffff9c#64 } }

private def bzCompress_blkBytes_16 : List (BitVec 8) :=
  [0x3f#8, 0x08#8, 0x00#8, 0x71#8, 0x21#8, 0x03#8, 0x00#8, 0x54#8]

@[expose] def bzCompress_blk_16 : FnMachBlock :=
  { startOff := 148,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 1#5) 2#12 false }
    ],
    term := some { inst := .bCond .NE 0x64#64 } }

private def bzCompress_blkBytes_17 : List (BitVec 8) :=
  [0x6a#8, 0x12#8, 0x40#8, 0xb9#8, 0x29#8, 0x09#8, 0x40#8, 0xb9#8, 0x5f#8, 0x01#8, 0x09#8, 0x6b#8, 0xa1#8, 0x02#8, 0x00#8, 0x54#8]

@[expose] def bzCompress_blk_17 : FnMachBlock :=
  { startOff := 156,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 19#5) 0x10#64) },
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.Offset (.gpr 9#5) 0x8#64) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 10#5) (.gpr 9#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0x54#64 } }

private def bzCompress_blkBytes_18 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x08#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x1f#8, 0x1c#8, 0x00#8, 0x72#8, 0x20#8, 0x02#8, 0x00#8, 0x54#8]

@[expose] def bzCompress_blk_18 : FnMachBlock :=
  { startOff := 172,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 8#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.atom handle_compressAtomId 0) 1 1 },
      { inst := .logicalImm .W32 .ANDS (.xzr) (.gpr 0#5) 0xff000000ff#64 }
    ],
    term := some { inst := .bCond .EQ 0x44#64 } }

private def bzCompress_blkBytes_19 : List (BitVec 8) :=
  [0x68#8, 0x12#8, 0x40#8, 0xb9#8, 0x88#8, 0x04#8, 0x00#8, 0x34#8]

@[expose] def bzCompress_blk_19 : FnMachBlock :=
  { startOff := 188,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x10#64) }
    ],
    term := some { inst := .cbz .W32 false (.gpr 8#5) 0x90#64 } }

private def bzCompress_blkBytes_20 : List (BitVec 8) :=
  [0x60#8, 0x00#8, 0x80#8, 0x52#8, 0xd9#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def bzCompress_blk_20 : FnMachBlock :=
  { startOff := 196,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 0#5) 0x3#16 0 }
    ],
    term := some { inst := .b 0xffffffffffffff64#64 } }

private def bzCompress_blkBytes_21 : List (BitVec 8) :=
  [0x3f#8, 0x04#8, 0x00#8, 0x71#8, 0x61#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def bzCompress_blk_21 : FnMachBlock :=
  { startOff := 204,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 1#5) 1#12 false }
    ],
    term := some { inst := .bCond .NE 0x2c#64 } }

private def bzCompress_blkBytes_22 : List (BitVec 8) :=
  [0x6a#8, 0x12#8, 0x40#8, 0xb9#8, 0x29#8, 0x09#8, 0x40#8, 0xb9#8, 0x5f#8, 0x01#8, 0x09#8, 0x6b#8, 0xe1#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def bzCompress_blk_22 : FnMachBlock :=
  { startOff := 212,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 19#5) 0x10#64) },
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.Offset (.gpr 9#5) 0x8#64) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 10#5) (.gpr 9#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0x1c#64 } }

private def bzCompress_blkBytes_23 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x08#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x68#8, 0x12#8, 0x40#8, 0xb9#8, 0xa8#8, 0x01#8, 0x00#8, 0x34#8]

@[expose] def bzCompress_blk_23 : FnMachBlock :=
  { startOff := 228,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 8#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.atom handle_compressAtomId 0) 1 1 },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x10#64) }
    ],
    term := some { inst := .cbz .W32 false (.gpr 8#5) 0x34#64 } }

private def bzCompress_blkBytes_24 : List (BitVec 8) :=
  [0x40#8, 0x00#8, 0x80#8, 0x52#8, 0xcd#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def bzCompress_blk_24 : FnMachBlock :=
  { startOff := 244,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 0#5) 0x2#16 0 }
    ],
    term := some { inst := .b 0xffffffffffffff34#64 } }

private def bzCompress_blkBytes_25 : List (BitVec 8) :=
  [0x00#8, 0x00#8, 0x80#8, 0x12#8, 0xcb#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def bzCompress_blk_25 : FnMachBlock :=
  { startOff := 252,
    insts := [
      { inst := .moveWide .W32 .MOVN (.gpr 0#5) 0x0#16 0 }
    ],
    term := some { inst := .b 0xffffffffffffff2c#64 } }

private def bzCompress_blkBytes_26 : List (BitVec 8) :=
  [0x20#8, 0x00#8, 0x80#8, 0x12#8, 0x21#8, 0xf9#8, 0xff#8, 0x35#8]

@[expose] def bzCompress_blk_26 : FnMachBlock :=
  { startOff := 260,
    insts := [
      { inst := .moveWide .W32 .MOVN (.gpr 0#5) 0x1#16 0 }
    ],
    term := some { inst := .cbz .W32 true (.gpr 1#5) 0xffffffffffffff24#64 } }

private def bzCompress_blkBytes_27 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x08#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x28#8, 0x00#8, 0x80#8, 0x12#8, 0x1f#8, 0x1c#8, 0x00#8, 0x72#8, 0x00#8, 0x01#8, 0x88#8, 0x5a#8, 0xc3#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def bzCompress_blk_27 : FnMachBlock :=
  { startOff := 268,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 8#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.atom handle_compressAtomId 0) 1 1 },
      { inst := .moveWide .W32 .MOVN (.gpr 8#5) 0x1#16 0 },
      { inst := .logicalImm .W32 .ANDS (.xzr) (.gpr 0#5) 0xff000000ff#64 },
      { inst := .condSelect .W32 .CSINV (.gpr 0#5) (.gpr 8#5) (.gpr 8#5) .EQ }
    ],
    term := some { inst := .b 0xffffffffffffff0c#64 } }

private def bzCompress_blkBytes_28 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x1f#8, 0x1c#8, 0x00#8, 0x72#8, 0x20#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def bzCompress_blk_28 : FnMachBlock :=
  { startOff := 292,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 1 (.atom isempty_RLAtomId 0) 1 1 },
      { inst := .logicalImm .W32 .ANDS (.xzr) (.gpr 0#5) 0xff000000ff#64 }
    ],
    term := some { inst := .bCond .EQ 0xffffffffffffffc4#64 } }

private def bzCompress_blkBytes_29 : List (BitVec 8) :=
  [0x69#8, 0xa2#8, 0x4e#8, 0x29#8, 0x40#8, 0x00#8, 0x80#8, 0x52#8, 0x1f#8, 0x01#8, 0x09#8, 0x6b#8, 0x6b#8, 0xf7#8, 0xff#8, 0x54#8]

@[expose] def bzCompress_blk_29 : FnMachBlock :=
  { startOff := 308,
    insts := [
      { inst := .ldp .W32 false (.gpr 9#5) (.gpr 8#5) (.Offset (.gpr 19#5) 0x74#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 0#5) 0x2#16 0 },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 8#5) (.gpr 9#5) .LSL 0 }
    ],
    term := some { inst := .bCond .LT 0xfffffffffffffeec#64 } }

private def bzCompress_blkBytes_30 : List (BitVec 8) :=
  [0x60#8, 0x0a#8, 0x00#8, 0xb9#8, 0x20#8, 0x00#8, 0x80#8, 0x52#8, 0xb8#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def bzCompress_blk_30 : FnMachBlock :=
  { startOff := 324,
    insts := [
      { inst := .str .W32 (.gpr 0#5) (.Offset (.gpr 19#5) 0x8#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 0#5) 0x1#16 0 }
    ],
    term := some { inst := .b 0xfffffffffffffee0#64 } }

private def bzCompress_blkBytes_31 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x1f#8, 0x1c#8, 0x00#8, 0x72#8, 0x40#8, 0xfb#8, 0xff#8, 0x54#8]

@[expose] def bzCompress_blk_31 : FnMachBlock :=
  { startOff := 336,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 1 (.atom isempty_RLAtomId 0) 1 1 },
      { inst := .logicalImm .W32 .ANDS (.xzr) (.gpr 0#5) 0xff000000ff#64 }
    ],
    term := some { inst := .bCond .EQ 0xffffffffffffff68#64 } }

private def bzCompress_blkBytes_32 : List (BitVec 8) :=
  [0x69#8, 0xa2#8, 0x4e#8, 0x29#8, 0x1f#8, 0x01#8, 0x09#8, 0x6b#8, 0xeb#8, 0xfa#8, 0xff#8, 0x54#8]

@[expose] def bzCompress_blk_32 : FnMachBlock :=
  { startOff := 352,
    insts := [
      { inst := .ldp .W32 false (.gpr 9#5) (.gpr 8#5) (.Offset (.gpr 19#5) 0x74#64) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 8#5) (.gpr 9#5) .LSL 0 }
    ],
    term := some { inst := .bCond .LT 0xffffffffffffff5c#64 } }

private def bzCompress_blkBytes_33 : List (BitVec 8) :=
  [0x28#8, 0x00#8, 0x80#8, 0x52#8, 0x80#8, 0x00#8, 0x80#8, 0x52#8, 0x68#8, 0x0a#8, 0x00#8, 0xb9#8, 0xad#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def bzCompress_blk_33 : FnMachBlock :=
  { startOff := 364,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x1#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 0#5) 0x4#16 0 },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 19#5) 0x8#64) }
    ],
    term := some { inst := .b 0xfffffffffffffeb4#64 } }

@[expose] def bzCompressMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [(.atom handle_compressAtomId 0, 1, 1), (.atom isempty_RLAtomId 0, 1, 1)],
    blocks := (List.append (List.append [bzCompress_blk_0, bzCompress_blk_1, bzCompress_blk_2, bzCompress_blk_3, bzCompress_blk_4, bzCompress_blk_5, bzCompress_blk_6, bzCompress_blk_7] [bzCompress_blk_8, bzCompress_blk_9, bzCompress_blk_10, bzCompress_blk_11, bzCompress_blk_12, bzCompress_blk_13, bzCompress_blk_14, bzCompress_blk_15, bzCompress_blk_16]) (List.append [bzCompress_blk_17, bzCompress_blk_18, bzCompress_blk_19, bzCompress_blk_20, bzCompress_blk_21, bzCompress_blk_22, bzCompress_blk_23, bzCompress_blk_24] [bzCompress_blk_25, bzCompress_blk_26, bzCompress_blk_27, bzCompress_blk_28, bzCompress_blk_29, bzCompress_blk_30, bzCompress_blk_31, bzCompress_blk_32, bzCompress_blk_33])) }

@[expose] def bzCompress_blockIns_c0 : List FnBlockInHint := [
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64)], hasFlags := false },
  { spOff := (-32), symLocs := [(.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 8#5, .i64), (.gpr 1#5, .i64)], hasFlags := false },
  { spOff := (-32), symLocs := [(.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x19)], ssaLocs := [], hasFlags := false },
  { spOff := (-32), symLocs := [(.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [], hasFlags := false },
  { spOff := (-32), symLocs := [(.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 1#5, .i64), (.gpr 8#5, .i64), (.gpr 9#5, .i64)], hasFlags := false },
  { spOff := (-32), symLocs := [(.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 19#5, .i64), (.gpr 1#5, .i64), (.gpr 0#5, .i64), (.gpr 9#5, .i64)], hasFlags := false },
  { spOff := (-32), symLocs := [(.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 19#5, .i64), (.gpr 10#5, .i64), (.gpr 1#5, .i64), (.gpr 0#5, .i64), (.gpr 9#5, .i64)], hasFlags := false },
  { spOff := (-32), symLocs := [(.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x19)], ssaLocs := [(.gpr 10#5, .i64), (.gpr 1#5, .i64), (.gpr 0#5, .i64), (.gpr 8#5, .i64), (.gpr 19#5, .i64), (.gpr 9#5, .i64)], hasFlags := false },
  { spOff := (-32), symLocs := [(.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x19)], ssaLocs := [(.gpr 1#5, .i64), (.gpr 8#5, .i64), (.gpr 19#5, .i64), (.gpr 0#5, .i64), (.gpr 9#5, .i64)], hasFlags := false },
  { spOff := (-32), symLocs := [(.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x19)], ssaLocs := [(.gpr 1#5, .i64), (.gpr 0#5, .i64), (.gpr 8#5, .i64), (.gpr 19#5, .i64), (.gpr 9#5, .i64)], hasFlags := false },
  { spOff := (-32), symLocs := [(.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 19#5, .i64), (.gpr 1#5, .i64), (.gpr 0#5, .i64), (.gpr 9#5, .i64)], hasFlags := false },
  { spOff := (-32), symLocs := [(.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x19)], ssaLocs := [(.gpr 10#5, .i64), (.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 19#5, .i64), (.gpr 9#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
  { spOff := (-32), symLocs := [(.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x19)], ssaLocs := [(.gpr 10#5, .i64), (.gpr 1#5, .i64), (.gpr 19#5, .i64), (.gpr 9#5, .i64), (.gpr 0#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
  { spOff := (-32), symLocs := [(.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x19)], ssaLocs := [(.gpr 10#5, .i64), (.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 19#5, .i64), (.gpr 9#5, .i64), (.gpr 8#5, .i64)], hasFlags := false }
]

@[expose] def bzCompress_blockIns_c1 : List FnBlockInHint := [
  { spOff := (-32), symLocs := [(.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x19)], ssaLocs := [(.gpr 1#5, .i64), (.gpr 19#5, .i64), (.gpr 9#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
  { spOff := (-32), symLocs := [(.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 9#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
  { spOff := (-32), symLocs := [(.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-32), symLocs := [(.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-32), symLocs := [(.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x19)], ssaLocs := [], hasFlags := false },
  { spOff := (-32), symLocs := [(.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x19)], ssaLocs := [(.gpr 1#5, .i64), (.gpr 19#5, .i64), (.gpr 9#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
  { spOff := (-32), symLocs := [(.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 9#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
  { spOff := (-32), symLocs := [(.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-32), symLocs := [(.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x19)], ssaLocs := [], hasFlags := false },
  { spOff := (-32), symLocs := [(.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x19)], ssaLocs := [], hasFlags := false },
  { spOff := (-32), symLocs := [(.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x19)], ssaLocs := [(.gpr 1#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
  { spOff := (-32), symLocs := [(.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64)], hasFlags := false },
  { spOff := (-32), symLocs := [(.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-32), symLocs := [(.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-32), symLocs := [(.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
  { spOff := (-32), symLocs := [(.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64)], hasFlags := false }
]

@[expose] def bzCompress_blockIns_c2 : List FnBlockInHint := [
  { spOff := (-32), symLocs := [(.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-32), symLocs := [(.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64)], hasFlags := false }
]

@[expose] def bzCompressHints : FnHints :=
  { layout := {
      frameSize := 32,
      maxCalleeStack := 0,
      regions := [.slot 0 0 8, .slot 1 8 8, .slot 2 16 8, .pad 24 8] },
    blockIns := (List.append bzCompress_blockIns_c0 (List.append bzCompress_blockIns_c1 bzCompress_blockIns_c2)),
    retRegs := [(.gpr 0#5, .i64)] }

-- Block 0 (%0=x0, %1=x1)
@[expose] def bzCompress_ir_0 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 1) 5 [] 1 [1, 0] }

-- Block 1 (%0=x0, %1=x1)
@[expose] def bzCompress_ir_1 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x30#64) [],  -- %2
      .pure .add64 [2, 0],  -- %3
      .load .X64 false true 0,  -- %4
      .pure (.const64 0x0#64) [],  -- %5
      .pure .or64 [0, 5]  -- %6
    ],
    term := .condBr (.eqZero64 2) 3 [] 2 [2, 0, 5] }

-- Block 2 (%0=x19, %1=x8, %2=x1)
@[expose] def bzCompress_ir_2 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .load .X64 false true 2,  -- %3
      .pure .sub64 [0, 2],  -- %4
      .pure .subFlags64 [1, 3]  -- %5
    ],
    term := .condBr (.flags .EQ 0) 6 [5, 3, 4, 2] 3 [] }

-- Block 3 (no params)
@[expose] def bzCompress_ir_3 : BasicBlock :=
  { params := [],
    ops := [
      .pure (.const32 0xfffffffe#32) [],  -- %0
      .pure .zext32to64 [0]  -- %1
    ],
    term := .jump 4 [0] }

-- Block 4 (%0=x0)
@[expose] def bzCompress_ir_4 : BasicBlock :=
  { params := [.i64],
    ops := [
    ],
    term := .ret [0] }

-- Block 5 (no params)
@[expose] def bzCompress_ir_5 : BasicBlock :=
  { params := [],
    ops := [
      .pure (.const32 0xfffffffe#32) [],  -- %0
      .pure .zext32to64 [0]  -- %1
    ],
    term := .ret [0] }

-- Block 6 (%0=x19, %1=x1, %2=x8, %3=x9)
@[expose] def bzCompress_ir_6 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x8#64) [],  -- %4
      .pure .add64 [4, 0],  -- %5
      .load .W32 false false 0,  -- %6
      .pure (.const32 0x0#32) [],  -- %7
      .pure (.const32 0x0#32) [],  -- %8
      .pure .or32 [1, 0],  -- %9
      .pure .zext32to64 [3],  -- %10
      .pure .zext32to64 [1]  -- %11
    ],
    term := .jump 9 [1, 10, 0, 9, 11, 8] }

-- Block 7 (%0=x8, %1=x19, %2=x1, %3=x0, %4=x9)
@[expose] def bzCompress_ir_7 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x3#32) [],  -- %5
      .pure .zext32to64 [0]  -- %6
    ],
    term := .jump 8 [6, 5, 0, 4, 3, 2] }

-- Block 8 (%0=x8, %1=x19, %2=x10, %3=x1, %4=x0, %5=x9)
@[expose] def bzCompress_ir_8 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x8#64) [],  -- %6
      .pure .add64 [6, 0],  -- %7
      .load .W32 false false 0,  -- %8
      .pure (.const64 0x8#64) [],  -- %9
      .pure .add64 [8, 0],  -- %10
      .pure .trunc64to32 [8],  -- %11
      .store .W32 1 0,  -- effect
      .pure (.const64 0x10#64) [],  -- %12
      .pure .add64 [11, 0],  -- %13
      .store .W32 0 5  -- effect
    ],
    term := .jump 9 [11, 10, 9, 13, 12, 8] }

-- Block 9 (%0=x10, %1=x1, %2=x0, %3=x8, %4=x19, %5=x9)
@[expose] def bzCompress_ir_9 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [5],  -- %6
      .pure (.const32 0x2#32) [],  -- %7
      .pure .sub32 [1, 0],  -- %8
      .pure .subFlags32 [2, 1]  -- %9
    ],
    term := .condBr (.flags .NE 0) 13 [9, 7, 8, 5, 4, 6] 10 [8, 6, 5, 7, 4] }

-- Block 10 (%0=x1, %1=x8, %2=x19, %3=x0, %4=x9)
@[expose] def bzCompress_ir_10 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [4],  -- %5
      .pure (.const32 0x1#32) [],  -- %6
      .pure .sub32 [1, 0],  -- %7
      .pure .subFlags32 [2, 1]  -- %8
    ],
    term := .condBr (.flags .EQ 0) 7 [7, 6, 8, 5, 4] 11 [8, 5, 7, 6, 4] }

-- Block 11 (%0=x1, %1=x0, %2=x8, %3=x19, %4=x9)
@[expose] def bzCompress_ir_11 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [4],  -- %5
      .pure (.const32 0x2#32) [],  -- %6
      .pure .sub32 [1, 0],  -- %7
      .pure .subFlags32 [2, 1]  -- %8
    ],
    term := .condBr (.flags .NE 0) 26 [8, 6] 12 [6, 5, 8, 7, 4] }

-- Block 12 (%0=x8, %1=x19, %2=x1, %3=x0, %4=x9)
@[expose] def bzCompress_ir_12 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x4#32) [],  -- %5
      .pure .zext32to64 [0]  -- %6
    ],
    term := .jump 8 [6, 5, 0, 4, 3, 2] }

-- Block 13 (%0=x10, %1=x0, %2=x1, %3=x19, %4=x9, %5=x8)
@[expose] def bzCompress_ir_13 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [5],  -- %6
      .pure (.const32 0x1#32) [],  -- %7
      .pure .sub32 [1, 0],  -- %8
      .pure .subFlags32 [2, 1]  -- %9
    ],
    term := .condBr (.flags .EQ 0) 25 [] 14 [9, 7, 6, 5, 8, 4] }

-- Block 14 (%0=x10, %1=x1, %2=x19, %3=x9, %4=x0, %5=x8)
@[expose] def bzCompress_ir_14 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [5],  -- %6
      .pure (.const32 0x3#32) [],  -- %7
      .pure .sub32 [1, 0],  -- %8
      .pure .subFlags32 [2, 1]  -- %9
    ],
    term := .condBr (.flags .EQ 0) 21 [8, 7, 6, 4] 15 [9, 5, 8, 7, 6, 4] }

-- Block 15 (%0=x10, %1=x0, %2=x1, %3=x19, %4=x9, %5=x8)
@[expose] def bzCompress_ir_15 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [5],  -- %6
      .pure (.const32 0x4#32) [],  -- %7
      .pure .sub32 [1, 0],  -- %8
      .pure .subFlags32 [2, 1]  -- %9
    ],
    term := .condBr (.flags .NE 0) 4 [8] 16 [7, 6, 5, 4] }

-- Block 16 (%0=x1, %1=x19, %2=x9, %3=x8)
@[expose] def bzCompress_ir_16 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [3],  -- %4
      .pure (.const32 0x2#32) [],  -- %5
      .pure .sub32 [1, 0],  -- %6
      .pure .subFlags32 [2, 1]  -- %7
    ],
    term := .condBr (.flags .NE 0) 25 [] 17 [6, 5, 4] }

-- Block 17 (%0=x19, %1=x9, %2=x8)
@[expose] def bzCompress_ir_17 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0x10#64) [],  -- %3
      .pure .add64 [3, 0],  -- %4
      .load .W32 false false 0,  -- %5
      .pure (.const64 0x8#64) [],  -- %6
      .pure .add64 [5, 0],  -- %7
      .load .W32 false false 0,  -- %8
      .pure .sub32 [3, 0],  -- %9
      .pure .subFlags32 [4, 1]  -- %10
    ],
    term := .condBr (.flags .NE 0) 25 [] 18 [8, 10] }

-- Block 18 (%0=x8, %1=x19)
@[expose] def bzCompress_ir_18 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %2
      .pure .or64 [0, 2],  -- %3
      .call 0 [0] 1,  -- %4
      .pure .trunc64to32 [0],  -- %5
      .pure (.const32 0xff#32) [],  -- %6
      .pure .and32 [1, 0],  -- %7
      .pure .andFlags32 [2, 1]  -- %8
    ],
    term := .condBr (.flags .EQ 0) 25 [] 19 [7] }

-- Block 19 (%0=x19)
@[expose] def bzCompress_ir_19 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const64 0x10#64) [],  -- %1
      .pure .add64 [1, 0],  -- %2
      .load .W32 false false 0  -- %3
    ],
    term := .condBr (.eqZero32 0) 31 [3] 20 [] }

-- Block 20 (no params)
@[expose] def bzCompress_ir_20 : BasicBlock :=
  { params := [],
    ops := [
      .pure (.const32 0x3#32) [],  -- %0
      .pure .zext32to64 [0]  -- %1
    ],
    term := .jump 4 [0] }

-- Block 21 (%0=x1, %1=x19, %2=x9, %3=x8)
@[expose] def bzCompress_ir_21 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [3],  -- %4
      .pure (.const32 0x1#32) [],  -- %5
      .pure .sub32 [1, 0],  -- %6
      .pure .subFlags32 [2, 1]  -- %7
    ],
    term := .condBr (.flags .NE 0) 25 [] 22 [6, 5, 4] }

-- Block 22 (%0=x19, %1=x9, %2=x8)
@[expose] def bzCompress_ir_22 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0x10#64) [],  -- %3
      .pure .add64 [3, 0],  -- %4
      .load .W32 false false 0,  -- %5
      .pure (.const64 0x8#64) [],  -- %6
      .pure .add64 [5, 0],  -- %7
      .load .W32 false false 0,  -- %8
      .pure .sub32 [3, 0],  -- %9
      .pure .subFlags32 [4, 1]  -- %10
    ],
    term := .condBr (.flags .NE 0) 25 [] 23 [8, 10] }

-- Block 23 (%0=x8, %1=x19)
@[expose] def bzCompress_ir_23 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %2
      .pure .or64 [0, 2],  -- %3
      .call 0 [0] 1,  -- %4
      .pure (.const64 0x10#64) [],  -- %5
      .pure .add64 [4, 0],  -- %6
      .load .W32 false false 0  -- %7
    ],
    term := .condBr (.eqZero32 0) 28 [6] 24 [] }

-- Block 24 (no params)
@[expose] def bzCompress_ir_24 : BasicBlock :=
  { params := [],
    ops := [
      .pure (.const32 0x2#32) [],  -- %0
      .pure .zext32to64 [0]  -- %1
    ],
    term := .jump 4 [0] }

-- Block 25 (no params)
@[expose] def bzCompress_ir_25 : BasicBlock :=
  { params := [],
    ops := [
      .pure (.const32 0xffffffff#32) [],  -- %0
      .pure .zext32to64 [0]  -- %1
    ],
    term := .jump 4 [0] }

-- Block 26 (%0=x1, %1=x8)
@[expose] def bzCompress_ir_26 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const32 0xfffffffe#32) [],  -- %2
      .pure .trunc64to32 [2],  -- %3
      .pure .zext32to64 [1]  -- %4
    ],
    term := .condBr (.neZero32 1) 4 [0] 27 [3] }

-- Block 27 (%0=x8)
@[expose] def bzCompress_ir_27 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %1
      .pure .or64 [0, 1],  -- %2
      .call 0 [0] 1,  -- %3
      .pure (.const32 0xfffffffe#32) [],  -- %4
      .pure .trunc64to32 [1],  -- %5
      .pure (.const32 0xff#32) [],  -- %6
      .pure .and32 [1, 0],  -- %7
      .pure .andFlags32 [2, 1],  -- %8
      .pure (.csinv32 .EQ) [4, 4, 0],  -- %9
      .pure .zext32to64 [0]  -- %10
    ],
    term := .jump 4 [0] }

-- Block 28 (%0=x19)
@[expose] def bzCompress_ir_28 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %1
      .pure .or64 [0, 1],  -- %2
      .call 1 [0] 1,  -- %3
      .pure .trunc64to32 [0],  -- %4
      .pure (.const32 0xff#32) [],  -- %5
      .pure .and32 [1, 0],  -- %6
      .pure .andFlags32 [2, 1]  -- %7
    ],
    term := .condBr (.flags .EQ 0) 24 [] 29 [7] }

-- Block 29 (%0=x19)
@[expose] def bzCompress_ir_29 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const64 0x74#64) [],  -- %1
      .pure .add64 [1, 0],  -- %2
      .load .X64 false true 0,  -- %3
      .pure .trunc64to32 [0],  -- %4
      .pure (.lsr64Imm 32) [1],  -- %5
      .pure .trunc64to32 [0],  -- %6
      .pure (.const32 0x2#32) [],  -- %7
      .pure .sub32 [1, 3],  -- %8
      .pure .subFlags32 [2, 4],  -- %9
      .pure .zext32to64 [2],  -- %10
      .pure .zext32to64 [3]  -- %11
    ],
    term := .condBr (.flags .LT 2) 4 [1] 30 [11, 0] }

-- Block 30 (%0=x19, %1=x0)
@[expose] def bzCompress_ir_30 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x8#64) [],  -- %2
      .pure .add64 [2, 0],  -- %3
      .pure .trunc64to32 [2],  -- %4
      .store .W32 1 0,  -- effect
      .pure (.const32 0x1#32) [],  -- %5
      .pure .zext32to64 [0]  -- %6
    ],
    term := .jump 4 [0] }

-- Block 31 (%0=x19)
@[expose] def bzCompress_ir_31 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %1
      .pure .or64 [0, 1],  -- %2
      .call 1 [0] 1,  -- %3
      .pure .trunc64to32 [0],  -- %4
      .pure (.const32 0xff#32) [],  -- %5
      .pure .and32 [1, 0],  -- %6
      .pure .andFlags32 [2, 1]  -- %7
    ],
    term := .condBr (.flags .EQ 0) 20 [] 32 [7] }

-- Block 32 (%0=x19)
@[expose] def bzCompress_ir_32 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const64 0x74#64) [],  -- %1
      .pure .add64 [1, 0],  -- %2
      .load .X64 false true 0,  -- %3
      .pure .trunc64to32 [0],  -- %4
      .pure (.lsr64Imm 32) [1],  -- %5
      .pure .trunc64to32 [0],  -- %6
      .pure .sub32 [0, 2],  -- %7
      .pure .subFlags32 [1, 3]  -- %8
    ],
    term := .condBr (.flags .LT 0) 20 [] 33 [8] }

-- Block 33 (%0=x19)
@[expose] def bzCompress_ir_33 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const32 0x1#32) [],  -- %1
      .pure (.const32 0x4#32) [],  -- %2
      .pure (.const64 0x8#64) [],  -- %3
      .pure .add64 [3, 0],  -- %4
      .store .W32 0 3,  -- effect
      .pure .zext32to64 [2]  -- %5
    ],
    term := .jump 4 [0] }

@[expose] def bzCompressIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64, .i64],
    retTys := [.i64],
    allocas := [],
    blocks := (List.append (List.append [bzCompress_ir_0, bzCompress_ir_1, bzCompress_ir_2, bzCompress_ir_3, bzCompress_ir_4, bzCompress_ir_5, bzCompress_ir_6, bzCompress_ir_7] [bzCompress_ir_8, bzCompress_ir_9, bzCompress_ir_10, bzCompress_ir_11, bzCompress_ir_12, bzCompress_ir_13, bzCompress_ir_14, bzCompress_ir_15, bzCompress_ir_16]) (List.append [bzCompress_ir_17, bzCompress_ir_18, bzCompress_ir_19, bzCompress_ir_20, bzCompress_ir_21, bzCompress_ir_22, bzCompress_ir_23, bzCompress_ir_24] [bzCompress_ir_25, bzCompress_ir_26, bzCompress_ir_27, bzCompress_ir_28, bzCompress_ir_29, bzCompress_ir_30, bzCompress_ir_31, bzCompress_ir_32, bzCompress_ir_33])) }

private def bzCompressBlockOffs : List Nat := (List.append (List.append [0, 4, 28, 40, 44, 56, 64, 76] [80, 92, 100, 108, 116, 124, 132, 140, 148]) (List.append [156, 172, 188, 196, 204, 212, 228, 244] [252, 260, 268, 292, 308, 324, 336, 352, 364]))

private def bzCompressChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  (List.append (List.append [([], bzCompress_blkBytes_0), ([], bzCompress_blkBytes_1), ([], bzCompress_blkBytes_2), ([], bzCompress_blkBytes_3), ([], bzCompress_blkBytes_4), ([], bzCompress_blkBytes_5), ([], bzCompress_blkBytes_6), ([], bzCompress_blkBytes_7)] [([], bzCompress_blkBytes_8), ([], bzCompress_blkBytes_9), ([], bzCompress_blkBytes_10), ([], bzCompress_blkBytes_11), ([], bzCompress_blkBytes_12), ([], bzCompress_blkBytes_13), ([], bzCompress_blkBytes_14), ([], bzCompress_blkBytes_15), ([], bzCompress_blkBytes_16)]) (List.append [([], bzCompress_blkBytes_17), ([], bzCompress_blkBytes_18), ([], bzCompress_blkBytes_19), ([], bzCompress_blkBytes_20), ([], bzCompress_blkBytes_21), ([], bzCompress_blkBytes_22), ([], bzCompress_blkBytes_23), ([], bzCompress_blkBytes_24)] [([], bzCompress_blkBytes_25), ([], bzCompress_blkBytes_26), ([], bzCompress_blkBytes_27), ([], bzCompress_blkBytes_28), ([], bzCompress_blkBytes_29), ([], bzCompress_blkBytes_30), ([], bzCompress_blkBytes_31), ([], bzCompress_blkBytes_32), ([], bzCompress_blkBytes_33)]))

private def bzCompressTail : List (BitVec 8) := []

private theorem bzCompress_meta_ok :
    checkFnCertMeta bZ2_bzCompressAtom bzCompressMachCFG bzCompressHints bzCompressIR bzCompressChunks bzCompressTail bzCompressBlockOffs = true := by
  decide +kernel

private theorem bzCompress_blk0_mach :
    checkFnMachBlockBytes bZ2_bzCompressAtom.relocs bzCompress_blkBytes_0 bzCompress_blk_0 = true := by
  decide +kernel
private theorem bzCompress_blk0_lift :
    (liftFnBlockFast bzCompressBlockOffs bzCompressHints 0 bzCompress_blk_0 == some bzCompress_ir_0) = true := by
  decide +kernel
private theorem bzCompress_blk1_mach :
    checkFnMachBlockBytes bZ2_bzCompressAtom.relocs bzCompress_blkBytes_1 bzCompress_blk_1 = true := by
  decide +kernel
private theorem bzCompress_blk1_lift :
    (liftFnBlockFast bzCompressBlockOffs bzCompressHints 1 bzCompress_blk_1 == some bzCompress_ir_1) = true := by
  decide +kernel
private theorem bzCompress_blk2_mach :
    checkFnMachBlockBytes bZ2_bzCompressAtom.relocs bzCompress_blkBytes_2 bzCompress_blk_2 = true := by
  decide +kernel
private theorem bzCompress_blk2_lift :
    (liftFnBlockFast bzCompressBlockOffs bzCompressHints 2 bzCompress_blk_2 == some bzCompress_ir_2) = true := by
  decide +kernel
private theorem bzCompress_blk3_mach :
    checkFnMachBlockBytes bZ2_bzCompressAtom.relocs bzCompress_blkBytes_3 bzCompress_blk_3 = true := by
  decide +kernel
private theorem bzCompress_blk3_lift :
    (liftFnBlockFast bzCompressBlockOffs bzCompressHints 3 bzCompress_blk_3 == some bzCompress_ir_3) = true := by
  decide +kernel
private theorem bzCompress_blk4_mach :
    checkFnMachBlockBytes bZ2_bzCompressAtom.relocs bzCompress_blkBytes_4 bzCompress_blk_4 = true := by
  decide +kernel
private theorem bzCompress_blk4_lift :
    (liftFnBlockFast bzCompressBlockOffs bzCompressHints 4 bzCompress_blk_4 == some bzCompress_ir_4) = true := by
  decide +kernel
private theorem bzCompress_blk5_mach :
    checkFnMachBlockBytes bZ2_bzCompressAtom.relocs bzCompress_blkBytes_5 bzCompress_blk_5 = true := by
  decide +kernel
private theorem bzCompress_blk5_lift :
    (liftFnBlockFast bzCompressBlockOffs bzCompressHints 5 bzCompress_blk_5 == some bzCompress_ir_5) = true := by
  decide +kernel
private theorem bzCompress_blk6_mach :
    checkFnMachBlockBytes bZ2_bzCompressAtom.relocs bzCompress_blkBytes_6 bzCompress_blk_6 = true := by
  decide +kernel
private theorem bzCompress_blk6_lift :
    (liftFnBlockFast bzCompressBlockOffs bzCompressHints 6 bzCompress_blk_6 == some bzCompress_ir_6) = true := by
  decide +kernel
private theorem bzCompress_blk7_mach :
    checkFnMachBlockBytes bZ2_bzCompressAtom.relocs bzCompress_blkBytes_7 bzCompress_blk_7 = true := by
  decide +kernel
private theorem bzCompress_blk7_lift :
    (liftFnBlockFast bzCompressBlockOffs bzCompressHints 7 bzCompress_blk_7 == some bzCompress_ir_7) = true := by
  decide +kernel
private theorem bzCompress_blk8_mach :
    checkFnMachBlockBytes bZ2_bzCompressAtom.relocs bzCompress_blkBytes_8 bzCompress_blk_8 = true := by
  decide +kernel
private theorem bzCompress_blk8_lift :
    (liftFnBlockFast bzCompressBlockOffs bzCompressHints 8 bzCompress_blk_8 == some bzCompress_ir_8) = true := by
  decide +kernel
private theorem bzCompress_blk9_mach :
    checkFnMachBlockBytes bZ2_bzCompressAtom.relocs bzCompress_blkBytes_9 bzCompress_blk_9 = true := by
  decide +kernel
private theorem bzCompress_blk9_lift :
    (liftFnBlockFast bzCompressBlockOffs bzCompressHints 9 bzCompress_blk_9 == some bzCompress_ir_9) = true := by
  decide +kernel
private theorem bzCompress_blk10_mach :
    checkFnMachBlockBytes bZ2_bzCompressAtom.relocs bzCompress_blkBytes_10 bzCompress_blk_10 = true := by
  decide +kernel
private theorem bzCompress_blk10_lift :
    (liftFnBlockFast bzCompressBlockOffs bzCompressHints 10 bzCompress_blk_10 == some bzCompress_ir_10) = true := by
  decide +kernel
private theorem bzCompress_blk11_mach :
    checkFnMachBlockBytes bZ2_bzCompressAtom.relocs bzCompress_blkBytes_11 bzCompress_blk_11 = true := by
  decide +kernel
private theorem bzCompress_blk11_lift :
    (liftFnBlockFast bzCompressBlockOffs bzCompressHints 11 bzCompress_blk_11 == some bzCompress_ir_11) = true := by
  decide +kernel
private theorem bzCompress_blk12_mach :
    checkFnMachBlockBytes bZ2_bzCompressAtom.relocs bzCompress_blkBytes_12 bzCompress_blk_12 = true := by
  decide +kernel
private theorem bzCompress_blk12_lift :
    (liftFnBlockFast bzCompressBlockOffs bzCompressHints 12 bzCompress_blk_12 == some bzCompress_ir_12) = true := by
  decide +kernel
private theorem bzCompress_blk13_mach :
    checkFnMachBlockBytes bZ2_bzCompressAtom.relocs bzCompress_blkBytes_13 bzCompress_blk_13 = true := by
  decide +kernel
private theorem bzCompress_blk13_lift :
    (liftFnBlockFast bzCompressBlockOffs bzCompressHints 13 bzCompress_blk_13 == some bzCompress_ir_13) = true := by
  decide +kernel
private theorem bzCompress_blk14_mach :
    checkFnMachBlockBytes bZ2_bzCompressAtom.relocs bzCompress_blkBytes_14 bzCompress_blk_14 = true := by
  decide +kernel
private theorem bzCompress_blk14_lift :
    (liftFnBlockFast bzCompressBlockOffs bzCompressHints 14 bzCompress_blk_14 == some bzCompress_ir_14) = true := by
  decide +kernel
private theorem bzCompress_blk15_mach :
    checkFnMachBlockBytes bZ2_bzCompressAtom.relocs bzCompress_blkBytes_15 bzCompress_blk_15 = true := by
  decide +kernel
private theorem bzCompress_blk15_lift :
    (liftFnBlockFast bzCompressBlockOffs bzCompressHints 15 bzCompress_blk_15 == some bzCompress_ir_15) = true := by
  decide +kernel
private theorem bzCompress_blk16_mach :
    checkFnMachBlockBytes bZ2_bzCompressAtom.relocs bzCompress_blkBytes_16 bzCompress_blk_16 = true := by
  decide +kernel
private theorem bzCompress_blk16_lift :
    (liftFnBlockFast bzCompressBlockOffs bzCompressHints 16 bzCompress_blk_16 == some bzCompress_ir_16) = true := by
  decide +kernel
private theorem bzCompress_blk17_mach :
    checkFnMachBlockBytes bZ2_bzCompressAtom.relocs bzCompress_blkBytes_17 bzCompress_blk_17 = true := by
  decide +kernel
private theorem bzCompress_blk17_lift :
    (liftFnBlockFast bzCompressBlockOffs bzCompressHints 17 bzCompress_blk_17 == some bzCompress_ir_17) = true := by
  decide +kernel
private theorem bzCompress_blk18_mach :
    checkFnMachBlockBytes bZ2_bzCompressAtom.relocs bzCompress_blkBytes_18 bzCompress_blk_18 = true := by
  decide +kernel
private theorem bzCompress_blk18_lift :
    (liftFnBlockFast bzCompressBlockOffs bzCompressHints 18 bzCompress_blk_18 == some bzCompress_ir_18) = true := by
  decide +kernel
private theorem bzCompress_blk19_mach :
    checkFnMachBlockBytes bZ2_bzCompressAtom.relocs bzCompress_blkBytes_19 bzCompress_blk_19 = true := by
  decide +kernel
private theorem bzCompress_blk19_lift :
    (liftFnBlockFast bzCompressBlockOffs bzCompressHints 19 bzCompress_blk_19 == some bzCompress_ir_19) = true := by
  decide +kernel
private theorem bzCompress_blk20_mach :
    checkFnMachBlockBytes bZ2_bzCompressAtom.relocs bzCompress_blkBytes_20 bzCompress_blk_20 = true := by
  decide +kernel
private theorem bzCompress_blk20_lift :
    (liftFnBlockFast bzCompressBlockOffs bzCompressHints 20 bzCompress_blk_20 == some bzCompress_ir_20) = true := by
  decide +kernel
private theorem bzCompress_blk21_mach :
    checkFnMachBlockBytes bZ2_bzCompressAtom.relocs bzCompress_blkBytes_21 bzCompress_blk_21 = true := by
  decide +kernel
private theorem bzCompress_blk21_lift :
    (liftFnBlockFast bzCompressBlockOffs bzCompressHints 21 bzCompress_blk_21 == some bzCompress_ir_21) = true := by
  decide +kernel
private theorem bzCompress_blk22_mach :
    checkFnMachBlockBytes bZ2_bzCompressAtom.relocs bzCompress_blkBytes_22 bzCompress_blk_22 = true := by
  decide +kernel
private theorem bzCompress_blk22_lift :
    (liftFnBlockFast bzCompressBlockOffs bzCompressHints 22 bzCompress_blk_22 == some bzCompress_ir_22) = true := by
  decide +kernel
private theorem bzCompress_blk23_mach :
    checkFnMachBlockBytes bZ2_bzCompressAtom.relocs bzCompress_blkBytes_23 bzCompress_blk_23 = true := by
  decide +kernel
private theorem bzCompress_blk23_lift :
    (liftFnBlockFast bzCompressBlockOffs bzCompressHints 23 bzCompress_blk_23 == some bzCompress_ir_23) = true := by
  decide +kernel
private theorem bzCompress_blk24_mach :
    checkFnMachBlockBytes bZ2_bzCompressAtom.relocs bzCompress_blkBytes_24 bzCompress_blk_24 = true := by
  decide +kernel
private theorem bzCompress_blk24_lift :
    (liftFnBlockFast bzCompressBlockOffs bzCompressHints 24 bzCompress_blk_24 == some bzCompress_ir_24) = true := by
  decide +kernel
private theorem bzCompress_blk25_mach :
    checkFnMachBlockBytes bZ2_bzCompressAtom.relocs bzCompress_blkBytes_25 bzCompress_blk_25 = true := by
  decide +kernel
private theorem bzCompress_blk25_lift :
    (liftFnBlockFast bzCompressBlockOffs bzCompressHints 25 bzCompress_blk_25 == some bzCompress_ir_25) = true := by
  decide +kernel
private theorem bzCompress_blk26_mach :
    checkFnMachBlockBytes bZ2_bzCompressAtom.relocs bzCompress_blkBytes_26 bzCompress_blk_26 = true := by
  decide +kernel
private theorem bzCompress_blk26_lift :
    (liftFnBlockFast bzCompressBlockOffs bzCompressHints 26 bzCompress_blk_26 == some bzCompress_ir_26) = true := by
  decide +kernel
private theorem bzCompress_blk27_mach :
    checkFnMachBlockBytes bZ2_bzCompressAtom.relocs bzCompress_blkBytes_27 bzCompress_blk_27 = true := by
  decide +kernel
private theorem bzCompress_blk27_lift :
    (liftFnBlockFast bzCompressBlockOffs bzCompressHints 27 bzCompress_blk_27 == some bzCompress_ir_27) = true := by
  decide +kernel
private theorem bzCompress_blk28_mach :
    checkFnMachBlockBytes bZ2_bzCompressAtom.relocs bzCompress_blkBytes_28 bzCompress_blk_28 = true := by
  decide +kernel
private theorem bzCompress_blk28_lift :
    (liftFnBlockFast bzCompressBlockOffs bzCompressHints 28 bzCompress_blk_28 == some bzCompress_ir_28) = true := by
  decide +kernel
private theorem bzCompress_blk29_mach :
    checkFnMachBlockBytes bZ2_bzCompressAtom.relocs bzCompress_blkBytes_29 bzCompress_blk_29 = true := by
  decide +kernel
private theorem bzCompress_blk29_lift :
    (liftFnBlockFast bzCompressBlockOffs bzCompressHints 29 bzCompress_blk_29 == some bzCompress_ir_29) = true := by
  decide +kernel
private theorem bzCompress_blk30_mach :
    checkFnMachBlockBytes bZ2_bzCompressAtom.relocs bzCompress_blkBytes_30 bzCompress_blk_30 = true := by
  decide +kernel
private theorem bzCompress_blk30_lift :
    (liftFnBlockFast bzCompressBlockOffs bzCompressHints 30 bzCompress_blk_30 == some bzCompress_ir_30) = true := by
  decide +kernel
private theorem bzCompress_blk31_mach :
    checkFnMachBlockBytes bZ2_bzCompressAtom.relocs bzCompress_blkBytes_31 bzCompress_blk_31 = true := by
  decide +kernel
private theorem bzCompress_blk31_lift :
    (liftFnBlockFast bzCompressBlockOffs bzCompressHints 31 bzCompress_blk_31 == some bzCompress_ir_31) = true := by
  decide +kernel
private theorem bzCompress_blk32_mach :
    checkFnMachBlockBytes bZ2_bzCompressAtom.relocs bzCompress_blkBytes_32 bzCompress_blk_32 = true := by
  decide +kernel
private theorem bzCompress_blk32_lift :
    (liftFnBlockFast bzCompressBlockOffs bzCompressHints 32 bzCompress_blk_32 == some bzCompress_ir_32) = true := by
  decide +kernel
private theorem bzCompress_blk33_mach :
    checkFnMachBlockBytes bZ2_bzCompressAtom.relocs bzCompress_blkBytes_33 bzCompress_blk_33 = true := by
  decide +kernel
private theorem bzCompress_blk33_lift :
    (liftFnBlockFast bzCompressBlockOffs bzCompressHints 33 bzCompress_blk_33 == some bzCompress_ir_33) = true := by
  decide +kernel

theorem bzCompress_decompiled :
    checkFnDecompiled bZ2_bzCompressAtom bzCompressMachCFG bzCompressHints bzCompressIR = true :=
  checkFnDecompiled_of_perBlock bzCompressChunks bzCompressTail bzCompressBlockOffs bzCompress_meta_ok
    (ListForall2.append (ListForall2.append (.cons bzCompress_blk0_mach (.cons bzCompress_blk1_mach (.cons bzCompress_blk2_mach (.cons bzCompress_blk3_mach (.cons bzCompress_blk4_mach (.cons bzCompress_blk5_mach (.cons bzCompress_blk6_mach (.cons bzCompress_blk7_mach .nil)))))))) (.cons bzCompress_blk8_mach (.cons bzCompress_blk9_mach (.cons bzCompress_blk10_mach (.cons bzCompress_blk11_mach (.cons bzCompress_blk12_mach (.cons bzCompress_blk13_mach (.cons bzCompress_blk14_mach (.cons bzCompress_blk15_mach (.cons bzCompress_blk16_mach .nil)))))))))) (ListForall2.append (.cons bzCompress_blk17_mach (.cons bzCompress_blk18_mach (.cons bzCompress_blk19_mach (.cons bzCompress_blk20_mach (.cons bzCompress_blk21_mach (.cons bzCompress_blk22_mach (.cons bzCompress_blk23_mach (.cons bzCompress_blk24_mach .nil)))))))) (.cons bzCompress_blk25_mach (.cons bzCompress_blk26_mach (.cons bzCompress_blk27_mach (.cons bzCompress_blk28_mach (.cons bzCompress_blk29_mach (.cons bzCompress_blk30_mach (.cons bzCompress_blk31_mach (.cons bzCompress_blk32_mach (.cons bzCompress_blk33_mach .nil)))))))))))
    (ListForall2.append_zipIdx 17 (ListForall2.append_zipIdx 8 (.cons bzCompress_blk0_lift (.cons bzCompress_blk1_lift (.cons bzCompress_blk2_lift (.cons bzCompress_blk3_lift (.cons bzCompress_blk4_lift (.cons bzCompress_blk5_lift (.cons bzCompress_blk6_lift (.cons bzCompress_blk7_lift .nil)))))))) (.cons bzCompress_blk8_lift (.cons bzCompress_blk9_lift (.cons bzCompress_blk10_lift (.cons bzCompress_blk11_lift (.cons bzCompress_blk12_lift (.cons bzCompress_blk13_lift (.cons bzCompress_blk14_lift (.cons bzCompress_blk15_lift (.cons bzCompress_blk16_lift .nil)))))))))) (ListForall2.append_zipIdx 25 (.cons bzCompress_blk17_lift (.cons bzCompress_blk18_lift (.cons bzCompress_blk19_lift (.cons bzCompress_blk20_lift (.cons bzCompress_blk21_lift (.cons bzCompress_blk22_lift (.cons bzCompress_blk23_lift (.cons bzCompress_blk24_lift .nil)))))))) (.cons bzCompress_blk25_lift (.cons bzCompress_blk26_lift (.cons bzCompress_blk27_lift (.cons bzCompress_blk28_lift (.cons bzCompress_blk29_lift (.cons bzCompress_blk30_lift (.cons bzCompress_blk31_lift (.cons bzCompress_blk32_lift (.cons bzCompress_blk33_lift .nil)))))))))))

theorem bzCompress_all64 : bzCompressHints.allBlockIn64 = true := by
  decide +kernel

theorem bzCompress_relocs_eq : bZ2_bzCompressAtom.relocs = [{ offset := 0xb0, kind := .call26, target := .atom handle_compressAtomId 0, addend := 0 }, { offset := 0xe8, kind := .call26, target := .atom handle_compressAtomId 0, addend := 0 }, { offset := 0x110, kind := .call26, target := .atom handle_compressAtomId 0, addend := 0 }, { offset := 0x128, kind := .call26, target := .atom isempty_RLAtomId 0, addend := 0 }, { offset := 0x154, kind := .call26, target := .atom isempty_RLAtomId 0, addend := 0 }] := rfl

-- Call/tail-call relocation offsets by target:
--   .atom handle_compressAtomId 0 => [0xb0, 0xe8, 0x110]
--   .atom isempty_RLAtomId 0 => [0x128, 0x154]
theorem bzCompress_noVen (pl : LinkPlacement) {sym : TargetRef}
    (hven : ∀ off ∈ [0xb0, 0xe8, 0x110, 0x128, 0x154], pl.veneerAt bZ2_bzCompressAtom.id off = none) :
    ∀ r ∈ bZ2_bzCompressAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt bZ2_bzCompressAtom.id r.offset = none := by
  intro r hr hkind _
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hall : (bZ2_bzCompressAtom.relocs.all fun r =>
      !(r.kind == .call26 || r.kind == .jump26) || ([0xb0, 0xe8, 0x110, 0x128, 0x154].contains r.offset)) = true := by
    decide +kernel
  have hmem := List.all_eq_true.mp hall r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h] at hnot
  · exact hcon

theorem bzCompress_noVen_at (pl : LinkPlacement) {sym : TargetRef} (offs : List Nat)
    (hven : ∀ off ∈ offs, pl.veneerAt bZ2_bzCompressAtom.id off = none)
    (hoffs : (bZ2_bzCompressAtom.relocs.all fun r =>
      !((r.kind == .call26 || r.kind == .jump26) && (r.target == sym)) || offs.contains r.offset) = true := by decide +kernel) :
    ∀ r ∈ bZ2_bzCompressAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt bZ2_bzCompressAtom.id r.offset = none := by
  intro r hr hkind hsym
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hmem := List.all_eq_true.mp hoffs r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h, hsym] at hnot
  · exact hcon

end Bzip2ProofLib.Decomp.BZ2_bzCompress
