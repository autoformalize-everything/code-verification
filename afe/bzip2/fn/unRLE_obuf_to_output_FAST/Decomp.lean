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
# Decompiled `LowIR` + Translation Certificate for `unRLE_obuf_to_output_FAST` (`.text.unRLE_obuf_to_output_FAST`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Bzip2ProofLib.Decomp.unRLE_obuf_to_output_FAST

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift Bzip2ProofLib.Atoms.Bzlib

-- SymId 0: BZ2_rNums (0 args -> 0 rets)
-- SymId 1: BZ2_crc32Table (0 args -> 0 rets)

private def unRLE_obuf_to_output_FAST_blkBytes_0 : List (BitVec 8) :=
  [0x08#8, 0x50#8, 0x40#8, 0x39#8, 0xa8#8, 0x16#8, 0x00#8, 0x34#8]

@[expose] def unRLE_obuf_to_output_FAST_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x14#64) }
    ],
    term := some { inst := .cbz .W32 false (.gpr 8#5) 0x2d4#64 } }

private def unRLE_obuf_to_output_FAST_blkBytes_1 : List (BitVec 8) :=
  [0x0b#8, 0x00#8, 0x40#8, 0xf9#8, 0x68#8, 0x21#8, 0x40#8, 0xb9#8, 0x68#8, 0x26#8, 0x00#8, 0x34#8]

@[expose] def unRLE_obuf_to_output_FAST_blk_1 : FnMachBlock :=
  { startOff := 8,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 11#5) (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 11#5) 0x20#64) }
    ],
    term := some { inst := .cbz .W32 false (.gpr 8#5) 0x4cc#64 } }

private def unRLE_obuf_to_output_FAST_blkBytes_2 : List (BitVec 8) :=
  [0x09#8, 0xd4#8, 0x90#8, 0x52#8, 0x08#8, 0x10#8, 0x40#8, 0xb9#8, 0x0a#8, 0x4a#8, 0x9f#8, 0x52#8, 0x29#8, 0x00#8, 0xa0#8, 0x72#8, 0x0c#8, 0x00#8, 0x00#8, 0x90#8, 0x8c#8, 0x01#8, 0x00#8, 0x91#8, 0x4d#8, 0x00#8, 0x80#8, 0x52#8, 0x6e#8, 0x00#8, 0x80#8, 0x52#8, 0x0f#8, 0x00#8, 0x00#8, 0x90#8, 0xef#8, 0x01#8, 0x00#8, 0x91#8, 0x02#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def unRLE_obuf_to_output_FAST_blk_2 : FnMachBlock :=
  { startOff := 20,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x86a0#16 0 },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x10#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 10#5) 0xfa50#16 0 },
      { inst := .moveWide .W32 .MOVK (.gpr 9#5) 0x1#16 16 },
      { inst := .nop, reloc := .adrpAdd 0 (.sym "BZ2_rNums" false) 0 (.gpr 12#5) },
      { inst := .moveWide .W32 .MOVZ (.gpr 13#5) 0x2#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 14#5) 0x3#16 0 },
      { inst := .nop, reloc := .adrpAdd 1 (.sym "BZ2_crc32Table" false) 0 (.gpr 15#5) }
    ],
    term := some { inst := .b 0x8#64 } }

private def unRLE_obuf_to_output_FAST_blkBytes_3 : List (BitVec 8) :=
  [0x10#8, 0x22#8, 0x00#8, 0x34#8]

@[expose] def unRLE_obuf_to_output_FAST_blk_3 : FnMachBlock :=
  { startOff := 64,
    insts := [
    ],
    term := some { inst := .cbz .W32 false (.gpr 16#5) 0x440#64 } }

private def unRLE_obuf_to_output_FAST_blkBytes_4 : List (BitVec 8) :=
  [0x08#8, 0x11#8, 0x00#8, 0x35#8]

@[expose] def unRLE_obuf_to_output_FAST_blk_4 : FnMachBlock :=
  { startOff := 68,
    insts := [
    ],
    term := some { inst := .cbz .W32 true (.gpr 8#5) 0x220#64 } }

private def unRLE_obuf_to_output_FAST_blkBytes_5 : List (BitVec 8) :=
  [0x12#8, 0x68#8, 0x6a#8, 0xb8#8, 0x10#8, 0x44#8, 0x44#8, 0xb9#8, 0x48#8, 0x06#8, 0x00#8, 0x11#8, 0x1f#8, 0x02#8, 0x08#8, 0x6b#8, 0x40#8, 0x21#8, 0x00#8, 0x54#8]

@[expose] def unRLE_obuf_to_output_FAST_blk_5 : FnMachBlock :=
  { startOff := 72,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 18#5) (.RegOffset (.gpr 0#5) (.gpr 10#5) .UXTX 0) },
      { inst := .ldr .W32 .W32 false (.gpr 16#5) (.Offset (.gpr 0#5) 0x444#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 18#5) 1#12 false },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 16#5) (.gpr 8#5) .LSL 0 }
    ],
    term := some { inst := .bCond .EQ 0x428#64 } }

private def unRLE_obuf_to_output_FAST_blkBytes_6 : List (BitVec 8) :=
  [0x28#8, 0x00#8, 0x80#8, 0x52#8, 0xec#8, 0x23#8, 0x00#8, 0x54#8]

@[expose] def unRLE_obuf_to_output_FAST_blk_6 : FnMachBlock :=
  { startOff := 92,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x1#16 0 }
    ],
    term := some { inst := .bCond .GT 0x47c#64 } }

private def unRLE_obuf_to_output_FAST_blkBytes_7 : List (BitVec 8) :=
  [0x11#8, 0x28#8, 0x40#8, 0xb9#8, 0x08#8, 0x10#8, 0x00#8, 0xb9#8, 0x02#8, 0x84#8, 0x47#8, 0x29#8, 0x31#8, 0x7e#8, 0x09#8, 0x1b#8, 0x01#8, 0x30#8, 0x00#8, 0x39#8, 0x5f#8, 0x00#8, 0x11#8, 0x6b#8, 0x02#8, 0x23#8, 0x00#8, 0x54#8]

@[expose] def unRLE_obuf_to_output_FAST_blk_7 : FnMachBlock :=
  { startOff := 100,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 17#5) (.Offset (.gpr 0#5) 0x28#64) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 0#5) 0x10#64) },
      { inst := .ldp .W32 false (.gpr 2#5) (.gpr 1#5) (.Offset (.gpr 0#5) 0x3c#64) },
      { inst := .dataProc3 .W32 .MADD (.gpr 17#5) (.gpr 17#5) (.gpr 9#5) (.xzr) },
      { inst := .str .B8 (.gpr 1#5) (.Offset (.gpr 0#5) 0xc#64) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 2#5) (.gpr 17#5) .LSL 0 }
    ],
    term := some { inst := .bCond .CS 0x460#64 } }

private def unRLE_obuf_to_output_FAST_blkBytes_8 : List (BitVec 8) :=
  [0x08#8, 0x28#8, 0x46#8, 0xf9#8, 0x04#8, 0x79#8, 0x62#8, 0xb8#8, 0x02#8, 0x18#8, 0x40#8, 0xb9#8, 0x83#8, 0xfc#8, 0x48#8, 0xd3#8, 0x03#8, 0x3c#8, 0x00#8, 0xb9#8, 0xe2#8, 0x00#8, 0x00#8, 0x35#8]

@[expose] def unRLE_obuf_to_output_FAST_blk_8 : FnMachBlock :=
  { startOff := 128,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 0#5) 0xc50#64) },
      { inst := .ldr .W32 .W32 false (.gpr 4#5) (.RegOffset (.gpr 8#5) (.gpr 2#5) .UXTX 2) },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.Offset (.gpr 0#5) 0x18#64) },
      { inst := .bitfield .W64 .UBFM (.gpr 3#5) (.gpr 4#5) 8 63 },
      { inst := .str .W32 (.gpr 3#5) (.Offset (.gpr 0#5) 0x3c#64) }
    ],
    term := some { inst := .cbz .W32 true (.gpr 2#5) 0x1c#64 } }

private def unRLE_obuf_to_output_FAST_blkBytes_9 : List (BitVec 8) :=
  [0x05#8, 0x1c#8, 0x80#8, 0xb9#8, 0xa2#8, 0x04#8, 0x00#8, 0x11#8, 0x5f#8, 0x00#8, 0x08#8, 0x71#8, 0x82#8, 0x79#8, 0x65#8, 0xb8#8, 0xe5#8, 0x07#8, 0x85#8, 0x1a#8, 0x05#8, 0x1c#8, 0x00#8, 0xb9#8]

@[expose] def unRLE_obuf_to_output_FAST_blk_9 : FnMachBlock :=
  { startOff := 152,
    insts := [
      { inst := .ldr .W64 .W32 true (.gpr 5#5) (.Offset (.gpr 0#5) 0x1c#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 2#5) (.gpr 5#5) 1#12 false },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 2#5) 512#12 false },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.RegOffset (.gpr 12#5) (.gpr 5#5) .UXTX 2) },
      { inst := .condSelect .W32 .CSINC (.gpr 5#5) (.xzr) (.gpr 5#5) .EQ },
      { inst := .str .W32 (.gpr 5#5) (.Offset (.gpr 0#5) 0x1c#64) }
    ],
    term := none }

private def unRLE_obuf_to_output_FAST_blkBytes_10 : List (BitVec 8) :=
  [0x45#8, 0x04#8, 0x00#8, 0x51#8, 0x02#8, 0x06#8, 0x00#8, 0x11#8, 0x1f#8, 0x02#8, 0x12#8, 0x6b#8, 0x05#8, 0x18#8, 0x00#8, 0xb9#8, 0x02#8, 0x44#8, 0x04#8, 0xb9#8, 0xc0#8, 0x0c#8, 0x00#8, 0x54#8]

@[expose] def unRLE_obuf_to_output_FAST_blk_10 : FnMachBlock :=
  { startOff := 176,
    insts := [
      { inst := .addSubImm .W32 .SUB (.gpr 5#5) (.gpr 2#5) 1#12 false },
      { inst := .addSubImm .W32 .ADD (.gpr 2#5) (.gpr 16#5) 1#12 false },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 16#5) (.gpr 18#5) .LSL 0 },
      { inst := .str .W32 (.gpr 5#5) (.Offset (.gpr 0#5) 0x18#64) },
      { inst := .str .W32 (.gpr 2#5) (.Offset (.gpr 0#5) 0x444#64) }
    ],
    term := some { inst := .bCond .EQ 0x198#64 } }

private def unRLE_obuf_to_output_FAST_blkBytes_11 : List (BitVec 8) :=
  [0xbf#8, 0x04#8, 0x00#8, 0x71#8, 0x84#8, 0x1c#8, 0x00#8, 0x12#8, 0xe6#8, 0x17#8, 0x9f#8, 0x1a#8, 0x84#8, 0x00#8, 0x06#8, 0x4a#8, 0x9f#8, 0x00#8, 0x01#8, 0x6b#8, 0xe1#8, 0x0b#8, 0x00#8, 0x54#8]

@[expose] def unRLE_obuf_to_output_FAST_blk_11 : FnMachBlock :=
  { startOff := 200,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 5#5) 1#12 false },
      { inst := .logicalImm .W32 .AND (.gpr 4#5) (.gpr 4#5) 0xff000000ff#64 },
      { inst := .condSelect .W32 .CSINC (.gpr 6#5) (.xzr) (.xzr) .NE },
      { inst := .logicalShift .W32 .EOR (.gpr 4#5) (.gpr 4#5) (.gpr 6#5) .LSL 0 },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 4#5) (.gpr 1#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0x17c#64 } }

private def unRLE_obuf_to_output_FAST_blkBytes_12 : List (BitVec 8) :=
  [0x7f#8, 0x00#8, 0x11#8, 0x6b#8, 0x0d#8, 0x10#8, 0x00#8, 0xb9#8, 0xe2#8, 0x1f#8, 0x00#8, 0x54#8]

@[expose] def unRLE_obuf_to_output_FAST_blk_12 : FnMachBlock :=
  { startOff := 224,
    insts := [
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 3#5) (.gpr 17#5) .LSL 0 },
      { inst := .str .W32 (.gpr 13#5) (.Offset (.gpr 0#5) 0x10#64) }
    ],
    term := some { inst := .bCond .CS 0x3fc#64 } }

private def unRLE_obuf_to_output_FAST_blkBytes_13 : List (BitVec 8) :=
  [0x06#8, 0x79#8, 0x63#8, 0xb8#8, 0xc4#8, 0xfc#8, 0x48#8, 0xd3#8, 0x04#8, 0x3c#8, 0x00#8, 0xb9#8, 0xe5#8, 0x00#8, 0x00#8, 0x35#8]

@[expose] def unRLE_obuf_to_output_FAST_blk_13 : FnMachBlock :=
  { startOff := 236,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 6#5) (.RegOffset (.gpr 8#5) (.gpr 3#5) .UXTX 2) },
      { inst := .bitfield .W64 .UBFM (.gpr 4#5) (.gpr 6#5) 8 63 },
      { inst := .str .W32 (.gpr 4#5) (.Offset (.gpr 0#5) 0x3c#64) }
    ],
    term := some { inst := .cbz .W32 true (.gpr 5#5) 0x1c#64 } }

private def unRLE_obuf_to_output_FAST_blkBytes_14 : List (BitVec 8) :=
  [0x03#8, 0x1c#8, 0x80#8, 0xb9#8, 0x65#8, 0x04#8, 0x00#8, 0x11#8, 0xbf#8, 0x00#8, 0x08#8, 0x71#8, 0x85#8, 0x79#8, 0x63#8, 0xb8#8, 0xe3#8, 0x07#8, 0x83#8, 0x1a#8, 0x03#8, 0x1c#8, 0x00#8, 0xb9#8]

@[expose] def unRLE_obuf_to_output_FAST_blk_14 : FnMachBlock :=
  { startOff := 252,
    insts := [
      { inst := .ldr .W64 .W32 true (.gpr 3#5) (.Offset (.gpr 0#5) 0x1c#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 5#5) (.gpr 3#5) 1#12 false },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 5#5) 512#12 false },
      { inst := .ldr .W32 .W32 false (.gpr 5#5) (.RegOffset (.gpr 12#5) (.gpr 3#5) .UXTX 2) },
      { inst := .condSelect .W32 .CSINC (.gpr 3#5) (.xzr) (.gpr 3#5) .EQ },
      { inst := .str .W32 (.gpr 3#5) (.Offset (.gpr 0#5) 0x1c#64) }
    ],
    term := none }

private def unRLE_obuf_to_output_FAST_blkBytes_15 : List (BitVec 8) :=
  [0xa5#8, 0x04#8, 0x00#8, 0x51#8, 0x03#8, 0x0a#8, 0x00#8, 0x11#8, 0x5f#8, 0x00#8, 0x12#8, 0x6b#8, 0x05#8, 0x18#8, 0x00#8, 0xb9#8, 0x03#8, 0x44#8, 0x04#8, 0xb9#8, 0xa0#8, 0x09#8, 0x00#8, 0x54#8]

@[expose] def unRLE_obuf_to_output_FAST_blk_15 : FnMachBlock :=
  { startOff := 276,
    insts := [
      { inst := .addSubImm .W32 .SUB (.gpr 5#5) (.gpr 5#5) 1#12 false },
      { inst := .addSubImm .W32 .ADD (.gpr 3#5) (.gpr 16#5) 2#12 false },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 2#5) (.gpr 18#5) .LSL 0 },
      { inst := .str .W32 (.gpr 5#5) (.Offset (.gpr 0#5) 0x18#64) },
      { inst := .str .W32 (.gpr 3#5) (.Offset (.gpr 0#5) 0x444#64) }
    ],
    term := some { inst := .bCond .EQ 0x134#64 } }

private def unRLE_obuf_to_output_FAST_blkBytes_16 : List (BitVec 8) :=
  [0xbf#8, 0x04#8, 0x00#8, 0x71#8, 0xc6#8, 0x1c#8, 0x00#8, 0x12#8, 0xe2#8, 0x17#8, 0x9f#8, 0x1a#8, 0xc2#8, 0x00#8, 0x02#8, 0x4a#8, 0x5f#8, 0x00#8, 0x01#8, 0x6b#8, 0x41#8, 0x0c#8, 0x00#8, 0x54#8]

@[expose] def unRLE_obuf_to_output_FAST_blk_16 : FnMachBlock :=
  { startOff := 300,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 5#5) 1#12 false },
      { inst := .logicalImm .W32 .AND (.gpr 6#5) (.gpr 6#5) 0xff000000ff#64 },
      { inst := .condSelect .W32 .CSINC (.gpr 2#5) (.xzr) (.xzr) .NE },
      { inst := .logicalShift .W32 .EOR (.gpr 2#5) (.gpr 6#5) (.gpr 2#5) .LSL 0 },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 2#5) (.gpr 1#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0x188#64 } }

private def unRLE_obuf_to_output_FAST_blkBytes_17 : List (BitVec 8) :=
  [0x9f#8, 0x00#8, 0x11#8, 0x6b#8, 0x0e#8, 0x10#8, 0x00#8, 0xb9#8, 0xc2#8, 0x1c#8, 0x00#8, 0x54#8]

@[expose] def unRLE_obuf_to_output_FAST_blk_17 : FnMachBlock :=
  { startOff := 324,
    insts := [
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 4#5) (.gpr 17#5) .LSL 0 },
      { inst := .str .W32 (.gpr 14#5) (.Offset (.gpr 0#5) 0x10#64) }
    ],
    term := some { inst := .bCond .CS 0x398#64 } }

private def unRLE_obuf_to_output_FAST_blkBytes_18 : List (BitVec 8) :=
  [0x06#8, 0x79#8, 0x64#8, 0xb8#8, 0xc2#8, 0xfc#8, 0x48#8, 0xd3#8, 0x02#8, 0x3c#8, 0x00#8, 0xb9#8, 0xe5#8, 0x00#8, 0x00#8, 0x35#8]

@[expose] def unRLE_obuf_to_output_FAST_blk_18 : FnMachBlock :=
  { startOff := 336,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 6#5) (.RegOffset (.gpr 8#5) (.gpr 4#5) .UXTX 2) },
      { inst := .bitfield .W64 .UBFM (.gpr 2#5) (.gpr 6#5) 8 63 },
      { inst := .str .W32 (.gpr 2#5) (.Offset (.gpr 0#5) 0x3c#64) }
    ],
    term := some { inst := .cbz .W32 true (.gpr 5#5) 0x1c#64 } }

private def unRLE_obuf_to_output_FAST_blkBytes_19 : List (BitVec 8) :=
  [0x04#8, 0x1c#8, 0x80#8, 0xb9#8, 0x85#8, 0x04#8, 0x00#8, 0x11#8, 0xbf#8, 0x00#8, 0x08#8, 0x71#8, 0x85#8, 0x79#8, 0x64#8, 0xb8#8, 0xe4#8, 0x07#8, 0x84#8, 0x1a#8, 0x04#8, 0x1c#8, 0x00#8, 0xb9#8]

@[expose] def unRLE_obuf_to_output_FAST_blk_19 : FnMachBlock :=
  { startOff := 352,
    insts := [
      { inst := .ldr .W64 .W32 true (.gpr 4#5) (.Offset (.gpr 0#5) 0x1c#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 5#5) (.gpr 4#5) 1#12 false },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 5#5) 512#12 false },
      { inst := .ldr .W32 .W32 false (.gpr 5#5) (.RegOffset (.gpr 12#5) (.gpr 4#5) .UXTX 2) },
      { inst := .condSelect .W32 .CSINC (.gpr 4#5) (.xzr) (.gpr 4#5) .EQ },
      { inst := .str .W32 (.gpr 4#5) (.Offset (.gpr 0#5) 0x1c#64) }
    ],
    term := none }

private def unRLE_obuf_to_output_FAST_blkBytes_20 : List (BitVec 8) :=
  [0xa4#8, 0x04#8, 0x00#8, 0x51#8, 0x05#8, 0x0e#8, 0x00#8, 0x11#8, 0x7f#8, 0x00#8, 0x12#8, 0x6b#8, 0x04#8, 0x18#8, 0x00#8, 0xb9#8, 0x05#8, 0x44#8, 0x04#8, 0xb9#8, 0x80#8, 0x06#8, 0x00#8, 0x54#8]

@[expose] def unRLE_obuf_to_output_FAST_blk_20 : FnMachBlock :=
  { startOff := 376,
    insts := [
      { inst := .addSubImm .W32 .SUB (.gpr 4#5) (.gpr 5#5) 1#12 false },
      { inst := .addSubImm .W32 .ADD (.gpr 5#5) (.gpr 16#5) 3#12 false },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 3#5) (.gpr 18#5) .LSL 0 },
      { inst := .str .W32 (.gpr 4#5) (.Offset (.gpr 0#5) 0x18#64) },
      { inst := .str .W32 (.gpr 5#5) (.Offset (.gpr 0#5) 0x444#64) }
    ],
    term := some { inst := .bCond .EQ 0xd0#64 } }

private def unRLE_obuf_to_output_FAST_blkBytes_21 : List (BitVec 8) :=
  [0x9f#8, 0x04#8, 0x00#8, 0x71#8, 0xc3#8, 0x1c#8, 0x00#8, 0x12#8, 0xf2#8, 0x17#8, 0x9f#8, 0x1a#8, 0x72#8, 0x00#8, 0x12#8, 0x4a#8, 0x5f#8, 0x02#8, 0x01#8, 0x6b#8, 0x61#8, 0x09#8, 0x00#8, 0x54#8]

@[expose] def unRLE_obuf_to_output_FAST_blk_21 : FnMachBlock :=
  { startOff := 400,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 4#5) 1#12 false },
      { inst := .logicalImm .W32 .AND (.gpr 3#5) (.gpr 6#5) 0xff000000ff#64 },
      { inst := .condSelect .W32 .CSINC (.gpr 18#5) (.xzr) (.xzr) .NE },
      { inst := .logicalShift .W32 .EOR (.gpr 18#5) (.gpr 3#5) (.gpr 18#5) .LSL 0 },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 18#5) (.gpr 1#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0x12c#64 } }

private def unRLE_obuf_to_output_FAST_blkBytes_22 : List (BitVec 8) :=
  [0x5f#8, 0x00#8, 0x11#8, 0x6b#8, 0xc2#8, 0x19#8, 0x00#8, 0x54#8]

@[expose] def unRLE_obuf_to_output_FAST_blk_22 : FnMachBlock :=
  { startOff := 424,
    insts := [
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 2#5) (.gpr 17#5) .LSL 0 }
    ],
    term := some { inst := .bCond .CS 0x338#64 } }

private def unRLE_obuf_to_output_FAST_blkBytes_23 : List (BitVec 8) :=
  [0x02#8, 0x79#8, 0x62#8, 0xb8#8, 0x52#8, 0xfc#8, 0x48#8, 0xd3#8, 0x12#8, 0x3c#8, 0x00#8, 0xb9#8, 0xe4#8, 0x00#8, 0x00#8, 0x35#8]

@[expose] def unRLE_obuf_to_output_FAST_blk_23 : FnMachBlock :=
  { startOff := 432,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.RegOffset (.gpr 8#5) (.gpr 2#5) .UXTX 2) },
      { inst := .bitfield .W64 .UBFM (.gpr 18#5) (.gpr 2#5) 8 63 },
      { inst := .str .W32 (.gpr 18#5) (.Offset (.gpr 0#5) 0x3c#64) }
    ],
    term := some { inst := .cbz .W32 true (.gpr 4#5) 0x1c#64 } }

private def unRLE_obuf_to_output_FAST_blkBytes_24 : List (BitVec 8) :=
  [0x01#8, 0x1c#8, 0x80#8, 0xb9#8, 0x23#8, 0x04#8, 0x00#8, 0x11#8, 0x84#8, 0x79#8, 0x61#8, 0xb8#8, 0x7f#8, 0x00#8, 0x08#8, 0x71#8, 0xe1#8, 0x07#8, 0x81#8, 0x1a#8, 0x01#8, 0x1c#8, 0x00#8, 0xb9#8]

@[expose] def unRLE_obuf_to_output_FAST_blk_24 : FnMachBlock :=
  { startOff := 448,
    insts := [
      { inst := .ldr .W64 .W32 true (.gpr 1#5) (.Offset (.gpr 0#5) 0x1c#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 3#5) (.gpr 1#5) 1#12 false },
      { inst := .ldr .W32 .W32 false (.gpr 4#5) (.RegOffset (.gpr 12#5) (.gpr 1#5) .UXTX 2) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 3#5) 512#12 false },
      { inst := .condSelect .W32 .CSINC (.gpr 1#5) (.xzr) (.gpr 1#5) .EQ },
      { inst := .str .W32 (.gpr 1#5) (.Offset (.gpr 0#5) 0x1c#64) }
    ],
    term := none }

private def unRLE_obuf_to_output_FAST_blkBytes_25 : List (BitVec 8) :=
  [0x81#8, 0x04#8, 0x00#8, 0x51#8, 0x42#8, 0x1c#8, 0x00#8, 0x12#8, 0x04#8, 0x12#8, 0x00#8, 0x11#8, 0x3f#8, 0x04#8, 0x00#8, 0x71#8, 0x01#8, 0x18#8, 0x00#8, 0xb9#8, 0xe3#8, 0x17#8, 0x9f#8, 0x1a#8, 0x5f#8, 0x02#8, 0x11#8, 0x6b#8, 0x04#8, 0x44#8, 0x04#8, 0xb9#8, 0x42#8, 0x00#8, 0x03#8, 0x4a#8, 0x42#8, 0x10#8, 0x00#8, 0x11#8, 0x02#8, 0x10#8, 0x00#8, 0xb9#8, 0x02#8, 0x17#8, 0x00#8, 0x54#8]

@[expose] def unRLE_obuf_to_output_FAST_blk_25 : FnMachBlock :=
  { startOff := 472,
    insts := [
      { inst := .addSubImm .W32 .SUB (.gpr 1#5) (.gpr 4#5) 1#12 false },
      { inst := .logicalImm .W32 .AND (.gpr 2#5) (.gpr 2#5) 0xff000000ff#64 },
      { inst := .addSubImm .W32 .ADD (.gpr 4#5) (.gpr 16#5) 4#12 false },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 1#5) 1#12 false },
      { inst := .str .W32 (.gpr 1#5) (.Offset (.gpr 0#5) 0x18#64) },
      { inst := .condSelect .W32 .CSINC (.gpr 3#5) (.xzr) (.xzr) .NE },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 18#5) (.gpr 17#5) .LSL 0 },
      { inst := .str .W32 (.gpr 4#5) (.Offset (.gpr 0#5) 0x444#64) },
      { inst := .logicalShift .W32 .EOR (.gpr 2#5) (.gpr 2#5) (.gpr 3#5) .LSL 0 },
      { inst := .addSubImm .W32 .ADD (.gpr 2#5) (.gpr 2#5) 4#12 false },
      { inst := .str .W32 (.gpr 2#5) (.Offset (.gpr 0#5) 0x10#64) }
    ],
    term := some { inst := .bCond .CS 0x2e0#64 } }

private def unRLE_obuf_to_output_FAST_blkBytes_26 : List (BitVec 8) :=
  [0x11#8, 0x79#8, 0x72#8, 0xb8#8, 0x28#8, 0x1e#8, 0x00#8, 0x12#8, 0x31#8, 0x7e#8, 0x08#8, 0x53#8, 0x11#8, 0xa0#8, 0x07#8, 0x29#8, 0xe1#8, 0x00#8, 0x00#8, 0x35#8]

@[expose] def unRLE_obuf_to_output_FAST_blk_26 : FnMachBlock :=
  { startOff := 520,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 17#5) (.RegOffset (.gpr 8#5) (.gpr 18#5) .UXTX 2) },
      { inst := .logicalImm .W32 .AND (.gpr 8#5) (.gpr 17#5) 0xff000000ff#64 },
      { inst := .bitfield .W32 .UBFM (.gpr 17#5) (.gpr 17#5) 8 31 },
      { inst := .stp .W32 (.gpr 17#5) (.gpr 8#5) (.Offset (.gpr 0#5) 0x3c#64) }
    ],
    term := some { inst := .cbz .W32 true (.gpr 1#5) 0x1c#64 } }

private def unRLE_obuf_to_output_FAST_blkBytes_27 : List (BitVec 8) :=
  [0x11#8, 0x1c#8, 0x80#8, 0xb9#8, 0x32#8, 0x06#8, 0x00#8, 0x11#8, 0x81#8, 0x79#8, 0x71#8, 0xb8#8, 0x5f#8, 0x02#8, 0x08#8, 0x71#8, 0xf1#8, 0x07#8, 0x91#8, 0x1a#8, 0x11#8, 0x1c#8, 0x00#8, 0xb9#8]

@[expose] def unRLE_obuf_to_output_FAST_blk_27 : FnMachBlock :=
  { startOff := 540,
    insts := [
      { inst := .ldr .W64 .W32 true (.gpr 17#5) (.Offset (.gpr 0#5) 0x1c#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 18#5) (.gpr 17#5) 1#12 false },
      { inst := .ldr .W32 .W32 false (.gpr 1#5) (.RegOffset (.gpr 12#5) (.gpr 17#5) .UXTX 2) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 18#5) 512#12 false },
      { inst := .condSelect .W32 .CSINC (.gpr 17#5) (.xzr) (.gpr 17#5) .EQ },
      { inst := .str .W32 (.gpr 17#5) (.Offset (.gpr 0#5) 0x1c#64) }
    ],
    term := none }

private def unRLE_obuf_to_output_FAST_blkBytes_28 : List (BitVec 8) :=
  [0x31#8, 0x04#8, 0x00#8, 0x51#8, 0x10#8, 0x16#8, 0x00#8, 0x11#8, 0x3f#8, 0x06#8, 0x00#8, 0x71#8, 0x11#8, 0x18#8, 0x00#8, 0xb9#8, 0xf2#8, 0x17#8, 0x9f#8, 0x1a#8, 0x10#8, 0x44#8, 0x04#8, 0xb9#8, 0x08#8, 0x01#8, 0x12#8, 0x4a#8, 0x08#8, 0x40#8, 0x00#8, 0xb9#8, 0x02#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def unRLE_obuf_to_output_FAST_blk_28 : FnMachBlock :=
  { startOff := 564,
    insts := [
      { inst := .addSubImm .W32 .SUB (.gpr 17#5) (.gpr 1#5) 1#12 false },
      { inst := .addSubImm .W32 .ADD (.gpr 16#5) (.gpr 16#5) 5#12 false },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 17#5) 1#12 false },
      { inst := .str .W32 (.gpr 17#5) (.Offset (.gpr 0#5) 0x18#64) },
      { inst := .condSelect .W32 .CSINC (.gpr 18#5) (.xzr) (.xzr) .NE },
      { inst := .str .W32 (.gpr 16#5) (.Offset (.gpr 0#5) 0x444#64) },
      { inst := .logicalShift .W32 .EOR (.gpr 8#5) (.gpr 8#5) (.gpr 18#5) .LSL 0 },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 0#5) 0x40#64) }
    ],
    term := some { inst := .b 0x8#64 } }

private def unRLE_obuf_to_output_FAST_blkBytes_29 : List (BitVec 8) :=
  [0x04#8, 0x40#8, 0x00#8, 0xb9#8]

@[expose] def unRLE_obuf_to_output_FAST_blk_29 : FnMachBlock :=
  { startOff := 600,
    insts := [
      { inst := .str .W32 (.gpr 4#5) (.Offset (.gpr 0#5) 0x40#64) }
    ],
    term := none }

private def unRLE_obuf_to_output_FAST_blkBytes_30 : List (BitVec 8) :=
  [0x68#8, 0x21#8, 0x40#8, 0xb9#8, 0xe8#8, 0x13#8, 0x00#8, 0x34#8]

@[expose] def unRLE_obuf_to_output_FAST_blk_30 : FnMachBlock :=
  { startOff := 604,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 11#5) 0x20#64) }
    ],
    term := some { inst := .cbz .W32 false (.gpr 8#5) 0x27c#64 } }

private def unRLE_obuf_to_output_FAST_blkBytes_31 : List (BitVec 8) :=
  [0x08#8, 0x30#8, 0x40#8, 0x39#8, 0x6b#8, 0x0d#8, 0x40#8, 0xf9#8, 0x68#8, 0x01#8, 0x00#8, 0x39#8, 0x10#8, 0x70#8, 0x4c#8, 0xb9#8, 0x0b#8, 0x00#8, 0x40#8, 0xf9#8, 0x08#8, 0x61#8, 0x50#8, 0x4a#8, 0x71#8, 0x0d#8, 0x40#8, 0xf9#8, 0x72#8, 0x25#8, 0x40#8, 0xb9#8, 0xe8#8, 0x59#8, 0x68#8, 0xb8#8, 0x31#8, 0x06#8, 0x00#8, 0x91#8, 0x71#8, 0x0d#8, 0x00#8, 0xf9#8, 0x71#8, 0x21#8, 0x40#8, 0xb9#8, 0x10#8, 0x21#8, 0x10#8, 0x4a#8, 0x08#8, 0x10#8, 0x40#8, 0xb9#8, 0x08#8, 0x05#8, 0x00#8, 0x51#8, 0x10#8, 0x70#8, 0x0c#8, 0xb9#8, 0x30#8, 0x06#8, 0x00#8, 0x51#8, 0x51#8, 0x06#8, 0x00#8, 0x31#8, 0x08#8, 0x10#8, 0x00#8, 0xb9#8, 0x70#8, 0x45#8, 0x04#8, 0x29#8, 0x63#8, 0xec#8, 0xff#8, 0x54#8]

@[expose] def unRLE_obuf_to_output_FAST_blk_31 : FnMachBlock :=
  { startOff := 612,
    insts := [
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.Offset (.gpr 0#5) 0xc#64) },
      { inst := .ldr .W64 .X64 false (.gpr 11#5) (.Offset (.gpr 11#5) 0x18#64) },
      { inst := .str .B8 (.gpr 8#5) (.Offset (.gpr 11#5) 0x0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 16#5) (.Offset (.gpr 0#5) 0xc70#64) },
      { inst := .ldr .W64 .X64 false (.gpr 11#5) (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .logicalShift .W32 .EOR (.gpr 8#5) (.gpr 8#5) (.gpr 16#5) .LSR 24 },
      { inst := .ldr .W64 .X64 false (.gpr 17#5) (.Offset (.gpr 11#5) 0x18#64) },
      { inst := .ldr .W32 .W32 false (.gpr 18#5) (.Offset (.gpr 11#5) 0x24#64) },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.RegOffset (.gpr 15#5) (.gpr 8#5) .UXTW 2) },
      { inst := .addSubImm .W64 .ADD (.gpr 17#5) (.gpr 17#5) 1#12 false },
      { inst := .str .X64 (.gpr 17#5) (.Offset (.gpr 11#5) 0x18#64) },
      { inst := .ldr .W32 .W32 false (.gpr 17#5) (.Offset (.gpr 11#5) 0x20#64) },
      { inst := .logicalShift .W32 .EOR (.gpr 16#5) (.gpr 8#5) (.gpr 16#5) .LSL 8 },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x10#64) },
      { inst := .addSubImm .W32 .SUB (.gpr 8#5) (.gpr 8#5) 1#12 false },
      { inst := .str .W32 (.gpr 16#5) (.Offset (.gpr 0#5) 0xc70#64) },
      { inst := .addSubImm .W32 .SUB (.gpr 16#5) (.gpr 17#5) 1#12 false },
      { inst := .addSubImm .W32 .ADDS (.gpr 17#5) (.gpr 18#5) 1#12 false },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 0#5) 0x10#64) },
      { inst := .stp .W32 (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr 11#5) 0x20#64) }
    ],
    term := some { inst := .bCond .CC 0xfffffffffffffd8c#64 } }

private def unRLE_obuf_to_output_FAST_blkBytes_32 : List (BitVec 8) :=
  [0x71#8, 0x29#8, 0x40#8, 0xb9#8, 0x31#8, 0x06#8, 0x00#8, 0x11#8, 0x71#8, 0x29#8, 0x00#8, 0xb9#8, 0x5f#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def unRLE_obuf_to_output_FAST_blk_32 : FnMachBlock :=
  { startOff := 696,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 17#5) (.Offset (.gpr 11#5) 0x28#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 17#5) (.gpr 17#5) 1#12 false },
      { inst := .str .W32 (.gpr 17#5) (.Offset (.gpr 11#5) 0x28#64) }
    ],
    term := some { inst := .b 0xfffffffffffffd7c#64 } }

private def unRLE_obuf_to_output_FAST_blkBytes_33 : List (BitVec 8) :=
  [0x02#8, 0x40#8, 0x00#8, 0xb9#8, 0xe4#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def unRLE_obuf_to_output_FAST_blk_33 : FnMachBlock :=
  { startOff := 712,
    insts := [
      { inst := .str .W32 (.gpr 2#5) (.Offset (.gpr 0#5) 0x40#64) }
    ],
    term := some { inst := .b 0xffffffffffffff90#64 } }

private def unRLE_obuf_to_output_FAST_blkBytes_34 : List (BitVec 8) :=
  [0x12#8, 0x40#8, 0x00#8, 0xb9#8, 0xe2#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def unRLE_obuf_to_output_FAST_blk_34 : FnMachBlock :=
  { startOff := 720,
    insts := [
      { inst := .str .W32 (.gpr 18#5) (.Offset (.gpr 0#5) 0x40#64) }
    ],
    term := some { inst := .b 0xffffffffffffff88#64 } }

private def unRLE_obuf_to_output_FAST_blkBytes_35 : List (BitVec 8) :=
  [0x08#8, 0x4a#8, 0x9f#8, 0x52#8, 0x0c#8, 0x00#8, 0x40#8, 0xf9#8, 0x0d#8, 0x28#8, 0x40#8, 0xb9#8, 0x0e#8, 0x68#8, 0x68#8, 0xb8#8, 0x08#8, 0xd4#8, 0x90#8, 0x52#8, 0x09#8, 0x70#8, 0x4c#8, 0xb9#8, 0x28#8, 0x00#8, 0xa0#8, 0x72#8, 0x0a#8, 0x30#8, 0x40#8, 0x39#8, 0x03#8, 0x10#8, 0x40#8, 0xb9#8, 0xb1#8, 0x7d#8, 0x08#8, 0x1b#8, 0x88#8, 0x21#8, 0x40#8, 0xb9#8, 0x02#8, 0x44#8, 0x44#8, 0xb9#8, 0x10#8, 0x84#8, 0x47#8, 0x29#8, 0x0b#8, 0x28#8, 0x46#8, 0xf9#8, 0x8c#8, 0x0d#8, 0x40#8, 0xf9#8, 0xcf#8, 0x05#8, 0x00#8, 0x11#8, 0x12#8, 0x00#8, 0x00#8, 0x90#8, 0x52#8, 0x02#8, 0x00#8, 0x91#8, 0xed#8, 0x03#8, 0x08#8, 0x2a#8]

@[expose] def unRLE_obuf_to_output_FAST_blk_35 : FnMachBlock :=
  { startOff := 728,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0xfa50#16 0 },
      { inst := .ldr .W64 .X64 false (.gpr 12#5) (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 13#5) (.Offset (.gpr 0#5) 0x28#64) },
      { inst := .ldr .W32 .W32 false (.gpr 14#5) (.RegOffset (.gpr 0#5) (.gpr 8#5) .UXTX 0) },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x86a0#16 0 },
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.Offset (.gpr 0#5) 0xc70#64) },
      { inst := .moveWide .W32 .MOVK (.gpr 8#5) 0x1#16 16 },
      { inst := .ldr .W32 .B8 false (.gpr 10#5) (.Offset (.gpr 0#5) 0xc#64) },
      { inst := .ldr .W32 .W32 false (.gpr 3#5) (.Offset (.gpr 0#5) 0x10#64) },
      { inst := .dataProc3 .W32 .MADD (.gpr 17#5) (.gpr 13#5) (.gpr 8#5) (.xzr) },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 12#5) 0x20#64) },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.Offset (.gpr 0#5) 0x444#64) },
      { inst := .ldp .W32 false (.gpr 16#5) (.gpr 1#5) (.Offset (.gpr 0#5) 0x3c#64) },
      { inst := .ldr .W64 .X64 false (.gpr 11#5) (.Offset (.gpr 0#5) 0xc50#64) },
      { inst := .ldr .W64 .X64 false (.gpr 12#5) (.Offset (.gpr 12#5) 0x18#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 15#5) (.gpr 14#5) 1#12 false },
      { inst := .nop, reloc := .adrpAdd 1 (.sym "BZ2_crc32Table" false) 0 (.gpr 18#5) },
      { inst := .logicalShift .W32 .ORR (.gpr 13#5) (.xzr) (.gpr 8#5) .LSL 0 }
    ],
    term := none }

private def unRLE_obuf_to_output_FAST_blkBytes_36 : List (BitVec 8) :=
  [0x7f#8, 0x04#8, 0x00#8, 0x71#8, 0x0b#8, 0x03#8, 0x00#8, 0x54#8]

@[expose] def unRLE_obuf_to_output_FAST_blk_36 : FnMachBlock :=
  { startOff := 804,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 3#5) 1#12 false }
    ],
    term := some { inst := .bCond .LT 0x60#64 } }

private def unRLE_obuf_to_output_FAST_blkBytes_37 : List (BitVec 8) :=
  [0x4d#8, 0x0b#8, 0x00#8, 0x34#8]

@[expose] def unRLE_obuf_to_output_FAST_blk_37 : FnMachBlock :=
  { startOff := 812,
    insts := [
    ],
    term := some { inst := .cbz .W32 false (.gpr 13#5) 0x168#64 } }

private def unRLE_obuf_to_output_FAST_blkBytes_38 : List (BitVec 8) :=
  [0xe6#8, 0x03#8, 0x03#8, 0x2a#8, 0xe4#8, 0x03#8, 0x1f#8, 0xaa#8, 0xe5#8, 0x03#8, 0x0d#8, 0x2a#8, 0xc6#8, 0x04#8, 0x00#8, 0xd1#8]

@[expose] def unRLE_obuf_to_output_FAST_blk_38 : FnMachBlock :=
  { startOff := 816,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 6#5) (.xzr) (.gpr 3#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 4#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 5#5) (.xzr) (.gpr 13#5) .LSL 0 },
      { inst := .addSubImm .W64 .SUB (.gpr 6#5) (.gpr 6#5) 1#12 false }
    ],
    term := none }

private def unRLE_obuf_to_output_FAST_blkBytes_39 : List (BitVec 8) :=
  [0xdf#8, 0x00#8, 0x04#8, 0x6b#8, 0x20#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def unRLE_obuf_to_output_FAST_blk_39 : FnMachBlock :=
  { startOff := 832,
    insts := [
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 6#5) (.gpr 4#5) .LSL 0 }
    ],
    term := some { inst := .bCond .EQ 0x24#64 } }

private def unRLE_obuf_to_output_FAST_blkBytes_40 : List (BitVec 8) :=
  [0x47#8, 0x61#8, 0x49#8, 0x4a#8, 0x8a#8, 0x69#8, 0x24#8, 0x38#8, 0x84#8, 0x04#8, 0x00#8, 0x91#8, 0xbf#8, 0x00#8, 0x04#8, 0x6b#8, 0x47#8, 0x5a#8, 0x67#8, 0xb8#8, 0xe9#8, 0x20#8, 0x09#8, 0x4a#8, 0x01#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def unRLE_obuf_to_output_FAST_blk_40 : FnMachBlock :=
  { startOff := 840,
    insts := [
      { inst := .logicalShift .W32 .EOR (.gpr 7#5) (.gpr 10#5) (.gpr 9#5) .LSR 24 },
      { inst := .str .B8 (.gpr 10#5) (.RegOffset (.gpr 12#5) (.gpr 4#5) .UXTX 0) },
      { inst := .addSubImm .W64 .ADD (.gpr 4#5) (.gpr 4#5) 1#12 false },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 5#5) (.gpr 4#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 7#5) (.RegOffset (.gpr 18#5) (.gpr 7#5) .UXTW 2) },
      { inst := .logicalShift .W32 .EOR (.gpr 9#5) (.gpr 7#5) (.gpr 9#5) .LSL 8 }
    ],
    term := some { inst := .bCond .NE 0xffffffffffffffe0#64 } }

private def unRLE_obuf_to_output_FAST_blkBytes_41 : List (BitVec 8) :=
  [0x49#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def unRLE_obuf_to_output_FAST_blk_41 : FnMachBlock :=
  { startOff := 868,
    insts := [
    ],
    term := some { inst := .b 0x124#64 } }

private def unRLE_obuf_to_output_FAST_blkBytes_42 : List (BitVec 8) :=
  [0xad#8, 0x01#8, 0x04#8, 0x4b#8, 0x8c#8, 0x01#8, 0x04#8, 0x8b#8, 0xed#8, 0x0b#8, 0x00#8, 0x34#8]

@[expose] def unRLE_obuf_to_output_FAST_blk_42 : FnMachBlock :=
  { startOff := 872,
    insts := [
      { inst := .addSubShift .W32 .SUB (.gpr 13#5) (.gpr 13#5) (.gpr 4#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 12#5) (.gpr 12#5) (.gpr 4#5) .LSL 0 }
    ],
    term := some { inst := .cbz .W32 false (.gpr 13#5) 0x17c#64 } }

private def unRLE_obuf_to_output_FAST_blkBytes_43 : List (BitVec 8) :=
  [0x43#8, 0x61#8, 0x49#8, 0x4a#8, 0x8a#8, 0x15#8, 0x00#8, 0x38#8, 0xad#8, 0x05#8, 0x00#8, 0x51#8, 0x43#8, 0x5a#8, 0x63#8, 0xb8#8, 0x69#8, 0x20#8, 0x09#8, 0x4a#8]

@[expose] def unRLE_obuf_to_output_FAST_blk_43 : FnMachBlock :=
  { startOff := 884,
    insts := [
      { inst := .logicalShift .W32 .EOR (.gpr 3#5) (.gpr 10#5) (.gpr 9#5) .LSR 24 },
      { inst := .str .B8 (.gpr 10#5) (.PostIndex (.gpr 12#5) 0x1#64) },
      { inst := .addSubImm .W32 .SUB (.gpr 13#5) (.gpr 13#5) 1#12 false },
      { inst := .ldr .W32 .W32 false (.gpr 3#5) (.RegOffset (.gpr 18#5) (.gpr 3#5) .UXTW 2) },
      { inst := .logicalShift .W32 .EOR (.gpr 9#5) (.gpr 3#5) (.gpr 9#5) .LSL 8 }
    ],
    term := none }

private def unRLE_obuf_to_output_FAST_blkBytes_44 : List (BitVec 8) :=
  [0xe4#8, 0x03#8, 0x02#8, 0x2a#8, 0xe5#8, 0x03#8, 0x01#8, 0x2a#8, 0x5f#8, 0x00#8, 0x0f#8, 0x6b#8, 0x8c#8, 0x0a#8, 0x00#8, 0x54#8]

@[expose] def unRLE_obuf_to_output_FAST_blk_44 : FnMachBlock :=
  { startOff := 904,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 4#5) (.xzr) (.gpr 2#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 5#5) (.xzr) (.gpr 1#5) .LSL 0 },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 2#5) (.gpr 15#5) .LSL 0 }
    ],
    term := some { inst := .bCond .GT 0x150#64 } }

private def unRLE_obuf_to_output_FAST_blkBytes_45 : List (BitVec 8) :=
  [0xe0#8, 0x0a#8, 0x00#8, 0x54#8]

@[expose] def unRLE_obuf_to_output_FAST_blk_45 : FnMachBlock :=
  { startOff := 920,
    insts := [
    ],
    term := some { inst := .bCond .EQ 0x15c#64 } }

private def unRLE_obuf_to_output_FAST_blkBytes_46 : List (BitVec 8) :=
  [0x1f#8, 0x02#8, 0x11#8, 0x6b#8, 0x22#8, 0x0a#8, 0x00#8, 0x54#8]

@[expose] def unRLE_obuf_to_output_FAST_blk_46 : FnMachBlock :=
  { startOff := 924,
    insts := [
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 16#5) (.gpr 17#5) .LSL 0 }
    ],
    term := some { inst := .bCond .CS 0x144#64 } }

private def unRLE_obuf_to_output_FAST_blkBytes_47 : List (BitVec 8) :=
  [0x6a#8, 0x59#8, 0x70#8, 0xb8#8, 0x82#8, 0x04#8, 0x00#8, 0x11#8, 0x41#8, 0x1d#8, 0x00#8, 0x12#8, 0x50#8, 0xfd#8, 0x48#8, 0xd3#8, 0xaa#8, 0x1c#8, 0x00#8, 0x12#8, 0x3f#8, 0x00#8, 0x05#8, 0x6b#8, 0x81#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def unRLE_obuf_to_output_FAST_blk_47 : FnMachBlock :=
  { startOff := 932,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.RegOffset (.gpr 11#5) (.gpr 16#5) .UXTW 2) },
      { inst := .addSubImm .W32 .ADD (.gpr 2#5) (.gpr 4#5) 1#12 false },
      { inst := .logicalImm .W32 .AND (.gpr 1#5) (.gpr 10#5) 0xff000000ff#64 },
      { inst := .bitfield .W64 .UBFM (.gpr 16#5) (.gpr 10#5) 8 63 },
      { inst := .logicalImm .W32 .AND (.gpr 10#5) (.gpr 5#5) 0xff000000ff#64 },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 1#5) (.gpr 5#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0x10#64 } }

private def unRLE_obuf_to_output_FAST_blkBytes_48 : List (BitVec 8) :=
  [0x9f#8, 0x00#8, 0x0e#8, 0x6b#8, 0x81#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def unRLE_obuf_to_output_FAST_blk_48 : FnMachBlock :=
  { startOff := 960,
    insts := [
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 4#5) (.gpr 14#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0x10#64 } }

private def unRLE_obuf_to_output_FAST_blkBytes_49 : List (BitVec 8) :=
  [0xe1#8, 0x03#8, 0x05#8, 0x2a#8]

@[expose] def unRLE_obuf_to_output_FAST_blk_49 : FnMachBlock :=
  { startOff := 968,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 1#5) (.xzr) (.gpr 5#5) .LSL 0 }
    ],
    term := none }

private def unRLE_obuf_to_output_FAST_blkBytes_50 : List (BitVec 8) :=
  [0x4d#8, 0xfd#8, 0xff#8, 0x35#8]

@[expose] def unRLE_obuf_to_output_FAST_blk_50 : FnMachBlock :=
  { startOff := 972,
    insts := [
    ],
    term := some { inst := .cbz .W32 true (.gpr 13#5) 0xffffffffffffffa8#64 } }

private def unRLE_obuf_to_output_FAST_blkBytes_51 : List (BitVec 8) :=
  [0x47#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def unRLE_obuf_to_output_FAST_blk_51 : FnMachBlock :=
  { startOff := 976,
    insts := [
    ],
    term := some { inst := .b 0x11c#64 } }

private def unRLE_obuf_to_output_FAST_blkBytes_52 : List (BitVec 8) :=
  [0x1f#8, 0x02#8, 0x11#8, 0x6b#8, 0x62#8, 0x08#8, 0x00#8, 0x54#8]

@[expose] def unRLE_obuf_to_output_FAST_blk_52 : FnMachBlock :=
  { startOff := 980,
    insts := [
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 16#5) (.gpr 17#5) .LSL 0 }
    ],
    term := some { inst := .bCond .CS 0x10c#64 } }

private def unRLE_obuf_to_output_FAST_blkBytes_53 : List (BitVec 8) :=
  [0x66#8, 0x79#8, 0x70#8, 0xb8#8, 0x81#8, 0x08#8, 0x00#8, 0x11#8, 0x43#8, 0x00#8, 0x80#8, 0x52#8, 0x3f#8, 0x00#8, 0x0f#8, 0x6b#8, 0xc2#8, 0x05#8, 0x00#8, 0x11#8, 0xe1#8, 0x03#8, 0x05#8, 0x2a#8, 0xd0#8, 0xfc#8, 0x48#8, 0xd3#8, 0x60#8, 0xf9#8, 0xff#8, 0x54#8]

@[expose] def unRLE_obuf_to_output_FAST_blk_53 : FnMachBlock :=
  { startOff := 988,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 6#5) (.RegOffset (.gpr 11#5) (.gpr 16#5) .UXTX 2) },
      { inst := .addSubImm .W32 .ADD (.gpr 1#5) (.gpr 4#5) 2#12 false },
      { inst := .moveWide .W32 .MOVZ (.gpr 3#5) 0x2#16 0 },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 1#5) (.gpr 15#5) .LSL 0 },
      { inst := .addSubImm .W32 .ADD (.gpr 2#5) (.gpr 14#5) 1#12 false },
      { inst := .logicalShift .W32 .ORR (.gpr 1#5) (.xzr) (.gpr 5#5) .LSL 0 },
      { inst := .bitfield .W64 .UBFM (.gpr 16#5) (.gpr 6#5) 8 63 }
    ],
    term := some { inst := .bCond .EQ 0xffffffffffffff2c#64 } }

private def unRLE_obuf_to_output_FAST_blkBytes_54 : List (BitVec 8) :=
  [0xc1#8, 0x1c#8, 0x00#8, 0x12#8, 0x82#8, 0x08#8, 0x00#8, 0x11#8, 0x3f#8, 0x00#8, 0x05#8, 0x6b#8, 0xe1#8, 0xf8#8, 0xff#8, 0x54#8]

@[expose] def unRLE_obuf_to_output_FAST_blk_54 : FnMachBlock :=
  { startOff := 1020,
    insts := [
      { inst := .logicalImm .W32 .AND (.gpr 1#5) (.gpr 6#5) 0xff000000ff#64 },
      { inst := .addSubImm .W32 .ADD (.gpr 2#5) (.gpr 4#5) 2#12 false },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 1#5) (.gpr 5#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0xffffffffffffff1c#64 } }

private def unRLE_obuf_to_output_FAST_blkBytes_55 : List (BitVec 8) :=
  [0x1f#8, 0x02#8, 0x11#8, 0x6b#8, 0xa2#8, 0x06#8, 0x00#8, 0x54#8]

@[expose] def unRLE_obuf_to_output_FAST_blk_55 : FnMachBlock :=
  { startOff := 1036,
    insts := [
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 16#5) (.gpr 17#5) .LSL 0 }
    ],
    term := some { inst := .bCond .CS 0xd4#64 } }

private def unRLE_obuf_to_output_FAST_blkBytes_56 : List (BitVec 8) :=
  [0x67#8, 0x79#8, 0x70#8, 0xb8#8, 0x90#8, 0x0c#8, 0x00#8, 0x11#8, 0x63#8, 0x00#8, 0x80#8, 0x52#8, 0x1f#8, 0x02#8, 0x0f#8, 0x6b#8, 0xc2#8, 0x05#8, 0x00#8, 0x11#8, 0xe1#8, 0x03#8, 0x05#8, 0x2a#8, 0xe6#8, 0xfc#8, 0x48#8, 0xd3#8, 0xf0#8, 0x03#8, 0x06#8, 0x2a#8, 0x80#8, 0xf7#8, 0xff#8, 0x54#8]

@[expose] def unRLE_obuf_to_output_FAST_blk_56 : FnMachBlock :=
  { startOff := 1044,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 7#5) (.RegOffset (.gpr 11#5) (.gpr 16#5) .UXTX 2) },
      { inst := .addSubImm .W32 .ADD (.gpr 16#5) (.gpr 4#5) 3#12 false },
      { inst := .moveWide .W32 .MOVZ (.gpr 3#5) 0x3#16 0 },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 16#5) (.gpr 15#5) .LSL 0 },
      { inst := .addSubImm .W32 .ADD (.gpr 2#5) (.gpr 14#5) 1#12 false },
      { inst := .logicalShift .W32 .ORR (.gpr 1#5) (.xzr) (.gpr 5#5) .LSL 0 },
      { inst := .bitfield .W64 .UBFM (.gpr 6#5) (.gpr 7#5) 8 63 },
      { inst := .logicalShift .W32 .ORR (.gpr 16#5) (.xzr) (.gpr 6#5) .LSL 0 }
    ],
    term := some { inst := .bCond .EQ 0xfffffffffffffef0#64 } }

private def unRLE_obuf_to_output_FAST_blkBytes_57 : List (BitVec 8) :=
  [0xe1#8, 0x1c#8, 0x00#8, 0x12#8, 0x82#8, 0x0c#8, 0x00#8, 0x11#8, 0xf0#8, 0x03#8, 0x06#8, 0x2a#8, 0x3f#8, 0x00#8, 0x05#8, 0x6b#8, 0xe1#8, 0xf6#8, 0xff#8, 0x54#8]

@[expose] def unRLE_obuf_to_output_FAST_blk_57 : FnMachBlock :=
  { startOff := 1080,
    insts := [
      { inst := .logicalImm .W32 .AND (.gpr 1#5) (.gpr 7#5) 0xff000000ff#64 },
      { inst := .addSubImm .W32 .ADD (.gpr 2#5) (.gpr 4#5) 3#12 false },
      { inst := .logicalShift .W32 .ORR (.gpr 16#5) (.xzr) (.gpr 6#5) .LSL 0 },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 1#5) (.gpr 5#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0xfffffffffffffedc#64 } }

private def unRLE_obuf_to_output_FAST_blkBytes_58 : List (BitVec 8) :=
  [0xdf#8, 0x00#8, 0x11#8, 0x6b#8, 0xa2#8, 0x04#8, 0x00#8, 0x54#8]

@[expose] def unRLE_obuf_to_output_FAST_blk_58 : FnMachBlock :=
  { startOff := 1100,
    insts := [
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 6#5) (.gpr 17#5) .LSL 0 }
    ],
    term := some { inst := .bCond .CS 0x94#64 } }

private def unRLE_obuf_to_output_FAST_blkBytes_59 : List (BitVec 8) :=
  [0x70#8, 0x79#8, 0x66#8, 0xb8#8, 0x01#8, 0xfe#8, 0x48#8, 0xd3#8, 0x3f#8, 0x00#8, 0x11#8, 0x6b#8, 0x22#8, 0x04#8, 0x00#8, 0x54#8]

@[expose] def unRLE_obuf_to_output_FAST_blk_59 : FnMachBlock :=
  { startOff := 1108,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 16#5) (.RegOffset (.gpr 11#5) (.gpr 6#5) .UXTX 2) },
      { inst := .bitfield .W64 .UBFM (.gpr 1#5) (.gpr 16#5) 8 63 },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 1#5) (.gpr 17#5) .LSL 0 }
    ],
    term := some { inst := .bCond .CS 0x84#64 } }

private def unRLE_obuf_to_output_FAST_blkBytes_60 : List (BitVec 8) :=
  [0x61#8, 0x79#8, 0x61#8, 0xb8#8, 0x02#8, 0x1e#8, 0x00#8, 0x12#8, 0x43#8, 0x10#8, 0x00#8, 0x11#8, 0x82#8, 0x14#8, 0x00#8, 0x11#8, 0x30#8, 0x7c#8, 0x08#8, 0x53#8, 0x21#8, 0x1c#8, 0x00#8, 0x12#8, 0xaa#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def unRLE_obuf_to_output_FAST_blk_60 : FnMachBlock :=
  { startOff := 1124,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 1#5) (.RegOffset (.gpr 11#5) (.gpr 1#5) .UXTX 2) },
      { inst := .logicalImm .W32 .AND (.gpr 2#5) (.gpr 16#5) 0xff000000ff#64 },
      { inst := .addSubImm .W32 .ADD (.gpr 3#5) (.gpr 2#5) 4#12 false },
      { inst := .addSubImm .W32 .ADD (.gpr 2#5) (.gpr 4#5) 5#12 false },
      { inst := .bitfield .W32 .UBFM (.gpr 16#5) (.gpr 1#5) 8 31 },
      { inst := .logicalImm .W32 .AND (.gpr 1#5) (.gpr 1#5) 0xff000000ff#64 }
    ],
    term := some { inst := .b 0xfffffffffffffea8#64 } }

private def unRLE_obuf_to_output_FAST_blkBytes_61 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x1f#8, 0x2a#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def unRLE_obuf_to_output_FAST_blk_61 : FnMachBlock :=
  { startOff := 1152,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 0#5) (.xzr) (.xzr) .LSL 0 }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

private def unRLE_obuf_to_output_FAST_blkBytes_62 : List (BitVec 8) :=
  [0xed#8, 0x03#8, 0x1f#8, 0x2a#8, 0x8c#8, 0x01#8, 0x04#8, 0x8b#8, 0x63#8, 0x00#8, 0x04#8, 0x4b#8]

@[expose] def unRLE_obuf_to_output_FAST_blk_62 : FnMachBlock :=
  { startOff := 1160,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 13#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 12#5) (.gpr 12#5) (.gpr 4#5) .LSL 0 },
      { inst := .addSubShift .W32 .SUB (.gpr 3#5) (.gpr 3#5) (.gpr 4#5) .LSL 0 }
    ],
    term := none }

private def unRLE_obuf_to_output_FAST_blkBytes_63 : List (BitVec 8) :=
  [0x0e#8, 0x00#8, 0x40#8, 0xf9#8, 0x08#8, 0x01#8, 0x0d#8, 0x4b#8, 0xcf#8, 0x25#8, 0x40#8, 0xb9#8, 0xe8#8, 0x01#8, 0x08#8, 0x2b#8, 0xc8#8, 0x25#8, 0x00#8, 0xb9#8, 0x83#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def unRLE_obuf_to_output_FAST_blk_63 : FnMachBlock :=
  { startOff := 1172,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 14#5) (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .addSubShift .W32 .SUB (.gpr 8#5) (.gpr 8#5) (.gpr 13#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 15#5) (.Offset (.gpr 14#5) 0x24#64) },
      { inst := .addSubShift .W32 .ADDS (.gpr 8#5) (.gpr 15#5) (.gpr 8#5) .LSL 0 },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 14#5) 0x24#64) }
    ],
    term := some { inst := .bCond .CC 0x10#64 } }

private def unRLE_obuf_to_output_FAST_blkBytes_64 : List (BitVec 8) :=
  [0xc8#8, 0x29#8, 0x40#8, 0xb9#8, 0x08#8, 0x05#8, 0x00#8, 0x11#8, 0xc8#8, 0x29#8, 0x00#8, 0xb9#8]

@[expose] def unRLE_obuf_to_output_FAST_blk_64 : FnMachBlock :=
  { startOff := 1196,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 14#5) 0x28#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 8#5) 1#12 false },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 14#5) 0x28#64) }
    ],
    term := none }

private def unRLE_obuf_to_output_FAST_blkBytes_65 : List (BitVec 8) :=
  [0xe8#8, 0x03#8, 0x1f#8, 0x2a#8, 0x09#8, 0x70#8, 0x0c#8, 0xb9#8, 0x0a#8, 0x30#8, 0x00#8, 0x39#8, 0x03#8, 0x10#8, 0x00#8, 0xb9#8, 0x02#8, 0x44#8, 0x04#8, 0xb9#8, 0x0b#8, 0x28#8, 0x06#8, 0xf9#8, 0x10#8, 0x84#8, 0x07#8, 0x29#8, 0xcc#8, 0x0d#8, 0x00#8, 0xf9#8, 0xcd#8, 0x21#8, 0x00#8, 0xb9#8]

@[expose] def unRLE_obuf_to_output_FAST_blk_65 : FnMachBlock :=
  { startOff := 1208,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 8#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 0#5) 0xc70#64) },
      { inst := .str .B8 (.gpr 10#5) (.Offset (.gpr 0#5) 0xc#64) },
      { inst := .str .W32 (.gpr 3#5) (.Offset (.gpr 0#5) 0x10#64) },
      { inst := .str .W32 (.gpr 2#5) (.Offset (.gpr 0#5) 0x444#64) },
      { inst := .str .X64 (.gpr 11#5) (.Offset (.gpr 0#5) 0xc50#64) },
      { inst := .stp .W32 (.gpr 16#5) (.gpr 1#5) (.Offset (.gpr 0#5) 0x3c#64) },
      { inst := .str .X64 (.gpr 12#5) (.Offset (.gpr 14#5) 0x18#64) },
      { inst := .str .W32 (.gpr 13#5) (.Offset (.gpr 14#5) 0x20#64) }
    ],
    term := none }

private def unRLE_obuf_to_output_FAST_blkBytes_66 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x08#8, 0x2a#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def unRLE_obuf_to_output_FAST_blk_66 : FnMachBlock :=
  { startOff := 1244,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 0#5) (.xzr) (.gpr 8#5) .LSL 0 }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

private def unRLE_obuf_to_output_FAST_blkBytes_67 : List (BitVec 8) :=
  [0x20#8, 0x00#8, 0x80#8, 0x52#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def unRLE_obuf_to_output_FAST_blk_67 : FnMachBlock :=
  { startOff := 1252,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 0#5) 0x1#16 0 }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

private def unRLE_obuf_to_output_FAST_blkBytes_68 : List (BitVec 8) :=
  [0x23#8, 0x00#8, 0x80#8, 0x52#8, 0xe9#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def unRLE_obuf_to_output_FAST_blk_68 : FnMachBlock :=
  { startOff := 1260,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 3#5) 0x1#16 0 }
    ],
    term := some { inst := .b 0xffffffffffffffa4#64 } }

private def unRLE_obuf_to_output_FAST_blkBytes_69 : List (BitVec 8) :=
  [0xe3#8, 0x03#8, 0x1f#8, 0x2a#8, 0xe2#8, 0x03#8, 0x0f#8, 0x2a#8, 0xe1#8, 0x03#8, 0x05#8, 0x2a#8, 0xe5#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def unRLE_obuf_to_output_FAST_blk_69 : FnMachBlock :=
  { startOff := 1268,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 3#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 2#5) (.xzr) (.gpr 15#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 1#5) (.xzr) (.gpr 5#5) .LSL 0 }
    ],
    term := some { inst := .b 0xffffffffffffff94#64 } }

@[expose] def unRLE_obuf_to_output_FASTMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [(.sym "BZ2_rNums" false, 0, 0), (.sym "BZ2_crc32Table" false, 0, 0)],
    blocks := (List.append (List.append (List.append [unRLE_obuf_to_output_FAST_blk_0, unRLE_obuf_to_output_FAST_blk_1, unRLE_obuf_to_output_FAST_blk_2, unRLE_obuf_to_output_FAST_blk_3, unRLE_obuf_to_output_FAST_blk_4, unRLE_obuf_to_output_FAST_blk_5, unRLE_obuf_to_output_FAST_blk_6, unRLE_obuf_to_output_FAST_blk_7] [unRLE_obuf_to_output_FAST_blk_8, unRLE_obuf_to_output_FAST_blk_9, unRLE_obuf_to_output_FAST_blk_10, unRLE_obuf_to_output_FAST_blk_11, unRLE_obuf_to_output_FAST_blk_12, unRLE_obuf_to_output_FAST_blk_13, unRLE_obuf_to_output_FAST_blk_14, unRLE_obuf_to_output_FAST_blk_15, unRLE_obuf_to_output_FAST_blk_16]) (List.append [unRLE_obuf_to_output_FAST_blk_17, unRLE_obuf_to_output_FAST_blk_18, unRLE_obuf_to_output_FAST_blk_19, unRLE_obuf_to_output_FAST_blk_20, unRLE_obuf_to_output_FAST_blk_21, unRLE_obuf_to_output_FAST_blk_22, unRLE_obuf_to_output_FAST_blk_23, unRLE_obuf_to_output_FAST_blk_24, unRLE_obuf_to_output_FAST_blk_25] [unRLE_obuf_to_output_FAST_blk_26, unRLE_obuf_to_output_FAST_blk_27, unRLE_obuf_to_output_FAST_blk_28, unRLE_obuf_to_output_FAST_blk_29, unRLE_obuf_to_output_FAST_blk_30, unRLE_obuf_to_output_FAST_blk_31, unRLE_obuf_to_output_FAST_blk_32, unRLE_obuf_to_output_FAST_blk_33, unRLE_obuf_to_output_FAST_blk_34])) (List.append (List.append [unRLE_obuf_to_output_FAST_blk_35, unRLE_obuf_to_output_FAST_blk_36, unRLE_obuf_to_output_FAST_blk_37, unRLE_obuf_to_output_FAST_blk_38, unRLE_obuf_to_output_FAST_blk_39, unRLE_obuf_to_output_FAST_blk_40, unRLE_obuf_to_output_FAST_blk_41, unRLE_obuf_to_output_FAST_blk_42] [unRLE_obuf_to_output_FAST_blk_43, unRLE_obuf_to_output_FAST_blk_44, unRLE_obuf_to_output_FAST_blk_45, unRLE_obuf_to_output_FAST_blk_46, unRLE_obuf_to_output_FAST_blk_47, unRLE_obuf_to_output_FAST_blk_48, unRLE_obuf_to_output_FAST_blk_49, unRLE_obuf_to_output_FAST_blk_50, unRLE_obuf_to_output_FAST_blk_51]) (List.append [unRLE_obuf_to_output_FAST_blk_52, unRLE_obuf_to_output_FAST_blk_53, unRLE_obuf_to_output_FAST_blk_54, unRLE_obuf_to_output_FAST_blk_55, unRLE_obuf_to_output_FAST_blk_56, unRLE_obuf_to_output_FAST_blk_57, unRLE_obuf_to_output_FAST_blk_58, unRLE_obuf_to_output_FAST_blk_59, unRLE_obuf_to_output_FAST_blk_60] [unRLE_obuf_to_output_FAST_blk_61, unRLE_obuf_to_output_FAST_blk_62, unRLE_obuf_to_output_FAST_blk_63, unRLE_obuf_to_output_FAST_blk_64, unRLE_obuf_to_output_FAST_blk_65, unRLE_obuf_to_output_FAST_blk_66, unRLE_obuf_to_output_FAST_blk_67, unRLE_obuf_to_output_FAST_blk_68, unRLE_obuf_to_output_FAST_blk_69]))) }

@[expose] def unRLE_obuf_to_output_FAST_blockIns_c0 : List FnBlockInHint := [
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 11#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 16#5, .i64), (.gpr 8#5, .i64), (.gpr 0#5, .i64), (.gpr 11#5, .i64), (.gpr 15#5, .i64), (.gpr 10#5, .i64), (.gpr 9#5, .i64), (.gpr 12#5, .i64), (.gpr 13#5, .i64), (.gpr 14#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 0#5, .i64), (.gpr 11#5, .i64), (.gpr 15#5, .i64), (.gpr 10#5, .i64), (.gpr 9#5, .i64), (.gpr 12#5, .i64), (.gpr 13#5, .i64), (.gpr 14#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 10#5, .i64), (.gpr 9#5, .i64), (.gpr 12#5, .i64), (.gpr 11#5, .i64), (.gpr 15#5, .i64), (.gpr 13#5, .i64), (.gpr 14#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 9#5, .i64), (.gpr 16#5, .i64), (.gpr 18#5, .i64), (.gpr 12#5, .i64), (.gpr 11#5, .i64), (.gpr 15#5, .i64), (.gpr 13#5, .i64), (.gpr 10#5, .i64), (.gpr 14#5, .i64)], hasFlags := true },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 8#5, .i64), (.gpr 9#5, .i64), (.gpr 16#5, .i64), (.gpr 18#5, .i64), (.gpr 12#5, .i64), (.gpr 11#5, .i64), (.gpr 15#5, .i64), (.gpr 13#5, .i64), (.gpr 10#5, .i64), (.gpr 14#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 2#5, .i64), (.gpr 16#5, .i64), (.gpr 18#5, .i64), (.gpr 12#5, .i64), (.gpr 11#5, .i64), (.gpr 1#5, .i64), (.gpr 15#5, .i64), (.gpr 17#5, .i64), (.gpr 13#5, .i64), (.gpr 10#5, .i64), (.gpr 14#5, .i64), (.gpr 9#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 12#5, .i64), (.gpr 16#5, .i64), (.gpr 18#5, .i64), (.gpr 11#5, .i64), (.gpr 4#5, .i64), (.gpr 1#5, .i64), (.gpr 15#5, .i64), (.gpr 3#5, .i64), (.gpr 17#5, .i64), (.gpr 13#5, .i64), (.gpr 8#5, .i64), (.gpr 10#5, .i64), (.gpr 14#5, .i64), (.gpr 9#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 2#5, .i64), (.gpr 16#5, .i64), (.gpr 18#5, .i64), (.gpr 0#5, .i64), (.gpr 11#5, .i64), (.gpr 4#5, .i64), (.gpr 1#5, .i64), (.gpr 15#5, .i64), (.gpr 3#5, .i64), (.gpr 17#5, .i64), (.gpr 13#5, .i64), (.gpr 8#5, .i64), (.gpr 12#5, .i64), (.gpr 10#5, .i64), (.gpr 14#5, .i64), (.gpr 9#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 5#5, .i64), (.gpr 4#5, .i64), (.gpr 1#5, .i64), (.gpr 0#5, .i64), (.gpr 3#5, .i64), (.gpr 17#5, .i64), (.gpr 13#5, .i64), (.gpr 11#5, .i64), (.gpr 8#5, .i64), (.gpr 15#5, .i64), (.gpr 16#5, .i64), (.gpr 2#5, .i64), (.gpr 18#5, .i64), (.gpr 12#5, .i64), (.gpr 14#5, .i64), (.gpr 10#5, .i64), (.gpr 9#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 3#5, .i64), (.gpr 17#5, .i64), (.gpr 0#5, .i64), (.gpr 13#5, .i64), (.gpr 8#5, .i64), (.gpr 5#5, .i64), (.gpr 16#5, .i64), (.gpr 2#5, .i64), (.gpr 18#5, .i64), (.gpr 12#5, .i64), (.gpr 11#5, .i64), (.gpr 1#5, .i64), (.gpr 15#5, .i64), (.gpr 14#5, .i64), (.gpr 10#5, .i64), (.gpr 9#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 3#5, .i64), (.gpr 0#5, .i64), (.gpr 5#5, .i64), (.gpr 16#5, .i64), (.gpr 2#5, .i64), (.gpr 18#5, .i64), (.gpr 12#5, .i64), (.gpr 11#5, .i64), (.gpr 1#5, .i64), (.gpr 15#5, .i64), (.gpr 17#5, .i64), (.gpr 14#5, .i64), (.gpr 10#5, .i64), (.gpr 9#5, .i64), (.gpr 13#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 12#5, .i64), (.gpr 16#5, .i64), (.gpr 2#5, .i64), (.gpr 18#5, .i64), (.gpr 11#5, .i64), (.gpr 6#5, .i64), (.gpr 1#5, .i64), (.gpr 15#5, .i64), (.gpr 4#5, .i64), (.gpr 17#5, .i64), (.gpr 14#5, .i64), (.gpr 8#5, .i64), (.gpr 10#5, .i64), (.gpr 9#5, .i64), (.gpr 13#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 5#5, .i64), (.gpr 16#5, .i64), (.gpr 2#5, .i64), (.gpr 18#5, .i64), (.gpr 0#5, .i64), (.gpr 11#5, .i64), (.gpr 6#5, .i64), (.gpr 1#5, .i64), (.gpr 15#5, .i64), (.gpr 4#5, .i64), (.gpr 17#5, .i64), (.gpr 14#5, .i64), (.gpr 8#5, .i64), (.gpr 12#5, .i64), (.gpr 10#5, .i64), (.gpr 9#5, .i64), (.gpr 13#5, .i64)], hasFlags := false }
]

@[expose] def unRLE_obuf_to_output_FAST_blockIns_c1 : List FnBlockInHint := [
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 5#5, .i64), (.gpr 6#5, .i64), (.gpr 1#5, .i64), (.gpr 0#5, .i64), (.gpr 4#5, .i64), (.gpr 17#5, .i64), (.gpr 14#5, .i64), (.gpr 11#5, .i64), (.gpr 8#5, .i64), (.gpr 15#5, .i64), (.gpr 16#5, .i64), (.gpr 3#5, .i64), (.gpr 18#5, .i64), (.gpr 12#5, .i64), (.gpr 10#5, .i64), (.gpr 9#5, .i64), (.gpr 13#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 4#5, .i64), (.gpr 17#5, .i64), (.gpr 0#5, .i64), (.gpr 14#5, .i64), (.gpr 8#5, .i64), (.gpr 5#5, .i64), (.gpr 16#5, .i64), (.gpr 3#5, .i64), (.gpr 18#5, .i64), (.gpr 12#5, .i64), (.gpr 11#5, .i64), (.gpr 1#5, .i64), (.gpr 15#5, .i64), (.gpr 10#5, .i64), (.gpr 9#5, .i64), (.gpr 13#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 4#5, .i64), (.gpr 0#5, .i64), (.gpr 5#5, .i64), (.gpr 16#5, .i64), (.gpr 3#5, .i64), (.gpr 18#5, .i64), (.gpr 12#5, .i64), (.gpr 11#5, .i64), (.gpr 1#5, .i64), (.gpr 15#5, .i64), (.gpr 17#5, .i64), (.gpr 10#5, .i64), (.gpr 9#5, .i64), (.gpr 13#5, .i64), (.gpr 14#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 12#5, .i64), (.gpr 16#5, .i64), (.gpr 3#5, .i64), (.gpr 18#5, .i64), (.gpr 11#5, .i64), (.gpr 6#5, .i64), (.gpr 1#5, .i64), (.gpr 15#5, .i64), (.gpr 2#5, .i64), (.gpr 17#5, .i64), (.gpr 8#5, .i64), (.gpr 10#5, .i64), (.gpr 9#5, .i64), (.gpr 13#5, .i64), (.gpr 14#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 5#5, .i64), (.gpr 16#5, .i64), (.gpr 3#5, .i64), (.gpr 18#5, .i64), (.gpr 0#5, .i64), (.gpr 11#5, .i64), (.gpr 6#5, .i64), (.gpr 1#5, .i64), (.gpr 15#5, .i64), (.gpr 2#5, .i64), (.gpr 17#5, .i64), (.gpr 8#5, .i64), (.gpr 12#5, .i64), (.gpr 10#5, .i64), (.gpr 9#5, .i64), (.gpr 13#5, .i64), (.gpr 14#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 4#5, .i64), (.gpr 6#5, .i64), (.gpr 1#5, .i64), (.gpr 0#5, .i64), (.gpr 2#5, .i64), (.gpr 17#5, .i64), (.gpr 11#5, .i64), (.gpr 8#5, .i64), (.gpr 15#5, .i64), (.gpr 16#5, .i64), (.gpr 12#5, .i64), (.gpr 10#5, .i64), (.gpr 9#5, .i64), (.gpr 13#5, .i64), (.gpr 14#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 2#5, .i64), (.gpr 17#5, .i64), (.gpr 8#5, .i64), (.gpr 0#5, .i64), (.gpr 4#5, .i64), (.gpr 16#5, .i64), (.gpr 12#5, .i64), (.gpr 11#5, .i64), (.gpr 15#5, .i64), (.gpr 10#5, .i64), (.gpr 9#5, .i64), (.gpr 13#5, .i64), (.gpr 14#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 2#5, .i64), (.gpr 0#5, .i64), (.gpr 4#5, .i64), (.gpr 16#5, .i64), (.gpr 17#5, .i64), (.gpr 12#5, .i64), (.gpr 11#5, .i64), (.gpr 15#5, .i64), (.gpr 10#5, .i64), (.gpr 9#5, .i64), (.gpr 13#5, .i64), (.gpr 14#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 12#5, .i64), (.gpr 2#5, .i64), (.gpr 16#5, .i64), (.gpr 18#5, .i64), (.gpr 17#5, .i64), (.gpr 8#5, .i64), (.gpr 11#5, .i64), (.gpr 15#5, .i64), (.gpr 10#5, .i64), (.gpr 9#5, .i64), (.gpr 13#5, .i64), (.gpr 14#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 4#5, .i64), (.gpr 2#5, .i64), (.gpr 16#5, .i64), (.gpr 0#5, .i64), (.gpr 18#5, .i64), (.gpr 17#5, .i64), (.gpr 8#5, .i64), (.gpr 12#5, .i64), (.gpr 11#5, .i64), (.gpr 15#5, .i64), (.gpr 10#5, .i64), (.gpr 9#5, .i64), (.gpr 13#5, .i64), (.gpr 14#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 18#5, .i64), (.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 16#5, .i64), (.gpr 12#5, .i64), (.gpr 11#5, .i64), (.gpr 15#5, .i64), (.gpr 10#5, .i64), (.gpr 9#5, .i64), (.gpr 13#5, .i64), (.gpr 14#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 12#5, .i64), (.gpr 16#5, .i64), (.gpr 8#5, .i64), (.gpr 11#5, .i64), (.gpr 15#5, .i64), (.gpr 10#5, .i64), (.gpr 9#5, .i64), (.gpr 13#5, .i64), (.gpr 14#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 1#5, .i64), (.gpr 16#5, .i64), (.gpr 0#5, .i64), (.gpr 8#5, .i64), (.gpr 11#5, .i64), (.gpr 15#5, .i64), (.gpr 10#5, .i64), (.gpr 9#5, .i64), (.gpr 12#5, .i64), (.gpr 13#5, .i64), (.gpr 14#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 4#5, .i64), (.gpr 11#5, .i64), (.gpr 15#5, .i64), (.gpr 10#5, .i64), (.gpr 9#5, .i64), (.gpr 12#5, .i64), (.gpr 13#5, .i64), (.gpr 14#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 11#5, .i64), (.gpr 0#5, .i64), (.gpr 15#5, .i64), (.gpr 10#5, .i64), (.gpr 9#5, .i64), (.gpr 12#5, .i64), (.gpr 13#5, .i64), (.gpr 14#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 11#5, .i64), (.gpr 15#5, .i64), (.gpr 10#5, .i64), (.gpr 9#5, .i64), (.gpr 12#5, .i64), (.gpr 13#5, .i64), (.gpr 14#5, .i64)], hasFlags := false }
]

@[expose] def unRLE_obuf_to_output_FAST_blockIns_c2 : List FnBlockInHint := [
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 11#5, .i64), (.gpr 16#5, .i64), (.gpr 8#5, .i64), (.gpr 0#5, .i64), (.gpr 15#5, .i64), (.gpr 10#5, .i64), (.gpr 9#5, .i64), (.gpr 12#5, .i64), (.gpr 13#5, .i64), (.gpr 14#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 2#5, .i64), (.gpr 11#5, .i64), (.gpr 15#5, .i64), (.gpr 10#5, .i64), (.gpr 9#5, .i64), (.gpr 12#5, .i64), (.gpr 13#5, .i64), (.gpr 14#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 18#5, .i64), (.gpr 11#5, .i64), (.gpr 15#5, .i64), (.gpr 10#5, .i64), (.gpr 9#5, .i64), (.gpr 12#5, .i64), (.gpr 13#5, .i64), (.gpr 14#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 3#5, .i64), (.gpr 2#5, .i64), (.gpr 1#5, .i64), (.gpr 15#5, .i64), (.gpr 13#5, .i64), (.gpr 0#5, .i64), (.gpr 8#5, .i64), (.gpr 16#5, .i64), (.gpr 17#5, .i64), (.gpr 9#5, .i64), (.gpr 10#5, .i64), (.gpr 11#5, .i64), (.gpr 12#5, .i64), (.gpr 18#5, .i64), (.gpr 14#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 13#5, .i64), (.gpr 0#5, .i64), (.gpr 8#5, .i64), (.gpr 3#5, .i64), (.gpr 9#5, .i64), (.gpr 10#5, .i64), (.gpr 2#5, .i64), (.gpr 11#5, .i64), (.gpr 16#5, .i64), (.gpr 1#5, .i64), (.gpr 12#5, .i64), (.gpr 18#5, .i64), (.gpr 15#5, .i64), (.gpr 17#5, .i64), (.gpr 14#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 3#5, .i64), (.gpr 13#5, .i64), (.gpr 12#5, .i64), (.gpr 10#5, .i64), (.gpr 9#5, .i64), (.gpr 18#5, .i64), (.gpr 0#5, .i64), (.gpr 8#5, .i64), (.gpr 2#5, .i64), (.gpr 1#5, .i64), (.gpr 15#5, .i64), (.gpr 11#5, .i64), (.gpr 16#5, .i64), (.gpr 17#5, .i64), (.gpr 14#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 6#5, .i64), (.gpr 4#5, .i64), (.gpr 13#5, .i64), (.gpr 12#5, .i64), (.gpr 10#5, .i64), (.gpr 9#5, .i64), (.gpr 5#5, .i64), (.gpr 18#5, .i64), (.gpr 0#5, .i64), (.gpr 8#5, .i64), (.gpr 2#5, .i64), (.gpr 1#5, .i64), (.gpr 15#5, .i64), (.gpr 3#5, .i64), (.gpr 11#5, .i64), (.gpr 16#5, .i64), (.gpr 17#5, .i64), (.gpr 14#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 10#5, .i64), (.gpr 9#5, .i64), (.gpr 12#5, .i64), (.gpr 4#5, .i64), (.gpr 5#5, .i64), (.gpr 18#5, .i64), (.gpr 6#5, .i64), (.gpr 13#5, .i64), (.gpr 3#5, .i64), (.gpr 0#5, .i64), (.gpr 8#5, .i64), (.gpr 2#5, .i64), (.gpr 1#5, .i64), (.gpr 15#5, .i64), (.gpr 11#5, .i64), (.gpr 16#5, .i64), (.gpr 17#5, .i64), (.gpr 14#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 12#5, .i64), (.gpr 4#5, .i64), (.gpr 3#5, .i64), (.gpr 0#5, .i64), (.gpr 8#5, .i64), (.gpr 9#5, .i64), (.gpr 10#5, .i64), (.gpr 2#5, .i64), (.gpr 11#5, .i64), (.gpr 16#5, .i64), (.gpr 1#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 13#5, .i64), (.gpr 4#5, .i64), (.gpr 12#5, .i64), (.gpr 10#5, .i64), (.gpr 9#5, .i64), (.gpr 18#5, .i64), (.gpr 0#5, .i64), (.gpr 8#5, .i64), (.gpr 2#5, .i64), (.gpr 1#5, .i64), (.gpr 15#5, .i64), (.gpr 11#5, .i64), (.gpr 16#5, .i64), (.gpr 17#5, .i64), (.gpr 14#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 10#5, .i64), (.gpr 9#5, .i64), (.gpr 12#5, .i64), (.gpr 13#5, .i64), (.gpr 18#5, .i64), (.gpr 2#5, .i64), (.gpr 1#5, .i64), (.gpr 15#5, .i64), (.gpr 16#5, .i64), (.gpr 17#5, .i64), (.gpr 0#5, .i64), (.gpr 8#5, .i64), (.gpr 11#5, .i64), (.gpr 14#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 2#5, .i64), (.gpr 1#5, .i64), (.gpr 15#5, .i64), (.gpr 16#5, .i64), (.gpr 17#5, .i64), (.gpr 0#5, .i64), (.gpr 8#5, .i64), (.gpr 13#5, .i64), (.gpr 11#5, .i64), (.gpr 9#5, .i64), (.gpr 10#5, .i64), (.gpr 12#5, .i64), (.gpr 14#5, .i64), (.gpr 18#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 15#5, .i64), (.gpr 5#5, .i64), (.gpr 16#5, .i64), (.gpr 17#5, .i64), (.gpr 0#5, .i64), (.gpr 8#5, .i64), (.gpr 13#5, .i64), (.gpr 11#5, .i64), (.gpr 4#5, .i64), (.gpr 9#5, .i64), (.gpr 10#5, .i64), (.gpr 12#5, .i64), (.gpr 14#5, .i64), (.gpr 18#5, .i64)], hasFlags := true },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 16#5, .i64), (.gpr 17#5, .i64), (.gpr 11#5, .i64), (.gpr 4#5, .i64), (.gpr 5#5, .i64), (.gpr 13#5, .i64), (.gpr 14#5, .i64), (.gpr 9#5, .i64), (.gpr 12#5, .i64), (.gpr 18#5, .i64), (.gpr 15#5, .i64), (.gpr 0#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 11#5, .i64), (.gpr 16#5, .i64), (.gpr 4#5, .i64), (.gpr 5#5, .i64), (.gpr 13#5, .i64), (.gpr 14#5, .i64), (.gpr 9#5, .i64), (.gpr 12#5, .i64), (.gpr 18#5, .i64), (.gpr 17#5, .i64), (.gpr 15#5, .i64), (.gpr 0#5, .i64), (.gpr 8#5, .i64)], hasFlags := false }
]

@[expose] def unRLE_obuf_to_output_FAST_blockIns_c3 : List FnBlockInHint := [
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 4#5, .i64), (.gpr 14#5, .i64), (.gpr 16#5, .i64), (.gpr 17#5, .i64), (.gpr 5#5, .i64), (.gpr 11#5, .i64), (.gpr 15#5, .i64), (.gpr 13#5, .i64), (.gpr 10#5, .i64), (.gpr 9#5, .i64), (.gpr 12#5, .i64), (.gpr 18#5, .i64), (.gpr 2#5, .i64), (.gpr 0#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 5#5, .i64), (.gpr 13#5, .i64), (.gpr 10#5, .i64), (.gpr 9#5, .i64), (.gpr 12#5, .i64), (.gpr 18#5, .i64), (.gpr 2#5, .i64), (.gpr 15#5, .i64), (.gpr 0#5, .i64), (.gpr 8#5, .i64), (.gpr 16#5, .i64), (.gpr 17#5, .i64), (.gpr 11#5, .i64), (.gpr 14#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 13#5, .i64), (.gpr 10#5, .i64), (.gpr 9#5, .i64), (.gpr 12#5, .i64), (.gpr 18#5, .i64), (.gpr 2#5, .i64), (.gpr 1#5, .i64), (.gpr 15#5, .i64), (.gpr 0#5, .i64), (.gpr 8#5, .i64), (.gpr 16#5, .i64), (.gpr 17#5, .i64), (.gpr 11#5, .i64), (.gpr 14#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 8#5, .i64), (.gpr 13#5, .i64), (.gpr 9#5, .i64), (.gpr 10#5, .i64), (.gpr 2#5, .i64), (.gpr 11#5, .i64), (.gpr 16#5, .i64), (.gpr 1#5, .i64), (.gpr 12#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 16#5, .i64), (.gpr 17#5, .i64), (.gpr 11#5, .i64), (.gpr 4#5, .i64), (.gpr 15#5, .i64), (.gpr 14#5, .i64), (.gpr 5#5, .i64), (.gpr 13#5, .i64), (.gpr 0#5, .i64), (.gpr 8#5, .i64), (.gpr 9#5, .i64), (.gpr 10#5, .i64), (.gpr 12#5, .i64), (.gpr 18#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 11#5, .i64), (.gpr 16#5, .i64), (.gpr 4#5, .i64), (.gpr 15#5, .i64), (.gpr 14#5, .i64), (.gpr 5#5, .i64), (.gpr 13#5, .i64), (.gpr 17#5, .i64), (.gpr 0#5, .i64), (.gpr 8#5, .i64), (.gpr 9#5, .i64), (.gpr 10#5, .i64), (.gpr 12#5, .i64), (.gpr 18#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 6#5, .i64), (.gpr 4#5, .i64), (.gpr 5#5, .i64), (.gpr 3#5, .i64), (.gpr 16#5, .i64), (.gpr 17#5, .i64), (.gpr 15#5, .i64), (.gpr 13#5, .i64), (.gpr 11#5, .i64), (.gpr 14#5, .i64), (.gpr 0#5, .i64), (.gpr 8#5, .i64), (.gpr 9#5, .i64), (.gpr 10#5, .i64), (.gpr 12#5, .i64), (.gpr 18#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 16#5, .i64), (.gpr 17#5, .i64), (.gpr 11#5, .i64), (.gpr 4#5, .i64), (.gpr 15#5, .i64), (.gpr 14#5, .i64), (.gpr 5#5, .i64), (.gpr 13#5, .i64), (.gpr 0#5, .i64), (.gpr 8#5, .i64), (.gpr 9#5, .i64), (.gpr 10#5, .i64), (.gpr 12#5, .i64), (.gpr 18#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 11#5, .i64), (.gpr 16#5, .i64), (.gpr 4#5, .i64), (.gpr 15#5, .i64), (.gpr 14#5, .i64), (.gpr 5#5, .i64), (.gpr 13#5, .i64), (.gpr 17#5, .i64), (.gpr 0#5, .i64), (.gpr 8#5, .i64), (.gpr 9#5, .i64), (.gpr 10#5, .i64), (.gpr 12#5, .i64), (.gpr 18#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 7#5, .i64), (.gpr 4#5, .i64), (.gpr 6#5, .i64), (.gpr 5#5, .i64), (.gpr 3#5, .i64), (.gpr 17#5, .i64), (.gpr 15#5, .i64), (.gpr 13#5, .i64), (.gpr 11#5, .i64), (.gpr 0#5, .i64), (.gpr 8#5, .i64), (.gpr 9#5, .i64), (.gpr 10#5, .i64), (.gpr 12#5, .i64), (.gpr 18#5, .i64), (.gpr 14#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 6#5, .i64), (.gpr 17#5, .i64), (.gpr 11#5, .i64), (.gpr 4#5, .i64), (.gpr 15#5, .i64), (.gpr 13#5, .i64), (.gpr 0#5, .i64), (.gpr 8#5, .i64), (.gpr 9#5, .i64), (.gpr 10#5, .i64), (.gpr 12#5, .i64), (.gpr 18#5, .i64), (.gpr 14#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 11#5, .i64), (.gpr 6#5, .i64), (.gpr 17#5, .i64), (.gpr 4#5, .i64), (.gpr 15#5, .i64), (.gpr 13#5, .i64), (.gpr 0#5, .i64), (.gpr 8#5, .i64), (.gpr 9#5, .i64), (.gpr 10#5, .i64), (.gpr 12#5, .i64), (.gpr 18#5, .i64), (.gpr 14#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 11#5, .i64), (.gpr 1#5, .i64), (.gpr 16#5, .i64), (.gpr 4#5, .i64), (.gpr 15#5, .i64), (.gpr 13#5, .i64), (.gpr 0#5, .i64), (.gpr 8#5, .i64), (.gpr 17#5, .i64), (.gpr 9#5, .i64), (.gpr 10#5, .i64), (.gpr 12#5, .i64), (.gpr 18#5, .i64), (.gpr 14#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 12#5, .i64), (.gpr 4#5, .i64), (.gpr 3#5, .i64), (.gpr 0#5, .i64), (.gpr 8#5, .i64), (.gpr 9#5, .i64), (.gpr 10#5, .i64), (.gpr 2#5, .i64), (.gpr 11#5, .i64), (.gpr 16#5, .i64), (.gpr 1#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 8#5, .i64), (.gpr 13#5, .i64), (.gpr 9#5, .i64), (.gpr 10#5, .i64), (.gpr 3#5, .i64), (.gpr 2#5, .i64), (.gpr 11#5, .i64), (.gpr 16#5, .i64), (.gpr 1#5, .i64), (.gpr 12#5, .i64)], hasFlags := false }
]

@[expose] def unRLE_obuf_to_output_FAST_blockIns_c4 : List FnBlockInHint := [
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 14#5, .i64), (.gpr 0#5, .i64), (.gpr 9#5, .i64), (.gpr 10#5, .i64), (.gpr 3#5, .i64), (.gpr 2#5, .i64), (.gpr 11#5, .i64), (.gpr 16#5, .i64), (.gpr 1#5, .i64), (.gpr 12#5, .i64), (.gpr 13#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 9#5, .i64), (.gpr 10#5, .i64), (.gpr 3#5, .i64), (.gpr 2#5, .i64), (.gpr 11#5, .i64), (.gpr 16#5, .i64), (.gpr 1#5, .i64), (.gpr 14#5, .i64), (.gpr 12#5, .i64), (.gpr 13#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 8#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 8#5, .i64), (.gpr 13#5, .i64), (.gpr 9#5, .i64), (.gpr 10#5, .i64), (.gpr 2#5, .i64), (.gpr 11#5, .i64), (.gpr 16#5, .i64), (.gpr 1#5, .i64), (.gpr 12#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 15#5, .i64), (.gpr 5#5, .i64), (.gpr 0#5, .i64), (.gpr 8#5, .i64), (.gpr 13#5, .i64), (.gpr 9#5, .i64), (.gpr 10#5, .i64), (.gpr 11#5, .i64), (.gpr 16#5, .i64), (.gpr 12#5, .i64)], hasFlags := false }
]

@[expose] def unRLE_obuf_to_output_FASTHints : FnHints :=
  { layout := {
      frameSize := 0,
      maxCalleeStack := 0,
      regions := [] },
    blockIns := (List.append (List.append unRLE_obuf_to_output_FAST_blockIns_c0 unRLE_obuf_to_output_FAST_blockIns_c1) (List.append unRLE_obuf_to_output_FAST_blockIns_c2 (List.append unRLE_obuf_to_output_FAST_blockIns_c3 unRLE_obuf_to_output_FAST_blockIns_c4))),
    retRegs := [(.gpr 0#5, .i64)] }

-- Block 0 (%0=x0)
@[expose] def unRLE_obuf_to_output_FAST_ir_0 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const64 0x14#64) [],  -- %1
      .pure .add64 [1, 0],  -- %2
      .load .B8 false false 0  -- %3
    ],
    term := .condBr (.eqZero32 0) 35 [3] 1 [3] }

-- Block 1 (%0=x0)
@[expose] def unRLE_obuf_to_output_FAST_ir_1 : BasicBlock :=
  { params := [.i64],
    ops := [
      .load .X64 false true 0,  -- %1
      .pure (.const64 0x20#64) [],  -- %2
      .pure .add64 [1, 0],  -- %3
      .load .W32 false false 0,  -- %4
      .pure .zext32to64 [0]  -- %5
    ],
    term := .condBr (.eqZero32 1) 66 [0] 2 [5, 4] }

-- Block 2 (%0=x0, %1=x11)
@[expose] def unRLE_obuf_to_output_FAST_ir_2 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const32 0x86a0#32) [],  -- %2
      .pure (.const64 0x10#64) [],  -- %3
      .pure .add64 [3, 0],  -- %4
      .load .W32 false false 0,  -- %5
      .pure (.const32 0xfa50#32) [],  -- %6
      .pure (.const32 0xffff#32) [],  -- %7
      .pure .and32 [5, 0],  -- %8
      .pure (.const32 0x10000#32) [],  -- %9
      .pure .or32 [1, 0],  -- %10
      .pure (.symAddr 0 0) [],  -- %11
      .pure (.const32 0x2#32) [],  -- %12
      .pure (.const32 0x3#32) [],  -- %13
      .pure (.symAddr 1 0) [],  -- %14
      .pure .zext32to64 [9],  -- %15
      .pure .zext32to64 [9],  -- %16
      .pure .zext32to64 [6],  -- %17
      .pure .zext32to64 [5],  -- %18
      .pure .zext32to64 [5]  -- %19
    ],
    term := .jump 4 [4, 19, 18, 5, 3, 2, 8, 1, 0] }

-- Block 3 (%0=x16, %1=x8, %2=x0, %3=x11, %4=x15, %5=x10, %6=x9, %7=x12, %8=x13, %9=x14)
@[expose] def unRLE_obuf_to_output_FAST_ir_3 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [9]  -- %10
    ],
    term := .condBr (.eqZero32 0) 61 [] 4 [9, 8, 7, 6, 5, 4, 3, 2, 1] }

-- Block 4 (%0=x8, %1=x0, %2=x11, %3=x15, %4=x10, %5=x9, %6=x12, %7=x13, %8=x14)
@[expose] def unRLE_obuf_to_output_FAST_ir_4 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [8]  -- %9
    ],
    term := .condBr (.neZero32 0) 31 [8, 7, 6, 5, 4, 3, 2, 1] 5 [8, 5, 4, 3, 7, 6, 2, 1] }

-- Block 5 (%0=x0, %1=x10, %2=x9, %3=x12, %4=x11, %5=x15, %6=x13, %7=x14)
@[expose] def unRLE_obuf_to_output_FAST_ir_5 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .add64 [7, 6],  -- %8
      .load .W32 false false 0,  -- %9
      .pure (.const64 0x444#64) [],  -- %10
      .pure .add64 [10, 0],  -- %11
      .load .W32 false false 0,  -- %12
      .pure (.const32 0x1#32) [],  -- %13
      .pure .add32 [4, 0],  -- %14
      .pure .sub32 [2, 0],  -- %15
      .pure .subFlags32 [3, 1],  -- %16
      .pure .zext32to64 [4],  -- %17
      .pure .zext32to64 [8]  -- %18
    ],
    term := .condBr (.flags .EQ 2) 61 [] 6 [18, 16, 1, 0, 15, 14, 13, 12, 17, 11, 2] }

-- Block 6 (%0=x0, %1=x9, %2=x16, %3=x18, %4=x12, %5=x11, %6=x15, %7=x13, %8=x10, %9=x14, %10=flags)
@[expose] def unRLE_obuf_to_output_FAST_ir_6 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .flags],
    ops := [
      .pure (.const32 0x1#32) [],  -- %11
      .pure .zext32to64 [0],  -- %12
      .pure .zext32to64 [1]  -- %13
    ],
    term := .condBr (.flags .GT 3) 66 [1] 7 [13, 0, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

-- Block 7 (%0=x0, %1=x8, %2=x9, %3=x16, %4=x18, %5=x12, %6=x11, %7=x15, %8=x13, %9=x10, %10=x14)
@[expose] def unRLE_obuf_to_output_FAST_ir_7 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x28#64) [],  -- %11
      .pure .add64 [11, 0],  -- %12
      .load .W32 false false 0,  -- %13
      .pure (.const64 0x10#64) [],  -- %14
      .pure .add64 [14, 0],  -- %15
      .pure .trunc64to32 [14],  -- %16
      .store .W32 1 0,  -- effect
      .pure (.const64 0x3c#64) [],  -- %17
      .pure .add64 [17, 0],  -- %18
      .load .X64 false true 0,  -- %19
      .pure .trunc64to32 [0],  -- %20
      .pure (.lsr64Imm 32) [1],  -- %21
      .pure .trunc64to32 [0],  -- %22
      .pure .trunc64to32 [20],  -- %23
      .pure .mul32 [10, 0],  -- %24
      .pure (.const64 0xc#64) [],  -- %25
      .pure .add64 [25, 0],  -- %26
      .store .B8 0 4,  -- effect
      .pure .sub32 [6, 2],  -- %27
      .pure .subFlags32 [7, 3],  -- %28
      .pure .zext32to64 [8],  -- %29
      .pure .zext32to64 [7],  -- %30
      .pure .zext32to64 [6]  -- %31
    ],
    term := .condBr (.flags .CS 3) 66 [30] 8 [31, 2, 28, 27, 26, 25, 1, 24, 0, 23, 22, 21, 29] }

-- Block 8 (%0=x0, %1=x2, %2=x16, %3=x18, %4=x12, %5=x11, %6=x1, %7=x15, %8=x17, %9=x13, %10=x10, %11=x14, %12=x9)
@[expose] def unRLE_obuf_to_output_FAST_ir_8 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0xc50#64) [],  -- %13
      .pure .add64 [13, 0],  -- %14
      .load .X64 false true 0,  -- %15
      .pure (.shl64Imm 2) [14],  -- %16
      .pure .add64 [1, 0],  -- %17
      .load .W32 false false 0,  -- %18
      .pure (.const64 0x18#64) [],  -- %19
      .pure .add64 [19, 0],  -- %20
      .load .W32 false false 0,  -- %21
      .pure .zext32to64 [3],  -- %22
      .pure (.lsr64Imm 8) [0],  -- %23
      .pure (.const64 0x3c#64) [],  -- %24
      .pure .add64 [24, 0],  -- %25
      .pure .trunc64to32 [2],  -- %26
      .store .W32 1 0,  -- effect
      .pure .zext32to64 [5],  -- %27
      .pure .zext32to64 [9],  -- %28
      .pure .zext32to64 [10]  -- %29
    ],
    term := .condBr (.neZero32 8) 10 [2, 27, 26, 29, 24, 1, 23, 22, 6, 21, 20, 14, 25, 19, 18, 17] 9 [29, 25, 27, 26, 24, 0, 23, 22, 6, 21, 20, 14, 19, 18, 17] }

-- Block 9 (%0=x0, %1=x12, %2=x16, %3=x18, %4=x11, %5=x4, %6=x1, %7=x15, %8=x3, %9=x17, %10=x13, %11=x8, %12=x10, %13=x14, %14=x9)
@[expose] def unRLE_obuf_to_output_FAST_ir_9 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x1c#64) [],  -- %15
      .pure .add64 [15, 0],  -- %16
      .load .W32 true true 0,  -- %17
      .pure .trunc64to32 [0],  -- %18
      .pure (.const32 0x1#32) [],  -- %19
      .pure .add32 [1, 0],  -- %20
      .pure (.const32 0x200#32) [],  -- %21
      .pure .sub32 [1, 0],  -- %22
      .pure .subFlags32 [2, 1],  -- %23
      .pure (.shl64Imm 2) [6],  -- %24
      .pure .add64 [23, 0],  -- %25
      .load .W32 false false 0,  -- %26
      .pure (.const32 0x0#32) [],  -- %27
      .pure .trunc64to32 [10],  -- %28
      .pure (.csinc32 .EQ) [1, 0, 5],  -- %29
      .pure (.const64 0x1c#64) [],  -- %30
      .pure .add64 [30, 0],  -- %31
      .store .W32 0 2,  -- effect
      .pure .zext32to64 [5]  -- %32
    ],
    term := .jump 10 [0, 30, 29, 32, 28, 27, 26, 25, 24, 23, 22, 21, 31, 20, 19, 18] }

-- Block 10 (%0=x2, %1=x16, %2=x18, %3=x0, %4=x11, %5=x4, %6=x1, %7=x15, %8=x3, %9=x17, %10=x13, %11=x8, %12=x12, %13=x10, %14=x14, %15=x9)
@[expose] def unRLE_obuf_to_output_FAST_ir_10 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [15],  -- %16
      .pure (.const32 0x1#32) [],  -- %17
      .pure .sub32 [1, 0],  -- %18
      .pure .trunc64to32 [17],  -- %19
      .pure (.const32 0x1#32) [],  -- %20
      .pure .add32 [1, 0],  -- %21
      .pure .trunc64to32 [20],  -- %22
      .pure .trunc64to32 [20],  -- %23
      .pure .sub32 [1, 0],  -- %24
      .pure .subFlags32 [2, 1],  -- %25
      .pure (.const64 0x18#64) [],  -- %26
      .pure .add64 [23, 0],  -- %27
      .store .W32 0 9,  -- effect
      .pure (.const64 0x444#64) [],  -- %28
      .pure .add64 [25, 0],  -- %29
      .store .W32 0 8,  -- effect
      .pure .zext32to64 [11],  -- %30
      .pure .zext32to64 [9]  -- %31
    ],
    term := .condBr (.flags .EQ 6) 30 [27, 28, 24, 18, 16, 19, 21, 17] 11 [1, 26, 25, 28, 23, 22, 21, 27, 20, 24, 30, 0, 29, 19, 17, 18, 16] }

-- Block 11 (%0=x5, %1=x4, %2=x1, %3=x0, %4=x3, %5=x17, %6=x13, %7=x11, %8=x8, %9=x15, %10=x16, %11=x2, %12=x18, %13=x12, %14=x14, %15=x10, %16=x9)
@[expose] def unRLE_obuf_to_output_FAST_ir_11 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [16],  -- %17
      .pure (.const32 0x1#32) [],  -- %18
      .pure .sub32 [1, 0],  -- %19
      .pure .subFlags32 [2, 1],  -- %20
      .pure .trunc64to32 [19],  -- %21
      .pure (.const32 0xff#32) [],  -- %22
      .pure .and32 [1, 0],  -- %23
      .pure (.const32 0x0#32) [],  -- %24
      .pure (.const32 0x0#32) [],  -- %25
      .pure (.csinc32 .NE) [1, 0, 5],  -- %26
      .pure .xor32 [3, 0],  -- %27
      .pure .trunc64to32 [25],  -- %28
      .pure .sub32 [1, 0],  -- %29
      .pure .subFlags32 [2, 1],  -- %30
      .pure .zext32to64 [3]  -- %31
    ],
    term := .condBr (.flags .NE 1) 29 [28, 0, 24, 22, 16, 15, 18, 25, 17] 12 [27, 26, 28, 25, 23, 31, 21, 20, 19, 18, 24, 29, 22, 17, 16, 15] }

-- Block 12 (%0=x3, %1=x17, %2=x0, %3=x13, %4=x8, %5=x5, %6=x16, %7=x2, %8=x18, %9=x12, %10=x11, %11=x1, %12=x15, %13=x14, %14=x10, %15=x9)
@[expose] def unRLE_obuf_to_output_FAST_ir_12 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [15],  -- %16
      .pure .trunc64to32 [15],  -- %17
      .pure .sub32 [1, 0],  -- %18
      .pure .subFlags32 [2, 1],  -- %19
      .pure (.const64 0x10#64) [],  -- %20
      .pure .add64 [18, 0],  -- %21
      .pure .trunc64to32 [18],  -- %22
      .store .W32 1 0  -- effect
    ],
    term := .condBr (.flags .CS 3) 67 [] 13 [18, 22, 20, 17, 16, 15, 14, 13, 12, 11, 10, 21, 9, 8, 7, 19] }

-- Block 13 (%0=x8, %1=x3, %2=x0, %3=x5, %4=x16, %5=x2, %6=x18, %7=x12, %8=x11, %9=x1, %10=x15, %11=x17, %12=x14, %13=x10, %14=x9, %15=x13)
@[expose] def unRLE_obuf_to_output_FAST_ir_13 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.shl64Imm 2) [14],  -- %16
      .pure .add64 [16, 0],  -- %17
      .load .W32 false false 0,  -- %18
      .pure .zext32to64 [0],  -- %19
      .pure (.lsr64Imm 8) [0],  -- %20
      .pure (.const64 0x3c#64) [],  -- %21
      .pure .add64 [19, 0],  -- %22
      .pure .trunc64to32 [2],  -- %23
      .store .W32 1 0,  -- effect
      .pure .trunc64to32 [20],  -- %24
      .pure .zext32to64 [6],  -- %25
      .pure .zext32to64 [7]  -- %26
    ],
    term := .condBr (.neZero32 2) 15 [23, 22, 21, 20, 24, 18, 1, 17, 16, 6, 15, 14, 26, 19, 13, 12, 11] 14 [24, 19, 22, 21, 20, 18, 0, 17, 16, 6, 15, 14, 26, 13, 12, 11] }

-- Block 14 (%0=x0, %1=x12, %2=x16, %3=x2, %4=x18, %5=x11, %6=x6, %7=x1, %8=x15, %9=x4, %10=x17, %11=x14, %12=x8, %13=x10, %14=x9, %15=x13)
@[expose] def unRLE_obuf_to_output_FAST_ir_14 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x1c#64) [],  -- %16
      .pure .add64 [16, 0],  -- %17
      .load .W32 true true 0,  -- %18
      .pure .trunc64to32 [0],  -- %19
      .pure (.const32 0x1#32) [],  -- %20
      .pure .add32 [1, 0],  -- %21
      .pure (.const32 0x200#32) [],  -- %22
      .pure .sub32 [1, 0],  -- %23
      .pure .subFlags32 [2, 1],  -- %24
      .pure (.shl64Imm 2) [6],  -- %25
      .pure .add64 [24, 0],  -- %26
      .load .W32 false false 0,  -- %27
      .pure (.const32 0x0#32) [],  -- %28
      .pure .trunc64to32 [10],  -- %29
      .pure (.csinc32 .EQ) [1, 0, 5],  -- %30
      .pure (.const64 0x1c#64) [],  -- %31
      .pure .add64 [31, 0],  -- %32
      .store .W32 0 2,  -- effect
      .pure .zext32to64 [5]  -- %33
    ],
    term := .jump 15 [0, 31, 30, 29, 33, 28, 27, 26, 25, 24, 23, 22, 21, 32, 20, 19, 18] }

-- Block 15 (%0=x5, %1=x16, %2=x2, %3=x18, %4=x0, %5=x11, %6=x6, %7=x1, %8=x15, %9=x4, %10=x17, %11=x14, %12=x8, %13=x12, %14=x10, %15=x9, %16=x13)
@[expose] def unRLE_obuf_to_output_FAST_ir_15 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [16],  -- %17
      .pure (.const32 0x1#32) [],  -- %18
      .pure .sub32 [1, 0],  -- %19
      .pure .trunc64to32 [18],  -- %20
      .pure (.const32 0x2#32) [],  -- %21
      .pure .add32 [1, 0],  -- %22
      .pure .trunc64to32 [20],  -- %23
      .pure .trunc64to32 [20],  -- %24
      .pure .sub32 [1, 0],  -- %25
      .pure .subFlags32 [2, 1],  -- %26
      .pure (.const64 0x18#64) [],  -- %27
      .pure .add64 [23, 0],  -- %28
      .store .W32 0 9,  -- effect
      .pure (.const64 0x444#64) [],  -- %29
      .pure .add64 [25, 0],  -- %30
      .store .W32 0 8,  -- effect
      .pure .zext32to64 [11],  -- %31
      .pure .zext32to64 [9]  -- %32
    ],
    term := .condBr (.flags .EQ 6) 30 [27, 28, 24, 18, 17, 19, 16, 21] 16 [1, 26, 25, 28, 23, 22, 21, 27, 20, 24, 31, 0, 29, 19, 18, 17, 16] }

-- Block 16 (%0=x5, %1=x6, %2=x1, %3=x0, %4=x4, %5=x17, %6=x14, %7=x11, %8=x8, %9=x15, %10=x16, %11=x3, %12=x18, %13=x12, %14=x10, %15=x9, %16=x13)
@[expose] def unRLE_obuf_to_output_FAST_ir_16 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [16],  -- %17
      .pure (.const32 0x1#32) [],  -- %18
      .pure .sub32 [1, 0],  -- %19
      .pure .subFlags32 [2, 1],  -- %20
      .pure .trunc64to32 [19],  -- %21
      .pure (.const32 0xff#32) [],  -- %22
      .pure .and32 [1, 0],  -- %23
      .pure (.const32 0x0#32) [],  -- %24
      .pure (.const32 0x0#32) [],  -- %25
      .pure (.csinc32 .NE) [1, 0, 5],  -- %26
      .pure .xor32 [3, 0],  -- %27
      .pure .trunc64to32 [25],  -- %28
      .pure .sub32 [1, 0],  -- %29
      .pure .subFlags32 [2, 1],  -- %30
      .pure .zext32to64 [3]  -- %31
    ],
    term := .condBr (.flags .NE 1) 33 [28, 0, 24, 22, 17, 16, 18, 15, 25] 17 [27, 26, 28, 25, 23, 31, 21, 20, 19, 18, 24, 29, 22, 17, 16, 15] }

-- Block 17 (%0=x4, %1=x17, %2=x0, %3=x14, %4=x8, %5=x5, %6=x16, %7=x3, %8=x18, %9=x12, %10=x11, %11=x1, %12=x15, %13=x10, %14=x9, %15=x13)
@[expose] def unRLE_obuf_to_output_FAST_ir_17 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [15],  -- %16
      .pure .trunc64to32 [15],  -- %17
      .pure .sub32 [1, 0],  -- %18
      .pure .subFlags32 [2, 1],  -- %19
      .pure (.const64 0x10#64) [],  -- %20
      .pure .add64 [18, 0],  -- %21
      .pure .trunc64to32 [18],  -- %22
      .store .W32 1 0  -- effect
    ],
    term := .condBr (.flags .CS 3) 67 [] 18 [18, 22, 20, 17, 16, 15, 14, 13, 12, 11, 10, 21, 9, 8, 7, 19] }

-- Block 18 (%0=x8, %1=x4, %2=x0, %3=x5, %4=x16, %5=x3, %6=x18, %7=x12, %8=x11, %9=x1, %10=x15, %11=x17, %12=x10, %13=x9, %14=x13, %15=x14)
@[expose] def unRLE_obuf_to_output_FAST_ir_18 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.shl64Imm 2) [14],  -- %16
      .pure .add64 [16, 0],  -- %17
      .load .W32 false false 0,  -- %18
      .pure .zext32to64 [0],  -- %19
      .pure (.lsr64Imm 8) [0],  -- %20
      .pure (.const64 0x3c#64) [],  -- %21
      .pure .add64 [19, 0],  -- %22
      .pure .trunc64to32 [2],  -- %23
      .store .W32 1 0,  -- effect
      .pure .trunc64to32 [20],  -- %24
      .pure .zext32to64 [6],  -- %25
      .pure .zext32to64 [7]  -- %26
    ],
    term := .condBr (.neZero32 2) 20 [23, 22, 21, 20, 24, 18, 1, 17, 16, 6, 15, 26, 19, 14, 13, 12, 11] 19 [24, 19, 22, 21, 20, 18, 0, 17, 16, 6, 15, 26, 14, 13, 12, 11] }

-- Block 19 (%0=x0, %1=x12, %2=x16, %3=x3, %4=x18, %5=x11, %6=x6, %7=x1, %8=x15, %9=x2, %10=x17, %11=x8, %12=x10, %13=x9, %14=x13, %15=x14)
@[expose] def unRLE_obuf_to_output_FAST_ir_19 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x1c#64) [],  -- %16
      .pure .add64 [16, 0],  -- %17
      .load .W32 true true 0,  -- %18
      .pure .trunc64to32 [0],  -- %19
      .pure (.const32 0x1#32) [],  -- %20
      .pure .add32 [1, 0],  -- %21
      .pure (.const32 0x200#32) [],  -- %22
      .pure .sub32 [1, 0],  -- %23
      .pure .subFlags32 [2, 1],  -- %24
      .pure (.shl64Imm 2) [6],  -- %25
      .pure .add64 [24, 0],  -- %26
      .load .W32 false false 0,  -- %27
      .pure (.const32 0x0#32) [],  -- %28
      .pure .trunc64to32 [10],  -- %29
      .pure (.csinc32 .EQ) [1, 0, 5],  -- %30
      .pure (.const64 0x1c#64) [],  -- %31
      .pure .add64 [31, 0],  -- %32
      .store .W32 0 2,  -- effect
      .pure .zext32to64 [5]  -- %33
    ],
    term := .jump 20 [0, 31, 30, 29, 33, 28, 27, 26, 25, 24, 23, 22, 32, 21, 20, 19, 18] }

-- Block 20 (%0=x5, %1=x16, %2=x3, %3=x18, %4=x0, %5=x11, %6=x6, %7=x1, %8=x15, %9=x2, %10=x17, %11=x8, %12=x12, %13=x10, %14=x9, %15=x13, %16=x14)
@[expose] def unRLE_obuf_to_output_FAST_ir_20 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [16],  -- %17
      .pure (.const32 0x1#32) [],  -- %18
      .pure .sub32 [1, 0],  -- %19
      .pure .trunc64to32 [18],  -- %20
      .pure (.const32 0x3#32) [],  -- %21
      .pure .add32 [1, 0],  -- %22
      .pure .trunc64to32 [20],  -- %23
      .pure .trunc64to32 [20],  -- %24
      .pure .sub32 [1, 0],  -- %25
      .pure .subFlags32 [2, 1],  -- %26
      .pure (.const64 0x18#64) [],  -- %27
      .pure .add64 [23, 0],  -- %28
      .store .W32 0 9,  -- effect
      .pure (.const64 0x444#64) [],  -- %29
      .pure .add64 [25, 0],  -- %30
      .store .W32 0 8,  -- effect
      .pure .zext32to64 [11]  -- %31
    ],
    term := .condBr (.flags .EQ 5) 30 [26, 27, 23, 18, 17, 19, 16, 15] 21 [0, 25, 24, 27, 22, 21, 26, 20, 23, 30, 19, 18, 17, 16, 15] }

-- Block 21 (%0=x4, %1=x6, %2=x1, %3=x0, %4=x2, %5=x17, %6=x11, %7=x8, %8=x15, %9=x16, %10=x12, %11=x10, %12=x9, %13=x13, %14=x14)
@[expose] def unRLE_obuf_to_output_FAST_ir_21 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [14],  -- %15
      .pure (.const32 0x1#32) [],  -- %16
      .pure .sub32 [1, 0],  -- %17
      .pure .subFlags32 [2, 1],  -- %18
      .pure .trunc64to32 [17],  -- %19
      .pure (.const32 0xff#32) [],  -- %20
      .pure .and32 [1, 0],  -- %21
      .pure (.const32 0x0#32) [],  -- %22
      .pure (.const32 0x0#32) [],  -- %23
      .pure (.csinc32 .NE) [1, 0, 5],  -- %24
      .pure .xor32 [3, 0],  -- %25
      .pure .trunc64to32 [23],  -- %26
      .pure .sub32 [1, 0],  -- %27
      .pure .subFlags32 [2, 1],  -- %28
      .pure .zext32to64 [3]  -- %29
    ],
    term := .condBr (.flags .NE 1) 34 [26, 0, 23, 21, 18, 17, 19, 16, 15] 22 [25, 24, 22, 26, 29, 20, 19, 23, 21, 18, 17, 16, 15] }

-- Block 22 (%0=x2, %1=x17, %2=x8, %3=x0, %4=x4, %5=x16, %6=x12, %7=x11, %8=x15, %9=x10, %10=x9, %11=x13, %12=x14)
@[expose] def unRLE_obuf_to_output_FAST_ir_22 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [12],  -- %13
      .pure .trunc64to32 [12],  -- %14
      .pure .sub32 [1, 0],  -- %15
      .pure .subFlags32 [2, 1]  -- %16
    ],
    term := .condBr (.flags .CS 0) 67 [] 23 [14, 16, 13, 12, 11, 15, 10, 9, 8, 7, 6, 5, 4] }

-- Block 23 (%0=x8, %1=x2, %2=x0, %3=x4, %4=x16, %5=x17, %6=x12, %7=x11, %8=x15, %9=x10, %10=x9, %11=x13, %12=x14)
@[expose] def unRLE_obuf_to_output_FAST_ir_23 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.shl64Imm 2) [11],  -- %13
      .pure .add64 [13, 0],  -- %14
      .load .W32 false false 0,  -- %15
      .pure .zext32to64 [0],  -- %16
      .pure (.lsr64Imm 8) [0],  -- %17
      .pure (.const64 0x3c#64) [],  -- %18
      .pure .add64 [16, 0],  -- %19
      .pure .trunc64to32 [2],  -- %20
      .store .W32 1 0,  -- effect
      .pure .trunc64to32 [17],  -- %21
      .pure .zext32to64 [6],  -- %22
      .pure .zext32to64 [7]  -- %23
    ],
    term := .condBr (.neZero32 2) 25 [20, 1, 19, 21, 6, 18, 23, 17, 16, 15, 14, 13, 12, 11] 24 [21, 17, 0, 19, 6, 18, 23, 16, 15, 14, 13, 12, 11] }

-- Block 24 (%0=x0, %1=x12, %2=x2, %3=x16, %4=x18, %5=x17, %6=x8, %7=x11, %8=x15, %9=x10, %10=x9, %11=x13, %12=x14)
@[expose] def unRLE_obuf_to_output_FAST_ir_24 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x1c#64) [],  -- %13
      .pure .add64 [13, 0],  -- %14
      .load .W32 true true 0,  -- %15
      .pure .trunc64to32 [0],  -- %16
      .pure (.const32 0x1#32) [],  -- %17
      .pure .add32 [1, 0],  -- %18
      .pure (.shl64Imm 2) [3],  -- %19
      .pure .add64 [18, 0],  -- %20
      .load .W32 false false 0,  -- %21
      .pure (.const32 0x200#32) [],  -- %22
      .pure .sub32 [4, 0],  -- %23
      .pure .subFlags32 [5, 1],  -- %24
      .pure (.const32 0x0#32) [],  -- %25
      .pure .trunc64to32 [10],  -- %26
      .pure (.csinc32 .EQ) [1, 0, 2],  -- %27
      .pure (.const64 0x1c#64) [],  -- %28
      .pure .add64 [28, 0],  -- %29
      .store .W32 0 2,  -- effect
      .pure .zext32to64 [8]  -- %30
    ],
    term := .jump 25 [0, 28, 27, 30, 26, 25, 24, 29, 23, 22, 21, 20, 19, 18] }

-- Block 25 (%0=x4, %1=x2, %2=x16, %3=x0, %4=x18, %5=x17, %6=x8, %7=x12, %8=x11, %9=x15, %10=x10, %11=x9, %12=x13, %13=x14)
@[expose] def unRLE_obuf_to_output_FAST_ir_25 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [13],  -- %14
      .pure (.const32 0x1#32) [],  -- %15
      .pure .sub32 [1, 0],  -- %16
      .pure .trunc64to32 [15],  -- %17
      .pure (.const32 0xff#32) [],  -- %18
      .pure .and32 [1, 0],  -- %19
      .pure .trunc64to32 [17],  -- %20
      .pure (.const32 0x4#32) [],  -- %21
      .pure .add32 [1, 0],  -- %22
      .pure (.const32 0x1#32) [],  -- %23
      .pure .sub32 [7, 0],  -- %24
      .pure .subFlags32 [8, 1],  -- %25
      .pure (.const64 0x18#64) [],  -- %26
      .pure .add64 [23, 0],  -- %27
      .store .W32 0 11,  -- effect
      .pure (.const32 0x0#32) [],  -- %28
      .pure (.const32 0x0#32) [],  -- %29
      .pure (.csinc32 .NE) [1, 0, 4],  -- %30
      .pure .trunc64to32 [26],  -- %31
      .pure .trunc64to32 [26],  -- %32
      .pure .sub32 [1, 0],  -- %33
      .pure .subFlags32 [2, 1],  -- %34
      .pure (.const64 0x444#64) [],  -- %35
      .pure .add64 [32, 0],  -- %36
      .store .W32 0 14,  -- effect
      .pure .xor32 [17, 6],  -- %37
      .pure (.const32 0x4#32) [],  -- %38
      .pure .add32 [1, 0],  -- %39
      .pure (.const64 0x10#64) [],  -- %40
      .pure .add64 [37, 0],  -- %41
      .store .W32 0 2,  -- effect
      .pure .zext32to64 [25]  -- %42
    ],
    term := .condBr (.flags .CS 8) 67 [] 26 [36, 38, 39, 0, 40, 35, 34, 33, 32, 31, 30, 29] }

-- Block 26 (%0=x8, %1=x18, %2=x0, %3=x1, %4=x16, %5=x12, %6=x11, %7=x15, %8=x10, %9=x9, %10=x13, %11=x14)
@[expose] def unRLE_obuf_to_output_FAST_ir_26 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.shl64Imm 2) [10],  -- %12
      .pure .add64 [12, 0],  -- %13
      .load .W32 false false 0,  -- %14
      .pure (.const32 0xff#32) [],  -- %15
      .pure .and32 [1, 0],  -- %16
      .pure (.lsr32Imm 8) [2],  -- %17
      .pure .zext32to64 [0],  -- %18
      .pure .zext32to64 [2],  -- %19
      .pure (.shl64Imm 32) [0],  -- %20
      .pure .or64 [2, 0],  -- %21
      .pure (.const64 0x3c#64) [],  -- %22
      .pure .add64 [20, 0],  -- %23
      .store .X64 0 2,  -- effect
      .pure .trunc64to32 [20],  -- %24
      .pure .zext32to64 [8],  -- %25
      .pure .zext32to64 [9]  -- %26
    ],
    term := .condBr (.neZero32 2) 28 [23, 22, 24, 1, 20, 19, 18, 17, 21, 16, 15] 27 [24, 21, 22, 0, 20, 19, 18, 17, 16, 15] }

-- Block 27 (%0=x0, %1=x12, %2=x16, %3=x8, %4=x11, %5=x15, %6=x10, %7=x9, %8=x13, %9=x14)
@[expose] def unRLE_obuf_to_output_FAST_ir_27 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x1c#64) [],  -- %10
      .pure .add64 [10, 0],  -- %11
      .load .W32 true true 0,  -- %12
      .pure .trunc64to32 [0],  -- %13
      .pure (.const32 0x1#32) [],  -- %14
      .pure .add32 [1, 0],  -- %15
      .pure (.shl64Imm 2) [3],  -- %16
      .pure .add64 [15, 0],  -- %17
      .load .W32 false false 0,  -- %18
      .pure (.const32 0x200#32) [],  -- %19
      .pure .sub32 [4, 0],  -- %20
      .pure .subFlags32 [5, 1],  -- %21
      .pure (.const32 0x0#32) [],  -- %22
      .pure .trunc64to32 [10],  -- %23
      .pure (.csinc32 .EQ) [1, 0, 2],  -- %24
      .pure (.const64 0x1c#64) [],  -- %25
      .pure .add64 [25, 0],  -- %26
      .store .W32 0 2,  -- effect
      .pure .zext32to64 [8]  -- %27
    ],
    term := .jump 28 [0, 25, 27, 24, 23, 22, 21, 20, 26, 19, 18] }

-- Block 28 (%0=x1, %1=x16, %2=x0, %3=x8, %4=x11, %5=x15, %6=x10, %7=x9, %8=x12, %9=x13, %10=x14)
@[expose] def unRLE_obuf_to_output_FAST_ir_28 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [10],  -- %11
      .pure (.const32 0x1#32) [],  -- %12
      .pure .sub32 [1, 0],  -- %13
      .pure .trunc64to32 [12],  -- %14
      .pure (.const32 0x5#32) [],  -- %15
      .pure .add32 [1, 0],  -- %16
      .pure (.const32 0x1#32) [],  -- %17
      .pure .sub32 [4, 0],  -- %18
      .pure .subFlags32 [5, 1],  -- %19
      .pure (.const64 0x18#64) [],  -- %20
      .pure .add64 [18, 0],  -- %21
      .store .W32 0 8,  -- effect
      .pure (.const32 0x0#32) [],  -- %22
      .pure (.const32 0x0#32) [],  -- %23
      .pure (.csinc32 .NE) [1, 0, 4],  -- %24
      .pure (.const64 0x444#64) [],  -- %25
      .pure .add64 [23, 0],  -- %26
      .store .W32 0 10,  -- effect
      .pure .trunc64to32 [23],  -- %27
      .pure .xor32 [0, 3],  -- %28
      .pure (.const64 0x40#64) [],  -- %29
      .pure .add64 [27, 0],  -- %30
      .store .W32 0 2  -- effect
    ],
    term := .jump 30 [26, 28, 25, 24, 23, 22, 21, 20] }

-- Block 29 (%0=x0, %1=x4, %2=x11, %3=x15, %4=x10, %5=x9, %6=x12, %7=x13, %8=x14)
@[expose] def unRLE_obuf_to_output_FAST_ir_29 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x40#64) [],  -- %9
      .pure .add64 [9, 0],  -- %10
      .pure .trunc64to32 [9],  -- %11
      .store .W32 1 0  -- effect
    ],
    term := .jump 30 [9, 11, 8, 7, 6, 5, 4, 3] }

-- Block 30 (%0=x11, %1=x0, %2=x15, %3=x10, %4=x9, %5=x12, %6=x13, %7=x14)
@[expose] def unRLE_obuf_to_output_FAST_ir_30 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x20#64) [],  -- %8
      .pure .add64 [8, 0],  -- %9
      .load .W32 false false 0,  -- %10
      .pure .zext32to64 [0]  -- %11
    ],
    term := .condBr (.eqZero32 1) 66 [0] 31 [10, 11, 9, 8, 7, 6, 5, 4] }

-- Block 31 (%0=x0, %1=x11, %2=x15, %3=x10, %4=x9, %5=x12, %6=x13, %7=x14)
@[expose] def unRLE_obuf_to_output_FAST_ir_31 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0xc#64) [],  -- %8
      .pure .add64 [8, 0],  -- %9
      .load .B8 false false 0,  -- %10
      .pure (.const64 0x18#64) [],  -- %11
      .pure .add64 [10, 0],  -- %12
      .load .X64 false true 0,  -- %13
      .store .B8 0 3,  -- effect
      .pure (.const64 0xc70#64) [],  -- %14
      .pure .add64 [14, 0],  -- %15
      .load .W32 false false 0,  -- %16
      .load .X64 false true 16,  -- %17
      .pure (.lsr32Imm 24) [1],  -- %18
      .pure .xor32 [8, 0],  -- %19
      .pure (.const64 0x18#64) [],  -- %20
      .pure .add64 [3, 0],  -- %21
      .load .X64 false true 0,  -- %22
      .pure (.const64 0x24#64) [],  -- %23
      .pure .add64 [6, 0],  -- %24
      .load .W32 false false 0,  -- %25
      .pure .zext32to64 [6],  -- %26
      .pure (.shl64Imm 2) [0],  -- %27
      .pure .add64 [25, 0],  -- %28
      .load .W32 false false 0,  -- %29
      .pure (.const64 0x1#64) [],  -- %30
      .pure .add64 [8, 0],  -- %31
      .pure (.const64 0x18#64) [],  -- %32
      .pure .add64 [15, 0],  -- %33
      .store .X64 0 2,  -- effect
      .pure (.const64 0x20#64) [],  -- %34
      .pure .add64 [17, 0],  -- %35
      .load .W32 false false 0,  -- %36
      .pure (.shl32Imm 8) [20],  -- %37
      .pure .xor32 [8, 0],  -- %38
      .pure (.const64 0x10#64) [],  -- %39
      .pure .add64 [39, 0],  -- %40
      .load .W32 false false 0,  -- %41
      .pure (.const32 0x1#32) [],  -- %42
      .pure .sub32 [1, 0],  -- %43
      .pure (.const64 0xc70#64) [],  -- %44
      .pure .add64 [44, 0],  -- %45
      .store .W32 0 7,  -- effect
      .pure (.const32 0x1#32) [],  -- %46
      .pure .sub32 [10, 0],  -- %47
      .pure (.const32 0x1#32) [],  -- %48
      .pure .add32 [23, 0],  -- %49
      .pure .addFlags32 [24, 1],  -- %50
      .pure (.const64 0x10#64) [],  -- %51
      .pure .add64 [51, 0],  -- %52
      .store .W32 0 9,  -- effect
      .pure .zext32to64 [5],  -- %53
      .pure .zext32to64 [4],  -- %54
      .pure (.shl64Imm 32) [0],  -- %55
      .pure .or64 [2, 0],  -- %56
      .pure (.const64 0x20#64) [],  -- %57
      .pure .add64 [40, 0],  -- %58
      .store .X64 0 2,  -- effect
      .pure .zext32to64 [11],  -- %59
      .pure .zext32to64 [16],  -- %60
      .pure .zext32to64 [13],  -- %61
      .pure .zext32to64 [18]  -- %62
    ],
    term := .condBr (.flags .CC 12) 3 [3, 2, 62, 45, 60, 59, 58, 57, 56, 55] 32 [45, 1, 0, 62, 60, 59, 58, 57, 56, 55] }

-- Block 32 (%0=x11, %1=x16, %2=x8, %3=x0, %4=x15, %5=x10, %6=x9, %7=x12, %8=x13, %9=x14)
@[expose] def unRLE_obuf_to_output_FAST_ir_32 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x28#64) [],  -- %10
      .pure .add64 [10, 0],  -- %11
      .load .W32 false false 0,  -- %12
      .pure (.const32 0x1#32) [],  -- %13
      .pure .add32 [1, 0],  -- %14
      .pure (.const64 0x28#64) [],  -- %15
      .pure .add64 [15, 0],  -- %16
      .store .W32 0 2  -- effect
    ],
    term := .jump 3 [15, 14, 13, 16, 12, 11, 10, 9, 8, 7] }

-- Block 33 (%0=x0, %1=x2, %2=x11, %3=x15, %4=x10, %5=x9, %6=x12, %7=x13, %8=x14)
@[expose] def unRLE_obuf_to_output_FAST_ir_33 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x40#64) [],  -- %9
      .pure .add64 [9, 0],  -- %10
      .pure .trunc64to32 [9],  -- %11
      .store .W32 1 0  -- effect
    ],
    term := .jump 30 [9, 11, 8, 7, 6, 5, 4, 3] }

-- Block 34 (%0=x0, %1=x18, %2=x11, %3=x15, %4=x10, %5=x9, %6=x12, %7=x13, %8=x14)
@[expose] def unRLE_obuf_to_output_FAST_ir_34 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x40#64) [],  -- %9
      .pure .add64 [9, 0],  -- %10
      .pure .trunc64to32 [9],  -- %11
      .store .W32 1 0  -- effect
    ],
    term := .jump 30 [9, 11, 8, 7, 6, 5, 4, 3] }

-- Block 35 (%0=x0)
@[expose] def unRLE_obuf_to_output_FAST_ir_35 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const32 0xfa50#32) [],  -- %1
      .load .X64 false true 1,  -- %2
      .pure (.const64 0x28#64) [],  -- %3
      .pure .add64 [3, 0],  -- %4
      .load .W32 false false 0,  -- %5
      .pure .zext32to64 [4],  -- %6
      .pure .add64 [6, 0],  -- %7
      .load .W32 false false 0,  -- %8
      .pure (.const32 0x86a0#32) [],  -- %9
      .pure (.const64 0xc70#64) [],  -- %10
      .pure .add64 [10, 0],  -- %11
      .load .W32 false false 0,  -- %12
      .pure (.const32 0xffff#32) [],  -- %13
      .pure .and32 [4, 0],  -- %14
      .pure (.const32 0x10000#32) [],  -- %15
      .pure .or32 [1, 0],  -- %16
      .pure (.const64 0xc#64) [],  -- %17
      .pure .add64 [17, 0],  -- %18
      .load .B8 false false 0,  -- %19
      .pure (.const64 0x10#64) [],  -- %20
      .pure .add64 [20, 0],  -- %21
      .load .W32 false false 0,  -- %22
      .pure .mul32 [17, 6],  -- %23
      .pure (.const64 0x20#64) [],  -- %24
      .pure .add64 [22, 0],  -- %25
      .load .W32 false false 0,  -- %26
      .pure (.const64 0x444#64) [],  -- %27
      .pure .add64 [27, 0],  -- %28
      .load .W32 false false 0,  -- %29
      .pure (.const64 0x3c#64) [],  -- %30
      .pure .add64 [30, 0],  -- %31
      .load .X64 false true 0,  -- %32
      .pure .trunc64to32 [0],  -- %33
      .pure (.lsr64Imm 32) [1],  -- %34
      .pure .trunc64to32 [0],  -- %35
      .pure (.const64 0xc50#64) [],  -- %36
      .pure .add64 [36, 0],  -- %37
      .load .X64 false true 0,  -- %38
      .pure (.const64 0x18#64) [],  -- %39
      .pure .add64 [37, 0],  -- %40
      .load .X64 false true 0,  -- %41
      .pure (.const32 0x1#32) [],  -- %42
      .pure .add32 [34, 0],  -- %43
      .pure (.symAddr 1 0) [],  -- %44
      .pure (.const32 0x0#32) [],  -- %45
      .pure .or32 [0, 19],  -- %46
      .pure .zext32to64 [24],  -- %47
      .pure .zext32to64 [18],  -- %48
      .pure .zext32to64 [13],  -- %49
      .pure .zext32to64 [6],  -- %50
      .pure .zext32to64 [4],  -- %51
      .pure .zext32to64 [25],  -- %52
      .pure .zext32to64 [19],  -- %53
      .pure .zext32to64 [30],  -- %54
      .pure .zext32to64 [42],  -- %55
      .pure .zext32to64 [36],  -- %56
      .pure .zext32to64 [48]  -- %57
    ],
    term := .jump 36 [10, 9, 8, 7, 6, 57, 5, 4, 3, 2, 1, 19, 16, 13, 0] }

-- Block 36 (%0=x3, %1=x2, %2=x1, %3=x15, %4=x13, %5=x0, %6=x8, %7=x16, %8=x17, %9=x9, %10=x10, %11=x11, %12=x12, %13=x18, %14=x14)
@[expose] def unRLE_obuf_to_output_FAST_ir_36 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [14],  -- %15
      .pure (.const32 0x1#32) [],  -- %16
      .pure .sub32 [1, 0],  -- %17
      .pure .subFlags32 [2, 1]  -- %18
    ],
    term := .condBr (.flags .LT 0) 44 [17, 16, 15, 11, 10, 13, 12, 14, 7, 9, 8, 6, 4, 5] 37 [14, 13, 12, 18, 9, 8, 17, 7, 11, 16, 6, 5, 15, 10, 4] }

-- Block 37 (%0=x13, %1=x0, %2=x8, %3=x3, %4=x9, %5=x10, %6=x2, %7=x11, %8=x16, %9=x1, %10=x12, %11=x18, %12=x15, %13=x17, %14=x14)
@[expose] def unRLE_obuf_to_output_FAST_ir_37 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [14]  -- %15
    ],
    term := .condBr (.eqZero32 0) 63 [14, 13, 15, 11, 10, 12, 9, 8, 7, 6, 5] 38 [12, 15, 5, 10, 11, 4, 14, 13, 9, 6, 3, 8, 7, 2, 1] }

-- Block 38 (%0=x3, %1=x13, %2=x12, %3=x10, %4=x9, %5=x18, %6=x0, %7=x8, %8=x2, %9=x1, %10=x15, %11=x11, %12=x16, %13=x17, %14=x14)
@[expose] def unRLE_obuf_to_output_FAST_ir_38 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %15
      .pure .trunc64to32 [15],  -- %16
      .pure .or32 [1, 0],  -- %17
      .pure (.const64 0x0#64) [],  -- %18
      .pure (.const64 0x0#64) [],  -- %19
      .pure .or64 [1, 0],  -- %20
      .pure (.const32 0x0#32) [],  -- %21
      .pure .trunc64to32 [20],  -- %22
      .pure .or32 [1, 0],  -- %23
      .pure .zext32to64 [6],  -- %24
      .pure (.const64 0x1#64) [],  -- %25
      .pure .sub64 [1, 0],  -- %26
      .pure .zext32to64 [3]  -- %27
    ],
    term := .jump 39 [1, 7, 26, 25, 24, 23, 0, 22, 21, 20, 19, 18, 17, 27, 16, 15, 14, 13] }

-- Block 39 (%0=x6, %1=x4, %2=x13, %3=x12, %4=x10, %5=x9, %6=x5, %7=x18, %8=x0, %9=x8, %10=x2, %11=x1, %12=x15, %13=x3, %14=x11, %15=x16, %16=x17, %17=x14)
@[expose] def unRLE_obuf_to_output_FAST_ir_39 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [17],  -- %18
      .pure .trunc64to32 [17],  -- %19
      .pure .sub32 [1, 0],  -- %20
      .pure .subFlags32 [2, 1]  -- %21
    ],
    term := .condBr (.flags .EQ 0) 42 [19, 20, 18, 17, 16, 14, 13, 12, 11, 10, 9, 7, 6, 5, 4] 40 [17, 16, 18, 20, 15, 14, 21, 19, 8, 13, 12, 11, 10, 9, 7, 6, 5, 4] }

-- Block 40 (%0=x10, %1=x9, %2=x12, %3=x4, %4=x5, %5=x18, %6=x6, %7=x13, %8=x3, %9=x0, %10=x8, %11=x2, %12=x1, %13=x15, %14=x11, %15=x16, %16=x17, %17=x14)
@[expose] def unRLE_obuf_to_output_FAST_ir_40 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [17],  -- %18
      .pure .trunc64to32 [17],  -- %19
      .pure (.lsr32Imm 24) [0],  -- %20
      .pure .xor32 [2, 0],  -- %21
      .pure .add64 [19, 18],  -- %22
      .pure .trunc64to32 [22],  -- %23
      .store .B8 1 0,  -- effect
      .pure (.const64 0x1#64) [],  -- %24
      .pure .add64 [21, 0],  -- %25
      .pure .trunc64to32 [21],  -- %26
      .pure .trunc64to32 [1],  -- %27
      .pure .sub32 [1, 0],  -- %28
      .pure .subFlags32 [2, 1],  -- %29
      .pure .zext32to64 [8],  -- %30
      .pure (.shl64Imm 2) [0],  -- %31
      .pure .add64 [26, 0],  -- %32
      .load .W32 false false 0,  -- %33
      .pure .trunc64to32 [32],  -- %34
      .pure (.shl32Imm 8) [0],  -- %35
      .pure .xor32 [2, 0],  -- %36
      .pure .zext32to64 [0],  -- %37
      .pure .zext32to64 [1]  -- %38
    ],
    term := .condBr (.flags .NE 9) 39 [32, 13, 31, 36, 38, 1, 34, 33, 29, 28, 27, 26, 25, 30, 24, 23, 22, 21] 41 [36, 13, 30, 29, 28, 0, 38, 27, 24, 23, 26] }

-- Block 41 (%0=x12, %1=x4, %2=x3, %3=x0, %4=x8, %5=x9, %6=x10, %7=x2, %8=x11, %9=x16, %10=x1)
@[expose] def unRLE_obuf_to_output_FAST_ir_41 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .jump 62 [10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] }

-- Block 42 (%0=x13, %1=x4, %2=x12, %3=x10, %4=x9, %5=x18, %6=x0, %7=x8, %8=x2, %9=x1, %10=x15, %11=x11, %12=x16, %13=x17, %14=x14)
@[expose] def unRLE_obuf_to_output_FAST_ir_42 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [14],  -- %15
      .pure .trunc64to32 [14],  -- %16
      .pure .sub32 [1, 0],  -- %17
      .pure .add64 [15, 16],  -- %18
      .pure .zext32to64 [1],  -- %19
      .pure .zext32to64 [2]  -- %20
    ],
    term := .condBr (.eqZero32 3) 68 [14, 13, 1, 16, 17, 12, 9, 8, 11, 2] 43 [17, 16, 2, 0, 15, 12, 11, 10, 8, 7, 14, 13, 9, 6] }

-- Block 43 (%0=x10, %1=x9, %2=x12, %3=x13, %4=x18, %5=x2, %6=x1, %7=x15, %8=x16, %9=x17, %10=x0, %11=x8, %12=x11, %13=x14)
@[expose] def unRLE_obuf_to_output_FAST_ir_43 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [13],  -- %14
      .pure .trunc64to32 [13],  -- %15
      .pure (.lsr32Imm 24) [0],  -- %16
      .pure .xor32 [2, 0],  -- %17
      .pure (.const64 0x1#64) [],  -- %18
      .pure .add64 [16, 0],  -- %19
      .pure .trunc64to32 [19],  -- %20
      .store .B8 18 0,  -- effect
      .pure .trunc64to32 [17],  -- %21
      .pure (.const32 0x1#32) [],  -- %22
      .pure .sub32 [1, 0],  -- %23
      .pure .zext32to64 [6],  -- %24
      .pure (.shl64Imm 2) [0],  -- %25
      .pure .add64 [21, 0],  -- %26
      .load .W32 false false 0,  -- %27
      .pure .trunc64to32 [26],  -- %28
      .pure (.shl32Imm 8) [0],  -- %29
      .pure .xor32 [2, 0],  -- %30
      .pure .zext32to64 [7],  -- %31
      .pure .zext32to64 [1]  -- %32
    ],
    term := .jump 44 [27, 26, 25, 24, 23, 22, 21, 1, 20, 0, 32, 13, 19, 28] }

-- Block 44 (%0=x2, %1=x1, %2=x15, %3=x16, %4=x17, %5=x0, %6=x8, %7=x13, %8=x11, %9=x9, %10=x10, %11=x12, %12=x14, %13=x18)
@[expose] def unRLE_obuf_to_output_FAST_ir_44 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %14
      .pure .trunc64to32 [14],  -- %15
      .pure .or32 [1, 0],  -- %16
      .pure (.const32 0x0#32) [],  -- %17
      .pure .trunc64to32 [16],  -- %18
      .pure .or32 [1, 0],  -- %19
      .pure .trunc64to32 [19],  -- %20
      .pure .trunc64to32 [18],  -- %21
      .pure .sub32 [1, 0],  -- %22
      .pure .subFlags32 [2, 1],  -- %23
      .pure .zext32to64 [4],  -- %24
      .pure .zext32to64 [8]  -- %25
    ],
    term := .condBr (.flags .GT 2) 67 [] 45 [23, 1, 22, 21, 20, 19, 18, 17, 0, 16, 15, 14, 13, 12, 2] }

-- Block 45 (%0=x15, %1=x5, %2=x16, %3=x17, %4=x0, %5=x8, %6=x13, %7=x11, %8=x4, %9=x9, %10=x10, %11=x12, %12=x14, %13=x18, %14=flags)
@[expose] def unRLE_obuf_to_output_FAST_ir_45 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .flags],
    ops := [
    ],
    term := .condBr (.flags .EQ 0) 69 [14, 13, 10, 9, 8, 5, 4, 7, 12, 3] 46 [12, 11, 7, 6, 13, 8, 2, 5, 3, 1, 14, 10, 9] }

-- Block 46 (%0=x16, %1=x17, %2=x11, %3=x4, %4=x5, %5=x13, %6=x14, %7=x9, %8=x12, %9=x18, %10=x15, %11=x0, %12=x8)
@[expose] def unRLE_obuf_to_output_FAST_ir_46 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [12],  -- %13
      .pure .trunc64to32 [12],  -- %14
      .pure .sub32 [1, 0],  -- %15
      .pure .subFlags32 [2, 1]  -- %16
    ],
    term := .condBr (.flags .CS 0) 67 [] 47 [14, 16, 13, 12, 11, 10, 9, 8, 7, 15, 6, 5, 4] }

-- Block 47 (%0=x11, %1=x16, %2=x4, %3=x5, %4=x13, %5=x14, %6=x9, %7=x12, %8=x18, %9=x17, %10=x15, %11=x0, %12=x8)
@[expose] def unRLE_obuf_to_output_FAST_ir_47 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [11],  -- %13
      .pure .zext32to64 [0],  -- %14
      .pure (.shl64Imm 2) [0],  -- %15
      .pure .add64 [15, 0],  -- %16
      .load .W32 false false 0,  -- %17
      .pure .trunc64to32 [15],  -- %18
      .pure (.const32 0x1#32) [],  -- %19
      .pure .add32 [1, 0],  -- %20
      .pure (.const32 0xff#32) [],  -- %21
      .pure .and32 [4, 0],  -- %22
      .pure .zext32to64 [5],  -- %23
      .pure (.lsr64Imm 8) [0],  -- %24
      .pure .trunc64to32 [21],  -- %25
      .pure (.const32 0xff#32) [],  -- %26
      .pure .and32 [1, 0],  -- %27
      .pure .trunc64to32 [24],  -- %28
      .pure .sub32 [6, 0],  -- %29
      .pure .subFlags32 [7, 1],  -- %30
      .pure .zext32to64 [3],  -- %31
      .pure .zext32to64 [11],  -- %32
      .pure .zext32to64 [10],  -- %33
      .pure .zext32to64 [6],  -- %34
      .pure .zext32to64 [14]  -- %35
    ],
    term := .condBr (.flags .NE 5) 50 [31, 4, 29, 28, 27, 3, 2, 25, 24, 23, 11, 26, 35, 30] 48 [33, 30, 11, 26, 32, 35, 25, 31, 1, 29, 28, 27, 0, 24, 23] }

-- Block 48 (%0=x4, %1=x14, %2=x16, %3=x17, %4=x5, %5=x11, %6=x15, %7=x13, %8=x10, %9=x9, %10=x12, %11=x18, %12=x2, %13=x0, %14=x8)
@[expose] def unRLE_obuf_to_output_FAST_ir_48 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [14],  -- %15
      .pure .trunc64to32 [14],  -- %16
      .pure .sub32 [1, 0],  -- %17
      .pure .subFlags32 [2, 1]  -- %18
    ],
    term := .condBr (.flags .NE 0) 52 [16, 15, 13, 18, 12, 17, 14, 11, 5, 4, 9, 10, 8, 7] 49 [14, 11, 10, 9, 8, 7, 6, 12, 5, 4, 16, 15, 13, 17] }

-- Block 49 (%0=x5, %1=x13, %2=x10, %3=x9, %4=x12, %5=x18, %6=x2, %7=x15, %8=x0, %9=x8, %10=x16, %11=x17, %12=x11, %13=x14)
@[expose] def unRLE_obuf_to_output_FAST_ir_49 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %14
      .pure .trunc64to32 [14],  -- %15
      .pure .or32 [1, 0],  -- %16
      .pure .zext32to64 [0]  -- %17
    ],
    term := .jump 50 [16, 15, 14, 13, 12, 11, 0, 10, 9, 8, 7, 6, 5, 4] }

-- Block 50 (%0=x13, %1=x10, %2=x9, %3=x12, %4=x18, %5=x2, %6=x1, %7=x15, %8=x0, %9=x8, %10=x16, %11=x17, %12=x11, %13=x14)
@[expose] def unRLE_obuf_to_output_FAST_ir_50 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [13]  -- %14
    ],
    term := .condBr (.neZero32 0) 43 [13, 12, 11, 14, 10, 9, 8, 7, 4, 3, 6, 5, 2, 1] 51 [6, 5, 14, 12, 13, 9, 2, 4, 8, 11] }

-- Block 51 (%0=x0, %1=x8, %2=x13, %3=x9, %4=x10, %5=x2, %6=x11, %7=x16, %8=x1, %9=x12)
@[expose] def unRLE_obuf_to_output_FAST_ir_51 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .jump 68 [9, 8, 7, 6, 5, 4, 3, 2, 1, 0] }

-- Block 52 (%0=x16, %1=x17, %2=x11, %3=x4, %4=x15, %5=x14, %6=x5, %7=x13, %8=x0, %9=x8, %10=x9, %11=x10, %12=x12, %13=x18)
@[expose] def unRLE_obuf_to_output_FAST_ir_52 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [13],  -- %14
      .pure .trunc64to32 [13],  -- %15
      .pure .sub32 [1, 0],  -- %16
      .pure .subFlags32 [2, 1]  -- %17
    ],
    term := .condBr (.flags .CS 0) 67 [] 53 [15, 17, 14, 13, 12, 11, 10, 16, 9, 8, 7, 6, 5, 4] }

-- Block 53 (%0=x11, %1=x16, %2=x4, %3=x15, %4=x14, %5=x5, %6=x13, %7=x17, %8=x0, %9=x8, %10=x9, %11=x10, %12=x12, %13=x18)
@[expose] def unRLE_obuf_to_output_FAST_ir_53 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.shl64Imm 2) [12],  -- %14
      .pure .add64 [14, 0],  -- %15
      .load .W32 false false 0,  -- %16
      .pure .trunc64to32 [14],  -- %17
      .pure (.const32 0x2#32) [],  -- %18
      .pure .add32 [1, 0],  -- %19
      .pure (.const32 0x2#32) [],  -- %20
      .pure .trunc64to32 [17],  -- %21
      .pure .sub32 [2, 0],  -- %22
      .pure .subFlags32 [3, 1],  -- %23
      .pure .trunc64to32 [19],  -- %24
      .pure (.const32 0x1#32) [],  -- %25
      .pure .add32 [1, 0],  -- %26
      .pure (.const32 0x0#32) [],  -- %27
      .pure .trunc64to32 [22],  -- %28
      .pure .or32 [1, 0],  -- %29
      .pure .zext32to64 [13],  -- %30
      .pure (.lsr64Imm 8) [0],  -- %31
      .pure .zext32to64 [11],  -- %32
      .pure .zext32to64 [6],  -- %33
      .pure .zext32to64 [4],  -- %34
      .pure .zext32to64 [18],  -- %35
      .pure .zext32to64 [15]  -- %36
    ],
    term := .condBr (.flags .EQ 13) 36 [4, 3, 2, 33, 30, 28, 27, 5, 29, 26, 25, 36, 24, 23, 32] 54 [1, 34, 31, 0, 5, 29, 33, 30, 36, 32, 28, 27, 26, 25, 24, 23] }

-- Block 54 (%0=x6, %1=x4, %2=x5, %3=x3, %4=x16, %5=x17, %6=x15, %7=x13, %8=x11, %9=x14, %10=x0, %11=x8, %12=x9, %13=x10, %14=x12, %15=x18)
@[expose] def unRLE_obuf_to_output_FAST_ir_54 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [15],  -- %16
      .pure (.const32 0xff#32) [],  -- %17
      .pure .and32 [1, 0],  -- %18
      .pure .trunc64to32 [17],  -- %19
      .pure (.const32 0x2#32) [],  -- %20
      .pure .add32 [1, 0],  -- %21
      .pure .trunc64to32 [19],  -- %22
      .pure .sub32 [4, 0],  -- %23
      .pure .subFlags32 [5, 1],  -- %24
      .pure .zext32to64 [3],  -- %25
      .pure .zext32to64 [7]  -- %26
    ],
    term := .condBr (.flags .NE 2) 36 [23, 1, 0, 20, 19, 16, 15, 22, 21, 14, 13, 18, 12, 11, 17] 55 [22, 21, 18, 25, 20, 17, 24, 19, 16, 15, 14, 13, 12, 11] }

-- Block 55 (%0=x16, %1=x17, %2=x11, %3=x4, %4=x15, %5=x14, %6=x5, %7=x13, %8=x0, %9=x8, %10=x9, %11=x10, %12=x12, %13=x18)
@[expose] def unRLE_obuf_to_output_FAST_ir_55 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [13],  -- %14
      .pure .trunc64to32 [13],  -- %15
      .pure .sub32 [1, 0],  -- %16
      .pure .subFlags32 [2, 1]  -- %17
    ],
    term := .condBr (.flags .CS 0) 67 [] 56 [15, 17, 14, 13, 12, 11, 10, 16, 9, 8, 7, 6, 5, 4] }

-- Block 56 (%0=x11, %1=x16, %2=x4, %3=x15, %4=x14, %5=x5, %6=x13, %7=x17, %8=x0, %9=x8, %10=x9, %11=x10, %12=x12, %13=x18)
@[expose] def unRLE_obuf_to_output_FAST_ir_56 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.shl64Imm 2) [12],  -- %14
      .pure .add64 [14, 0],  -- %15
      .load .W32 false false 0,  -- %16
      .pure .trunc64to32 [14],  -- %17
      .pure (.const32 0x3#32) [],  -- %18
      .pure .add32 [1, 0],  -- %19
      .pure (.const32 0x3#32) [],  -- %20
      .pure .trunc64to32 [17],  -- %21
      .pure .sub32 [2, 0],  -- %22
      .pure .subFlags32 [3, 1],  -- %23
      .pure .trunc64to32 [19],  -- %24
      .pure (.const32 0x1#32) [],  -- %25
      .pure .add32 [1, 0],  -- %26
      .pure (.const32 0x0#32) [],  -- %27
      .pure .trunc64to32 [22],  -- %28
      .pure .or32 [1, 0],  -- %29
      .pure .zext32to64 [13],  -- %30
      .pure (.lsr64Imm 8) [0],  -- %31
      .pure (.const32 0x0#32) [],  -- %32
      .pure .trunc64to32 [1],  -- %33
      .pure .or32 [1, 0],  -- %34
      .pure .zext32to64 [14],  -- %35
      .pure .zext32to64 [9],  -- %36
      .pure .zext32to64 [7],  -- %37
      .pure .zext32to64 [3],  -- %38
      .pure .zext32to64 [22],  -- %39
      .pure .zext32to64 [19]  -- %40
    ],
    term := .condBr (.flags .EQ 17) 36 [5, 4, 3, 37, 34, 32, 31, 2, 33, 30, 29, 40, 28, 27, 36] 57 [1, 38, 9, 35, 0, 33, 37, 34, 40, 32, 31, 30, 29, 28, 27, 36] }

-- Block 57 (%0=x7, %1=x4, %2=x6, %3=x5, %4=x3, %5=x17, %6=x15, %7=x13, %8=x11, %9=x0, %10=x8, %11=x9, %12=x10, %13=x12, %14=x18, %15=x14)
@[expose] def unRLE_obuf_to_output_FAST_ir_57 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [15],  -- %16
      .pure (.const32 0xff#32) [],  -- %17
      .pure .and32 [1, 0],  -- %18
      .pure .trunc64to32 [17],  -- %19
      .pure (.const32 0x3#32) [],  -- %20
      .pure .add32 [1, 0],  -- %21
      .pure (.const32 0x0#32) [],  -- %22
      .pure .trunc64to32 [20],  -- %23
      .pure .or32 [1, 0],  -- %24
      .pure .trunc64to32 [21],  -- %25
      .pure .sub32 [7, 0],  -- %26
      .pure .subFlags32 [8, 1],  -- %27
      .pure .zext32to64 [6],  -- %28
      .pure .zext32to64 [10],  -- %29
      .pure .zext32to64 [5]  -- %30
    ],
    term := .condBr (.flags .NE 3) 36 [26, 2, 1, 24, 23, 21, 20, 0, 25, 19, 18, 22, 17, 16, 15] 58 [28, 25, 22, 29, 24, 23, 21, 20, 19, 18, 17, 16, 15] }

-- Block 58 (%0=x6, %1=x17, %2=x11, %3=x4, %4=x15, %5=x13, %6=x0, %7=x8, %8=x9, %9=x10, %10=x12, %11=x18, %12=x14)
@[expose] def unRLE_obuf_to_output_FAST_ir_58 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [12],  -- %13
      .pure .trunc64to32 [12],  -- %14
      .pure .sub32 [1, 0],  -- %15
      .pure .subFlags32 [2, 1]  -- %16
    ],
    term := .condBr (.flags .CS 0) 67 [] 59 [14, 16, 15, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

-- Block 59 (%0=x11, %1=x6, %2=x17, %3=x4, %4=x15, %5=x13, %6=x0, %7=x8, %8=x9, %9=x10, %10=x12, %11=x18, %12=x14)
@[expose] def unRLE_obuf_to_output_FAST_ir_59 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.shl64Imm 2) [11],  -- %13
      .pure .add64 [13, 0],  -- %14
      .load .W32 false false 0,  -- %15
      .pure .zext32to64 [0],  -- %16
      .pure (.lsr64Imm 8) [0],  -- %17
      .pure .trunc64to32 [0],  -- %18
      .pure .trunc64to32 [16],  -- %19
      .pure .sub32 [1, 0],  -- %20
      .pure .subFlags32 [2, 1],  -- %21
      .pure .zext32to64 [6]  -- %22
    ],
    term := .condBr (.flags .CS 1) 67 [] 60 [22, 5, 0, 19, 18, 17, 16, 15, 20, 14, 13, 12, 11, 10] }

-- Block 60 (%0=x11, %1=x1, %2=x16, %3=x4, %4=x15, %5=x13, %6=x0, %7=x8, %8=x17, %9=x9, %10=x10, %11=x12, %12=x18, %13=x14)
@[expose] def unRLE_obuf_to_output_FAST_ir_60 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.shl64Imm 2) [12],  -- %14
      .pure .add64 [14, 0],  -- %15
      .load .W32 false false 0,  -- %16
      .pure .trunc64to32 [14],  -- %17
      .pure (.const32 0xff#32) [],  -- %18
      .pure .and32 [1, 0],  -- %19
      .pure (.const32 0x4#32) [],  -- %20
      .pure .add32 [1, 0],  -- %21
      .pure .trunc64to32 [18],  -- %22
      .pure (.const32 0x5#32) [],  -- %23
      .pure .add32 [1, 0],  -- %24
      .pure (.lsr32Imm 8) [8],  -- %25
      .pure (.const32 0xff#32) [],  -- %26
      .pure .and32 [10, 0],  -- %27
      .pure .zext32to64 [6],  -- %28
      .pure .zext32to64 [4],  -- %29
      .pure .zext32to64 [2],  -- %30
      .pure .zext32to64 [5]  -- %31
    ],
    term := .jump 36 [3, 2, 1, 27, 26, 25, 24, 0, 23, 22, 21, 31, 20, 19, 18] }

-- Block 61 (no params)
@[expose] def unRLE_obuf_to_output_FAST_ir_61 : BasicBlock :=
  { params := [],
    ops := [
      .pure (.const32 0x0#32) [],  -- %0
      .pure (.const32 0x0#32) [],  -- %1
      .pure .or32 [1, 0],  -- %2
      .pure .zext32to64 [0]  -- %3
    ],
    term := .ret [0] }

-- Block 62 (%0=x12, %1=x4, %2=x3, %3=x0, %4=x8, %5=x9, %6=x10, %7=x2, %8=x11, %9=x16, %10=x1)
@[expose] def unRLE_obuf_to_output_FAST_ir_62 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %11
      .pure (.const32 0x0#32) [],  -- %12
      .pure .or32 [1, 0],  -- %13
      .pure .add64 [13, 12],  -- %14
      .pure .trunc64to32 [12],  -- %15
      .pure .trunc64to32 [14],  -- %16
      .pure .sub32 [1, 0],  -- %17
      .pure .zext32to64 [4],  -- %18
      .pure .zext32to64 [1]  -- %19
    ],
    term := .jump 63 [16, 15, 1, 14, 13, 0, 12, 11, 10, 9, 5] }

-- Block 63 (%0=x0, %1=x8, %2=x13, %3=x9, %4=x10, %5=x3, %6=x2, %7=x11, %8=x16, %9=x1, %10=x12)
@[expose] def unRLE_obuf_to_output_FAST_ir_63 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .X64 false true 10,  -- %11
      .pure .trunc64to32 [10],  -- %12
      .pure .trunc64to32 [10],  -- %13
      .pure .sub32 [1, 0],  -- %14
      .pure (.const64 0x24#64) [],  -- %15
      .pure .add64 [4, 0],  -- %16
      .load .W32 false false 0,  -- %17
      .pure .add32 [0, 3],  -- %18
      .pure .addFlags32 [1, 4],  -- %19
      .pure (.const64 0x24#64) [],  -- %20
      .pure .add64 [9, 0],  -- %21
      .store .W32 0 3  -- effect
    ],
    term := .condBr (.flags .CC 2) 65 [21, 18, 17, 16, 15, 14, 13, 12, 10, 11, 19] 64 [10, 21, 18, 17, 16, 15, 14, 13, 12, 11, 19] }

-- Block 64 (%0=x14, %1=x0, %2=x9, %3=x10, %4=x3, %5=x2, %6=x11, %7=x16, %8=x1, %9=x12, %10=x13)
@[expose] def unRLE_obuf_to_output_FAST_ir_64 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x28#64) [],  -- %11
      .pure .add64 [11, 0],  -- %12
      .load .W32 false false 0,  -- %13
      .pure (.const32 0x1#32) [],  -- %14
      .pure .add32 [1, 0],  -- %15
      .pure (.const64 0x28#64) [],  -- %16
      .pure .add64 [16, 0],  -- %17
      .store .W32 0 2  -- effect
    ],
    term := .jump 65 [16, 15, 14, 13, 12, 11, 10, 9, 17, 8, 7] }

-- Block 65 (%0=x0, %1=x9, %2=x10, %3=x3, %4=x2, %5=x11, %6=x16, %7=x1, %8=x14, %9=x12, %10=x13)
@[expose] def unRLE_obuf_to_output_FAST_ir_65 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %11
      .pure (.const32 0x0#32) [],  -- %12
      .pure .or32 [1, 0],  -- %13
      .pure (.const64 0xc70#64) [],  -- %14
      .pure .add64 [14, 0],  -- %15
      .pure .trunc64to32 [14],  -- %16
      .store .W32 1 0,  -- effect
      .pure (.const64 0xc#64) [],  -- %17
      .pure .add64 [17, 0],  -- %18
      .pure .trunc64to32 [16],  -- %19
      .store .B8 1 0,  -- effect
      .pure (.const64 0x10#64) [],  -- %20
      .pure .add64 [20, 0],  -- %21
      .pure .trunc64to32 [18],  -- %22
      .store .W32 1 0,  -- effect
      .pure (.const64 0x444#64) [],  -- %23
      .pure .add64 [23, 0],  -- %24
      .pure .trunc64to32 [20],  -- %25
      .store .W32 1 0,  -- effect
      .pure (.const64 0xc50#64) [],  -- %26
      .pure .add64 [26, 0],  -- %27
      .store .X64 0 22,  -- effect
      .pure .trunc64to32 [21],  -- %28
      .pure .zext32to64 [0],  -- %29
      .pure .trunc64to32 [22],  -- %30
      .pure .zext32to64 [0],  -- %31
      .pure (.shl64Imm 32) [0],  -- %32
      .pure .or64 [3, 0],  -- %33
      .pure (.const64 0x3c#64) [],  -- %34
      .pure .add64 [34, 0],  -- %35
      .store .X64 0 2,  -- effect
      .pure (.const64 0x18#64) [],  -- %36
      .pure .add64 [28, 0],  -- %37
      .store .X64 0 28,  -- effect
      .pure (.const64 0x20#64) [],  -- %38
      .pure .add64 [30, 0],  -- %39
      .pure .trunc64to32 [29],  -- %40
      .store .W32 1 0,  -- effect
      .pure .zext32to64 [27]  -- %41
    ],
    term := .jump 66 [0] }

-- Block 66 (%0=x8)
@[expose] def unRLE_obuf_to_output_FAST_ir_66 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %1
      .pure .trunc64to32 [1],  -- %2
      .pure .or32 [1, 0],  -- %3
      .pure .zext32to64 [0]  -- %4
    ],
    term := .ret [0] }

-- Block 67 (no params)
@[expose] def unRLE_obuf_to_output_FAST_ir_67 : BasicBlock :=
  { params := [],
    ops := [
      .pure (.const32 0x1#32) [],  -- %0
      .pure .zext32to64 [0]  -- %1
    ],
    term := .ret [0] }

-- Block 68 (%0=x0, %1=x8, %2=x13, %3=x9, %4=x10, %5=x2, %6=x11, %7=x16, %8=x1, %9=x12)
@[expose] def unRLE_obuf_to_output_FAST_ir_68 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x1#32) [],  -- %10
      .pure .zext32to64 [0]  -- %11
    ],
    term := .jump 63 [11, 10, 9, 8, 7, 0, 6, 5, 4, 3, 2] }

-- Block 69 (%0=x15, %1=x5, %2=x0, %3=x8, %4=x13, %5=x9, %6=x10, %7=x11, %8=x16, %9=x12)
@[expose] def unRLE_obuf_to_output_FAST_ir_69 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %10
      .pure (.const32 0x0#32) [],  -- %11
      .pure .or32 [1, 0],  -- %12
      .pure (.const32 0x0#32) [],  -- %13
      .pure .trunc64to32 [13],  -- %14
      .pure .or32 [1, 0],  -- %15
      .pure (.const32 0x0#32) [],  -- %16
      .pure .trunc64to32 [15],  -- %17
      .pure .or32 [1, 0],  -- %18
      .pure .zext32to64 [6],  -- %19
      .pure .zext32to64 [4],  -- %20
      .pure .zext32to64 [2]  -- %21
    ],
    term := .jump 63 [19, 18, 17, 16, 15, 2, 1, 14, 13, 0, 12] }

@[expose] def unRLE_obuf_to_output_FASTIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64],
    retTys := [.i64],
    allocas := [],
    blocks := (List.append (List.append (List.append [unRLE_obuf_to_output_FAST_ir_0, unRLE_obuf_to_output_FAST_ir_1, unRLE_obuf_to_output_FAST_ir_2, unRLE_obuf_to_output_FAST_ir_3, unRLE_obuf_to_output_FAST_ir_4, unRLE_obuf_to_output_FAST_ir_5, unRLE_obuf_to_output_FAST_ir_6, unRLE_obuf_to_output_FAST_ir_7] [unRLE_obuf_to_output_FAST_ir_8, unRLE_obuf_to_output_FAST_ir_9, unRLE_obuf_to_output_FAST_ir_10, unRLE_obuf_to_output_FAST_ir_11, unRLE_obuf_to_output_FAST_ir_12, unRLE_obuf_to_output_FAST_ir_13, unRLE_obuf_to_output_FAST_ir_14, unRLE_obuf_to_output_FAST_ir_15, unRLE_obuf_to_output_FAST_ir_16]) (List.append [unRLE_obuf_to_output_FAST_ir_17, unRLE_obuf_to_output_FAST_ir_18, unRLE_obuf_to_output_FAST_ir_19, unRLE_obuf_to_output_FAST_ir_20, unRLE_obuf_to_output_FAST_ir_21, unRLE_obuf_to_output_FAST_ir_22, unRLE_obuf_to_output_FAST_ir_23, unRLE_obuf_to_output_FAST_ir_24, unRLE_obuf_to_output_FAST_ir_25] [unRLE_obuf_to_output_FAST_ir_26, unRLE_obuf_to_output_FAST_ir_27, unRLE_obuf_to_output_FAST_ir_28, unRLE_obuf_to_output_FAST_ir_29, unRLE_obuf_to_output_FAST_ir_30, unRLE_obuf_to_output_FAST_ir_31, unRLE_obuf_to_output_FAST_ir_32, unRLE_obuf_to_output_FAST_ir_33, unRLE_obuf_to_output_FAST_ir_34])) (List.append (List.append [unRLE_obuf_to_output_FAST_ir_35, unRLE_obuf_to_output_FAST_ir_36, unRLE_obuf_to_output_FAST_ir_37, unRLE_obuf_to_output_FAST_ir_38, unRLE_obuf_to_output_FAST_ir_39, unRLE_obuf_to_output_FAST_ir_40, unRLE_obuf_to_output_FAST_ir_41, unRLE_obuf_to_output_FAST_ir_42] [unRLE_obuf_to_output_FAST_ir_43, unRLE_obuf_to_output_FAST_ir_44, unRLE_obuf_to_output_FAST_ir_45, unRLE_obuf_to_output_FAST_ir_46, unRLE_obuf_to_output_FAST_ir_47, unRLE_obuf_to_output_FAST_ir_48, unRLE_obuf_to_output_FAST_ir_49, unRLE_obuf_to_output_FAST_ir_50, unRLE_obuf_to_output_FAST_ir_51]) (List.append [unRLE_obuf_to_output_FAST_ir_52, unRLE_obuf_to_output_FAST_ir_53, unRLE_obuf_to_output_FAST_ir_54, unRLE_obuf_to_output_FAST_ir_55, unRLE_obuf_to_output_FAST_ir_56, unRLE_obuf_to_output_FAST_ir_57, unRLE_obuf_to_output_FAST_ir_58, unRLE_obuf_to_output_FAST_ir_59, unRLE_obuf_to_output_FAST_ir_60] [unRLE_obuf_to_output_FAST_ir_61, unRLE_obuf_to_output_FAST_ir_62, unRLE_obuf_to_output_FAST_ir_63, unRLE_obuf_to_output_FAST_ir_64, unRLE_obuf_to_output_FAST_ir_65, unRLE_obuf_to_output_FAST_ir_66, unRLE_obuf_to_output_FAST_ir_67, unRLE_obuf_to_output_FAST_ir_68, unRLE_obuf_to_output_FAST_ir_69]))) }

private def unRLE_obuf_to_output_FASTBlockOffs : List Nat := (List.append (List.append (List.append [0, 8, 20, 64, 68, 72, 92, 100] [128, 152, 176, 200, 224, 236, 252, 276, 300]) (List.append [324, 336, 352, 376, 400, 424, 432, 448, 472] [520, 540, 564, 600, 604, 612, 696, 712, 720])) (List.append (List.append [728, 804, 812, 816, 832, 840, 868, 872] [884, 904, 920, 924, 932, 960, 968, 972, 976]) (List.append [980, 988, 1020, 1036, 1044, 1080, 1100, 1108, 1124] [1152, 1160, 1172, 1196, 1208, 1244, 1252, 1260, 1268])))

private def unRLE_obuf_to_output_FASTChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  (List.append (List.append (List.append [([], unRLE_obuf_to_output_FAST_blkBytes_0), ([], unRLE_obuf_to_output_FAST_blkBytes_1), ([], unRLE_obuf_to_output_FAST_blkBytes_2), ([], unRLE_obuf_to_output_FAST_blkBytes_3), ([], unRLE_obuf_to_output_FAST_blkBytes_4), ([], unRLE_obuf_to_output_FAST_blkBytes_5), ([], unRLE_obuf_to_output_FAST_blkBytes_6), ([], unRLE_obuf_to_output_FAST_blkBytes_7)] [([], unRLE_obuf_to_output_FAST_blkBytes_8), ([], unRLE_obuf_to_output_FAST_blkBytes_9), ([], unRLE_obuf_to_output_FAST_blkBytes_10), ([], unRLE_obuf_to_output_FAST_blkBytes_11), ([], unRLE_obuf_to_output_FAST_blkBytes_12), ([], unRLE_obuf_to_output_FAST_blkBytes_13), ([], unRLE_obuf_to_output_FAST_blkBytes_14), ([], unRLE_obuf_to_output_FAST_blkBytes_15), ([], unRLE_obuf_to_output_FAST_blkBytes_16)]) (List.append [([], unRLE_obuf_to_output_FAST_blkBytes_17), ([], unRLE_obuf_to_output_FAST_blkBytes_18), ([], unRLE_obuf_to_output_FAST_blkBytes_19), ([], unRLE_obuf_to_output_FAST_blkBytes_20), ([], unRLE_obuf_to_output_FAST_blkBytes_21), ([], unRLE_obuf_to_output_FAST_blkBytes_22), ([], unRLE_obuf_to_output_FAST_blkBytes_23), ([], unRLE_obuf_to_output_FAST_blkBytes_24), ([], unRLE_obuf_to_output_FAST_blkBytes_25)] [([], unRLE_obuf_to_output_FAST_blkBytes_26), ([], unRLE_obuf_to_output_FAST_blkBytes_27), ([], unRLE_obuf_to_output_FAST_blkBytes_28), ([], unRLE_obuf_to_output_FAST_blkBytes_29), ([], unRLE_obuf_to_output_FAST_blkBytes_30), ([], unRLE_obuf_to_output_FAST_blkBytes_31), ([], unRLE_obuf_to_output_FAST_blkBytes_32), ([], unRLE_obuf_to_output_FAST_blkBytes_33), ([], unRLE_obuf_to_output_FAST_blkBytes_34)])) (List.append (List.append [([], unRLE_obuf_to_output_FAST_blkBytes_35), ([], unRLE_obuf_to_output_FAST_blkBytes_36), ([], unRLE_obuf_to_output_FAST_blkBytes_37), ([], unRLE_obuf_to_output_FAST_blkBytes_38), ([], unRLE_obuf_to_output_FAST_blkBytes_39), ([], unRLE_obuf_to_output_FAST_blkBytes_40), ([], unRLE_obuf_to_output_FAST_blkBytes_41), ([], unRLE_obuf_to_output_FAST_blkBytes_42)] [([], unRLE_obuf_to_output_FAST_blkBytes_43), ([], unRLE_obuf_to_output_FAST_blkBytes_44), ([], unRLE_obuf_to_output_FAST_blkBytes_45), ([], unRLE_obuf_to_output_FAST_blkBytes_46), ([], unRLE_obuf_to_output_FAST_blkBytes_47), ([], unRLE_obuf_to_output_FAST_blkBytes_48), ([], unRLE_obuf_to_output_FAST_blkBytes_49), ([], unRLE_obuf_to_output_FAST_blkBytes_50), ([], unRLE_obuf_to_output_FAST_blkBytes_51)]) (List.append [([], unRLE_obuf_to_output_FAST_blkBytes_52), ([], unRLE_obuf_to_output_FAST_blkBytes_53), ([], unRLE_obuf_to_output_FAST_blkBytes_54), ([], unRLE_obuf_to_output_FAST_blkBytes_55), ([], unRLE_obuf_to_output_FAST_blkBytes_56), ([], unRLE_obuf_to_output_FAST_blkBytes_57), ([], unRLE_obuf_to_output_FAST_blkBytes_58), ([], unRLE_obuf_to_output_FAST_blkBytes_59), ([], unRLE_obuf_to_output_FAST_blkBytes_60)] [([], unRLE_obuf_to_output_FAST_blkBytes_61), ([], unRLE_obuf_to_output_FAST_blkBytes_62), ([], unRLE_obuf_to_output_FAST_blkBytes_63), ([], unRLE_obuf_to_output_FAST_blkBytes_64), ([], unRLE_obuf_to_output_FAST_blkBytes_65), ([], unRLE_obuf_to_output_FAST_blkBytes_66), ([], unRLE_obuf_to_output_FAST_blkBytes_67), ([], unRLE_obuf_to_output_FAST_blkBytes_68), ([], unRLE_obuf_to_output_FAST_blkBytes_69)])))

private def unRLE_obuf_to_output_FASTTail : List (BitVec 8) := []

private theorem unRLE_obuf_to_output_FAST_meta_ok :
    checkFnCertMeta unRLE_obuf_to_output_FASTAtom unRLE_obuf_to_output_FASTMachCFG unRLE_obuf_to_output_FASTHints unRLE_obuf_to_output_FASTIR unRLE_obuf_to_output_FASTChunks unRLE_obuf_to_output_FASTTail unRLE_obuf_to_output_FASTBlockOffs = true := by
  decide +kernel

private theorem unRLE_obuf_to_output_FAST_blk0_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_FASTAtom.relocs unRLE_obuf_to_output_FAST_blkBytes_0 unRLE_obuf_to_output_FAST_blk_0 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk0_lift :
    (liftFnBlockFast unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FASTHints 0 unRLE_obuf_to_output_FAST_blk_0 == some unRLE_obuf_to_output_FAST_ir_0) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk1_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_FASTAtom.relocs unRLE_obuf_to_output_FAST_blkBytes_1 unRLE_obuf_to_output_FAST_blk_1 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk1_lift :
    (liftFnBlockFast unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FASTHints 1 unRLE_obuf_to_output_FAST_blk_1 == some unRLE_obuf_to_output_FAST_ir_1) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk2_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_FASTAtom.relocs unRLE_obuf_to_output_FAST_blkBytes_2 unRLE_obuf_to_output_FAST_blk_2 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk2_lift :
    (liftFnBlockFast unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FASTHints 2 unRLE_obuf_to_output_FAST_blk_2 == some unRLE_obuf_to_output_FAST_ir_2) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk3_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_FASTAtom.relocs unRLE_obuf_to_output_FAST_blkBytes_3 unRLE_obuf_to_output_FAST_blk_3 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk3_lift :
    (liftFnBlockFast unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FASTHints 3 unRLE_obuf_to_output_FAST_blk_3 == some unRLE_obuf_to_output_FAST_ir_3) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk4_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_FASTAtom.relocs unRLE_obuf_to_output_FAST_blkBytes_4 unRLE_obuf_to_output_FAST_blk_4 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk4_lift :
    (liftFnBlockFast unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FASTHints 4 unRLE_obuf_to_output_FAST_blk_4 == some unRLE_obuf_to_output_FAST_ir_4) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk5_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_FASTAtom.relocs unRLE_obuf_to_output_FAST_blkBytes_5 unRLE_obuf_to_output_FAST_blk_5 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk5_lift :
    (liftFnBlockFast unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FASTHints 5 unRLE_obuf_to_output_FAST_blk_5 == some unRLE_obuf_to_output_FAST_ir_5) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk6_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_FASTAtom.relocs unRLE_obuf_to_output_FAST_blkBytes_6 unRLE_obuf_to_output_FAST_blk_6 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk6_lift :
    (liftFnBlockFast unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FASTHints 6 unRLE_obuf_to_output_FAST_blk_6 == some unRLE_obuf_to_output_FAST_ir_6) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk7_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_FASTAtom.relocs unRLE_obuf_to_output_FAST_blkBytes_7 unRLE_obuf_to_output_FAST_blk_7 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk7_lift :
    (liftFnBlockFast unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FASTHints 7 unRLE_obuf_to_output_FAST_blk_7 == some unRLE_obuf_to_output_FAST_ir_7) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk8_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_FASTAtom.relocs unRLE_obuf_to_output_FAST_blkBytes_8 unRLE_obuf_to_output_FAST_blk_8 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk8_lift :
    (liftFnBlockFast unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FASTHints 8 unRLE_obuf_to_output_FAST_blk_8 == some unRLE_obuf_to_output_FAST_ir_8) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk9_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_FASTAtom.relocs unRLE_obuf_to_output_FAST_blkBytes_9 unRLE_obuf_to_output_FAST_blk_9 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk9_lift :
    (liftFnBlockFast unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FASTHints 9 unRLE_obuf_to_output_FAST_blk_9 == some unRLE_obuf_to_output_FAST_ir_9) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk10_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_FASTAtom.relocs unRLE_obuf_to_output_FAST_blkBytes_10 unRLE_obuf_to_output_FAST_blk_10 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk10_lift :
    (liftFnBlockFast unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FASTHints 10 unRLE_obuf_to_output_FAST_blk_10 == some unRLE_obuf_to_output_FAST_ir_10) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk11_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_FASTAtom.relocs unRLE_obuf_to_output_FAST_blkBytes_11 unRLE_obuf_to_output_FAST_blk_11 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk11_lift :
    (liftFnBlockFast unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FASTHints 11 unRLE_obuf_to_output_FAST_blk_11 == some unRLE_obuf_to_output_FAST_ir_11) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk12_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_FASTAtom.relocs unRLE_obuf_to_output_FAST_blkBytes_12 unRLE_obuf_to_output_FAST_blk_12 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk12_lift :
    (liftFnBlockFast unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FASTHints 12 unRLE_obuf_to_output_FAST_blk_12 == some unRLE_obuf_to_output_FAST_ir_12) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk13_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_FASTAtom.relocs unRLE_obuf_to_output_FAST_blkBytes_13 unRLE_obuf_to_output_FAST_blk_13 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk13_lift :
    (liftFnBlockFast unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FASTHints 13 unRLE_obuf_to_output_FAST_blk_13 == some unRLE_obuf_to_output_FAST_ir_13) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk14_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_FASTAtom.relocs unRLE_obuf_to_output_FAST_blkBytes_14 unRLE_obuf_to_output_FAST_blk_14 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk14_lift :
    (liftFnBlockFast unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FASTHints 14 unRLE_obuf_to_output_FAST_blk_14 == some unRLE_obuf_to_output_FAST_ir_14) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk15_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_FASTAtom.relocs unRLE_obuf_to_output_FAST_blkBytes_15 unRLE_obuf_to_output_FAST_blk_15 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk15_lift :
    (liftFnBlockFast unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FASTHints 15 unRLE_obuf_to_output_FAST_blk_15 == some unRLE_obuf_to_output_FAST_ir_15) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk16_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_FASTAtom.relocs unRLE_obuf_to_output_FAST_blkBytes_16 unRLE_obuf_to_output_FAST_blk_16 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk16_lift :
    (liftFnBlockFast unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FASTHints 16 unRLE_obuf_to_output_FAST_blk_16 == some unRLE_obuf_to_output_FAST_ir_16) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk17_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_FASTAtom.relocs unRLE_obuf_to_output_FAST_blkBytes_17 unRLE_obuf_to_output_FAST_blk_17 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk17_lift :
    (liftFnBlockFast unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FASTHints 17 unRLE_obuf_to_output_FAST_blk_17 == some unRLE_obuf_to_output_FAST_ir_17) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk18_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_FASTAtom.relocs unRLE_obuf_to_output_FAST_blkBytes_18 unRLE_obuf_to_output_FAST_blk_18 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk18_lift :
    (liftFnBlockFast unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FASTHints 18 unRLE_obuf_to_output_FAST_blk_18 == some unRLE_obuf_to_output_FAST_ir_18) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk19_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_FASTAtom.relocs unRLE_obuf_to_output_FAST_blkBytes_19 unRLE_obuf_to_output_FAST_blk_19 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk19_lift :
    (liftFnBlockFast unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FASTHints 19 unRLE_obuf_to_output_FAST_blk_19 == some unRLE_obuf_to_output_FAST_ir_19) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk20_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_FASTAtom.relocs unRLE_obuf_to_output_FAST_blkBytes_20 unRLE_obuf_to_output_FAST_blk_20 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk20_lift :
    (liftFnBlockFast unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FASTHints 20 unRLE_obuf_to_output_FAST_blk_20 == some unRLE_obuf_to_output_FAST_ir_20) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk21_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_FASTAtom.relocs unRLE_obuf_to_output_FAST_blkBytes_21 unRLE_obuf_to_output_FAST_blk_21 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk21_lift :
    (liftFnBlockFast unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FASTHints 21 unRLE_obuf_to_output_FAST_blk_21 == some unRLE_obuf_to_output_FAST_ir_21) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk22_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_FASTAtom.relocs unRLE_obuf_to_output_FAST_blkBytes_22 unRLE_obuf_to_output_FAST_blk_22 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk22_lift :
    (liftFnBlockFast unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FASTHints 22 unRLE_obuf_to_output_FAST_blk_22 == some unRLE_obuf_to_output_FAST_ir_22) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk23_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_FASTAtom.relocs unRLE_obuf_to_output_FAST_blkBytes_23 unRLE_obuf_to_output_FAST_blk_23 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk23_lift :
    (liftFnBlockFast unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FASTHints 23 unRLE_obuf_to_output_FAST_blk_23 == some unRLE_obuf_to_output_FAST_ir_23) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk24_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_FASTAtom.relocs unRLE_obuf_to_output_FAST_blkBytes_24 unRLE_obuf_to_output_FAST_blk_24 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk24_lift :
    (liftFnBlockFast unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FASTHints 24 unRLE_obuf_to_output_FAST_blk_24 == some unRLE_obuf_to_output_FAST_ir_24) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk25_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_FASTAtom.relocs unRLE_obuf_to_output_FAST_blkBytes_25 unRLE_obuf_to_output_FAST_blk_25 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk25_lift :
    (liftFnBlockFast unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FASTHints 25 unRLE_obuf_to_output_FAST_blk_25 == some unRLE_obuf_to_output_FAST_ir_25) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk26_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_FASTAtom.relocs unRLE_obuf_to_output_FAST_blkBytes_26 unRLE_obuf_to_output_FAST_blk_26 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk26_lift :
    (liftFnBlockFast unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FASTHints 26 unRLE_obuf_to_output_FAST_blk_26 == some unRLE_obuf_to_output_FAST_ir_26) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk27_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_FASTAtom.relocs unRLE_obuf_to_output_FAST_blkBytes_27 unRLE_obuf_to_output_FAST_blk_27 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk27_lift :
    (liftFnBlockFast unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FASTHints 27 unRLE_obuf_to_output_FAST_blk_27 == some unRLE_obuf_to_output_FAST_ir_27) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk28_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_FASTAtom.relocs unRLE_obuf_to_output_FAST_blkBytes_28 unRLE_obuf_to_output_FAST_blk_28 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk28_lift :
    (liftFnBlockFast unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FASTHints 28 unRLE_obuf_to_output_FAST_blk_28 == some unRLE_obuf_to_output_FAST_ir_28) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk29_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_FASTAtom.relocs unRLE_obuf_to_output_FAST_blkBytes_29 unRLE_obuf_to_output_FAST_blk_29 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk29_lift :
    (liftFnBlockFast unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FASTHints 29 unRLE_obuf_to_output_FAST_blk_29 == some unRLE_obuf_to_output_FAST_ir_29) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk30_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_FASTAtom.relocs unRLE_obuf_to_output_FAST_blkBytes_30 unRLE_obuf_to_output_FAST_blk_30 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk30_lift :
    (liftFnBlockFast unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FASTHints 30 unRLE_obuf_to_output_FAST_blk_30 == some unRLE_obuf_to_output_FAST_ir_30) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk31_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_FASTAtom.relocs unRLE_obuf_to_output_FAST_blkBytes_31 unRLE_obuf_to_output_FAST_blk_31 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk31_lift :
    (liftFnBlockFast unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FASTHints 31 unRLE_obuf_to_output_FAST_blk_31 == some unRLE_obuf_to_output_FAST_ir_31) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk32_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_FASTAtom.relocs unRLE_obuf_to_output_FAST_blkBytes_32 unRLE_obuf_to_output_FAST_blk_32 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk32_lift :
    (liftFnBlockFast unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FASTHints 32 unRLE_obuf_to_output_FAST_blk_32 == some unRLE_obuf_to_output_FAST_ir_32) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk33_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_FASTAtom.relocs unRLE_obuf_to_output_FAST_blkBytes_33 unRLE_obuf_to_output_FAST_blk_33 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk33_lift :
    (liftFnBlockFast unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FASTHints 33 unRLE_obuf_to_output_FAST_blk_33 == some unRLE_obuf_to_output_FAST_ir_33) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk34_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_FASTAtom.relocs unRLE_obuf_to_output_FAST_blkBytes_34 unRLE_obuf_to_output_FAST_blk_34 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk34_lift :
    (liftFnBlockFast unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FASTHints 34 unRLE_obuf_to_output_FAST_blk_34 == some unRLE_obuf_to_output_FAST_ir_34) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk35_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_FASTAtom.relocs unRLE_obuf_to_output_FAST_blkBytes_35 unRLE_obuf_to_output_FAST_blk_35 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk35_lift :
    (liftFnBlockFast unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FASTHints 35 unRLE_obuf_to_output_FAST_blk_35 == some unRLE_obuf_to_output_FAST_ir_35) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk36_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_FASTAtom.relocs unRLE_obuf_to_output_FAST_blkBytes_36 unRLE_obuf_to_output_FAST_blk_36 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk36_lift :
    (liftFnBlockFast unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FASTHints 36 unRLE_obuf_to_output_FAST_blk_36 == some unRLE_obuf_to_output_FAST_ir_36) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk37_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_FASTAtom.relocs unRLE_obuf_to_output_FAST_blkBytes_37 unRLE_obuf_to_output_FAST_blk_37 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk37_lift :
    (liftFnBlockFast unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FASTHints 37 unRLE_obuf_to_output_FAST_blk_37 == some unRLE_obuf_to_output_FAST_ir_37) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk38_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_FASTAtom.relocs unRLE_obuf_to_output_FAST_blkBytes_38 unRLE_obuf_to_output_FAST_blk_38 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk38_lift :
    (liftFnBlockFast unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FASTHints 38 unRLE_obuf_to_output_FAST_blk_38 == some unRLE_obuf_to_output_FAST_ir_38) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk39_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_FASTAtom.relocs unRLE_obuf_to_output_FAST_blkBytes_39 unRLE_obuf_to_output_FAST_blk_39 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk39_lift :
    (liftFnBlockFast unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FASTHints 39 unRLE_obuf_to_output_FAST_blk_39 == some unRLE_obuf_to_output_FAST_ir_39) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk40_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_FASTAtom.relocs unRLE_obuf_to_output_FAST_blkBytes_40 unRLE_obuf_to_output_FAST_blk_40 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk40_lift :
    (liftFnBlockFast unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FASTHints 40 unRLE_obuf_to_output_FAST_blk_40 == some unRLE_obuf_to_output_FAST_ir_40) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk41_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_FASTAtom.relocs unRLE_obuf_to_output_FAST_blkBytes_41 unRLE_obuf_to_output_FAST_blk_41 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk41_lift :
    (liftFnBlockFast unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FASTHints 41 unRLE_obuf_to_output_FAST_blk_41 == some unRLE_obuf_to_output_FAST_ir_41) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk42_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_FASTAtom.relocs unRLE_obuf_to_output_FAST_blkBytes_42 unRLE_obuf_to_output_FAST_blk_42 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk42_lift :
    (liftFnBlockFast unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FASTHints 42 unRLE_obuf_to_output_FAST_blk_42 == some unRLE_obuf_to_output_FAST_ir_42) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk43_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_FASTAtom.relocs unRLE_obuf_to_output_FAST_blkBytes_43 unRLE_obuf_to_output_FAST_blk_43 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk43_lift :
    (liftFnBlockFast unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FASTHints 43 unRLE_obuf_to_output_FAST_blk_43 == some unRLE_obuf_to_output_FAST_ir_43) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk44_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_FASTAtom.relocs unRLE_obuf_to_output_FAST_blkBytes_44 unRLE_obuf_to_output_FAST_blk_44 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk44_lift :
    (liftFnBlockFast unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FASTHints 44 unRLE_obuf_to_output_FAST_blk_44 == some unRLE_obuf_to_output_FAST_ir_44) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk45_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_FASTAtom.relocs unRLE_obuf_to_output_FAST_blkBytes_45 unRLE_obuf_to_output_FAST_blk_45 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk45_lift :
    (liftFnBlockFast unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FASTHints 45 unRLE_obuf_to_output_FAST_blk_45 == some unRLE_obuf_to_output_FAST_ir_45) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk46_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_FASTAtom.relocs unRLE_obuf_to_output_FAST_blkBytes_46 unRLE_obuf_to_output_FAST_blk_46 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk46_lift :
    (liftFnBlockFast unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FASTHints 46 unRLE_obuf_to_output_FAST_blk_46 == some unRLE_obuf_to_output_FAST_ir_46) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk47_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_FASTAtom.relocs unRLE_obuf_to_output_FAST_blkBytes_47 unRLE_obuf_to_output_FAST_blk_47 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk47_lift :
    (liftFnBlockFast unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FASTHints 47 unRLE_obuf_to_output_FAST_blk_47 == some unRLE_obuf_to_output_FAST_ir_47) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk48_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_FASTAtom.relocs unRLE_obuf_to_output_FAST_blkBytes_48 unRLE_obuf_to_output_FAST_blk_48 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk48_lift :
    (liftFnBlockFast unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FASTHints 48 unRLE_obuf_to_output_FAST_blk_48 == some unRLE_obuf_to_output_FAST_ir_48) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk49_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_FASTAtom.relocs unRLE_obuf_to_output_FAST_blkBytes_49 unRLE_obuf_to_output_FAST_blk_49 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk49_lift :
    (liftFnBlockFast unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FASTHints 49 unRLE_obuf_to_output_FAST_blk_49 == some unRLE_obuf_to_output_FAST_ir_49) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk50_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_FASTAtom.relocs unRLE_obuf_to_output_FAST_blkBytes_50 unRLE_obuf_to_output_FAST_blk_50 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk50_lift :
    (liftFnBlockFast unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FASTHints 50 unRLE_obuf_to_output_FAST_blk_50 == some unRLE_obuf_to_output_FAST_ir_50) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk51_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_FASTAtom.relocs unRLE_obuf_to_output_FAST_blkBytes_51 unRLE_obuf_to_output_FAST_blk_51 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk51_lift :
    (liftFnBlockFast unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FASTHints 51 unRLE_obuf_to_output_FAST_blk_51 == some unRLE_obuf_to_output_FAST_ir_51) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk52_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_FASTAtom.relocs unRLE_obuf_to_output_FAST_blkBytes_52 unRLE_obuf_to_output_FAST_blk_52 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk52_lift :
    (liftFnBlockFast unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FASTHints 52 unRLE_obuf_to_output_FAST_blk_52 == some unRLE_obuf_to_output_FAST_ir_52) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk53_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_FASTAtom.relocs unRLE_obuf_to_output_FAST_blkBytes_53 unRLE_obuf_to_output_FAST_blk_53 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk53_lift :
    (liftFnBlockFast unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FASTHints 53 unRLE_obuf_to_output_FAST_blk_53 == some unRLE_obuf_to_output_FAST_ir_53) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk54_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_FASTAtom.relocs unRLE_obuf_to_output_FAST_blkBytes_54 unRLE_obuf_to_output_FAST_blk_54 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk54_lift :
    (liftFnBlockFast unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FASTHints 54 unRLE_obuf_to_output_FAST_blk_54 == some unRLE_obuf_to_output_FAST_ir_54) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk55_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_FASTAtom.relocs unRLE_obuf_to_output_FAST_blkBytes_55 unRLE_obuf_to_output_FAST_blk_55 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk55_lift :
    (liftFnBlockFast unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FASTHints 55 unRLE_obuf_to_output_FAST_blk_55 == some unRLE_obuf_to_output_FAST_ir_55) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk56_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_FASTAtom.relocs unRLE_obuf_to_output_FAST_blkBytes_56 unRLE_obuf_to_output_FAST_blk_56 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk56_lift :
    (liftFnBlockFast unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FASTHints 56 unRLE_obuf_to_output_FAST_blk_56 == some unRLE_obuf_to_output_FAST_ir_56) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk57_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_FASTAtom.relocs unRLE_obuf_to_output_FAST_blkBytes_57 unRLE_obuf_to_output_FAST_blk_57 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk57_lift :
    (liftFnBlockFast unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FASTHints 57 unRLE_obuf_to_output_FAST_blk_57 == some unRLE_obuf_to_output_FAST_ir_57) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk58_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_FASTAtom.relocs unRLE_obuf_to_output_FAST_blkBytes_58 unRLE_obuf_to_output_FAST_blk_58 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk58_lift :
    (liftFnBlockFast unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FASTHints 58 unRLE_obuf_to_output_FAST_blk_58 == some unRLE_obuf_to_output_FAST_ir_58) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk59_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_FASTAtom.relocs unRLE_obuf_to_output_FAST_blkBytes_59 unRLE_obuf_to_output_FAST_blk_59 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk59_lift :
    (liftFnBlockFast unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FASTHints 59 unRLE_obuf_to_output_FAST_blk_59 == some unRLE_obuf_to_output_FAST_ir_59) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk60_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_FASTAtom.relocs unRLE_obuf_to_output_FAST_blkBytes_60 unRLE_obuf_to_output_FAST_blk_60 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk60_lift :
    (liftFnBlockFast unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FASTHints 60 unRLE_obuf_to_output_FAST_blk_60 == some unRLE_obuf_to_output_FAST_ir_60) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk61_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_FASTAtom.relocs unRLE_obuf_to_output_FAST_blkBytes_61 unRLE_obuf_to_output_FAST_blk_61 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk61_lift :
    (liftFnBlockFast unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FASTHints 61 unRLE_obuf_to_output_FAST_blk_61 == some unRLE_obuf_to_output_FAST_ir_61) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk62_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_FASTAtom.relocs unRLE_obuf_to_output_FAST_blkBytes_62 unRLE_obuf_to_output_FAST_blk_62 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk62_lift :
    (liftFnBlockFast unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FASTHints 62 unRLE_obuf_to_output_FAST_blk_62 == some unRLE_obuf_to_output_FAST_ir_62) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk63_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_FASTAtom.relocs unRLE_obuf_to_output_FAST_blkBytes_63 unRLE_obuf_to_output_FAST_blk_63 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk63_lift :
    (liftFnBlockFast unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FASTHints 63 unRLE_obuf_to_output_FAST_blk_63 == some unRLE_obuf_to_output_FAST_ir_63) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk64_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_FASTAtom.relocs unRLE_obuf_to_output_FAST_blkBytes_64 unRLE_obuf_to_output_FAST_blk_64 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk64_lift :
    (liftFnBlockFast unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FASTHints 64 unRLE_obuf_to_output_FAST_blk_64 == some unRLE_obuf_to_output_FAST_ir_64) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk65_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_FASTAtom.relocs unRLE_obuf_to_output_FAST_blkBytes_65 unRLE_obuf_to_output_FAST_blk_65 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk65_lift :
    (liftFnBlockFast unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FASTHints 65 unRLE_obuf_to_output_FAST_blk_65 == some unRLE_obuf_to_output_FAST_ir_65) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk66_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_FASTAtom.relocs unRLE_obuf_to_output_FAST_blkBytes_66 unRLE_obuf_to_output_FAST_blk_66 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk66_lift :
    (liftFnBlockFast unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FASTHints 66 unRLE_obuf_to_output_FAST_blk_66 == some unRLE_obuf_to_output_FAST_ir_66) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk67_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_FASTAtom.relocs unRLE_obuf_to_output_FAST_blkBytes_67 unRLE_obuf_to_output_FAST_blk_67 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk67_lift :
    (liftFnBlockFast unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FASTHints 67 unRLE_obuf_to_output_FAST_blk_67 == some unRLE_obuf_to_output_FAST_ir_67) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk68_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_FASTAtom.relocs unRLE_obuf_to_output_FAST_blkBytes_68 unRLE_obuf_to_output_FAST_blk_68 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk68_lift :
    (liftFnBlockFast unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FASTHints 68 unRLE_obuf_to_output_FAST_blk_68 == some unRLE_obuf_to_output_FAST_ir_68) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk69_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_FASTAtom.relocs unRLE_obuf_to_output_FAST_blkBytes_69 unRLE_obuf_to_output_FAST_blk_69 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_FAST_blk69_lift :
    (liftFnBlockFast unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FASTHints 69 unRLE_obuf_to_output_FAST_blk_69 == some unRLE_obuf_to_output_FAST_ir_69) = true := by
  decide +kernel

theorem unRLE_obuf_to_output_FAST_decompiled :
    checkFnDecompiled unRLE_obuf_to_output_FASTAtom unRLE_obuf_to_output_FASTMachCFG unRLE_obuf_to_output_FASTHints unRLE_obuf_to_output_FASTIR = true :=
  checkFnDecompiled_of_perBlock unRLE_obuf_to_output_FASTChunks unRLE_obuf_to_output_FASTTail unRLE_obuf_to_output_FASTBlockOffs unRLE_obuf_to_output_FAST_meta_ok
    (ListForall2.append (ListForall2.append (ListForall2.append (.cons unRLE_obuf_to_output_FAST_blk0_mach (.cons unRLE_obuf_to_output_FAST_blk1_mach (.cons unRLE_obuf_to_output_FAST_blk2_mach (.cons unRLE_obuf_to_output_FAST_blk3_mach (.cons unRLE_obuf_to_output_FAST_blk4_mach (.cons unRLE_obuf_to_output_FAST_blk5_mach (.cons unRLE_obuf_to_output_FAST_blk6_mach (.cons unRLE_obuf_to_output_FAST_blk7_mach .nil)))))))) (.cons unRLE_obuf_to_output_FAST_blk8_mach (.cons unRLE_obuf_to_output_FAST_blk9_mach (.cons unRLE_obuf_to_output_FAST_blk10_mach (.cons unRLE_obuf_to_output_FAST_blk11_mach (.cons unRLE_obuf_to_output_FAST_blk12_mach (.cons unRLE_obuf_to_output_FAST_blk13_mach (.cons unRLE_obuf_to_output_FAST_blk14_mach (.cons unRLE_obuf_to_output_FAST_blk15_mach (.cons unRLE_obuf_to_output_FAST_blk16_mach .nil)))))))))) (ListForall2.append (.cons unRLE_obuf_to_output_FAST_blk17_mach (.cons unRLE_obuf_to_output_FAST_blk18_mach (.cons unRLE_obuf_to_output_FAST_blk19_mach (.cons unRLE_obuf_to_output_FAST_blk20_mach (.cons unRLE_obuf_to_output_FAST_blk21_mach (.cons unRLE_obuf_to_output_FAST_blk22_mach (.cons unRLE_obuf_to_output_FAST_blk23_mach (.cons unRLE_obuf_to_output_FAST_blk24_mach (.cons unRLE_obuf_to_output_FAST_blk25_mach .nil))))))))) (.cons unRLE_obuf_to_output_FAST_blk26_mach (.cons unRLE_obuf_to_output_FAST_blk27_mach (.cons unRLE_obuf_to_output_FAST_blk28_mach (.cons unRLE_obuf_to_output_FAST_blk29_mach (.cons unRLE_obuf_to_output_FAST_blk30_mach (.cons unRLE_obuf_to_output_FAST_blk31_mach (.cons unRLE_obuf_to_output_FAST_blk32_mach (.cons unRLE_obuf_to_output_FAST_blk33_mach (.cons unRLE_obuf_to_output_FAST_blk34_mach .nil))))))))))) (ListForall2.append (ListForall2.append (.cons unRLE_obuf_to_output_FAST_blk35_mach (.cons unRLE_obuf_to_output_FAST_blk36_mach (.cons unRLE_obuf_to_output_FAST_blk37_mach (.cons unRLE_obuf_to_output_FAST_blk38_mach (.cons unRLE_obuf_to_output_FAST_blk39_mach (.cons unRLE_obuf_to_output_FAST_blk40_mach (.cons unRLE_obuf_to_output_FAST_blk41_mach (.cons unRLE_obuf_to_output_FAST_blk42_mach .nil)))))))) (.cons unRLE_obuf_to_output_FAST_blk43_mach (.cons unRLE_obuf_to_output_FAST_blk44_mach (.cons unRLE_obuf_to_output_FAST_blk45_mach (.cons unRLE_obuf_to_output_FAST_blk46_mach (.cons unRLE_obuf_to_output_FAST_blk47_mach (.cons unRLE_obuf_to_output_FAST_blk48_mach (.cons unRLE_obuf_to_output_FAST_blk49_mach (.cons unRLE_obuf_to_output_FAST_blk50_mach (.cons unRLE_obuf_to_output_FAST_blk51_mach .nil)))))))))) (ListForall2.append (.cons unRLE_obuf_to_output_FAST_blk52_mach (.cons unRLE_obuf_to_output_FAST_blk53_mach (.cons unRLE_obuf_to_output_FAST_blk54_mach (.cons unRLE_obuf_to_output_FAST_blk55_mach (.cons unRLE_obuf_to_output_FAST_blk56_mach (.cons unRLE_obuf_to_output_FAST_blk57_mach (.cons unRLE_obuf_to_output_FAST_blk58_mach (.cons unRLE_obuf_to_output_FAST_blk59_mach (.cons unRLE_obuf_to_output_FAST_blk60_mach .nil))))))))) (.cons unRLE_obuf_to_output_FAST_blk61_mach (.cons unRLE_obuf_to_output_FAST_blk62_mach (.cons unRLE_obuf_to_output_FAST_blk63_mach (.cons unRLE_obuf_to_output_FAST_blk64_mach (.cons unRLE_obuf_to_output_FAST_blk65_mach (.cons unRLE_obuf_to_output_FAST_blk66_mach (.cons unRLE_obuf_to_output_FAST_blk67_mach (.cons unRLE_obuf_to_output_FAST_blk68_mach (.cons unRLE_obuf_to_output_FAST_blk69_mach .nil))))))))))))
    (ListForall2.append_zipIdx 35 (ListForall2.append_zipIdx 17 (ListForall2.append_zipIdx 8 (.cons unRLE_obuf_to_output_FAST_blk0_lift (.cons unRLE_obuf_to_output_FAST_blk1_lift (.cons unRLE_obuf_to_output_FAST_blk2_lift (.cons unRLE_obuf_to_output_FAST_blk3_lift (.cons unRLE_obuf_to_output_FAST_blk4_lift (.cons unRLE_obuf_to_output_FAST_blk5_lift (.cons unRLE_obuf_to_output_FAST_blk6_lift (.cons unRLE_obuf_to_output_FAST_blk7_lift .nil)))))))) (.cons unRLE_obuf_to_output_FAST_blk8_lift (.cons unRLE_obuf_to_output_FAST_blk9_lift (.cons unRLE_obuf_to_output_FAST_blk10_lift (.cons unRLE_obuf_to_output_FAST_blk11_lift (.cons unRLE_obuf_to_output_FAST_blk12_lift (.cons unRLE_obuf_to_output_FAST_blk13_lift (.cons unRLE_obuf_to_output_FAST_blk14_lift (.cons unRLE_obuf_to_output_FAST_blk15_lift (.cons unRLE_obuf_to_output_FAST_blk16_lift .nil)))))))))) (ListForall2.append_zipIdx 26 (.cons unRLE_obuf_to_output_FAST_blk17_lift (.cons unRLE_obuf_to_output_FAST_blk18_lift (.cons unRLE_obuf_to_output_FAST_blk19_lift (.cons unRLE_obuf_to_output_FAST_blk20_lift (.cons unRLE_obuf_to_output_FAST_blk21_lift (.cons unRLE_obuf_to_output_FAST_blk22_lift (.cons unRLE_obuf_to_output_FAST_blk23_lift (.cons unRLE_obuf_to_output_FAST_blk24_lift (.cons unRLE_obuf_to_output_FAST_blk25_lift .nil))))))))) (.cons unRLE_obuf_to_output_FAST_blk26_lift (.cons unRLE_obuf_to_output_FAST_blk27_lift (.cons unRLE_obuf_to_output_FAST_blk28_lift (.cons unRLE_obuf_to_output_FAST_blk29_lift (.cons unRLE_obuf_to_output_FAST_blk30_lift (.cons unRLE_obuf_to_output_FAST_blk31_lift (.cons unRLE_obuf_to_output_FAST_blk32_lift (.cons unRLE_obuf_to_output_FAST_blk33_lift (.cons unRLE_obuf_to_output_FAST_blk34_lift .nil))))))))))) (ListForall2.append_zipIdx 52 (ListForall2.append_zipIdx 43 (.cons unRLE_obuf_to_output_FAST_blk35_lift (.cons unRLE_obuf_to_output_FAST_blk36_lift (.cons unRLE_obuf_to_output_FAST_blk37_lift (.cons unRLE_obuf_to_output_FAST_blk38_lift (.cons unRLE_obuf_to_output_FAST_blk39_lift (.cons unRLE_obuf_to_output_FAST_blk40_lift (.cons unRLE_obuf_to_output_FAST_blk41_lift (.cons unRLE_obuf_to_output_FAST_blk42_lift .nil)))))))) (.cons unRLE_obuf_to_output_FAST_blk43_lift (.cons unRLE_obuf_to_output_FAST_blk44_lift (.cons unRLE_obuf_to_output_FAST_blk45_lift (.cons unRLE_obuf_to_output_FAST_blk46_lift (.cons unRLE_obuf_to_output_FAST_blk47_lift (.cons unRLE_obuf_to_output_FAST_blk48_lift (.cons unRLE_obuf_to_output_FAST_blk49_lift (.cons unRLE_obuf_to_output_FAST_blk50_lift (.cons unRLE_obuf_to_output_FAST_blk51_lift .nil)))))))))) (ListForall2.append_zipIdx 61 (.cons unRLE_obuf_to_output_FAST_blk52_lift (.cons unRLE_obuf_to_output_FAST_blk53_lift (.cons unRLE_obuf_to_output_FAST_blk54_lift (.cons unRLE_obuf_to_output_FAST_blk55_lift (.cons unRLE_obuf_to_output_FAST_blk56_lift (.cons unRLE_obuf_to_output_FAST_blk57_lift (.cons unRLE_obuf_to_output_FAST_blk58_lift (.cons unRLE_obuf_to_output_FAST_blk59_lift (.cons unRLE_obuf_to_output_FAST_blk60_lift .nil))))))))) (.cons unRLE_obuf_to_output_FAST_blk61_lift (.cons unRLE_obuf_to_output_FAST_blk62_lift (.cons unRLE_obuf_to_output_FAST_blk63_lift (.cons unRLE_obuf_to_output_FAST_blk64_lift (.cons unRLE_obuf_to_output_FAST_blk65_lift (.cons unRLE_obuf_to_output_FAST_blk66_lift (.cons unRLE_obuf_to_output_FAST_blk67_lift (.cons unRLE_obuf_to_output_FAST_blk68_lift (.cons unRLE_obuf_to_output_FAST_blk69_lift .nil))))))))))))

theorem unRLE_obuf_to_output_FAST_all64 : unRLE_obuf_to_output_FASTHints.allBlockIn64 = true := by
  decide +kernel

theorem unRLE_obuf_to_output_FAST_relocs_eq : unRLE_obuf_to_output_FASTAtom.relocs = [{ offset := 0x24, kind := .adrpHi21, target := .sym "BZ2_rNums" false, addend := 0 }, { offset := 0x28, kind := .addLo12, target := .sym "BZ2_rNums" false, addend := 0 }, { offset := 0x34, kind := .adrpHi21, target := .sym "BZ2_crc32Table" false, addend := 0 }, { offset := 0x38, kind := .addLo12, target := .sym "BZ2_crc32Table" false, addend := 0 }, { offset := 0x318, kind := .adrpHi21, target := .sym "BZ2_crc32Table" false, addend := 0 }, { offset := 0x31c, kind := .addLo12, target := .sym "BZ2_crc32Table" false, addend := 0 }] := rfl

end Bzip2ProofLib.Decomp.unRLE_obuf_to_output_FAST
