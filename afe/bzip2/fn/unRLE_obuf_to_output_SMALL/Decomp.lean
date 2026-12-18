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
# Decompiled `LowIR` + Translation Certificate for `unRLE_obuf_to_output_SMALL` (`.text.unRLE_obuf_to_output_SMALL`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Bzip2ProofLib.Decomp.unRLE_obuf_to_output_SMALL

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift Bzip2ProofLib.Atoms.Bzlib

-- SymId 0: BZ2_indexIntoF (2 args -> 1 rets)
-- SymId 1: BZ2_crc32Table (0 args -> 0 rets)
-- SymId 2: BZ2_rNums (0 args -> 0 rets)

private def unRLE_obuf_to_output_SMALL_blkBytes_0 : List (BitVec 8) :=
  [0xff#8, 0xc3#8, 0x01#8, 0xd1#8, 0xf6#8, 0x57#8, 0x05#8, 0xa9#8, 0x15#8, 0x00#8, 0x40#8, 0xf9#8, 0x09#8, 0x50#8, 0x40#8, 0x39#8, 0xf4#8, 0x4f#8, 0x06#8, 0xa9#8, 0xf3#8, 0x03#8, 0x00#8, 0xaa#8, 0xa8#8, 0x22#8, 0x40#8, 0xb9#8, 0xfd#8, 0x7b#8, 0x01#8, 0xa9#8, 0xfd#8, 0x43#8, 0x00#8, 0x91#8, 0xfc#8, 0x6f#8, 0x02#8, 0xa9#8, 0xfa#8, 0x67#8, 0x03#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x04#8, 0xa9#8, 0x09#8, 0x1d#8, 0x00#8, 0x34#8]

@[expose] def unRLE_obuf_to_output_SMALL_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .addSubImm .W64 .SUB (.sp) (.sp) 112#12 false },
      { inst := .stp .W64 (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0x50#64) },
      { inst := .ldr .W64 .X64 false (.gpr 21#5) (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .ldr .W32 .B8 false (.gpr 9#5) (.Offset (.gpr 0#5) 0x14#64) },
      { inst := .stp .W64 (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x60#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 19#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 21#5) 0x20#64) },
      { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.Offset (.sp) 0x10#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 29#5) (.sp) 16#12 false },
      { inst := .stp .W64 (.gpr 28#5) (.gpr 27#5) (.Offset (.sp) 0x20#64) },
      { inst := .stp .W64 (.gpr 26#5) (.gpr 25#5) (.Offset (.sp) 0x30#64) },
      { inst := .stp .W64 (.gpr 24#5) (.gpr 23#5) (.Offset (.sp) 0x40#64) }
    ],
    term := some { inst := .cbz .W32 false (.gpr 9#5) 0x3a0#64 } }

private def unRLE_obuf_to_output_SMALL_blkBytes_1 : List (BitVec 8) :=
  [0xa8#8, 0x30#8, 0x00#8, 0x34#8]

@[expose] def unRLE_obuf_to_output_SMALL_blk_1 : FnMachBlock :=
  { startOff := 52,
    insts := [
    ],
    term := some { inst := .cbz .W32 false (.gpr 8#5) 0x614#64 } }

private def unRLE_obuf_to_output_SMALL_blkBytes_2 : List (BitVec 8) :=
  [0x68#8, 0x12#8, 0x40#8, 0xb9#8, 0x0c#8, 0x00#8, 0x00#8, 0x90#8, 0x8c#8, 0x01#8, 0x00#8, 0x91#8, 0x02#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def unRLE_obuf_to_output_SMALL_blk_2 : FnMachBlock :=
  { startOff := 56,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x10#64) },
      { inst := .nop, reloc := .adrpAdd 1 (.sym "BZ2_crc32Table" false) 0 (.gpr 12#5) }
    ],
    term := some { inst := .b 0x8#64 } }

private def unRLE_obuf_to_output_SMALL_blkBytes_3 : List (BitVec 8) :=
  [0x09#8, 0x30#8, 0x00#8, 0x34#8]

@[expose] def unRLE_obuf_to_output_SMALL_blk_3 : FnMachBlock :=
  { startOff := 72,
    insts := [
    ],
    term := some { inst := .cbz .W32 false (.gpr 9#5) 0x600#64 } }

private def unRLE_obuf_to_output_SMALL_blkBytes_4 : List (BitVec 8) :=
  [0x08#8, 0x19#8, 0x00#8, 0x35#8]

@[expose] def unRLE_obuf_to_output_SMALL_blk_4 : FnMachBlock :=
  { startOff := 76,
    insts := [
    ],
    term := some { inst := .cbz .W32 true (.gpr 8#5) 0x320#64 } }

private def unRLE_obuf_to_output_SMALL_blkBytes_5 : List (BitVec 8) :=
  [0x08#8, 0x4a#8, 0x9f#8, 0x52#8, 0x7c#8, 0x46#8, 0x44#8, 0xb9#8, 0x76#8, 0x6a#8, 0x68#8, 0xb8#8, 0xc8#8, 0x06#8, 0x00#8, 0x11#8, 0x9f#8, 0x03#8, 0x08#8, 0x6b#8, 0x20#8, 0x2f#8, 0x00#8, 0x54#8]

@[expose] def unRLE_obuf_to_output_SMALL_blk_5 : FnMachBlock :=
  { startOff := 80,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0xfa50#16 0 },
      { inst := .ldr .W32 .W32 false (.gpr 28#5) (.Offset (.gpr 19#5) 0x444#64) },
      { inst := .ldr .W32 .W32 false (.gpr 22#5) (.RegOffset (.gpr 19#5) (.gpr 8#5) .UXTX 0) },
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 22#5) 1#12 false },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 28#5) (.gpr 8#5) .LSL 0 }
    ],
    term := some { inst := .bCond .EQ 0x5e4#64 } }

private def unRLE_obuf_to_output_SMALL_blkBytes_6 : List (BitVec 8) :=
  [0x20#8, 0x00#8, 0x80#8, 0x52#8, 0x0c#8, 0x2f#8, 0x00#8, 0x54#8]

@[expose] def unRLE_obuf_to_output_SMALL_blk_6 : FnMachBlock :=
  { startOff := 104,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 0#5) 0x1#16 0 }
    ],
    term := some { inst := .bCond .GT 0x5e0#64 } }

private def unRLE_obuf_to_output_SMALL_blkBytes_7 : List (BitVec 8) :=
  [0x68#8, 0x2a#8, 0x40#8, 0xb9#8, 0x09#8, 0xd4#8, 0x90#8, 0x52#8, 0x60#8, 0x12#8, 0x00#8, 0xb9#8, 0x29#8, 0x00#8, 0xa0#8, 0x72#8, 0x1a#8, 0x7d#8, 0x09#8, 0x1b#8, 0x74#8, 0xde#8, 0x47#8, 0x29#8, 0x9f#8, 0x02#8, 0x1a#8, 0x6b#8, 0x77#8, 0x32#8, 0x00#8, 0x39#8, 0xe2#8, 0x2d#8, 0x00#8, 0x54#8]

@[expose] def unRLE_obuf_to_output_SMALL_blk_7 : FnMachBlock :=
  { startOff := 112,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x28#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x86a0#16 0 },
      { inst := .str .W32 (.gpr 0#5) (.Offset (.gpr 19#5) 0x10#64) },
      { inst := .moveWide .W32 .MOVK (.gpr 9#5) 0x1#16 16 },
      { inst := .dataProc3 .W32 .MADD (.gpr 26#5) (.gpr 8#5) (.gpr 9#5) (.xzr) },
      { inst := .ldp .W32 false (.gpr 20#5) (.gpr 23#5) (.Offset (.gpr 19#5) 0x3c#64) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 20#5) (.gpr 26#5) .LSL 0 },
      { inst := .str .B8 (.gpr 23#5) (.Offset (.gpr 19#5) 0xc#64) }
    ],
    term := some { inst := .bCond .CS 0x5bc#64 } }

private def unRLE_obuf_to_output_SMALL_blkBytes_8 : List (BitVec 8) :=
  [0x61#8, 0x22#8, 0x11#8, 0x91#8, 0xe0#8, 0x03#8, 0x14#8, 0x2a#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x6b#8, 0x32#8, 0x46#8, 0xf9#8, 0x88#8, 0xfe#8, 0x41#8, 0xd3#8, 0x6a#8, 0x2e#8, 0x46#8, 0xf9#8, 0x89#8, 0x02#8, 0x1e#8, 0x53#8, 0x68#8, 0x69#8, 0x68#8, 0x38#8, 0x5b#8, 0x79#8, 0x74#8, 0x78#8, 0x08#8, 0x25#8, 0xc9#8, 0x1a#8, 0xf4#8, 0x03#8, 0x1b#8, 0x2a#8, 0x14#8, 0x0d#8, 0x10#8, 0x33#8, 0x68#8, 0x1a#8, 0x40#8, 0xb9#8, 0x74#8, 0x3e#8, 0x00#8, 0xb9#8, 0x28#8, 0x01#8, 0x00#8, 0x35#8]

@[expose] def unRLE_obuf_to_output_SMALL_blk_8 : FnMachBlock :=
  { startOff := 148,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 1#5) (.gpr 19#5) 1096#12 false },
      { inst := .logicalShift .W32 .ORR (.gpr 0#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym "BZ2_indexIntoF" false) 2 1 },
      { inst := .ldr .W64 .X64 false (.gpr 11#5) (.Offset (.gpr 19#5) 0xc60#64) },
      { inst := .bitfield .W64 .UBFM (.gpr 8#5) (.gpr 20#5) 1 63 },
      { inst := .ldr .W64 .X64 false (.gpr 10#5) (.Offset (.gpr 19#5) 0xc58#64) },
      { inst := .bitfield .W32 .UBFM (.gpr 9#5) (.gpr 20#5) 30 0 },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.RegOffset (.gpr 11#5) (.gpr 8#5) .UXTX 0) },
      { inst := .ldr .W32 .H16 false (.gpr 27#5) (.RegOffset (.gpr 10#5) (.gpr 20#5) .UXTX 1) },
      { inst := .dataProc2 .W32 .LSRV (.gpr 8#5) (.gpr 8#5) (.gpr 9#5) },
      { inst := .logicalShift .W32 .ORR (.gpr 20#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .bitfield .W32 .BFM (.gpr 20#5) (.gpr 8#5) 16 3 },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x18#64) },
      { inst := .str .W32 (.gpr 20#5) (.Offset (.gpr 19#5) 0x3c#64) }
    ],
    term := some { inst := .cbz .W32 true (.gpr 8#5) 0x24#64 } }

private def unRLE_obuf_to_output_SMALL_blkBytes_9 : List (BitVec 8) :=
  [0x69#8, 0x1e#8, 0x80#8, 0xb9#8, 0x28#8, 0x05#8, 0x00#8, 0x11#8, 0x1f#8, 0x01#8, 0x08#8, 0x71#8, 0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x00#8, 0x91#8, 0x08#8, 0x79#8, 0x69#8, 0xb8#8, 0xe9#8, 0x07#8, 0x89#8, 0x1a#8, 0x69#8, 0x1e#8, 0x00#8, 0xb9#8]

@[expose] def unRLE_obuf_to_output_SMALL_blk_9 : FnMachBlock :=
  { startOff := 208,
    insts := [
      { inst := .ldr .W64 .W32 true (.gpr 9#5) (.Offset (.gpr 19#5) 0x1c#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 9#5) 1#12 false },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 512#12 false },
      { inst := .nop, reloc := .adrpAdd 2 (.sym "BZ2_rNums" false) 0 (.gpr 8#5) },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.RegOffset (.gpr 8#5) (.gpr 9#5) .UXTX 2) },
      { inst := .condSelect .W32 .CSINC (.gpr 9#5) (.xzr) (.gpr 9#5) .EQ },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 19#5) 0x1c#64) }
    ],
    term := none }

private def unRLE_obuf_to_output_SMALL_blkBytes_10 : List (BitVec 8) :=
  [0x19#8, 0x05#8, 0x00#8, 0x51#8, 0x98#8, 0x07#8, 0x00#8, 0x11#8, 0x9f#8, 0x03#8, 0x16#8, 0x6b#8, 0x79#8, 0x1a#8, 0x00#8, 0xb9#8, 0x78#8, 0x46#8, 0x04#8, 0xb9#8, 0xc0#8, 0x12#8, 0x00#8, 0x54#8]

@[expose] def unRLE_obuf_to_output_SMALL_blk_10 : FnMachBlock :=
  { startOff := 240,
    insts := [
      { inst := .addSubImm .W32 .SUB (.gpr 25#5) (.gpr 8#5) 1#12 false },
      { inst := .addSubImm .W32 .ADD (.gpr 24#5) (.gpr 28#5) 1#12 false },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 28#5) (.gpr 22#5) .LSL 0 },
      { inst := .str .W32 (.gpr 25#5) (.Offset (.gpr 19#5) 0x18#64) },
      { inst := .str .W32 (.gpr 24#5) (.Offset (.gpr 19#5) 0x444#64) }
    ],
    term := some { inst := .bCond .EQ 0x258#64 } }

private def unRLE_obuf_to_output_SMALL_blkBytes_11 : List (BitVec 8) :=
  [0x3f#8, 0x07#8, 0x00#8, 0x71#8, 0x09#8, 0x1c#8, 0x00#8, 0x12#8, 0xe8#8, 0x17#8, 0x9f#8, 0x1a#8, 0x28#8, 0x01#8, 0x08#8, 0x4a#8, 0x1f#8, 0x01#8, 0x17#8, 0x6b#8, 0xe1#8, 0x11#8, 0x00#8, 0x54#8]

@[expose] def unRLE_obuf_to_output_SMALL_blk_11 : FnMachBlock :=
  { startOff := 264,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 25#5) 1#12 false },
      { inst := .logicalImm .W32 .AND (.gpr 9#5) (.gpr 0#5) 0xff000000ff#64 },
      { inst := .condSelect .W32 .CSINC (.gpr 8#5) (.xzr) (.xzr) .NE },
      { inst := .logicalShift .W32 .EOR (.gpr 8#5) (.gpr 9#5) (.gpr 8#5) .LSL 0 },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 8#5) (.gpr 23#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0x23c#64 } }

private def unRLE_obuf_to_output_SMALL_blkBytes_12 : List (BitVec 8) :=
  [0x9f#8, 0x02#8, 0x1a#8, 0x6b#8, 0x48#8, 0x00#8, 0x80#8, 0x52#8, 0x68#8, 0x12#8, 0x00#8, 0xb9#8, 0x02#8, 0x2a#8, 0x00#8, 0x54#8]

@[expose] def unRLE_obuf_to_output_SMALL_blk_12 : FnMachBlock :=
  { startOff := 288,
    insts := [
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 20#5) (.gpr 26#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x2#16 0 },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 19#5) 0x10#64) }
    ],
    term := some { inst := .bCond .CS 0x540#64 } }

private def unRLE_obuf_to_output_SMALL_blkBytes_13 : List (BitVec 8) :=
  [0x61#8, 0x22#8, 0x11#8, 0x91#8, 0xe0#8, 0x03#8, 0x14#8, 0x2a#8, 0xeb#8, 0x2b#8, 0x00#8, 0xa9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe9#8, 0x2b#8, 0x40#8, 0xa9#8, 0x88#8, 0xfe#8, 0x41#8, 0xd3#8, 0x28#8, 0x69#8, 0x68#8, 0x38#8, 0x69#8, 0x03#8, 0x1e#8, 0x53#8, 0x5b#8, 0x59#8, 0x74#8, 0x78#8, 0x08#8, 0x25#8, 0xc9#8, 0x1a#8, 0xf4#8, 0x03#8, 0x1b#8, 0x2a#8, 0x14#8, 0x0d#8, 0x10#8, 0x33#8, 0x74#8, 0x3e#8, 0x00#8, 0xb9#8, 0x39#8, 0x01#8, 0x00#8, 0x35#8]

@[expose] def unRLE_obuf_to_output_SMALL_blk_13 : FnMachBlock :=
  { startOff := 304,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 1#5) (.gpr 19#5) 1096#12 false },
      { inst := .logicalShift .W32 .ORR (.gpr 0#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .stp .W64 (.gpr 11#5) (.gpr 10#5) (.Offset (.sp) 0x0#64) },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym "BZ2_indexIntoF" false) 2 1 },
      { inst := .ldp .W64 false (.gpr 9#5) (.gpr 10#5) (.Offset (.sp) 0x0#64) },
      { inst := .bitfield .W64 .UBFM (.gpr 8#5) (.gpr 20#5) 1 63 },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.RegOffset (.gpr 9#5) (.gpr 8#5) .UXTX 0) },
      { inst := .bitfield .W32 .UBFM (.gpr 9#5) (.gpr 27#5) 30 0 },
      { inst := .ldr .W32 .H16 false (.gpr 27#5) (.RegOffset (.gpr 10#5) (.gpr 20#5) .UXTW 1) },
      { inst := .dataProc2 .W32 .LSRV (.gpr 8#5) (.gpr 8#5) (.gpr 9#5) },
      { inst := .logicalShift .W32 .ORR (.gpr 20#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .bitfield .W32 .BFM (.gpr 20#5) (.gpr 8#5) 16 3 },
      { inst := .str .W32 (.gpr 20#5) (.Offset (.gpr 19#5) 0x3c#64) }
    ],
    term := some { inst := .cbz .W32 true (.gpr 25#5) 0x24#64 } }

private def unRLE_obuf_to_output_SMALL_blkBytes_14 : List (BitVec 8) :=
  [0x68#8, 0x1e#8, 0x80#8, 0xb9#8, 0x09#8, 0x05#8, 0x00#8, 0x11#8, 0x3f#8, 0x01#8, 0x08#8, 0x71#8, 0x09#8, 0x00#8, 0x00#8, 0x90#8, 0x29#8, 0x01#8, 0x00#8, 0x91#8, 0x39#8, 0x79#8, 0x68#8, 0xb8#8, 0xe8#8, 0x07#8, 0x88#8, 0x1a#8, 0x68#8, 0x1e#8, 0x00#8, 0xb9#8]

@[expose] def unRLE_obuf_to_output_SMALL_blk_14 : FnMachBlock :=
  { startOff := 360,
    insts := [
      { inst := .ldr .W64 .W32 true (.gpr 8#5) (.Offset (.gpr 19#5) 0x1c#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 9#5) (.gpr 8#5) 1#12 false },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 9#5) 512#12 false },
      { inst := .nop, reloc := .adrpAdd 2 (.sym "BZ2_rNums" false) 0 (.gpr 9#5) },
      { inst := .ldr .W32 .W32 false (.gpr 25#5) (.RegOffset (.gpr 9#5) (.gpr 8#5) .UXTX 2) },
      { inst := .condSelect .W32 .CSINC (.gpr 8#5) (.xzr) (.gpr 8#5) .EQ },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 19#5) 0x1c#64) }
    ],
    term := none }

private def unRLE_obuf_to_output_SMALL_blkBytes_15 : List (BitVec 8) :=
  [0x39#8, 0x07#8, 0x00#8, 0x51#8, 0x88#8, 0x0b#8, 0x00#8, 0x11#8, 0x1f#8, 0x03#8, 0x16#8, 0x6b#8, 0x79#8, 0x1a#8, 0x00#8, 0xb9#8, 0x68#8, 0x46#8, 0x04#8, 0xb9#8, 0x00#8, 0x0e#8, 0x00#8, 0x54#8]

@[expose] def unRLE_obuf_to_output_SMALL_blk_15 : FnMachBlock :=
  { startOff := 392,
    insts := [
      { inst := .addSubImm .W32 .SUB (.gpr 25#5) (.gpr 25#5) 1#12 false },
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 28#5) 2#12 false },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 24#5) (.gpr 22#5) .LSL 0 },
      { inst := .str .W32 (.gpr 25#5) (.Offset (.gpr 19#5) 0x18#64) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 19#5) 0x444#64) }
    ],
    term := some { inst := .bCond .EQ 0x1c0#64 } }

private def unRLE_obuf_to_output_SMALL_blkBytes_16 : List (BitVec 8) :=
  [0x3f#8, 0x07#8, 0x00#8, 0x71#8, 0x09#8, 0x1c#8, 0x00#8, 0x12#8, 0xe8#8, 0x17#8, 0x9f#8, 0x1a#8, 0x28#8, 0x01#8, 0x08#8, 0x4a#8, 0x1f#8, 0x01#8, 0x17#8, 0x6b#8, 0x21#8, 0x0d#8, 0x00#8, 0x54#8]

@[expose] def unRLE_obuf_to_output_SMALL_blk_16 : FnMachBlock :=
  { startOff := 416,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 25#5) 1#12 false },
      { inst := .logicalImm .W32 .AND (.gpr 9#5) (.gpr 0#5) 0xff000000ff#64 },
      { inst := .condSelect .W32 .CSINC (.gpr 8#5) (.xzr) (.xzr) .NE },
      { inst := .logicalShift .W32 .EOR (.gpr 8#5) (.gpr 9#5) (.gpr 8#5) .LSL 0 },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 8#5) (.gpr 23#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0x1a4#64 } }

private def unRLE_obuf_to_output_SMALL_blkBytes_17 : List (BitVec 8) :=
  [0x9f#8, 0x02#8, 0x1a#8, 0x6b#8, 0x68#8, 0x00#8, 0x80#8, 0x52#8, 0x68#8, 0x12#8, 0x00#8, 0xb9#8, 0x42#8, 0x25#8, 0x00#8, 0x54#8]

@[expose] def unRLE_obuf_to_output_SMALL_blk_17 : FnMachBlock :=
  { startOff := 440,
    insts := [
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 20#5) (.gpr 26#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x3#16 0 },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 19#5) 0x10#64) }
    ],
    term := some { inst := .bCond .CS 0x4a8#64 } }

private def unRLE_obuf_to_output_SMALL_blkBytes_18 : List (BitVec 8) :=
  [0x61#8, 0x22#8, 0x11#8, 0x91#8, 0xe0#8, 0x03#8, 0x14#8, 0x2a#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe9#8, 0x2b#8, 0x40#8, 0xa9#8, 0x88#8, 0xfe#8, 0x41#8, 0xd3#8, 0x28#8, 0x69#8, 0x68#8, 0x38#8, 0x69#8, 0x03#8, 0x1e#8, 0x53#8, 0x58#8, 0x59#8, 0x74#8, 0x78#8, 0x08#8, 0x25#8, 0xc9#8, 0x1a#8, 0xf4#8, 0x03#8, 0x18#8, 0x2a#8, 0x14#8, 0x0d#8, 0x10#8, 0x33#8, 0x74#8, 0x3e#8, 0x00#8, 0xb9#8, 0x39#8, 0x01#8, 0x00#8, 0x35#8]

@[expose] def unRLE_obuf_to_output_SMALL_blk_18 : FnMachBlock :=
  { startOff := 456,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 1#5) (.gpr 19#5) 1096#12 false },
      { inst := .logicalShift .W32 .ORR (.gpr 0#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym "BZ2_indexIntoF" false) 2 1 },
      { inst := .ldp .W64 false (.gpr 9#5) (.gpr 10#5) (.Offset (.sp) 0x0#64) },
      { inst := .bitfield .W64 .UBFM (.gpr 8#5) (.gpr 20#5) 1 63 },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.RegOffset (.gpr 9#5) (.gpr 8#5) .UXTX 0) },
      { inst := .bitfield .W32 .UBFM (.gpr 9#5) (.gpr 27#5) 30 0 },
      { inst := .ldr .W32 .H16 false (.gpr 24#5) (.RegOffset (.gpr 10#5) (.gpr 20#5) .UXTW 1) },
      { inst := .dataProc2 .W32 .LSRV (.gpr 8#5) (.gpr 8#5) (.gpr 9#5) },
      { inst := .logicalShift .W32 .ORR (.gpr 20#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .bitfield .W32 .BFM (.gpr 20#5) (.gpr 8#5) 16 3 },
      { inst := .str .W32 (.gpr 20#5) (.Offset (.gpr 19#5) 0x3c#64) }
    ],
    term := some { inst := .cbz .W32 true (.gpr 25#5) 0x24#64 } }

private def unRLE_obuf_to_output_SMALL_blkBytes_19 : List (BitVec 8) :=
  [0x68#8, 0x1e#8, 0x80#8, 0xb9#8, 0x09#8, 0x05#8, 0x00#8, 0x11#8, 0x3f#8, 0x01#8, 0x08#8, 0x71#8, 0x09#8, 0x00#8, 0x00#8, 0x90#8, 0x29#8, 0x01#8, 0x00#8, 0x91#8, 0x39#8, 0x79#8, 0x68#8, 0xb8#8, 0xe8#8, 0x07#8, 0x88#8, 0x1a#8, 0x68#8, 0x1e#8, 0x00#8, 0xb9#8]

@[expose] def unRLE_obuf_to_output_SMALL_blk_19 : FnMachBlock :=
  { startOff := 508,
    insts := [
      { inst := .ldr .W64 .W32 true (.gpr 8#5) (.Offset (.gpr 19#5) 0x1c#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 9#5) (.gpr 8#5) 1#12 false },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 9#5) 512#12 false },
      { inst := .nop, reloc := .adrpAdd 2 (.sym "BZ2_rNums" false) 0 (.gpr 9#5) },
      { inst := .ldr .W32 .W32 false (.gpr 25#5) (.RegOffset (.gpr 9#5) (.gpr 8#5) .UXTX 2) },
      { inst := .condSelect .W32 .CSINC (.gpr 8#5) (.xzr) (.gpr 8#5) .EQ },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 19#5) 0x1c#64) }
    ],
    term := none }

private def unRLE_obuf_to_output_SMALL_blkBytes_20 : List (BitVec 8) :=
  [0x89#8, 0x0b#8, 0x00#8, 0x11#8, 0x39#8, 0x07#8, 0x00#8, 0x51#8, 0x88#8, 0x0f#8, 0x00#8, 0x11#8, 0x3f#8, 0x01#8, 0x16#8, 0x6b#8, 0x79#8, 0x1a#8, 0x00#8, 0xb9#8, 0x68#8, 0x46#8, 0x04#8, 0xb9#8, 0x40#8, 0x09#8, 0x00#8, 0x54#8]

@[expose] def unRLE_obuf_to_output_SMALL_blk_20 : FnMachBlock :=
  { startOff := 540,
    insts := [
      { inst := .addSubImm .W32 .ADD (.gpr 9#5) (.gpr 28#5) 2#12 false },
      { inst := .addSubImm .W32 .SUB (.gpr 25#5) (.gpr 25#5) 1#12 false },
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 28#5) 3#12 false },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 9#5) (.gpr 22#5) .LSL 0 },
      { inst := .str .W32 (.gpr 25#5) (.Offset (.gpr 19#5) 0x18#64) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 19#5) 0x444#64) }
    ],
    term := some { inst := .bCond .EQ 0x128#64 } }

private def unRLE_obuf_to_output_SMALL_blkBytes_21 : List (BitVec 8) :=
  [0x3f#8, 0x07#8, 0x00#8, 0x71#8, 0x09#8, 0x1c#8, 0x00#8, 0x12#8, 0xe8#8, 0x17#8, 0x9f#8, 0x1a#8, 0x28#8, 0x01#8, 0x08#8, 0x4a#8, 0x1f#8, 0x01#8, 0x17#8, 0x6b#8, 0x61#8, 0x08#8, 0x00#8, 0x54#8]

@[expose] def unRLE_obuf_to_output_SMALL_blk_21 : FnMachBlock :=
  { startOff := 568,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 25#5) 1#12 false },
      { inst := .logicalImm .W32 .AND (.gpr 9#5) (.gpr 0#5) 0xff000000ff#64 },
      { inst := .condSelect .W32 .CSINC (.gpr 8#5) (.xzr) (.xzr) .NE },
      { inst := .logicalShift .W32 .EOR (.gpr 8#5) (.gpr 9#5) (.gpr 8#5) .LSL 0 },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 8#5) (.gpr 23#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0x10c#64 } }

private def unRLE_obuf_to_output_SMALL_blkBytes_22 : List (BitVec 8) :=
  [0x9f#8, 0x02#8, 0x1a#8, 0x6b#8, 0xc2#8, 0x20#8, 0x00#8, 0x54#8]

@[expose] def unRLE_obuf_to_output_SMALL_blk_22 : FnMachBlock :=
  { startOff := 592,
    insts := [
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 20#5) (.gpr 26#5) .LSL 0 }
    ],
    term := some { inst := .bCond .CS 0x418#64 } }

private def unRLE_obuf_to_output_SMALL_blkBytes_23 : List (BitVec 8) :=
  [0x61#8, 0x22#8, 0x11#8, 0x91#8, 0xe0#8, 0x03#8, 0x14#8, 0x2a#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xec#8, 0x2f#8, 0x40#8, 0xa9#8, 0x88#8, 0xfe#8, 0x41#8, 0xd3#8, 0x09#8, 0x03#8, 0x1e#8, 0x53#8, 0x88#8, 0x69#8, 0x68#8, 0x38#8, 0x76#8, 0x59#8, 0x74#8, 0x78#8, 0x08#8, 0x25#8, 0xc9#8, 0x1a#8, 0xf4#8, 0x03#8, 0x16#8, 0x2a#8, 0x14#8, 0x0d#8, 0x10#8, 0x33#8, 0x74#8, 0x3e#8, 0x00#8, 0xb9#8, 0x39#8, 0x01#8, 0x00#8, 0x35#8]

@[expose] def unRLE_obuf_to_output_SMALL_blk_23 : FnMachBlock :=
  { startOff := 600,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 1#5) (.gpr 19#5) 1096#12 false },
      { inst := .logicalShift .W32 .ORR (.gpr 0#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym "BZ2_indexIntoF" false) 2 1 },
      { inst := .ldp .W64 false (.gpr 12#5) (.gpr 11#5) (.Offset (.sp) 0x0#64) },
      { inst := .bitfield .W64 .UBFM (.gpr 8#5) (.gpr 20#5) 1 63 },
      { inst := .bitfield .W32 .UBFM (.gpr 9#5) (.gpr 24#5) 30 0 },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.RegOffset (.gpr 12#5) (.gpr 8#5) .UXTX 0) },
      { inst := .ldr .W32 .H16 false (.gpr 22#5) (.RegOffset (.gpr 11#5) (.gpr 20#5) .UXTW 1) },
      { inst := .dataProc2 .W32 .LSRV (.gpr 8#5) (.gpr 8#5) (.gpr 9#5) },
      { inst := .logicalShift .W32 .ORR (.gpr 20#5) (.xzr) (.gpr 22#5) .LSL 0 },
      { inst := .bitfield .W32 .BFM (.gpr 20#5) (.gpr 8#5) 16 3 },
      { inst := .str .W32 (.gpr 20#5) (.Offset (.gpr 19#5) 0x3c#64) }
    ],
    term := some { inst := .cbz .W32 true (.gpr 25#5) 0x24#64 } }

private def unRLE_obuf_to_output_SMALL_blkBytes_24 : List (BitVec 8) :=
  [0x68#8, 0x1e#8, 0x80#8, 0xb9#8, 0x09#8, 0x05#8, 0x00#8, 0x11#8, 0x3f#8, 0x01#8, 0x08#8, 0x71#8, 0x09#8, 0x00#8, 0x00#8, 0x90#8, 0x29#8, 0x01#8, 0x00#8, 0x91#8, 0x39#8, 0x79#8, 0x68#8, 0xb8#8, 0xe8#8, 0x07#8, 0x88#8, 0x1a#8, 0x68#8, 0x1e#8, 0x00#8, 0xb9#8]

@[expose] def unRLE_obuf_to_output_SMALL_blk_24 : FnMachBlock :=
  { startOff := 652,
    insts := [
      { inst := .ldr .W64 .W32 true (.gpr 8#5) (.Offset (.gpr 19#5) 0x1c#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 9#5) (.gpr 8#5) 1#12 false },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 9#5) 512#12 false },
      { inst := .nop, reloc := .adrpAdd 2 (.sym "BZ2_rNums" false) 0 (.gpr 9#5) },
      { inst := .ldr .W32 .W32 false (.gpr 25#5) (.RegOffset (.gpr 9#5) (.gpr 8#5) .UXTX 2) },
      { inst := .condSelect .W32 .CSINC (.gpr 8#5) (.xzr) (.gpr 8#5) .EQ },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 19#5) 0x1c#64) }
    ],
    term := none }

private def unRLE_obuf_to_output_SMALL_blkBytes_25 : List (BitVec 8) :=
  [0x37#8, 0x07#8, 0x00#8, 0x51#8, 0x09#8, 0x1c#8, 0x00#8, 0x12#8, 0x8a#8, 0x13#8, 0x00#8, 0x11#8, 0xff#8, 0x06#8, 0x00#8, 0x71#8, 0x77#8, 0x1a#8, 0x00#8, 0xb9#8, 0xe8#8, 0x17#8, 0x9f#8, 0x1a#8, 0x9f#8, 0x02#8, 0x1a#8, 0x6b#8, 0x6a#8, 0x46#8, 0x04#8, 0xb9#8, 0x28#8, 0x01#8, 0x08#8, 0x4a#8, 0x08#8, 0x11#8, 0x00#8, 0x11#8, 0x68#8, 0x12#8, 0x00#8, 0xb9#8, 0xa2#8, 0x1c#8, 0x00#8, 0x54#8]

@[expose] def unRLE_obuf_to_output_SMALL_blk_25 : FnMachBlock :=
  { startOff := 684,
    insts := [
      { inst := .addSubImm .W32 .SUB (.gpr 23#5) (.gpr 25#5) 1#12 false },
      { inst := .logicalImm .W32 .AND (.gpr 9#5) (.gpr 0#5) 0xff000000ff#64 },
      { inst := .addSubImm .W32 .ADD (.gpr 10#5) (.gpr 28#5) 4#12 false },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 23#5) 1#12 false },
      { inst := .str .W32 (.gpr 23#5) (.Offset (.gpr 19#5) 0x18#64) },
      { inst := .condSelect .W32 .CSINC (.gpr 8#5) (.xzr) (.xzr) .NE },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 20#5) (.gpr 26#5) .LSL 0 },
      { inst := .str .W32 (.gpr 10#5) (.Offset (.gpr 19#5) 0x444#64) },
      { inst := .logicalShift .W32 .EOR (.gpr 8#5) (.gpr 9#5) (.gpr 8#5) .LSL 0 },
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 8#5) 4#12 false },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 19#5) 0x10#64) }
    ],
    term := some { inst := .bCond .CS 0x394#64 } }

private def unRLE_obuf_to_output_SMALL_blkBytes_26 : List (BitVec 8) :=
  [0x61#8, 0x22#8, 0x11#8, 0x91#8, 0xe0#8, 0x03#8, 0x14#8, 0x2a#8, 0xf8#8, 0x03#8, 0x0b#8, 0xaa#8, 0xf9#8, 0x03#8, 0x0c#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x88#8, 0xfe#8, 0x41#8, 0xd3#8, 0x60#8, 0x42#8, 0x00#8, 0xb9#8, 0xc9#8, 0x02#8, 0x1e#8, 0x53#8, 0x0a#8, 0x5b#8, 0x74#8, 0x78#8, 0x28#8, 0x6b#8, 0x68#8, 0x38#8, 0x08#8, 0x25#8, 0xc9#8, 0x1a#8, 0x0a#8, 0x0d#8, 0x10#8, 0x33#8, 0x6a#8, 0x3e#8, 0x00#8, 0xb9#8, 0x37#8, 0x01#8, 0x00#8, 0x35#8]

@[expose] def unRLE_obuf_to_output_SMALL_blk_26 : FnMachBlock :=
  { startOff := 732,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 1#5) (.gpr 19#5) 1096#12 false },
      { inst := .logicalShift .W32 .ORR (.gpr 0#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 24#5) (.xzr) (.gpr 11#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 25#5) (.xzr) (.gpr 12#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym "BZ2_indexIntoF" false) 2 1 },
      { inst := .bitfield .W64 .UBFM (.gpr 8#5) (.gpr 20#5) 1 63 },
      { inst := .str .W32 (.gpr 0#5) (.Offset (.gpr 19#5) 0x40#64) },
      { inst := .bitfield .W32 .UBFM (.gpr 9#5) (.gpr 22#5) 30 0 },
      { inst := .ldr .W32 .H16 false (.gpr 10#5) (.RegOffset (.gpr 24#5) (.gpr 20#5) .UXTW 1) },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.RegOffset (.gpr 25#5) (.gpr 8#5) .UXTX 0) },
      { inst := .dataProc2 .W32 .LSRV (.gpr 8#5) (.gpr 8#5) (.gpr 9#5) },
      { inst := .bitfield .W32 .BFM (.gpr 10#5) (.gpr 8#5) 16 3 },
      { inst := .str .W32 (.gpr 10#5) (.Offset (.gpr 19#5) 0x3c#64) }
    ],
    term := some { inst := .cbz .W32 true (.gpr 23#5) 0x24#64 } }

private def unRLE_obuf_to_output_SMALL_blkBytes_27 : List (BitVec 8) :=
  [0x68#8, 0x1e#8, 0x80#8, 0xb9#8, 0x09#8, 0x05#8, 0x00#8, 0x11#8, 0x3f#8, 0x01#8, 0x08#8, 0x71#8, 0x09#8, 0x00#8, 0x00#8, 0x90#8, 0x29#8, 0x01#8, 0x00#8, 0x91#8, 0x37#8, 0x79#8, 0x68#8, 0xb8#8, 0xe8#8, 0x07#8, 0x88#8, 0x1a#8, 0x68#8, 0x1e#8, 0x00#8, 0xb9#8]

@[expose] def unRLE_obuf_to_output_SMALL_blk_27 : FnMachBlock :=
  { startOff := 788,
    insts := [
      { inst := .ldr .W64 .W32 true (.gpr 8#5) (.Offset (.gpr 19#5) 0x1c#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 9#5) (.gpr 8#5) 1#12 false },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 9#5) 512#12 false },
      { inst := .nop, reloc := .adrpAdd 2 (.sym "BZ2_rNums" false) 0 (.gpr 9#5) },
      { inst := .ldr .W32 .W32 false (.gpr 23#5) (.RegOffset (.gpr 9#5) (.gpr 8#5) .UXTX 2) },
      { inst := .condSelect .W32 .CSINC (.gpr 8#5) (.xzr) (.gpr 8#5) .EQ },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 19#5) 0x1c#64) }
    ],
    term := none }

private def unRLE_obuf_to_output_SMALL_blkBytes_28 : List (BitVec 8) :=
  [0xe8#8, 0x06#8, 0x00#8, 0x51#8, 0x1f#8, 0x05#8, 0x00#8, 0x71#8, 0x68#8, 0x1a#8, 0x00#8, 0xb9#8, 0xe9#8, 0x17#8, 0x9f#8, 0x1a#8, 0x08#8, 0x00#8, 0x09#8, 0x4a#8, 0x89#8, 0x17#8, 0x00#8, 0x11#8, 0x68#8, 0x42#8, 0x00#8, 0xb9#8, 0x69#8, 0x46#8, 0x04#8, 0xb9#8, 0x02#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def unRLE_obuf_to_output_SMALL_blk_28 : FnMachBlock :=
  { startOff := 820,
    insts := [
      { inst := .addSubImm .W32 .SUB (.gpr 8#5) (.gpr 23#5) 1#12 false },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 1#12 false },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 19#5) 0x18#64) },
      { inst := .condSelect .W32 .CSINC (.gpr 9#5) (.xzr) (.xzr) .NE },
      { inst := .logicalShift .W32 .EOR (.gpr 8#5) (.gpr 0#5) (.gpr 9#5) .LSL 0 },
      { inst := .addSubImm .W32 .ADD (.gpr 9#5) (.gpr 28#5) 5#12 false },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 19#5) 0x40#64) },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 19#5) 0x444#64) }
    ],
    term := some { inst := .b 0x8#64 } }

private def unRLE_obuf_to_output_SMALL_blkBytes_29 : List (BitVec 8) :=
  [0x68#8, 0x42#8, 0x00#8, 0xb9#8]

@[expose] def unRLE_obuf_to_output_SMALL_blk_29 : FnMachBlock :=
  { startOff := 856,
    insts := [
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 19#5) 0x40#64) }
    ],
    term := none }

private def unRLE_obuf_to_output_SMALL_blkBytes_30 : List (BitVec 8) :=
  [0xa8#8, 0x22#8, 0x40#8, 0xb9#8, 0x0c#8, 0x00#8, 0x00#8, 0x90#8, 0x8c#8, 0x01#8, 0x00#8, 0x91#8, 0x08#8, 0x17#8, 0x00#8, 0x34#8]

@[expose] def unRLE_obuf_to_output_SMALL_blk_30 : FnMachBlock :=
  { startOff := 860,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 21#5) 0x20#64) },
      { inst := .nop, reloc := .adrpAdd 1 (.sym "BZ2_crc32Table" false) 0 (.gpr 12#5) }
    ],
    term := some { inst := .cbz .W32 false (.gpr 8#5) 0x2e0#64 } }

private def unRLE_obuf_to_output_SMALL_blkBytes_31 : List (BitVec 8) :=
  [0x68#8, 0x32#8, 0x40#8, 0x39#8, 0xa9#8, 0x0e#8, 0x40#8, 0xf9#8, 0x28#8, 0x01#8, 0x00#8, 0x39#8, 0x69#8, 0x72#8, 0x4c#8, 0xb9#8, 0x75#8, 0x02#8, 0x40#8, 0xf9#8, 0x08#8, 0x61#8, 0x49#8, 0x4a#8, 0xaa#8, 0x0e#8, 0x40#8, 0xf9#8, 0xab#8, 0x26#8, 0x40#8, 0xb9#8, 0x88#8, 0x59#8, 0x68#8, 0xb8#8, 0x4a#8, 0x05#8, 0x00#8, 0x91#8, 0xaa#8, 0x0e#8, 0x00#8, 0xf9#8, 0xaa#8, 0x22#8, 0x40#8, 0xb9#8, 0x09#8, 0x21#8, 0x09#8, 0x4a#8, 0x68#8, 0x12#8, 0x40#8, 0xb9#8, 0x08#8, 0x05#8, 0x00#8, 0x51#8, 0x69#8, 0x72#8, 0x0c#8, 0xb9#8, 0x49#8, 0x05#8, 0x00#8, 0x51#8, 0x6a#8, 0x05#8, 0x00#8, 0x31#8, 0x68#8, 0x12#8, 0x00#8, 0xb9#8, 0xa9#8, 0x2a#8, 0x04#8, 0x29#8, 0x63#8, 0xe4#8, 0xff#8, 0x54#8]

@[expose] def unRLE_obuf_to_output_SMALL_blk_31 : FnMachBlock :=
  { startOff := 876,
    insts := [
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.Offset (.gpr 19#5) 0xc#64) },
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 21#5) 0x18#64) },
      { inst := .str .B8 (.gpr 8#5) (.Offset (.gpr 9#5) 0x0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.Offset (.gpr 19#5) 0xc70#64) },
      { inst := .ldr .W64 .X64 false (.gpr 21#5) (.Offset (.gpr 19#5) 0x0#64) },
      { inst := .logicalShift .W32 .EOR (.gpr 8#5) (.gpr 8#5) (.gpr 9#5) .LSR 24 },
      { inst := .ldr .W64 .X64 false (.gpr 10#5) (.Offset (.gpr 21#5) 0x18#64) },
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.gpr 21#5) 0x24#64) },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.RegOffset (.gpr 12#5) (.gpr 8#5) .UXTW 2) },
      { inst := .addSubImm .W64 .ADD (.gpr 10#5) (.gpr 10#5) 1#12 false },
      { inst := .str .X64 (.gpr 10#5) (.Offset (.gpr 21#5) 0x18#64) },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 21#5) 0x20#64) },
      { inst := .logicalShift .W32 .EOR (.gpr 9#5) (.gpr 8#5) (.gpr 9#5) .LSL 8 },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x10#64) },
      { inst := .addSubImm .W32 .SUB (.gpr 8#5) (.gpr 8#5) 1#12 false },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 19#5) 0xc70#64) },
      { inst := .addSubImm .W32 .SUB (.gpr 9#5) (.gpr 10#5) 1#12 false },
      { inst := .addSubImm .W32 .ADDS (.gpr 10#5) (.gpr 11#5) 1#12 false },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 19#5) 0x10#64) },
      { inst := .stp .W32 (.gpr 9#5) (.gpr 10#5) (.Offset (.gpr 21#5) 0x20#64) }
    ],
    term := some { inst := .bCond .CC 0xfffffffffffffc8c#64 } }

private def unRLE_obuf_to_output_SMALL_blkBytes_32 : List (BitVec 8) :=
  [0xaa#8, 0x2a#8, 0x40#8, 0xb9#8, 0x4a#8, 0x05#8, 0x00#8, 0x11#8, 0xaa#8, 0x2a#8, 0x00#8, 0xb9#8, 0x1f#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def unRLE_obuf_to_output_SMALL_blk_32 : FnMachBlock :=
  { startOff := 960,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 21#5) 0x28#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 10#5) (.gpr 10#5) 1#12 false },
      { inst := .str .W32 (.gpr 10#5) (.Offset (.gpr 21#5) 0x28#64) }
    ],
    term := some { inst := .b 0xfffffffffffffc7c#64 } }

private def unRLE_obuf_to_output_SMALL_blkBytes_33 : List (BitVec 8) :=
  [0xc8#8, 0x13#8, 0x00#8, 0x34#8]

@[expose] def unRLE_obuf_to_output_SMALL_blk_33 : FnMachBlock :=
  { startOff := 976,
    insts := [
    ],
    term := some { inst := .cbz .W32 false (.gpr 8#5) 0x278#64 } }

private def unRLE_obuf_to_output_SMALL_blkBytes_34 : List (BitVec 8) :=
  [0x68#8, 0x12#8, 0x40#8, 0xb9#8, 0x0c#8, 0x00#8, 0x00#8, 0x90#8, 0x8c#8, 0x01#8, 0x00#8, 0x91#8, 0x02#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def unRLE_obuf_to_output_SMALL_blk_34 : FnMachBlock :=
  { startOff := 980,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x10#64) },
      { inst := .nop, reloc := .adrpAdd 1 (.sym "BZ2_crc32Table" false) 0 (.gpr 12#5) }
    ],
    term := some { inst := .b 0x8#64 } }

private def unRLE_obuf_to_output_SMALL_blkBytes_35 : List (BitVec 8) :=
  [0x29#8, 0x13#8, 0x00#8, 0x34#8]

@[expose] def unRLE_obuf_to_output_SMALL_blk_35 : FnMachBlock :=
  { startOff := 996,
    insts := [
    ],
    term := some { inst := .cbz .W32 false (.gpr 9#5) 0x264#64 } }

private def unRLE_obuf_to_output_SMALL_blkBytes_36 : List (BitVec 8) :=
  [0xe8#8, 0x0f#8, 0x00#8, 0x35#8]

@[expose] def unRLE_obuf_to_output_SMALL_blk_36 : FnMachBlock :=
  { startOff := 1000,
    insts := [
    ],
    term := some { inst := .cbz .W32 true (.gpr 8#5) 0x1fc#64 } }

private def unRLE_obuf_to_output_SMALL_blkBytes_37 : List (BitVec 8) :=
  [0x08#8, 0x4a#8, 0x9f#8, 0x52#8, 0x7b#8, 0x46#8, 0x44#8, 0xb9#8, 0x76#8, 0x6a#8, 0x68#8, 0xb8#8, 0xc8#8, 0x06#8, 0x00#8, 0x11#8, 0x7f#8, 0x03#8, 0x08#8, 0x6b#8, 0x40#8, 0x12#8, 0x00#8, 0x54#8]

@[expose] def unRLE_obuf_to_output_SMALL_blk_37 : FnMachBlock :=
  { startOff := 1004,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0xfa50#16 0 },
      { inst := .ldr .W32 .W32 false (.gpr 27#5) (.Offset (.gpr 19#5) 0x444#64) },
      { inst := .ldr .W32 .W32 false (.gpr 22#5) (.RegOffset (.gpr 19#5) (.gpr 8#5) .UXTX 0) },
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 22#5) 1#12 false },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 27#5) (.gpr 8#5) .LSL 0 }
    ],
    term := some { inst := .bCond .EQ 0x248#64 } }

private def unRLE_obuf_to_output_SMALL_blkBytes_38 : List (BitVec 8) :=
  [0x20#8, 0x00#8, 0x80#8, 0x52#8, 0x2c#8, 0x12#8, 0x00#8, 0x54#8]

@[expose] def unRLE_obuf_to_output_SMALL_blk_38 : FnMachBlock :=
  { startOff := 1028,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 0#5) 0x1#16 0 }
    ],
    term := some { inst := .bCond .GT 0x244#64 } }

private def unRLE_obuf_to_output_SMALL_blkBytes_39 : List (BitVec 8) :=
  [0x68#8, 0x2a#8, 0x40#8, 0xb9#8, 0x09#8, 0xd4#8, 0x90#8, 0x52#8, 0x60#8, 0x12#8, 0x00#8, 0xb9#8, 0x29#8, 0x00#8, 0xa0#8, 0x72#8, 0x19#8, 0x7d#8, 0x09#8, 0x1b#8, 0x74#8, 0xde#8, 0x47#8, 0x29#8, 0x9f#8, 0x02#8, 0x19#8, 0x6b#8, 0x77#8, 0x32#8, 0x00#8, 0x39#8, 0x02#8, 0x11#8, 0x00#8, 0x54#8]

@[expose] def unRLE_obuf_to_output_SMALL_blk_39 : FnMachBlock :=
  { startOff := 1036,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x28#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x86a0#16 0 },
      { inst := .str .W32 (.gpr 0#5) (.Offset (.gpr 19#5) 0x10#64) },
      { inst := .moveWide .W32 .MOVK (.gpr 9#5) 0x1#16 16 },
      { inst := .dataProc3 .W32 .MADD (.gpr 25#5) (.gpr 8#5) (.gpr 9#5) (.xzr) },
      { inst := .ldp .W32 false (.gpr 20#5) (.gpr 23#5) (.Offset (.gpr 19#5) 0x3c#64) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 20#5) (.gpr 25#5) .LSL 0 },
      { inst := .str .B8 (.gpr 23#5) (.Offset (.gpr 19#5) 0xc#64) }
    ],
    term := some { inst := .bCond .CS 0x220#64 } }

private def unRLE_obuf_to_output_SMALL_blkBytes_40 : List (BitVec 8) :=
  [0x61#8, 0x22#8, 0x11#8, 0x91#8, 0xe0#8, 0x03#8, 0x14#8, 0x2a#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x6a#8, 0x32#8, 0x46#8, 0xf9#8, 0x88#8, 0xfe#8, 0x41#8, 0xd3#8, 0x78#8, 0x2e#8, 0x46#8, 0xf9#8, 0x89#8, 0x02#8, 0x1e#8, 0x53#8, 0x7a#8, 0x07#8, 0x00#8, 0x11#8, 0x7f#8, 0x03#8, 0x16#8, 0x6b#8, 0x48#8, 0x69#8, 0x68#8, 0x38#8, 0x1c#8, 0x7b#8, 0x74#8, 0x78#8, 0x7a#8, 0x46#8, 0x04#8, 0xb9#8, 0x08#8, 0x25#8, 0xc9#8, 0x1a#8, 0xf4#8, 0x03#8, 0x1c#8, 0x2a#8, 0x14#8, 0x0d#8, 0x10#8, 0x33#8, 0x74#8, 0x3e#8, 0x00#8, 0xb9#8, 0x20#8, 0x0b#8, 0x00#8, 0x54#8]

@[expose] def unRLE_obuf_to_output_SMALL_blk_40 : FnMachBlock :=
  { startOff := 1072,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 1#5) (.gpr 19#5) 1096#12 false },
      { inst := .logicalShift .W32 .ORR (.gpr 0#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym "BZ2_indexIntoF" false) 2 1 },
      { inst := .ldr .W64 .X64 false (.gpr 10#5) (.Offset (.gpr 19#5) 0xc60#64) },
      { inst := .bitfield .W64 .UBFM (.gpr 8#5) (.gpr 20#5) 1 63 },
      { inst := .ldr .W64 .X64 false (.gpr 24#5) (.Offset (.gpr 19#5) 0xc58#64) },
      { inst := .bitfield .W32 .UBFM (.gpr 9#5) (.gpr 20#5) 30 0 },
      { inst := .addSubImm .W32 .ADD (.gpr 26#5) (.gpr 27#5) 1#12 false },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 27#5) (.gpr 22#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.RegOffset (.gpr 10#5) (.gpr 8#5) .UXTX 0) },
      { inst := .ldr .W32 .H16 false (.gpr 28#5) (.RegOffset (.gpr 24#5) (.gpr 20#5) .UXTX 1) },
      { inst := .str .W32 (.gpr 26#5) (.Offset (.gpr 19#5) 0x444#64) },
      { inst := .dataProc2 .W32 .LSRV (.gpr 8#5) (.gpr 8#5) (.gpr 9#5) },
      { inst := .logicalShift .W32 .ORR (.gpr 20#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .bitfield .W32 .BFM (.gpr 20#5) (.gpr 8#5) 16 3 },
      { inst := .str .W32 (.gpr 20#5) (.Offset (.gpr 19#5) 0x3c#64) }
    ],
    term := some { inst := .bCond .EQ 0x164#64 } }

private def unRLE_obuf_to_output_SMALL_blkBytes_41 : List (BitVec 8) :=
  [0x08#8, 0x1c#8, 0x00#8, 0x12#8, 0x1f#8, 0x01#8, 0x17#8, 0x6b#8, 0xa1#8, 0x0a#8, 0x00#8, 0x54#8]

@[expose] def unRLE_obuf_to_output_SMALL_blk_41 : FnMachBlock :=
  { startOff := 1140,
    insts := [
      { inst := .logicalImm .W32 .AND (.gpr 8#5) (.gpr 0#5) 0xff000000ff#64 },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 8#5) (.gpr 23#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0x154#64 } }

private def unRLE_obuf_to_output_SMALL_blkBytes_42 : List (BitVec 8) :=
  [0x9f#8, 0x02#8, 0x19#8, 0x6b#8, 0x48#8, 0x00#8, 0x80#8, 0x52#8, 0x68#8, 0x12#8, 0x00#8, 0xb9#8, 0x02#8, 0x0f#8, 0x00#8, 0x54#8]

@[expose] def unRLE_obuf_to_output_SMALL_blk_42 : FnMachBlock :=
  { startOff := 1152,
    insts := [
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 20#5) (.gpr 25#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x2#16 0 },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 19#5) 0x10#64) }
    ],
    term := some { inst := .bCond .CS 0x1e0#64 } }

private def unRLE_obuf_to_output_SMALL_blkBytes_43 : List (BitVec 8) :=
  [0x61#8, 0x22#8, 0x11#8, 0x91#8, 0xe0#8, 0x03#8, 0x14#8, 0x2a#8, 0xea#8, 0x07#8, 0x00#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x88#8, 0xfe#8, 0x41#8, 0xd3#8, 0xea#8, 0x07#8, 0x40#8, 0xf9#8, 0x89#8, 0x03#8, 0x1e#8, 0x53#8, 0x1c#8, 0x5b#8, 0x74#8, 0x78#8, 0x5f#8, 0x03#8, 0x16#8, 0x6b#8, 0x48#8, 0x69#8, 0x68#8, 0x38#8, 0xf4#8, 0x03#8, 0x1c#8, 0x2a#8, 0x08#8, 0x25#8, 0xc9#8, 0x1a#8, 0x14#8, 0x0d#8, 0x10#8, 0x33#8, 0x68#8, 0x0b#8, 0x00#8, 0x11#8, 0x68#8, 0x46#8, 0x04#8, 0xb9#8, 0x74#8, 0x3e#8, 0x00#8, 0xb9#8, 0x20#8, 0x08#8, 0x00#8, 0x54#8]

@[expose] def unRLE_obuf_to_output_SMALL_blk_43 : FnMachBlock :=
  { startOff := 1168,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 1#5) (.gpr 19#5) 1096#12 false },
      { inst := .logicalShift .W32 .ORR (.gpr 0#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .str .X64 (.gpr 10#5) (.Offset (.sp) 0x8#64) },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym "BZ2_indexIntoF" false) 2 1 },
      { inst := .bitfield .W64 .UBFM (.gpr 8#5) (.gpr 20#5) 1 63 },
      { inst := .ldr .W64 .X64 false (.gpr 10#5) (.Offset (.sp) 0x8#64) },
      { inst := .bitfield .W32 .UBFM (.gpr 9#5) (.gpr 28#5) 30 0 },
      { inst := .ldr .W32 .H16 false (.gpr 28#5) (.RegOffset (.gpr 24#5) (.gpr 20#5) .UXTW 1) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 26#5) (.gpr 22#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.RegOffset (.gpr 10#5) (.gpr 8#5) .UXTX 0) },
      { inst := .logicalShift .W32 .ORR (.gpr 20#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .dataProc2 .W32 .LSRV (.gpr 8#5) (.gpr 8#5) (.gpr 9#5) },
      { inst := .bitfield .W32 .BFM (.gpr 20#5) (.gpr 8#5) 16 3 },
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 27#5) 2#12 false },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 19#5) 0x444#64) },
      { inst := .str .W32 (.gpr 20#5) (.Offset (.gpr 19#5) 0x3c#64) }
    ],
    term := some { inst := .bCond .EQ 0x104#64 } }

private def unRLE_obuf_to_output_SMALL_blkBytes_44 : List (BitVec 8) :=
  [0x08#8, 0x1c#8, 0x00#8, 0x12#8, 0x1f#8, 0x01#8, 0x17#8, 0x6b#8, 0xa1#8, 0x07#8, 0x00#8, 0x54#8]

@[expose] def unRLE_obuf_to_output_SMALL_blk_44 : FnMachBlock :=
  { startOff := 1236,
    insts := [
      { inst := .logicalImm .W32 .AND (.gpr 8#5) (.gpr 0#5) 0xff000000ff#64 },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 8#5) (.gpr 23#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0xf4#64 } }

private def unRLE_obuf_to_output_SMALL_blkBytes_45 : List (BitVec 8) :=
  [0x9f#8, 0x02#8, 0x19#8, 0x6b#8, 0x68#8, 0x00#8, 0x80#8, 0x52#8, 0x68#8, 0x12#8, 0x00#8, 0xb9#8, 0x02#8, 0x0c#8, 0x00#8, 0x54#8]

@[expose] def unRLE_obuf_to_output_SMALL_blk_45 : FnMachBlock :=
  { startOff := 1248,
    insts := [
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 20#5) (.gpr 25#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x3#16 0 },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 19#5) 0x10#64) }
    ],
    term := some { inst := .bCond .CS 0x180#64 } }

private def unRLE_obuf_to_output_SMALL_blkBytes_46 : List (BitVec 8) :=
  [0x61#8, 0x22#8, 0x11#8, 0x91#8, 0xe0#8, 0x03#8, 0x14#8, 0x2a#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x88#8, 0xfe#8, 0x41#8, 0xd3#8, 0xea#8, 0x07#8, 0x40#8, 0xf9#8, 0x89#8, 0x03#8, 0x1e#8, 0x53#8, 0x1a#8, 0x5b#8, 0x74#8, 0x78#8, 0x48#8, 0x69#8, 0x68#8, 0x38#8, 0xf4#8, 0x03#8, 0x1a#8, 0x2a#8, 0x08#8, 0x25#8, 0xc9#8, 0x1a#8, 0x69#8, 0x0b#8, 0x00#8, 0x11#8, 0x3f#8, 0x01#8, 0x16#8, 0x6b#8, 0x14#8, 0x0d#8, 0x10#8, 0x33#8, 0x68#8, 0x0f#8, 0x00#8, 0x11#8, 0x68#8, 0x46#8, 0x04#8, 0xb9#8, 0x74#8, 0x3e#8, 0x00#8, 0xb9#8, 0x20#8, 0x05#8, 0x00#8, 0x54#8]

@[expose] def unRLE_obuf_to_output_SMALL_blk_46 : FnMachBlock :=
  { startOff := 1264,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 1#5) (.gpr 19#5) 1096#12 false },
      { inst := .logicalShift .W32 .ORR (.gpr 0#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym "BZ2_indexIntoF" false) 2 1 },
      { inst := .bitfield .W64 .UBFM (.gpr 8#5) (.gpr 20#5) 1 63 },
      { inst := .ldr .W64 .X64 false (.gpr 10#5) (.Offset (.sp) 0x8#64) },
      { inst := .bitfield .W32 .UBFM (.gpr 9#5) (.gpr 28#5) 30 0 },
      { inst := .ldr .W32 .H16 false (.gpr 26#5) (.RegOffset (.gpr 24#5) (.gpr 20#5) .UXTW 1) },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.RegOffset (.gpr 10#5) (.gpr 8#5) .UXTX 0) },
      { inst := .logicalShift .W32 .ORR (.gpr 20#5) (.xzr) (.gpr 26#5) .LSL 0 },
      { inst := .dataProc2 .W32 .LSRV (.gpr 8#5) (.gpr 8#5) (.gpr 9#5) },
      { inst := .addSubImm .W32 .ADD (.gpr 9#5) (.gpr 27#5) 2#12 false },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 9#5) (.gpr 22#5) .LSL 0 },
      { inst := .bitfield .W32 .BFM (.gpr 20#5) (.gpr 8#5) 16 3 },
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 27#5) 3#12 false },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 19#5) 0x444#64) },
      { inst := .str .W32 (.gpr 20#5) (.Offset (.gpr 19#5) 0x3c#64) }
    ],
    term := some { inst := .bCond .EQ 0xa4#64 } }

private def unRLE_obuf_to_output_SMALL_blkBytes_47 : List (BitVec 8) :=
  [0x08#8, 0x1c#8, 0x00#8, 0x12#8, 0x1f#8, 0x01#8, 0x17#8, 0x6b#8, 0xa1#8, 0x04#8, 0x00#8, 0x54#8]

@[expose] def unRLE_obuf_to_output_SMALL_blk_47 : FnMachBlock :=
  { startOff := 1332,
    insts := [
      { inst := .logicalImm .W32 .AND (.gpr 8#5) (.gpr 0#5) 0xff000000ff#64 },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 8#5) (.gpr 23#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0x94#64 } }

private def unRLE_obuf_to_output_SMALL_blkBytes_48 : List (BitVec 8) :=
  [0x9f#8, 0x02#8, 0x19#8, 0x6b#8, 0x42#8, 0x09#8, 0x00#8, 0x54#8]

@[expose] def unRLE_obuf_to_output_SMALL_blk_48 : FnMachBlock :=
  { startOff := 1344,
    insts := [
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 20#5) (.gpr 25#5) .LSL 0 }
    ],
    term := some { inst := .bCond .CS 0x128#64 } }

private def unRLE_obuf_to_output_SMALL_blkBytes_49 : List (BitVec 8) :=
  [0x61#8, 0x22#8, 0x11#8, 0x91#8, 0xe0#8, 0x03#8, 0x14#8, 0x2a#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xea#8, 0x07#8, 0x40#8, 0xf9#8, 0x88#8, 0xfe#8, 0x41#8, 0xd3#8, 0x49#8, 0x03#8, 0x1e#8, 0x53#8, 0x16#8, 0x5b#8, 0x74#8, 0x78#8, 0x48#8, 0x69#8, 0x68#8, 0x38#8, 0xf4#8, 0x03#8, 0x16#8, 0x2a#8, 0x08#8, 0x25#8, 0xc9#8, 0x1a#8, 0x09#8, 0x1c#8, 0x00#8, 0x12#8, 0x14#8, 0x0d#8, 0x10#8, 0x33#8, 0x68#8, 0x13#8, 0x00#8, 0x11#8, 0x68#8, 0x46#8, 0x04#8, 0xb9#8, 0x28#8, 0x11#8, 0x00#8, 0x11#8, 0x9f#8, 0x02#8, 0x19#8, 0x6b#8, 0x74#8, 0x3e#8, 0x00#8, 0xb9#8, 0x68#8, 0x12#8, 0x00#8, 0xb9#8, 0xe2#8, 0x06#8, 0x00#8, 0x54#8]

@[expose] def unRLE_obuf_to_output_SMALL_blk_49 : FnMachBlock :=
  { startOff := 1352,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 1#5) (.gpr 19#5) 1096#12 false },
      { inst := .logicalShift .W32 .ORR (.gpr 0#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym "BZ2_indexIntoF" false) 2 1 },
      { inst := .ldr .W64 .X64 false (.gpr 10#5) (.Offset (.sp) 0x8#64) },
      { inst := .bitfield .W64 .UBFM (.gpr 8#5) (.gpr 20#5) 1 63 },
      { inst := .bitfield .W32 .UBFM (.gpr 9#5) (.gpr 26#5) 30 0 },
      { inst := .ldr .W32 .H16 false (.gpr 22#5) (.RegOffset (.gpr 24#5) (.gpr 20#5) .UXTW 1) },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.RegOffset (.gpr 10#5) (.gpr 8#5) .UXTX 0) },
      { inst := .logicalShift .W32 .ORR (.gpr 20#5) (.xzr) (.gpr 22#5) .LSL 0 },
      { inst := .dataProc2 .W32 .LSRV (.gpr 8#5) (.gpr 8#5) (.gpr 9#5) },
      { inst := .logicalImm .W32 .AND (.gpr 9#5) (.gpr 0#5) 0xff000000ff#64 },
      { inst := .bitfield .W32 .BFM (.gpr 20#5) (.gpr 8#5) 16 3 },
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 27#5) 4#12 false },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 19#5) 0x444#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 9#5) 4#12 false },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 20#5) (.gpr 25#5) .LSL 0 },
      { inst := .str .W32 (.gpr 20#5) (.Offset (.gpr 19#5) 0x3c#64) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 19#5) 0x10#64) }
    ],
    term := some { inst := .bCond .CS 0xdc#64 } }

private def unRLE_obuf_to_output_SMALL_blkBytes_50 : List (BitVec 8) :=
  [0x61#8, 0x22#8, 0x11#8, 0x91#8, 0xe0#8, 0x03#8, 0x14#8, 0x2a#8, 0xf7#8, 0x03#8, 0x0a#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x88#8, 0xfe#8, 0x41#8, 0xd3#8, 0x60#8, 0x42#8, 0x00#8, 0xb9#8, 0xc9#8, 0x02#8, 0x1e#8, 0x53#8, 0x0a#8, 0x5b#8, 0x74#8, 0x78#8, 0xe8#8, 0x6a#8, 0x68#8, 0x38#8, 0x08#8, 0x25#8, 0xc9#8, 0x1a#8, 0x0a#8, 0x0d#8, 0x10#8, 0x33#8, 0x68#8, 0x17#8, 0x00#8, 0x11#8, 0x68#8, 0x46#8, 0x04#8, 0xb9#8, 0x6a#8, 0x3e#8, 0x00#8, 0xb9#8, 0x02#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def unRLE_obuf_to_output_SMALL_blk_50 : FnMachBlock :=
  { startOff := 1428,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 1#5) (.gpr 19#5) 1096#12 false },
      { inst := .logicalShift .W32 .ORR (.gpr 0#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 23#5) (.xzr) (.gpr 10#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym "BZ2_indexIntoF" false) 2 1 },
      { inst := .bitfield .W64 .UBFM (.gpr 8#5) (.gpr 20#5) 1 63 },
      { inst := .str .W32 (.gpr 0#5) (.Offset (.gpr 19#5) 0x40#64) },
      { inst := .bitfield .W32 .UBFM (.gpr 9#5) (.gpr 22#5) 30 0 },
      { inst := .ldr .W32 .H16 false (.gpr 10#5) (.RegOffset (.gpr 24#5) (.gpr 20#5) .UXTW 1) },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.RegOffset (.gpr 23#5) (.gpr 8#5) .UXTX 0) },
      { inst := .dataProc2 .W32 .LSRV (.gpr 8#5) (.gpr 8#5) (.gpr 9#5) },
      { inst := .bitfield .W32 .BFM (.gpr 10#5) (.gpr 8#5) 16 3 },
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 27#5) 5#12 false },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 19#5) 0x444#64) },
      { inst := .str .W32 (.gpr 10#5) (.Offset (.gpr 19#5) 0x3c#64) }
    ],
    term := some { inst := .b 0x8#64 } }

private def unRLE_obuf_to_output_SMALL_blkBytes_51 : List (BitVec 8) :=
  [0x68#8, 0x42#8, 0x00#8, 0xb9#8]

@[expose] def unRLE_obuf_to_output_SMALL_blk_51 : FnMachBlock :=
  { startOff := 1488,
    insts := [
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 19#5) 0x40#64) }
    ],
    term := none }

private def unRLE_obuf_to_output_SMALL_blkBytes_52 : List (BitVec 8) :=
  [0xa8#8, 0x22#8, 0x40#8, 0xb9#8, 0x0c#8, 0x00#8, 0x00#8, 0x90#8, 0x8c#8, 0x01#8, 0x00#8, 0x91#8, 0x48#8, 0x03#8, 0x00#8, 0x34#8]

@[expose] def unRLE_obuf_to_output_SMALL_blk_52 : FnMachBlock :=
  { startOff := 1492,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 21#5) 0x20#64) },
      { inst := .nop, reloc := .adrpAdd 1 (.sym "BZ2_crc32Table" false) 0 (.gpr 12#5) }
    ],
    term := some { inst := .cbz .W32 false (.gpr 8#5) 0x68#64 } }

private def unRLE_obuf_to_output_SMALL_blkBytes_53 : List (BitVec 8) :=
  [0x68#8, 0x32#8, 0x40#8, 0x39#8, 0xa9#8, 0x0e#8, 0x40#8, 0xf9#8, 0x28#8, 0x01#8, 0x00#8, 0x39#8, 0x69#8, 0x72#8, 0x4c#8, 0xb9#8, 0x75#8, 0x02#8, 0x40#8, 0xf9#8, 0x08#8, 0x61#8, 0x49#8, 0x4a#8, 0xaa#8, 0x0e#8, 0x40#8, 0xf9#8, 0xab#8, 0x26#8, 0x40#8, 0xb9#8, 0x88#8, 0x59#8, 0x68#8, 0xb8#8, 0x4a#8, 0x05#8, 0x00#8, 0x91#8, 0xaa#8, 0x0e#8, 0x00#8, 0xf9#8, 0xaa#8, 0x22#8, 0x40#8, 0xb9#8, 0x09#8, 0x21#8, 0x09#8, 0x4a#8, 0x68#8, 0x12#8, 0x40#8, 0xb9#8, 0x08#8, 0x05#8, 0x00#8, 0x51#8, 0x69#8, 0x72#8, 0x0c#8, 0xb9#8, 0x49#8, 0x05#8, 0x00#8, 0x51#8, 0x6a#8, 0x05#8, 0x00#8, 0x31#8, 0x68#8, 0x12#8, 0x00#8, 0xb9#8, 0xa9#8, 0x2a#8, 0x04#8, 0x29#8, 0x83#8, 0xed#8, 0xff#8, 0x54#8]

@[expose] def unRLE_obuf_to_output_SMALL_blk_53 : FnMachBlock :=
  { startOff := 1508,
    insts := [
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.Offset (.gpr 19#5) 0xc#64) },
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 21#5) 0x18#64) },
      { inst := .str .B8 (.gpr 8#5) (.Offset (.gpr 9#5) 0x0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.Offset (.gpr 19#5) 0xc70#64) },
      { inst := .ldr .W64 .X64 false (.gpr 21#5) (.Offset (.gpr 19#5) 0x0#64) },
      { inst := .logicalShift .W32 .EOR (.gpr 8#5) (.gpr 8#5) (.gpr 9#5) .LSR 24 },
      { inst := .ldr .W64 .X64 false (.gpr 10#5) (.Offset (.gpr 21#5) 0x18#64) },
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.gpr 21#5) 0x24#64) },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.RegOffset (.gpr 12#5) (.gpr 8#5) .UXTW 2) },
      { inst := .addSubImm .W64 .ADD (.gpr 10#5) (.gpr 10#5) 1#12 false },
      { inst := .str .X64 (.gpr 10#5) (.Offset (.gpr 21#5) 0x18#64) },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 21#5) 0x20#64) },
      { inst := .logicalShift .W32 .EOR (.gpr 9#5) (.gpr 8#5) (.gpr 9#5) .LSL 8 },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x10#64) },
      { inst := .addSubImm .W32 .SUB (.gpr 8#5) (.gpr 8#5) 1#12 false },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 19#5) 0xc70#64) },
      { inst := .addSubImm .W32 .SUB (.gpr 9#5) (.gpr 10#5) 1#12 false },
      { inst := .addSubImm .W32 .ADDS (.gpr 10#5) (.gpr 11#5) 1#12 false },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 19#5) 0x10#64) },
      { inst := .stp .W32 (.gpr 9#5) (.gpr 10#5) (.Offset (.gpr 21#5) 0x20#64) }
    ],
    term := some { inst := .bCond .CC 0xfffffffffffffdb0#64 } }

private def unRLE_obuf_to_output_SMALL_blkBytes_54 : List (BitVec 8) :=
  [0xaa#8, 0x2a#8, 0x40#8, 0xb9#8, 0x4a#8, 0x05#8, 0x00#8, 0x11#8, 0xaa#8, 0x2a#8, 0x00#8, 0xb9#8, 0x68#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def unRLE_obuf_to_output_SMALL_blk_54 : FnMachBlock :=
  { startOff := 1592,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 21#5) 0x28#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 10#5) (.gpr 10#5) 1#12 false },
      { inst := .str .W32 (.gpr 10#5) (.Offset (.gpr 21#5) 0x28#64) }
    ],
    term := some { inst := .b 0xfffffffffffffda0#64 } }

private def unRLE_obuf_to_output_SMALL_blkBytes_55 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x1f#8, 0x2a#8]

@[expose] def unRLE_obuf_to_output_SMALL_blk_55 : FnMachBlock :=
  { startOff := 1608,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 0#5) (.xzr) (.xzr) .LSL 0 }
    ],
    term := none }

private def unRLE_obuf_to_output_SMALL_blkBytes_56 : List (BitVec 8) :=
  [0xf4#8, 0x4f#8, 0x46#8, 0xa9#8, 0xf6#8, 0x57#8, 0x45#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x44#8, 0xa9#8, 0xfa#8, 0x67#8, 0x43#8, 0xa9#8, 0xfc#8, 0x6f#8, 0x42#8, 0xa9#8, 0xfd#8, 0x7b#8, 0x41#8, 0xa9#8, 0xff#8, 0xc3#8, 0x01#8, 0x91#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def unRLE_obuf_to_output_SMALL_blk_56 : FnMachBlock :=
  { startOff := 1612,
    insts := [
      { inst := .ldp .W64 false (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x60#64) },
      { inst := .ldp .W64 false (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0x50#64) },
      { inst := .ldp .W64 false (.gpr 24#5) (.gpr 23#5) (.Offset (.sp) 0x40#64) },
      { inst := .ldp .W64 false (.gpr 26#5) (.gpr 25#5) (.Offset (.sp) 0x30#64) },
      { inst := .ldp .W64 false (.gpr 28#5) (.gpr 27#5) (.Offset (.sp) 0x20#64) },
      { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.Offset (.sp) 0x10#64) },
      { inst := .addSubImm .W64 .ADD (.sp) (.sp) 112#12 false }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

private def unRLE_obuf_to_output_SMALL_blkBytes_57 : List (BitVec 8) :=
  [0x20#8, 0x00#8, 0x80#8, 0x52#8, 0xf7#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def unRLE_obuf_to_output_SMALL_blk_57 : FnMachBlock :=
  { startOff := 1644,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 0#5) 0x1#16 0 }
    ],
    term := some { inst := .b 0xffffffffffffffdc#64 } }

@[expose] def unRLE_obuf_to_output_SMALLMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [(.sym "BZ2_indexIntoF" false, 2, 1), (.sym "BZ2_crc32Table" false, 0, 0), (.sym "BZ2_rNums" false, 0, 0)],
    blocks := (List.append (List.append [unRLE_obuf_to_output_SMALL_blk_0, unRLE_obuf_to_output_SMALL_blk_1, unRLE_obuf_to_output_SMALL_blk_2, unRLE_obuf_to_output_SMALL_blk_3, unRLE_obuf_to_output_SMALL_blk_4, unRLE_obuf_to_output_SMALL_blk_5, unRLE_obuf_to_output_SMALL_blk_6, unRLE_obuf_to_output_SMALL_blk_7, unRLE_obuf_to_output_SMALL_blk_8, unRLE_obuf_to_output_SMALL_blk_9, unRLE_obuf_to_output_SMALL_blk_10, unRLE_obuf_to_output_SMALL_blk_11, unRLE_obuf_to_output_SMALL_blk_12, unRLE_obuf_to_output_SMALL_blk_13] [unRLE_obuf_to_output_SMALL_blk_14, unRLE_obuf_to_output_SMALL_blk_15, unRLE_obuf_to_output_SMALL_blk_16, unRLE_obuf_to_output_SMALL_blk_17, unRLE_obuf_to_output_SMALL_blk_18, unRLE_obuf_to_output_SMALL_blk_19, unRLE_obuf_to_output_SMALL_blk_20, unRLE_obuf_to_output_SMALL_blk_21, unRLE_obuf_to_output_SMALL_blk_22, unRLE_obuf_to_output_SMALL_blk_23, unRLE_obuf_to_output_SMALL_blk_24, unRLE_obuf_to_output_SMALL_blk_25, unRLE_obuf_to_output_SMALL_blk_26, unRLE_obuf_to_output_SMALL_blk_27, unRLE_obuf_to_output_SMALL_blk_28]) (List.append [unRLE_obuf_to_output_SMALL_blk_29, unRLE_obuf_to_output_SMALL_blk_30, unRLE_obuf_to_output_SMALL_blk_31, unRLE_obuf_to_output_SMALL_blk_32, unRLE_obuf_to_output_SMALL_blk_33, unRLE_obuf_to_output_SMALL_blk_34, unRLE_obuf_to_output_SMALL_blk_35, unRLE_obuf_to_output_SMALL_blk_36, unRLE_obuf_to_output_SMALL_blk_37, unRLE_obuf_to_output_SMALL_blk_38, unRLE_obuf_to_output_SMALL_blk_39, unRLE_obuf_to_output_SMALL_blk_40, unRLE_obuf_to_output_SMALL_blk_41, unRLE_obuf_to_output_SMALL_blk_42] [unRLE_obuf_to_output_SMALL_blk_43, unRLE_obuf_to_output_SMALL_blk_44, unRLE_obuf_to_output_SMALL_blk_45, unRLE_obuf_to_output_SMALL_blk_46, unRLE_obuf_to_output_SMALL_blk_47, unRLE_obuf_to_output_SMALL_blk_48, unRLE_obuf_to_output_SMALL_blk_49, unRLE_obuf_to_output_SMALL_blk_50, unRLE_obuf_to_output_SMALL_blk_51, unRLE_obuf_to_output_SMALL_blk_52, unRLE_obuf_to_output_SMALL_blk_53, unRLE_obuf_to_output_SMALL_blk_54, unRLE_obuf_to_output_SMALL_blk_55, unRLE_obuf_to_output_SMALL_blk_56, unRLE_obuf_to_output_SMALL_blk_57])) }

@[expose] def unRLE_obuf_to_output_SMALL_blockIns_c0 : List FnBlockInHint := [
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 9#5, .i64), (.gpr 8#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64), (.gpr 12#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64), (.gpr 12#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 28#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64)], hasFlags := true },
  { spOff := (-112), symLocs := [(.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 0#5, .i64), (.gpr 28#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 28#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 23#5, .i64), (.gpr 26#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 28#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 0#5, .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64), (.gpr 26#5, .i64), (.gpr 11#5, .i64), (.gpr 10#5, .i64), (.gpr 27#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 28#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64), (.gpr 0#5, .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64), (.gpr 26#5, .i64), (.gpr 11#5, .i64), (.gpr 10#5, .i64), (.gpr 27#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 25#5, .i64), (.gpr 0#5, .i64), (.gpr 23#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 26#5, .i64), (.gpr 21#5, .i64), (.gpr 11#5, .i64), (.gpr 10#5, .i64), (.gpr 27#5, .i64), (.gpr 28#5, .i64), (.gpr 24#5, .i64), (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.gpr 26#5, .i64), (.gpr 19#5, .i64), (.gpr 11#5, .i64), (.gpr 10#5, .i64), (.gpr 27#5, .i64), (.gpr 25#5, .i64), (.gpr 28#5, .i64), (.gpr 24#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 23#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 11#5, .i64), (.gpr 10#5, .i64), (.gpr 27#5, .i64), (.gpr 25#5, .i64), (.gpr 28#5, .i64), (.gpr 24#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 23#5, .i64), (.gpr 26#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 28#5, .i64), (.gpr 24#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 0#5, .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64), (.gpr 26#5, .i64), (.slot 0, .i64), (.slot 1, .i64), (.gpr 27#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 25#5, .i64), (.gpr 28#5, .i64), (.gpr 24#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64), (.gpr 0#5, .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64), (.gpr 26#5, .i64), (.slot 0, .i64), (.slot 1, .i64), (.gpr 27#5, .i64)], hasFlags := false }
]

@[expose] def unRLE_obuf_to_output_SMALL_blockIns_c1 : List FnBlockInHint := [
  { spOff := (-112), symLocs := [(.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 25#5, .i64), (.gpr 0#5, .i64), (.gpr 23#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 26#5, .i64), (.gpr 21#5, .i64), (.slot 0, .i64), (.slot 1, .i64), (.gpr 27#5, .i64), (.gpr 28#5, .i64), (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.gpr 26#5, .i64), (.gpr 19#5, .i64), (.slot 0, .i64), (.slot 1, .i64), (.gpr 27#5, .i64), (.gpr 25#5, .i64), (.gpr 28#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 23#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 20#5, .i64), (.slot 0, .i64), (.slot 1, .i64), (.gpr 27#5, .i64), (.gpr 25#5, .i64), (.gpr 28#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 23#5, .i64), (.gpr 26#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 28#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 0#5, .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64), (.gpr 26#5, .i64), (.slot 0, .i64), (.slot 1, .i64), (.gpr 24#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 28#5, .i64), (.gpr 25#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64), (.gpr 0#5, .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64), (.gpr 26#5, .i64), (.slot 0, .i64), (.slot 1, .i64), (.gpr 24#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 25#5, .i64), (.gpr 0#5, .i64), (.gpr 23#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 26#5, .i64), (.gpr 21#5, .i64), (.slot 0, .i64), (.slot 1, .i64), (.gpr 24#5, .i64), (.gpr 28#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.gpr 26#5, .i64), (.gpr 19#5, .i64), (.slot 0, .i64), (.slot 1, .i64), (.gpr 24#5, .i64), (.gpr 25#5, .i64), (.gpr 28#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 20#5, .i64), (.slot 0, .i64), (.slot 1, .i64), (.gpr 24#5, .i64), (.gpr 25#5, .i64), (.gpr 28#5, .i64), (.gpr 26#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 0#5, .i64), (.gpr 28#5, .i64), (.gpr 20#5, .i64), (.gpr 26#5, .i64), (.gpr 11#5, .i64), (.gpr 12#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 25#5, .i64), (.gpr 0#5, .i64), (.gpr 28#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 26#5, .i64), (.gpr 11#5, .i64), (.gpr 12#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 11#5, .i64), (.gpr 12#5, .i64), (.gpr 22#5, .i64), (.gpr 23#5, .i64), (.gpr 28#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 0#5, .i64), (.gpr 28#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 23#5, .i64), (.gpr 19#5, .i64), (.gpr 0#5, .i64), (.gpr 28#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 8#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 21#5, .i64), (.gpr 12#5, .i64)], hasFlags := false }
]

@[expose] def unRLE_obuf_to_output_SMALL_blockIns_c2 : List FnBlockInHint := [
  { spOff := (-112), symLocs := [(.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 9#5, .i64), (.gpr 8#5, .i64), (.gpr 19#5, .i64), (.gpr 12#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 9#5, .i64), (.gpr 8#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64), (.gpr 12#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64), (.gpr 12#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 27#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64)], hasFlags := true },
  { spOff := (-112), symLocs := [(.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 0#5, .i64), (.gpr 27#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 27#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 23#5, .i64), (.gpr 25#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 23#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 25#5, .i64), (.gpr 21#5, .i64), (.gpr 10#5, .i64), (.gpr 28#5, .i64), (.gpr 24#5, .i64), (.gpr 26#5, .i64), (.gpr 22#5, .i64), (.gpr 27#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.gpr 25#5, .i64), (.gpr 19#5, .i64), (.gpr 10#5, .i64), (.gpr 28#5, .i64), (.gpr 24#5, .i64), (.gpr 26#5, .i64), (.gpr 22#5, .i64), (.gpr 27#5, .i64), (.gpr 21#5, .i64), (.gpr 23#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 10#5, .i64), (.gpr 28#5, .i64), (.gpr 24#5, .i64), (.gpr 26#5, .i64), (.gpr 22#5, .i64), (.gpr 27#5, .i64), (.gpr 21#5, .i64), (.gpr 23#5, .i64), (.gpr 25#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 23#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 25#5, .i64), (.gpr 21#5, .i64), (.slot 1, .i64), (.gpr 28#5, .i64), (.gpr 24#5, .i64), (.gpr 27#5, .i64), (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.gpr 25#5, .i64), (.gpr 19#5, .i64), (.slot 1, .i64), (.gpr 28#5, .i64), (.gpr 24#5, .i64), (.gpr 27#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 23#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 20#5, .i64), (.slot 1, .i64), (.gpr 28#5, .i64), (.gpr 24#5, .i64), (.gpr 27#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 23#5, .i64), (.gpr 25#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 23#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 25#5, .i64), (.gpr 21#5, .i64), (.slot 1, .i64), (.gpr 26#5, .i64), (.gpr 24#5, .i64), (.gpr 27#5, .i64)], hasFlags := false }
]

@[expose] def unRLE_obuf_to_output_SMALL_blockIns_c3 : List FnBlockInHint := [
  { spOff := (-112), symLocs := [(.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.gpr 25#5, .i64), (.gpr 19#5, .i64), (.slot 1, .i64), (.gpr 26#5, .i64), (.gpr 24#5, .i64), (.gpr 27#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 20#5, .i64), (.slot 1, .i64), (.gpr 26#5, .i64), (.gpr 24#5, .i64), (.gpr 27#5, .i64), (.gpr 25#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 10#5, .i64), (.gpr 22#5, .i64), (.gpr 24#5, .i64), (.gpr 27#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 8#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 21#5, .i64), (.gpr 12#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 9#5, .i64), (.gpr 8#5, .i64), (.gpr 19#5, .i64), (.gpr 12#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30), (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26), (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23), (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20), (.slot 13, .savedCallee .x19)], ssaLocs := [], hasFlags := false }
]

@[expose] def unRLE_obuf_to_output_SMALLHints : FnHints :=
  { layout := {
      frameSize := 112,
      maxCalleeStack := 0,
      regions := [.slot 0 0 8, .slot 1 8 8, .slot 2 16 8, .slot 3 24 8, .slot 4 32 8, .slot 5 40 8, .slot 6 48 8, .slot 7 56 8, .slot 8 64 8, .slot 9 72 8, .slot 10 80 8, .slot 11 88 8, .slot 12 96 8, .slot 13 104 8] },
    blockIns := (List.append (List.append unRLE_obuf_to_output_SMALL_blockIns_c0 unRLE_obuf_to_output_SMALL_blockIns_c1) (List.append unRLE_obuf_to_output_SMALL_blockIns_c2 unRLE_obuf_to_output_SMALL_blockIns_c3)),
    retRegs := [(.gpr 0#5, .i64)] }

-- Block 0 (%0=x0)
@[expose] def unRLE_obuf_to_output_SMALL_ir_0 : BasicBlock :=
  { params := [.i64],
    ops := [
      .load .X64 false true 0,  -- %1
      .pure (.const64 0x14#64) [],  -- %2
      .pure .add64 [2, 0],  -- %3
      .load .B8 false false 0,  -- %4
      .pure (.const64 0x0#64) [],  -- %5
      .pure .or64 [0, 5],  -- %6
      .pure (.const64 0x20#64) [],  -- %7
      .pure .add64 [6, 0],  -- %8
      .load .W32 false false 0,  -- %9
      .pure .zext32to64 [0],  -- %10
      .pure .zext32to64 [1]  -- %11
    ],
    term := .condBr (.eqZero32 7) 33 [1, 5, 10] 1 [0, 5, 10] }

-- Block 1 (%0=x8, %1=x19, %2=x21)
@[expose] def unRLE_obuf_to_output_SMALL_ir_1 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [2]  -- %3
    ],
    term := .condBr (.eqZero32 0) 55 [] 2 [2, 1] }

-- Block 2 (%0=x19, %1=x21)
@[expose] def unRLE_obuf_to_output_SMALL_ir_2 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x10#64) [],  -- %2
      .pure .add64 [2, 0],  -- %3
      .load .W32 false false 0,  -- %4
      .pure (.symAddr 1 0) [],  -- %5
      .pure .zext32to64 [1]  -- %6
    ],
    term := .jump 4 [0, 6, 5, 1] }

-- Block 3 (%0=x9, %1=x8, %2=x19, %3=x21, %4=x12)
@[expose] def unRLE_obuf_to_output_SMALL_ir_3 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [4]  -- %5
    ],
    term := .condBr (.eqZero32 0) 55 [] 4 [4, 3, 2, 1] }

-- Block 4 (%0=x8, %1=x19, %2=x21, %3=x12)
@[expose] def unRLE_obuf_to_output_SMALL_ir_4 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [3]  -- %4
    ],
    term := .condBr (.neZero32 0) 31 [3, 2, 1] 5 [3, 2] }

-- Block 5 (%0=x19, %1=x21)
@[expose] def unRLE_obuf_to_output_SMALL_ir_5 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const32 0xfa50#32) [],  -- %2
      .pure (.const64 0x444#64) [],  -- %3
      .pure .add64 [3, 0],  -- %4
      .load .W32 false false 0,  -- %5
      .pure .zext32to64 [3],  -- %6
      .pure .add64 [6, 0],  -- %7
      .load .W32 false false 0,  -- %8
      .pure (.const32 0x1#32) [],  -- %9
      .pure .add32 [1, 0],  -- %10
      .pure .sub32 [5, 0],  -- %11
      .pure .subFlags32 [6, 1],  -- %12
      .pure .zext32to64 [7],  -- %13
      .pure .zext32to64 [5]  -- %14
    ],
    term := .condBr (.flags .EQ 2) 55 [] 6 [14, 1, 0, 13, 2] }

-- Block 6 (%0=x19, %1=x28, %2=x22, %3=x21, %4=flags)
@[expose] def unRLE_obuf_to_output_SMALL_ir_6 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .flags],
    ops := [
      .pure (.const32 0x1#32) [],  -- %5
      .pure .zext32to64 [0],  -- %6
      .pure .zext32to64 [1]  -- %7
    ],
    term := .condBr (.flags .GT 3) 56 [1] 7 [7, 0, 6, 5, 4] }

-- Block 7 (%0=x19, %1=x0, %2=x28, %3=x22, %4=x21)
@[expose] def unRLE_obuf_to_output_SMALL_ir_7 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x28#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .load .W32 false false 0,  -- %7
      .pure (.const32 0x86a0#32) [],  -- %8
      .pure (.const64 0x10#64) [],  -- %9
      .pure .add64 [9, 0],  -- %10
      .pure .trunc64to32 [9],  -- %11
      .store .W32 1 0,  -- effect
      .pure (.const32 0xffff#32) [],  -- %12
      .pure .and32 [4, 0],  -- %13
      .pure (.const32 0x10000#32) [],  -- %14
      .pure .or32 [1, 0],  -- %15
      .pure .mul32 [8, 0],  -- %16
      .pure (.const64 0x3c#64) [],  -- %17
      .pure .add64 [17, 0],  -- %18
      .load .X64 false true 0,  -- %19
      .pure .trunc64to32 [0],  -- %20
      .pure (.lsr64Imm 32) [1],  -- %21
      .pure .trunc64to32 [0],  -- %22
      .pure .sub32 [2, 6],  -- %23
      .pure .subFlags32 [3, 7],  -- %24
      .pure (.const64 0xc#64) [],  -- %25
      .pure .add64 [25, 0],  -- %26
      .store .B8 0 4,  -- effect
      .pure .zext32to64 [6],  -- %27
      .pure .zext32to64 [5],  -- %28
      .pure .zext32to64 [12]  -- %29
    ],
    term := .condBr (.flags .CS 5) 56 [28] 8 [29, 2, 27, 26, 25, 1, 0] }

-- Block 8 (%0=x19, %1=x20, %2=x28, %3=x22, %4=x21, %5=x23, %6=x26)
@[expose] def unRLE_obuf_to_output_SMALL_ir_8 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x448#64) [],  -- %7
      .pure .add64 [7, 0],  -- %8
      .pure (.const32 0x0#32) [],  -- %9
      .pure .trunc64to32 [8],  -- %10
      .pure .or32 [1, 0],  -- %11
      .pure .zext32to64 [0],  -- %12
      .call 0 [0, 4] 1,  -- %13
      .pure (.const64 0xc60#64) [],  -- %14
      .pure .add64 [14, 0],  -- %15
      .load .X64 false true 0,  -- %16
      .pure (.lsr64Imm 1) [15],  -- %17
      .pure (.const64 0xc58#64) [],  -- %18
      .pure .add64 [18, 0],  -- %19
      .load .X64 false true 0,  -- %20
      .pure .trunc64to32 [19],  -- %21
      .pure (.ubfm32 30 0) [0],  -- %22
      .pure .add64 [6, 5],  -- %23
      .load .B8 false false 0,  -- %24
      .pure (.shl64Imm 1) [23],  -- %25
      .pure .add64 [5, 0],  -- %26
      .load .H16 false false 0,  -- %27
      .pure .lsr32 [3, 5],  -- %28
      .pure (.const32 0x0#32) [],  -- %29
      .pure .or32 [0, 2],  -- %30
      .pure (.bfm32 16 3) [0, 2],  -- %31
      .pure (.const64 0x18#64) [],  -- %32
      .pure .add64 [32, 0],  -- %33
      .load .W32 false false 0,  -- %34
      .pure (.const64 0x3c#64) [],  -- %35
      .pure .add64 [35, 0],  -- %36
      .store .W32 0 5,  -- effect
      .pure .zext32to64 [2],  -- %37
      .pure .zext32to64 [6],  -- %38
      .pure .zext32to64 [11],  -- %39
      .pure .zext32to64 [8],  -- %40
      .pure .zext32to64 [13]  -- %41
    ],
    term := .condBr (.neZero32 7) 10 [4, 39, 38, 41, 37, 28, 36, 3, 35, 25, 21, 2] 9 [41, 39, 38, 37, 28, 36, 1, 35, 25, 21, 0] }

-- Block 9 (%0=x19, %1=x28, %2=x22, %3=x21, %4=x0, %5=x23, %6=x20, %7=x26, %8=x11, %9=x10, %10=x27)
@[expose] def unRLE_obuf_to_output_SMALL_ir_9 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x1c#64) [],  -- %11
      .pure .add64 [11, 0],  -- %12
      .load .W32 true true 0,  -- %13
      .pure .trunc64to32 [0],  -- %14
      .pure (.const32 0x1#32) [],  -- %15
      .pure .add32 [1, 0],  -- %16
      .pure (.const32 0x200#32) [],  -- %17
      .pure .sub32 [1, 0],  -- %18
      .pure .subFlags32 [2, 1],  -- %19
      .pure (.symAddr 2 0) [],  -- %20
      .pure (.shl64Imm 2) [7],  -- %21
      .pure .add64 [1, 0],  -- %22
      .load .W32 false false 0,  -- %23
      .pure (.const32 0x0#32) [],  -- %24
      .pure .trunc64to32 [11],  -- %25
      .pure (.csinc32 .EQ) [1, 0, 6],  -- %26
      .pure (.const64 0x1c#64) [],  -- %27
      .pure .add64 [27, 0],  -- %28
      .store .W32 0 2,  -- effect
      .pure .zext32to64 [5]  -- %29
    ],
    term := .jump 10 [0, 28, 27, 29, 26, 25, 24, 23, 22, 21, 20, 19] }

-- Block 10 (%0=x8, %1=x28, %2=x22, %3=x19, %4=x21, %5=x0, %6=x23, %7=x20, %8=x26, %9=x11, %10=x10, %11=x27)
@[expose] def unRLE_obuf_to_output_SMALL_ir_10 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [11],  -- %12
      .pure (.const32 0x1#32) [],  -- %13
      .pure .sub32 [1, 0],  -- %14
      .pure .trunc64to32 [13],  -- %15
      .pure (.const32 0x1#32) [],  -- %16
      .pure .add32 [1, 0],  -- %17
      .pure .trunc64to32 [16],  -- %18
      .pure .trunc64to32 [16],  -- %19
      .pure .sub32 [1, 0],  -- %20
      .pure .subFlags32 [2, 1],  -- %21
      .pure (.const64 0x18#64) [],  -- %22
      .pure .add64 [19, 0],  -- %23
      .store .W32 0 9,  -- effect
      .pure (.const64 0x444#64) [],  -- %24
      .pure .add64 [21, 0],  -- %25
      .store .W32 0 8,  -- effect
      .pure .zext32to64 [11],  -- %26
      .pure .zext32to64 [9]  -- %27
    ],
    term := .condBr (.flags .EQ 6) 30 [23, 24] 11 [1, 22, 21, 24, 20, 19, 23, 18, 17, 16, 26, 0, 25] }

-- Block 11 (%0=x25, %1=x0, %2=x23, %3=x19, %4=x20, %5=x26, %6=x21, %7=x11, %8=x10, %9=x27, %10=x28, %11=x24, %12=x22)
@[expose] def unRLE_obuf_to_output_SMALL_ir_11 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [12],  -- %13
      .pure (.const32 0x1#32) [],  -- %14
      .pure .sub32 [1, 0],  -- %15
      .pure .subFlags32 [2, 1],  -- %16
      .pure .trunc64to32 [15],  -- %17
      .pure (.const32 0xff#32) [],  -- %18
      .pure .and32 [1, 0],  -- %19
      .pure (.const32 0x0#32) [],  -- %20
      .pure (.const32 0x0#32) [],  -- %21
      .pure (.csinc32 .NE) [1, 0, 5],  -- %22
      .pure .xor32 [3, 0],  -- %23
      .pure .trunc64to32 [21],  -- %24
      .pure .sub32 [1, 0],  -- %25
      .pure .subFlags32 [2, 1],  -- %26
      .pure .zext32to64 [3]  -- %27
    ],
    term := .condBr (.flags .NE 1) 29 [24, 0, 21] 12 [23, 22, 24, 20, 19, 18, 27, 17, 16, 15, 21, 25] }

-- Block 12 (%0=x20, %1=x26, %2=x19, %3=x11, %4=x10, %5=x27, %6=x25, %7=x28, %8=x24, %9=x22, %10=x21, %11=x23)
@[expose] def unRLE_obuf_to_output_SMALL_ir_12 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [11],  -- %12
      .pure .trunc64to32 [11],  -- %13
      .pure .sub32 [1, 0],  -- %14
      .pure .subFlags32 [2, 1],  -- %15
      .pure (.const32 0x2#32) [],  -- %16
      .pure (.const64 0x10#64) [],  -- %17
      .pure .add64 [15, 0],  -- %18
      .store .W32 0 2  -- effect
    ],
    term := .condBr (.flags .CS 3) 57 [] 13 [16, 18, 15, 14, 13, 12, 11, 10, 9, 8, 7, 17] }

-- Block 13 (%0=x19, %1=x20, %2=x11, %3=x10, %4=x27, %5=x25, %6=x28, %7=x24, %8=x22, %9=x21, %10=x23, %11=x26)
@[expose] def unRLE_obuf_to_output_SMALL_ir_13 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x448#64) [],  -- %12
      .pure .add64 [12, 0],  -- %13
      .pure (.const32 0x0#32) [],  -- %14
      .pure .trunc64to32 [13],  -- %15
      .pure .or32 [1, 0],  -- %16
      .pure .zext32to64 [0],  -- %17
      .call 0 [0, 4] 1,  -- %18
      .pure (.lsr64Imm 1) [17],  -- %19
      .pure .add64 [17, 0],  -- %20
      .load .B8 false false 0,  -- %21
      .pure .trunc64to32 [17],  -- %22
      .pure (.ubfm32 30 0) [0],  -- %23
      .pure .trunc64to32 [22],  -- %24
      .pure .zext32to64 [0],  -- %25
      .pure (.shl64Imm 1) [0],  -- %26
      .pure .add64 [23, 0],  -- %27
      .load .H16 false false 0,  -- %28
      .pure .lsr32 [7, 5],  -- %29
      .pure (.const32 0x0#32) [],  -- %30
      .pure .or32 [0, 2],  -- %31
      .pure (.bfm32 16 3) [0, 2],  -- %32
      .pure (.const64 0x3c#64) [],  -- %33
      .pure .add64 [33, 0],  -- %34
      .store .W32 0 2,  -- effect
      .pure .trunc64to32 [29],  -- %35
      .pure .zext32to64 [3],  -- %36
      .pure .zext32to64 [8],  -- %37
      .pure .zext32to64 [5],  -- %38
      .pure .zext32to64 [10]  -- %39
    ],
    term := .condBr (.neZero32 4) 15 [34, 33, 32, 31, 39, 30, 21, 29, 3, 28, 37, 36, 2] 14 [39, 33, 32, 31, 30, 21, 29, 1, 28, 37, 36, 0] }

-- Block 14 (%0=x19, %1=x28, %2=x24, %3=x22, %4=x21, %5=x0, %6=x23, %7=x20, %8=x26, %9=slot0, %10=slot1, %11=x27)
@[expose] def unRLE_obuf_to_output_SMALL_ir_14 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x1c#64) [],  -- %12
      .pure .add64 [12, 0],  -- %13
      .load .W32 true true 0,  -- %14
      .pure .trunc64to32 [0],  -- %15
      .pure (.const32 0x1#32) [],  -- %16
      .pure .add32 [1, 0],  -- %17
      .pure (.const32 0x200#32) [],  -- %18
      .pure .sub32 [1, 0],  -- %19
      .pure .subFlags32 [2, 1],  -- %20
      .pure (.symAddr 2 0) [],  -- %21
      .pure (.shl64Imm 2) [7],  -- %22
      .pure .add64 [1, 0],  -- %23
      .load .W32 false false 0,  -- %24
      .pure (.const32 0x0#32) [],  -- %25
      .pure .trunc64to32 [11],  -- %26
      .pure (.csinc32 .EQ) [1, 0, 6],  -- %27
      .pure (.const64 0x1c#64) [],  -- %28
      .pure .add64 [28, 0],  -- %29
      .store .W32 0 2,  -- effect
      .pure .zext32to64 [5]  -- %30
    ],
    term := .jump 15 [0, 29, 28, 27, 30, 26, 25, 24, 23, 22, 21, 20, 19] }

-- Block 15 (%0=x25, %1=x28, %2=x24, %3=x22, %4=x19, %5=x21, %6=x0, %7=x23, %8=x20, %9=x26, %10=slot0, %11=slot1, %12=x27)
@[expose] def unRLE_obuf_to_output_SMALL_ir_15 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [12],  -- %13
      .pure (.const32 0x1#32) [],  -- %14
      .pure .sub32 [1, 0],  -- %15
      .pure .trunc64to32 [14],  -- %16
      .pure (.const32 0x2#32) [],  -- %17
      .pure .add32 [1, 0],  -- %18
      .pure .trunc64to32 [16],  -- %19
      .pure .trunc64to32 [16],  -- %20
      .pure .sub32 [1, 0],  -- %21
      .pure .subFlags32 [2, 1],  -- %22
      .pure (.const64 0x18#64) [],  -- %23
      .pure .add64 [19, 0],  -- %24
      .store .W32 0 9,  -- effect
      .pure (.const64 0x444#64) [],  -- %25
      .pure .add64 [21, 0],  -- %26
      .store .W32 0 8,  -- effect
      .pure .zext32to64 [11]  -- %27
    ],
    term := .condBr (.flags .EQ 5) 30 [22, 23] 16 [0, 21, 20, 23, 19, 18, 22, 17, 16, 15, 26, 24] }

-- Block 16 (%0=x25, %1=x0, %2=x23, %3=x19, %4=x20, %5=x26, %6=x21, %7=slot0, %8=slot1, %9=x27, %10=x28, %11=x22)
@[expose] def unRLE_obuf_to_output_SMALL_ir_16 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [11],  -- %12
      .pure (.const32 0x1#32) [],  -- %13
      .pure .sub32 [1, 0],  -- %14
      .pure .subFlags32 [2, 1],  -- %15
      .pure .trunc64to32 [14],  -- %16
      .pure (.const32 0xff#32) [],  -- %17
      .pure .and32 [1, 0],  -- %18
      .pure (.const32 0x0#32) [],  -- %19
      .pure (.const32 0x0#32) [],  -- %20
      .pure (.csinc32 .NE) [1, 0, 5],  -- %21
      .pure .xor32 [3, 0],  -- %22
      .pure .trunc64to32 [20],  -- %23
      .pure .sub32 [1, 0],  -- %24
      .pure .subFlags32 [2, 1],  -- %25
      .pure .zext32to64 [3]  -- %26
    ],
    term := .condBr (.flags .NE 1) 29 [23, 0, 20] 17 [22, 21, 23, 19, 18, 17, 26, 16, 15, 20, 24] }

-- Block 17 (%0=x20, %1=x26, %2=x19, %3=slot0, %4=slot1, %5=x27, %6=x25, %7=x28, %8=x22, %9=x21, %10=x23)
@[expose] def unRLE_obuf_to_output_SMALL_ir_17 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [10],  -- %11
      .pure .trunc64to32 [10],  -- %12
      .pure .sub32 [1, 0],  -- %13
      .pure .subFlags32 [2, 1],  -- %14
      .pure (.const32 0x3#32) [],  -- %15
      .pure (.const64 0x10#64) [],  -- %16
      .pure .add64 [14, 0],  -- %17
      .store .W32 0 2  -- effect
    ],
    term := .condBr (.flags .CS 3) 57 [] 18 [15, 17, 14, 13, 12, 11, 10, 9, 8, 7, 16] }

-- Block 18 (%0=x19, %1=x20, %2=slot0, %3=slot1, %4=x27, %5=x25, %6=x28, %7=x22, %8=x21, %9=x23, %10=x26)
@[expose] def unRLE_obuf_to_output_SMALL_ir_18 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x448#64) [],  -- %11
      .pure .add64 [11, 0],  -- %12
      .pure (.const32 0x0#32) [],  -- %13
      .pure .trunc64to32 [12],  -- %14
      .pure .or32 [1, 0],  -- %15
      .pure .zext32to64 [0],  -- %16
      .call 0 [0, 4] 1,  -- %17
      .pure (.lsr64Imm 1) [16],  -- %18
      .pure .add64 [16, 0],  -- %19
      .load .B8 false false 0,  -- %20
      .pure .trunc64to32 [16],  -- %21
      .pure (.ubfm32 30 0) [0],  -- %22
      .pure .trunc64to32 [21],  -- %23
      .pure .zext32to64 [0],  -- %24
      .pure (.shl64Imm 1) [0],  -- %25
      .pure .add64 [22, 0],  -- %26
      .load .H16 false false 0,  -- %27
      .pure .lsr32 [7, 5],  -- %28
      .pure (.const32 0x0#32) [],  -- %29
      .pure .or32 [0, 2],  -- %30
      .pure (.bfm32 16 3) [0, 2],  -- %31
      .pure (.const64 0x3c#64) [],  -- %32
      .pure .add64 [32, 0],  -- %33
      .store .W32 0 2,  -- effect
      .pure .trunc64to32 [28],  -- %34
      .pure .zext32to64 [3],  -- %35
      .pure .zext32to64 [8],  -- %36
      .pure .zext32to64 [5],  -- %37
      .pure .zext32to64 [10]  -- %38
    ],
    term := .condBr (.neZero32 4) 20 [32, 33, 31, 38, 30, 21, 29, 3, 28, 36, 35, 2] 19 [38, 32, 31, 30, 21, 29, 1, 28, 36, 35, 0] }

-- Block 19 (%0=x19, %1=x28, %2=x22, %3=x21, %4=x0, %5=x23, %6=x20, %7=x26, %8=slot0, %9=slot1, %10=x24)
@[expose] def unRLE_obuf_to_output_SMALL_ir_19 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x1c#64) [],  -- %11
      .pure .add64 [11, 0],  -- %12
      .load .W32 true true 0,  -- %13
      .pure .trunc64to32 [0],  -- %14
      .pure (.const32 0x1#32) [],  -- %15
      .pure .add32 [1, 0],  -- %16
      .pure (.const32 0x200#32) [],  -- %17
      .pure .sub32 [1, 0],  -- %18
      .pure .subFlags32 [2, 1],  -- %19
      .pure (.symAddr 2 0) [],  -- %20
      .pure (.shl64Imm 2) [7],  -- %21
      .pure .add64 [1, 0],  -- %22
      .load .W32 false false 0,  -- %23
      .pure (.const32 0x0#32) [],  -- %24
      .pure .trunc64to32 [11],  -- %25
      .pure (.csinc32 .EQ) [1, 0, 6],  -- %26
      .pure (.const64 0x1c#64) [],  -- %27
      .pure .add64 [27, 0],  -- %28
      .store .W32 0 2,  -- effect
      .pure .zext32to64 [5]  -- %29
    ],
    term := .jump 20 [28, 0, 27, 29, 26, 25, 24, 23, 22, 21, 20, 19] }

-- Block 20 (%0=x28, %1=x25, %2=x22, %3=x19, %4=x21, %5=x0, %6=x23, %7=x20, %8=x26, %9=slot0, %10=slot1, %11=x24)
@[expose] def unRLE_obuf_to_output_SMALL_ir_20 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [11],  -- %12
      .pure (.const32 0x2#32) [],  -- %13
      .pure .add32 [1, 0],  -- %14
      .pure .trunc64to32 [13],  -- %15
      .pure (.const32 0x1#32) [],  -- %16
      .pure .sub32 [1, 0],  -- %17
      .pure .trunc64to32 [17],  -- %18
      .pure (.const32 0x3#32) [],  -- %19
      .pure .add32 [1, 0],  -- %20
      .pure .trunc64to32 [18],  -- %21
      .pure .sub32 [7, 0],  -- %22
      .pure .subFlags32 [8, 1],  -- %23
      .pure (.const64 0x18#64) [],  -- %24
      .pure .add64 [21, 0],  -- %25
      .store .W32 0 8,  -- effect
      .pure (.const64 0x444#64) [],  -- %26
      .pure .add64 [23, 0],  -- %27
      .store .W32 0 7,  -- effect
      .pure .zext32to64 [10]  -- %28
    ],
    term := .condBr (.flags .EQ 5) 30 [24, 25] 21 [0, 23, 22, 25, 21, 20, 24, 19, 18, 17, 28] }

-- Block 21 (%0=x25, %1=x0, %2=x23, %3=x19, %4=x20, %5=x26, %6=x21, %7=slot0, %8=slot1, %9=x24, %10=x28)
@[expose] def unRLE_obuf_to_output_SMALL_ir_21 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [10],  -- %11
      .pure (.const32 0x1#32) [],  -- %12
      .pure .sub32 [1, 0],  -- %13
      .pure .subFlags32 [2, 1],  -- %14
      .pure .trunc64to32 [13],  -- %15
      .pure (.const32 0xff#32) [],  -- %16
      .pure .and32 [1, 0],  -- %17
      .pure (.const32 0x0#32) [],  -- %18
      .pure (.const32 0x0#32) [],  -- %19
      .pure (.csinc32 .NE) [1, 0, 5],  -- %20
      .pure .xor32 [3, 0],  -- %21
      .pure .trunc64to32 [19],  -- %22
      .pure .sub32 [1, 0],  -- %23
      .pure .subFlags32 [2, 1],  -- %24
      .pure .zext32to64 [3]  -- %25
    ],
    term := .condBr (.flags .NE 1) 29 [22, 0, 19] 22 [21, 20, 22, 18, 17, 16, 25, 15, 19] }

-- Block 22 (%0=x20, %1=x26, %2=x19, %3=slot0, %4=slot1, %5=x24, %6=x25, %7=x28, %8=x21)
@[expose] def unRLE_obuf_to_output_SMALL_ir_22 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [8],  -- %9
      .pure .trunc64to32 [8],  -- %10
      .pure .sub32 [1, 0],  -- %11
      .pure .subFlags32 [2, 1]  -- %12
    ],
    term := .condBr (.flags .CS 0) 57 [] 23 [10, 12, 9, 8, 7, 6, 5, 11, 4] }

-- Block 23 (%0=x19, %1=x20, %2=slot0, %3=slot1, %4=x24, %5=x25, %6=x28, %7=x26, %8=x21)
@[expose] def unRLE_obuf_to_output_SMALL_ir_23 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x448#64) [],  -- %9
      .pure .add64 [9, 0],  -- %10
      .pure (.const32 0x0#32) [],  -- %11
      .pure .trunc64to32 [10],  -- %12
      .pure .or32 [1, 0],  -- %13
      .pure .zext32to64 [0],  -- %14
      .call 0 [0, 4] 1,  -- %15
      .pure (.lsr64Imm 1) [14],  -- %16
      .pure .trunc64to32 [12],  -- %17
      .pure (.ubfm32 30 0) [0],  -- %18
      .pure .add64 [16, 2],  -- %19
      .load .B8 false false 0,  -- %20
      .pure .trunc64to32 [19],  -- %21
      .pure .zext32to64 [0],  -- %22
      .pure (.shl64Imm 1) [0],  -- %23
      .pure .add64 [20, 0],  -- %24
      .load .H16 false false 0,  -- %25
      .pure .lsr32 [5, 7],  -- %26
      .pure (.const32 0x0#32) [],  -- %27
      .pure .or32 [0, 2],  -- %28
      .pure (.bfm32 16 3) [0, 2],  -- %29
      .pure (.const64 0x3c#64) [],  -- %30
      .pure .add64 [30, 0],  -- %31
      .store .W32 0 2,  -- effect
      .pure .trunc64to32 [26],  -- %32
      .pure .zext32to64 [3],  -- %33
      .pure .zext32to64 [8],  -- %34
      .pure .zext32to64 [5],  -- %35
      .pure .zext32to64 [10]  -- %36
    ],
    term := .condBr (.neZero32 4) 25 [31, 21, 30, 36, 3, 29, 33, 34, 2, 28] 24 [36, 21, 30, 1, 29, 33, 34, 0, 28] }

-- Block 24 (%0=x19, %1=x0, %2=x28, %3=x20, %4=x26, %5=x11, %6=x12, %7=x22, %8=x21)
@[expose] def unRLE_obuf_to_output_SMALL_ir_24 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x1c#64) [],  -- %9
      .pure .add64 [9, 0],  -- %10
      .load .W32 true true 0,  -- %11
      .pure .trunc64to32 [0],  -- %12
      .pure (.const32 0x1#32) [],  -- %13
      .pure .add32 [1, 0],  -- %14
      .pure (.const32 0x200#32) [],  -- %15
      .pure .sub32 [1, 0],  -- %16
      .pure .subFlags32 [2, 1],  -- %17
      .pure (.symAddr 2 0) [],  -- %18
      .pure (.shl64Imm 2) [7],  -- %19
      .pure .add64 [1, 0],  -- %20
      .load .W32 false false 0,  -- %21
      .pure (.const32 0x0#32) [],  -- %22
      .pure .trunc64to32 [11],  -- %23
      .pure (.csinc32 .EQ) [1, 0, 6],  -- %24
      .pure (.const64 0x1c#64) [],  -- %25
      .pure .add64 [25, 0],  -- %26
      .store .W32 0 2,  -- effect
      .pure .zext32to64 [5]  -- %27
    ],
    term := .jump 25 [0, 26, 25, 27, 24, 23, 22, 21, 20, 19] }

-- Block 25 (%0=x25, %1=x0, %2=x28, %3=x19, %4=x20, %5=x26, %6=x11, %7=x12, %8=x22, %9=x21)
@[expose] def unRLE_obuf_to_output_SMALL_ir_25 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [9],  -- %10
      .pure (.const32 0x1#32) [],  -- %11
      .pure .sub32 [1, 0],  -- %12
      .pure .trunc64to32 [11],  -- %13
      .pure (.const32 0xff#32) [],  -- %14
      .pure .and32 [1, 0],  -- %15
      .pure .trunc64to32 [13],  -- %16
      .pure (.const32 0x4#32) [],  -- %17
      .pure .add32 [1, 0],  -- %18
      .pure (.const32 0x1#32) [],  -- %19
      .pure .sub32 [7, 0],  -- %20
      .pure .subFlags32 [8, 1],  -- %21
      .pure (.const64 0x18#64) [],  -- %22
      .pure .add64 [19, 0],  -- %23
      .store .W32 0 11,  -- effect
      .pure (.const32 0x0#32) [],  -- %24
      .pure (.const32 0x0#32) [],  -- %25
      .pure (.csinc32 .NE) [1, 0, 4],  -- %26
      .pure .trunc64to32 [22],  -- %27
      .pure .trunc64to32 [22],  -- %28
      .pure .sub32 [1, 0],  -- %29
      .pure .subFlags32 [2, 1],  -- %30
      .pure (.const64 0x444#64) [],  -- %31
      .pure .add64 [28, 0],  -- %32
      .store .W32 0 14,  -- effect
      .pure .xor32 [17, 6],  -- %33
      .pure (.const32 0x4#32) [],  -- %34
      .pure .add32 [1, 0],  -- %35
      .pure (.const64 0x10#64) [],  -- %36
      .pure .add64 [33, 0],  -- %37
      .store .W32 0 2,  -- effect
      .pure .zext32to64 [25]  -- %38
    ],
    term := .condBr (.flags .CS 8) 57 [] 26 [35, 34, 32, 31, 30, 0, 36, 29] }

-- Block 26 (%0=x19, %1=x20, %2=x11, %3=x12, %4=x22, %5=x23, %6=x28, %7=x21)
@[expose] def unRLE_obuf_to_output_SMALL_ir_26 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x448#64) [],  -- %8
      .pure .add64 [8, 0],  -- %9
      .pure (.const32 0x0#32) [],  -- %10
      .pure .trunc64to32 [9],  -- %11
      .pure .or32 [1, 0],  -- %12
      .pure (.const64 0x0#64) [],  -- %13
      .pure .or64 [0, 11],  -- %14
      .pure (.const64 0x0#64) [],  -- %15
      .pure .or64 [0, 12],  -- %16
      .pure .zext32to64 [4],  -- %17
      .call 0 [0, 8] 1,  -- %18
      .pure (.lsr64Imm 1) [17],  -- %19
      .pure (.const64 0x40#64) [],  -- %20
      .pure .add64 [20, 0],  -- %21
      .pure .trunc64to32 [3],  -- %22
      .store .W32 1 0,  -- effect
      .pure .trunc64to32 [18],  -- %23
      .pure (.ubfm32 30 0) [0],  -- %24
      .pure .trunc64to32 [23],  -- %25
      .pure .zext32to64 [0],  -- %26
      .pure (.shl64Imm 1) [0],  -- %27
      .pure .add64 [13, 0],  -- %28
      .load .H16 false false 0,  -- %29
      .pure .add64 [13, 10],  -- %30
      .load .B8 false false 0,  -- %31
      .pure .lsr32 [0, 7],  -- %32
      .pure (.bfm32 16 3) [3, 0],  -- %33
      .pure (.const64 0x3c#64) [],  -- %34
      .pure .add64 [34, 0],  -- %35
      .store .W32 0 2,  -- effect
      .pure .trunc64to32 [30]  -- %36
    ],
    term := .condBr (.neZero32 0) 28 [31, 36, 18, 30, 29] 27 [36, 18, 30, 29] }

-- Block 27 (%0=x19, %1=x0, %2=x28, %3=x21)
@[expose] def unRLE_obuf_to_output_SMALL_ir_27 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x1c#64) [],  -- %4
      .pure .add64 [4, 0],  -- %5
      .load .W32 true true 0,  -- %6
      .pure .trunc64to32 [0],  -- %7
      .pure (.const32 0x1#32) [],  -- %8
      .pure .add32 [1, 0],  -- %9
      .pure (.const32 0x200#32) [],  -- %10
      .pure .sub32 [1, 0],  -- %11
      .pure .subFlags32 [2, 1],  -- %12
      .pure (.symAddr 2 0) [],  -- %13
      .pure (.shl64Imm 2) [7],  -- %14
      .pure .add64 [1, 0],  -- %15
      .load .W32 false false 0,  -- %16
      .pure (.const32 0x0#32) [],  -- %17
      .pure .trunc64to32 [11],  -- %18
      .pure (.csinc32 .EQ) [1, 0, 6],  -- %19
      .pure (.const64 0x1c#64) [],  -- %20
      .pure .add64 [20, 0],  -- %21
      .store .W32 0 2,  -- effect
      .pure .zext32to64 [5]  -- %22
    ],
    term := .jump 28 [0, 22, 21, 20, 19] }

-- Block 28 (%0=x23, %1=x19, %2=x0, %3=x28, %4=x21)
@[expose] def unRLE_obuf_to_output_SMALL_ir_28 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [4],  -- %5
      .pure (.const32 0x1#32) [],  -- %6
      .pure .sub32 [1, 0],  -- %7
      .pure (.const32 0x1#32) [],  -- %8
      .pure .sub32 [1, 0],  -- %9
      .pure .subFlags32 [2, 1],  -- %10
      .pure (.const64 0x18#64) [],  -- %11
      .pure .add64 [10, 0],  -- %12
      .store .W32 0 5,  -- effect
      .pure (.const32 0x0#32) [],  -- %13
      .pure (.const32 0x0#32) [],  -- %14
      .pure (.csinc32 .NE) [1, 0, 4],  -- %15
      .pure .trunc64to32 [13],  -- %16
      .pure .xor32 [0, 1],  -- %17
      .pure .trunc64to32 [14],  -- %18
      .pure (.const32 0x5#32) [],  -- %19
      .pure .add32 [1, 0],  -- %20
      .pure (.const64 0x40#64) [],  -- %21
      .pure .add64 [20, 0],  -- %22
      .store .W32 0 5,  -- effect
      .pure (.const64 0x444#64) [],  -- %23
      .pure .add64 [22, 0],  -- %24
      .store .W32 0 4  -- effect
    ],
    term := .jump 30 [20, 23] }

-- Block 29 (%0=x19, %1=x8, %2=x21)
@[expose] def unRLE_obuf_to_output_SMALL_ir_29 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0x40#64) [],  -- %3
      .pure .add64 [3, 0],  -- %4
      .pure .trunc64to32 [3],  -- %5
      .store .W32 1 0  -- effect
    ],
    term := .jump 30 [3, 5] }

-- Block 30 (%0=x21, %1=x19)
@[expose] def unRLE_obuf_to_output_SMALL_ir_30 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x20#64) [],  -- %2
      .pure .add64 [2, 0],  -- %3
      .load .W32 false false 0,  -- %4
      .pure (.symAddr 1 0) []  -- %5
    ],
    term := .condBr (.eqZero32 1) 55 [] 31 [4, 5, 0] }

-- Block 31 (%0=x19, %1=x21, %2=x12)
@[expose] def unRLE_obuf_to_output_SMALL_ir_31 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0xc#64) [],  -- %3
      .pure .add64 [3, 0],  -- %4
      .load .B8 false false 0,  -- %5
      .pure (.const64 0x18#64) [],  -- %6
      .pure .add64 [5, 0],  -- %7
      .load .X64 false true 0,  -- %8
      .store .B8 0 3,  -- effect
      .pure (.const64 0xc70#64) [],  -- %9
      .pure .add64 [9, 0],  -- %10
      .load .W32 false false 0,  -- %11
      .load .X64 false true 11,  -- %12
      .pure (.lsr32Imm 24) [1],  -- %13
      .pure .xor32 [8, 0],  -- %14
      .pure (.const64 0x18#64) [],  -- %15
      .pure .add64 [3, 0],  -- %16
      .load .X64 false true 0,  -- %17
      .pure (.const64 0x24#64) [],  -- %18
      .pure .add64 [6, 0],  -- %19
      .load .W32 false false 0,  -- %20
      .pure .zext32to64 [6],  -- %21
      .pure (.shl64Imm 2) [0],  -- %22
      .pure .add64 [20, 0],  -- %23
      .load .W32 false false 0,  -- %24
      .pure (.const64 0x1#64) [],  -- %25
      .pure .add64 [8, 0],  -- %26
      .pure (.const64 0x18#64) [],  -- %27
      .pure .add64 [15, 0],  -- %28
      .store .X64 0 2,  -- effect
      .pure (.const64 0x20#64) [],  -- %29
      .pure .add64 [17, 0],  -- %30
      .load .W32 false false 0,  -- %31
      .pure (.shl32Imm 8) [20],  -- %32
      .pure .xor32 [8, 0],  -- %33
      .pure (.const64 0x10#64) [],  -- %34
      .pure .add64 [34, 0],  -- %35
      .load .W32 false false 0,  -- %36
      .pure (.const32 0x1#32) [],  -- %37
      .pure .sub32 [1, 0],  -- %38
      .pure (.const64 0xc70#64) [],  -- %39
      .pure .add64 [39, 0],  -- %40
      .store .W32 0 7,  -- effect
      .pure (.const32 0x1#32) [],  -- %41
      .pure .sub32 [10, 0],  -- %42
      .pure (.const32 0x1#32) [],  -- %43
      .pure .add32 [23, 0],  -- %44
      .pure .addFlags32 [24, 1],  -- %45
      .pure (.const64 0x10#64) [],  -- %46
      .pure .add64 [46, 0],  -- %47
      .store .W32 0 9,  -- effect
      .pure .zext32to64 [5],  -- %48
      .pure .zext32to64 [4],  -- %49
      .pure (.shl64Imm 32) [0],  -- %50
      .pure .or64 [2, 0],  -- %51
      .pure (.const64 0x20#64) [],  -- %52
      .pure .add64 [40, 0],  -- %53
      .store .X64 0 2,  -- effect
      .pure .zext32to64 [11],  -- %54
      .pure .zext32to64 [16],  -- %55
      .pure .zext32to64 [13],  -- %56
      .pure .zext32to64 [18]  -- %57
    ],
    term := .condBr (.flags .CC 12) 3 [3, 2, 57, 45, 55] 32 [45, 1, 0, 57, 55] }

-- Block 32 (%0=x21, %1=x9, %2=x8, %3=x19, %4=x12)
@[expose] def unRLE_obuf_to_output_SMALL_ir_32 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x28#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .load .W32 false false 0,  -- %7
      .pure (.const32 0x1#32) [],  -- %8
      .pure .add32 [1, 0],  -- %9
      .pure (.const64 0x28#64) [],  -- %10
      .pure .add64 [10, 0],  -- %11
      .store .W32 0 2  -- effect
    ],
    term := .jump 3 [10, 9, 8, 11, 7] }

-- Block 33 (%0=x8, %1=x19, %2=x21)
@[expose] def unRLE_obuf_to_output_SMALL_ir_33 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [2]  -- %3
    ],
    term := .condBr (.eqZero32 0) 55 [] 34 [2, 1] }

-- Block 34 (%0=x19, %1=x21)
@[expose] def unRLE_obuf_to_output_SMALL_ir_34 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x10#64) [],  -- %2
      .pure .add64 [2, 0],  -- %3
      .load .W32 false false 0,  -- %4
      .pure (.symAddr 1 0) [],  -- %5
      .pure .zext32to64 [1]  -- %6
    ],
    term := .jump 36 [0, 6, 5, 1] }

-- Block 35 (%0=x9, %1=x8, %2=x19, %3=x21, %4=x12)
@[expose] def unRLE_obuf_to_output_SMALL_ir_35 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [4]  -- %5
    ],
    term := .condBr (.eqZero32 0) 55 [] 36 [4, 3, 2, 1] }

-- Block 36 (%0=x8, %1=x19, %2=x21, %3=x12)
@[expose] def unRLE_obuf_to_output_SMALL_ir_36 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [3]  -- %4
    ],
    term := .condBr (.neZero32 0) 53 [3, 2, 1] 37 [3, 2] }

-- Block 37 (%0=x19, %1=x21)
@[expose] def unRLE_obuf_to_output_SMALL_ir_37 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const32 0xfa50#32) [],  -- %2
      .pure (.const64 0x444#64) [],  -- %3
      .pure .add64 [3, 0],  -- %4
      .load .W32 false false 0,  -- %5
      .pure .zext32to64 [3],  -- %6
      .pure .add64 [6, 0],  -- %7
      .load .W32 false false 0,  -- %8
      .pure (.const32 0x1#32) [],  -- %9
      .pure .add32 [1, 0],  -- %10
      .pure .sub32 [5, 0],  -- %11
      .pure .subFlags32 [6, 1],  -- %12
      .pure .zext32to64 [7],  -- %13
      .pure .zext32to64 [5]  -- %14
    ],
    term := .condBr (.flags .EQ 2) 55 [] 38 [14, 1, 0, 13, 2] }

-- Block 38 (%0=x19, %1=x27, %2=x22, %3=x21, %4=flags)
@[expose] def unRLE_obuf_to_output_SMALL_ir_38 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .flags],
    ops := [
      .pure (.const32 0x1#32) [],  -- %5
      .pure .zext32to64 [0],  -- %6
      .pure .zext32to64 [1]  -- %7
    ],
    term := .condBr (.flags .GT 3) 56 [1] 39 [7, 0, 6, 5, 4] }

-- Block 39 (%0=x19, %1=x0, %2=x27, %3=x22, %4=x21)
@[expose] def unRLE_obuf_to_output_SMALL_ir_39 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x28#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .load .W32 false false 0,  -- %7
      .pure (.const32 0x86a0#32) [],  -- %8
      .pure (.const64 0x10#64) [],  -- %9
      .pure .add64 [9, 0],  -- %10
      .pure .trunc64to32 [9],  -- %11
      .store .W32 1 0,  -- effect
      .pure (.const32 0xffff#32) [],  -- %12
      .pure .and32 [4, 0],  -- %13
      .pure (.const32 0x10000#32) [],  -- %14
      .pure .or32 [1, 0],  -- %15
      .pure .mul32 [8, 0],  -- %16
      .pure (.const64 0x3c#64) [],  -- %17
      .pure .add64 [17, 0],  -- %18
      .load .X64 false true 0,  -- %19
      .pure .trunc64to32 [0],  -- %20
      .pure (.lsr64Imm 32) [1],  -- %21
      .pure .trunc64to32 [0],  -- %22
      .pure .sub32 [2, 6],  -- %23
      .pure .subFlags32 [3, 7],  -- %24
      .pure (.const64 0xc#64) [],  -- %25
      .pure .add64 [25, 0],  -- %26
      .store .B8 0 4,  -- effect
      .pure .zext32to64 [6],  -- %27
      .pure .zext32to64 [5],  -- %28
      .pure .zext32to64 [12]  -- %29
    ],
    term := .condBr (.flags .CS 5) 56 [28] 40 [29, 2, 27, 26, 25, 1, 0] }

-- Block 40 (%0=x19, %1=x20, %2=x27, %3=x22, %4=x21, %5=x23, %6=x25)
@[expose] def unRLE_obuf_to_output_SMALL_ir_40 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x448#64) [],  -- %7
      .pure .add64 [7, 0],  -- %8
      .pure (.const32 0x0#32) [],  -- %9
      .pure .trunc64to32 [8],  -- %10
      .pure .or32 [1, 0],  -- %11
      .pure .zext32to64 [0],  -- %12
      .call 0 [0, 4] 1,  -- %13
      .pure (.const64 0xc60#64) [],  -- %14
      .pure .add64 [14, 0],  -- %15
      .load .X64 false true 0,  -- %16
      .pure (.lsr64Imm 1) [15],  -- %17
      .pure (.const64 0xc58#64) [],  -- %18
      .pure .add64 [18, 0],  -- %19
      .load .X64 false true 0,  -- %20
      .pure .trunc64to32 [19],  -- %21
      .pure (.ubfm32 30 0) [0],  -- %22
      .pure .trunc64to32 [20],  -- %23
      .pure (.const32 0x1#32) [],  -- %24
      .pure .add32 [1, 0],  -- %25
      .pure .trunc64to32 [23],  -- %26
      .pure .trunc64to32 [23],  -- %27
      .pure .sub32 [1, 0],  -- %28
      .pure .subFlags32 [2, 1],  -- %29
      .pure .add64 [13, 12],  -- %30
      .load .B8 false false 0,  -- %31
      .pure (.shl64Imm 1) [30],  -- %32
      .pure .add64 [12, 0],  -- %33
      .load .H16 false false 0,  -- %34
      .pure (.const64 0x444#64) [],  -- %35
      .pure .add64 [35, 0],  -- %36
      .store .W32 0 11,  -- effect
      .pure .lsr32 [5, 14],  -- %37
      .pure (.const32 0x0#32) [],  -- %38
      .pure .or32 [0, 4],  -- %39
      .pure (.bfm32 16 3) [0, 2],  -- %40
      .pure (.const64 0x3c#64) [],  -- %41
      .pure .add64 [41, 0],  -- %42
      .store .W32 0 2,  -- effect
      .pure .zext32to64 [2],  -- %43
      .pure .zext32to64 [9],  -- %44
      .pure .zext32to64 [19]  -- %45
    ],
    term := .condBr (.flags .EQ 16) 52 [41, 45] 41 [32, 40, 45, 2, 39, 41, 29, 1, 25, 0, 42, 43] }

-- Block 41 (%0=x0, %1=x23, %2=x19, %3=x20, %4=x25, %5=x21, %6=x10, %7=x28, %8=x24, %9=x26, %10=x22, %11=x27)
@[expose] def unRLE_obuf_to_output_SMALL_ir_41 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [11],  -- %12
      .pure (.const32 0xff#32) [],  -- %13
      .pure .and32 [1, 0],  -- %14
      .pure .trunc64to32 [13],  -- %15
      .pure .sub32 [1, 0],  -- %16
      .pure .subFlags32 [2, 1],  -- %17
      .pure .zext32to64 [3]  -- %18
    ],
    term := .condBr (.flags .NE 1) 51 [16, 0, 13] 42 [15, 14, 16, 12, 11, 10, 9, 8, 7, 13, 17] }

-- Block 42 (%0=x20, %1=x25, %2=x19, %3=x10, %4=x28, %5=x24, %6=x26, %7=x22, %8=x27, %9=x21, %10=x23)
@[expose] def unRLE_obuf_to_output_SMALL_ir_42 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [10],  -- %11
      .pure .trunc64to32 [10],  -- %12
      .pure .sub32 [1, 0],  -- %13
      .pure .subFlags32 [2, 1],  -- %14
      .pure (.const32 0x2#32) [],  -- %15
      .pure (.const64 0x10#64) [],  -- %16
      .pure .add64 [14, 0],  -- %17
      .store .W32 0 2  -- effect
    ],
    term := .condBr (.flags .CS 3) 57 [] 43 [15, 17, 14, 13, 12, 11, 10, 9, 8, 7, 16] }

-- Block 43 (%0=x19, %1=x20, %2=x10, %3=x28, %4=x24, %5=x26, %6=x22, %7=x27, %8=x21, %9=x23, %10=x25)
@[expose] def unRLE_obuf_to_output_SMALL_ir_43 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x448#64) [],  -- %11
      .pure .add64 [11, 0],  -- %12
      .pure (.const32 0x0#32) [],  -- %13
      .pure .trunc64to32 [12],  -- %14
      .pure .or32 [1, 0],  -- %15
      .pure .zext32to64 [0],  -- %16
      .call 0 [0, 4] 1,  -- %17
      .pure (.lsr64Imm 1) [16],  -- %18
      .pure .trunc64to32 [15],  -- %19
      .pure (.ubfm32 30 0) [0],  -- %20
      .pure .trunc64to32 [19],  -- %21
      .pure .zext32to64 [0],  -- %22
      .pure (.shl64Imm 1) [0],  -- %23
      .pure .add64 [19, 0],  -- %24
      .load .H16 false false 0,  -- %25
      .pure .trunc64to32 [20],  -- %26
      .pure .trunc64to32 [20],  -- %27
      .pure .sub32 [1, 0],  -- %28
      .pure .subFlags32 [2, 1],  -- %29
      .pure .add64 [27, 11],  -- %30
      .load .B8 false false 0,  -- %31
      .pure (.const32 0x0#32) [],  -- %32
      .pure .or32 [0, 7],  -- %33
      .pure .lsr32 [2, 13],  -- %34
      .pure (.bfm32 16 3) [1, 0],  -- %35
      .pure .trunc64to32 [28],  -- %36
      .pure (.const32 0x2#32) [],  -- %37
      .pure .add32 [1, 0],  -- %38
      .pure (.const64 0x444#64) [],  -- %39
      .pure .add64 [39, 0],  -- %40
      .store .W32 0 2,  -- effect
      .pure (.const64 0x3c#64) [],  -- %41
      .pure .add64 [41, 0],  -- %42
      .store .W32 0 7,  -- effect
      .pure .zext32to64 [7],  -- %43
      .pure .zext32to64 [18]  -- %44
    ],
    term := .condBr (.flags .EQ 15) 52 [36, 44] 44 [27, 35, 44, 1, 34, 36, 42, 0, 40, 37, 38] }

-- Block 44 (%0=x0, %1=x23, %2=x19, %3=x20, %4=x25, %5=x21, %6=slot1, %7=x28, %8=x24, %9=x27, %10=x22)
@[expose] def unRLE_obuf_to_output_SMALL_ir_44 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [10],  -- %11
      .pure (.const32 0xff#32) [],  -- %12
      .pure .and32 [1, 0],  -- %13
      .pure .trunc64to32 [12],  -- %14
      .pure .sub32 [1, 0],  -- %15
      .pure .subFlags32 [2, 1],  -- %16
      .pure .zext32to64 [3]  -- %17
    ],
    term := .condBr (.flags .NE 1) 51 [15, 0, 12] 45 [14, 13, 15, 11, 10, 9, 8, 7, 12, 16] }

-- Block 45 (%0=x20, %1=x25, %2=x19, %3=slot1, %4=x28, %5=x24, %6=x27, %7=x22, %8=x21, %9=x23)
@[expose] def unRLE_obuf_to_output_SMALL_ir_45 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [9],  -- %10
      .pure .trunc64to32 [9],  -- %11
      .pure .sub32 [1, 0],  -- %12
      .pure .subFlags32 [2, 1],  -- %13
      .pure (.const32 0x3#32) [],  -- %14
      .pure (.const64 0x10#64) [],  -- %15
      .pure .add64 [13, 0],  -- %16
      .store .W32 0 2  -- effect
    ],
    term := .condBr (.flags .CS 3) 57 [] 46 [14, 16, 13, 12, 11, 10, 9, 8, 7, 15] }

-- Block 46 (%0=x19, %1=x20, %2=slot1, %3=x28, %4=x24, %5=x27, %6=x22, %7=x21, %8=x23, %9=x25)
@[expose] def unRLE_obuf_to_output_SMALL_ir_46 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x448#64) [],  -- %10
      .pure .add64 [10, 0],  -- %11
      .pure (.const32 0x0#32) [],  -- %12
      .pure .trunc64to32 [11],  -- %13
      .pure .or32 [1, 0],  -- %14
      .pure .zext32to64 [0],  -- %15
      .call 0 [0, 4] 1,  -- %16
      .pure (.lsr64Imm 1) [15],  -- %17
      .pure .trunc64to32 [14],  -- %18
      .pure (.ubfm32 30 0) [0],  -- %19
      .pure .trunc64to32 [18],  -- %20
      .pure .zext32to64 [0],  -- %21
      .pure (.shl64Imm 1) [0],  -- %22
      .pure .add64 [18, 0],  -- %23
      .load .H16 false false 0,  -- %24
      .pure .add64 [22, 7],  -- %25
      .load .B8 false false 0,  -- %26
      .pure (.const32 0x0#32) [],  -- %27
      .pure .or32 [0, 3],  -- %28
      .pure .lsr32 [2, 9],  -- %29
      .pure .trunc64to32 [24],  -- %30
      .pure (.const32 0x2#32) [],  -- %31
      .pure .add32 [1, 0],  -- %32
      .pure .trunc64to32 [26],  -- %33
      .pure .sub32 [1, 0],  -- %34
      .pure .subFlags32 [2, 1],  -- %35
      .pure (.bfm32 16 3) [7, 6],  -- %36
      .pure .trunc64to32 [31],  -- %37
      .pure (.const32 0x3#32) [],  -- %38
      .pure .add32 [1, 0],  -- %39
      .pure (.const64 0x444#64) [],  -- %40
      .pure .add64 [40, 0],  -- %41
      .store .W32 0 2,  -- effect
      .pure (.const64 0x3c#64) [],  -- %42
      .pure .add64 [42, 0],  -- %43
      .store .W32 0 7,  -- effect
      .pure .zext32to64 [7],  -- %44
      .pure .zext32to64 [20]  -- %45
    ],
    term := .condBr (.flags .EQ 10) 52 [38, 45] 47 [29, 37, 45, 1, 36, 38, 43, 0, 41, 40] }

-- Block 47 (%0=x0, %1=x23, %2=x19, %3=x20, %4=x25, %5=x21, %6=slot1, %7=x26, %8=x24, %9=x27)
@[expose] def unRLE_obuf_to_output_SMALL_ir_47 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [9],  -- %10
      .pure (.const32 0xff#32) [],  -- %11
      .pure .and32 [1, 0],  -- %12
      .pure .trunc64to32 [11],  -- %13
      .pure .sub32 [1, 0],  -- %14
      .pure .subFlags32 [2, 1],  -- %15
      .pure .zext32to64 [3]  -- %16
    ],
    term := .condBr (.flags .NE 1) 51 [14, 0, 11] 48 [13, 12, 14, 10, 9, 8, 7, 11] }

-- Block 48 (%0=x20, %1=x25, %2=x19, %3=slot1, %4=x26, %5=x24, %6=x27, %7=x21)
@[expose] def unRLE_obuf_to_output_SMALL_ir_48 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [7],  -- %8
      .pure .trunc64to32 [7],  -- %9
      .pure .sub32 [1, 0],  -- %10
      .pure .subFlags32 [2, 1]  -- %11
    ],
    term := .condBr (.flags .CS 0) 57 [] 49 [9, 11, 8, 7, 6, 5, 10, 4] }

-- Block 49 (%0=x19, %1=x20, %2=slot1, %3=x26, %4=x24, %5=x27, %6=x25, %7=x21)
@[expose] def unRLE_obuf_to_output_SMALL_ir_49 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x448#64) [],  -- %8
      .pure .add64 [8, 0],  -- %9
      .pure (.const32 0x0#32) [],  -- %10
      .pure .trunc64to32 [9],  -- %11
      .pure .or32 [1, 0],  -- %12
      .pure .zext32to64 [0],  -- %13
      .call 0 [0, 4] 1,  -- %14
      .pure (.lsr64Imm 1) [13],  -- %15
      .pure .trunc64to32 [12],  -- %16
      .pure (.ubfm32 30 0) [0],  -- %17
      .pure .trunc64to32 [16],  -- %18
      .pure .zext32to64 [0],  -- %19
      .pure (.shl64Imm 1) [0],  -- %20
      .pure .add64 [16, 0],  -- %21
      .load .H16 false false 0,  -- %22
      .pure .add64 [20, 7],  -- %23
      .load .B8 false false 0,  -- %24
      .pure (.const32 0x0#32) [],  -- %25
      .pure .or32 [0, 3],  -- %26
      .pure .lsr32 [2, 9],  -- %27
      .pure .trunc64to32 [13],  -- %28
      .pure (.const32 0xff#32) [],  -- %29
      .pure .and32 [1, 0],  -- %30
      .pure (.bfm32 16 3) [4, 3],  -- %31
      .pure .trunc64to32 [26],  -- %32
      .pure (.const32 0x4#32) [],  -- %33
      .pure .add32 [1, 0],  -- %34
      .pure (.const64 0x444#64) [],  -- %35
      .pure .add64 [35, 0],  -- %36
      .store .W32 0 2,  -- effect
      .pure (.const32 0x4#32) [],  -- %37
      .pure .add32 [7, 0],  -- %38
      .pure .trunc64to32 [32],  -- %39
      .pure .sub32 [8, 0],  -- %40
      .pure .subFlags32 [9, 1],  -- %41
      .pure (.const64 0x3c#64) [],  -- %42
      .pure .add64 [42, 0],  -- %43
      .store .W32 0 12,  -- effect
      .pure (.const64 0x10#64) [],  -- %44
      .pure .add64 [44, 0],  -- %45
      .store .W32 0 7,  -- effect
      .pure .zext32to64 [14],  -- %46
      .pure .zext32to64 [24]  -- %47
    ],
    term := .condBr (.flags .CS 6) 57 [] 50 [47, 1, 45, 0, 43, 42, 40] }

-- Block 50 (%0=x19, %1=x20, %2=x10, %3=x22, %4=x24, %5=x27, %6=x21)
@[expose] def unRLE_obuf_to_output_SMALL_ir_50 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x448#64) [],  -- %7
      .pure .add64 [7, 0],  -- %8
      .pure (.const32 0x0#32) [],  -- %9
      .pure .trunc64to32 [8],  -- %10
      .pure .or32 [1, 0],  -- %11
      .pure (.const64 0x0#64) [],  -- %12
      .pure .or64 [0, 10],  -- %13
      .pure .zext32to64 [2],  -- %14
      .call 0 [0, 6] 1,  -- %15
      .pure (.lsr64Imm 1) [14],  -- %16
      .pure (.const64 0x40#64) [],  -- %17
      .pure .add64 [17, 0],  -- %18
      .pure .trunc64to32 [3],  -- %19
      .store .W32 1 0,  -- effect
      .pure .trunc64to32 [16],  -- %20
      .pure (.ubfm32 30 0) [0],  -- %21
      .pure .trunc64to32 [20],  -- %22
      .pure .zext32to64 [0],  -- %23
      .pure (.shl64Imm 1) [0],  -- %24
      .pure .add64 [20, 0],  -- %25
      .load .H16 false false 0,  -- %26
      .pure .add64 [13, 10],  -- %27
      .load .B8 false false 0,  -- %28
      .pure .lsr32 [0, 7],  -- %29
      .pure (.bfm32 16 3) [3, 0],  -- %30
      .pure .trunc64to32 [25],  -- %31
      .pure (.const32 0x5#32) [],  -- %32
      .pure .add32 [1, 0],  -- %33
      .pure (.const64 0x444#64) [],  -- %34
      .pure .add64 [34, 0],  -- %35
      .store .W32 0 2,  -- effect
      .pure (.const64 0x3c#64) [],  -- %36
      .pure .add64 [36, 0],  -- %37
      .store .W32 0 7  -- effect
    ],
    term := .jump 52 [31, 37] }

-- Block 51 (%0=x19, %1=x8, %2=x21)
@[expose] def unRLE_obuf_to_output_SMALL_ir_51 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0x40#64) [],  -- %3
      .pure .add64 [3, 0],  -- %4
      .pure .trunc64to32 [3],  -- %5
      .store .W32 1 0  -- effect
    ],
    term := .jump 52 [3, 5] }

-- Block 52 (%0=x21, %1=x19)
@[expose] def unRLE_obuf_to_output_SMALL_ir_52 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x20#64) [],  -- %2
      .pure .add64 [2, 0],  -- %3
      .load .W32 false false 0,  -- %4
      .pure (.symAddr 1 0) []  -- %5
    ],
    term := .condBr (.eqZero32 1) 55 [] 53 [4, 5, 0] }

-- Block 53 (%0=x19, %1=x21, %2=x12)
@[expose] def unRLE_obuf_to_output_SMALL_ir_53 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0xc#64) [],  -- %3
      .pure .add64 [3, 0],  -- %4
      .load .B8 false false 0,  -- %5
      .pure (.const64 0x18#64) [],  -- %6
      .pure .add64 [5, 0],  -- %7
      .load .X64 false true 0,  -- %8
      .store .B8 0 3,  -- effect
      .pure (.const64 0xc70#64) [],  -- %9
      .pure .add64 [9, 0],  -- %10
      .load .W32 false false 0,  -- %11
      .load .X64 false true 11,  -- %12
      .pure (.lsr32Imm 24) [1],  -- %13
      .pure .xor32 [8, 0],  -- %14
      .pure (.const64 0x18#64) [],  -- %15
      .pure .add64 [3, 0],  -- %16
      .load .X64 false true 0,  -- %17
      .pure (.const64 0x24#64) [],  -- %18
      .pure .add64 [6, 0],  -- %19
      .load .W32 false false 0,  -- %20
      .pure .zext32to64 [6],  -- %21
      .pure (.shl64Imm 2) [0],  -- %22
      .pure .add64 [20, 0],  -- %23
      .load .W32 false false 0,  -- %24
      .pure (.const64 0x1#64) [],  -- %25
      .pure .add64 [8, 0],  -- %26
      .pure (.const64 0x18#64) [],  -- %27
      .pure .add64 [15, 0],  -- %28
      .store .X64 0 2,  -- effect
      .pure (.const64 0x20#64) [],  -- %29
      .pure .add64 [17, 0],  -- %30
      .load .W32 false false 0,  -- %31
      .pure (.shl32Imm 8) [20],  -- %32
      .pure .xor32 [8, 0],  -- %33
      .pure (.const64 0x10#64) [],  -- %34
      .pure .add64 [34, 0],  -- %35
      .load .W32 false false 0,  -- %36
      .pure (.const32 0x1#32) [],  -- %37
      .pure .sub32 [1, 0],  -- %38
      .pure (.const64 0xc70#64) [],  -- %39
      .pure .add64 [39, 0],  -- %40
      .store .W32 0 7,  -- effect
      .pure (.const32 0x1#32) [],  -- %41
      .pure .sub32 [10, 0],  -- %42
      .pure (.const32 0x1#32) [],  -- %43
      .pure .add32 [23, 0],  -- %44
      .pure .addFlags32 [24, 1],  -- %45
      .pure (.const64 0x10#64) [],  -- %46
      .pure .add64 [46, 0],  -- %47
      .store .W32 0 9,  -- effect
      .pure .zext32to64 [5],  -- %48
      .pure .zext32to64 [4],  -- %49
      .pure (.shl64Imm 32) [0],  -- %50
      .pure .or64 [2, 0],  -- %51
      .pure (.const64 0x20#64) [],  -- %52
      .pure .add64 [40, 0],  -- %53
      .store .X64 0 2,  -- effect
      .pure .zext32to64 [11],  -- %54
      .pure .zext32to64 [16],  -- %55
      .pure .zext32to64 [13],  -- %56
      .pure .zext32to64 [18]  -- %57
    ],
    term := .condBr (.flags .CC 12) 35 [3, 2, 57, 45, 55] 54 [45, 1, 0, 57, 55] }

-- Block 54 (%0=x21, %1=x9, %2=x8, %3=x19, %4=x12)
@[expose] def unRLE_obuf_to_output_SMALL_ir_54 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x28#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .load .W32 false false 0,  -- %7
      .pure (.const32 0x1#32) [],  -- %8
      .pure .add32 [1, 0],  -- %9
      .pure (.const64 0x28#64) [],  -- %10
      .pure .add64 [10, 0],  -- %11
      .store .W32 0 2  -- effect
    ],
    term := .jump 35 [10, 9, 8, 11, 7] }

-- Block 55 (no params)
@[expose] def unRLE_obuf_to_output_SMALL_ir_55 : BasicBlock :=
  { params := [],
    ops := [
      .pure (.const32 0x0#32) [],  -- %0
      .pure (.const32 0x0#32) [],  -- %1
      .pure .or32 [1, 0],  -- %2
      .pure .zext32to64 [0]  -- %3
    ],
    term := .jump 56 [0] }

-- Block 56 (%0=x0)
@[expose] def unRLE_obuf_to_output_SMALL_ir_56 : BasicBlock :=
  { params := [.i64],
    ops := [
    ],
    term := .ret [0] }

-- Block 57 (no params)
@[expose] def unRLE_obuf_to_output_SMALL_ir_57 : BasicBlock :=
  { params := [],
    ops := [
      .pure (.const32 0x1#32) [],  -- %0
      .pure .zext32to64 [0]  -- %1
    ],
    term := .jump 56 [0] }

@[expose] def unRLE_obuf_to_output_SMALLIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64],
    retTys := [.i64],
    allocas := [],
    blocks := (List.append (List.append [unRLE_obuf_to_output_SMALL_ir_0, unRLE_obuf_to_output_SMALL_ir_1, unRLE_obuf_to_output_SMALL_ir_2, unRLE_obuf_to_output_SMALL_ir_3, unRLE_obuf_to_output_SMALL_ir_4, unRLE_obuf_to_output_SMALL_ir_5, unRLE_obuf_to_output_SMALL_ir_6, unRLE_obuf_to_output_SMALL_ir_7, unRLE_obuf_to_output_SMALL_ir_8, unRLE_obuf_to_output_SMALL_ir_9, unRLE_obuf_to_output_SMALL_ir_10, unRLE_obuf_to_output_SMALL_ir_11, unRLE_obuf_to_output_SMALL_ir_12, unRLE_obuf_to_output_SMALL_ir_13] [unRLE_obuf_to_output_SMALL_ir_14, unRLE_obuf_to_output_SMALL_ir_15, unRLE_obuf_to_output_SMALL_ir_16, unRLE_obuf_to_output_SMALL_ir_17, unRLE_obuf_to_output_SMALL_ir_18, unRLE_obuf_to_output_SMALL_ir_19, unRLE_obuf_to_output_SMALL_ir_20, unRLE_obuf_to_output_SMALL_ir_21, unRLE_obuf_to_output_SMALL_ir_22, unRLE_obuf_to_output_SMALL_ir_23, unRLE_obuf_to_output_SMALL_ir_24, unRLE_obuf_to_output_SMALL_ir_25, unRLE_obuf_to_output_SMALL_ir_26, unRLE_obuf_to_output_SMALL_ir_27, unRLE_obuf_to_output_SMALL_ir_28]) (List.append [unRLE_obuf_to_output_SMALL_ir_29, unRLE_obuf_to_output_SMALL_ir_30, unRLE_obuf_to_output_SMALL_ir_31, unRLE_obuf_to_output_SMALL_ir_32, unRLE_obuf_to_output_SMALL_ir_33, unRLE_obuf_to_output_SMALL_ir_34, unRLE_obuf_to_output_SMALL_ir_35, unRLE_obuf_to_output_SMALL_ir_36, unRLE_obuf_to_output_SMALL_ir_37, unRLE_obuf_to_output_SMALL_ir_38, unRLE_obuf_to_output_SMALL_ir_39, unRLE_obuf_to_output_SMALL_ir_40, unRLE_obuf_to_output_SMALL_ir_41, unRLE_obuf_to_output_SMALL_ir_42] [unRLE_obuf_to_output_SMALL_ir_43, unRLE_obuf_to_output_SMALL_ir_44, unRLE_obuf_to_output_SMALL_ir_45, unRLE_obuf_to_output_SMALL_ir_46, unRLE_obuf_to_output_SMALL_ir_47, unRLE_obuf_to_output_SMALL_ir_48, unRLE_obuf_to_output_SMALL_ir_49, unRLE_obuf_to_output_SMALL_ir_50, unRLE_obuf_to_output_SMALL_ir_51, unRLE_obuf_to_output_SMALL_ir_52, unRLE_obuf_to_output_SMALL_ir_53, unRLE_obuf_to_output_SMALL_ir_54, unRLE_obuf_to_output_SMALL_ir_55, unRLE_obuf_to_output_SMALL_ir_56, unRLE_obuf_to_output_SMALL_ir_57])) }

private def unRLE_obuf_to_output_SMALLBlockOffs : List Nat := (List.append (List.append [0, 52, 56, 72, 76, 80, 104, 112, 148, 208, 240, 264, 288, 304] [360, 392, 416, 440, 456, 508, 540, 568, 592, 600, 652, 684, 732, 788, 820]) (List.append [856, 860, 876, 960, 976, 980, 996, 1000, 1004, 1028, 1036, 1072, 1140, 1152] [1168, 1236, 1248, 1264, 1332, 1344, 1352, 1428, 1488, 1492, 1508, 1592, 1608, 1612, 1644]))

private def unRLE_obuf_to_output_SMALLChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  (List.append (List.append [([], unRLE_obuf_to_output_SMALL_blkBytes_0), ([], unRLE_obuf_to_output_SMALL_blkBytes_1), ([], unRLE_obuf_to_output_SMALL_blkBytes_2), ([], unRLE_obuf_to_output_SMALL_blkBytes_3), ([], unRLE_obuf_to_output_SMALL_blkBytes_4), ([], unRLE_obuf_to_output_SMALL_blkBytes_5), ([], unRLE_obuf_to_output_SMALL_blkBytes_6), ([], unRLE_obuf_to_output_SMALL_blkBytes_7), ([], unRLE_obuf_to_output_SMALL_blkBytes_8), ([], unRLE_obuf_to_output_SMALL_blkBytes_9), ([], unRLE_obuf_to_output_SMALL_blkBytes_10), ([], unRLE_obuf_to_output_SMALL_blkBytes_11), ([], unRLE_obuf_to_output_SMALL_blkBytes_12), ([], unRLE_obuf_to_output_SMALL_blkBytes_13)] [([], unRLE_obuf_to_output_SMALL_blkBytes_14), ([], unRLE_obuf_to_output_SMALL_blkBytes_15), ([], unRLE_obuf_to_output_SMALL_blkBytes_16), ([], unRLE_obuf_to_output_SMALL_blkBytes_17), ([], unRLE_obuf_to_output_SMALL_blkBytes_18), ([], unRLE_obuf_to_output_SMALL_blkBytes_19), ([], unRLE_obuf_to_output_SMALL_blkBytes_20), ([], unRLE_obuf_to_output_SMALL_blkBytes_21), ([], unRLE_obuf_to_output_SMALL_blkBytes_22), ([], unRLE_obuf_to_output_SMALL_blkBytes_23), ([], unRLE_obuf_to_output_SMALL_blkBytes_24), ([], unRLE_obuf_to_output_SMALL_blkBytes_25), ([], unRLE_obuf_to_output_SMALL_blkBytes_26), ([], unRLE_obuf_to_output_SMALL_blkBytes_27), ([], unRLE_obuf_to_output_SMALL_blkBytes_28)]) (List.append [([], unRLE_obuf_to_output_SMALL_blkBytes_29), ([], unRLE_obuf_to_output_SMALL_blkBytes_30), ([], unRLE_obuf_to_output_SMALL_blkBytes_31), ([], unRLE_obuf_to_output_SMALL_blkBytes_32), ([], unRLE_obuf_to_output_SMALL_blkBytes_33), ([], unRLE_obuf_to_output_SMALL_blkBytes_34), ([], unRLE_obuf_to_output_SMALL_blkBytes_35), ([], unRLE_obuf_to_output_SMALL_blkBytes_36), ([], unRLE_obuf_to_output_SMALL_blkBytes_37), ([], unRLE_obuf_to_output_SMALL_blkBytes_38), ([], unRLE_obuf_to_output_SMALL_blkBytes_39), ([], unRLE_obuf_to_output_SMALL_blkBytes_40), ([], unRLE_obuf_to_output_SMALL_blkBytes_41), ([], unRLE_obuf_to_output_SMALL_blkBytes_42)] [([], unRLE_obuf_to_output_SMALL_blkBytes_43), ([], unRLE_obuf_to_output_SMALL_blkBytes_44), ([], unRLE_obuf_to_output_SMALL_blkBytes_45), ([], unRLE_obuf_to_output_SMALL_blkBytes_46), ([], unRLE_obuf_to_output_SMALL_blkBytes_47), ([], unRLE_obuf_to_output_SMALL_blkBytes_48), ([], unRLE_obuf_to_output_SMALL_blkBytes_49), ([], unRLE_obuf_to_output_SMALL_blkBytes_50), ([], unRLE_obuf_to_output_SMALL_blkBytes_51), ([], unRLE_obuf_to_output_SMALL_blkBytes_52), ([], unRLE_obuf_to_output_SMALL_blkBytes_53), ([], unRLE_obuf_to_output_SMALL_blkBytes_54), ([], unRLE_obuf_to_output_SMALL_blkBytes_55), ([], unRLE_obuf_to_output_SMALL_blkBytes_56), ([], unRLE_obuf_to_output_SMALL_blkBytes_57)]))

private def unRLE_obuf_to_output_SMALLTail : List (BitVec 8) := []

private theorem unRLE_obuf_to_output_SMALL_meta_ok :
    checkFnCertMeta unRLE_obuf_to_output_SMALLAtom unRLE_obuf_to_output_SMALLMachCFG unRLE_obuf_to_output_SMALLHints unRLE_obuf_to_output_SMALLIR unRLE_obuf_to_output_SMALLChunks unRLE_obuf_to_output_SMALLTail unRLE_obuf_to_output_SMALLBlockOffs = true := by
  decide +kernel

private theorem unRLE_obuf_to_output_SMALL_blk0_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_SMALLAtom.relocs unRLE_obuf_to_output_SMALL_blkBytes_0 unRLE_obuf_to_output_SMALL_blk_0 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk0_lift :
    (liftFnBlockFast unRLE_obuf_to_output_SMALLBlockOffs unRLE_obuf_to_output_SMALLHints 0 unRLE_obuf_to_output_SMALL_blk_0 == some unRLE_obuf_to_output_SMALL_ir_0) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk1_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_SMALLAtom.relocs unRLE_obuf_to_output_SMALL_blkBytes_1 unRLE_obuf_to_output_SMALL_blk_1 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk1_lift :
    (liftFnBlockFast unRLE_obuf_to_output_SMALLBlockOffs unRLE_obuf_to_output_SMALLHints 1 unRLE_obuf_to_output_SMALL_blk_1 == some unRLE_obuf_to_output_SMALL_ir_1) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk2_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_SMALLAtom.relocs unRLE_obuf_to_output_SMALL_blkBytes_2 unRLE_obuf_to_output_SMALL_blk_2 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk2_lift :
    (liftFnBlockFast unRLE_obuf_to_output_SMALLBlockOffs unRLE_obuf_to_output_SMALLHints 2 unRLE_obuf_to_output_SMALL_blk_2 == some unRLE_obuf_to_output_SMALL_ir_2) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk3_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_SMALLAtom.relocs unRLE_obuf_to_output_SMALL_blkBytes_3 unRLE_obuf_to_output_SMALL_blk_3 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk3_lift :
    (liftFnBlockFast unRLE_obuf_to_output_SMALLBlockOffs unRLE_obuf_to_output_SMALLHints 3 unRLE_obuf_to_output_SMALL_blk_3 == some unRLE_obuf_to_output_SMALL_ir_3) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk4_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_SMALLAtom.relocs unRLE_obuf_to_output_SMALL_blkBytes_4 unRLE_obuf_to_output_SMALL_blk_4 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk4_lift :
    (liftFnBlockFast unRLE_obuf_to_output_SMALLBlockOffs unRLE_obuf_to_output_SMALLHints 4 unRLE_obuf_to_output_SMALL_blk_4 == some unRLE_obuf_to_output_SMALL_ir_4) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk5_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_SMALLAtom.relocs unRLE_obuf_to_output_SMALL_blkBytes_5 unRLE_obuf_to_output_SMALL_blk_5 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk5_lift :
    (liftFnBlockFast unRLE_obuf_to_output_SMALLBlockOffs unRLE_obuf_to_output_SMALLHints 5 unRLE_obuf_to_output_SMALL_blk_5 == some unRLE_obuf_to_output_SMALL_ir_5) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk6_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_SMALLAtom.relocs unRLE_obuf_to_output_SMALL_blkBytes_6 unRLE_obuf_to_output_SMALL_blk_6 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk6_lift :
    (liftFnBlockFast unRLE_obuf_to_output_SMALLBlockOffs unRLE_obuf_to_output_SMALLHints 6 unRLE_obuf_to_output_SMALL_blk_6 == some unRLE_obuf_to_output_SMALL_ir_6) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk7_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_SMALLAtom.relocs unRLE_obuf_to_output_SMALL_blkBytes_7 unRLE_obuf_to_output_SMALL_blk_7 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk7_lift :
    (liftFnBlockFast unRLE_obuf_to_output_SMALLBlockOffs unRLE_obuf_to_output_SMALLHints 7 unRLE_obuf_to_output_SMALL_blk_7 == some unRLE_obuf_to_output_SMALL_ir_7) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk8_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_SMALLAtom.relocs unRLE_obuf_to_output_SMALL_blkBytes_8 unRLE_obuf_to_output_SMALL_blk_8 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk8_lift :
    (liftFnBlockFast unRLE_obuf_to_output_SMALLBlockOffs unRLE_obuf_to_output_SMALLHints 8 unRLE_obuf_to_output_SMALL_blk_8 == some unRLE_obuf_to_output_SMALL_ir_8) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk9_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_SMALLAtom.relocs unRLE_obuf_to_output_SMALL_blkBytes_9 unRLE_obuf_to_output_SMALL_blk_9 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk9_lift :
    (liftFnBlockFast unRLE_obuf_to_output_SMALLBlockOffs unRLE_obuf_to_output_SMALLHints 9 unRLE_obuf_to_output_SMALL_blk_9 == some unRLE_obuf_to_output_SMALL_ir_9) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk10_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_SMALLAtom.relocs unRLE_obuf_to_output_SMALL_blkBytes_10 unRLE_obuf_to_output_SMALL_blk_10 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk10_lift :
    (liftFnBlockFast unRLE_obuf_to_output_SMALLBlockOffs unRLE_obuf_to_output_SMALLHints 10 unRLE_obuf_to_output_SMALL_blk_10 == some unRLE_obuf_to_output_SMALL_ir_10) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk11_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_SMALLAtom.relocs unRLE_obuf_to_output_SMALL_blkBytes_11 unRLE_obuf_to_output_SMALL_blk_11 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk11_lift :
    (liftFnBlockFast unRLE_obuf_to_output_SMALLBlockOffs unRLE_obuf_to_output_SMALLHints 11 unRLE_obuf_to_output_SMALL_blk_11 == some unRLE_obuf_to_output_SMALL_ir_11) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk12_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_SMALLAtom.relocs unRLE_obuf_to_output_SMALL_blkBytes_12 unRLE_obuf_to_output_SMALL_blk_12 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk12_lift :
    (liftFnBlockFast unRLE_obuf_to_output_SMALLBlockOffs unRLE_obuf_to_output_SMALLHints 12 unRLE_obuf_to_output_SMALL_blk_12 == some unRLE_obuf_to_output_SMALL_ir_12) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk13_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_SMALLAtom.relocs unRLE_obuf_to_output_SMALL_blkBytes_13 unRLE_obuf_to_output_SMALL_blk_13 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk13_lift :
    (liftFnBlockFast unRLE_obuf_to_output_SMALLBlockOffs unRLE_obuf_to_output_SMALLHints 13 unRLE_obuf_to_output_SMALL_blk_13 == some unRLE_obuf_to_output_SMALL_ir_13) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk14_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_SMALLAtom.relocs unRLE_obuf_to_output_SMALL_blkBytes_14 unRLE_obuf_to_output_SMALL_blk_14 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk14_lift :
    (liftFnBlockFast unRLE_obuf_to_output_SMALLBlockOffs unRLE_obuf_to_output_SMALLHints 14 unRLE_obuf_to_output_SMALL_blk_14 == some unRLE_obuf_to_output_SMALL_ir_14) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk15_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_SMALLAtom.relocs unRLE_obuf_to_output_SMALL_blkBytes_15 unRLE_obuf_to_output_SMALL_blk_15 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk15_lift :
    (liftFnBlockFast unRLE_obuf_to_output_SMALLBlockOffs unRLE_obuf_to_output_SMALLHints 15 unRLE_obuf_to_output_SMALL_blk_15 == some unRLE_obuf_to_output_SMALL_ir_15) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk16_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_SMALLAtom.relocs unRLE_obuf_to_output_SMALL_blkBytes_16 unRLE_obuf_to_output_SMALL_blk_16 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk16_lift :
    (liftFnBlockFast unRLE_obuf_to_output_SMALLBlockOffs unRLE_obuf_to_output_SMALLHints 16 unRLE_obuf_to_output_SMALL_blk_16 == some unRLE_obuf_to_output_SMALL_ir_16) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk17_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_SMALLAtom.relocs unRLE_obuf_to_output_SMALL_blkBytes_17 unRLE_obuf_to_output_SMALL_blk_17 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk17_lift :
    (liftFnBlockFast unRLE_obuf_to_output_SMALLBlockOffs unRLE_obuf_to_output_SMALLHints 17 unRLE_obuf_to_output_SMALL_blk_17 == some unRLE_obuf_to_output_SMALL_ir_17) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk18_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_SMALLAtom.relocs unRLE_obuf_to_output_SMALL_blkBytes_18 unRLE_obuf_to_output_SMALL_blk_18 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk18_lift :
    (liftFnBlockFast unRLE_obuf_to_output_SMALLBlockOffs unRLE_obuf_to_output_SMALLHints 18 unRLE_obuf_to_output_SMALL_blk_18 == some unRLE_obuf_to_output_SMALL_ir_18) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk19_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_SMALLAtom.relocs unRLE_obuf_to_output_SMALL_blkBytes_19 unRLE_obuf_to_output_SMALL_blk_19 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk19_lift :
    (liftFnBlockFast unRLE_obuf_to_output_SMALLBlockOffs unRLE_obuf_to_output_SMALLHints 19 unRLE_obuf_to_output_SMALL_blk_19 == some unRLE_obuf_to_output_SMALL_ir_19) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk20_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_SMALLAtom.relocs unRLE_obuf_to_output_SMALL_blkBytes_20 unRLE_obuf_to_output_SMALL_blk_20 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk20_lift :
    (liftFnBlockFast unRLE_obuf_to_output_SMALLBlockOffs unRLE_obuf_to_output_SMALLHints 20 unRLE_obuf_to_output_SMALL_blk_20 == some unRLE_obuf_to_output_SMALL_ir_20) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk21_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_SMALLAtom.relocs unRLE_obuf_to_output_SMALL_blkBytes_21 unRLE_obuf_to_output_SMALL_blk_21 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk21_lift :
    (liftFnBlockFast unRLE_obuf_to_output_SMALLBlockOffs unRLE_obuf_to_output_SMALLHints 21 unRLE_obuf_to_output_SMALL_blk_21 == some unRLE_obuf_to_output_SMALL_ir_21) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk22_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_SMALLAtom.relocs unRLE_obuf_to_output_SMALL_blkBytes_22 unRLE_obuf_to_output_SMALL_blk_22 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk22_lift :
    (liftFnBlockFast unRLE_obuf_to_output_SMALLBlockOffs unRLE_obuf_to_output_SMALLHints 22 unRLE_obuf_to_output_SMALL_blk_22 == some unRLE_obuf_to_output_SMALL_ir_22) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk23_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_SMALLAtom.relocs unRLE_obuf_to_output_SMALL_blkBytes_23 unRLE_obuf_to_output_SMALL_blk_23 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk23_lift :
    (liftFnBlockFast unRLE_obuf_to_output_SMALLBlockOffs unRLE_obuf_to_output_SMALLHints 23 unRLE_obuf_to_output_SMALL_blk_23 == some unRLE_obuf_to_output_SMALL_ir_23) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk24_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_SMALLAtom.relocs unRLE_obuf_to_output_SMALL_blkBytes_24 unRLE_obuf_to_output_SMALL_blk_24 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk24_lift :
    (liftFnBlockFast unRLE_obuf_to_output_SMALLBlockOffs unRLE_obuf_to_output_SMALLHints 24 unRLE_obuf_to_output_SMALL_blk_24 == some unRLE_obuf_to_output_SMALL_ir_24) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk25_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_SMALLAtom.relocs unRLE_obuf_to_output_SMALL_blkBytes_25 unRLE_obuf_to_output_SMALL_blk_25 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk25_lift :
    (liftFnBlockFast unRLE_obuf_to_output_SMALLBlockOffs unRLE_obuf_to_output_SMALLHints 25 unRLE_obuf_to_output_SMALL_blk_25 == some unRLE_obuf_to_output_SMALL_ir_25) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk26_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_SMALLAtom.relocs unRLE_obuf_to_output_SMALL_blkBytes_26 unRLE_obuf_to_output_SMALL_blk_26 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk26_lift :
    (liftFnBlockFast unRLE_obuf_to_output_SMALLBlockOffs unRLE_obuf_to_output_SMALLHints 26 unRLE_obuf_to_output_SMALL_blk_26 == some unRLE_obuf_to_output_SMALL_ir_26) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk27_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_SMALLAtom.relocs unRLE_obuf_to_output_SMALL_blkBytes_27 unRLE_obuf_to_output_SMALL_blk_27 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk27_lift :
    (liftFnBlockFast unRLE_obuf_to_output_SMALLBlockOffs unRLE_obuf_to_output_SMALLHints 27 unRLE_obuf_to_output_SMALL_blk_27 == some unRLE_obuf_to_output_SMALL_ir_27) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk28_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_SMALLAtom.relocs unRLE_obuf_to_output_SMALL_blkBytes_28 unRLE_obuf_to_output_SMALL_blk_28 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk28_lift :
    (liftFnBlockFast unRLE_obuf_to_output_SMALLBlockOffs unRLE_obuf_to_output_SMALLHints 28 unRLE_obuf_to_output_SMALL_blk_28 == some unRLE_obuf_to_output_SMALL_ir_28) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk29_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_SMALLAtom.relocs unRLE_obuf_to_output_SMALL_blkBytes_29 unRLE_obuf_to_output_SMALL_blk_29 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk29_lift :
    (liftFnBlockFast unRLE_obuf_to_output_SMALLBlockOffs unRLE_obuf_to_output_SMALLHints 29 unRLE_obuf_to_output_SMALL_blk_29 == some unRLE_obuf_to_output_SMALL_ir_29) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk30_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_SMALLAtom.relocs unRLE_obuf_to_output_SMALL_blkBytes_30 unRLE_obuf_to_output_SMALL_blk_30 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk30_lift :
    (liftFnBlockFast unRLE_obuf_to_output_SMALLBlockOffs unRLE_obuf_to_output_SMALLHints 30 unRLE_obuf_to_output_SMALL_blk_30 == some unRLE_obuf_to_output_SMALL_ir_30) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk31_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_SMALLAtom.relocs unRLE_obuf_to_output_SMALL_blkBytes_31 unRLE_obuf_to_output_SMALL_blk_31 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk31_lift :
    (liftFnBlockFast unRLE_obuf_to_output_SMALLBlockOffs unRLE_obuf_to_output_SMALLHints 31 unRLE_obuf_to_output_SMALL_blk_31 == some unRLE_obuf_to_output_SMALL_ir_31) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk32_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_SMALLAtom.relocs unRLE_obuf_to_output_SMALL_blkBytes_32 unRLE_obuf_to_output_SMALL_blk_32 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk32_lift :
    (liftFnBlockFast unRLE_obuf_to_output_SMALLBlockOffs unRLE_obuf_to_output_SMALLHints 32 unRLE_obuf_to_output_SMALL_blk_32 == some unRLE_obuf_to_output_SMALL_ir_32) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk33_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_SMALLAtom.relocs unRLE_obuf_to_output_SMALL_blkBytes_33 unRLE_obuf_to_output_SMALL_blk_33 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk33_lift :
    (liftFnBlockFast unRLE_obuf_to_output_SMALLBlockOffs unRLE_obuf_to_output_SMALLHints 33 unRLE_obuf_to_output_SMALL_blk_33 == some unRLE_obuf_to_output_SMALL_ir_33) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk34_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_SMALLAtom.relocs unRLE_obuf_to_output_SMALL_blkBytes_34 unRLE_obuf_to_output_SMALL_blk_34 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk34_lift :
    (liftFnBlockFast unRLE_obuf_to_output_SMALLBlockOffs unRLE_obuf_to_output_SMALLHints 34 unRLE_obuf_to_output_SMALL_blk_34 == some unRLE_obuf_to_output_SMALL_ir_34) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk35_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_SMALLAtom.relocs unRLE_obuf_to_output_SMALL_blkBytes_35 unRLE_obuf_to_output_SMALL_blk_35 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk35_lift :
    (liftFnBlockFast unRLE_obuf_to_output_SMALLBlockOffs unRLE_obuf_to_output_SMALLHints 35 unRLE_obuf_to_output_SMALL_blk_35 == some unRLE_obuf_to_output_SMALL_ir_35) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk36_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_SMALLAtom.relocs unRLE_obuf_to_output_SMALL_blkBytes_36 unRLE_obuf_to_output_SMALL_blk_36 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk36_lift :
    (liftFnBlockFast unRLE_obuf_to_output_SMALLBlockOffs unRLE_obuf_to_output_SMALLHints 36 unRLE_obuf_to_output_SMALL_blk_36 == some unRLE_obuf_to_output_SMALL_ir_36) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk37_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_SMALLAtom.relocs unRLE_obuf_to_output_SMALL_blkBytes_37 unRLE_obuf_to_output_SMALL_blk_37 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk37_lift :
    (liftFnBlockFast unRLE_obuf_to_output_SMALLBlockOffs unRLE_obuf_to_output_SMALLHints 37 unRLE_obuf_to_output_SMALL_blk_37 == some unRLE_obuf_to_output_SMALL_ir_37) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk38_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_SMALLAtom.relocs unRLE_obuf_to_output_SMALL_blkBytes_38 unRLE_obuf_to_output_SMALL_blk_38 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk38_lift :
    (liftFnBlockFast unRLE_obuf_to_output_SMALLBlockOffs unRLE_obuf_to_output_SMALLHints 38 unRLE_obuf_to_output_SMALL_blk_38 == some unRLE_obuf_to_output_SMALL_ir_38) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk39_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_SMALLAtom.relocs unRLE_obuf_to_output_SMALL_blkBytes_39 unRLE_obuf_to_output_SMALL_blk_39 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk39_lift :
    (liftFnBlockFast unRLE_obuf_to_output_SMALLBlockOffs unRLE_obuf_to_output_SMALLHints 39 unRLE_obuf_to_output_SMALL_blk_39 == some unRLE_obuf_to_output_SMALL_ir_39) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk40_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_SMALLAtom.relocs unRLE_obuf_to_output_SMALL_blkBytes_40 unRLE_obuf_to_output_SMALL_blk_40 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk40_lift :
    (liftFnBlockFast unRLE_obuf_to_output_SMALLBlockOffs unRLE_obuf_to_output_SMALLHints 40 unRLE_obuf_to_output_SMALL_blk_40 == some unRLE_obuf_to_output_SMALL_ir_40) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk41_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_SMALLAtom.relocs unRLE_obuf_to_output_SMALL_blkBytes_41 unRLE_obuf_to_output_SMALL_blk_41 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk41_lift :
    (liftFnBlockFast unRLE_obuf_to_output_SMALLBlockOffs unRLE_obuf_to_output_SMALLHints 41 unRLE_obuf_to_output_SMALL_blk_41 == some unRLE_obuf_to_output_SMALL_ir_41) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk42_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_SMALLAtom.relocs unRLE_obuf_to_output_SMALL_blkBytes_42 unRLE_obuf_to_output_SMALL_blk_42 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk42_lift :
    (liftFnBlockFast unRLE_obuf_to_output_SMALLBlockOffs unRLE_obuf_to_output_SMALLHints 42 unRLE_obuf_to_output_SMALL_blk_42 == some unRLE_obuf_to_output_SMALL_ir_42) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk43_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_SMALLAtom.relocs unRLE_obuf_to_output_SMALL_blkBytes_43 unRLE_obuf_to_output_SMALL_blk_43 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk43_lift :
    (liftFnBlockFast unRLE_obuf_to_output_SMALLBlockOffs unRLE_obuf_to_output_SMALLHints 43 unRLE_obuf_to_output_SMALL_blk_43 == some unRLE_obuf_to_output_SMALL_ir_43) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk44_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_SMALLAtom.relocs unRLE_obuf_to_output_SMALL_blkBytes_44 unRLE_obuf_to_output_SMALL_blk_44 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk44_lift :
    (liftFnBlockFast unRLE_obuf_to_output_SMALLBlockOffs unRLE_obuf_to_output_SMALLHints 44 unRLE_obuf_to_output_SMALL_blk_44 == some unRLE_obuf_to_output_SMALL_ir_44) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk45_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_SMALLAtom.relocs unRLE_obuf_to_output_SMALL_blkBytes_45 unRLE_obuf_to_output_SMALL_blk_45 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk45_lift :
    (liftFnBlockFast unRLE_obuf_to_output_SMALLBlockOffs unRLE_obuf_to_output_SMALLHints 45 unRLE_obuf_to_output_SMALL_blk_45 == some unRLE_obuf_to_output_SMALL_ir_45) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk46_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_SMALLAtom.relocs unRLE_obuf_to_output_SMALL_blkBytes_46 unRLE_obuf_to_output_SMALL_blk_46 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk46_lift :
    (liftFnBlockFast unRLE_obuf_to_output_SMALLBlockOffs unRLE_obuf_to_output_SMALLHints 46 unRLE_obuf_to_output_SMALL_blk_46 == some unRLE_obuf_to_output_SMALL_ir_46) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk47_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_SMALLAtom.relocs unRLE_obuf_to_output_SMALL_blkBytes_47 unRLE_obuf_to_output_SMALL_blk_47 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk47_lift :
    (liftFnBlockFast unRLE_obuf_to_output_SMALLBlockOffs unRLE_obuf_to_output_SMALLHints 47 unRLE_obuf_to_output_SMALL_blk_47 == some unRLE_obuf_to_output_SMALL_ir_47) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk48_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_SMALLAtom.relocs unRLE_obuf_to_output_SMALL_blkBytes_48 unRLE_obuf_to_output_SMALL_blk_48 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk48_lift :
    (liftFnBlockFast unRLE_obuf_to_output_SMALLBlockOffs unRLE_obuf_to_output_SMALLHints 48 unRLE_obuf_to_output_SMALL_blk_48 == some unRLE_obuf_to_output_SMALL_ir_48) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk49_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_SMALLAtom.relocs unRLE_obuf_to_output_SMALL_blkBytes_49 unRLE_obuf_to_output_SMALL_blk_49 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk49_lift :
    (liftFnBlockFast unRLE_obuf_to_output_SMALLBlockOffs unRLE_obuf_to_output_SMALLHints 49 unRLE_obuf_to_output_SMALL_blk_49 == some unRLE_obuf_to_output_SMALL_ir_49) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk50_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_SMALLAtom.relocs unRLE_obuf_to_output_SMALL_blkBytes_50 unRLE_obuf_to_output_SMALL_blk_50 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk50_lift :
    (liftFnBlockFast unRLE_obuf_to_output_SMALLBlockOffs unRLE_obuf_to_output_SMALLHints 50 unRLE_obuf_to_output_SMALL_blk_50 == some unRLE_obuf_to_output_SMALL_ir_50) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk51_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_SMALLAtom.relocs unRLE_obuf_to_output_SMALL_blkBytes_51 unRLE_obuf_to_output_SMALL_blk_51 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk51_lift :
    (liftFnBlockFast unRLE_obuf_to_output_SMALLBlockOffs unRLE_obuf_to_output_SMALLHints 51 unRLE_obuf_to_output_SMALL_blk_51 == some unRLE_obuf_to_output_SMALL_ir_51) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk52_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_SMALLAtom.relocs unRLE_obuf_to_output_SMALL_blkBytes_52 unRLE_obuf_to_output_SMALL_blk_52 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk52_lift :
    (liftFnBlockFast unRLE_obuf_to_output_SMALLBlockOffs unRLE_obuf_to_output_SMALLHints 52 unRLE_obuf_to_output_SMALL_blk_52 == some unRLE_obuf_to_output_SMALL_ir_52) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk53_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_SMALLAtom.relocs unRLE_obuf_to_output_SMALL_blkBytes_53 unRLE_obuf_to_output_SMALL_blk_53 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk53_lift :
    (liftFnBlockFast unRLE_obuf_to_output_SMALLBlockOffs unRLE_obuf_to_output_SMALLHints 53 unRLE_obuf_to_output_SMALL_blk_53 == some unRLE_obuf_to_output_SMALL_ir_53) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk54_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_SMALLAtom.relocs unRLE_obuf_to_output_SMALL_blkBytes_54 unRLE_obuf_to_output_SMALL_blk_54 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk54_lift :
    (liftFnBlockFast unRLE_obuf_to_output_SMALLBlockOffs unRLE_obuf_to_output_SMALLHints 54 unRLE_obuf_to_output_SMALL_blk_54 == some unRLE_obuf_to_output_SMALL_ir_54) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk55_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_SMALLAtom.relocs unRLE_obuf_to_output_SMALL_blkBytes_55 unRLE_obuf_to_output_SMALL_blk_55 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk55_lift :
    (liftFnBlockFast unRLE_obuf_to_output_SMALLBlockOffs unRLE_obuf_to_output_SMALLHints 55 unRLE_obuf_to_output_SMALL_blk_55 == some unRLE_obuf_to_output_SMALL_ir_55) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk56_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_SMALLAtom.relocs unRLE_obuf_to_output_SMALL_blkBytes_56 unRLE_obuf_to_output_SMALL_blk_56 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk56_lift :
    (liftFnBlockFast unRLE_obuf_to_output_SMALLBlockOffs unRLE_obuf_to_output_SMALLHints 56 unRLE_obuf_to_output_SMALL_blk_56 == some unRLE_obuf_to_output_SMALL_ir_56) = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk57_mach :
    checkFnMachBlockBytes unRLE_obuf_to_output_SMALLAtom.relocs unRLE_obuf_to_output_SMALL_blkBytes_57 unRLE_obuf_to_output_SMALL_blk_57 = true := by
  decide +kernel
private theorem unRLE_obuf_to_output_SMALL_blk57_lift :
    (liftFnBlockFast unRLE_obuf_to_output_SMALLBlockOffs unRLE_obuf_to_output_SMALLHints 57 unRLE_obuf_to_output_SMALL_blk_57 == some unRLE_obuf_to_output_SMALL_ir_57) = true := by
  decide +kernel

theorem unRLE_obuf_to_output_SMALL_decompiled :
    checkFnDecompiled unRLE_obuf_to_output_SMALLAtom unRLE_obuf_to_output_SMALLMachCFG unRLE_obuf_to_output_SMALLHints unRLE_obuf_to_output_SMALLIR = true :=
  checkFnDecompiled_of_perBlock unRLE_obuf_to_output_SMALLChunks unRLE_obuf_to_output_SMALLTail unRLE_obuf_to_output_SMALLBlockOffs unRLE_obuf_to_output_SMALL_meta_ok
    (ListForall2.append (ListForall2.append (.cons unRLE_obuf_to_output_SMALL_blk0_mach (.cons unRLE_obuf_to_output_SMALL_blk1_mach (.cons unRLE_obuf_to_output_SMALL_blk2_mach (.cons unRLE_obuf_to_output_SMALL_blk3_mach (.cons unRLE_obuf_to_output_SMALL_blk4_mach (.cons unRLE_obuf_to_output_SMALL_blk5_mach (.cons unRLE_obuf_to_output_SMALL_blk6_mach (.cons unRLE_obuf_to_output_SMALL_blk7_mach (.cons unRLE_obuf_to_output_SMALL_blk8_mach (.cons unRLE_obuf_to_output_SMALL_blk9_mach (.cons unRLE_obuf_to_output_SMALL_blk10_mach (.cons unRLE_obuf_to_output_SMALL_blk11_mach (.cons unRLE_obuf_to_output_SMALL_blk12_mach (.cons unRLE_obuf_to_output_SMALL_blk13_mach .nil)))))))))))))) (.cons unRLE_obuf_to_output_SMALL_blk14_mach (.cons unRLE_obuf_to_output_SMALL_blk15_mach (.cons unRLE_obuf_to_output_SMALL_blk16_mach (.cons unRLE_obuf_to_output_SMALL_blk17_mach (.cons unRLE_obuf_to_output_SMALL_blk18_mach (.cons unRLE_obuf_to_output_SMALL_blk19_mach (.cons unRLE_obuf_to_output_SMALL_blk20_mach (.cons unRLE_obuf_to_output_SMALL_blk21_mach (.cons unRLE_obuf_to_output_SMALL_blk22_mach (.cons unRLE_obuf_to_output_SMALL_blk23_mach (.cons unRLE_obuf_to_output_SMALL_blk24_mach (.cons unRLE_obuf_to_output_SMALL_blk25_mach (.cons unRLE_obuf_to_output_SMALL_blk26_mach (.cons unRLE_obuf_to_output_SMALL_blk27_mach (.cons unRLE_obuf_to_output_SMALL_blk28_mach .nil)))))))))))))))) (ListForall2.append (.cons unRLE_obuf_to_output_SMALL_blk29_mach (.cons unRLE_obuf_to_output_SMALL_blk30_mach (.cons unRLE_obuf_to_output_SMALL_blk31_mach (.cons unRLE_obuf_to_output_SMALL_blk32_mach (.cons unRLE_obuf_to_output_SMALL_blk33_mach (.cons unRLE_obuf_to_output_SMALL_blk34_mach (.cons unRLE_obuf_to_output_SMALL_blk35_mach (.cons unRLE_obuf_to_output_SMALL_blk36_mach (.cons unRLE_obuf_to_output_SMALL_blk37_mach (.cons unRLE_obuf_to_output_SMALL_blk38_mach (.cons unRLE_obuf_to_output_SMALL_blk39_mach (.cons unRLE_obuf_to_output_SMALL_blk40_mach (.cons unRLE_obuf_to_output_SMALL_blk41_mach (.cons unRLE_obuf_to_output_SMALL_blk42_mach .nil)))))))))))))) (.cons unRLE_obuf_to_output_SMALL_blk43_mach (.cons unRLE_obuf_to_output_SMALL_blk44_mach (.cons unRLE_obuf_to_output_SMALL_blk45_mach (.cons unRLE_obuf_to_output_SMALL_blk46_mach (.cons unRLE_obuf_to_output_SMALL_blk47_mach (.cons unRLE_obuf_to_output_SMALL_blk48_mach (.cons unRLE_obuf_to_output_SMALL_blk49_mach (.cons unRLE_obuf_to_output_SMALL_blk50_mach (.cons unRLE_obuf_to_output_SMALL_blk51_mach (.cons unRLE_obuf_to_output_SMALL_blk52_mach (.cons unRLE_obuf_to_output_SMALL_blk53_mach (.cons unRLE_obuf_to_output_SMALL_blk54_mach (.cons unRLE_obuf_to_output_SMALL_blk55_mach (.cons unRLE_obuf_to_output_SMALL_blk56_mach (.cons unRLE_obuf_to_output_SMALL_blk57_mach .nil)))))))))))))))))
    (ListForall2.append_zipIdx 29 (ListForall2.append_zipIdx 14 (.cons unRLE_obuf_to_output_SMALL_blk0_lift (.cons unRLE_obuf_to_output_SMALL_blk1_lift (.cons unRLE_obuf_to_output_SMALL_blk2_lift (.cons unRLE_obuf_to_output_SMALL_blk3_lift (.cons unRLE_obuf_to_output_SMALL_blk4_lift (.cons unRLE_obuf_to_output_SMALL_blk5_lift (.cons unRLE_obuf_to_output_SMALL_blk6_lift (.cons unRLE_obuf_to_output_SMALL_blk7_lift (.cons unRLE_obuf_to_output_SMALL_blk8_lift (.cons unRLE_obuf_to_output_SMALL_blk9_lift (.cons unRLE_obuf_to_output_SMALL_blk10_lift (.cons unRLE_obuf_to_output_SMALL_blk11_lift (.cons unRLE_obuf_to_output_SMALL_blk12_lift (.cons unRLE_obuf_to_output_SMALL_blk13_lift .nil)))))))))))))) (.cons unRLE_obuf_to_output_SMALL_blk14_lift (.cons unRLE_obuf_to_output_SMALL_blk15_lift (.cons unRLE_obuf_to_output_SMALL_blk16_lift (.cons unRLE_obuf_to_output_SMALL_blk17_lift (.cons unRLE_obuf_to_output_SMALL_blk18_lift (.cons unRLE_obuf_to_output_SMALL_blk19_lift (.cons unRLE_obuf_to_output_SMALL_blk20_lift (.cons unRLE_obuf_to_output_SMALL_blk21_lift (.cons unRLE_obuf_to_output_SMALL_blk22_lift (.cons unRLE_obuf_to_output_SMALL_blk23_lift (.cons unRLE_obuf_to_output_SMALL_blk24_lift (.cons unRLE_obuf_to_output_SMALL_blk25_lift (.cons unRLE_obuf_to_output_SMALL_blk26_lift (.cons unRLE_obuf_to_output_SMALL_blk27_lift (.cons unRLE_obuf_to_output_SMALL_blk28_lift .nil)))))))))))))))) (ListForall2.append_zipIdx 43 (.cons unRLE_obuf_to_output_SMALL_blk29_lift (.cons unRLE_obuf_to_output_SMALL_blk30_lift (.cons unRLE_obuf_to_output_SMALL_blk31_lift (.cons unRLE_obuf_to_output_SMALL_blk32_lift (.cons unRLE_obuf_to_output_SMALL_blk33_lift (.cons unRLE_obuf_to_output_SMALL_blk34_lift (.cons unRLE_obuf_to_output_SMALL_blk35_lift (.cons unRLE_obuf_to_output_SMALL_blk36_lift (.cons unRLE_obuf_to_output_SMALL_blk37_lift (.cons unRLE_obuf_to_output_SMALL_blk38_lift (.cons unRLE_obuf_to_output_SMALL_blk39_lift (.cons unRLE_obuf_to_output_SMALL_blk40_lift (.cons unRLE_obuf_to_output_SMALL_blk41_lift (.cons unRLE_obuf_to_output_SMALL_blk42_lift .nil)))))))))))))) (.cons unRLE_obuf_to_output_SMALL_blk43_lift (.cons unRLE_obuf_to_output_SMALL_blk44_lift (.cons unRLE_obuf_to_output_SMALL_blk45_lift (.cons unRLE_obuf_to_output_SMALL_blk46_lift (.cons unRLE_obuf_to_output_SMALL_blk47_lift (.cons unRLE_obuf_to_output_SMALL_blk48_lift (.cons unRLE_obuf_to_output_SMALL_blk49_lift (.cons unRLE_obuf_to_output_SMALL_blk50_lift (.cons unRLE_obuf_to_output_SMALL_blk51_lift (.cons unRLE_obuf_to_output_SMALL_blk52_lift (.cons unRLE_obuf_to_output_SMALL_blk53_lift (.cons unRLE_obuf_to_output_SMALL_blk54_lift (.cons unRLE_obuf_to_output_SMALL_blk55_lift (.cons unRLE_obuf_to_output_SMALL_blk56_lift (.cons unRLE_obuf_to_output_SMALL_blk57_lift .nil)))))))))))))))))

theorem unRLE_obuf_to_output_SMALL_all64 : unRLE_obuf_to_output_SMALLHints.allBlockIn64 = true := by
  decide +kernel

theorem unRLE_obuf_to_output_SMALL_relocs_eq : unRLE_obuf_to_output_SMALLAtom.relocs = [{ offset := 0x3c, kind := .adrpHi21, target := .sym "BZ2_crc32Table" false, addend := 0 }, { offset := 0x40, kind := .addLo12, target := .sym "BZ2_crc32Table" false, addend := 0 }, { offset := 0x9c, kind := .call26, target := .sym "BZ2_indexIntoF" false, addend := 0 }, { offset := 0xdc, kind := .adrpHi21, target := .sym "BZ2_rNums" false, addend := 0 }, { offset := 0xe0, kind := .addLo12, target := .sym "BZ2_rNums" false, addend := 0 }, { offset := 0x13c, kind := .call26, target := .sym "BZ2_indexIntoF" false, addend := 0 }, { offset := 0x174, kind := .adrpHi21, target := .sym "BZ2_rNums" false, addend := 0 }, { offset := 0x178, kind := .addLo12, target := .sym "BZ2_rNums" false, addend := 0 }, { offset := 0x1d0, kind := .call26, target := .sym "BZ2_indexIntoF" false, addend := 0 }, { offset := 0x208, kind := .adrpHi21, target := .sym "BZ2_rNums" false, addend := 0 }, { offset := 0x20c, kind := .addLo12, target := .sym "BZ2_rNums" false, addend := 0 }, { offset := 0x260, kind := .call26, target := .sym "BZ2_indexIntoF" false, addend := 0 }, { offset := 0x298, kind := .adrpHi21, target := .sym "BZ2_rNums" false, addend := 0 }, { offset := 0x29c, kind := .addLo12, target := .sym "BZ2_rNums" false, addend := 0 }, { offset := 0x2ec, kind := .call26, target := .sym "BZ2_indexIntoF" false, addend := 0 }, { offset := 0x320, kind := .adrpHi21, target := .sym "BZ2_rNums" false, addend := 0 }, { offset := 0x324, kind := .addLo12, target := .sym "BZ2_rNums" false, addend := 0 }, { offset := 0x360, kind := .adrpHi21, target := .sym "BZ2_crc32Table" false, addend := 0 }, { offset := 0x364, kind := .addLo12, target := .sym "BZ2_crc32Table" false, addend := 0 }, { offset := 0x3d8, kind := .adrpHi21, target := .sym "BZ2_crc32Table" false, addend := 0 }, { offset := 0x3dc, kind := .addLo12, target := .sym "BZ2_crc32Table" false, addend := 0 }, { offset := 0x438, kind := .call26, target := .sym "BZ2_indexIntoF" false, addend := 0 }, { offset := 0x49c, kind := .call26, target := .sym "BZ2_indexIntoF" false, addend := 0 }, { offset := 0x4f8, kind := .call26, target := .sym "BZ2_indexIntoF" false, addend := 0 }, { offset := 0x550, kind := .call26, target := .sym "BZ2_indexIntoF" false, addend := 0 }, { offset := 0x5a0, kind := .call26, target := .sym "BZ2_indexIntoF" false, addend := 0 }, { offset := 0x5d8, kind := .adrpHi21, target := .sym "BZ2_crc32Table" false, addend := 0 }, { offset := 0x5dc, kind := .addLo12, target := .sym "BZ2_crc32Table" false, addend := 0 }] := rfl

theorem unRLE_obuf_to_output_SMALL_noVen (pl : LinkPlacement) {sym : TargetRef}
    (hven : ∀ off ∈ [0x9c, 0x13c, 0x1d0, 0x260, 0x2ec, 0x438, 0x49c, 0x4f8, 0x550, 0x5a0], pl.veneerAt unRLE_obuf_to_output_SMALLAtom.id off = none) :
    ∀ r ∈ unRLE_obuf_to_output_SMALLAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt unRLE_obuf_to_output_SMALLAtom.id r.offset = none := by
  intro r hr hkind _
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hall : (unRLE_obuf_to_output_SMALLAtom.relocs.all fun r =>
      !(r.kind == .call26 || r.kind == .jump26) || ([0x9c, 0x13c, 0x1d0, 0x260, 0x2ec, 0x438, 0x49c, 0x4f8, 0x550, 0x5a0].contains r.offset)) = true := by
    decide +kernel
  have hmem := List.all_eq_true.mp hall r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h] at hnot
  · exact hcon

theorem unRLE_obuf_to_output_SMALL_noVen_at (pl : LinkPlacement) {sym : TargetRef} (offs : List Nat)
    (hven : ∀ off ∈ offs, pl.veneerAt unRLE_obuf_to_output_SMALLAtom.id off = none)
    (hoffs : (unRLE_obuf_to_output_SMALLAtom.relocs.all fun r =>
      !((r.kind == .call26 || r.kind == .jump26) && (r.target == sym)) || offs.contains r.offset) = true := by decide +kernel) :
    ∀ r ∈ unRLE_obuf_to_output_SMALLAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt unRLE_obuf_to_output_SMALLAtom.id r.offset = none := by
  intro r hr hkind hsym
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hmem := List.all_eq_true.mp hoffs r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h, hsym] at hnot
  · exact hcon

end Bzip2ProofLib.Decomp.unRLE_obuf_to_output_SMALL
