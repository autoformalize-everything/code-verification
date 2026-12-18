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
# Decompiled `LowIR` + Translation Certificate for `copy_input_until_stop` (`.text.copy_input_until_stop`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Bzip2ProofLib.Decomp.copy_input_until_stop

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift Bzip2ProofLib.Atoms.Bzlib

-- SymId 0: atom:add_pair_to_blockAtomId (1 args -> 0 rets)
-- SymId 1: BZ2_crc32Table (0 args -> 0 rets)

private def copy_input_until_stop_blkBytes_0 : List (BitVec 8) :=
  [0xfd#8, 0x7b#8, 0xbb#8, 0xa9#8, 0x08#8, 0x08#8, 0x40#8, 0xb9#8, 0xf4#8, 0x4f#8, 0x04#8, 0xa9#8, 0xf3#8, 0x03#8, 0x00#8, 0xaa#8, 0xf9#8, 0x0b#8, 0x00#8, 0xf9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0x1f#8, 0x09#8, 0x00#8, 0x71#8, 0xf8#8, 0x5f#8, 0x02#8, 0xa9#8, 0xf6#8, 0x57#8, 0x03#8, 0xa9#8, 0x41#8, 0x02#8, 0x00#8, 0x54#8]

@[expose] def copy_input_until_stop_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex (.sp) 0xffffffffffffffb0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x8#64) },
      { inst := .stp .W64 (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x40#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 19#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .str .X64 (.gpr 25#5) (.Offset (.sp) 0x10#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 29#5) (.sp) 0#12 false },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 2#12 false },
      { inst := .stp .W64 (.gpr 24#5) (.gpr 23#5) (.Offset (.sp) 0x20#64) },
      { inst := .stp .W64 (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0x30#64) }
    ],
    term := some { inst := .bCond .NE 0x48#64 } }

private def copy_input_until_stop_blkBytes_1 : List (BitVec 8) :=
  [0x68#8, 0xa6#8, 0x4d#8, 0x29#8, 0x08#8, 0x7d#8, 0x40#8, 0x93#8, 0x1f#8, 0x01#8, 0x09#8, 0x6b#8, 0x2a#8, 0x04#8, 0x00#8, 0x54#8]

@[expose] def copy_input_until_stop_blk_1 : FnMachBlock :=
  { startOff := 40,
    insts := [
      { inst := .ldp .W32 false (.gpr 8#5) (.gpr 9#5) (.Offset (.gpr 19#5) 0x6c#64) },
      { inst := .bitfield .W64 .SBFM (.gpr 8#5) (.gpr 8#5) 0 31 },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 8#5) (.gpr 9#5) .LSL 0 }
    ],
    term := some { inst := .bCond .GE 0x84#64 } }

private def copy_input_until_stop_blkBytes_2 : List (BitVec 8) :=
  [0xf5#8, 0x03#8, 0x13#8, 0xaa#8, 0xa9#8, 0x06#8, 0x48#8, 0xf8#8, 0x2a#8, 0x09#8, 0x40#8, 0xb9#8, 0xaa#8, 0x03#8, 0x00#8, 0x34#8]

@[expose] def copy_input_until_stop_blk_2 : FnMachBlock :=
  { startOff := 56,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 21#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.PostIndex (.gpr 21#5) 0x80#64) },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 9#5) 0x8#64) }
    ],
    term := some { inst := .cbz .W32 false (.gpr 10#5) 0x74#64 } }

private def copy_input_until_stop_blkBytes_3 : List (BitVec 8) :=
  [0x29#8, 0x01#8, 0x40#8, 0xf9#8, 0x36#8, 0x01#8, 0x40#8, 0x39#8, 0x69#8, 0xaa#8, 0x4b#8, 0x29#8, 0x3f#8, 0x01#8, 0x16#8, 0x6b#8, 0x01#8, 0x04#8, 0x00#8, 0x54#8]

@[expose] def copy_input_until_stop_blk_3 : FnMachBlock :=
  { startOff := 72,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 9#5) 0x0#64) },
      { inst := .ldr .W32 .B8 false (.gpr 22#5) (.Offset (.gpr 9#5) 0x0#64) },
      { inst := .ldp .W32 false (.gpr 9#5) (.gpr 10#5) (.Offset (.gpr 19#5) 0x5c#64) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 9#5) (.gpr 22#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0x80#64 } }

private def copy_input_until_stop_blkBytes_4 : List (BitVec 8) :=
  [0x5f#8, 0xfd#8, 0x03#8, 0x71#8, 0xc0#8, 0x08#8, 0x00#8, 0x54#8]

@[expose] def copy_input_until_stop_blk_4 : FnMachBlock :=
  { startOff := 92,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 10#5) 255#12 false }
    ],
    term := some { inst := .bCond .EQ 0x118#64 } }

private def copy_input_until_stop_blkBytes_5 : List (BitVec 8) :=
  [0x48#8, 0x05#8, 0x00#8, 0x11#8, 0x48#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def copy_input_until_stop_blk_5 : FnMachBlock :=
  { startOff := 100,
    insts := [
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .b 0x120#64 } }

private def copy_input_until_stop_blkBytes_6 : List (BitVec 8) :=
  [0x68#8, 0xa6#8, 0x4d#8, 0x29#8, 0x08#8, 0x7d#8, 0x40#8, 0x93#8, 0x1f#8, 0x01#8, 0x09#8, 0x6b#8, 0x0a#8, 0x02#8, 0x00#8, 0x54#8]

@[expose] def copy_input_until_stop_blk_6 : FnMachBlock :=
  { startOff := 108,
    insts := [
      { inst := .ldp .W32 false (.gpr 8#5) (.gpr 9#5) (.Offset (.gpr 19#5) 0x6c#64) },
      { inst := .bitfield .W64 .SBFM (.gpr 8#5) (.gpr 8#5) 0 31 },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 8#5) (.gpr 9#5) .LSL 0 }
    ],
    term := some { inst := .bCond .GE 0x40#64 } }

private def copy_input_until_stop_blkBytes_7 : List (BitVec 8) :=
  [0xf5#8, 0x03#8, 0x13#8, 0xaa#8, 0xa9#8, 0x06#8, 0x48#8, 0xf8#8, 0x2a#8, 0x09#8, 0x40#8, 0xb9#8, 0x8a#8, 0x01#8, 0x00#8, 0x34#8]

@[expose] def copy_input_until_stop_blk_7 : FnMachBlock :=
  { startOff := 124,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 21#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.PostIndex (.gpr 21#5) 0x80#64) },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 9#5) 0x8#64) }
    ],
    term := some { inst := .cbz .W32 false (.gpr 10#5) 0x30#64 } }

private def copy_input_until_stop_blkBytes_8 : List (BitVec 8) :=
  [0x6a#8, 0x12#8, 0x40#8, 0xb9#8, 0x4a#8, 0x01#8, 0x00#8, 0x34#8]

@[expose] def copy_input_until_stop_blk_8 : FnMachBlock :=
  { startOff := 140,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 19#5) 0x10#64) }
    ],
    term := some { inst := .cbz .W32 false (.gpr 10#5) 0x28#64 } }

private def copy_input_until_stop_blkBytes_9 : List (BitVec 8) :=
  [0x29#8, 0x01#8, 0x40#8, 0xf9#8, 0x36#8, 0x01#8, 0x40#8, 0x39#8, 0x69#8, 0xaa#8, 0x4b#8, 0x29#8, 0x3f#8, 0x01#8, 0x16#8, 0x6b#8, 0x01#8, 0x04#8, 0x00#8, 0x54#8]

@[expose] def copy_input_until_stop_blk_9 : FnMachBlock :=
  { startOff := 148,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 9#5) 0x0#64) },
      { inst := .ldr .W32 .B8 false (.gpr 22#5) (.Offset (.gpr 9#5) 0x0#64) },
      { inst := .ldp .W32 false (.gpr 9#5) (.gpr 10#5) (.Offset (.gpr 19#5) 0x5c#64) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 9#5) (.gpr 22#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0x80#64 } }

private def copy_input_until_stop_blkBytes_10 : List (BitVec 8) :=
  [0x5f#8, 0xfd#8, 0x03#8, 0x71#8, 0x80#8, 0x0f#8, 0x00#8, 0x54#8]

@[expose] def copy_input_until_stop_blk_10 : FnMachBlock :=
  { startOff := 168,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 10#5) 255#12 false }
    ],
    term := some { inst := .bCond .EQ 0x1f0#64 } }

private def copy_input_until_stop_blkBytes_11 : List (BitVec 8) :=
  [0x48#8, 0x05#8, 0x00#8, 0x11#8, 0x7e#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def copy_input_until_stop_blk_11 : FnMachBlock :=
  { startOff := 176,
    insts := [
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .b 0x1f8#64 } }

private def copy_input_until_stop_blkBytes_12 : List (BitVec 8) :=
  [0xf4#8, 0x03#8, 0x1f#8, 0x2a#8]

@[expose] def copy_input_until_stop_blk_12 : FnMachBlock :=
  { startOff := 184,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 20#5) (.xzr) (.xzr) .LSL 0 }
    ],
    term := none }

private def copy_input_until_stop_blkBytes_13 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x14#8, 0x2a#8, 0xf4#8, 0x4f#8, 0x44#8, 0xa9#8, 0xf6#8, 0x57#8, 0x43#8, 0xa9#8, 0xf9#8, 0x0b#8, 0x40#8, 0xf9#8, 0xf8#8, 0x5f#8, 0x42#8, 0xa9#8, 0xfd#8, 0x7b#8, 0xc5#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def copy_input_until_stop_blk_13 : FnMachBlock :=
  { startOff := 188,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 0#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .ldp .W64 false (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x40#64) },
      { inst := .ldp .W64 false (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0x30#64) },
      { inst := .ldr .W64 .X64 false (.gpr 25#5) (.Offset (.sp) 0x10#64) },
      { inst := .ldp .W64 false (.gpr 24#5) (.gpr 23#5) (.Offset (.sp) 0x20#64) },
      { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex (.sp) 0x50#64) }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

private def copy_input_until_stop_blkBytes_14 : List (BitVec 8) :=
  [0x5f#8, 0x05#8, 0x00#8, 0x71#8, 0xa1#8, 0x04#8, 0x00#8, 0x54#8]

@[expose] def copy_input_until_stop_blk_14 : FnMachBlock :=
  { startOff := 216,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .bCond .NE 0x94#64 } }

private def copy_input_until_stop_blkBytes_15 : List (BitVec 8) :=
  [0x6a#8, 0x8a#8, 0x42#8, 0xb9#8, 0x2b#8, 0x1d#8, 0x00#8, 0x12#8, 0x0c#8, 0x00#8, 0x00#8, 0x90#8, 0x8c#8, 0x01#8, 0x00#8, 0x91#8, 0x6b#8, 0x61#8, 0x4a#8, 0x4a#8, 0x8b#8, 0x59#8, 0x6b#8, 0xb8#8, 0x6a#8, 0x21#8, 0x0a#8, 0x4a#8, 0x6b#8, 0x22#8, 0x40#8, 0xf9#8, 0x6a#8, 0x8a#8, 0x02#8, 0xb9#8, 0x2a#8, 0x00#8, 0x80#8, 0x52#8, 0xaa#8, 0x6a#8, 0x29#8, 0x38#8, 0x69#8, 0x69#8, 0x28#8, 0x38#8, 0x68#8, 0x6e#8, 0x40#8, 0xb9#8, 0x76#8, 0x5e#8, 0x00#8, 0xb9#8, 0x08#8, 0x05#8, 0x00#8, 0x11#8, 0x68#8, 0x6e#8, 0x00#8, 0xb9#8, 0x1b#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def copy_input_until_stop_blk_15 : FnMachBlock :=
  { startOff := 224,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 19#5) 0x288#64) },
      { inst := .logicalImm .W32 .AND (.gpr 11#5) (.gpr 9#5) 0xff000000ff#64 },
      { inst := .nop, reloc := .adrpAdd 1 (.sym "BZ2_crc32Table" false) 0 (.gpr 12#5) },
      { inst := .logicalShift .W32 .EOR (.gpr 11#5) (.gpr 11#5) (.gpr 10#5) .LSR 24 },
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.RegOffset (.gpr 12#5) (.gpr 11#5) .UXTW 2) },
      { inst := .logicalShift .W32 .EOR (.gpr 10#5) (.gpr 11#5) (.gpr 10#5) .LSL 8 },
      { inst := .ldr .W64 .X64 false (.gpr 11#5) (.Offset (.gpr 19#5) 0x40#64) },
      { inst := .str .W32 (.gpr 10#5) (.Offset (.gpr 19#5) 0x288#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 10#5) 0x1#16 0 },
      { inst := .str .B8 (.gpr 10#5) (.RegOffset (.gpr 21#5) (.gpr 9#5) .UXTX 0) },
      { inst := .str .B8 (.gpr 9#5) (.RegOffset (.gpr 11#5) (.gpr 8#5) .UXTX 0) },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x6c#64) },
      { inst := .str .W32 (.gpr 22#5) (.Offset (.gpr 19#5) 0x5c#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 8#5) 1#12 false },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 19#5) 0x6c#64) }
    ],
    term := some { inst := .b 0x6c#64 } }

private def copy_input_until_stop_blkBytes_16 : List (BitVec 8) :=
  [0x5f#8, 0x05#8, 0x00#8, 0x71#8, 0x61#8, 0x0b#8, 0x00#8, 0x54#8]

@[expose] def copy_input_until_stop_blk_16 : FnMachBlock :=
  { startOff := 292,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .bCond .NE 0x16c#64 } }

private def copy_input_until_stop_blkBytes_17 : List (BitVec 8) :=
  [0x6a#8, 0x8a#8, 0x42#8, 0xb9#8, 0x2b#8, 0x1d#8, 0x00#8, 0x12#8, 0x0c#8, 0x00#8, 0x00#8, 0x90#8, 0x8c#8, 0x01#8, 0x00#8, 0x91#8, 0x6b#8, 0x61#8, 0x4a#8, 0x4a#8, 0x8b#8, 0x59#8, 0x6b#8, 0xb8#8, 0x6a#8, 0x21#8, 0x0a#8, 0x4a#8, 0x6b#8, 0x22#8, 0x40#8, 0xf9#8, 0x6a#8, 0x8a#8, 0x02#8, 0xb9#8, 0x2a#8, 0x00#8, 0x80#8, 0x52#8, 0xaa#8, 0x6a#8, 0x29#8, 0x38#8, 0x69#8, 0x69#8, 0x28#8, 0x38#8, 0x68#8, 0x6e#8, 0x40#8, 0xb9#8, 0x76#8, 0x5e#8, 0x00#8, 0xb9#8, 0x08#8, 0x05#8, 0x00#8, 0x11#8, 0x68#8, 0x6e#8, 0x00#8, 0xb9#8, 0x51#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def copy_input_until_stop_blk_17 : FnMachBlock :=
  { startOff := 300,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 19#5) 0x288#64) },
      { inst := .logicalImm .W32 .AND (.gpr 11#5) (.gpr 9#5) 0xff000000ff#64 },
      { inst := .nop, reloc := .adrpAdd 1 (.sym "BZ2_crc32Table" false) 0 (.gpr 12#5) },
      { inst := .logicalShift .W32 .EOR (.gpr 11#5) (.gpr 11#5) (.gpr 10#5) .LSR 24 },
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.RegOffset (.gpr 12#5) (.gpr 11#5) .UXTW 2) },
      { inst := .logicalShift .W32 .EOR (.gpr 10#5) (.gpr 11#5) (.gpr 10#5) .LSL 8 },
      { inst := .ldr .W64 .X64 false (.gpr 11#5) (.Offset (.gpr 19#5) 0x40#64) },
      { inst := .str .W32 (.gpr 10#5) (.Offset (.gpr 19#5) 0x288#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 10#5) 0x1#16 0 },
      { inst := .str .B8 (.gpr 10#5) (.RegOffset (.gpr 21#5) (.gpr 9#5) .UXTX 0) },
      { inst := .str .B8 (.gpr 9#5) (.RegOffset (.gpr 11#5) (.gpr 8#5) .UXTX 0) },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x6c#64) },
      { inst := .str .W32 (.gpr 22#5) (.Offset (.gpr 19#5) 0x5c#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 8#5) 1#12 false },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 19#5) 0x6c#64) }
    ],
    term := some { inst := .b 0x144#64 } }

private def copy_input_until_stop_blkBytes_18 : List (BitVec 8) :=
  [0x3f#8, 0x01#8, 0x04#8, 0x71#8, 0x62#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def copy_input_until_stop_blk_18 : FnMachBlock :=
  { startOff := 368,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 9#5) 256#12 false }
    ],
    term := some { inst := .bCond .CS 0xc#64 } }

private def copy_input_until_stop_blkBytes_19 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8]

@[expose] def copy_input_until_stop_blk_19 : FnMachBlock :=
  { startOff := 376,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.atom add_pair_to_blockAtomId 0) 1 0 }
    ],
    term := none }

private def copy_input_until_stop_blkBytes_20 : List (BitVec 8) :=
  [0x28#8, 0x00#8, 0x80#8, 0x52#8, 0x76#8, 0x5e#8, 0x00#8, 0xb9#8]

@[expose] def copy_input_until_stop_blk_20 : FnMachBlock :=
  { startOff := 384,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x1#16 0 },
      { inst := .str .W32 (.gpr 22#5) (.Offset (.gpr 19#5) 0x5c#64) }
    ],
    term := none }

private def copy_input_until_stop_blkBytes_21 : List (BitVec 8) :=
  [0x68#8, 0x62#8, 0x00#8, 0xb9#8]

@[expose] def copy_input_until_stop_blk_21 : FnMachBlock :=
  { startOff := 392,
    insts := [
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 19#5) 0x60#64) }
    ],
    term := none }

private def copy_input_until_stop_blkBytes_22 : List (BitVec 8) :=
  [0x6a#8, 0x02#8, 0x40#8, 0xf9#8, 0x49#8, 0x2d#8, 0x41#8, 0x29#8, 0x48#8, 0x01#8, 0x40#8, 0xf9#8, 0x08#8, 0x05#8, 0x00#8, 0x91#8, 0x29#8, 0x05#8, 0x00#8, 0x51#8, 0x6b#8, 0x05#8, 0x00#8, 0x31#8, 0x48#8, 0x01#8, 0x00#8, 0xf9#8, 0x49#8, 0x2d#8, 0x01#8, 0x29#8, 0x83#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def copy_input_until_stop_blk_22 : FnMachBlock :=
  { startOff := 396,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 10#5) (.Offset (.gpr 19#5) 0x0#64) },
      { inst := .ldp .W32 false (.gpr 9#5) (.gpr 11#5) (.Offset (.gpr 10#5) 0x8#64) },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 10#5) 0x0#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.gpr 8#5) 1#12 false },
      { inst := .addSubImm .W32 .SUB (.gpr 9#5) (.gpr 9#5) 1#12 false },
      { inst := .addSubImm .W32 .ADDS (.gpr 11#5) (.gpr 11#5) 1#12 false },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.gpr 10#5) 0x0#64) },
      { inst := .stp .W32 (.gpr 9#5) (.gpr 11#5) (.Offset (.gpr 10#5) 0x8#64) }
    ],
    term := some { inst := .bCond .CC 0x10#64 } }

private def copy_input_until_stop_blkBytes_23 : List (BitVec 8) :=
  [0x4b#8, 0x11#8, 0x40#8, 0xb9#8, 0x6b#8, 0x05#8, 0x00#8, 0x11#8, 0x4b#8, 0x11#8, 0x00#8, 0xb9#8]

@[expose] def copy_input_until_stop_blk_23 : FnMachBlock :=
  { startOff := 432,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.gpr 10#5) 0x10#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 11#5) (.gpr 11#5) 1#12 false },
      { inst := .str .W32 (.gpr 11#5) (.Offset (.gpr 10#5) 0x10#64) }
    ],
    term := none }

private def copy_input_until_stop_blkBytes_24 : List (BitVec 8) :=
  [0x6a#8, 0xae#8, 0x4d#8, 0x29#8, 0x34#8, 0x00#8, 0x80#8, 0x52#8, 0x5f#8, 0x01#8, 0x0b#8, 0x6b#8, 0xaa#8, 0xf7#8, 0xff#8, 0x54#8]

@[expose] def copy_input_until_stop_blk_24 : FnMachBlock :=
  { startOff := 444,
    insts := [
      { inst := .ldp .W32 false (.gpr 10#5) (.gpr 11#5) (.Offset (.gpr 19#5) 0x6c#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 20#5) 0x1#16 0 },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 10#5) (.gpr 11#5) .LSL 0 }
    ],
    term := some { inst := .bCond .GE 0xfffffffffffffef4#64 } }

private def copy_input_until_stop_blkBytes_25 : List (BitVec 8) :=
  [0x17#8, 0x00#8, 0x00#8, 0x90#8, 0xf7#8, 0x02#8, 0x00#8, 0x91#8, 0x05#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def copy_input_until_stop_blk_25 : FnMachBlock :=
  { startOff := 460,
    insts := [
      { inst := .nop, reloc := .adrpAdd 1 (.sym "BZ2_crc32Table" false) 0 (.gpr 23#5) }
    ],
    term := some { inst := .b 0x14#64 } }

private def copy_input_until_stop_blkBytes_26 : List (BitVec 8) :=
  [0x6a#8, 0xae#8, 0x4d#8, 0x29#8, 0xf6#8, 0x03#8, 0x18#8, 0x2a#8, 0x5f#8, 0x01#8, 0x0b#8, 0x6b#8, 0x4a#8, 0x05#8, 0x00#8, 0x54#8]

@[expose] def copy_input_until_stop_blk_26 : FnMachBlock :=
  { startOff := 472,
    insts := [
      { inst := .ldp .W32 false (.gpr 10#5) (.gpr 11#5) (.Offset (.gpr 19#5) 0x6c#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 22#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 10#5) (.gpr 11#5) .LSL 0 }
    ],
    term := some { inst := .bCond .GE 0xa8#64 } }

private def copy_input_until_stop_blkBytes_27 : List (BitVec 8) :=
  [0x29#8, 0x05#8, 0x00#8, 0x34#8]

@[expose] def copy_input_until_stop_blk_27 : FnMachBlock :=
  { startOff := 488,
    insts := [
    ],
    term := some { inst := .cbz .W32 false (.gpr 9#5) 0xa4#64 } }

private def copy_input_until_stop_blkBytes_28 : List (BitVec 8) :=
  [0x18#8, 0x01#8, 0x40#8, 0x39#8, 0x68#8, 0x62#8, 0x40#8, 0xb9#8, 0xdf#8, 0x02#8, 0x18#8, 0x6b#8, 0xc1#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def copy_input_until_stop_blk_28 : FnMachBlock :=
  { startOff := 492,
    insts := [
      { inst := .ldr .W32 .B8 false (.gpr 24#5) (.Offset (.gpr 8#5) 0x0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x60#64) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 22#5) (.gpr 24#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0x18#64 } }

private def copy_input_until_stop_blkBytes_29 : List (BitVec 8) :=
  [0x1f#8, 0xfd#8, 0x03#8, 0x71#8, 0x60#8, 0x02#8, 0x00#8, 0x54#8]

@[expose] def copy_input_until_stop_blk_29 : FnMachBlock :=
  { startOff := 508,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 255#12 false }
    ],
    term := some { inst := .bCond .EQ 0x4c#64 } }

private def copy_input_until_stop_blkBytes_30 : List (BitVec 8) :=
  [0x08#8, 0x05#8, 0x00#8, 0x11#8, 0x68#8, 0x62#8, 0x00#8, 0xb9#8, 0x13#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def copy_input_until_stop_blk_30 : FnMachBlock :=
  { startOff := 516,
    insts := [
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 8#5) 1#12 false },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 19#5) 0x60#64) }
    ],
    term := some { inst := .b 0x4c#64 } }

private def copy_input_until_stop_blkBytes_31 : List (BitVec 8) :=
  [0x1f#8, 0x05#8, 0x00#8, 0x71#8, 0xc1#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def copy_input_until_stop_blk_31 : FnMachBlock :=
  { startOff := 528,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 1#12 false }
    ],
    term := some { inst := .bCond .NE 0x38#64 } }

private def copy_input_until_stop_blkBytes_32 : List (BitVec 8) :=
  [0x68#8, 0x8a#8, 0x42#8, 0xb9#8, 0xc9#8, 0x62#8, 0x48#8, 0x4a#8, 0xe9#8, 0x5a#8, 0x69#8, 0xb8#8, 0xb4#8, 0x4a#8, 0x36#8, 0x38#8, 0x28#8, 0x21#8, 0x08#8, 0x4a#8, 0x69#8, 0x22#8, 0x40#8, 0xf9#8, 0x68#8, 0x8a#8, 0x02#8, 0xb9#8, 0x36#8, 0xc9#8, 0x2a#8, 0x38#8, 0x68#8, 0x6e#8, 0x40#8, 0xb9#8, 0x78#8, 0x5e#8, 0x00#8, 0xb9#8, 0x08#8, 0x05#8, 0x00#8, 0x11#8, 0x68#8, 0x6e#8, 0x00#8, 0xb9#8, 0x04#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def copy_input_until_stop_blk_32 : FnMachBlock :=
  { startOff := 536,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x288#64) },
      { inst := .logicalShift .W32 .EOR (.gpr 9#5) (.gpr 22#5) (.gpr 8#5) .LSR 24 },
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.RegOffset (.gpr 23#5) (.gpr 9#5) .UXTW 2) },
      { inst := .str .B8 (.gpr 20#5) (.RegOffset (.gpr 21#5) (.gpr 22#5) .UXTW 0) },
      { inst := .logicalShift .W32 .EOR (.gpr 8#5) (.gpr 9#5) (.gpr 8#5) .LSL 8 },
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 19#5) 0x40#64) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 19#5) 0x288#64) },
      { inst := .str .B8 (.gpr 22#5) (.RegOffset (.gpr 9#5) (.gpr 10#5) .SXTW 0) },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x6c#64) },
      { inst := .str .W32 (.gpr 24#5) (.Offset (.gpr 19#5) 0x5c#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 8#5) 1#12 false },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 19#5) 0x6c#64) }
    ],
    term := some { inst := .b 0x10#64 } }

private def copy_input_until_stop_blkBytes_33 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x78#8, 0xd2#8, 0x0b#8, 0x29#8]

@[expose] def copy_input_until_stop_blk_33 : FnMachBlock :=
  { startOff := 588,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.atom add_pair_to_blockAtomId 0) 1 0 },
      { inst := .stp .W32 (.gpr 24#5) (.gpr 20#5) (.Offset (.gpr 19#5) 0x5c#64) }
    ],
    term := none }

private def copy_input_until_stop_blkBytes_34 : List (BitVec 8) :=
  [0x6a#8, 0x02#8, 0x40#8, 0xf9#8, 0x49#8, 0x2d#8, 0x41#8, 0x29#8, 0x48#8, 0x01#8, 0x40#8, 0xf9#8, 0x08#8, 0x05#8, 0x00#8, 0x91#8, 0x29#8, 0x05#8, 0x00#8, 0x51#8, 0x6b#8, 0x05#8, 0x00#8, 0x31#8, 0x48#8, 0x01#8, 0x00#8, 0xf9#8, 0x49#8, 0x2d#8, 0x01#8, 0x29#8, 0x03#8, 0xfb#8, 0xff#8, 0x54#8]

@[expose] def copy_input_until_stop_blk_34 : FnMachBlock :=
  { startOff := 600,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 10#5) (.Offset (.gpr 19#5) 0x0#64) },
      { inst := .ldp .W32 false (.gpr 9#5) (.gpr 11#5) (.Offset (.gpr 10#5) 0x8#64) },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 10#5) 0x0#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.gpr 8#5) 1#12 false },
      { inst := .addSubImm .W32 .SUB (.gpr 9#5) (.gpr 9#5) 1#12 false },
      { inst := .addSubImm .W32 .ADDS (.gpr 11#5) (.gpr 11#5) 1#12 false },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.gpr 10#5) 0x0#64) },
      { inst := .stp .W32 (.gpr 9#5) (.gpr 11#5) (.Offset (.gpr 10#5) 0x8#64) }
    ],
    term := some { inst := .bCond .CC 0xffffffffffffff60#64 } }

private def copy_input_until_stop_blkBytes_35 : List (BitVec 8) :=
  [0x4b#8, 0x11#8, 0x40#8, 0xb9#8, 0x6b#8, 0x05#8, 0x00#8, 0x11#8, 0x4b#8, 0x11#8, 0x00#8, 0xb9#8, 0xd4#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def copy_input_until_stop_blk_35 : FnMachBlock :=
  { startOff := 636,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.gpr 10#5) 0x10#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 11#5) (.gpr 11#5) 1#12 false },
      { inst := .str .W32 (.gpr 11#5) (.Offset (.gpr 10#5) 0x10#64) }
    ],
    term := some { inst := .b 0xffffffffffffff50#64 } }

private def copy_input_until_stop_blkBytes_36 : List (BitVec 8) :=
  [0x34#8, 0x00#8, 0x80#8, 0x52#8, 0x8b#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def copy_input_until_stop_blk_36 : FnMachBlock :=
  { startOff := 652,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 20#5) 0x1#16 0 }
    ],
    term := some { inst := .b 0xfffffffffffffe2c#64 } }

private def copy_input_until_stop_blkBytes_37 : List (BitVec 8) :=
  [0x3f#8, 0x01#8, 0x04#8, 0x71#8, 0x62#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def copy_input_until_stop_blk_37 : FnMachBlock :=
  { startOff := 660,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 9#5) 256#12 false }
    ],
    term := some { inst := .bCond .CS 0xc#64 } }

private def copy_input_until_stop_blkBytes_38 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8]

@[expose] def copy_input_until_stop_blk_38 : FnMachBlock :=
  { startOff := 668,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.atom add_pair_to_blockAtomId 0) 1 0 }
    ],
    term := none }

private def copy_input_until_stop_blkBytes_39 : List (BitVec 8) :=
  [0x28#8, 0x00#8, 0x80#8, 0x52#8, 0x76#8, 0x5e#8, 0x00#8, 0xb9#8]

@[expose] def copy_input_until_stop_blk_39 : FnMachBlock :=
  { startOff := 676,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x1#16 0 },
      { inst := .str .W32 (.gpr 22#5) (.Offset (.gpr 19#5) 0x5c#64) }
    ],
    term := none }

private def copy_input_until_stop_blkBytes_40 : List (BitVec 8) :=
  [0x68#8, 0x62#8, 0x00#8, 0xb9#8]

@[expose] def copy_input_until_stop_blk_40 : FnMachBlock :=
  { startOff := 684,
    insts := [
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 19#5) 0x60#64) }
    ],
    term := none }

private def copy_input_until_stop_blkBytes_41 : List (BitVec 8) :=
  [0x6a#8, 0x02#8, 0x40#8, 0xf9#8, 0x49#8, 0x2d#8, 0x41#8, 0x29#8, 0x48#8, 0x01#8, 0x40#8, 0xf9#8, 0x08#8, 0x05#8, 0x00#8, 0x91#8, 0x29#8, 0x05#8, 0x00#8, 0x51#8, 0x6b#8, 0x05#8, 0x00#8, 0x31#8, 0x48#8, 0x01#8, 0x00#8, 0xf9#8, 0x49#8, 0x2d#8, 0x01#8, 0x29#8, 0x83#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def copy_input_until_stop_blk_41 : FnMachBlock :=
  { startOff := 688,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 10#5) (.Offset (.gpr 19#5) 0x0#64) },
      { inst := .ldp .W32 false (.gpr 9#5) (.gpr 11#5) (.Offset (.gpr 10#5) 0x8#64) },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 10#5) 0x0#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.gpr 8#5) 1#12 false },
      { inst := .addSubImm .W32 .SUB (.gpr 9#5) (.gpr 9#5) 1#12 false },
      { inst := .addSubImm .W32 .ADDS (.gpr 11#5) (.gpr 11#5) 1#12 false },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.gpr 10#5) 0x0#64) },
      { inst := .stp .W32 (.gpr 9#5) (.gpr 11#5) (.Offset (.gpr 10#5) 0x8#64) }
    ],
    term := some { inst := .bCond .CC 0x10#64 } }

private def copy_input_until_stop_blkBytes_42 : List (BitVec 8) :=
  [0x4b#8, 0x11#8, 0x40#8, 0xb9#8, 0x6b#8, 0x05#8, 0x00#8, 0x11#8, 0x4b#8, 0x11#8, 0x00#8, 0xb9#8]

@[expose] def copy_input_until_stop_blk_42 : FnMachBlock :=
  { startOff := 724,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.gpr 10#5) 0x10#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 11#5) (.gpr 11#5) 1#12 false },
      { inst := .str .W32 (.gpr 11#5) (.Offset (.gpr 10#5) 0x10#64) }
    ],
    term := none }

private def copy_input_until_stop_blkBytes_43 : List (BitVec 8) :=
  [0x6a#8, 0xb2#8, 0x4d#8, 0x29#8, 0x6b#8, 0x12#8, 0x40#8, 0xb9#8, 0x37#8, 0x00#8, 0x80#8, 0x52#8, 0x34#8, 0x00#8, 0x80#8, 0x52#8, 0x6b#8, 0x05#8, 0x00#8, 0x51#8, 0x5f#8, 0x01#8, 0x0c#8, 0x6b#8, 0x6b#8, 0x12#8, 0x00#8, 0xb9#8, 0x0a#8, 0xee#8, 0xff#8, 0x54#8]

@[expose] def copy_input_until_stop_blk_43 : FnMachBlock :=
  { startOff := 736,
    insts := [
      { inst := .ldp .W32 false (.gpr 10#5) (.gpr 12#5) (.Offset (.gpr 19#5) 0x6c#64) },
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.gpr 19#5) 0x10#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 23#5) 0x1#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 20#5) 0x1#16 0 },
      { inst := .addSubImm .W32 .SUB (.gpr 11#5) (.gpr 11#5) 1#12 false },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 10#5) (.gpr 12#5) .LSL 0 },
      { inst := .str .W32 (.gpr 11#5) (.Offset (.gpr 19#5) 0x10#64) }
    ],
    term := some { inst := .bCond .GE 0xfffffffffffffdc0#64 } }

private def copy_input_until_stop_blkBytes_44 : List (BitVec 8) :=
  [0x18#8, 0x00#8, 0x00#8, 0x90#8, 0x18#8, 0x03#8, 0x00#8, 0x91#8, 0x08#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def copy_input_until_stop_blk_44 : FnMachBlock :=
  { startOff := 768,
    insts := [
      { inst := .nop, reloc := .adrpAdd 1 (.sym "BZ2_crc32Table" false) 0 (.gpr 24#5) }
    ],
    term := some { inst := .b 0x20#64 } }

private def copy_input_until_stop_blkBytes_45 : List (BitVec 8) :=
  [0x6a#8, 0xb2#8, 0x4d#8, 0x29#8, 0x6b#8, 0x12#8, 0x40#8, 0xb9#8, 0xf6#8, 0x03#8, 0x19#8, 0x2a#8, 0x6b#8, 0x05#8, 0x00#8, 0x51#8, 0x5f#8, 0x01#8, 0x0c#8, 0x6b#8, 0x6b#8, 0x12#8, 0x00#8, 0xb9#8, 0xca#8, 0xec#8, 0xff#8, 0x54#8]

@[expose] def copy_input_until_stop_blk_45 : FnMachBlock :=
  { startOff := 780,
    insts := [
      { inst := .ldp .W32 false (.gpr 10#5) (.gpr 12#5) (.Offset (.gpr 19#5) 0x6c#64) },
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.gpr 19#5) 0x10#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 22#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUB (.gpr 11#5) (.gpr 11#5) 1#12 false },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 10#5) (.gpr 12#5) .LSL 0 },
      { inst := .str .W32 (.gpr 11#5) (.Offset (.gpr 19#5) 0x10#64) }
    ],
    term := some { inst := .bCond .GE 0xfffffffffffffd98#64 } }

private def copy_input_until_stop_blkBytes_46 : List (BitVec 8) :=
  [0x34#8, 0x00#8, 0x80#8, 0x52#8, 0x89#8, 0xec#8, 0xff#8, 0x34#8]

@[expose] def copy_input_until_stop_blk_46 : FnMachBlock :=
  { startOff := 808,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 20#5) 0x1#16 0 }
    ],
    term := some { inst := .cbz .W32 false (.gpr 9#5) 0xfffffffffffffd90#64 } }

private def copy_input_until_stop_blkBytes_47 : List (BitVec 8) :=
  [0x6b#8, 0xec#8, 0xff#8, 0x34#8]

@[expose] def copy_input_until_stop_blk_47 : FnMachBlock :=
  { startOff := 816,
    insts := [
    ],
    term := some { inst := .cbz .W32 false (.gpr 11#5) 0xfffffffffffffd8c#64 } }

private def copy_input_until_stop_blkBytes_48 : List (BitVec 8) :=
  [0x19#8, 0x01#8, 0x40#8, 0x39#8, 0x68#8, 0x62#8, 0x40#8, 0xb9#8, 0xdf#8, 0x02#8, 0x19#8, 0x6b#8, 0xc1#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def copy_input_until_stop_blk_48 : FnMachBlock :=
  { startOff := 820,
    insts := [
      { inst := .ldr .W32 .B8 false (.gpr 25#5) (.Offset (.gpr 8#5) 0x0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x60#64) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 22#5) (.gpr 25#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0x18#64 } }

private def copy_input_until_stop_blkBytes_49 : List (BitVec 8) :=
  [0x1f#8, 0xfd#8, 0x03#8, 0x71#8, 0x60#8, 0x02#8, 0x00#8, 0x54#8]

@[expose] def copy_input_until_stop_blk_49 : FnMachBlock :=
  { startOff := 836,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 255#12 false }
    ],
    term := some { inst := .bCond .EQ 0x4c#64 } }

private def copy_input_until_stop_blkBytes_50 : List (BitVec 8) :=
  [0x08#8, 0x05#8, 0x00#8, 0x11#8, 0x68#8, 0x62#8, 0x00#8, 0xb9#8, 0x13#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def copy_input_until_stop_blk_50 : FnMachBlock :=
  { startOff := 844,
    insts := [
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 8#5) 1#12 false },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 19#5) 0x60#64) }
    ],
    term := some { inst := .b 0x4c#64 } }

private def copy_input_until_stop_blkBytes_51 : List (BitVec 8) :=
  [0x1f#8, 0x05#8, 0x00#8, 0x71#8, 0xc1#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def copy_input_until_stop_blk_51 : FnMachBlock :=
  { startOff := 856,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 1#12 false }
    ],
    term := some { inst := .bCond .NE 0x38#64 } }

private def copy_input_until_stop_blkBytes_52 : List (BitVec 8) :=
  [0x68#8, 0x8a#8, 0x42#8, 0xb9#8, 0xc9#8, 0x62#8, 0x48#8, 0x4a#8, 0x09#8, 0x5b#8, 0x69#8, 0xb8#8, 0xb7#8, 0x4a#8, 0x36#8, 0x38#8, 0x28#8, 0x21#8, 0x08#8, 0x4a#8, 0x69#8, 0x22#8, 0x40#8, 0xf9#8, 0x68#8, 0x8a#8, 0x02#8, 0xb9#8, 0x36#8, 0xc9#8, 0x2a#8, 0x38#8, 0x68#8, 0x6e#8, 0x40#8, 0xb9#8, 0x79#8, 0x5e#8, 0x00#8, 0xb9#8, 0x08#8, 0x05#8, 0x00#8, 0x11#8, 0x68#8, 0x6e#8, 0x00#8, 0xb9#8, 0x04#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def copy_input_until_stop_blk_52 : FnMachBlock :=
  { startOff := 864,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x288#64) },
      { inst := .logicalShift .W32 .EOR (.gpr 9#5) (.gpr 22#5) (.gpr 8#5) .LSR 24 },
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.RegOffset (.gpr 24#5) (.gpr 9#5) .UXTW 2) },
      { inst := .str .B8 (.gpr 23#5) (.RegOffset (.gpr 21#5) (.gpr 22#5) .UXTW 0) },
      { inst := .logicalShift .W32 .EOR (.gpr 8#5) (.gpr 9#5) (.gpr 8#5) .LSL 8 },
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 19#5) 0x40#64) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 19#5) 0x288#64) },
      { inst := .str .B8 (.gpr 22#5) (.RegOffset (.gpr 9#5) (.gpr 10#5) .SXTW 0) },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x6c#64) },
      { inst := .str .W32 (.gpr 25#5) (.Offset (.gpr 19#5) 0x5c#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 8#5) 1#12 false },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 19#5) 0x6c#64) }
    ],
    term := some { inst := .b 0x10#64 } }

private def copy_input_until_stop_blkBytes_53 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x79#8, 0xde#8, 0x0b#8, 0x29#8]

@[expose] def copy_input_until_stop_blk_53 : FnMachBlock :=
  { startOff := 916,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.atom add_pair_to_blockAtomId 0) 1 0 },
      { inst := .stp .W32 (.gpr 25#5) (.gpr 23#5) (.Offset (.gpr 19#5) 0x5c#64) }
    ],
    term := none }

private def copy_input_until_stop_blkBytes_54 : List (BitVec 8) :=
  [0x6a#8, 0x02#8, 0x40#8, 0xf9#8, 0x49#8, 0x2d#8, 0x41#8, 0x29#8, 0x48#8, 0x01#8, 0x40#8, 0xf9#8, 0x08#8, 0x05#8, 0x00#8, 0x91#8, 0x29#8, 0x05#8, 0x00#8, 0x51#8, 0x6b#8, 0x05#8, 0x00#8, 0x31#8, 0x48#8, 0x01#8, 0x00#8, 0xf9#8, 0x49#8, 0x2d#8, 0x01#8, 0x29#8, 0x63#8, 0xfa#8, 0xff#8, 0x54#8]

@[expose] def copy_input_until_stop_blk_54 : FnMachBlock :=
  { startOff := 928,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 10#5) (.Offset (.gpr 19#5) 0x0#64) },
      { inst := .ldp .W32 false (.gpr 9#5) (.gpr 11#5) (.Offset (.gpr 10#5) 0x8#64) },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 10#5) 0x0#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.gpr 8#5) 1#12 false },
      { inst := .addSubImm .W32 .SUB (.gpr 9#5) (.gpr 9#5) 1#12 false },
      { inst := .addSubImm .W32 .ADDS (.gpr 11#5) (.gpr 11#5) 1#12 false },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.gpr 10#5) 0x0#64) },
      { inst := .stp .W32 (.gpr 9#5) (.gpr 11#5) (.Offset (.gpr 10#5) 0x8#64) }
    ],
    term := some { inst := .bCond .CC 0xffffffffffffff4c#64 } }

private def copy_input_until_stop_blkBytes_55 : List (BitVec 8) :=
  [0x4b#8, 0x11#8, 0x40#8, 0xb9#8, 0x6b#8, 0x05#8, 0x00#8, 0x11#8, 0x4b#8, 0x11#8, 0x00#8, 0xb9#8, 0xcf#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def copy_input_until_stop_blk_55 : FnMachBlock :=
  { startOff := 964,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.gpr 10#5) 0x10#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 11#5) (.gpr 11#5) 1#12 false },
      { inst := .str .W32 (.gpr 11#5) (.Offset (.gpr 10#5) 0x10#64) }
    ],
    term := some { inst := .b 0xffffffffffffff3c#64 } }

@[expose] def copy_input_until_stopMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [(.atom add_pair_to_blockAtomId 0, 1, 0), (.sym "BZ2_crc32Table" false, 0, 0)],
    blocks := (List.append (List.append [copy_input_until_stop_blk_0, copy_input_until_stop_blk_1, copy_input_until_stop_blk_2, copy_input_until_stop_blk_3, copy_input_until_stop_blk_4, copy_input_until_stop_blk_5, copy_input_until_stop_blk_6, copy_input_until_stop_blk_7, copy_input_until_stop_blk_8, copy_input_until_stop_blk_9, copy_input_until_stop_blk_10, copy_input_until_stop_blk_11, copy_input_until_stop_blk_12, copy_input_until_stop_blk_13] [copy_input_until_stop_blk_14, copy_input_until_stop_blk_15, copy_input_until_stop_blk_16, copy_input_until_stop_blk_17, copy_input_until_stop_blk_18, copy_input_until_stop_blk_19, copy_input_until_stop_blk_20, copy_input_until_stop_blk_21, copy_input_until_stop_blk_22, copy_input_until_stop_blk_23, copy_input_until_stop_blk_24, copy_input_until_stop_blk_25, copy_input_until_stop_blk_26, copy_input_until_stop_blk_27]) (List.append [copy_input_until_stop_blk_28, copy_input_until_stop_blk_29, copy_input_until_stop_blk_30, copy_input_until_stop_blk_31, copy_input_until_stop_blk_32, copy_input_until_stop_blk_33, copy_input_until_stop_blk_34, copy_input_until_stop_blk_35, copy_input_until_stop_blk_36, copy_input_until_stop_blk_37, copy_input_until_stop_blk_38, copy_input_until_stop_blk_39, copy_input_until_stop_blk_40, copy_input_until_stop_blk_41] [copy_input_until_stop_blk_42, copy_input_until_stop_blk_43, copy_input_until_stop_blk_44, copy_input_until_stop_blk_45, copy_input_until_stop_blk_46, copy_input_until_stop_blk_47, copy_input_until_stop_blk_48, copy_input_until_stop_blk_49, copy_input_until_stop_blk_50, copy_input_until_stop_blk_51, copy_input_until_stop_blk_52, copy_input_until_stop_blk_53, copy_input_until_stop_blk_54, copy_input_until_stop_blk_55])) }

@[expose] def copy_input_until_stop_blockIns_c0 : List FnBlockInHint := [
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 9#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 10#5, .i64), (.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 10#5, .i64), (.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 9#5, .i64), (.gpr 21#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 9#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 10#5, .i64), (.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 10#5, .i64), (.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 10#5, .i64), (.gpr 9#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64), (.gpr 8#5, .i64), (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 9#5, .i64), (.gpr 21#5, .i64), (.gpr 8#5, .i64), (.gpr 22#5, .i64)], hasFlags := false }
]

@[expose] def copy_input_until_stop_blockIns_c1 : List FnBlockInHint := [
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 10#5, .i64), (.gpr 9#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64), (.gpr 8#5, .i64), (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 9#5, .i64), (.gpr 21#5, .i64), (.gpr 8#5, .i64), (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 9#5, .i64), (.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 8#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 10#5, .i64), (.gpr 19#5, .i64), (.gpr 9#5, .i64), (.gpr 8#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 9#5, .i64), (.gpr 8#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 9#5, .i64), (.gpr 8#5, .i64), (.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 20#5, .i64), (.gpr 21#5, .i64), (.gpr 10#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 24#5, .i64), (.gpr 9#5, .i64), (.gpr 8#5, .i64), (.gpr 20#5, .i64), (.gpr 23#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 9#5, .i64), (.gpr 8#5, .i64), (.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 20#5, .i64), (.gpr 23#5, .i64), (.gpr 21#5, .i64), (.gpr 10#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 20#5, .i64), (.gpr 23#5, .i64), (.gpr 21#5, .i64), (.gpr 10#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 19#5, .i64), (.gpr 24#5, .i64), (.gpr 20#5, .i64), (.gpr 23#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 19#5, .i64), (.gpr 24#5, .i64), (.gpr 20#5, .i64), (.gpr 23#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 19#5, .i64), (.gpr 24#5, .i64), (.gpr 20#5, .i64), (.gpr 22#5, .i64), (.gpr 23#5, .i64), (.gpr 21#5, .i64), (.gpr 10#5, .i64)], hasFlags := false }
]

@[expose] def copy_input_until_stop_blockIns_c2 : List FnBlockInHint := [
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 23#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 10#5, .i64), (.gpr 24#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 24#5, .i64), (.gpr 20#5, .i64), (.gpr 23#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 24#5, .i64), (.gpr 20#5, .i64), (.gpr 23#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 10#5, .i64), (.gpr 19#5, .i64), (.gpr 24#5, .i64), (.gpr 9#5, .i64), (.gpr 8#5, .i64), (.gpr 20#5, .i64), (.gpr 23#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 9#5, .i64), (.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 8#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 10#5, .i64), (.gpr 19#5, .i64), (.gpr 9#5, .i64), (.gpr 8#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 9#5, .i64), (.gpr 8#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 9#5, .i64), (.gpr 11#5, .i64), (.gpr 8#5, .i64), (.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 23#5, .i64), (.gpr 21#5, .i64), (.gpr 10#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 25#5, .i64), (.gpr 20#5, .i64), (.gpr 9#5, .i64), (.gpr 8#5, .i64), (.gpr 23#5, .i64), (.gpr 24#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 9#5, .i64), (.gpr 11#5, .i64), (.gpr 8#5, .i64), (.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 23#5, .i64), (.gpr 24#5, .i64), (.gpr 21#5, .i64), (.gpr 10#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 11#5, .i64), (.gpr 20#5, .i64), (.gpr 8#5, .i64), (.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 23#5, .i64), (.gpr 24#5, .i64), (.gpr 21#5, .i64), (.gpr 10#5, .i64)], hasFlags := false }
]

@[expose] def copy_input_until_stop_blockIns_c3 : List FnBlockInHint := [
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 23#5, .i64), (.gpr 24#5, .i64), (.gpr 21#5, .i64), (.gpr 10#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 19#5, .i64), (.gpr 25#5, .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 19#5, .i64), (.gpr 25#5, .i64), (.gpr 20#5, .i64), (.gpr 23#5, .i64), (.gpr 24#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 19#5, .i64), (.gpr 25#5, .i64), (.gpr 23#5, .i64), (.gpr 22#5, .i64), (.gpr 24#5, .i64), (.gpr 21#5, .i64), (.gpr 10#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 24#5, .i64), (.gpr 21#5, .i64), (.gpr 23#5, .i64), (.gpr 10#5, .i64), (.gpr 25#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 25#5, .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 25#5, .i64), (.gpr 20#5, .i64), (.gpr 23#5, .i64), (.gpr 24#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 10#5, .i64), (.gpr 19#5, .i64), (.gpr 25#5, .i64), (.gpr 20#5, .i64), (.gpr 9#5, .i64), (.gpr 8#5, .i64), (.gpr 23#5, .i64), (.gpr 24#5, .i64), (.gpr 21#5, .i64)], hasFlags := false }
]

@[expose] def copy_input_until_stopHints : FnHints :=
  { layout := {
      frameSize := 80,
      maxCalleeStack := 0,
      regions := [.slot 0 0 8, .slot 1 8 8, .slot 2 16 8, .pad 24 8, .slot 3 32 8, .slot 4 40 8, .slot 5 48 8, .slot 6 56 8, .slot 7 64 8, .slot 8 72 8] },
    blockIns := (List.append (List.append copy_input_until_stop_blockIns_c0 copy_input_until_stop_blockIns_c1) (List.append copy_input_until_stop_blockIns_c2 copy_input_until_stop_blockIns_c3)),
    retRegs := [(.gpr 0#5, .i64)] }

-- Block 0 (%0=x0)
@[expose] def copy_input_until_stop_ir_0 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const64 0x8#64) [],  -- %1
      .pure .add64 [1, 0],  -- %2
      .load .W32 false false 0,  -- %3
      .pure (.const64 0x0#64) [],  -- %4
      .pure .or64 [0, 4],  -- %5
      .pure (.const32 0x2#32) [],  -- %6
      .pure .sub32 [3, 0],  -- %7
      .pure .subFlags32 [4, 1]  -- %8
    ],
    term := .condBr (.flags .NE 0) 6 [3] 1 [3] }

-- Block 1 (%0=x19)
@[expose] def copy_input_until_stop_ir_1 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const64 0x6c#64) [],  -- %1
      .pure .add64 [1, 0],  -- %2
      .load .X64 false true 0,  -- %3
      .pure .trunc64to32 [0],  -- %4
      .pure (.lsr64Imm 32) [1],  -- %5
      .pure .trunc64to32 [0],  -- %6
      .pure .zext32to64 [2],  -- %7
      .pure (.sbfm64 0 31) [0],  -- %8
      .pure .trunc64to32 [0],  -- %9
      .pure .sub32 [0, 3],  -- %10
      .pure .subFlags32 [1, 4]  -- %11
    ],
    term := .condBr (.flags .GE 0) 12 [] 2 [11, 3] }

-- Block 2 (%0=x19, %1=x8)
@[expose] def copy_input_until_stop_ir_2 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %2
      .pure .or64 [0, 2],  -- %3
      .pure (.const64 0x80#64) [],  -- %4
      .pure .add64 [1, 0],  -- %5
      .load .X64 false true 2,  -- %6
      .pure (.const64 0x8#64) [],  -- %7
      .pure .add64 [1, 0],  -- %8
      .load .W32 false false 0  -- %9
    ],
    term := .condBr (.eqZero32 0) 12 [] 3 [3, 9, 4, 8] }

-- Block 3 (%0=x9, %1=x19, %2=x21, %3=x8)
@[expose] def copy_input_until_stop_ir_3 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .load .X64 false true 3,  -- %4
      .load .B8 false false 0,  -- %5
      .pure (.const64 0x5c#64) [],  -- %6
      .pure .add64 [5, 0],  -- %7
      .load .X64 false true 0,  -- %8
      .pure .trunc64to32 [0],  -- %9
      .pure (.lsr64Imm 32) [1],  -- %10
      .pure .trunc64to32 [0],  -- %11
      .pure .sub32 [2, 6],  -- %12
      .pure .subFlags32 [3, 7],  -- %13
      .pure .zext32to64 [2],  -- %14
      .pure .zext32to64 [5],  -- %15
      .pure .zext32to64 [10],  -- %16
      .pure .zext32to64 [5],  -- %17
      .pure .zext32to64 [12]  -- %18
    ],
    term := .condBr (.flags .NE 5) 14 [4, 3, 17, 16, 15, 2] 4 [1, 17, 0, 16] }

-- Block 4 (%0=x10, %1=x19, %2=x22, %3=x21)
@[expose] def copy_input_until_stop_ir_4 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [3],  -- %4
      .pure (.const32 0xff#32) [],  -- %5
      .pure .sub32 [1, 0],  -- %6
      .pure .subFlags32 [2, 1]  -- %7
    ],
    term := .condBr (.flags .EQ 0) 19 [6, 5, 4] 5 [7, 6, 5, 4] }

-- Block 5 (%0=x10, %1=x19, %2=x22, %3=x21)
@[expose] def copy_input_until_stop_ir_5 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [3],  -- %4
      .pure (.const32 0x1#32) [],  -- %5
      .pure .add32 [1, 0],  -- %6
      .pure .zext32to64 [0]  -- %7
    ],
    term := .jump 21 [6, 0, 5, 4] }

-- Block 6 (%0=x19)
@[expose] def copy_input_until_stop_ir_6 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const64 0x6c#64) [],  -- %1
      .pure .add64 [1, 0],  -- %2
      .load .X64 false true 0,  -- %3
      .pure .trunc64to32 [0],  -- %4
      .pure (.lsr64Imm 32) [1],  -- %5
      .pure .trunc64to32 [0],  -- %6
      .pure .zext32to64 [2],  -- %7
      .pure (.sbfm64 0 31) [0],  -- %8
      .pure .trunc64to32 [0],  -- %9
      .pure .sub32 [0, 3],  -- %10
      .pure .subFlags32 [1, 4]  -- %11
    ],
    term := .condBr (.flags .GE 0) 12 [] 7 [11, 3] }

-- Block 7 (%0=x19, %1=x8)
@[expose] def copy_input_until_stop_ir_7 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %2
      .pure .or64 [0, 2],  -- %3
      .pure (.const64 0x80#64) [],  -- %4
      .pure .add64 [1, 0],  -- %5
      .load .X64 false true 2,  -- %6
      .pure (.const64 0x8#64) [],  -- %7
      .pure .add64 [1, 0],  -- %8
      .load .W32 false false 0  -- %9
    ],
    term := .condBr (.eqZero32 0) 12 [] 8 [9, 3, 4, 8] }

-- Block 8 (%0=x19, %1=x9, %2=x21, %3=x8)
@[expose] def copy_input_until_stop_ir_8 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x10#64) [],  -- %4
      .pure .add64 [4, 0],  -- %5
      .load .W32 false false 0  -- %6
    ],
    term := .condBr (.eqZero32 0) 12 [] 9 [5, 6, 4, 3] }

-- Block 9 (%0=x9, %1=x19, %2=x21, %3=x8)
@[expose] def copy_input_until_stop_ir_9 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .load .X64 false true 3,  -- %4
      .load .B8 false false 0,  -- %5
      .pure (.const64 0x5c#64) [],  -- %6
      .pure .add64 [5, 0],  -- %7
      .load .X64 false true 0,  -- %8
      .pure .trunc64to32 [0],  -- %9
      .pure (.lsr64Imm 32) [1],  -- %10
      .pure .trunc64to32 [0],  -- %11
      .pure .sub32 [2, 6],  -- %12
      .pure .subFlags32 [3, 7],  -- %13
      .pure .zext32to64 [2],  -- %14
      .pure .zext32to64 [5],  -- %15
      .pure .zext32to64 [10],  -- %16
      .pure .zext32to64 [5],  -- %17
      .pure .zext32to64 [12]  -- %18
    ],
    term := .condBr (.flags .NE 5) 16 [4, 3, 17, 16, 15, 2] 10 [1, 17, 0, 16] }

-- Block 10 (%0=x10, %1=x19, %2=x22, %3=x21)
@[expose] def copy_input_until_stop_ir_10 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [3],  -- %4
      .pure (.const32 0xff#32) [],  -- %5
      .pure .sub32 [1, 0],  -- %6
      .pure .subFlags32 [2, 1]  -- %7
    ],
    term := .condBr (.flags .EQ 0) 38 [6, 5, 4] 11 [7, 6, 5, 4] }

-- Block 11 (%0=x10, %1=x19, %2=x22, %3=x21)
@[expose] def copy_input_until_stop_ir_11 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [3],  -- %4
      .pure (.const32 0x1#32) [],  -- %5
      .pure .add32 [1, 0],  -- %6
      .pure .zext32to64 [0]  -- %7
    ],
    term := .jump 40 [6, 0, 5, 4] }

-- Block 12 (no params)
@[expose] def copy_input_until_stop_ir_12 : BasicBlock :=
  { params := [],
    ops := [
      .pure (.const32 0x0#32) [],  -- %0
      .pure (.const32 0x0#32) [],  -- %1
      .pure .or32 [1, 0],  -- %2
      .pure .zext32to64 [0]  -- %3
    ],
    term := .jump 13 [0] }

-- Block 13 (%0=x20)
@[expose] def copy_input_until_stop_ir_13 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %1
      .pure .trunc64to32 [1],  -- %2
      .pure .or32 [1, 0],  -- %3
      .pure .zext32to64 [0]  -- %4
    ],
    term := .ret [0] }

-- Block 14 (%0=x10, %1=x9, %2=x19, %3=x21, %4=x8, %5=x22)
@[expose] def copy_input_until_stop_ir_14 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [5],  -- %6
      .pure (.const32 0x1#32) [],  -- %7
      .pure .sub32 [1, 0],  -- %8
      .pure .subFlags32 [2, 1]  -- %9
    ],
    term := .condBr (.flags .NE 0) 18 [8, 7, 4, 6] 15 [7, 8, 6, 5, 4] }

-- Block 15 (%0=x19, %1=x9, %2=x21, %3=x8, %4=x22)
@[expose] def copy_input_until_stop_ir_15 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x288#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .load .W32 false false 0,  -- %7
      .pure .trunc64to32 [6],  -- %8
      .pure (.const32 0xff#32) [],  -- %9
      .pure .and32 [1, 0],  -- %10
      .pure (.symAddr 1 0) [],  -- %11
      .pure (.lsr32Imm 24) [4],  -- %12
      .pure .xor32 [2, 0],  -- %13
      .pure .zext32to64 [0],  -- %14
      .pure (.shl64Imm 2) [0],  -- %15
      .pure .add64 [4, 0],  -- %16
      .load .W32 false false 0,  -- %17
      .pure (.shl32Imm 8) [10],  -- %18
      .pure .xor32 [1, 0],  -- %19
      .pure (.const64 0x40#64) [],  -- %20
      .pure .add64 [20, 0],  -- %21
      .load .X64 false true 0,  -- %22
      .pure (.const64 0x288#64) [],  -- %23
      .pure .add64 [23, 0],  -- %24
      .store .W32 0 5,  -- effect
      .pure (.const32 0x1#32) [],  -- %25
      .pure .add64 [23, 24],  -- %26
      .store .B8 0 1,  -- effect
      .pure .add64 [4, 23],  -- %27
      .pure .trunc64to32 [26],  -- %28
      .store .B8 1 0,  -- effect
      .pure (.const64 0x6c#64) [],  -- %29
      .pure .add64 [29, 0],  -- %30
      .load .W32 false false 0,  -- %31
      .pure (.const64 0x5c#64) [],  -- %32
      .pure .add64 [32, 0],  -- %33
      .pure .trunc64to32 [29],  -- %34
      .store .W32 1 0,  -- effect
      .pure (.const32 0x1#32) [],  -- %35
      .pure .add32 [4, 0],  -- %36
      .pure (.const64 0x6c#64) [],  -- %37
      .pure .add64 [37, 0],  -- %38
      .store .W32 0 2  -- effect
    ],
    term := .jump 22 [38, 34, 36] }

-- Block 16 (%0=x10, %1=x9, %2=x19, %3=x21, %4=x8, %5=x22)
@[expose] def copy_input_until_stop_ir_16 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [5],  -- %6
      .pure (.const32 0x1#32) [],  -- %7
      .pure .sub32 [1, 0],  -- %8
      .pure .subFlags32 [2, 1]  -- %9
    ],
    term := .condBr (.flags .NE 0) 37 [8, 7, 4, 6] 17 [7, 8, 6, 5, 4] }

-- Block 17 (%0=x19, %1=x9, %2=x21, %3=x8, %4=x22)
@[expose] def copy_input_until_stop_ir_17 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x288#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .load .W32 false false 0,  -- %7
      .pure .trunc64to32 [6],  -- %8
      .pure (.const32 0xff#32) [],  -- %9
      .pure .and32 [1, 0],  -- %10
      .pure (.symAddr 1 0) [],  -- %11
      .pure (.lsr32Imm 24) [4],  -- %12
      .pure .xor32 [2, 0],  -- %13
      .pure .zext32to64 [0],  -- %14
      .pure (.shl64Imm 2) [0],  -- %15
      .pure .add64 [4, 0],  -- %16
      .load .W32 false false 0,  -- %17
      .pure (.shl32Imm 8) [10],  -- %18
      .pure .xor32 [1, 0],  -- %19
      .pure (.const64 0x40#64) [],  -- %20
      .pure .add64 [20, 0],  -- %21
      .load .X64 false true 0,  -- %22
      .pure (.const64 0x288#64) [],  -- %23
      .pure .add64 [23, 0],  -- %24
      .store .W32 0 5,  -- effect
      .pure (.const32 0x1#32) [],  -- %25
      .pure .add64 [23, 24],  -- %26
      .store .B8 0 1,  -- effect
      .pure .add64 [4, 23],  -- %27
      .pure .trunc64to32 [26],  -- %28
      .store .B8 1 0,  -- effect
      .pure (.const64 0x6c#64) [],  -- %29
      .pure .add64 [29, 0],  -- %30
      .load .W32 false false 0,  -- %31
      .pure (.const64 0x5c#64) [],  -- %32
      .pure .add64 [32, 0],  -- %33
      .pure .trunc64to32 [29],  -- %34
      .store .W32 1 0,  -- effect
      .pure (.const32 0x1#32) [],  -- %35
      .pure .add32 [4, 0],  -- %36
      .pure (.const64 0x6c#64) [],  -- %37
      .pure .add64 [37, 0],  -- %38
      .store .W32 0 2  -- effect
    ],
    term := .jump 41 [38, 34, 36] }

-- Block 18 (%0=x9, %1=x19, %2=x22, %3=x21)
@[expose] def copy_input_until_stop_ir_18 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [3],  -- %4
      .pure (.const32 0x100#32) [],  -- %5
      .pure .sub32 [1, 0],  -- %6
      .pure .subFlags32 [2, 1]  -- %7
    ],
    term := .condBr (.flags .CS 0) 20 [6, 5, 4] 19 [6, 5, 4] }

-- Block 19 (%0=x19, %1=x22, %2=x21)
@[expose] def copy_input_until_stop_ir_19 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %3
      .pure .or64 [0, 3],  -- %4
      .call 0 [0] 0  -- call (void)
    ],
    term := .jump 20 [4, 3, 2] }

-- Block 20 (%0=x19, %1=x22, %2=x21)
@[expose] def copy_input_until_stop_ir_20 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const32 0x1#32) [],  -- %3
      .pure (.const64 0x5c#64) [],  -- %4
      .pure .add64 [4, 0],  -- %5
      .pure .trunc64to32 [4],  -- %6
      .store .W32 1 0,  -- effect
      .pure .zext32to64 [3]  -- %7
    ],
    term := .jump 21 [7, 0, 6, 5] }

-- Block 21 (%0=x19, %1=x8, %2=x22, %3=x21)
@[expose] def copy_input_until_stop_ir_21 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x60#64) [],  -- %4
      .pure .add64 [4, 0],  -- %5
      .pure .trunc64to32 [4],  -- %6
      .store .W32 1 0  -- effect
    ],
    term := .jump 22 [6, 4, 3] }

-- Block 22 (%0=x19, %1=x22, %2=x21)
@[expose] def copy_input_until_stop_ir_22 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .load .X64 false true 2,  -- %3
      .pure (.const64 0x8#64) [],  -- %4
      .pure .add64 [1, 0],  -- %5
      .load .X64 false true 0,  -- %6
      .pure .trunc64to32 [0],  -- %7
      .pure (.lsr64Imm 32) [1],  -- %8
      .pure .trunc64to32 [0],  -- %9
      .load .X64 false true 6,  -- %10
      .pure (.const64 0x1#64) [],  -- %11
      .pure .add64 [1, 0],  -- %12
      .pure (.const32 0x1#32) [],  -- %13
      .pure .sub32 [6, 0],  -- %14
      .pure (.const32 0x1#32) [],  -- %15
      .pure .add32 [6, 0],  -- %16
      .pure .addFlags32 [7, 1],  -- %17
      .store .X64 14 5,  -- effect
      .pure .zext32to64 [3],  -- %18
      .pure .zext32to64 [2],  -- %19
      .pure (.shl64Imm 32) [0],  -- %20
      .pure .or64 [2, 0],  -- %21
      .pure (.const64 0x8#64) [],  -- %22
      .pure .add64 [19, 0],  -- %23
      .store .X64 0 2,  -- effect
      .pure .zext32to64 [9],  -- %24
      .pure .zext32to64 [10]  -- %25
    ],
    term := .condBr (.flags .CC 8) 24 [25, 1, 13, 24, 23] 23 [22, 25, 0, 13, 24, 23] }

-- Block 23 (%0=x10, %1=x19, %2=x9, %3=x8, %4=x22, %5=x21)
@[expose] def copy_input_until_stop_ir_23 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x10#64) [],  -- %6
      .pure .add64 [6, 0],  -- %7
      .load .W32 false false 0,  -- %8
      .pure (.const32 0x1#32) [],  -- %9
      .pure .add32 [1, 0],  -- %10
      .pure (.const64 0x10#64) [],  -- %11
      .pure .add64 [11, 0],  -- %12
      .store .W32 0 2  -- effect
    ],
    term := .jump 24 [11, 10, 9, 8, 7] }

-- Block 24 (%0=x19, %1=x9, %2=x8, %3=x22, %4=x21)
@[expose] def copy_input_until_stop_ir_24 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x6c#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .load .X64 false true 0,  -- %7
      .pure .trunc64to32 [0],  -- %8
      .pure (.lsr64Imm 32) [1],  -- %9
      .pure .trunc64to32 [0],  -- %10
      .pure (.const32 0x1#32) [],  -- %11
      .pure .sub32 [3, 1],  -- %12
      .pure .subFlags32 [4, 2],  -- %13
      .pure .zext32to64 [2],  -- %14
      .pure .zext32to64 [3],  -- %15
      .pure .zext32to64 [7]  -- %16
    ],
    term := .condBr (.flags .GE 3) 13 [2] 25 [15, 14, 16, 13, 1, 12, 0] }

-- Block 25 (%0=x9, %1=x8, %2=x19, %3=x22, %4=x20, %5=x21, %6=x10)
@[expose] def copy_input_until_stop_ir_25 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.symAddr 1 0) []  -- %7
    ],
    term := .jump 27 [7, 6, 5, 4, 3, 0, 2, 1] }

-- Block 26 (%0=x19, %1=x24, %2=x9, %3=x8, %4=x20, %5=x23, %6=x21)
@[expose] def copy_input_until_stop_ir_26 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x6c#64) [],  -- %7
      .pure .add64 [7, 0],  -- %8
      .load .X64 false true 0,  -- %9
      .pure .trunc64to32 [0],  -- %10
      .pure (.lsr64Imm 32) [1],  -- %11
      .pure .trunc64to32 [0],  -- %12
      .pure (.const32 0x0#32) [],  -- %13
      .pure .trunc64to32 [12],  -- %14
      .pure .or32 [1, 0],  -- %15
      .pure .sub32 [5, 3],  -- %16
      .pure .subFlags32 [6, 4],  -- %17
      .pure .zext32to64 [2],  -- %18
      .pure .zext32to64 [8]  -- %19
    ],
    term := .condBr (.flags .GE 2) 36 [] 27 [17, 16, 19, 1, 15, 14, 13, 0] }

-- Block 27 (%0=x9, %1=x8, %2=x19, %3=x22, %4=x20, %5=x23, %6=x21, %7=x10)
@[expose] def copy_input_until_stop_ir_27 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [7]  -- %8
    ],
    term := .condBr (.eqZero32 0) 36 [] 28 [7, 6, 5, 4, 3, 2, 1] }

-- Block 28 (%0=x8, %1=x19, %2=x22, %3=x20, %4=x23, %5=x21, %6=x10)
@[expose] def copy_input_until_stop_ir_28 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .B8 false false 6,  -- %7
      .pure (.const64 0x60#64) [],  -- %8
      .pure .add64 [7, 0],  -- %9
      .load .W32 false false 0,  -- %10
      .pure .trunc64to32 [8],  -- %11
      .pure .sub32 [0, 4],  -- %12
      .pure .subFlags32 [1, 5],  -- %13
      .pure .zext32to64 [3],  -- %14
      .pure .zext32to64 [7],  -- %15
      .pure .zext32to64 [5],  -- %16
      .pure .zext32to64 [9]  -- %17
    ],
    term := .condBr (.flags .NE 4) 31 [3, 16, 2, 14, 15, 13, 12, 11] 29 [1, 16, 0, 14, 13, 12] }

-- Block 29 (%0=x8, %1=x19, %2=x24, %3=x20, %4=x23, %5=x21)
@[expose] def copy_input_until_stop_ir_29 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [5],  -- %6
      .pure (.const32 0xff#32) [],  -- %7
      .pure .sub32 [1, 0],  -- %8
      .pure .subFlags32 [2, 1]  -- %9
    ],
    term := .condBr (.flags .EQ 0) 33 [8, 7, 6, 5, 4] 30 [9, 8, 7, 6, 5, 4] }

-- Block 30 (%0=x8, %1=x19, %2=x24, %3=x20, %4=x23, %5=x21)
@[expose] def copy_input_until_stop_ir_30 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [5],  -- %6
      .pure (.const32 0x1#32) [],  -- %7
      .pure .add32 [1, 0],  -- %8
      .pure (.const64 0x60#64) [],  -- %9
      .pure .add64 [8, 0],  -- %10
      .store .W32 0 2  -- effect
    ],
    term := .jump 34 [9, 8, 7, 6, 5] }

-- Block 31 (%0=x8, %1=x19, %2=x24, %3=x20, %4=x22, %5=x23, %6=x21, %7=x10)
@[expose] def copy_input_until_stop_ir_31 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [7],  -- %8
      .pure (.const32 0x1#32) [],  -- %9
      .pure .sub32 [1, 0],  -- %10
      .pure .subFlags32 [2, 1]  -- %11
    ],
    term := .condBr (.flags .NE 0) 33 [10, 9, 8, 6, 5] 32 [10, 7, 6, 5, 8, 4, 9] }

-- Block 32 (%0=x19, %1=x22, %2=x23, %3=x21, %4=x20, %5=x10, %6=x24)
@[expose] def copy_input_until_stop_ir_32 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x288#64) [],  -- %7
      .pure .add64 [7, 0],  -- %8
      .load .W32 false false 0,  -- %9
      .pure .trunc64to32 [8],  -- %10
      .pure (.lsr32Imm 24) [1],  -- %11
      .pure .xor32 [1, 0],  -- %12
      .pure .zext32to64 [0],  -- %13
      .pure (.shl64Imm 2) [0],  -- %14
      .pure .add64 [12, 0],  -- %15
      .load .W32 false false 0,  -- %16
      .pure .trunc64to32 [15],  -- %17
      .pure .zext32to64 [0],  -- %18
      .pure .add64 [15, 0],  -- %19
      .pure .trunc64to32 [15],  -- %20
      .store .B8 1 0,  -- effect
      .pure (.shl32Imm 8) [11],  -- %21
      .pure .xor32 [5, 0],  -- %22
      .pure (.const64 0x40#64) [],  -- %23
      .pure .add64 [23, 0],  -- %24
      .load .X64 false true 0,  -- %25
      .pure (.const64 0x288#64) [],  -- %26
      .pure .add64 [26, 0],  -- %27
      .store .W32 0 5,  -- effect
      .pure .trunc64to32 [22],  -- %28
      .pure .sext32to64 [0],  -- %29
      .pure .add64 [4, 0],  -- %30
      .pure .trunc64to32 [29],  -- %31
      .store .B8 1 0,  -- effect
      .pure (.const64 0x6c#64) [],  -- %32
      .pure .add64 [32, 0],  -- %33
      .load .W32 false false 0,  -- %34
      .pure (.const64 0x5c#64) [],  -- %35
      .pure .add64 [35, 0],  -- %36
      .pure .trunc64to32 [30],  -- %37
      .store .W32 1 0,  -- effect
      .pure (.const32 0x1#32) [],  -- %38
      .pure .add32 [4, 0],  -- %39
      .pure (.const64 0x6c#64) [],  -- %40
      .pure .add64 [40, 0],  -- %41
      .store .W32 0 2  -- effect
    ],
    term := .jump 34 [41, 35, 37, 39, 38] }

-- Block 33 (%0=x19, %1=x24, %2=x20, %3=x23, %4=x21)
@[expose] def copy_input_until_stop_ir_33 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %5
      .pure .or64 [0, 5],  -- %6
      .call 0 [0] 0,  -- call (void)
      .pure .trunc64to32 [5],  -- %7
      .pure .zext32to64 [0],  -- %8
      .pure .trunc64to32 [6],  -- %9
      .pure .zext32to64 [0],  -- %10
      .pure (.shl64Imm 32) [0],  -- %11
      .pure .or64 [3, 0],  -- %12
      .pure (.const64 0x5c#64) [],  -- %13
      .pure .add64 [13, 0],  -- %14
      .store .X64 0 2  -- effect
    ],
    term := .jump 34 [14, 13, 12, 11, 10] }

-- Block 34 (%0=x19, %1=x24, %2=x20, %3=x23, %4=x21)
@[expose] def copy_input_until_stop_ir_34 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .X64 false true 4,  -- %5
      .pure (.const64 0x8#64) [],  -- %6
      .pure .add64 [1, 0],  -- %7
      .load .X64 false true 0,  -- %8
      .pure .trunc64to32 [0],  -- %9
      .pure (.lsr64Imm 32) [1],  -- %10
      .pure .trunc64to32 [0],  -- %11
      .load .X64 false true 6,  -- %12
      .pure (.const64 0x1#64) [],  -- %13
      .pure .add64 [1, 0],  -- %14
      .pure (.const32 0x1#32) [],  -- %15
      .pure .sub32 [6, 0],  -- %16
      .pure (.const32 0x1#32) [],  -- %17
      .pure .add32 [6, 0],  -- %18
      .pure .addFlags32 [7, 1],  -- %19
      .store .X64 14 5,  -- effect
      .pure .zext32to64 [3],  -- %20
      .pure .zext32to64 [2],  -- %21
      .pure (.shl64Imm 32) [0],  -- %22
      .pure .or64 [2, 0],  -- %23
      .pure (.const64 0x8#64) [],  -- %24
      .pure .add64 [19, 0],  -- %25
      .store .X64 0 2,  -- effect
      .pure .zext32to64 [9],  -- %26
      .pure .zext32to64 [10]  -- %27
    ],
    term := .condBr (.flags .CC 8) 26 [27, 26, 1, 13, 25, 24, 23] 35 [22, 27, 26, 0, 13, 25, 24, 23] }

-- Block 35 (%0=x10, %1=x19, %2=x24, %3=x9, %4=x8, %5=x20, %6=x23, %7=x21)
@[expose] def copy_input_until_stop_ir_35 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x10#64) [],  -- %8
      .pure .add64 [8, 0],  -- %9
      .load .W32 false false 0,  -- %10
      .pure (.const32 0x1#32) [],  -- %11
      .pure .add32 [1, 0],  -- %12
      .pure (.const64 0x10#64) [],  -- %13
      .pure .add64 [13, 0],  -- %14
      .store .W32 0 2  -- effect
    ],
    term := .jump 26 [13, 12, 11, 10, 9, 8, 7] }

-- Block 36 (no params)
@[expose] def copy_input_until_stop_ir_36 : BasicBlock :=
  { params := [],
    ops := [
      .pure (.const32 0x1#32) [],  -- %0
      .pure .zext32to64 [0]  -- %1
    ],
    term := .jump 13 [0] }

-- Block 37 (%0=x9, %1=x19, %2=x22, %3=x21)
@[expose] def copy_input_until_stop_ir_37 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [3],  -- %4
      .pure (.const32 0x100#32) [],  -- %5
      .pure .sub32 [1, 0],  -- %6
      .pure .subFlags32 [2, 1]  -- %7
    ],
    term := .condBr (.flags .CS 0) 39 [6, 5, 4] 38 [6, 5, 4] }

-- Block 38 (%0=x19, %1=x22, %2=x21)
@[expose] def copy_input_until_stop_ir_38 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %3
      .pure .or64 [0, 3],  -- %4
      .call 0 [0] 0  -- call (void)
    ],
    term := .jump 39 [4, 3, 2] }

-- Block 39 (%0=x19, %1=x22, %2=x21)
@[expose] def copy_input_until_stop_ir_39 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const32 0x1#32) [],  -- %3
      .pure (.const64 0x5c#64) [],  -- %4
      .pure .add64 [4, 0],  -- %5
      .pure .trunc64to32 [4],  -- %6
      .store .W32 1 0,  -- effect
      .pure .zext32to64 [3]  -- %7
    ],
    term := .jump 40 [7, 0, 6, 5] }

-- Block 40 (%0=x19, %1=x8, %2=x22, %3=x21)
@[expose] def copy_input_until_stop_ir_40 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x60#64) [],  -- %4
      .pure .add64 [4, 0],  -- %5
      .pure .trunc64to32 [4],  -- %6
      .store .W32 1 0  -- effect
    ],
    term := .jump 41 [6, 4, 3] }

-- Block 41 (%0=x19, %1=x22, %2=x21)
@[expose] def copy_input_until_stop_ir_41 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .load .X64 false true 2,  -- %3
      .pure (.const64 0x8#64) [],  -- %4
      .pure .add64 [1, 0],  -- %5
      .load .X64 false true 0,  -- %6
      .pure .trunc64to32 [0],  -- %7
      .pure (.lsr64Imm 32) [1],  -- %8
      .pure .trunc64to32 [0],  -- %9
      .load .X64 false true 6,  -- %10
      .pure (.const64 0x1#64) [],  -- %11
      .pure .add64 [1, 0],  -- %12
      .pure (.const32 0x1#32) [],  -- %13
      .pure .sub32 [6, 0],  -- %14
      .pure (.const32 0x1#32) [],  -- %15
      .pure .add32 [6, 0],  -- %16
      .pure .addFlags32 [7, 1],  -- %17
      .store .X64 14 5,  -- effect
      .pure .zext32to64 [3],  -- %18
      .pure .zext32to64 [2],  -- %19
      .pure (.shl64Imm 32) [0],  -- %20
      .pure .or64 [2, 0],  -- %21
      .pure (.const64 0x8#64) [],  -- %22
      .pure .add64 [19, 0],  -- %23
      .store .X64 0 2,  -- effect
      .pure .zext32to64 [9],  -- %24
      .pure .zext32to64 [10]  -- %25
    ],
    term := .condBr (.flags .CC 8) 43 [25, 1, 13, 24, 23] 42 [22, 25, 0, 13, 24, 23] }

-- Block 42 (%0=x10, %1=x19, %2=x9, %3=x8, %4=x22, %5=x21)
@[expose] def copy_input_until_stop_ir_42 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x10#64) [],  -- %6
      .pure .add64 [6, 0],  -- %7
      .load .W32 false false 0,  -- %8
      .pure (.const32 0x1#32) [],  -- %9
      .pure .add32 [1, 0],  -- %10
      .pure (.const64 0x10#64) [],  -- %11
      .pure .add64 [11, 0],  -- %12
      .store .W32 0 2  -- effect
    ],
    term := .jump 43 [11, 10, 9, 8, 7] }

-- Block 43 (%0=x19, %1=x9, %2=x8, %3=x22, %4=x21)
@[expose] def copy_input_until_stop_ir_43 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x6c#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .load .X64 false true 0,  -- %7
      .pure .trunc64to32 [0],  -- %8
      .pure (.lsr64Imm 32) [1],  -- %9
      .pure .trunc64to32 [0],  -- %10
      .pure (.const64 0x10#64) [],  -- %11
      .pure .add64 [11, 0],  -- %12
      .load .W32 false false 0,  -- %13
      .pure (.const32 0x1#32) [],  -- %14
      .pure (.const32 0x1#32) [],  -- %15
      .pure (.const32 0x1#32) [],  -- %16
      .pure .sub32 [3, 0],  -- %17
      .pure .sub32 [9, 7],  -- %18
      .pure .subFlags32 [10, 8],  -- %19
      .pure (.const64 0x10#64) [],  -- %20
      .pure .add64 [20, 0],  -- %21
      .store .W32 0 4,  -- effect
      .pure .zext32to64 [6],  -- %22
      .pure .zext32to64 [5],  -- %23
      .pure .zext32to64 [9],  -- %24
      .pure .zext32to64 [16]  -- %25
    ],
    term := .condBr (.flags .GE 6) 13 [3] 44 [24, 2, 23, 25, 22, 1, 21, 0] }

-- Block 44 (%0=x9, %1=x11, %2=x8, %3=x19, %4=x22, %5=x23, %6=x21, %7=x10)
@[expose] def copy_input_until_stop_ir_44 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.symAddr 1 0) []  -- %8
    ],
    term := .jump 46 [8, 7, 6, 5, 4, 3, 0, 2, 1] }

-- Block 45 (%0=x19, %1=x25, %2=x20, %3=x9, %4=x8, %5=x23, %6=x24, %7=x21)
@[expose] def copy_input_until_stop_ir_45 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x6c#64) [],  -- %8
      .pure .add64 [8, 0],  -- %9
      .load .X64 false true 0,  -- %10
      .pure .trunc64to32 [0],  -- %11
      .pure (.lsr64Imm 32) [1],  -- %12
      .pure .trunc64to32 [0],  -- %13
      .pure (.const64 0x10#64) [],  -- %14
      .pure .add64 [14, 0],  -- %15
      .load .W32 false false 0,  -- %16
      .pure (.const32 0x0#32) [],  -- %17
      .pure .trunc64to32 [16],  -- %18
      .pure .or32 [1, 0],  -- %19
      .pure (.const32 0x1#32) [],  -- %20
      .pure .sub32 [4, 0],  -- %21
      .pure .sub32 [10, 8],  -- %22
      .pure .subFlags32 [11, 9],  -- %23
      .pure (.const64 0x10#64) [],  -- %24
      .pure .add64 [24, 0],  -- %25
      .store .W32 0 4,  -- effect
      .pure .zext32to64 [4],  -- %26
      .pure .zext32to64 [7],  -- %27
      .pure .zext32to64 [16]  -- %28
    ],
    term := .condBr (.flags .GE 5) 13 [26] 46 [25, 2, 24, 28, 1, 23, 22, 21, 0] }

-- Block 46 (%0=x9, %1=x11, %2=x8, %3=x19, %4=x22, %5=x23, %6=x24, %7=x21, %8=x10)
@[expose] def copy_input_until_stop_ir_46 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x1#32) [],  -- %9
      .pure .trunc64to32 [9],  -- %10
      .pure .zext32to64 [1],  -- %11
      .pure .zext32to64 [2]  -- %12
    ],
    term := .condBr (.eqZero32 2) 13 [1] 47 [11, 0, 10, 9, 8, 7, 6, 5, 4] }

-- Block 47 (%0=x11, %1=x20, %2=x8, %3=x19, %4=x22, %5=x23, %6=x24, %7=x21, %8=x10)
@[expose] def copy_input_until_stop_ir_47 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [8]  -- %9
    ],
    term := .condBr (.eqZero32 0) 13 [8] 48 [7, 6, 5, 4, 3, 2, 1, 8] }

-- Block 48 (%0=x8, %1=x19, %2=x22, %3=x23, %4=x24, %5=x21, %6=x10, %7=x20)
@[expose] def copy_input_until_stop_ir_48 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .B8 false false 7,  -- %8
      .pure (.const64 0x60#64) [],  -- %9
      .pure .add64 [8, 0],  -- %10
      .load .W32 false false 0,  -- %11
      .pure .trunc64to32 [9],  -- %12
      .pure .sub32 [0, 4],  -- %13
      .pure .subFlags32 [1, 5],  -- %14
      .pure .zext32to64 [3],  -- %15
      .pure .zext32to64 [7],  -- %16
      .pure .zext32to64 [5],  -- %17
      .pure .zext32to64 [9]  -- %18
    ],
    term := .condBr (.flags .NE 4) 51 [3, 17, 2, 15, 16, 14, 13, 12, 11] 49 [1, 17, 0, 15, 11, 14, 13] }

-- Block 49 (%0=x8, %1=x19, %2=x25, %3=x23, %4=x20, %5=x24, %6=x21)
@[expose] def copy_input_until_stop_ir_49 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [6],  -- %7
      .pure (.const32 0xff#32) [],  -- %8
      .pure .sub32 [1, 0],  -- %9
      .pure .subFlags32 [2, 1]  -- %10
    ],
    term := .condBr (.flags .EQ 0) 53 [9, 8, 7, 6, 5, 4] 50 [10, 9, 8, 6, 7, 5, 4] }

-- Block 50 (%0=x8, %1=x19, %2=x25, %3=x20, %4=x23, %5=x24, %6=x21)
@[expose] def copy_input_until_stop_ir_50 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [6],  -- %7
      .pure (.const32 0x1#32) [],  -- %8
      .pure .add32 [1, 0],  -- %9
      .pure (.const64 0x60#64) [],  -- %10
      .pure .add64 [9, 0],  -- %11
      .store .W32 0 2  -- effect
    ],
    term := .jump 54 [10, 9, 8, 7, 6, 5] }

-- Block 51 (%0=x8, %1=x19, %2=x25, %3=x23, %4=x22, %5=x24, %6=x21, %7=x10, %8=x20)
@[expose] def copy_input_until_stop_ir_51 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [8],  -- %9
      .pure (.const32 0x1#32) [],  -- %10
      .pure .sub32 [1, 0],  -- %11
      .pure .subFlags32 [2, 1]  -- %12
    ],
    term := .condBr (.flags .NE 0) 53 [11, 10, 9, 4, 7, 6] 52 [11, 8, 7, 6, 9, 5, 10, 4] }

-- Block 52 (%0=x19, %1=x22, %2=x24, %3=x21, %4=x23, %5=x10, %6=x25, %7=x20)
@[expose] def copy_input_until_stop_ir_52 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x288#64) [],  -- %8
      .pure .add64 [8, 0],  -- %9
      .load .W32 false false 0,  -- %10
      .pure .trunc64to32 [9],  -- %11
      .pure (.lsr32Imm 24) [1],  -- %12
      .pure .xor32 [1, 0],  -- %13
      .pure .zext32to64 [0],  -- %14
      .pure (.shl64Imm 2) [0],  -- %15
      .pure .add64 [13, 0],  -- %16
      .load .W32 false false 0,  -- %17
      .pure .trunc64to32 [16],  -- %18
      .pure .zext32to64 [0],  -- %19
      .pure .add64 [16, 0],  -- %20
      .pure .trunc64to32 [16],  -- %21
      .store .B8 1 0,  -- effect
      .pure (.shl32Imm 8) [11],  -- %22
      .pure .xor32 [5, 0],  -- %23
      .pure (.const64 0x40#64) [],  -- %24
      .pure .add64 [24, 0],  -- %25
      .load .X64 false true 0,  -- %26
      .pure (.const64 0x288#64) [],  -- %27
      .pure .add64 [27, 0],  -- %28
      .store .W32 0 5,  -- effect
      .pure .trunc64to32 [23],  -- %29
      .pure .sext32to64 [0],  -- %30
      .pure .add64 [4, 0],  -- %31
      .pure .trunc64to32 [30],  -- %32
      .store .B8 1 0,  -- effect
      .pure (.const64 0x6c#64) [],  -- %33
      .pure .add64 [33, 0],  -- %34
      .load .W32 false false 0,  -- %35
      .pure (.const64 0x5c#64) [],  -- %36
      .pure .add64 [36, 0],  -- %37
      .pure .trunc64to32 [31],  -- %38
      .store .W32 1 0,  -- effect
      .pure (.const32 0x1#32) [],  -- %39
      .pure .add32 [4, 0],  -- %40
      .pure (.const64 0x6c#64) [],  -- %41
      .pure .add64 [41, 0],  -- %42
      .store .W32 0 2  -- effect
    ],
    term := .jump 54 [42, 36, 35, 38, 40, 39] }

-- Block 53 (%0=x19, %1=x25, %2=x23, %3=x20, %4=x24, %5=x21)
@[expose] def copy_input_until_stop_ir_53 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %6
      .pure .or64 [0, 6],  -- %7
      .call 0 [0] 0,  -- call (void)
      .pure .trunc64to32 [6],  -- %8
      .pure .zext32to64 [0],  -- %9
      .pure .trunc64to32 [7],  -- %10
      .pure .zext32to64 [0],  -- %11
      .pure (.shl64Imm 32) [0],  -- %12
      .pure .or64 [3, 0],  -- %13
      .pure (.const64 0x5c#64) [],  -- %14
      .pure .add64 [14, 0],  -- %15
      .store .X64 0 2  -- effect
    ],
    term := .jump 54 [15, 14, 12, 13, 11, 10] }

-- Block 54 (%0=x19, %1=x25, %2=x20, %3=x23, %4=x24, %5=x21)
@[expose] def copy_input_until_stop_ir_54 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .X64 false true 5,  -- %6
      .pure (.const64 0x8#64) [],  -- %7
      .pure .add64 [1, 0],  -- %8
      .load .X64 false true 0,  -- %9
      .pure .trunc64to32 [0],  -- %10
      .pure (.lsr64Imm 32) [1],  -- %11
      .pure .trunc64to32 [0],  -- %12
      .load .X64 false true 6,  -- %13
      .pure (.const64 0x1#64) [],  -- %14
      .pure .add64 [1, 0],  -- %15
      .pure (.const32 0x1#32) [],  -- %16
      .pure .sub32 [6, 0],  -- %17
      .pure (.const32 0x1#32) [],  -- %18
      .pure .add32 [6, 0],  -- %19
      .pure .addFlags32 [7, 1],  -- %20
      .store .X64 14 5,  -- effect
      .pure .zext32to64 [3],  -- %21
      .pure .zext32to64 [2],  -- %22
      .pure (.shl64Imm 32) [0],  -- %23
      .pure .or64 [2, 0],  -- %24
      .pure (.const64 0x8#64) [],  -- %25
      .pure .add64 [19, 0],  -- %26
      .store .X64 0 2,  -- effect
      .pure .zext32to64 [9],  -- %27
      .pure .zext32to64 [10]  -- %28
    ],
    term := .condBr (.flags .CC 8) 45 [28, 27, 26, 1, 13, 25, 24, 23] 55 [22, 28, 27, 26, 0, 13, 25, 24, 23] }

-- Block 55 (%0=x10, %1=x19, %2=x25, %3=x20, %4=x9, %5=x8, %6=x23, %7=x24, %8=x21)
@[expose] def copy_input_until_stop_ir_55 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x10#64) [],  -- %9
      .pure .add64 [9, 0],  -- %10
      .load .W32 false false 0,  -- %11
      .pure (.const32 0x1#32) [],  -- %12
      .pure .add32 [1, 0],  -- %13
      .pure (.const64 0x10#64) [],  -- %14
      .pure .add64 [14, 0],  -- %15
      .store .W32 0 2  -- effect
    ],
    term := .jump 45 [14, 13, 12, 11, 10, 9, 8, 7] }

@[expose] def copy_input_until_stopIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64],
    retTys := [.i64],
    allocas := [],
    blocks := (List.append (List.append [copy_input_until_stop_ir_0, copy_input_until_stop_ir_1, copy_input_until_stop_ir_2, copy_input_until_stop_ir_3, copy_input_until_stop_ir_4, copy_input_until_stop_ir_5, copy_input_until_stop_ir_6, copy_input_until_stop_ir_7, copy_input_until_stop_ir_8, copy_input_until_stop_ir_9, copy_input_until_stop_ir_10, copy_input_until_stop_ir_11, copy_input_until_stop_ir_12, copy_input_until_stop_ir_13] [copy_input_until_stop_ir_14, copy_input_until_stop_ir_15, copy_input_until_stop_ir_16, copy_input_until_stop_ir_17, copy_input_until_stop_ir_18, copy_input_until_stop_ir_19, copy_input_until_stop_ir_20, copy_input_until_stop_ir_21, copy_input_until_stop_ir_22, copy_input_until_stop_ir_23, copy_input_until_stop_ir_24, copy_input_until_stop_ir_25, copy_input_until_stop_ir_26, copy_input_until_stop_ir_27]) (List.append [copy_input_until_stop_ir_28, copy_input_until_stop_ir_29, copy_input_until_stop_ir_30, copy_input_until_stop_ir_31, copy_input_until_stop_ir_32, copy_input_until_stop_ir_33, copy_input_until_stop_ir_34, copy_input_until_stop_ir_35, copy_input_until_stop_ir_36, copy_input_until_stop_ir_37, copy_input_until_stop_ir_38, copy_input_until_stop_ir_39, copy_input_until_stop_ir_40, copy_input_until_stop_ir_41] [copy_input_until_stop_ir_42, copy_input_until_stop_ir_43, copy_input_until_stop_ir_44, copy_input_until_stop_ir_45, copy_input_until_stop_ir_46, copy_input_until_stop_ir_47, copy_input_until_stop_ir_48, copy_input_until_stop_ir_49, copy_input_until_stop_ir_50, copy_input_until_stop_ir_51, copy_input_until_stop_ir_52, copy_input_until_stop_ir_53, copy_input_until_stop_ir_54, copy_input_until_stop_ir_55])) }

private def copy_input_until_stopBlockOffs : List Nat := (List.append (List.append [0, 40, 56, 72, 92, 100, 108, 124, 140, 148, 168, 176, 184, 188] [216, 224, 292, 300, 368, 376, 384, 392, 396, 432, 444, 460, 472, 488]) (List.append [492, 508, 516, 528, 536, 588, 600, 636, 652, 660, 668, 676, 684, 688] [724, 736, 768, 780, 808, 816, 820, 836, 844, 856, 864, 916, 928, 964]))

private def copy_input_until_stopChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  (List.append (List.append [([], copy_input_until_stop_blkBytes_0), ([], copy_input_until_stop_blkBytes_1), ([], copy_input_until_stop_blkBytes_2), ([], copy_input_until_stop_blkBytes_3), ([], copy_input_until_stop_blkBytes_4), ([], copy_input_until_stop_blkBytes_5), ([], copy_input_until_stop_blkBytes_6), ([], copy_input_until_stop_blkBytes_7), ([], copy_input_until_stop_blkBytes_8), ([], copy_input_until_stop_blkBytes_9), ([], copy_input_until_stop_blkBytes_10), ([], copy_input_until_stop_blkBytes_11), ([], copy_input_until_stop_blkBytes_12), ([], copy_input_until_stop_blkBytes_13)] [([], copy_input_until_stop_blkBytes_14), ([], copy_input_until_stop_blkBytes_15), ([], copy_input_until_stop_blkBytes_16), ([], copy_input_until_stop_blkBytes_17), ([], copy_input_until_stop_blkBytes_18), ([], copy_input_until_stop_blkBytes_19), ([], copy_input_until_stop_blkBytes_20), ([], copy_input_until_stop_blkBytes_21), ([], copy_input_until_stop_blkBytes_22), ([], copy_input_until_stop_blkBytes_23), ([], copy_input_until_stop_blkBytes_24), ([], copy_input_until_stop_blkBytes_25), ([], copy_input_until_stop_blkBytes_26), ([], copy_input_until_stop_blkBytes_27)]) (List.append [([], copy_input_until_stop_blkBytes_28), ([], copy_input_until_stop_blkBytes_29), ([], copy_input_until_stop_blkBytes_30), ([], copy_input_until_stop_blkBytes_31), ([], copy_input_until_stop_blkBytes_32), ([], copy_input_until_stop_blkBytes_33), ([], copy_input_until_stop_blkBytes_34), ([], copy_input_until_stop_blkBytes_35), ([], copy_input_until_stop_blkBytes_36), ([], copy_input_until_stop_blkBytes_37), ([], copy_input_until_stop_blkBytes_38), ([], copy_input_until_stop_blkBytes_39), ([], copy_input_until_stop_blkBytes_40), ([], copy_input_until_stop_blkBytes_41)] [([], copy_input_until_stop_blkBytes_42), ([], copy_input_until_stop_blkBytes_43), ([], copy_input_until_stop_blkBytes_44), ([], copy_input_until_stop_blkBytes_45), ([], copy_input_until_stop_blkBytes_46), ([], copy_input_until_stop_blkBytes_47), ([], copy_input_until_stop_blkBytes_48), ([], copy_input_until_stop_blkBytes_49), ([], copy_input_until_stop_blkBytes_50), ([], copy_input_until_stop_blkBytes_51), ([], copy_input_until_stop_blkBytes_52), ([], copy_input_until_stop_blkBytes_53), ([], copy_input_until_stop_blkBytes_54), ([], copy_input_until_stop_blkBytes_55)]))

private def copy_input_until_stopTail : List (BitVec 8) := []

private theorem copy_input_until_stop_meta_ok :
    checkFnCertMeta copy_input_until_stopAtom copy_input_until_stopMachCFG copy_input_until_stopHints copy_input_until_stopIR copy_input_until_stopChunks copy_input_until_stopTail copy_input_until_stopBlockOffs = true := by
  decide +kernel

private theorem copy_input_until_stop_blk0_mach :
    checkFnMachBlockBytes copy_input_until_stopAtom.relocs copy_input_until_stop_blkBytes_0 copy_input_until_stop_blk_0 = true := by
  decide +kernel
private theorem copy_input_until_stop_blk0_lift :
    (liftFnBlockFast copy_input_until_stopBlockOffs copy_input_until_stopHints 0 copy_input_until_stop_blk_0 == some copy_input_until_stop_ir_0) = true := by
  decide +kernel
private theorem copy_input_until_stop_blk1_mach :
    checkFnMachBlockBytes copy_input_until_stopAtom.relocs copy_input_until_stop_blkBytes_1 copy_input_until_stop_blk_1 = true := by
  decide +kernel
private theorem copy_input_until_stop_blk1_lift :
    (liftFnBlockFast copy_input_until_stopBlockOffs copy_input_until_stopHints 1 copy_input_until_stop_blk_1 == some copy_input_until_stop_ir_1) = true := by
  decide +kernel
private theorem copy_input_until_stop_blk2_mach :
    checkFnMachBlockBytes copy_input_until_stopAtom.relocs copy_input_until_stop_blkBytes_2 copy_input_until_stop_blk_2 = true := by
  decide +kernel
private theorem copy_input_until_stop_blk2_lift :
    (liftFnBlockFast copy_input_until_stopBlockOffs copy_input_until_stopHints 2 copy_input_until_stop_blk_2 == some copy_input_until_stop_ir_2) = true := by
  decide +kernel
private theorem copy_input_until_stop_blk3_mach :
    checkFnMachBlockBytes copy_input_until_stopAtom.relocs copy_input_until_stop_blkBytes_3 copy_input_until_stop_blk_3 = true := by
  decide +kernel
private theorem copy_input_until_stop_blk3_lift :
    (liftFnBlockFast copy_input_until_stopBlockOffs copy_input_until_stopHints 3 copy_input_until_stop_blk_3 == some copy_input_until_stop_ir_3) = true := by
  decide +kernel
private theorem copy_input_until_stop_blk4_mach :
    checkFnMachBlockBytes copy_input_until_stopAtom.relocs copy_input_until_stop_blkBytes_4 copy_input_until_stop_blk_4 = true := by
  decide +kernel
private theorem copy_input_until_stop_blk4_lift :
    (liftFnBlockFast copy_input_until_stopBlockOffs copy_input_until_stopHints 4 copy_input_until_stop_blk_4 == some copy_input_until_stop_ir_4) = true := by
  decide +kernel
private theorem copy_input_until_stop_blk5_mach :
    checkFnMachBlockBytes copy_input_until_stopAtom.relocs copy_input_until_stop_blkBytes_5 copy_input_until_stop_blk_5 = true := by
  decide +kernel
private theorem copy_input_until_stop_blk5_lift :
    (liftFnBlockFast copy_input_until_stopBlockOffs copy_input_until_stopHints 5 copy_input_until_stop_blk_5 == some copy_input_until_stop_ir_5) = true := by
  decide +kernel
private theorem copy_input_until_stop_blk6_mach :
    checkFnMachBlockBytes copy_input_until_stopAtom.relocs copy_input_until_stop_blkBytes_6 copy_input_until_stop_blk_6 = true := by
  decide +kernel
private theorem copy_input_until_stop_blk6_lift :
    (liftFnBlockFast copy_input_until_stopBlockOffs copy_input_until_stopHints 6 copy_input_until_stop_blk_6 == some copy_input_until_stop_ir_6) = true := by
  decide +kernel
private theorem copy_input_until_stop_blk7_mach :
    checkFnMachBlockBytes copy_input_until_stopAtom.relocs copy_input_until_stop_blkBytes_7 copy_input_until_stop_blk_7 = true := by
  decide +kernel
private theorem copy_input_until_stop_blk7_lift :
    (liftFnBlockFast copy_input_until_stopBlockOffs copy_input_until_stopHints 7 copy_input_until_stop_blk_7 == some copy_input_until_stop_ir_7) = true := by
  decide +kernel
private theorem copy_input_until_stop_blk8_mach :
    checkFnMachBlockBytes copy_input_until_stopAtom.relocs copy_input_until_stop_blkBytes_8 copy_input_until_stop_blk_8 = true := by
  decide +kernel
private theorem copy_input_until_stop_blk8_lift :
    (liftFnBlockFast copy_input_until_stopBlockOffs copy_input_until_stopHints 8 copy_input_until_stop_blk_8 == some copy_input_until_stop_ir_8) = true := by
  decide +kernel
private theorem copy_input_until_stop_blk9_mach :
    checkFnMachBlockBytes copy_input_until_stopAtom.relocs copy_input_until_stop_blkBytes_9 copy_input_until_stop_blk_9 = true := by
  decide +kernel
private theorem copy_input_until_stop_blk9_lift :
    (liftFnBlockFast copy_input_until_stopBlockOffs copy_input_until_stopHints 9 copy_input_until_stop_blk_9 == some copy_input_until_stop_ir_9) = true := by
  decide +kernel
private theorem copy_input_until_stop_blk10_mach :
    checkFnMachBlockBytes copy_input_until_stopAtom.relocs copy_input_until_stop_blkBytes_10 copy_input_until_stop_blk_10 = true := by
  decide +kernel
private theorem copy_input_until_stop_blk10_lift :
    (liftFnBlockFast copy_input_until_stopBlockOffs copy_input_until_stopHints 10 copy_input_until_stop_blk_10 == some copy_input_until_stop_ir_10) = true := by
  decide +kernel
private theorem copy_input_until_stop_blk11_mach :
    checkFnMachBlockBytes copy_input_until_stopAtom.relocs copy_input_until_stop_blkBytes_11 copy_input_until_stop_blk_11 = true := by
  decide +kernel
private theorem copy_input_until_stop_blk11_lift :
    (liftFnBlockFast copy_input_until_stopBlockOffs copy_input_until_stopHints 11 copy_input_until_stop_blk_11 == some copy_input_until_stop_ir_11) = true := by
  decide +kernel
private theorem copy_input_until_stop_blk12_mach :
    checkFnMachBlockBytes copy_input_until_stopAtom.relocs copy_input_until_stop_blkBytes_12 copy_input_until_stop_blk_12 = true := by
  decide +kernel
private theorem copy_input_until_stop_blk12_lift :
    (liftFnBlockFast copy_input_until_stopBlockOffs copy_input_until_stopHints 12 copy_input_until_stop_blk_12 == some copy_input_until_stop_ir_12) = true := by
  decide +kernel
private theorem copy_input_until_stop_blk13_mach :
    checkFnMachBlockBytes copy_input_until_stopAtom.relocs copy_input_until_stop_blkBytes_13 copy_input_until_stop_blk_13 = true := by
  decide +kernel
private theorem copy_input_until_stop_blk13_lift :
    (liftFnBlockFast copy_input_until_stopBlockOffs copy_input_until_stopHints 13 copy_input_until_stop_blk_13 == some copy_input_until_stop_ir_13) = true := by
  decide +kernel
private theorem copy_input_until_stop_blk14_mach :
    checkFnMachBlockBytes copy_input_until_stopAtom.relocs copy_input_until_stop_blkBytes_14 copy_input_until_stop_blk_14 = true := by
  decide +kernel
private theorem copy_input_until_stop_blk14_lift :
    (liftFnBlockFast copy_input_until_stopBlockOffs copy_input_until_stopHints 14 copy_input_until_stop_blk_14 == some copy_input_until_stop_ir_14) = true := by
  decide +kernel
private theorem copy_input_until_stop_blk15_mach :
    checkFnMachBlockBytes copy_input_until_stopAtom.relocs copy_input_until_stop_blkBytes_15 copy_input_until_stop_blk_15 = true := by
  decide +kernel
private theorem copy_input_until_stop_blk15_lift :
    (liftFnBlockFast copy_input_until_stopBlockOffs copy_input_until_stopHints 15 copy_input_until_stop_blk_15 == some copy_input_until_stop_ir_15) = true := by
  decide +kernel
private theorem copy_input_until_stop_blk16_mach :
    checkFnMachBlockBytes copy_input_until_stopAtom.relocs copy_input_until_stop_blkBytes_16 copy_input_until_stop_blk_16 = true := by
  decide +kernel
private theorem copy_input_until_stop_blk16_lift :
    (liftFnBlockFast copy_input_until_stopBlockOffs copy_input_until_stopHints 16 copy_input_until_stop_blk_16 == some copy_input_until_stop_ir_16) = true := by
  decide +kernel
private theorem copy_input_until_stop_blk17_mach :
    checkFnMachBlockBytes copy_input_until_stopAtom.relocs copy_input_until_stop_blkBytes_17 copy_input_until_stop_blk_17 = true := by
  decide +kernel
private theorem copy_input_until_stop_blk17_lift :
    (liftFnBlockFast copy_input_until_stopBlockOffs copy_input_until_stopHints 17 copy_input_until_stop_blk_17 == some copy_input_until_stop_ir_17) = true := by
  decide +kernel
private theorem copy_input_until_stop_blk18_mach :
    checkFnMachBlockBytes copy_input_until_stopAtom.relocs copy_input_until_stop_blkBytes_18 copy_input_until_stop_blk_18 = true := by
  decide +kernel
private theorem copy_input_until_stop_blk18_lift :
    (liftFnBlockFast copy_input_until_stopBlockOffs copy_input_until_stopHints 18 copy_input_until_stop_blk_18 == some copy_input_until_stop_ir_18) = true := by
  decide +kernel
private theorem copy_input_until_stop_blk19_mach :
    checkFnMachBlockBytes copy_input_until_stopAtom.relocs copy_input_until_stop_blkBytes_19 copy_input_until_stop_blk_19 = true := by
  decide +kernel
private theorem copy_input_until_stop_blk19_lift :
    (liftFnBlockFast copy_input_until_stopBlockOffs copy_input_until_stopHints 19 copy_input_until_stop_blk_19 == some copy_input_until_stop_ir_19) = true := by
  decide +kernel
private theorem copy_input_until_stop_blk20_mach :
    checkFnMachBlockBytes copy_input_until_stopAtom.relocs copy_input_until_stop_blkBytes_20 copy_input_until_stop_blk_20 = true := by
  decide +kernel
private theorem copy_input_until_stop_blk20_lift :
    (liftFnBlockFast copy_input_until_stopBlockOffs copy_input_until_stopHints 20 copy_input_until_stop_blk_20 == some copy_input_until_stop_ir_20) = true := by
  decide +kernel
private theorem copy_input_until_stop_blk21_mach :
    checkFnMachBlockBytes copy_input_until_stopAtom.relocs copy_input_until_stop_blkBytes_21 copy_input_until_stop_blk_21 = true := by
  decide +kernel
private theorem copy_input_until_stop_blk21_lift :
    (liftFnBlockFast copy_input_until_stopBlockOffs copy_input_until_stopHints 21 copy_input_until_stop_blk_21 == some copy_input_until_stop_ir_21) = true := by
  decide +kernel
private theorem copy_input_until_stop_blk22_mach :
    checkFnMachBlockBytes copy_input_until_stopAtom.relocs copy_input_until_stop_blkBytes_22 copy_input_until_stop_blk_22 = true := by
  decide +kernel
private theorem copy_input_until_stop_blk22_lift :
    (liftFnBlockFast copy_input_until_stopBlockOffs copy_input_until_stopHints 22 copy_input_until_stop_blk_22 == some copy_input_until_stop_ir_22) = true := by
  decide +kernel
private theorem copy_input_until_stop_blk23_mach :
    checkFnMachBlockBytes copy_input_until_stopAtom.relocs copy_input_until_stop_blkBytes_23 copy_input_until_stop_blk_23 = true := by
  decide +kernel
private theorem copy_input_until_stop_blk23_lift :
    (liftFnBlockFast copy_input_until_stopBlockOffs copy_input_until_stopHints 23 copy_input_until_stop_blk_23 == some copy_input_until_stop_ir_23) = true := by
  decide +kernel
private theorem copy_input_until_stop_blk24_mach :
    checkFnMachBlockBytes copy_input_until_stopAtom.relocs copy_input_until_stop_blkBytes_24 copy_input_until_stop_blk_24 = true := by
  decide +kernel
private theorem copy_input_until_stop_blk24_lift :
    (liftFnBlockFast copy_input_until_stopBlockOffs copy_input_until_stopHints 24 copy_input_until_stop_blk_24 == some copy_input_until_stop_ir_24) = true := by
  decide +kernel
private theorem copy_input_until_stop_blk25_mach :
    checkFnMachBlockBytes copy_input_until_stopAtom.relocs copy_input_until_stop_blkBytes_25 copy_input_until_stop_blk_25 = true := by
  decide +kernel
private theorem copy_input_until_stop_blk25_lift :
    (liftFnBlockFast copy_input_until_stopBlockOffs copy_input_until_stopHints 25 copy_input_until_stop_blk_25 == some copy_input_until_stop_ir_25) = true := by
  decide +kernel
private theorem copy_input_until_stop_blk26_mach :
    checkFnMachBlockBytes copy_input_until_stopAtom.relocs copy_input_until_stop_blkBytes_26 copy_input_until_stop_blk_26 = true := by
  decide +kernel
private theorem copy_input_until_stop_blk26_lift :
    (liftFnBlockFast copy_input_until_stopBlockOffs copy_input_until_stopHints 26 copy_input_until_stop_blk_26 == some copy_input_until_stop_ir_26) = true := by
  decide +kernel
private theorem copy_input_until_stop_blk27_mach :
    checkFnMachBlockBytes copy_input_until_stopAtom.relocs copy_input_until_stop_blkBytes_27 copy_input_until_stop_blk_27 = true := by
  decide +kernel
private theorem copy_input_until_stop_blk27_lift :
    (liftFnBlockFast copy_input_until_stopBlockOffs copy_input_until_stopHints 27 copy_input_until_stop_blk_27 == some copy_input_until_stop_ir_27) = true := by
  decide +kernel
private theorem copy_input_until_stop_blk28_mach :
    checkFnMachBlockBytes copy_input_until_stopAtom.relocs copy_input_until_stop_blkBytes_28 copy_input_until_stop_blk_28 = true := by
  decide +kernel
private theorem copy_input_until_stop_blk28_lift :
    (liftFnBlockFast copy_input_until_stopBlockOffs copy_input_until_stopHints 28 copy_input_until_stop_blk_28 == some copy_input_until_stop_ir_28) = true := by
  decide +kernel
private theorem copy_input_until_stop_blk29_mach :
    checkFnMachBlockBytes copy_input_until_stopAtom.relocs copy_input_until_stop_blkBytes_29 copy_input_until_stop_blk_29 = true := by
  decide +kernel
private theorem copy_input_until_stop_blk29_lift :
    (liftFnBlockFast copy_input_until_stopBlockOffs copy_input_until_stopHints 29 copy_input_until_stop_blk_29 == some copy_input_until_stop_ir_29) = true := by
  decide +kernel
private theorem copy_input_until_stop_blk30_mach :
    checkFnMachBlockBytes copy_input_until_stopAtom.relocs copy_input_until_stop_blkBytes_30 copy_input_until_stop_blk_30 = true := by
  decide +kernel
private theorem copy_input_until_stop_blk30_lift :
    (liftFnBlockFast copy_input_until_stopBlockOffs copy_input_until_stopHints 30 copy_input_until_stop_blk_30 == some copy_input_until_stop_ir_30) = true := by
  decide +kernel
private theorem copy_input_until_stop_blk31_mach :
    checkFnMachBlockBytes copy_input_until_stopAtom.relocs copy_input_until_stop_blkBytes_31 copy_input_until_stop_blk_31 = true := by
  decide +kernel
private theorem copy_input_until_stop_blk31_lift :
    (liftFnBlockFast copy_input_until_stopBlockOffs copy_input_until_stopHints 31 copy_input_until_stop_blk_31 == some copy_input_until_stop_ir_31) = true := by
  decide +kernel
private theorem copy_input_until_stop_blk32_mach :
    checkFnMachBlockBytes copy_input_until_stopAtom.relocs copy_input_until_stop_blkBytes_32 copy_input_until_stop_blk_32 = true := by
  decide +kernel
private theorem copy_input_until_stop_blk32_lift :
    (liftFnBlockFast copy_input_until_stopBlockOffs copy_input_until_stopHints 32 copy_input_until_stop_blk_32 == some copy_input_until_stop_ir_32) = true := by
  decide +kernel
private theorem copy_input_until_stop_blk33_mach :
    checkFnMachBlockBytes copy_input_until_stopAtom.relocs copy_input_until_stop_blkBytes_33 copy_input_until_stop_blk_33 = true := by
  decide +kernel
private theorem copy_input_until_stop_blk33_lift :
    (liftFnBlockFast copy_input_until_stopBlockOffs copy_input_until_stopHints 33 copy_input_until_stop_blk_33 == some copy_input_until_stop_ir_33) = true := by
  decide +kernel
private theorem copy_input_until_stop_blk34_mach :
    checkFnMachBlockBytes copy_input_until_stopAtom.relocs copy_input_until_stop_blkBytes_34 copy_input_until_stop_blk_34 = true := by
  decide +kernel
private theorem copy_input_until_stop_blk34_lift :
    (liftFnBlockFast copy_input_until_stopBlockOffs copy_input_until_stopHints 34 copy_input_until_stop_blk_34 == some copy_input_until_stop_ir_34) = true := by
  decide +kernel
private theorem copy_input_until_stop_blk35_mach :
    checkFnMachBlockBytes copy_input_until_stopAtom.relocs copy_input_until_stop_blkBytes_35 copy_input_until_stop_blk_35 = true := by
  decide +kernel
private theorem copy_input_until_stop_blk35_lift :
    (liftFnBlockFast copy_input_until_stopBlockOffs copy_input_until_stopHints 35 copy_input_until_stop_blk_35 == some copy_input_until_stop_ir_35) = true := by
  decide +kernel
private theorem copy_input_until_stop_blk36_mach :
    checkFnMachBlockBytes copy_input_until_stopAtom.relocs copy_input_until_stop_blkBytes_36 copy_input_until_stop_blk_36 = true := by
  decide +kernel
private theorem copy_input_until_stop_blk36_lift :
    (liftFnBlockFast copy_input_until_stopBlockOffs copy_input_until_stopHints 36 copy_input_until_stop_blk_36 == some copy_input_until_stop_ir_36) = true := by
  decide +kernel
private theorem copy_input_until_stop_blk37_mach :
    checkFnMachBlockBytes copy_input_until_stopAtom.relocs copy_input_until_stop_blkBytes_37 copy_input_until_stop_blk_37 = true := by
  decide +kernel
private theorem copy_input_until_stop_blk37_lift :
    (liftFnBlockFast copy_input_until_stopBlockOffs copy_input_until_stopHints 37 copy_input_until_stop_blk_37 == some copy_input_until_stop_ir_37) = true := by
  decide +kernel
private theorem copy_input_until_stop_blk38_mach :
    checkFnMachBlockBytes copy_input_until_stopAtom.relocs copy_input_until_stop_blkBytes_38 copy_input_until_stop_blk_38 = true := by
  decide +kernel
private theorem copy_input_until_stop_blk38_lift :
    (liftFnBlockFast copy_input_until_stopBlockOffs copy_input_until_stopHints 38 copy_input_until_stop_blk_38 == some copy_input_until_stop_ir_38) = true := by
  decide +kernel
private theorem copy_input_until_stop_blk39_mach :
    checkFnMachBlockBytes copy_input_until_stopAtom.relocs copy_input_until_stop_blkBytes_39 copy_input_until_stop_blk_39 = true := by
  decide +kernel
private theorem copy_input_until_stop_blk39_lift :
    (liftFnBlockFast copy_input_until_stopBlockOffs copy_input_until_stopHints 39 copy_input_until_stop_blk_39 == some copy_input_until_stop_ir_39) = true := by
  decide +kernel
private theorem copy_input_until_stop_blk40_mach :
    checkFnMachBlockBytes copy_input_until_stopAtom.relocs copy_input_until_stop_blkBytes_40 copy_input_until_stop_blk_40 = true := by
  decide +kernel
private theorem copy_input_until_stop_blk40_lift :
    (liftFnBlockFast copy_input_until_stopBlockOffs copy_input_until_stopHints 40 copy_input_until_stop_blk_40 == some copy_input_until_stop_ir_40) = true := by
  decide +kernel
private theorem copy_input_until_stop_blk41_mach :
    checkFnMachBlockBytes copy_input_until_stopAtom.relocs copy_input_until_stop_blkBytes_41 copy_input_until_stop_blk_41 = true := by
  decide +kernel
private theorem copy_input_until_stop_blk41_lift :
    (liftFnBlockFast copy_input_until_stopBlockOffs copy_input_until_stopHints 41 copy_input_until_stop_blk_41 == some copy_input_until_stop_ir_41) = true := by
  decide +kernel
private theorem copy_input_until_stop_blk42_mach :
    checkFnMachBlockBytes copy_input_until_stopAtom.relocs copy_input_until_stop_blkBytes_42 copy_input_until_stop_blk_42 = true := by
  decide +kernel
private theorem copy_input_until_stop_blk42_lift :
    (liftFnBlockFast copy_input_until_stopBlockOffs copy_input_until_stopHints 42 copy_input_until_stop_blk_42 == some copy_input_until_stop_ir_42) = true := by
  decide +kernel
private theorem copy_input_until_stop_blk43_mach :
    checkFnMachBlockBytes copy_input_until_stopAtom.relocs copy_input_until_stop_blkBytes_43 copy_input_until_stop_blk_43 = true := by
  decide +kernel
private theorem copy_input_until_stop_blk43_lift :
    (liftFnBlockFast copy_input_until_stopBlockOffs copy_input_until_stopHints 43 copy_input_until_stop_blk_43 == some copy_input_until_stop_ir_43) = true := by
  decide +kernel
private theorem copy_input_until_stop_blk44_mach :
    checkFnMachBlockBytes copy_input_until_stopAtom.relocs copy_input_until_stop_blkBytes_44 copy_input_until_stop_blk_44 = true := by
  decide +kernel
private theorem copy_input_until_stop_blk44_lift :
    (liftFnBlockFast copy_input_until_stopBlockOffs copy_input_until_stopHints 44 copy_input_until_stop_blk_44 == some copy_input_until_stop_ir_44) = true := by
  decide +kernel
private theorem copy_input_until_stop_blk45_mach :
    checkFnMachBlockBytes copy_input_until_stopAtom.relocs copy_input_until_stop_blkBytes_45 copy_input_until_stop_blk_45 = true := by
  decide +kernel
private theorem copy_input_until_stop_blk45_lift :
    (liftFnBlockFast copy_input_until_stopBlockOffs copy_input_until_stopHints 45 copy_input_until_stop_blk_45 == some copy_input_until_stop_ir_45) = true := by
  decide +kernel
private theorem copy_input_until_stop_blk46_mach :
    checkFnMachBlockBytes copy_input_until_stopAtom.relocs copy_input_until_stop_blkBytes_46 copy_input_until_stop_blk_46 = true := by
  decide +kernel
private theorem copy_input_until_stop_blk46_lift :
    (liftFnBlockFast copy_input_until_stopBlockOffs copy_input_until_stopHints 46 copy_input_until_stop_blk_46 == some copy_input_until_stop_ir_46) = true := by
  decide +kernel
private theorem copy_input_until_stop_blk47_mach :
    checkFnMachBlockBytes copy_input_until_stopAtom.relocs copy_input_until_stop_blkBytes_47 copy_input_until_stop_blk_47 = true := by
  decide +kernel
private theorem copy_input_until_stop_blk47_lift :
    (liftFnBlockFast copy_input_until_stopBlockOffs copy_input_until_stopHints 47 copy_input_until_stop_blk_47 == some copy_input_until_stop_ir_47) = true := by
  decide +kernel
private theorem copy_input_until_stop_blk48_mach :
    checkFnMachBlockBytes copy_input_until_stopAtom.relocs copy_input_until_stop_blkBytes_48 copy_input_until_stop_blk_48 = true := by
  decide +kernel
private theorem copy_input_until_stop_blk48_lift :
    (liftFnBlockFast copy_input_until_stopBlockOffs copy_input_until_stopHints 48 copy_input_until_stop_blk_48 == some copy_input_until_stop_ir_48) = true := by
  decide +kernel
private theorem copy_input_until_stop_blk49_mach :
    checkFnMachBlockBytes copy_input_until_stopAtom.relocs copy_input_until_stop_blkBytes_49 copy_input_until_stop_blk_49 = true := by
  decide +kernel
private theorem copy_input_until_stop_blk49_lift :
    (liftFnBlockFast copy_input_until_stopBlockOffs copy_input_until_stopHints 49 copy_input_until_stop_blk_49 == some copy_input_until_stop_ir_49) = true := by
  decide +kernel
private theorem copy_input_until_stop_blk50_mach :
    checkFnMachBlockBytes copy_input_until_stopAtom.relocs copy_input_until_stop_blkBytes_50 copy_input_until_stop_blk_50 = true := by
  decide +kernel
private theorem copy_input_until_stop_blk50_lift :
    (liftFnBlockFast copy_input_until_stopBlockOffs copy_input_until_stopHints 50 copy_input_until_stop_blk_50 == some copy_input_until_stop_ir_50) = true := by
  decide +kernel
private theorem copy_input_until_stop_blk51_mach :
    checkFnMachBlockBytes copy_input_until_stopAtom.relocs copy_input_until_stop_blkBytes_51 copy_input_until_stop_blk_51 = true := by
  decide +kernel
private theorem copy_input_until_stop_blk51_lift :
    (liftFnBlockFast copy_input_until_stopBlockOffs copy_input_until_stopHints 51 copy_input_until_stop_blk_51 == some copy_input_until_stop_ir_51) = true := by
  decide +kernel
private theorem copy_input_until_stop_blk52_mach :
    checkFnMachBlockBytes copy_input_until_stopAtom.relocs copy_input_until_stop_blkBytes_52 copy_input_until_stop_blk_52 = true := by
  decide +kernel
private theorem copy_input_until_stop_blk52_lift :
    (liftFnBlockFast copy_input_until_stopBlockOffs copy_input_until_stopHints 52 copy_input_until_stop_blk_52 == some copy_input_until_stop_ir_52) = true := by
  decide +kernel
private theorem copy_input_until_stop_blk53_mach :
    checkFnMachBlockBytes copy_input_until_stopAtom.relocs copy_input_until_stop_blkBytes_53 copy_input_until_stop_blk_53 = true := by
  decide +kernel
private theorem copy_input_until_stop_blk53_lift :
    (liftFnBlockFast copy_input_until_stopBlockOffs copy_input_until_stopHints 53 copy_input_until_stop_blk_53 == some copy_input_until_stop_ir_53) = true := by
  decide +kernel
private theorem copy_input_until_stop_blk54_mach :
    checkFnMachBlockBytes copy_input_until_stopAtom.relocs copy_input_until_stop_blkBytes_54 copy_input_until_stop_blk_54 = true := by
  decide +kernel
private theorem copy_input_until_stop_blk54_lift :
    (liftFnBlockFast copy_input_until_stopBlockOffs copy_input_until_stopHints 54 copy_input_until_stop_blk_54 == some copy_input_until_stop_ir_54) = true := by
  decide +kernel
private theorem copy_input_until_stop_blk55_mach :
    checkFnMachBlockBytes copy_input_until_stopAtom.relocs copy_input_until_stop_blkBytes_55 copy_input_until_stop_blk_55 = true := by
  decide +kernel
private theorem copy_input_until_stop_blk55_lift :
    (liftFnBlockFast copy_input_until_stopBlockOffs copy_input_until_stopHints 55 copy_input_until_stop_blk_55 == some copy_input_until_stop_ir_55) = true := by
  decide +kernel

theorem copy_input_until_stop_decompiled :
    checkFnDecompiled copy_input_until_stopAtom copy_input_until_stopMachCFG copy_input_until_stopHints copy_input_until_stopIR = true :=
  checkFnDecompiled_of_perBlock copy_input_until_stopChunks copy_input_until_stopTail copy_input_until_stopBlockOffs copy_input_until_stop_meta_ok
    (ListForall2.append (ListForall2.append (.cons copy_input_until_stop_blk0_mach (.cons copy_input_until_stop_blk1_mach (.cons copy_input_until_stop_blk2_mach (.cons copy_input_until_stop_blk3_mach (.cons copy_input_until_stop_blk4_mach (.cons copy_input_until_stop_blk5_mach (.cons copy_input_until_stop_blk6_mach (.cons copy_input_until_stop_blk7_mach (.cons copy_input_until_stop_blk8_mach (.cons copy_input_until_stop_blk9_mach (.cons copy_input_until_stop_blk10_mach (.cons copy_input_until_stop_blk11_mach (.cons copy_input_until_stop_blk12_mach (.cons copy_input_until_stop_blk13_mach .nil)))))))))))))) (.cons copy_input_until_stop_blk14_mach (.cons copy_input_until_stop_blk15_mach (.cons copy_input_until_stop_blk16_mach (.cons copy_input_until_stop_blk17_mach (.cons copy_input_until_stop_blk18_mach (.cons copy_input_until_stop_blk19_mach (.cons copy_input_until_stop_blk20_mach (.cons copy_input_until_stop_blk21_mach (.cons copy_input_until_stop_blk22_mach (.cons copy_input_until_stop_blk23_mach (.cons copy_input_until_stop_blk24_mach (.cons copy_input_until_stop_blk25_mach (.cons copy_input_until_stop_blk26_mach (.cons copy_input_until_stop_blk27_mach .nil))))))))))))))) (ListForall2.append (.cons copy_input_until_stop_blk28_mach (.cons copy_input_until_stop_blk29_mach (.cons copy_input_until_stop_blk30_mach (.cons copy_input_until_stop_blk31_mach (.cons copy_input_until_stop_blk32_mach (.cons copy_input_until_stop_blk33_mach (.cons copy_input_until_stop_blk34_mach (.cons copy_input_until_stop_blk35_mach (.cons copy_input_until_stop_blk36_mach (.cons copy_input_until_stop_blk37_mach (.cons copy_input_until_stop_blk38_mach (.cons copy_input_until_stop_blk39_mach (.cons copy_input_until_stop_blk40_mach (.cons copy_input_until_stop_blk41_mach .nil)))))))))))))) (.cons copy_input_until_stop_blk42_mach (.cons copy_input_until_stop_blk43_mach (.cons copy_input_until_stop_blk44_mach (.cons copy_input_until_stop_blk45_mach (.cons copy_input_until_stop_blk46_mach (.cons copy_input_until_stop_blk47_mach (.cons copy_input_until_stop_blk48_mach (.cons copy_input_until_stop_blk49_mach (.cons copy_input_until_stop_blk50_mach (.cons copy_input_until_stop_blk51_mach (.cons copy_input_until_stop_blk52_mach (.cons copy_input_until_stop_blk53_mach (.cons copy_input_until_stop_blk54_mach (.cons copy_input_until_stop_blk55_mach .nil))))))))))))))))
    (ListForall2.append_zipIdx 28 (ListForall2.append_zipIdx 14 (.cons copy_input_until_stop_blk0_lift (.cons copy_input_until_stop_blk1_lift (.cons copy_input_until_stop_blk2_lift (.cons copy_input_until_stop_blk3_lift (.cons copy_input_until_stop_blk4_lift (.cons copy_input_until_stop_blk5_lift (.cons copy_input_until_stop_blk6_lift (.cons copy_input_until_stop_blk7_lift (.cons copy_input_until_stop_blk8_lift (.cons copy_input_until_stop_blk9_lift (.cons copy_input_until_stop_blk10_lift (.cons copy_input_until_stop_blk11_lift (.cons copy_input_until_stop_blk12_lift (.cons copy_input_until_stop_blk13_lift .nil)))))))))))))) (.cons copy_input_until_stop_blk14_lift (.cons copy_input_until_stop_blk15_lift (.cons copy_input_until_stop_blk16_lift (.cons copy_input_until_stop_blk17_lift (.cons copy_input_until_stop_blk18_lift (.cons copy_input_until_stop_blk19_lift (.cons copy_input_until_stop_blk20_lift (.cons copy_input_until_stop_blk21_lift (.cons copy_input_until_stop_blk22_lift (.cons copy_input_until_stop_blk23_lift (.cons copy_input_until_stop_blk24_lift (.cons copy_input_until_stop_blk25_lift (.cons copy_input_until_stop_blk26_lift (.cons copy_input_until_stop_blk27_lift .nil))))))))))))))) (ListForall2.append_zipIdx 42 (.cons copy_input_until_stop_blk28_lift (.cons copy_input_until_stop_blk29_lift (.cons copy_input_until_stop_blk30_lift (.cons copy_input_until_stop_blk31_lift (.cons copy_input_until_stop_blk32_lift (.cons copy_input_until_stop_blk33_lift (.cons copy_input_until_stop_blk34_lift (.cons copy_input_until_stop_blk35_lift (.cons copy_input_until_stop_blk36_lift (.cons copy_input_until_stop_blk37_lift (.cons copy_input_until_stop_blk38_lift (.cons copy_input_until_stop_blk39_lift (.cons copy_input_until_stop_blk40_lift (.cons copy_input_until_stop_blk41_lift .nil)))))))))))))) (.cons copy_input_until_stop_blk42_lift (.cons copy_input_until_stop_blk43_lift (.cons copy_input_until_stop_blk44_lift (.cons copy_input_until_stop_blk45_lift (.cons copy_input_until_stop_blk46_lift (.cons copy_input_until_stop_blk47_lift (.cons copy_input_until_stop_blk48_lift (.cons copy_input_until_stop_blk49_lift (.cons copy_input_until_stop_blk50_lift (.cons copy_input_until_stop_blk51_lift (.cons copy_input_until_stop_blk52_lift (.cons copy_input_until_stop_blk53_lift (.cons copy_input_until_stop_blk54_lift (.cons copy_input_until_stop_blk55_lift .nil))))))))))))))))

theorem copy_input_until_stop_all64 : copy_input_until_stopHints.allBlockIn64 = true := by
  decide +kernel

theorem copy_input_until_stop_relocs_eq : copy_input_until_stopAtom.relocs = [{ offset := 0xe8, kind := .adrpHi21, target := .sym "BZ2_crc32Table" false, addend := 0 }, { offset := 0xec, kind := .addLo12, target := .sym "BZ2_crc32Table" false, addend := 0 }, { offset := 0x134, kind := .adrpHi21, target := .sym "BZ2_crc32Table" false, addend := 0 }, { offset := 0x138, kind := .addLo12, target := .sym "BZ2_crc32Table" false, addend := 0 }, { offset := 0x17c, kind := .call26, target := .atom add_pair_to_blockAtomId 0, addend := 0 }, { offset := 0x1cc, kind := .adrpHi21, target := .sym "BZ2_crc32Table" false, addend := 0 }, { offset := 0x1d0, kind := .addLo12, target := .sym "BZ2_crc32Table" false, addend := 0 }, { offset := 0x250, kind := .call26, target := .atom add_pair_to_blockAtomId 0, addend := 0 }, { offset := 0x2a0, kind := .call26, target := .atom add_pair_to_blockAtomId 0, addend := 0 }, { offset := 0x300, kind := .adrpHi21, target := .sym "BZ2_crc32Table" false, addend := 0 }, { offset := 0x304, kind := .addLo12, target := .sym "BZ2_crc32Table" false, addend := 0 }, { offset := 0x398, kind := .call26, target := .atom add_pair_to_blockAtomId 0, addend := 0 }] := rfl

theorem copy_input_until_stop_noVen (pl : LinkPlacement) {sym : TargetRef}
    (hven : ∀ off ∈ [0x17c, 0x250, 0x2a0, 0x398], pl.veneerAt copy_input_until_stopAtom.id off = none) :
    ∀ r ∈ copy_input_until_stopAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt copy_input_until_stopAtom.id r.offset = none := by
  intro r hr hkind _
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hall : (copy_input_until_stopAtom.relocs.all fun r =>
      !(r.kind == .call26 || r.kind == .jump26) || ([0x17c, 0x250, 0x2a0, 0x398].contains r.offset)) = true := by
    decide +kernel
  have hmem := List.all_eq_true.mp hall r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h] at hnot
  · exact hcon

theorem copy_input_until_stop_noVen_at (pl : LinkPlacement) {sym : TargetRef} (offs : List Nat)
    (hven : ∀ off ∈ offs, pl.veneerAt copy_input_until_stopAtom.id off = none)
    (hoffs : (copy_input_until_stopAtom.relocs.all fun r =>
      !((r.kind == .call26 || r.kind == .jump26) && (r.target == sym)) || offs.contains r.offset) = true := by decide +kernel) :
    ∀ r ∈ copy_input_until_stopAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt copy_input_until_stopAtom.id r.offset = none := by
  intro r hr hkind hsym
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hmem := List.all_eq_true.mp hoffs r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h, hsym] at hnot
  · exact hcon

end Bzip2ProofLib.Decomp.copy_input_until_stop
