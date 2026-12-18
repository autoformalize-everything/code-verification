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
# Decompiled `LowIR` + Translation Certificate for `bzDecompress` (`.text.BZ2_bzDecompress`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Bzip2ProofLib.Decomp.BZ2_bzDecompress

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift Bzip2ProofLib.Atoms.Bzlib

-- SymId 0: BZ2_decompress (1 args -> 1 rets)
-- SymId 1: atom:unRLE_obuf_to_output_FASTAtomId (1 args -> 1 rets)
-- SymId 2: atom:unRLE_obuf_to_output_SMALLAtomId (1 args -> 1 rets)
-- SymId 3: fprintf (8 args -> 0 rets)
-- SymId 4: fputc (2 args -> 1 rets)
-- SymId 5: stderr (0 args -> 0 rets)
-- SymId 6: atom:str1_1_off5beAtomId (0 args -> 0 rets)
-- SymId 7: atom:str1_1_off5d0AtomId (0 args -> 0 rets)

private def bzDecompress_blkBytes_0 : List (BitVec 8) :=
  [0x20#8, 0x02#8, 0x00#8, 0xb4#8]

@[expose] def bzDecompress_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 0#5) 0x44#64 } }

private def bzDecompress_blkBytes_1 : List (BitVec 8) :=
  [0xfd#8, 0x7b#8, 0xbc#8, 0xa9#8, 0xf4#8, 0x4f#8, 0x03#8, 0xa9#8, 0x13#8, 0x18#8, 0x40#8, 0xf9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0xf7#8, 0x0b#8, 0x00#8, 0xf9#8, 0xf6#8, 0x57#8, 0x02#8, 0xa9#8, 0x93#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def bzDecompress_blk_1 : FnMachBlock :=
  { startOff := 4,
    insts := [
      { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex (.sp) 0xffffffffffffffc0#64) },
      { inst := .stp .W64 (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x30#64) },
      { inst := .ldr .W64 .X64 false (.gpr 19#5) (.Offset (.gpr 0#5) 0x30#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 29#5) (.sp) 0#12 false },
      { inst := .str .X64 (.gpr 23#5) (.Offset (.sp) 0x10#64) },
      { inst := .stp .W64 (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0x20#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 19#5) 0x10#64 } }

private def bzDecompress_blkBytes_2 : List (BitVec 8) :=
  [0x68#8, 0x02#8, 0x40#8, 0xf9#8, 0x1f#8, 0x01#8, 0x00#8, 0xeb#8, 0x20#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def bzDecompress_blk_2 : FnMachBlock :=
  { startOff := 32,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x0#64) },
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 8#5) (.gpr 0#5) .LSL 0 }
    ],
    term := some { inst := .bCond .EQ 0x24#64 } }

private def bzDecompress_blkBytes_3 : List (BitVec 8) :=
  [0x20#8, 0x00#8, 0x80#8, 0x12#8]

@[expose] def bzDecompress_blk_3 : FnMachBlock :=
  { startOff := 44,
    insts := [
      { inst := .moveWide .W32 .MOVN (.gpr 0#5) 0x1#16 0 }
    ],
    term := none }

private def bzDecompress_blkBytes_4 : List (BitVec 8) :=
  [0xf4#8, 0x4f#8, 0x43#8, 0xa9#8, 0xf7#8, 0x0b#8, 0x40#8, 0xf9#8, 0xf6#8, 0x57#8, 0x42#8, 0xa9#8, 0xfd#8, 0x7b#8, 0xc4#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def bzDecompress_blk_4 : FnMachBlock :=
  { startOff := 48,
    insts := [
      { inst := .ldp .W64 false (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x30#64) },
      { inst := .ldr .W64 .X64 false (.gpr 23#5) (.Offset (.sp) 0x10#64) },
      { inst := .ldp .W64 false (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0x20#64) },
      { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex (.sp) 0x40#64) }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

private def bzDecompress_blkBytes_5 : List (BitVec 8) :=
  [0x20#8, 0x00#8, 0x80#8, 0x12#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def bzDecompress_blk_5 : FnMachBlock :=
  { startOff := 68,
    insts := [
      { inst := .moveWide .W32 .MOVN (.gpr 0#5) 0x1#16 0 }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

private def bzDecompress_blkBytes_6 : List (BitVec 8) :=
  [0x68#8, 0x0a#8, 0x40#8, 0xb9#8, 0x16#8, 0x4a#8, 0x9f#8, 0x52#8, 0x15#8, 0x00#8, 0x00#8, 0x90#8, 0x14#8, 0x00#8, 0x00#8, 0x90#8, 0x94#8, 0x02#8, 0x00#8, 0x91#8, 0xd7#8, 0x01#8, 0x80#8, 0x52#8]

@[expose] def bzDecompress_blk_6 : FnMachBlock :=
  { startOff := 76,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x8#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 22#5) 0xfa50#16 0 },
      { inst := .adr true (.gpr 21#5) 0x0#64, reloc := .adrpPage 5 (.sym "stderr" false) (0) (.gpr 21#5) },
      { inst := .nop, reloc := .adrpAdd 6 (.atom str1_1_off5beAtomId 0) 0 (.gpr 20#5) },
      { inst := .moveWide .W32 .MOVZ (.gpr 23#5) 0xe#16 0 }
    ],
    term := none }

private def bzDecompress_blkBytes_7 : List (BitVec 8) :=
  [0x1f#8, 0x05#8, 0x00#8, 0x71#8, 0x80#8, 0x07#8, 0x00#8, 0x54#8]

@[expose] def bzDecompress_blk_7 : FnMachBlock :=
  { startOff := 100,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0xf0#64 } }

private def bzDecompress_blkBytes_8 : List (BitVec 8) :=
  [0x1f#8, 0x09#8, 0x00#8, 0x71#8, 0x80#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def bzDecompress_blk_8 : FnMachBlock :=
  { startOff := 108,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 2#12 false }
    ],
    term := some { inst := .bCond .EQ 0x10#64 } }

private def bzDecompress_blkBytes_9 : List (BitVec 8) :=
  [0x1f#8, 0x29#8, 0x00#8, 0x71#8, 0x6b#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def bzDecompress_blk_9 : FnMachBlock :=
  { startOff := 116,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 10#12 false }
    ],
    term := some { inst := .bCond .LT 0xffffffffffffffec#64 } }

private def bzDecompress_blkBytes_10 : List (BitVec 8) :=
  [0x26#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def bzDecompress_blk_10 : FnMachBlock :=
  { startOff := 124,
    insts := [
    ],
    term := some { inst := .b 0x98#64 } }

private def bzDecompress_blkBytes_11 : List (BitVec 8) :=
  [0x68#8, 0xb2#8, 0x40#8, 0x39#8, 0xc8#8, 0x00#8, 0x00#8, 0x34#8]

@[expose] def bzDecompress_blk_11 : FnMachBlock :=
  { startOff := 128,
    insts := [
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x2c#64) }
    ],
    term := some { inst := .cbz .W32 false (.gpr 8#5) 0x18#64 } }

private def bzDecompress_blkBytes_12 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x08#8, 0x1c#8, 0x00#8, 0x12#8, 0xc8#8, 0x00#8, 0x00#8, 0x36#8]

@[expose] def bzDecompress_blk_12 : FnMachBlock :=
  { startOff := 136,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 2 (.atom unRLE_obuf_to_output_SMALLAtomId 0) 1 1 },
      { inst := .logicalImm .W32 .AND (.gpr 8#5) (.gpr 0#5) 0xff000000ff#64 }
    ],
    term := some { inst := .tbz .W32 false (.gpr 8#5) 0 0x18#64 } }

private def bzDecompress_blkBytes_13 : List (BitVec 8) :=
  [0x32#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def bzDecompress_blk_13 : FnMachBlock :=
  { startOff := 152,
    insts := [
    ],
    term := some { inst := .b 0xc8#64 } }

private def bzDecompress_blkBytes_14 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x08#8, 0x1c#8, 0x00#8, 0x12#8, 0xc8#8, 0x05#8, 0x00#8, 0x37#8]

@[expose] def bzDecompress_blk_14 : FnMachBlock :=
  { startOff := 156,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 1 (.atom unRLE_obuf_to_output_FASTAtomId 0) 1 1 },
      { inst := .logicalImm .W32 .AND (.gpr 8#5) (.gpr 0#5) 0xff000000ff#64 }
    ],
    term := some { inst := .tbz .W32 true (.gpr 8#5) 0 0xb8#64 } }

private def bzDecompress_blkBytes_15 : List (BitVec 8) :=
  [0x68#8, 0x6a#8, 0x76#8, 0xb8#8, 0x69#8, 0x46#8, 0x44#8, 0xb9#8, 0x08#8, 0x05#8, 0x00#8, 0x11#8, 0x3f#8, 0x01#8, 0x08#8, 0x6b#8, 0x61#8, 0x05#8, 0x00#8, 0x54#8]

@[expose] def bzDecompress_blk_15 : FnMachBlock :=
  { startOff := 172,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.RegOffset (.gpr 19#5) (.gpr 22#5) .UXTX 0) },
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.Offset (.gpr 19#5) 0x444#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 8#5) 1#12 false },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 9#5) (.gpr 8#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0xac#64 } }

private def bzDecompress_blkBytes_16 : List (BitVec 8) :=
  [0x68#8, 0x12#8, 0x40#8, 0xb9#8, 0x28#8, 0x05#8, 0x00#8, 0x35#8]

@[expose] def bzDecompress_blk_16 : FnMachBlock :=
  { startOff := 192,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x10#64) }
    ],
    term := some { inst := .cbz .W32 true (.gpr 8#5) 0xa4#64 } }

private def bzDecompress_blkBytes_17 : List (BitVec 8) :=
  [0x69#8, 0x72#8, 0x4c#8, 0xb9#8, 0x68#8, 0x36#8, 0x40#8, 0xb9#8, 0xe3#8, 0x03#8, 0x29#8, 0x2a#8, 0x1f#8, 0x09#8, 0x00#8, 0x71#8, 0x63#8, 0x72#8, 0x0c#8, 0xb9#8, 0xec#8, 0x02#8, 0x00#8, 0x54#8]

@[expose] def bzDecompress_blk_17 : FnMachBlock :=
  { startOff := 200,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.Offset (.gpr 19#5) 0xc70#64) },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x34#64) },
      { inst := .logicalShift .W32 .ORN (.gpr 3#5) (.xzr) (.gpr 9#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 2#12 false },
      { inst := .str .W32 (.gpr 3#5) (.Offset (.gpr 19#5) 0xc70#64) }
    ],
    term := some { inst := .bCond .GT 0x5c#64 } }

private def bzDecompress_blkBytes_18 : List (BitVec 8) :=
  [0x1f#8, 0x09#8, 0x00#8, 0x71#8, 0x8b#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def bzDecompress_blk_18 : FnMachBlock :=
  { startOff := 224,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 2#12 false }
    ],
    term := some { inst := .bCond .LT 0x10#64 } }

private def bzDecompress_blkBytes_19 : List (BitVec 8) :=
  [0xa1#8, 0x02#8, 0x40#8, 0xf9#8, 0xa0#8, 0x0b#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8]

@[expose] def bzDecompress_blk_19 : FnMachBlock :=
  { startOff := 232,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 1#5) (.Offset (.gpr 21#5) 0x0#64), reloc := .ldstLo12 5 (.sym "stderr" false) (0) .ldst64Lo12 },
      { inst := .moveWide .W32 .MOVZ (.gpr 0#5) 0x5d#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 4 (.sym "fputc" false) 2 1 }
    ],
    term := none }

private def bzDecompress_blkBytes_20 : List (BitVec 8) :=
  [0x68#8, 0x72#8, 0x4c#8, 0xb9#8, 0x69#8, 0x6a#8, 0x4c#8, 0xb9#8, 0x1f#8, 0x01#8, 0x09#8, 0x6b#8, 0x01#8, 0x03#8, 0x00#8, 0x54#8]

@[expose] def bzDecompress_blk_20 : FnMachBlock :=
  { startOff := 244,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 19#5) 0xc70#64) },
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.Offset (.gpr 19#5) 0xc68#64) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 8#5) (.gpr 9#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0x60#64 } }

private def bzDecompress_blkBytes_21 : List (BitVec 8) :=
  [0x69#8, 0x76#8, 0x4c#8, 0xb9#8, 0x77#8, 0x0a#8, 0x00#8, 0xb9#8, 0x08#8, 0x7d#8, 0xc9#8, 0x4a#8, 0x68#8, 0x76#8, 0x0c#8, 0xb9#8]

@[expose] def bzDecompress_blk_21 : FnMachBlock :=
  { startOff := 260,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.Offset (.gpr 19#5) 0xc74#64) },
      { inst := .str .W32 (.gpr 23#5) (.Offset (.gpr 19#5) 0x8#64) },
      { inst := .logicalShift .W32 .EOR (.gpr 8#5) (.gpr 8#5) (.gpr 9#5) .ROR 31 },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 19#5) 0xc74#64) }
    ],
    term := none }

private def bzDecompress_blkBytes_22 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x1f#8, 0x10#8, 0x00#8, 0x71#8, 0x80#8, 0x02#8, 0x00#8, 0x54#8]

@[expose] def bzDecompress_blk_22 : FnMachBlock :=
  { startOff := 276,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym "BZ2_decompress" false) 1 1 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 0#5) 4#12 false }
    ],
    term := some { inst := .bCond .EQ 0x50#64 } }

private def bzDecompress_blkBytes_23 : List (BitVec 8) :=
  [0x68#8, 0x0a#8, 0x40#8, 0xb9#8, 0x1f#8, 0x09#8, 0x00#8, 0x71#8, 0x48#8, 0x00#8, 0x80#8, 0x52#8, 0xa0#8, 0xf9#8, 0xff#8, 0x54#8]

@[expose] def bzDecompress_blk_23 : FnMachBlock :=
  { startOff := 292,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x8#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 2#12 false },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x2#16 0 }
    ],
    term := some { inst := .bCond .EQ 0xffffffffffffff34#64 } }

private def bzDecompress_blkBytes_24 : List (BitVec 8) :=
  [0xbf#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def bzDecompress_blk_24 : FnMachBlock :=
  { startOff := 308,
    insts := [
    ],
    term := some { inst := .b 0xfffffffffffffefc#64 } }

private def bzDecompress_blkBytes_25 : List (BitVec 8) :=
  [0xa0#8, 0x02#8, 0x40#8, 0xf9#8, 0x62#8, 0x6a#8, 0x4c#8, 0xb9#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x68#8, 0x36#8, 0x40#8, 0xb9#8, 0x1f#8, 0x09#8, 0x00#8, 0x71#8, 0xca#8, 0xfc#8, 0xff#8, 0x54#8]

@[expose] def bzDecompress_blk_25 : FnMachBlock :=
  { startOff := 312,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset (.gpr 21#5) 0x0#64), reloc := .ldstLo12 5 (.sym "stderr" false) (0) .ldst64Lo12 },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.Offset (.gpr 19#5) 0xc68#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 3 (.sym "fprintf" false) 8 0 },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x34#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 2#12 false }
    ],
    term := some { inst := .bCond .GE 0xffffffffffffff98#64 } }

private def bzDecompress_blkBytes_26 : List (BitVec 8) :=
  [0xe8#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def bzDecompress_blk_26 : FnMachBlock :=
  { startOff := 340,
    insts := [
    ],
    term := some { inst := .b 0xffffffffffffffa0#64 } }

private def bzDecompress_blkBytes_27 : List (BitVec 8) :=
  [0x00#8, 0x00#8, 0x80#8, 0x12#8, 0xb5#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def bzDecompress_blk_27 : FnMachBlock :=
  { startOff := 344,
    insts := [
      { inst := .moveWide .W32 .MOVN (.gpr 0#5) 0x0#16 0 }
    ],
    term := some { inst := .b 0xfffffffffffffed4#64 } }

private def bzDecompress_blkBytes_28 : List (BitVec 8) :=
  [0x60#8, 0x00#8, 0x80#8, 0x12#8, 0xb3#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def bzDecompress_blk_28 : FnMachBlock :=
  { startOff := 352,
    insts := [
      { inst := .moveWide .W32 .MOVN (.gpr 0#5) 0x3#16 0 }
    ],
    term := some { inst := .b 0xfffffffffffffecc#64 } }

private def bzDecompress_blkBytes_29 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x1f#8, 0x2a#8, 0xb1#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def bzDecompress_blk_29 : FnMachBlock :=
  { startOff := 360,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 0#5) (.xzr) (.xzr) .LSL 0 }
    ],
    term := some { inst := .b 0xfffffffffffffec4#64 } }

private def bzDecompress_blkBytes_30 : List (BitVec 8) :=
  [0x68#8, 0x36#8, 0x40#8, 0xb9#8, 0x1f#8, 0x0d#8, 0x00#8, 0x71#8, 0xea#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def bzDecompress_blk_30 : FnMachBlock :=
  { startOff := 368,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x34#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 3#12 false }
    ],
    term := some { inst := .bCond .GE 0x1c#64 } }

private def bzDecompress_blkBytes_31 : List (BitVec 8) :=
  [0x68#8, 0x76#8, 0x4c#8, 0xb9#8, 0x69#8, 0x6e#8, 0x4c#8, 0xb9#8, 0x1f#8, 0x01#8, 0x09#8, 0x6b#8, 0x88#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x05#8, 0x88#8, 0x5a#8, 0xa8#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def bzDecompress_blk_31 : FnMachBlock :=
  { startOff := 380,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 19#5) 0xc74#64) },
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.Offset (.gpr 19#5) 0xc6c#64) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 8#5) (.gpr 9#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x4#16 0 },
      { inst := .condSelect .W32 .CSNEG (.gpr 0#5) (.gpr 8#5) (.gpr 8#5) .EQ }
    ],
    term := some { inst := .b 0xfffffffffffffea0#64 } }

private def bzDecompress_blkBytes_32 : List (BitVec 8) :=
  [0xa0#8, 0x02#8, 0x40#8, 0xf9#8, 0x62#8, 0x6e#8, 0x4c#8, 0xb9#8, 0x01#8, 0x00#8, 0x00#8, 0x90#8, 0x21#8, 0x00#8, 0x00#8, 0x91#8, 0x63#8, 0x76#8, 0x4c#8, 0xb9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xf4#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def bzDecompress_blk_32 : FnMachBlock :=
  { startOff := 404,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset (.gpr 21#5) 0x0#64), reloc := .ldstLo12 5 (.sym "stderr" false) (0) .ldst64Lo12 },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.Offset (.gpr 19#5) 0xc6c#64) },
      { inst := .nop, reloc := .adrpAdd 7 (.atom str1_1_off5d0AtomId 0) 0 (.gpr 1#5) },
      { inst := .ldr .W32 .W32 false (.gpr 3#5) (.Offset (.gpr 19#5) 0xc74#64) },
      { inst := .bl 0x0#64, reloc := .call26 3 (.sym "fprintf" false) 8 0 }
    ],
    term := some { inst := .b 0xffffffffffffffd0#64 } }

@[expose] def bzDecompressMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [(.sym "BZ2_decompress" false, 1, 1), (.atom unRLE_obuf_to_output_FASTAtomId 0, 1, 1), (.atom unRLE_obuf_to_output_SMALLAtomId 0, 1, 1), (.sym "fprintf" false, 8, 0), (.sym "fputc" false, 2, 1), (.sym "stderr" false, 0, 0), (.atom str1_1_off5beAtomId 0, 0, 0), (.atom str1_1_off5d0AtomId 0, 0, 0)],
    blocks := (List.append [bzDecompress_blk_0, bzDecompress_blk_1, bzDecompress_blk_2, bzDecompress_blk_3, bzDecompress_blk_4, bzDecompress_blk_5, bzDecompress_blk_6, bzDecompress_blk_7, bzDecompress_blk_8, bzDecompress_blk_9, bzDecompress_blk_10, bzDecompress_blk_11, bzDecompress_blk_12, bzDecompress_blk_13, bzDecompress_blk_14, bzDecompress_blk_15] (List.append [bzDecompress_blk_16, bzDecompress_blk_17, bzDecompress_blk_18, bzDecompress_blk_19, bzDecompress_blk_20, bzDecompress_blk_21, bzDecompress_blk_22, bzDecompress_blk_23] [bzDecompress_blk_24, bzDecompress_blk_25, bzDecompress_blk_26, bzDecompress_blk_27, bzDecompress_blk_28, bzDecompress_blk_29, bzDecompress_blk_30, bzDecompress_blk_31, bzDecompress_blk_32])) }

@[expose] def bzDecompress_blockIns_c0 : List FnBlockInHint := [
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x23), (.slot 3, .savedCallee .x22), (.slot 4, .savedCallee .x21), (.slot 5, .savedCallee .x20), (.slot 6, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x23), (.slot 3, .savedCallee .x22), (.slot 4, .savedCallee .x21), (.slot 5, .savedCallee .x20), (.slot 6, .savedCallee .x19)], ssaLocs := [], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x23), (.slot 3, .savedCallee .x22), (.slot 4, .savedCallee .x21), (.slot 5, .savedCallee .x20), (.slot 6, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x23), (.slot 3, .savedCallee .x22), (.slot 4, .savedCallee .x21), (.slot 5, .savedCallee .x20), (.slot 6, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 21#5, .symPage 5 (.sym "stderr" false) (0)), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x23), (.slot 3, .savedCallee .x22), (.slot 4, .savedCallee .x21), (.slot 5, .savedCallee .x20), (.slot 6, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 20#5, .i64), (.gpr 23#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 21#5, .symPage 5 (.sym "stderr" false) (0)), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x23), (.slot 3, .savedCallee .x22), (.slot 4, .savedCallee .x21), (.slot 5, .savedCallee .x20), (.slot 6, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 20#5, .i64), (.gpr 23#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 21#5, .symPage 5 (.sym "stderr" false) (0)), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x23), (.slot 3, .savedCallee .x22), (.slot 4, .savedCallee .x21), (.slot 5, .savedCallee .x20), (.slot 6, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 20#5, .i64), (.gpr 23#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 21#5, .symPage 5 (.sym "stderr" false) (0)), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x23), (.slot 3, .savedCallee .x22), (.slot 4, .savedCallee .x21), (.slot 5, .savedCallee .x20), (.slot 6, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 20#5, .i64), (.gpr 23#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 21#5, .symPage 5 (.sym "stderr" false) (0)), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x23), (.slot 3, .savedCallee .x22), (.slot 4, .savedCallee .x21), (.slot 5, .savedCallee .x20), (.slot 6, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 20#5, .i64), (.gpr 23#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 21#5, .symPage 5 (.sym "stderr" false) (0)), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x23), (.slot 3, .savedCallee .x22), (.slot 4, .savedCallee .x21), (.slot 5, .savedCallee .x20), (.slot 6, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 20#5, .i64), (.gpr 23#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x23), (.slot 3, .savedCallee .x22), (.slot 4, .savedCallee .x21), (.slot 5, .savedCallee .x20), (.slot 6, .savedCallee .x19)], ssaLocs := [], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 21#5, .symPage 5 (.sym "stderr" false) (0)), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x23), (.slot 3, .savedCallee .x22), (.slot 4, .savedCallee .x21), (.slot 5, .savedCallee .x20), (.slot 6, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 20#5, .i64), (.gpr 23#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 21#5, .symPage 5 (.sym "stderr" false) (0)), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x23), (.slot 3, .savedCallee .x22), (.slot 4, .savedCallee .x21), (.slot 5, .savedCallee .x20), (.slot 6, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 20#5, .i64), (.gpr 23#5, .i64)], hasFlags := false }
]

@[expose] def bzDecompress_blockIns_c1 : List FnBlockInHint := [
  { spOff := (-64), symLocs := [(.gpr 21#5, .symPage 5 (.sym "stderr" false) (0)), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x23), (.slot 3, .savedCallee .x22), (.slot 4, .savedCallee .x21), (.slot 5, .savedCallee .x20), (.slot 6, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 23#5, .i64), (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 21#5, .symPage 5 (.sym "stderr" false) (0)), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x23), (.slot 3, .savedCallee .x22), (.slot 4, .savedCallee .x21), (.slot 5, .savedCallee .x20), (.slot 6, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 23#5, .i64), (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 21#5, .symPage 5 (.sym "stderr" false) (0)), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x23), (.slot 3, .savedCallee .x22), (.slot 4, .savedCallee .x21), (.slot 5, .savedCallee .x20), (.slot 6, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 19#5, .i64), (.gpr 23#5, .i64), (.gpr 22#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 21#5, .symPage 5 (.sym "stderr" false) (0)), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x23), (.slot 3, .savedCallee .x22), (.slot 4, .savedCallee .x21), (.slot 5, .savedCallee .x20), (.slot 6, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 23#5, .i64), (.gpr 22#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 21#5, .symPage 5 (.sym "stderr" false) (0)), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x23), (.slot 3, .savedCallee .x22), (.slot 4, .savedCallee .x21), (.slot 5, .savedCallee .x20), (.slot 6, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 23#5, .i64), (.gpr 22#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 21#5, .symPage 5 (.sym "stderr" false) (0)), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x23), (.slot 3, .savedCallee .x22), (.slot 4, .savedCallee .x21), (.slot 5, .savedCallee .x20), (.slot 6, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 23#5, .i64), (.gpr 8#5, .i64), (.gpr 22#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 21#5, .symPage 5 (.sym "stderr" false) (0)), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x23), (.slot 3, .savedCallee .x22), (.slot 4, .savedCallee .x21), (.slot 5, .savedCallee .x20), (.slot 6, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 20#5, .i64), (.gpr 23#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 21#5, .symPage 5 (.sym "stderr" false) (0)), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x23), (.slot 3, .savedCallee .x22), (.slot 4, .savedCallee .x21), (.slot 5, .savedCallee .x20), (.slot 6, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 0#5, .i64), (.gpr 22#5, .i64), (.gpr 20#5, .i64), (.gpr 23#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x23), (.slot 3, .savedCallee .x22), (.slot 4, .savedCallee .x21), (.slot 5, .savedCallee .x20), (.slot 6, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 21#5, .symPage 5 (.sym "stderr" false) (0)), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x23), (.slot 3, .savedCallee .x22), (.slot 4, .savedCallee .x21), (.slot 5, .savedCallee .x20), (.slot 6, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 3#5, .i64), (.gpr 23#5, .i64), (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 21#5, .symPage 5 (.sym "stderr" false) (0)), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x23), (.slot 3, .savedCallee .x22), (.slot 4, .savedCallee .x21), (.slot 5, .savedCallee .x20), (.slot 6, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 23#5, .i64), (.gpr 22#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x23), (.slot 3, .savedCallee .x22), (.slot 4, .savedCallee .x21), (.slot 5, .savedCallee .x20), (.slot 6, .savedCallee .x19)], ssaLocs := [], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x23), (.slot 3, .savedCallee .x22), (.slot 4, .savedCallee .x21), (.slot 5, .savedCallee .x20), (.slot 6, .savedCallee .x19)], ssaLocs := [], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x23), (.slot 3, .savedCallee .x22), (.slot 4, .savedCallee .x21), (.slot 5, .savedCallee .x20), (.slot 6, .savedCallee .x19)], ssaLocs := [], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 21#5, .symPage 5 (.sym "stderr" false) (0)), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x23), (.slot 3, .savedCallee .x22), (.slot 4, .savedCallee .x21), (.slot 5, .savedCallee .x20), (.slot 6, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x23), (.slot 3, .savedCallee .x22), (.slot 4, .savedCallee .x21), (.slot 5, .savedCallee .x20), (.slot 6, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64)], hasFlags := false }
]

@[expose] def bzDecompress_blockIns_c2 : List FnBlockInHint := [
  { spOff := (-64), symLocs := [(.gpr 21#5, .symPage 5 (.sym "stderr" false) (0)), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x23), (.slot 3, .savedCallee .x22), (.slot 4, .savedCallee .x21), (.slot 5, .savedCallee .x20), (.slot 6, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64)], hasFlags := false }
]

@[expose] def bzDecompressHints : FnHints :=
  { layout := {
      frameSize := 64,
      maxCalleeStack := 0,
      regions := [.slot 0 0 8, .slot 1 8 8, .slot 2 16 8, .pad 24 8, .slot 3 32 8, .slot 4 40 8, .slot 5 48 8, .slot 6 56 8] },
    blockIns := (List.append bzDecompress_blockIns_c0 (List.append bzDecompress_blockIns_c1 bzDecompress_blockIns_c2)),
    retRegs := [(.gpr 0#5, .i64)] }

-- Block 0 (%0=x0)
@[expose] def bzDecompress_ir_0 : BasicBlock :=
  { params := [.i64],
    ops := [
    ],
    term := .condBr (.eqZero64 0) 5 [] 1 [0] }

-- Block 1 (%0=x0)
@[expose] def bzDecompress_ir_1 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const64 0x30#64) [],  -- %1
      .pure .add64 [1, 0],  -- %2
      .load .X64 false true 0  -- %3
    ],
    term := .condBr (.eqZero64 0) 3 [] 2 [0, 3] }

-- Block 2 (%0=x19, %1=x0)
@[expose] def bzDecompress_ir_2 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .load .X64 false true 1,  -- %2
      .pure .sub64 [0, 1],  -- %3
      .pure .subFlags64 [1, 2]  -- %4
    ],
    term := .condBr (.flags .EQ 0) 6 [4] 3 [] }

-- Block 3 (no params)
@[expose] def bzDecompress_ir_3 : BasicBlock :=
  { params := [],
    ops := [
      .pure (.const32 0xfffffffe#32) [],  -- %0
      .pure .zext32to64 [0]  -- %1
    ],
    term := .jump 4 [0] }

-- Block 4 (%0=x0)
@[expose] def bzDecompress_ir_4 : BasicBlock :=
  { params := [.i64],
    ops := [
    ],
    term := .ret [0] }

-- Block 5 (no params)
@[expose] def bzDecompress_ir_5 : BasicBlock :=
  { params := [],
    ops := [
      .pure (.const32 0xfffffffe#32) [],  -- %0
      .pure .zext32to64 [0]  -- %1
    ],
    term := .ret [0] }

-- Block 6 (%0=x19)
@[expose] def bzDecompress_ir_6 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const64 0x8#64) [],  -- %1
      .pure .add64 [1, 0],  -- %2
      .load .W32 false false 0,  -- %3
      .pure (.const32 0xfa50#32) [],  -- %4
      .pure (.symAddr 6 0) [],  -- %5
      .pure (.const32 0xe#32) [],  -- %6
      .pure .zext32to64 [3],  -- %7
      .pure .zext32to64 [3],  -- %8
      .pure .zext32to64 [2]  -- %9
    ],
    term := .jump 7 [2, 9, 1, 4, 0] }

-- Block 7 (%0=x8, %1=x19, %2=x22, %3=x20, %4=x23)
@[expose] def bzDecompress_ir_7 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [4],  -- %5
      .pure (.const32 0x1#32) [],  -- %6
      .pure .sub32 [1, 0],  -- %7
      .pure .subFlags32 [2, 1]  -- %8
    ],
    term := .condBr (.flags .EQ 0) 27 [] 8 [8, 7, 6, 5, 4] }

-- Block 8 (%0=x8, %1=x19, %2=x22, %3=x20, %4=x23)
@[expose] def bzDecompress_ir_8 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [4],  -- %5
      .pure (.const32 0x2#32) [],  -- %6
      .pure .sub32 [1, 0],  -- %7
      .pure .subFlags32 [2, 1]  -- %8
    ],
    term := .condBr (.flags .EQ 0) 11 [7, 6, 5, 4] 9 [8, 7, 6, 5, 4] }

-- Block 9 (%0=x8, %1=x19, %2=x22, %3=x20, %4=x23)
@[expose] def bzDecompress_ir_9 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [4],  -- %5
      .pure (.const32 0xa#32) [],  -- %6
      .pure .sub32 [1, 0],  -- %7
      .pure .subFlags32 [2, 1]  -- %8
    ],
    term := .condBr (.flags .LT 0) 7 [8, 7, 6, 5, 4] 10 [7, 6, 5, 4] }

-- Block 10 (%0=x19, %1=x22, %2=x20, %3=x23)
@[expose] def bzDecompress_ir_10 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .jump 22 [3, 2, 1, 0] }

-- Block 11 (%0=x19, %1=x22, %2=x20, %3=x23)
@[expose] def bzDecompress_ir_11 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x2c#64) [],  -- %4
      .pure .add64 [4, 0],  -- %5
      .load .B8 false false 0  -- %6
    ],
    term := .condBr (.eqZero32 0) 14 [6, 5, 4, 3] 12 [6, 5, 4, 3] }

-- Block 12 (%0=x19, %1=x22, %2=x20, %3=x23)
@[expose] def bzDecompress_ir_12 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %4
      .pure .or64 [0, 4],  -- %5
      .call 2 [0] 1,  -- %6
      .pure .trunc64to32 [0],  -- %7
      .pure (.const32 0xff#32) [],  -- %8
      .pure .and32 [1, 0],  -- %9
      .pure .zext32to64 [0]  -- %10
    ],
    term := .condBr (.bitZero64 0 0) 15 [10, 9, 8, 7] 13 [] }

-- Block 13 (no params)
@[expose] def bzDecompress_ir_13 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .jump 28 [] }

-- Block 14 (%0=x19, %1=x22, %2=x20, %3=x23)
@[expose] def bzDecompress_ir_14 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %4
      .pure .or64 [0, 4],  -- %5
      .call 1 [0] 1,  -- %6
      .pure .trunc64to32 [0],  -- %7
      .pure (.const32 0xff#32) [],  -- %8
      .pure .and32 [1, 0],  -- %9
      .pure .zext32to64 [0]  -- %10
    ],
    term := .condBr (.bitOne64 0 0) 28 [] 15 [10, 9, 8, 7] }

-- Block 15 (%0=x19, %1=x22, %2=x20, %3=x23)
@[expose] def bzDecompress_ir_15 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure .add64 [3, 2],  -- %4
      .load .W32 false false 0,  -- %5
      .pure (.const64 0x444#64) [],  -- %6
      .pure .add64 [6, 0],  -- %7
      .load .W32 false false 0,  -- %8
      .pure (.const32 0x1#32) [],  -- %9
      .pure .add32 [4, 0],  -- %10
      .pure .sub32 [2, 0],  -- %11
      .pure .subFlags32 [3, 1]  -- %12
    ],
    term := .condBr (.flags .NE 0) 29 [] 16 [12, 10, 9, 11] }

-- Block 16 (%0=x19, %1=x20, %2=x23, %3=x22)
@[expose] def bzDecompress_ir_16 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x10#64) [],  -- %4
      .pure .add64 [4, 0],  -- %5
      .load .W32 false false 0  -- %6
    ],
    term := .condBr (.neZero32 0) 29 [] 17 [6, 5, 4, 3] }

-- Block 17 (%0=x19, %1=x20, %2=x23, %3=x22)
@[expose] def bzDecompress_ir_17 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0xc70#64) [],  -- %4
      .pure .add64 [4, 0],  -- %5
      .load .W32 false false 0,  -- %6
      .pure (.const64 0x34#64) [],  -- %7
      .pure .add64 [7, 0],  -- %8
      .load .W32 false false 0,  -- %9
      .pure (.const32 0x0#32) [],  -- %10
      .pure .orn32 [0, 4],  -- %11
      .pure (.const32 0x2#32) [],  -- %12
      .pure .sub32 [3, 0],  -- %13
      .pure .subFlags32 [4, 1],  -- %14
      .pure (.const64 0xc70#64) [],  -- %15
      .pure .add64 [15, 0],  -- %16
      .store .W32 0 5,  -- effect
      .pure .zext32to64 [5],  -- %17
      .pure .zext32to64 [8]  -- %18
    ],
    term := .condBr (.flags .GT 4) 25 [18, 17, 1, 16, 15] 18 [0, 18, 16, 15, 17] }

-- Block 18 (%0=x8, %1=x19, %2=x23, %3=x22, %4=x20)
@[expose] def bzDecompress_ir_18 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [4],  -- %5
      .pure (.const32 0x2#32) [],  -- %6
      .pure .sub32 [1, 0],  -- %7
      .pure .subFlags32 [2, 1]  -- %8
    ],
    term := .condBr (.flags .LT 0) 20 [7, 6, 5, 4] 19 [7, 6, 5, 4] }

-- Block 19 (%0=x19, %1=x23, %2=x22, %3=x20)
@[expose] def bzDecompress_ir_19 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.symAddr 5 0) [],  -- %4
      .load .X64 false true 0,  -- %5
      .pure (.const32 0x5d#32) [],  -- %6
      .pure .zext32to64 [0],  -- %7
      .call 4 [0, 2] 1  -- %8
    ],
    term := .jump 20 [8, 7, 6, 5] }

-- Block 20 (%0=x19, %1=x23, %2=x22, %3=x20)
@[expose] def bzDecompress_ir_20 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0xc70#64) [],  -- %4
      .pure .add64 [4, 0],  -- %5
      .load .W32 false false 0,  -- %6
      .pure (.const64 0xc68#64) [],  -- %7
      .pure .add64 [7, 0],  -- %8
      .load .W32 false false 0,  -- %9
      .pure .sub32 [3, 0],  -- %10
      .pure .subFlags32 [4, 1],  -- %11
      .pure .zext32to64 [5]  -- %12
    ],
    term := .condBr (.flags .NE 1) 28 [] 21 [12, 11, 0, 10, 9] }

-- Block 21 (%0=x19, %1=x23, %2=x8, %3=x22, %4=x20)
@[expose] def bzDecompress_ir_21 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0xc74#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .load .W32 false false 0,  -- %7
      .pure (.const64 0x8#64) [],  -- %8
      .pure .add64 [8, 0],  -- %9
      .pure .trunc64to32 [8],  -- %10
      .store .W32 1 0,  -- effect
      .pure .trunc64to32 [8],  -- %11
      .pure (.const32 0x1f#32) [],  -- %12
      .pure .ror32 [5, 0],  -- %13
      .pure .xor32 [2, 0],  -- %14
      .pure (.const64 0xc74#64) [],  -- %15
      .pure .add64 [15, 0],  -- %16
      .store .W32 0 2  -- effect
    ],
    term := .jump 22 [16, 13, 12, 15] }

-- Block 22 (%0=x19, %1=x22, %2=x20, %3=x23)
@[expose] def bzDecompress_ir_22 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %4
      .pure .or64 [0, 4],  -- %5
      .call 0 [0] 1,  -- %6
      .pure .trunc64to32 [0],  -- %7
      .pure (.const32 0x4#32) [],  -- %8
      .pure .sub32 [1, 0],  -- %9
      .pure .subFlags32 [2, 1]  -- %10
    ],
    term := .condBr (.flags .EQ 0) 30 [10] 23 [10, 4, 9, 8, 7] }

-- Block 23 (%0=x19, %1=x0, %2=x22, %3=x20, %4=x23)
@[expose] def bzDecompress_ir_23 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x8#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .load .W32 false false 0,  -- %7
      .pure (.const32 0x2#32) [],  -- %8
      .pure .sub32 [1, 0],  -- %9
      .pure .subFlags32 [2, 1],  -- %10
      .pure (.const32 0x2#32) [],  -- %11
      .pure .zext32to64 [0]  -- %12
    ],
    term := .condBr (.flags .EQ 2) 7 [0, 12, 10, 9, 8] 24 [11] }

-- Block 24 (%0=x0)
@[expose] def bzDecompress_ir_24 : BasicBlock :=
  { params := [.i64],
    ops := [
    ],
    term := .jump 4 [0] }

-- Block 25 (%0=x19, %1=x20, %2=x3, %3=x23, %4=x22)
@[expose] def bzDecompress_ir_25 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.symAddr 5 0) [],  -- %5
      .load .X64 false true 0,  -- %6
      .pure (.const64 0xc68#64) [],  -- %7
      .pure .add64 [7, 0],  -- %8
      .load .W32 false false 0,  -- %9
      .pure (.const64 0x0#64) [],  -- %10
      .pure .or64 [0, 9],  -- %11
      .pure .zext32to64 [2],  -- %12
      .undef64,  -- %13
      .undef64,  -- %14
      .undef64,  -- %15
      .undef64,  -- %16
      .call 3 [10, 5, 4, 14, 3, 2, 1, 0] 0,  -- call (void)
      .pure (.const64 0x34#64) [],  -- %17
      .pure .add64 [17, 0],  -- %18
      .load .W32 false false 0,  -- %19
      .pure (.const32 0x2#32) [],  -- %20
      .pure .sub32 [1, 0],  -- %21
      .pure .subFlags32 [2, 1]  -- %22
    ],
    term := .condBr (.flags .GE 0) 19 [22, 19, 18, 21] 26 [22, 19, 18, 21] }

-- Block 26 (%0=x19, %1=x23, %2=x22, %3=x20)
@[expose] def bzDecompress_ir_26 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .jump 20 [3, 2, 1, 0] }

-- Block 27 (no params)
@[expose] def bzDecompress_ir_27 : BasicBlock :=
  { params := [],
    ops := [
      .pure (.const32 0xffffffff#32) [],  -- %0
      .pure .zext32to64 [0]  -- %1
    ],
    term := .jump 4 [0] }

-- Block 28 (no params)
@[expose] def bzDecompress_ir_28 : BasicBlock :=
  { params := [],
    ops := [
      .pure (.const32 0xfffffffc#32) [],  -- %0
      .pure .zext32to64 [0]  -- %1
    ],
    term := .jump 4 [0] }

-- Block 29 (no params)
@[expose] def bzDecompress_ir_29 : BasicBlock :=
  { params := [],
    ops := [
      .pure (.const32 0x0#32) [],  -- %0
      .pure (.const32 0x0#32) [],  -- %1
      .pure .or32 [1, 0],  -- %2
      .pure .zext32to64 [0]  -- %3
    ],
    term := .jump 4 [0] }

-- Block 30 (%0=x19)
@[expose] def bzDecompress_ir_30 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const64 0x34#64) [],  -- %1
      .pure .add64 [1, 0],  -- %2
      .load .W32 false false 0,  -- %3
      .pure (.const32 0x3#32) [],  -- %4
      .pure .sub32 [1, 0],  -- %5
      .pure .subFlags32 [2, 1]  -- %6
    ],
    term := .condBr (.flags .GE 0) 32 [6] 31 [6] }

-- Block 31 (%0=x19)
@[expose] def bzDecompress_ir_31 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const64 0xc74#64) [],  -- %1
      .pure .add64 [1, 0],  -- %2
      .load .W32 false false 0,  -- %3
      .pure (.const64 0xc6c#64) [],  -- %4
      .pure .add64 [4, 0],  -- %5
      .load .W32 false false 0,  -- %6
      .pure .sub32 [3, 0],  -- %7
      .pure .subFlags32 [4, 1],  -- %8
      .pure (.const32 0x4#32) [],  -- %9
      .pure (.csneg32 .EQ) [0, 0, 1],  -- %10
      .pure .zext32to64 [0]  -- %11
    ],
    term := .jump 4 [0] }

-- Block 32 (%0=x19)
@[expose] def bzDecompress_ir_32 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.symAddr 5 0) [],  -- %1
      .load .X64 false true 0,  -- %2
      .pure (.const64 0xc6c#64) [],  -- %3
      .pure .add64 [3, 0],  -- %4
      .load .W32 false false 0,  -- %5
      .pure (.symAddr 7 0) [],  -- %6
      .pure (.const64 0xc74#64) [],  -- %7
      .pure .add64 [7, 0],  -- %8
      .load .W32 false false 0,  -- %9
      .pure .zext32to64 [4],  -- %10
      .pure .zext32to64 [1],  -- %11
      .undef64,  -- %12
      .undef64,  -- %13
      .undef64,  -- %14
      .undef64,  -- %15
      .call 3 [13, 9, 5, 4, 3, 2, 1, 0] 0  -- call (void)
    ],
    term := .jump 31 [15] }

@[expose] def bzDecompressIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64],
    retTys := [.i64],
    allocas := [],
    blocks := (List.append [bzDecompress_ir_0, bzDecompress_ir_1, bzDecompress_ir_2, bzDecompress_ir_3, bzDecompress_ir_4, bzDecompress_ir_5, bzDecompress_ir_6, bzDecompress_ir_7, bzDecompress_ir_8, bzDecompress_ir_9, bzDecompress_ir_10, bzDecompress_ir_11, bzDecompress_ir_12, bzDecompress_ir_13, bzDecompress_ir_14, bzDecompress_ir_15] (List.append [bzDecompress_ir_16, bzDecompress_ir_17, bzDecompress_ir_18, bzDecompress_ir_19, bzDecompress_ir_20, bzDecompress_ir_21, bzDecompress_ir_22, bzDecompress_ir_23] [bzDecompress_ir_24, bzDecompress_ir_25, bzDecompress_ir_26, bzDecompress_ir_27, bzDecompress_ir_28, bzDecompress_ir_29, bzDecompress_ir_30, bzDecompress_ir_31, bzDecompress_ir_32])) }

private def bzDecompressBlockOffs : List Nat := (List.append [0, 4, 32, 44, 48, 68, 76, 100, 108, 116, 124, 128, 136, 152, 156, 172] (List.append [192, 200, 224, 232, 244, 260, 276, 292] [308, 312, 340, 344, 352, 360, 368, 380, 404]))

private def bzDecompressChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  (List.append [([], bzDecompress_blkBytes_0), ([], bzDecompress_blkBytes_1), ([], bzDecompress_blkBytes_2), ([], bzDecompress_blkBytes_3), ([], bzDecompress_blkBytes_4), ([], bzDecompress_blkBytes_5), ([], bzDecompress_blkBytes_6), ([], bzDecompress_blkBytes_7), ([], bzDecompress_blkBytes_8), ([], bzDecompress_blkBytes_9), ([], bzDecompress_blkBytes_10), ([], bzDecompress_blkBytes_11), ([], bzDecompress_blkBytes_12), ([], bzDecompress_blkBytes_13), ([], bzDecompress_blkBytes_14), ([], bzDecompress_blkBytes_15)] (List.append [([], bzDecompress_blkBytes_16), ([], bzDecompress_blkBytes_17), ([], bzDecompress_blkBytes_18), ([], bzDecompress_blkBytes_19), ([], bzDecompress_blkBytes_20), ([], bzDecompress_blkBytes_21), ([], bzDecompress_blkBytes_22), ([], bzDecompress_blkBytes_23)] [([], bzDecompress_blkBytes_24), ([], bzDecompress_blkBytes_25), ([], bzDecompress_blkBytes_26), ([], bzDecompress_blkBytes_27), ([], bzDecompress_blkBytes_28), ([], bzDecompress_blkBytes_29), ([], bzDecompress_blkBytes_30), ([], bzDecompress_blkBytes_31), ([], bzDecompress_blkBytes_32)]))

private def bzDecompressTail : List (BitVec 8) := []

private theorem bzDecompress_meta_ok :
    checkFnCertMeta bZ2_bzDecompressAtom bzDecompressMachCFG bzDecompressHints bzDecompressIR bzDecompressChunks bzDecompressTail bzDecompressBlockOffs = true := by
  decide +kernel

private theorem bzDecompress_blk0_mach :
    checkFnMachBlockBytes bZ2_bzDecompressAtom.relocs bzDecompress_blkBytes_0 bzDecompress_blk_0 = true := by
  decide +kernel
private theorem bzDecompress_blk0_lift :
    (liftFnBlockFast bzDecompressBlockOffs bzDecompressHints 0 bzDecompress_blk_0 == some bzDecompress_ir_0) = true := by
  decide +kernel
private theorem bzDecompress_blk1_mach :
    checkFnMachBlockBytes bZ2_bzDecompressAtom.relocs bzDecompress_blkBytes_1 bzDecompress_blk_1 = true := by
  decide +kernel
private theorem bzDecompress_blk1_lift :
    (liftFnBlockFast bzDecompressBlockOffs bzDecompressHints 1 bzDecompress_blk_1 == some bzDecompress_ir_1) = true := by
  decide +kernel
private theorem bzDecompress_blk2_mach :
    checkFnMachBlockBytes bZ2_bzDecompressAtom.relocs bzDecompress_blkBytes_2 bzDecompress_blk_2 = true := by
  decide +kernel
private theorem bzDecompress_blk2_lift :
    (liftFnBlockFast bzDecompressBlockOffs bzDecompressHints 2 bzDecompress_blk_2 == some bzDecompress_ir_2) = true := by
  decide +kernel
private theorem bzDecompress_blk3_mach :
    checkFnMachBlockBytes bZ2_bzDecompressAtom.relocs bzDecompress_blkBytes_3 bzDecompress_blk_3 = true := by
  decide +kernel
private theorem bzDecompress_blk3_lift :
    (liftFnBlockFast bzDecompressBlockOffs bzDecompressHints 3 bzDecompress_blk_3 == some bzDecompress_ir_3) = true := by
  decide +kernel
private theorem bzDecompress_blk4_mach :
    checkFnMachBlockBytes bZ2_bzDecompressAtom.relocs bzDecompress_blkBytes_4 bzDecompress_blk_4 = true := by
  decide +kernel
private theorem bzDecompress_blk4_lift :
    (liftFnBlockFast bzDecompressBlockOffs bzDecompressHints 4 bzDecompress_blk_4 == some bzDecompress_ir_4) = true := by
  decide +kernel
private theorem bzDecompress_blk5_mach :
    checkFnMachBlockBytes bZ2_bzDecompressAtom.relocs bzDecompress_blkBytes_5 bzDecompress_blk_5 = true := by
  decide +kernel
private theorem bzDecompress_blk5_lift :
    (liftFnBlockFast bzDecompressBlockOffs bzDecompressHints 5 bzDecompress_blk_5 == some bzDecompress_ir_5) = true := by
  decide +kernel
private theorem bzDecompress_blk6_mach :
    checkFnMachBlockBytes bZ2_bzDecompressAtom.relocs bzDecompress_blkBytes_6 bzDecompress_blk_6 = true := by
  decide +kernel
private theorem bzDecompress_blk6_lift :
    (liftFnBlockFast bzDecompressBlockOffs bzDecompressHints 6 bzDecompress_blk_6 == some bzDecompress_ir_6) = true := by
  decide +kernel
private theorem bzDecompress_blk7_mach :
    checkFnMachBlockBytes bZ2_bzDecompressAtom.relocs bzDecompress_blkBytes_7 bzDecompress_blk_7 = true := by
  decide +kernel
private theorem bzDecompress_blk7_lift :
    (liftFnBlockFast bzDecompressBlockOffs bzDecompressHints 7 bzDecompress_blk_7 == some bzDecompress_ir_7) = true := by
  decide +kernel
private theorem bzDecompress_blk8_mach :
    checkFnMachBlockBytes bZ2_bzDecompressAtom.relocs bzDecompress_blkBytes_8 bzDecompress_blk_8 = true := by
  decide +kernel
private theorem bzDecompress_blk8_lift :
    (liftFnBlockFast bzDecompressBlockOffs bzDecompressHints 8 bzDecompress_blk_8 == some bzDecompress_ir_8) = true := by
  decide +kernel
private theorem bzDecompress_blk9_mach :
    checkFnMachBlockBytes bZ2_bzDecompressAtom.relocs bzDecompress_blkBytes_9 bzDecompress_blk_9 = true := by
  decide +kernel
private theorem bzDecompress_blk9_lift :
    (liftFnBlockFast bzDecompressBlockOffs bzDecompressHints 9 bzDecompress_blk_9 == some bzDecompress_ir_9) = true := by
  decide +kernel
private theorem bzDecompress_blk10_mach :
    checkFnMachBlockBytes bZ2_bzDecompressAtom.relocs bzDecompress_blkBytes_10 bzDecompress_blk_10 = true := by
  decide +kernel
private theorem bzDecompress_blk10_lift :
    (liftFnBlockFast bzDecompressBlockOffs bzDecompressHints 10 bzDecompress_blk_10 == some bzDecompress_ir_10) = true := by
  decide +kernel
private theorem bzDecompress_blk11_mach :
    checkFnMachBlockBytes bZ2_bzDecompressAtom.relocs bzDecompress_blkBytes_11 bzDecompress_blk_11 = true := by
  decide +kernel
private theorem bzDecompress_blk11_lift :
    (liftFnBlockFast bzDecompressBlockOffs bzDecompressHints 11 bzDecompress_blk_11 == some bzDecompress_ir_11) = true := by
  decide +kernel
private theorem bzDecompress_blk12_mach :
    checkFnMachBlockBytes bZ2_bzDecompressAtom.relocs bzDecompress_blkBytes_12 bzDecompress_blk_12 = true := by
  decide +kernel
private theorem bzDecompress_blk12_lift :
    (liftFnBlockFast bzDecompressBlockOffs bzDecompressHints 12 bzDecompress_blk_12 == some bzDecompress_ir_12) = true := by
  decide +kernel
private theorem bzDecompress_blk13_mach :
    checkFnMachBlockBytes bZ2_bzDecompressAtom.relocs bzDecompress_blkBytes_13 bzDecompress_blk_13 = true := by
  decide +kernel
private theorem bzDecompress_blk13_lift :
    (liftFnBlockFast bzDecompressBlockOffs bzDecompressHints 13 bzDecompress_blk_13 == some bzDecompress_ir_13) = true := by
  decide +kernel
private theorem bzDecompress_blk14_mach :
    checkFnMachBlockBytes bZ2_bzDecompressAtom.relocs bzDecompress_blkBytes_14 bzDecompress_blk_14 = true := by
  decide +kernel
private theorem bzDecompress_blk14_lift :
    (liftFnBlockFast bzDecompressBlockOffs bzDecompressHints 14 bzDecompress_blk_14 == some bzDecompress_ir_14) = true := by
  decide +kernel
private theorem bzDecompress_blk15_mach :
    checkFnMachBlockBytes bZ2_bzDecompressAtom.relocs bzDecompress_blkBytes_15 bzDecompress_blk_15 = true := by
  decide +kernel
private theorem bzDecompress_blk15_lift :
    (liftFnBlockFast bzDecompressBlockOffs bzDecompressHints 15 bzDecompress_blk_15 == some bzDecompress_ir_15) = true := by
  decide +kernel
private theorem bzDecompress_blk16_mach :
    checkFnMachBlockBytes bZ2_bzDecompressAtom.relocs bzDecompress_blkBytes_16 bzDecompress_blk_16 = true := by
  decide +kernel
private theorem bzDecompress_blk16_lift :
    (liftFnBlockFast bzDecompressBlockOffs bzDecompressHints 16 bzDecompress_blk_16 == some bzDecompress_ir_16) = true := by
  decide +kernel
private theorem bzDecompress_blk17_mach :
    checkFnMachBlockBytes bZ2_bzDecompressAtom.relocs bzDecompress_blkBytes_17 bzDecompress_blk_17 = true := by
  decide +kernel
private theorem bzDecompress_blk17_lift :
    (liftFnBlockFast bzDecompressBlockOffs bzDecompressHints 17 bzDecompress_blk_17 == some bzDecompress_ir_17) = true := by
  decide +kernel
private theorem bzDecompress_blk18_mach :
    checkFnMachBlockBytes bZ2_bzDecompressAtom.relocs bzDecompress_blkBytes_18 bzDecompress_blk_18 = true := by
  decide +kernel
private theorem bzDecompress_blk18_lift :
    (liftFnBlockFast bzDecompressBlockOffs bzDecompressHints 18 bzDecompress_blk_18 == some bzDecompress_ir_18) = true := by
  decide +kernel
private theorem bzDecompress_blk19_mach :
    checkFnMachBlockBytes bZ2_bzDecompressAtom.relocs bzDecompress_blkBytes_19 bzDecompress_blk_19 = true := by
  decide +kernel
private theorem bzDecompress_blk19_lift :
    (liftFnBlockFast bzDecompressBlockOffs bzDecompressHints 19 bzDecompress_blk_19 == some bzDecompress_ir_19) = true := by
  decide +kernel
private theorem bzDecompress_blk20_mach :
    checkFnMachBlockBytes bZ2_bzDecompressAtom.relocs bzDecompress_blkBytes_20 bzDecompress_blk_20 = true := by
  decide +kernel
private theorem bzDecompress_blk20_lift :
    (liftFnBlockFast bzDecompressBlockOffs bzDecompressHints 20 bzDecompress_blk_20 == some bzDecompress_ir_20) = true := by
  decide +kernel
private theorem bzDecompress_blk21_mach :
    checkFnMachBlockBytes bZ2_bzDecompressAtom.relocs bzDecompress_blkBytes_21 bzDecompress_blk_21 = true := by
  decide +kernel
private theorem bzDecompress_blk21_lift :
    (liftFnBlockFast bzDecompressBlockOffs bzDecompressHints 21 bzDecompress_blk_21 == some bzDecompress_ir_21) = true := by
  decide +kernel
private theorem bzDecompress_blk22_mach :
    checkFnMachBlockBytes bZ2_bzDecompressAtom.relocs bzDecompress_blkBytes_22 bzDecompress_blk_22 = true := by
  decide +kernel
private theorem bzDecompress_blk22_lift :
    (liftFnBlockFast bzDecompressBlockOffs bzDecompressHints 22 bzDecompress_blk_22 == some bzDecompress_ir_22) = true := by
  decide +kernel
private theorem bzDecompress_blk23_mach :
    checkFnMachBlockBytes bZ2_bzDecompressAtom.relocs bzDecompress_blkBytes_23 bzDecompress_blk_23 = true := by
  decide +kernel
private theorem bzDecompress_blk23_lift :
    (liftFnBlockFast bzDecompressBlockOffs bzDecompressHints 23 bzDecompress_blk_23 == some bzDecompress_ir_23) = true := by
  decide +kernel
private theorem bzDecompress_blk24_mach :
    checkFnMachBlockBytes bZ2_bzDecompressAtom.relocs bzDecompress_blkBytes_24 bzDecompress_blk_24 = true := by
  decide +kernel
private theorem bzDecompress_blk24_lift :
    (liftFnBlockFast bzDecompressBlockOffs bzDecompressHints 24 bzDecompress_blk_24 == some bzDecompress_ir_24) = true := by
  decide +kernel
private theorem bzDecompress_blk25_mach :
    checkFnMachBlockBytes bZ2_bzDecompressAtom.relocs bzDecompress_blkBytes_25 bzDecompress_blk_25 = true := by
  decide +kernel
private theorem bzDecompress_blk25_lift :
    (liftFnBlockFast bzDecompressBlockOffs bzDecompressHints 25 bzDecompress_blk_25 == some bzDecompress_ir_25) = true := by
  decide +kernel
private theorem bzDecompress_blk26_mach :
    checkFnMachBlockBytes bZ2_bzDecompressAtom.relocs bzDecompress_blkBytes_26 bzDecompress_blk_26 = true := by
  decide +kernel
private theorem bzDecompress_blk26_lift :
    (liftFnBlockFast bzDecompressBlockOffs bzDecompressHints 26 bzDecompress_blk_26 == some bzDecompress_ir_26) = true := by
  decide +kernel
private theorem bzDecompress_blk27_mach :
    checkFnMachBlockBytes bZ2_bzDecompressAtom.relocs bzDecompress_blkBytes_27 bzDecompress_blk_27 = true := by
  decide +kernel
private theorem bzDecompress_blk27_lift :
    (liftFnBlockFast bzDecompressBlockOffs bzDecompressHints 27 bzDecompress_blk_27 == some bzDecompress_ir_27) = true := by
  decide +kernel
private theorem bzDecompress_blk28_mach :
    checkFnMachBlockBytes bZ2_bzDecompressAtom.relocs bzDecompress_blkBytes_28 bzDecompress_blk_28 = true := by
  decide +kernel
private theorem bzDecompress_blk28_lift :
    (liftFnBlockFast bzDecompressBlockOffs bzDecompressHints 28 bzDecompress_blk_28 == some bzDecompress_ir_28) = true := by
  decide +kernel
private theorem bzDecompress_blk29_mach :
    checkFnMachBlockBytes bZ2_bzDecompressAtom.relocs bzDecompress_blkBytes_29 bzDecompress_blk_29 = true := by
  decide +kernel
private theorem bzDecompress_blk29_lift :
    (liftFnBlockFast bzDecompressBlockOffs bzDecompressHints 29 bzDecompress_blk_29 == some bzDecompress_ir_29) = true := by
  decide +kernel
private theorem bzDecompress_blk30_mach :
    checkFnMachBlockBytes bZ2_bzDecompressAtom.relocs bzDecompress_blkBytes_30 bzDecompress_blk_30 = true := by
  decide +kernel
private theorem bzDecompress_blk30_lift :
    (liftFnBlockFast bzDecompressBlockOffs bzDecompressHints 30 bzDecompress_blk_30 == some bzDecompress_ir_30) = true := by
  decide +kernel
private theorem bzDecompress_blk31_mach :
    checkFnMachBlockBytes bZ2_bzDecompressAtom.relocs bzDecompress_blkBytes_31 bzDecompress_blk_31 = true := by
  decide +kernel
private theorem bzDecompress_blk31_lift :
    (liftFnBlockFast bzDecompressBlockOffs bzDecompressHints 31 bzDecompress_blk_31 == some bzDecompress_ir_31) = true := by
  decide +kernel
private theorem bzDecompress_blk32_mach :
    checkFnMachBlockBytes bZ2_bzDecompressAtom.relocs bzDecompress_blkBytes_32 bzDecompress_blk_32 = true := by
  decide +kernel
private theorem bzDecompress_blk32_lift :
    (liftFnBlockFast bzDecompressBlockOffs bzDecompressHints 32 bzDecompress_blk_32 == some bzDecompress_ir_32) = true := by
  decide +kernel

theorem bzDecompress_decompiled :
    checkFnDecompiled bZ2_bzDecompressAtom bzDecompressMachCFG bzDecompressHints bzDecompressIR = true :=
  checkFnDecompiled_of_perBlock bzDecompressChunks bzDecompressTail bzDecompressBlockOffs bzDecompress_meta_ok
    (ListForall2.append (.cons bzDecompress_blk0_mach (.cons bzDecompress_blk1_mach (.cons bzDecompress_blk2_mach (.cons bzDecompress_blk3_mach (.cons bzDecompress_blk4_mach (.cons bzDecompress_blk5_mach (.cons bzDecompress_blk6_mach (.cons bzDecompress_blk7_mach (.cons bzDecompress_blk8_mach (.cons bzDecompress_blk9_mach (.cons bzDecompress_blk10_mach (.cons bzDecompress_blk11_mach (.cons bzDecompress_blk12_mach (.cons bzDecompress_blk13_mach (.cons bzDecompress_blk14_mach (.cons bzDecompress_blk15_mach .nil)))))))))))))))) (ListForall2.append (.cons bzDecompress_blk16_mach (.cons bzDecompress_blk17_mach (.cons bzDecompress_blk18_mach (.cons bzDecompress_blk19_mach (.cons bzDecompress_blk20_mach (.cons bzDecompress_blk21_mach (.cons bzDecompress_blk22_mach (.cons bzDecompress_blk23_mach .nil)))))))) (.cons bzDecompress_blk24_mach (.cons bzDecompress_blk25_mach (.cons bzDecompress_blk26_mach (.cons bzDecompress_blk27_mach (.cons bzDecompress_blk28_mach (.cons bzDecompress_blk29_mach (.cons bzDecompress_blk30_mach (.cons bzDecompress_blk31_mach (.cons bzDecompress_blk32_mach .nil)))))))))))
    (ListForall2.append_zipIdx 16 (.cons bzDecompress_blk0_lift (.cons bzDecompress_blk1_lift (.cons bzDecompress_blk2_lift (.cons bzDecompress_blk3_lift (.cons bzDecompress_blk4_lift (.cons bzDecompress_blk5_lift (.cons bzDecompress_blk6_lift (.cons bzDecompress_blk7_lift (.cons bzDecompress_blk8_lift (.cons bzDecompress_blk9_lift (.cons bzDecompress_blk10_lift (.cons bzDecompress_blk11_lift (.cons bzDecompress_blk12_lift (.cons bzDecompress_blk13_lift (.cons bzDecompress_blk14_lift (.cons bzDecompress_blk15_lift .nil)))))))))))))))) (ListForall2.append_zipIdx 24 (.cons bzDecompress_blk16_lift (.cons bzDecompress_blk17_lift (.cons bzDecompress_blk18_lift (.cons bzDecompress_blk19_lift (.cons bzDecompress_blk20_lift (.cons bzDecompress_blk21_lift (.cons bzDecompress_blk22_lift (.cons bzDecompress_blk23_lift .nil)))))))) (.cons bzDecompress_blk24_lift (.cons bzDecompress_blk25_lift (.cons bzDecompress_blk26_lift (.cons bzDecompress_blk27_lift (.cons bzDecompress_blk28_lift (.cons bzDecompress_blk29_lift (.cons bzDecompress_blk30_lift (.cons bzDecompress_blk31_lift (.cons bzDecompress_blk32_lift .nil)))))))))))

theorem bzDecompress_all64 : bzDecompressHints.allBlockIn64 = true := by
  decide +kernel

theorem bzDecompress_relocs_eq : bZ2_bzDecompressAtom.relocs = [{ offset := 0x54, kind := .adrpHi21, target := .sym "stderr" false, addend := 0 }, { offset := 0x58, kind := .adrpHi21, target := .atom str1_1_off5beAtomId 0, addend := 0 }, { offset := 0x5c, kind := .addLo12, target := .atom str1_1_off5beAtomId 0, addend := 0 }, { offset := 0x8c, kind := .call26, target := .atom unRLE_obuf_to_output_SMALLAtomId 0, addend := 0 }, { offset := 0xa0, kind := .call26, target := .atom unRLE_obuf_to_output_FASTAtomId 0, addend := 0 }, { offset := 0xe8, kind := .ldst64Lo12, target := .sym "stderr" false, addend := 0 }, { offset := 0xf0, kind := .call26, target := .sym "fputc" false, addend := 0 }, { offset := 0x118, kind := .call26, target := .sym "BZ2_decompress" false, addend := 0 }, { offset := 0x138, kind := .ldst64Lo12, target := .sym "stderr" false, addend := 0 }, { offset := 0x144, kind := .call26, target := .sym "fprintf" false, addend := 0 }, { offset := 0x194, kind := .ldst64Lo12, target := .sym "stderr" false, addend := 0 }, { offset := 0x19c, kind := .adrpHi21, target := .atom str1_1_off5d0AtomId 0, addend := 0 }, { offset := 0x1a0, kind := .addLo12, target := .atom str1_1_off5d0AtomId 0, addend := 0 }, { offset := 0x1a8, kind := .call26, target := .sym "fprintf" false, addend := 0 }] := rfl

-- Call/tail-call relocation offsets by target:
--   .atom unRLE_obuf_to_output_FASTAtomId 0 => [0xa0]
--   .atom unRLE_obuf_to_output_SMALLAtomId 0 => [0x8c]
--   .sym "BZ2_decompress" false => [0x118]
--   .sym "fprintf" false => [0x144, 0x1a8]
--   .sym "fputc" false => [0xf0]
theorem bzDecompress_noVen (pl : LinkPlacement) {sym : TargetRef}
    (hven : ∀ off ∈ [0x8c, 0xa0, 0xf0, 0x118, 0x144, 0x1a8], pl.veneerAt bZ2_bzDecompressAtom.id off = none) :
    ∀ r ∈ bZ2_bzDecompressAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt bZ2_bzDecompressAtom.id r.offset = none := by
  intro r hr hkind _
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hall : (bZ2_bzDecompressAtom.relocs.all fun r =>
      !(r.kind == .call26 || r.kind == .jump26) || ([0x8c, 0xa0, 0xf0, 0x118, 0x144, 0x1a8].contains r.offset)) = true := by
    decide +kernel
  have hmem := List.all_eq_true.mp hall r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h] at hnot
  · exact hcon

theorem bzDecompress_noVen_at (pl : LinkPlacement) {sym : TargetRef} (offs : List Nat)
    (hven : ∀ off ∈ offs, pl.veneerAt bZ2_bzDecompressAtom.id off = none)
    (hoffs : (bZ2_bzDecompressAtom.relocs.all fun r =>
      !((r.kind == .call26 || r.kind == .jump26) && (r.target == sym)) || offs.contains r.offset) = true := by decide +kernel) :
    ∀ r ∈ bZ2_bzDecompressAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt bZ2_bzDecompressAtom.id r.offset = none := by
  intro r hr hkind hsym
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hmem := List.all_eq_true.mp hoffs r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h, hsym] at hnot
  · exact hcon

end Bzip2ProofLib.Decomp.BZ2_bzDecompress
