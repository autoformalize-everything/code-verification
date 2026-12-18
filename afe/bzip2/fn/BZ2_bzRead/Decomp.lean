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
# Decompiled `LowIR` + Translation Certificate for `bzRead` (`.text.BZ2_bzRead`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Bzip2ProofLib.Decomp.BZ2_bzRead

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift Bzip2ProofLib.Atoms.Bzlib

-- SymId 0: BZ2_bzDecompress (1 args -> 1 rets)
-- SymId 1: atom:myfeofAtomId (1 args -> 1 rets)
-- SymId 2: ferror (1 args -> 1 rets)
-- SymId 3: fread (4 args -> 1 rets)

private def bzRead_blkBytes_0 : List (BitVec 8) :=
  [0xfd#8, 0x7b#8, 0xbc#8, 0xa9#8, 0xf6#8, 0x57#8, 0x02#8, 0xa9#8, 0xf5#8, 0x03#8, 0x00#8, 0xaa#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0xf4#8, 0x4f#8, 0x03#8, 0xa9#8, 0xf4#8, 0x03#8, 0x03#8, 0x2a#8, 0xf3#8, 0x03#8, 0x01#8, 0xaa#8, 0xf8#8, 0x5f#8, 0x01#8, 0xa9#8, 0x40#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def bzRead_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex (.sp) 0xffffffffffffffc0#64) },
      { inst := .stp .W64 (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0x20#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 21#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 29#5) (.sp) 0#12 false },
      { inst := .stp .W64 (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x30#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 20#5) (.xzr) (.gpr 3#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 19#5) (.xzr) (.gpr 1#5) .LSL 0 },
      { inst := .stp .W64 (.gpr 24#5) (.gpr 23#5) (.Offset (.sp) 0x10#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 0#5) 0x8#64 } }

private def bzRead_blkBytes_1 : List (BitVec 8) :=
  [0xbf#8, 0x02#8, 0x00#8, 0xb9#8]

@[expose] def bzRead_blk_1 : FnMachBlock :=
  { startOff := 36,
    insts := [
      { inst := .str .W32 (.xzr) (.Offset (.gpr 21#5) 0x0#64) }
    ],
    term := none }

private def bzRead_blkBytes_2 : List (BitVec 8) :=
  [0xb3#8, 0x01#8, 0x00#8, 0xb4#8]

@[expose] def bzRead_blk_2 : FnMachBlock :=
  { startOff := 40,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 19#5) 0x34#64 } }

private def bzRead_blkBytes_3 : List (BitVec 8) :=
  [0x7f#8, 0xea#8, 0x13#8, 0xb9#8, 0x62#8, 0x01#8, 0x00#8, 0xb4#8]

@[expose] def bzRead_blk_3 : FnMachBlock :=
  { startOff := 44,
    insts := [
      { inst := .str .W32 (.xzr) (.Offset (.gpr 19#5) 0x13e8#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 2#5) 0x2c#64 } }

private def bzRead_blkBytes_4 : List (BitVec 8) :=
  [0x54#8, 0x01#8, 0xf8#8, 0x37#8]

@[expose] def bzRead_blk_4 : FnMachBlock :=
  { startOff := 52,
    insts := [
    ],
    term := some { inst := .tbz .W32 true (.gpr 20#5) 31 0x28#64 } }

private def bzRead_blkBytes_5 : List (BitVec 8) :=
  [0x88#8, 0x72#8, 0x82#8, 0x52#8, 0x68#8, 0x6a#8, 0x68#8, 0x38#8, 0x88#8, 0x02#8, 0x00#8, 0x34#8]

@[expose] def bzRead_blk_5 : FnMachBlock :=
  { startOff := 56,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x1394#16 0 },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.RegOffset (.gpr 19#5) (.gpr 8#5) .UXTX 0) }
    ],
    term := some { inst := .cbz .W32 false (.gpr 8#5) 0x50#64 } }

private def bzRead_blkBytes_6 : List (BitVec 8) :=
  [0x75#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def bzRead_blk_6 : FnMachBlock :=
  { startOff := 68,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 21#5) 0xc#64 } }

private def bzRead_blkBytes_7 : List (BitVec 8) :=
  [0x08#8, 0x00#8, 0x80#8, 0x12#8, 0xa8#8, 0x02#8, 0x00#8, 0xb9#8]

@[expose] def bzRead_blk_7 : FnMachBlock :=
  { startOff := 72,
    insts := [
      { inst := .moveWide .W32 .MOVN (.gpr 8#5) 0x0#16 0 },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 21#5) 0x0#64) }
    ],
    term := none }

private def bzRead_blkBytes_8 : List (BitVec 8) :=
  [0x08#8, 0x00#8, 0x80#8, 0x12#8]

@[expose] def bzRead_blk_8 : FnMachBlock :=
  { startOff := 80,
    insts := [
      { inst := .moveWide .W32 .MOVN (.gpr 8#5) 0x0#16 0 }
    ],
    term := none }

private def bzRead_blkBytes_9 : List (BitVec 8) :=
  [0xf4#8, 0x03#8, 0x1f#8, 0x2a#8, 0x07#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def bzRead_blk_9 : FnMachBlock :=
  { startOff := 84,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 20#5) (.xzr) (.xzr) .LSL 0 }
    ],
    term := some { inst := .b 0x1c#64 } }

private def bzRead_blkBytes_10 : List (BitVec 8) :=
  [0x75#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def bzRead_blk_10 : FnMachBlock :=
  { startOff := 92,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 21#5) 0xc#64 } }

private def bzRead_blkBytes_11 : List (BitVec 8) :=
  [0x28#8, 0x00#8, 0x80#8, 0x12#8, 0xa8#8, 0x02#8, 0x00#8, 0xb9#8]

@[expose] def bzRead_blk_11 : FnMachBlock :=
  { startOff := 96,
    insts := [
      { inst := .moveWide .W32 .MOVN (.gpr 8#5) 0x1#16 0 },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 21#5) 0x0#64) }
    ],
    term := none }

private def bzRead_blkBytes_12 : List (BitVec 8) :=
  [0xf4#8, 0x03#8, 0x1f#8, 0x2a#8, 0x73#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def bzRead_blk_12 : FnMachBlock :=
  { startOff := 104,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 20#5) (.xzr) (.xzr) .LSL 0 }
    ],
    term := some { inst := .cbz .W64 false (.gpr 19#5) 0xc#64 } }

private def bzRead_blkBytes_13 : List (BitVec 8) :=
  [0x28#8, 0x00#8, 0x80#8, 0x12#8]

@[expose] def bzRead_blk_13 : FnMachBlock :=
  { startOff := 112,
    insts := [
      { inst := .moveWide .W32 .MOVN (.gpr 8#5) 0x1#16 0 }
    ],
    term := none }

private def bzRead_blkBytes_14 : List (BitVec 8) :=
  [0x68#8, 0xea#8, 0x13#8, 0xb9#8]

@[expose] def bzRead_blk_14 : FnMachBlock :=
  { startOff := 116,
    insts := [
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 19#5) 0x13e8#64) }
    ],
    term := none }

private def bzRead_blkBytes_15 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x14#8, 0x2a#8, 0xf4#8, 0x4f#8, 0x43#8, 0xa9#8, 0xf6#8, 0x57#8, 0x42#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x41#8, 0xa9#8, 0xfd#8, 0x7b#8, 0xc4#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def bzRead_blk_15 : FnMachBlock :=
  { startOff := 120,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 0#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .ldp .W64 false (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x30#64) },
      { inst := .ldp .W64 false (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0x20#64) },
      { inst := .ldp .W64 false (.gpr 24#5) (.gpr 23#5) (.Offset (.sp) 0x10#64) },
      { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex (.sp) 0x40#64) }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

private def bzRead_blkBytes_16 : List (BitVec 8) :=
  [0x74#8, 0x06#8, 0x00#8, 0x34#8]

@[expose] def bzRead_blk_16 : FnMachBlock :=
  { startOff := 144,
    insts := [
    ],
    term := some { inst := .cbz .W32 false (.gpr 20#5) 0xcc#64 } }

private def bzRead_blkBytes_17 : List (BitVec 8) :=
  [0x17#8, 0x73#8, 0x82#8, 0x52#8, 0x78#8, 0x22#8, 0x00#8, 0x91#8, 0x74#8, 0xba#8, 0x13#8, 0xb9#8, 0x62#8, 0xda#8, 0x09#8, 0xf9#8, 0x05#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def bzRead_blk_17 : FnMachBlock :=
  { startOff := 148,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 23#5) 0x1398#16 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 24#5) (.gpr 19#5) 8#12 false },
      { inst := .str .W32 (.gpr 20#5) (.Offset (.gpr 19#5) 0x13b8#64) },
      { inst := .str .X64 (.gpr 2#5) (.Offset (.gpr 19#5) 0x13b0#64) }
    ],
    term := some { inst := .b 0x14#64 } }

private def bzRead_blkBytes_18 : List (BitVec 8) :=
  [0x1f#8, 0x10#8, 0x00#8, 0x71#8, 0xc0#8, 0x07#8, 0x00#8, 0x54#8]

@[expose] def bzRead_blk_18 : FnMachBlock :=
  { startOff := 168,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 0#5) 4#12 false }
    ],
    term := some { inst := .bCond .EQ 0xf8#64 } }

private def bzRead_blkBytes_19 : List (BitVec 8) :=
  [0x68#8, 0xba#8, 0x53#8, 0xb9#8, 0x68#8, 0x06#8, 0x00#8, 0x34#8]

@[expose] def bzRead_blk_19 : FnMachBlock :=
  { startOff := 176,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x13b8#64) }
    ],
    term := some { inst := .cbz .W32 false (.gpr 8#5) 0xcc#64 } }

private def bzRead_blkBytes_20 : List (BitVec 8) :=
  [0x76#8, 0x02#8, 0x40#8, 0xf9#8, 0xe0#8, 0x03#8, 0x16#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x40#8, 0x05#8, 0x00#8, 0x35#8]

@[expose] def bzRead_blk_20 : FnMachBlock :=
  { startOff := 184,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 22#5) (.Offset (.gpr 19#5) 0x0#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 22#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 2 (.sym "ferror" false) 1 1 }
    ],
    term := some { inst := .cbz .W32 true (.gpr 0#5) 0xa8#64 } }

private def bzRead_blkBytes_21 : List (BitVec 8) :=
  [0x68#8, 0xa2#8, 0x53#8, 0xb9#8, 0x48#8, 0x02#8, 0x00#8, 0x35#8]

@[expose] def bzRead_blk_21 : FnMachBlock :=
  { startOff := 200,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x13a0#64) }
    ],
    term := some { inst := .cbz .W32 true (.gpr 8#5) 0x48#64 } }

private def bzRead_blkBytes_22 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x16#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x08#8, 0x1c#8, 0x00#8, 0x12#8, 0xc8#8, 0x01#8, 0x00#8, 0x37#8]

@[expose] def bzRead_blk_22 : FnMachBlock :=
  { startOff := 208,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 22#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 1 (.atom myfeofAtomId 0) 1 1 },
      { inst := .logicalImm .W32 .AND (.gpr 8#5) (.gpr 0#5) 0xff000000ff#64 }
    ],
    term := some { inst := .tbz .W32 true (.gpr 8#5) 0 0x38#64 } }

private def bzRead_blkBytes_23 : List (BitVec 8) :=
  [0x63#8, 0x02#8, 0x40#8, 0xf9#8, 0x60#8, 0x22#8, 0x00#8, 0x91#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x02#8, 0x71#8, 0x82#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x68#8, 0x02#8, 0x40#8, 0xf9#8, 0xf6#8, 0x03#8, 0x00#8, 0xaa#8, 0xe0#8, 0x03#8, 0x08#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x40#8, 0x03#8, 0x00#8, 0x35#8]

@[expose] def bzRead_blk_23 : FnMachBlock :=
  { startOff := 224,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 3#5) (.Offset (.gpr 19#5) 0x0#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 19#5) 8#12 false },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x1#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1388#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 3 (.sym "fread" false) 4 1 },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x0#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 22#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 8#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 2 (.sym "ferror" false) 1 1 }
    ],
    term := some { inst := .cbz .W32 true (.gpr 0#5) 0x68#64 } }

private def bzRead_blkBytes_24 : List (BitVec 8) :=
  [0x76#8, 0x92#8, 0x13#8, 0xb9#8, 0x76#8, 0xa2#8, 0x13#8, 0xb9#8, 0x78#8, 0xce#8, 0x09#8, 0xf9#8]

@[expose] def bzRead_blk_24 : FnMachBlock :=
  { startOff := 264,
    insts := [
      { inst := .str .W32 (.gpr 22#5) (.Offset (.gpr 19#5) 0x1390#64) },
      { inst := .str .W32 (.gpr 22#5) (.Offset (.gpr 19#5) 0x13a0#64) },
      { inst := .str .X64 (.gpr 24#5) (.Offset (.gpr 19#5) 0x1398#64) }
    ],
    term := none }

private def bzRead_blkBytes_25 : List (BitVec 8) :=
  [0x60#8, 0x02#8, 0x17#8, 0x8b#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x1f#8, 0x78#8, 0x1d#8, 0x72#8, 0x81#8, 0x03#8, 0x00#8, 0x54#8]

@[expose] def bzRead_blk_25 : FnMachBlock :=
  { startOff := 276,
    insts := [
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 19#5) (.gpr 23#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym "BZ2_bzDecompress" false) 1 1 },
      { inst := .logicalImm .W32 .ANDS (.xzr) (.gpr 0#5) 0xfffffffbfffffffb#64 }
    ],
    term := some { inst := .bCond .NE 0x70#64 } }

private def bzRead_blkBytes_26 : List (BitVec 8) :=
  [0x20#8, 0xfc#8, 0xff#8, 0x35#8]

@[expose] def bzRead_blk_26 : FnMachBlock :=
  { startOff := 292,
    insts := [
    ],
    term := some { inst := .cbz .W32 true (.gpr 0#5) 0xffffffffffffff84#64 } }

private def bzRead_blkBytes_27 : List (BitVec 8) :=
  [0x60#8, 0x02#8, 0x40#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x1f#8, 0x1c#8, 0x00#8, 0x72#8, 0xe0#8, 0xfb#8, 0xff#8, 0x54#8]

@[expose] def bzRead_blk_27 : FnMachBlock :=
  { startOff := 296,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset (.gpr 19#5) 0x0#64) },
      { inst := .bl 0x0#64, reloc := .call26 1 (.atom myfeofAtomId 0) 1 1 },
      { inst := .logicalImm .W32 .ANDS (.xzr) (.gpr 0#5) 0xff000000ff#64 }
    ],
    term := some { inst := .bCond .EQ 0xffffffffffffff7c#64 } }

private def bzRead_blkBytes_28 : List (BitVec 8) :=
  [0x68#8, 0xa2#8, 0x53#8, 0xb9#8, 0xa8#8, 0xfb#8, 0xff#8, 0x35#8]

@[expose] def bzRead_blk_28 : FnMachBlock :=
  { startOff := 312,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x13a0#64) }
    ],
    term := some { inst := .cbz .W32 true (.gpr 8#5) 0xffffffffffffff74#64 } }

private def bzRead_blkBytes_29 : List (BitVec 8) :=
  [0x68#8, 0xba#8, 0x53#8, 0xb9#8, 0xe8#8, 0x01#8, 0x00#8, 0x34#8]

@[expose] def bzRead_blk_29 : FnMachBlock :=
  { startOff := 320,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x13b8#64) }
    ],
    term := some { inst := .cbz .W32 false (.gpr 8#5) 0x3c#64 } }

private def bzRead_blkBytes_30 : List (BitVec 8) :=
  [0x75#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def bzRead_blk_30 : FnMachBlock :=
  { startOff := 328,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 21#5) 0xc#64 } }

private def bzRead_blkBytes_31 : List (BitVec 8) :=
  [0xc8#8, 0x00#8, 0x80#8, 0x12#8, 0xa8#8, 0x02#8, 0x00#8, 0xb9#8]

@[expose] def bzRead_blk_31 : FnMachBlock :=
  { startOff := 332,
    insts := [
      { inst := .moveWide .W32 .MOVN (.gpr 8#5) 0x6#16 0 },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 21#5) 0x0#64) }
    ],
    term := none }

private def bzRead_blkBytes_32 : List (BitVec 8) :=
  [0xc8#8, 0x00#8, 0x80#8, 0x12#8, 0xbf#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def bzRead_blk_32 : FnMachBlock :=
  { startOff := 340,
    insts := [
      { inst := .moveWide .W32 .MOVN (.gpr 8#5) 0x6#16 0 }
    ],
    term := some { inst := .b 0xfffffffffffffefc#64 } }

private def bzRead_blkBytes_33 : List (BitVec 8) :=
  [0x55#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def bzRead_blk_33 : FnMachBlock :=
  { startOff := 348,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 21#5) 0x8#64 } }

private def bzRead_blkBytes_34 : List (BitVec 8) :=
  [0xbf#8, 0x02#8, 0x00#8, 0xb9#8]

@[expose] def bzRead_blk_34 : FnMachBlock :=
  { startOff := 352,
    insts := [
      { inst := .str .W32 (.xzr) (.Offset (.gpr 21#5) 0x0#64) }
    ],
    term := none }

private def bzRead_blkBytes_35 : List (BitVec 8) :=
  [0xf4#8, 0x03#8, 0x1f#8, 0x2a#8, 0x08#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def bzRead_blk_35 : FnMachBlock :=
  { startOff := 356,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 20#5) (.xzr) (.xzr) .LSL 0 }
    ],
    term := some { inst := .b 0x20#64 } }

private def bzRead_blkBytes_36 : List (BitVec 8) :=
  [0x75#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def bzRead_blk_36 : FnMachBlock :=
  { startOff := 364,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 21#5) 0xc#64 } }

private def bzRead_blkBytes_37 : List (BitVec 8) :=
  [0xa8#8, 0x00#8, 0x80#8, 0x12#8, 0xa8#8, 0x02#8, 0x00#8, 0xb9#8]

@[expose] def bzRead_blk_37 : FnMachBlock :=
  { startOff := 368,
    insts := [
      { inst := .moveWide .W32 .MOVN (.gpr 8#5) 0x5#16 0 },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 21#5) 0x0#64) }
    ],
    term := none }

private def bzRead_blkBytes_38 : List (BitVec 8) :=
  [0xa8#8, 0x00#8, 0x80#8, 0x12#8, 0xb6#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def bzRead_blk_38 : FnMachBlock :=
  { startOff := 376,
    insts := [
      { inst := .moveWide .W32 .MOVN (.gpr 8#5) 0x5#16 0 }
    ],
    term := some { inst := .b 0xfffffffffffffed8#64 } }

private def bzRead_blkBytes_39 : List (BitVec 8) :=
  [0x55#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def bzRead_blk_39 : FnMachBlock :=
  { startOff := 384,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 21#5) 0x8#64 } }

private def bzRead_blkBytes_40 : List (BitVec 8) :=
  [0xbf#8, 0x02#8, 0x00#8, 0xb9#8]

@[expose] def bzRead_blk_40 : FnMachBlock :=
  { startOff := 388,
    insts := [
      { inst := .str .W32 (.xzr) (.Offset (.gpr 21#5) 0x0#64) }
    ],
    term := none }

private def bzRead_blkBytes_41 : List (BitVec 8) :=
  [0x7f#8, 0xea#8, 0x13#8, 0xb9#8, 0xbb#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def bzRead_blk_41 : FnMachBlock :=
  { startOff := 392,
    insts := [
      { inst := .str .W32 (.xzr) (.Offset (.gpr 19#5) 0x13e8#64) }
    ],
    term := some { inst := .b 0xfffffffffffffeec#64 } }

private def bzRead_blkBytes_42 : List (BitVec 8) :=
  [0x55#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def bzRead_blk_42 : FnMachBlock :=
  { startOff := 400,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 21#5) 0x8#64 } }

private def bzRead_blkBytes_43 : List (BitVec 8) :=
  [0xa0#8, 0x02#8, 0x00#8, 0xb9#8]

@[expose] def bzRead_blk_43 : FnMachBlock :=
  { startOff := 404,
    insts := [
      { inst := .str .W32 (.gpr 0#5) (.Offset (.gpr 21#5) 0x0#64) }
    ],
    term := none }

private def bzRead_blkBytes_44 : List (BitVec 8) :=
  [0xf4#8, 0x03#8, 0x1f#8, 0x2a#8, 0x60#8, 0xea#8, 0x13#8, 0xb9#8, 0xb6#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def bzRead_blk_44 : FnMachBlock :=
  { startOff := 408,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 20#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .str .W32 (.gpr 0#5) (.Offset (.gpr 19#5) 0x13e8#64) }
    ],
    term := some { inst := .b 0xfffffffffffffed8#64 } }

private def bzRead_blkBytes_45 : List (BitVec 8) :=
  [0x75#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def bzRead_blk_45 : FnMachBlock :=
  { startOff := 420,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 21#5) 0xc#64 } }

private def bzRead_blkBytes_46 : List (BitVec 8) :=
  [0x88#8, 0x00#8, 0x80#8, 0x52#8, 0xa8#8, 0x02#8, 0x00#8, 0xb9#8]

@[expose] def bzRead_blk_46 : FnMachBlock :=
  { startOff := 424,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x4#16 0 },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 21#5) 0x0#64) }
    ],
    term := none }

private def bzRead_blkBytes_47 : List (BitVec 8) :=
  [0x68#8, 0xba#8, 0x53#8, 0xb9#8, 0x89#8, 0x00#8, 0x80#8, 0x52#8, 0x69#8, 0xea#8, 0x13#8, 0xb9#8, 0x94#8, 0x02#8, 0x08#8, 0x4b#8, 0xae#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def bzRead_blk_47 : FnMachBlock :=
  { startOff := 432,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x13b8#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x4#16 0 },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 19#5) 0x13e8#64) },
      { inst := .addSubShift .W32 .SUB (.gpr 20#5) (.gpr 20#5) (.gpr 8#5) .LSL 0 }
    ],
    term := some { inst := .b 0xfffffffffffffeb8#64 } }

@[expose] def bzReadMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [(.sym "BZ2_bzDecompress" false, 1, 1), (.atom myfeofAtomId 0, 1, 1), (.sym "ferror" false, 1, 1), (.sym "fread" false, 4, 1)],
    blocks := (List.append (List.append [bzRead_blk_0, bzRead_blk_1, bzRead_blk_2, bzRead_blk_3, bzRead_blk_4, bzRead_blk_5, bzRead_blk_6, bzRead_blk_7, bzRead_blk_8, bzRead_blk_9, bzRead_blk_10, bzRead_blk_11] [bzRead_blk_12, bzRead_blk_13, bzRead_blk_14, bzRead_blk_15, bzRead_blk_16, bzRead_blk_17, bzRead_blk_18, bzRead_blk_19, bzRead_blk_20, bzRead_blk_21, bzRead_blk_22, bzRead_blk_23]) (List.append [bzRead_blk_24, bzRead_blk_25, bzRead_blk_26, bzRead_blk_27, bzRead_blk_28, bzRead_blk_29, bzRead_blk_30, bzRead_blk_31, bzRead_blk_32, bzRead_blk_33, bzRead_blk_34, bzRead_blk_35] [bzRead_blk_36, bzRead_blk_37, bzRead_blk_38, bzRead_blk_39, bzRead_blk_40, bzRead_blk_41, bzRead_blk_42, bzRead_blk_43, bzRead_blk_44, bzRead_blk_45, bzRead_blk_46, bzRead_blk_47])) }

@[expose] def bzRead_blockIns_c0 : List FnBlockInHint := [
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 2#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 21#5, .i64), (.gpr 2#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 2#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 2#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 21#5, .i64), (.gpr 2#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 8#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64)], hasFlags := false }
]

@[expose] def bzRead_blockIns_c1 : List FnBlockInHint := [
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 2#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 2#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 23#5, .i64), (.gpr 24#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 23#5, .i64), (.gpr 24#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 21#5, .i64), (.gpr 23#5, .i64), (.gpr 24#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 23#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 24#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 23#5, .i64), (.gpr 21#5, .i64), (.gpr 24#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 21#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 23#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 23#5, .i64), (.gpr 24#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 23#5, .i64), (.gpr 24#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 23#5, .i64), (.gpr 24#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 19#5, .i64)], hasFlags := false }
]

@[expose] def bzRead_blockIns_c2 : List FnBlockInHint := [
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 0#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 20#5, .i64)], hasFlags := false }
]

@[expose] def bzReadHints : FnHints :=
  { layout := {
      frameSize := 64,
      maxCalleeStack := 0,
      regions := [.slot 0 0 8, .slot 1 8 8, .slot 2 16 8, .slot 3 24 8, .slot 4 32 8, .slot 5 40 8, .slot 6 48 8, .slot 7 56 8] },
    blockIns := (List.append bzRead_blockIns_c0 (List.append bzRead_blockIns_c1 bzRead_blockIns_c2)),
    retRegs := [(.gpr 0#5, .i64)] }

-- Block 0 (%0=x0, %1=x1, %2=x2, %3=x3)
@[expose] def bzRead_ir_0 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %4
      .pure .or64 [0, 4],  -- %5
      .pure (.const32 0x0#32) [],  -- %6
      .pure .trunc64to32 [3],  -- %7
      .pure .or32 [1, 0],  -- %8
      .pure (.const64 0x0#64) [],  -- %9
      .pure .or64 [0, 8],  -- %10
      .pure .zext32to64 [2],  -- %11
      .pure .zext32to64 [3]  -- %12
    ],
    term := .condBr (.eqZero64 12) 2 [2, 7, 10, 1] 1 [7, 2, 10, 0] }

-- Block 1 (%0=x21, %1=x19, %2=x2, %3=x20)
@[expose] def bzRead_ir_1 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %4
      .store .W32 4 0  -- effect
    ],
    term := .jump 2 [3, 4, 2, 1] }

-- Block 2 (%0=x19, %1=x21, %2=x2, %3=x20)
@[expose] def bzRead_ir_2 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 3) 10 [2, 3] 3 [3, 1, 2, 0] }

-- Block 3 (%0=x19, %1=x2, %2=x21, %3=x20)
@[expose] def bzRead_ir_3 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x13e8#64) [],  -- %4
      .pure .add64 [4, 0],  -- %5
      .pure (.const32 0x0#32) [],  -- %6
      .store .W32 1 0  -- effect
    ],
    term := .condBr (.eqZero64 5) 10 [4, 6] 4 [3, 4, 6, 5] }

-- Block 4 (%0=x20, %1=x21, %2=x19, %3=x2)
@[expose] def bzRead_ir_4 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.bitOne64 3 31) 10 [2, 1] 5 [1, 3, 2, 0] }

-- Block 5 (%0=x19, %1=x20, %2=x21, %3=x2)
@[expose] def bzRead_ir_5 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x1394#32) [],  -- %4
      .pure .zext32to64 [0],  -- %5
      .pure .add64 [5, 0],  -- %6
      .load .B8 false false 0  -- %7
    ],
    term := .condBr (.eqZero32 0) 16 [6, 5, 7, 4] 6 [5, 7] }

-- Block 6 (%0=x21, %1=x19)
@[expose] def bzRead_ir_6 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 1) 8 [0] 7 [1, 0] }

-- Block 7 (%0=x21, %1=x19)
@[expose] def bzRead_ir_7 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const32 0xffffffff#32) [],  -- %2
      .store .W32 2 0  -- effect
    ],
    term := .jump 8 [1] }

-- Block 8 (%0=x19)
@[expose] def bzRead_ir_8 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const32 0xffffffff#32) [],  -- %1
      .pure .zext32to64 [0]  -- %2
    ],
    term := .jump 9 [2, 0] }

-- Block 9 (%0=x19, %1=x8)
@[expose] def bzRead_ir_9 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %2
      .pure (.const32 0x0#32) [],  -- %3
      .pure .or32 [1, 0],  -- %4
      .pure .zext32to64 [0]  -- %5
    ],
    term := .jump 14 [5, 4, 0] }

-- Block 10 (%0=x21, %1=x19)
@[expose] def bzRead_ir_10 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 1) 12 [0] 11 [1, 0] }

-- Block 11 (%0=x21, %1=x19)
@[expose] def bzRead_ir_11 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const32 0xfffffffe#32) [],  -- %2
      .store .W32 2 0  -- effect
    ],
    term := .jump 12 [1] }

-- Block 12 (%0=x19)
@[expose] def bzRead_ir_12 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %1
      .pure (.const32 0x0#32) [],  -- %2
      .pure .or32 [1, 0],  -- %3
      .pure .zext32to64 [0],  -- %4
      .pure .zext32to64 [1]  -- %5
    ],
    term := .condBr (.eqZero64 5) 15 [1] 13 [5, 0] }

-- Block 13 (%0=x19, %1=x20)
@[expose] def bzRead_ir_13 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const32 0xfffffffe#32) [],  -- %2
      .pure .zext32to64 [0]  -- %3
    ],
    term := .jump 14 [3, 0, 2] }

-- Block 14 (%0=x19, %1=x8, %2=x20)
@[expose] def bzRead_ir_14 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0x13e8#64) [],  -- %3
      .pure .add64 [3, 0],  -- %4
      .pure .trunc64to32 [3],  -- %5
      .store .W32 1 0  -- effect
    ],
    term := .jump 15 [3] }

-- Block 15 (%0=x20)
@[expose] def bzRead_ir_15 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %1
      .pure .trunc64to32 [1],  -- %2
      .pure .or32 [1, 0],  -- %3
      .pure .zext32to64 [0]  -- %4
    ],
    term := .ret [0] }

-- Block 16 (%0=x20, %1=x21, %2=x19, %3=x2)
@[expose] def bzRead_ir_16 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [3]  -- %4
    ],
    term := .condBr (.eqZero32 0) 33 [3, 2] 17 [2, 4, 1, 3] }

-- Block 17 (%0=x19, %1=x20, %2=x2, %3=x21)
@[expose] def bzRead_ir_17 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x1398#32) [],  -- %4
      .pure (.const64 0x8#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .pure (.const64 0x13b8#64) [],  -- %7
      .pure .add64 [7, 0],  -- %8
      .pure .trunc64to32 [7],  -- %9
      .store .W32 1 0,  -- effect
      .pure (.const64 0x13b0#64) [],  -- %10
      .pure .add64 [10, 0],  -- %11
      .store .X64 0 9,  -- effect
      .pure .zext32to64 [7]  -- %12
    ],
    term := .jump 20 [12, 9, 0, 6, 11] }

-- Block 18 (%0=x0, %1=x21, %2=x19, %3=x20, %4=x23, %5=x24)
@[expose] def bzRead_ir_18 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [5],  -- %6
      .pure (.const32 0x4#32) [],  -- %7
      .pure .sub32 [1, 0],  -- %8
      .pure .subFlags32 [2, 1]  -- %9
    ],
    term := .condBr (.flags .EQ 0) 45 [8, 7, 6] 19 [7, 8, 6, 5, 4] }

-- Block 19 (%0=x19, %1=x21, %2=x20, %3=x23, %4=x24)
@[expose] def bzRead_ir_19 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x13b8#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .load .W32 false false 0  -- %7
    ],
    term := .condBr (.eqZero32 0) 39 [6, 7, 5] 20 [7, 6, 4, 3, 5] }

-- Block 20 (%0=x19, %1=x21, %2=x23, %3=x24, %4=x20)
@[expose] def bzRead_ir_20 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .X64 false true 4,  -- %5
      .pure (.const64 0x0#64) [],  -- %6
      .pure .or64 [0, 1],  -- %7
      .call 2 [0] 1,  -- %8
      .pure .trunc64to32 [0]  -- %9
    ],
    term := .condBr (.neZero32 0) 36 [8, 9] 21 [9, 7, 4, 8, 6, 5] }

-- Block 21 (%0=x19, %1=x23, %2=x22, %3=x21, %4=x24, %5=x20)
@[expose] def bzRead_ir_21 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x13a0#64) [],  -- %6
      .pure .add64 [6, 0],  -- %7
      .load .W32 false false 0  -- %8
    ],
    term := .condBr (.neZero32 0) 25 [8, 7, 5, 3, 4] 22 [6, 8, 7, 5, 4, 3] }

-- Block 22 (%0=x22, %1=x19, %2=x23, %3=x21, %4=x24, %5=x20)
@[expose] def bzRead_ir_22 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %6
      .pure .or64 [0, 6],  -- %7
      .call 1 [0] 1,  -- %8
      .pure .trunc64to32 [0],  -- %9
      .pure (.const32 0xff#32) [],  -- %10
      .pure .and32 [1, 0],  -- %11
      .pure .zext32to64 [0]  -- %12
    ],
    term := .condBr (.bitOne64 0 0) 25 [11, 10, 9, 7, 8] 23 [11, 9, 8, 10, 7] }

-- Block 23 (%0=x19, %1=x21, %2=x24, %3=x23, %4=x20)
@[expose] def bzRead_ir_23 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .X64 false true 4,  -- %5
      .pure (.const64 0x8#64) [],  -- %6
      .pure .add64 [6, 0],  -- %7
      .pure (.const32 0x1#32) [],  -- %8
      .pure (.const32 0x1388#32) [],  -- %9
      .pure .zext32to64 [1],  -- %10
      .pure .zext32to64 [1],  -- %11
      .call 3 [4, 1, 0, 6] 1,  -- %12
      .load .X64 false true 12,  -- %13
      .pure (.const64 0x0#64) [],  -- %14
      .pure .or64 [0, 2],  -- %15
      .pure (.const64 0x0#64) [],  -- %16
      .pure .or64 [0, 3],  -- %17
      .call 2 [0] 1,  -- %18
      .pure .trunc64to32 [0]  -- %19
    ],
    term := .condBr (.neZero32 0) 36 [18, 19] 24 [19, 4, 17, 16, 18, 15] }

-- Block 24 (%0=x19, %1=x22, %2=x24, %3=x23, %4=x21, %5=x20)
@[expose] def bzRead_ir_24 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x1390#64) [],  -- %6
      .pure .add64 [6, 0],  -- %7
      .pure .trunc64to32 [6],  -- %8
      .store .W32 1 0,  -- effect
      .pure (.const64 0x13a0#64) [],  -- %9
      .pure .add64 [9, 0],  -- %10
      .pure .trunc64to32 [9],  -- %11
      .store .W32 1 0,  -- effect
      .pure (.const64 0x1398#64) [],  -- %12
      .pure .add64 [12, 0],  -- %13
      .store .X64 0 11  -- effect
    ],
    term := .jump 25 [13, 10, 9, 8, 11] }

-- Block 25 (%0=x19, %1=x23, %2=x21, %3=x20, %4=x24)
@[expose] def bzRead_ir_25 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .add64 [4, 3],  -- %5
      .call 0 [0] 1,  -- %6
      .pure .trunc64to32 [0],  -- %7
      .pure (.const32 0xfffffffb#32) [],  -- %8
      .pure .and32 [1, 0],  -- %9
      .pure .andFlags32 [2, 1]  -- %10
    ],
    term := .condBr (.flags .NE 0) 42 [8, 10, 4] 26 [4, 10, 8, 7, 9, 6] }

-- Block 26 (%0=x0, %1=x19, %2=x21, %3=x20, %4=x23, %5=x24)
@[expose] def bzRead_ir_26 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [5]  -- %6
    ],
    term := .condBr (.neZero32 0) 18 [6, 4, 5, 3, 2, 1] 27 [5, 4, 3, 2, 1] }

-- Block 27 (%0=x19, %1=x21, %2=x20, %3=x23, %4=x24)
@[expose] def bzRead_ir_27 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .X64 false true 4,  -- %5
      .call 1 [0] 1,  -- %6
      .pure .trunc64to32 [0],  -- %7
      .pure (.const32 0xff#32) [],  -- %8
      .pure .and32 [1, 0],  -- %9
      .pure .andFlags32 [2, 1]  -- %10
    ],
    term := .condBr (.flags .EQ 0) 19 [10, 9, 8, 7, 6] 28 [10, 9, 8, 7, 6] }

-- Block 28 (%0=x19, %1=x21, %2=x20, %3=x23, %4=x24)
@[expose] def bzRead_ir_28 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x13a0#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .load .W32 false false 0  -- %7
    ],
    term := .condBr (.neZero32 0) 19 [7, 6, 5, 4, 3] 29 [7, 6, 5] }

-- Block 29 (%0=x19, %1=x21, %2=x20)
@[expose] def bzRead_ir_29 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0x13b8#64) [],  -- %3
      .pure .add64 [3, 0],  -- %4
      .load .W32 false false 0  -- %5
    ],
    term := .condBr (.eqZero32 0) 39 [4, 5, 3] 30 [4, 5] }

-- Block 30 (%0=x21, %1=x19)
@[expose] def bzRead_ir_30 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 1) 32 [0] 31 [1, 0] }

-- Block 31 (%0=x21, %1=x19)
@[expose] def bzRead_ir_31 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const32 0xfffffff9#32) [],  -- %2
      .store .W32 2 0  -- effect
    ],
    term := .jump 32 [1] }

-- Block 32 (%0=x19)
@[expose] def bzRead_ir_32 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const32 0xfffffff9#32) [],  -- %1
      .pure .zext32to64 [0]  -- %2
    ],
    term := .jump 9 [2, 0] }

-- Block 33 (%0=x21, %1=x19)
@[expose] def bzRead_ir_33 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 1) 35 [0] 34 [1, 0] }

-- Block 34 (%0=x21, %1=x19)
@[expose] def bzRead_ir_34 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %2
      .store .W32 2 0  -- effect
    ],
    term := .jump 35 [1] }

-- Block 35 (%0=x19)
@[expose] def bzRead_ir_35 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %1
      .pure (.const32 0x0#32) [],  -- %2
      .pure .or32 [1, 0],  -- %3
      .pure .zext32to64 [0]  -- %4
    ],
    term := .jump 41 [4, 0] }

-- Block 36 (%0=x21, %1=x19)
@[expose] def bzRead_ir_36 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 1) 38 [0] 37 [1, 0] }

-- Block 37 (%0=x21, %1=x19)
@[expose] def bzRead_ir_37 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const32 0xfffffffa#32) [],  -- %2
      .store .W32 2 0  -- effect
    ],
    term := .jump 38 [1] }

-- Block 38 (%0=x19)
@[expose] def bzRead_ir_38 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const32 0xfffffffa#32) [],  -- %1
      .pure .zext32to64 [0]  -- %2
    ],
    term := .jump 9 [2, 0] }

-- Block 39 (%0=x21, %1=x19, %2=x20)
@[expose] def bzRead_ir_39 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 2) 41 [1, 0] 40 [2, 1, 0] }

-- Block 40 (%0=x21, %1=x19, %2=x20)
@[expose] def bzRead_ir_40 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %3
      .store .W32 3 0  -- effect
    ],
    term := .jump 41 [2, 1] }

-- Block 41 (%0=x19, %1=x20)
@[expose] def bzRead_ir_41 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x13e8#64) [],  -- %2
      .pure .add64 [2, 0],  -- %3
      .pure (.const32 0x0#32) [],  -- %4
      .store .W32 1 0  -- effect
    ],
    term := .jump 15 [3] }

-- Block 42 (%0=x21, %1=x19, %2=x0)
@[expose] def bzRead_ir_42 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 2) 44 [1, 0] 43 [2, 0, 1] }

-- Block 43 (%0=x21, %1=x0, %2=x19)
@[expose] def bzRead_ir_43 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [1],  -- %3
      .store .W32 3 0  -- effect
    ],
    term := .jump 44 [1, 2] }

-- Block 44 (%0=x19, %1=x0)
@[expose] def bzRead_ir_44 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %2
      .pure (.const32 0x0#32) [],  -- %3
      .pure .or32 [1, 0],  -- %4
      .pure (.const64 0x13e8#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .pure .trunc64to32 [5],  -- %7
      .store .W32 1 0,  -- effect
      .pure .zext32to64 [3]  -- %8
    ],
    term := .jump 15 [0] }

-- Block 45 (%0=x21, %1=x19, %2=x20)
@[expose] def bzRead_ir_45 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 2) 47 [1, 0] 46 [2, 1, 0] }

-- Block 46 (%0=x21, %1=x19, %2=x20)
@[expose] def bzRead_ir_46 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const32 0x4#32) [],  -- %3
      .store .W32 3 0  -- effect
    ],
    term := .jump 47 [2, 1] }

-- Block 47 (%0=x19, %1=x20)
@[expose] def bzRead_ir_47 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x13b8#64) [],  -- %2
      .pure .add64 [2, 0],  -- %3
      .load .W32 false false 0,  -- %4
      .pure (.const32 0x4#32) [],  -- %5
      .pure (.const64 0x13e8#64) [],  -- %6
      .pure .add64 [6, 0],  -- %7
      .store .W32 0 2,  -- effect
      .pure .trunc64to32 [6],  -- %8
      .pure .sub32 [0, 4],  -- %9
      .pure .zext32to64 [0]  -- %10
    ],
    term := .jump 15 [0] }

@[expose] def bzReadIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64, .i64, .i64, .i64],
    retTys := [.i64],
    allocas := [],
    blocks := (List.append (List.append [bzRead_ir_0, bzRead_ir_1, bzRead_ir_2, bzRead_ir_3, bzRead_ir_4, bzRead_ir_5, bzRead_ir_6, bzRead_ir_7, bzRead_ir_8, bzRead_ir_9, bzRead_ir_10, bzRead_ir_11] [bzRead_ir_12, bzRead_ir_13, bzRead_ir_14, bzRead_ir_15, bzRead_ir_16, bzRead_ir_17, bzRead_ir_18, bzRead_ir_19, bzRead_ir_20, bzRead_ir_21, bzRead_ir_22, bzRead_ir_23]) (List.append [bzRead_ir_24, bzRead_ir_25, bzRead_ir_26, bzRead_ir_27, bzRead_ir_28, bzRead_ir_29, bzRead_ir_30, bzRead_ir_31, bzRead_ir_32, bzRead_ir_33, bzRead_ir_34, bzRead_ir_35] [bzRead_ir_36, bzRead_ir_37, bzRead_ir_38, bzRead_ir_39, bzRead_ir_40, bzRead_ir_41, bzRead_ir_42, bzRead_ir_43, bzRead_ir_44, bzRead_ir_45, bzRead_ir_46, bzRead_ir_47])) }

private def bzReadBlockOffs : List Nat := (List.append (List.append [0, 36, 40, 44, 52, 56, 68, 72, 80, 84, 92, 96] [104, 112, 116, 120, 144, 148, 168, 176, 184, 200, 208, 224]) (List.append [264, 276, 292, 296, 312, 320, 328, 332, 340, 348, 352, 356] [364, 368, 376, 384, 388, 392, 400, 404, 408, 420, 424, 432]))

private def bzReadChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  (List.append (List.append [([], bzRead_blkBytes_0), ([], bzRead_blkBytes_1), ([], bzRead_blkBytes_2), ([], bzRead_blkBytes_3), ([], bzRead_blkBytes_4), ([], bzRead_blkBytes_5), ([], bzRead_blkBytes_6), ([], bzRead_blkBytes_7), ([], bzRead_blkBytes_8), ([], bzRead_blkBytes_9), ([], bzRead_blkBytes_10), ([], bzRead_blkBytes_11)] [([], bzRead_blkBytes_12), ([], bzRead_blkBytes_13), ([], bzRead_blkBytes_14), ([], bzRead_blkBytes_15), ([], bzRead_blkBytes_16), ([], bzRead_blkBytes_17), ([], bzRead_blkBytes_18), ([], bzRead_blkBytes_19), ([], bzRead_blkBytes_20), ([], bzRead_blkBytes_21), ([], bzRead_blkBytes_22), ([], bzRead_blkBytes_23)]) (List.append [([], bzRead_blkBytes_24), ([], bzRead_blkBytes_25), ([], bzRead_blkBytes_26), ([], bzRead_blkBytes_27), ([], bzRead_blkBytes_28), ([], bzRead_blkBytes_29), ([], bzRead_blkBytes_30), ([], bzRead_blkBytes_31), ([], bzRead_blkBytes_32), ([], bzRead_blkBytes_33), ([], bzRead_blkBytes_34), ([], bzRead_blkBytes_35)] [([], bzRead_blkBytes_36), ([], bzRead_blkBytes_37), ([], bzRead_blkBytes_38), ([], bzRead_blkBytes_39), ([], bzRead_blkBytes_40), ([], bzRead_blkBytes_41), ([], bzRead_blkBytes_42), ([], bzRead_blkBytes_43), ([], bzRead_blkBytes_44), ([], bzRead_blkBytes_45), ([], bzRead_blkBytes_46), ([], bzRead_blkBytes_47)]))

private def bzReadTail : List (BitVec 8) := []

private theorem bzRead_meta_ok :
    checkFnCertMeta bZ2_bzReadAtom bzReadMachCFG bzReadHints bzReadIR bzReadChunks bzReadTail bzReadBlockOffs = true := by
  decide +kernel

private theorem bzRead_blk0_mach :
    checkFnMachBlockBytes bZ2_bzReadAtom.relocs bzRead_blkBytes_0 bzRead_blk_0 = true := by
  decide +kernel
private theorem bzRead_blk0_lift :
    (liftFnBlockFast bzReadBlockOffs bzReadHints 0 bzRead_blk_0 == some bzRead_ir_0) = true := by
  decide +kernel
private theorem bzRead_blk1_mach :
    checkFnMachBlockBytes bZ2_bzReadAtom.relocs bzRead_blkBytes_1 bzRead_blk_1 = true := by
  decide +kernel
private theorem bzRead_blk1_lift :
    (liftFnBlockFast bzReadBlockOffs bzReadHints 1 bzRead_blk_1 == some bzRead_ir_1) = true := by
  decide +kernel
private theorem bzRead_blk2_mach :
    checkFnMachBlockBytes bZ2_bzReadAtom.relocs bzRead_blkBytes_2 bzRead_blk_2 = true := by
  decide +kernel
private theorem bzRead_blk2_lift :
    (liftFnBlockFast bzReadBlockOffs bzReadHints 2 bzRead_blk_2 == some bzRead_ir_2) = true := by
  decide +kernel
private theorem bzRead_blk3_mach :
    checkFnMachBlockBytes bZ2_bzReadAtom.relocs bzRead_blkBytes_3 bzRead_blk_3 = true := by
  decide +kernel
private theorem bzRead_blk3_lift :
    (liftFnBlockFast bzReadBlockOffs bzReadHints 3 bzRead_blk_3 == some bzRead_ir_3) = true := by
  decide +kernel
private theorem bzRead_blk4_mach :
    checkFnMachBlockBytes bZ2_bzReadAtom.relocs bzRead_blkBytes_4 bzRead_blk_4 = true := by
  decide +kernel
private theorem bzRead_blk4_lift :
    (liftFnBlockFast bzReadBlockOffs bzReadHints 4 bzRead_blk_4 == some bzRead_ir_4) = true := by
  decide +kernel
private theorem bzRead_blk5_mach :
    checkFnMachBlockBytes bZ2_bzReadAtom.relocs bzRead_blkBytes_5 bzRead_blk_5 = true := by
  decide +kernel
private theorem bzRead_blk5_lift :
    (liftFnBlockFast bzReadBlockOffs bzReadHints 5 bzRead_blk_5 == some bzRead_ir_5) = true := by
  decide +kernel
private theorem bzRead_blk6_mach :
    checkFnMachBlockBytes bZ2_bzReadAtom.relocs bzRead_blkBytes_6 bzRead_blk_6 = true := by
  decide +kernel
private theorem bzRead_blk6_lift :
    (liftFnBlockFast bzReadBlockOffs bzReadHints 6 bzRead_blk_6 == some bzRead_ir_6) = true := by
  decide +kernel
private theorem bzRead_blk7_mach :
    checkFnMachBlockBytes bZ2_bzReadAtom.relocs bzRead_blkBytes_7 bzRead_blk_7 = true := by
  decide +kernel
private theorem bzRead_blk7_lift :
    (liftFnBlockFast bzReadBlockOffs bzReadHints 7 bzRead_blk_7 == some bzRead_ir_7) = true := by
  decide +kernel
private theorem bzRead_blk8_mach :
    checkFnMachBlockBytes bZ2_bzReadAtom.relocs bzRead_blkBytes_8 bzRead_blk_8 = true := by
  decide +kernel
private theorem bzRead_blk8_lift :
    (liftFnBlockFast bzReadBlockOffs bzReadHints 8 bzRead_blk_8 == some bzRead_ir_8) = true := by
  decide +kernel
private theorem bzRead_blk9_mach :
    checkFnMachBlockBytes bZ2_bzReadAtom.relocs bzRead_blkBytes_9 bzRead_blk_9 = true := by
  decide +kernel
private theorem bzRead_blk9_lift :
    (liftFnBlockFast bzReadBlockOffs bzReadHints 9 bzRead_blk_9 == some bzRead_ir_9) = true := by
  decide +kernel
private theorem bzRead_blk10_mach :
    checkFnMachBlockBytes bZ2_bzReadAtom.relocs bzRead_blkBytes_10 bzRead_blk_10 = true := by
  decide +kernel
private theorem bzRead_blk10_lift :
    (liftFnBlockFast bzReadBlockOffs bzReadHints 10 bzRead_blk_10 == some bzRead_ir_10) = true := by
  decide +kernel
private theorem bzRead_blk11_mach :
    checkFnMachBlockBytes bZ2_bzReadAtom.relocs bzRead_blkBytes_11 bzRead_blk_11 = true := by
  decide +kernel
private theorem bzRead_blk11_lift :
    (liftFnBlockFast bzReadBlockOffs bzReadHints 11 bzRead_blk_11 == some bzRead_ir_11) = true := by
  decide +kernel
private theorem bzRead_blk12_mach :
    checkFnMachBlockBytes bZ2_bzReadAtom.relocs bzRead_blkBytes_12 bzRead_blk_12 = true := by
  decide +kernel
private theorem bzRead_blk12_lift :
    (liftFnBlockFast bzReadBlockOffs bzReadHints 12 bzRead_blk_12 == some bzRead_ir_12) = true := by
  decide +kernel
private theorem bzRead_blk13_mach :
    checkFnMachBlockBytes bZ2_bzReadAtom.relocs bzRead_blkBytes_13 bzRead_blk_13 = true := by
  decide +kernel
private theorem bzRead_blk13_lift :
    (liftFnBlockFast bzReadBlockOffs bzReadHints 13 bzRead_blk_13 == some bzRead_ir_13) = true := by
  decide +kernel
private theorem bzRead_blk14_mach :
    checkFnMachBlockBytes bZ2_bzReadAtom.relocs bzRead_blkBytes_14 bzRead_blk_14 = true := by
  decide +kernel
private theorem bzRead_blk14_lift :
    (liftFnBlockFast bzReadBlockOffs bzReadHints 14 bzRead_blk_14 == some bzRead_ir_14) = true := by
  decide +kernel
private theorem bzRead_blk15_mach :
    checkFnMachBlockBytes bZ2_bzReadAtom.relocs bzRead_blkBytes_15 bzRead_blk_15 = true := by
  decide +kernel
private theorem bzRead_blk15_lift :
    (liftFnBlockFast bzReadBlockOffs bzReadHints 15 bzRead_blk_15 == some bzRead_ir_15) = true := by
  decide +kernel
private theorem bzRead_blk16_mach :
    checkFnMachBlockBytes bZ2_bzReadAtom.relocs bzRead_blkBytes_16 bzRead_blk_16 = true := by
  decide +kernel
private theorem bzRead_blk16_lift :
    (liftFnBlockFast bzReadBlockOffs bzReadHints 16 bzRead_blk_16 == some bzRead_ir_16) = true := by
  decide +kernel
private theorem bzRead_blk17_mach :
    checkFnMachBlockBytes bZ2_bzReadAtom.relocs bzRead_blkBytes_17 bzRead_blk_17 = true := by
  decide +kernel
private theorem bzRead_blk17_lift :
    (liftFnBlockFast bzReadBlockOffs bzReadHints 17 bzRead_blk_17 == some bzRead_ir_17) = true := by
  decide +kernel
private theorem bzRead_blk18_mach :
    checkFnMachBlockBytes bZ2_bzReadAtom.relocs bzRead_blkBytes_18 bzRead_blk_18 = true := by
  decide +kernel
private theorem bzRead_blk18_lift :
    (liftFnBlockFast bzReadBlockOffs bzReadHints 18 bzRead_blk_18 == some bzRead_ir_18) = true := by
  decide +kernel
private theorem bzRead_blk19_mach :
    checkFnMachBlockBytes bZ2_bzReadAtom.relocs bzRead_blkBytes_19 bzRead_blk_19 = true := by
  decide +kernel
private theorem bzRead_blk19_lift :
    (liftFnBlockFast bzReadBlockOffs bzReadHints 19 bzRead_blk_19 == some bzRead_ir_19) = true := by
  decide +kernel
private theorem bzRead_blk20_mach :
    checkFnMachBlockBytes bZ2_bzReadAtom.relocs bzRead_blkBytes_20 bzRead_blk_20 = true := by
  decide +kernel
private theorem bzRead_blk20_lift :
    (liftFnBlockFast bzReadBlockOffs bzReadHints 20 bzRead_blk_20 == some bzRead_ir_20) = true := by
  decide +kernel
private theorem bzRead_blk21_mach :
    checkFnMachBlockBytes bZ2_bzReadAtom.relocs bzRead_blkBytes_21 bzRead_blk_21 = true := by
  decide +kernel
private theorem bzRead_blk21_lift :
    (liftFnBlockFast bzReadBlockOffs bzReadHints 21 bzRead_blk_21 == some bzRead_ir_21) = true := by
  decide +kernel
private theorem bzRead_blk22_mach :
    checkFnMachBlockBytes bZ2_bzReadAtom.relocs bzRead_blkBytes_22 bzRead_blk_22 = true := by
  decide +kernel
private theorem bzRead_blk22_lift :
    (liftFnBlockFast bzReadBlockOffs bzReadHints 22 bzRead_blk_22 == some bzRead_ir_22) = true := by
  decide +kernel
private theorem bzRead_blk23_mach :
    checkFnMachBlockBytes bZ2_bzReadAtom.relocs bzRead_blkBytes_23 bzRead_blk_23 = true := by
  decide +kernel
private theorem bzRead_blk23_lift :
    (liftFnBlockFast bzReadBlockOffs bzReadHints 23 bzRead_blk_23 == some bzRead_ir_23) = true := by
  decide +kernel
private theorem bzRead_blk24_mach :
    checkFnMachBlockBytes bZ2_bzReadAtom.relocs bzRead_blkBytes_24 bzRead_blk_24 = true := by
  decide +kernel
private theorem bzRead_blk24_lift :
    (liftFnBlockFast bzReadBlockOffs bzReadHints 24 bzRead_blk_24 == some bzRead_ir_24) = true := by
  decide +kernel
private theorem bzRead_blk25_mach :
    checkFnMachBlockBytes bZ2_bzReadAtom.relocs bzRead_blkBytes_25 bzRead_blk_25 = true := by
  decide +kernel
private theorem bzRead_blk25_lift :
    (liftFnBlockFast bzReadBlockOffs bzReadHints 25 bzRead_blk_25 == some bzRead_ir_25) = true := by
  decide +kernel
private theorem bzRead_blk26_mach :
    checkFnMachBlockBytes bZ2_bzReadAtom.relocs bzRead_blkBytes_26 bzRead_blk_26 = true := by
  decide +kernel
private theorem bzRead_blk26_lift :
    (liftFnBlockFast bzReadBlockOffs bzReadHints 26 bzRead_blk_26 == some bzRead_ir_26) = true := by
  decide +kernel
private theorem bzRead_blk27_mach :
    checkFnMachBlockBytes bZ2_bzReadAtom.relocs bzRead_blkBytes_27 bzRead_blk_27 = true := by
  decide +kernel
private theorem bzRead_blk27_lift :
    (liftFnBlockFast bzReadBlockOffs bzReadHints 27 bzRead_blk_27 == some bzRead_ir_27) = true := by
  decide +kernel
private theorem bzRead_blk28_mach :
    checkFnMachBlockBytes bZ2_bzReadAtom.relocs bzRead_blkBytes_28 bzRead_blk_28 = true := by
  decide +kernel
private theorem bzRead_blk28_lift :
    (liftFnBlockFast bzReadBlockOffs bzReadHints 28 bzRead_blk_28 == some bzRead_ir_28) = true := by
  decide +kernel
private theorem bzRead_blk29_mach :
    checkFnMachBlockBytes bZ2_bzReadAtom.relocs bzRead_blkBytes_29 bzRead_blk_29 = true := by
  decide +kernel
private theorem bzRead_blk29_lift :
    (liftFnBlockFast bzReadBlockOffs bzReadHints 29 bzRead_blk_29 == some bzRead_ir_29) = true := by
  decide +kernel
private theorem bzRead_blk30_mach :
    checkFnMachBlockBytes bZ2_bzReadAtom.relocs bzRead_blkBytes_30 bzRead_blk_30 = true := by
  decide +kernel
private theorem bzRead_blk30_lift :
    (liftFnBlockFast bzReadBlockOffs bzReadHints 30 bzRead_blk_30 == some bzRead_ir_30) = true := by
  decide +kernel
private theorem bzRead_blk31_mach :
    checkFnMachBlockBytes bZ2_bzReadAtom.relocs bzRead_blkBytes_31 bzRead_blk_31 = true := by
  decide +kernel
private theorem bzRead_blk31_lift :
    (liftFnBlockFast bzReadBlockOffs bzReadHints 31 bzRead_blk_31 == some bzRead_ir_31) = true := by
  decide +kernel
private theorem bzRead_blk32_mach :
    checkFnMachBlockBytes bZ2_bzReadAtom.relocs bzRead_blkBytes_32 bzRead_blk_32 = true := by
  decide +kernel
private theorem bzRead_blk32_lift :
    (liftFnBlockFast bzReadBlockOffs bzReadHints 32 bzRead_blk_32 == some bzRead_ir_32) = true := by
  decide +kernel
private theorem bzRead_blk33_mach :
    checkFnMachBlockBytes bZ2_bzReadAtom.relocs bzRead_blkBytes_33 bzRead_blk_33 = true := by
  decide +kernel
private theorem bzRead_blk33_lift :
    (liftFnBlockFast bzReadBlockOffs bzReadHints 33 bzRead_blk_33 == some bzRead_ir_33) = true := by
  decide +kernel
private theorem bzRead_blk34_mach :
    checkFnMachBlockBytes bZ2_bzReadAtom.relocs bzRead_blkBytes_34 bzRead_blk_34 = true := by
  decide +kernel
private theorem bzRead_blk34_lift :
    (liftFnBlockFast bzReadBlockOffs bzReadHints 34 bzRead_blk_34 == some bzRead_ir_34) = true := by
  decide +kernel
private theorem bzRead_blk35_mach :
    checkFnMachBlockBytes bZ2_bzReadAtom.relocs bzRead_blkBytes_35 bzRead_blk_35 = true := by
  decide +kernel
private theorem bzRead_blk35_lift :
    (liftFnBlockFast bzReadBlockOffs bzReadHints 35 bzRead_blk_35 == some bzRead_ir_35) = true := by
  decide +kernel
private theorem bzRead_blk36_mach :
    checkFnMachBlockBytes bZ2_bzReadAtom.relocs bzRead_blkBytes_36 bzRead_blk_36 = true := by
  decide +kernel
private theorem bzRead_blk36_lift :
    (liftFnBlockFast bzReadBlockOffs bzReadHints 36 bzRead_blk_36 == some bzRead_ir_36) = true := by
  decide +kernel
private theorem bzRead_blk37_mach :
    checkFnMachBlockBytes bZ2_bzReadAtom.relocs bzRead_blkBytes_37 bzRead_blk_37 = true := by
  decide +kernel
private theorem bzRead_blk37_lift :
    (liftFnBlockFast bzReadBlockOffs bzReadHints 37 bzRead_blk_37 == some bzRead_ir_37) = true := by
  decide +kernel
private theorem bzRead_blk38_mach :
    checkFnMachBlockBytes bZ2_bzReadAtom.relocs bzRead_blkBytes_38 bzRead_blk_38 = true := by
  decide +kernel
private theorem bzRead_blk38_lift :
    (liftFnBlockFast bzReadBlockOffs bzReadHints 38 bzRead_blk_38 == some bzRead_ir_38) = true := by
  decide +kernel
private theorem bzRead_blk39_mach :
    checkFnMachBlockBytes bZ2_bzReadAtom.relocs bzRead_blkBytes_39 bzRead_blk_39 = true := by
  decide +kernel
private theorem bzRead_blk39_lift :
    (liftFnBlockFast bzReadBlockOffs bzReadHints 39 bzRead_blk_39 == some bzRead_ir_39) = true := by
  decide +kernel
private theorem bzRead_blk40_mach :
    checkFnMachBlockBytes bZ2_bzReadAtom.relocs bzRead_blkBytes_40 bzRead_blk_40 = true := by
  decide +kernel
private theorem bzRead_blk40_lift :
    (liftFnBlockFast bzReadBlockOffs bzReadHints 40 bzRead_blk_40 == some bzRead_ir_40) = true := by
  decide +kernel
private theorem bzRead_blk41_mach :
    checkFnMachBlockBytes bZ2_bzReadAtom.relocs bzRead_blkBytes_41 bzRead_blk_41 = true := by
  decide +kernel
private theorem bzRead_blk41_lift :
    (liftFnBlockFast bzReadBlockOffs bzReadHints 41 bzRead_blk_41 == some bzRead_ir_41) = true := by
  decide +kernel
private theorem bzRead_blk42_mach :
    checkFnMachBlockBytes bZ2_bzReadAtom.relocs bzRead_blkBytes_42 bzRead_blk_42 = true := by
  decide +kernel
private theorem bzRead_blk42_lift :
    (liftFnBlockFast bzReadBlockOffs bzReadHints 42 bzRead_blk_42 == some bzRead_ir_42) = true := by
  decide +kernel
private theorem bzRead_blk43_mach :
    checkFnMachBlockBytes bZ2_bzReadAtom.relocs bzRead_blkBytes_43 bzRead_blk_43 = true := by
  decide +kernel
private theorem bzRead_blk43_lift :
    (liftFnBlockFast bzReadBlockOffs bzReadHints 43 bzRead_blk_43 == some bzRead_ir_43) = true := by
  decide +kernel
private theorem bzRead_blk44_mach :
    checkFnMachBlockBytes bZ2_bzReadAtom.relocs bzRead_blkBytes_44 bzRead_blk_44 = true := by
  decide +kernel
private theorem bzRead_blk44_lift :
    (liftFnBlockFast bzReadBlockOffs bzReadHints 44 bzRead_blk_44 == some bzRead_ir_44) = true := by
  decide +kernel
private theorem bzRead_blk45_mach :
    checkFnMachBlockBytes bZ2_bzReadAtom.relocs bzRead_blkBytes_45 bzRead_blk_45 = true := by
  decide +kernel
private theorem bzRead_blk45_lift :
    (liftFnBlockFast bzReadBlockOffs bzReadHints 45 bzRead_blk_45 == some bzRead_ir_45) = true := by
  decide +kernel
private theorem bzRead_blk46_mach :
    checkFnMachBlockBytes bZ2_bzReadAtom.relocs bzRead_blkBytes_46 bzRead_blk_46 = true := by
  decide +kernel
private theorem bzRead_blk46_lift :
    (liftFnBlockFast bzReadBlockOffs bzReadHints 46 bzRead_blk_46 == some bzRead_ir_46) = true := by
  decide +kernel
private theorem bzRead_blk47_mach :
    checkFnMachBlockBytes bZ2_bzReadAtom.relocs bzRead_blkBytes_47 bzRead_blk_47 = true := by
  decide +kernel
private theorem bzRead_blk47_lift :
    (liftFnBlockFast bzReadBlockOffs bzReadHints 47 bzRead_blk_47 == some bzRead_ir_47) = true := by
  decide +kernel

theorem bzRead_decompiled :
    checkFnDecompiled bZ2_bzReadAtom bzReadMachCFG bzReadHints bzReadIR = true :=
  checkFnDecompiled_of_perBlock bzReadChunks bzReadTail bzReadBlockOffs bzRead_meta_ok
    (ListForall2.append (ListForall2.append (.cons bzRead_blk0_mach (.cons bzRead_blk1_mach (.cons bzRead_blk2_mach (.cons bzRead_blk3_mach (.cons bzRead_blk4_mach (.cons bzRead_blk5_mach (.cons bzRead_blk6_mach (.cons bzRead_blk7_mach (.cons bzRead_blk8_mach (.cons bzRead_blk9_mach (.cons bzRead_blk10_mach (.cons bzRead_blk11_mach .nil)))))))))))) (.cons bzRead_blk12_mach (.cons bzRead_blk13_mach (.cons bzRead_blk14_mach (.cons bzRead_blk15_mach (.cons bzRead_blk16_mach (.cons bzRead_blk17_mach (.cons bzRead_blk18_mach (.cons bzRead_blk19_mach (.cons bzRead_blk20_mach (.cons bzRead_blk21_mach (.cons bzRead_blk22_mach (.cons bzRead_blk23_mach .nil))))))))))))) (ListForall2.append (.cons bzRead_blk24_mach (.cons bzRead_blk25_mach (.cons bzRead_blk26_mach (.cons bzRead_blk27_mach (.cons bzRead_blk28_mach (.cons bzRead_blk29_mach (.cons bzRead_blk30_mach (.cons bzRead_blk31_mach (.cons bzRead_blk32_mach (.cons bzRead_blk33_mach (.cons bzRead_blk34_mach (.cons bzRead_blk35_mach .nil)))))))))))) (.cons bzRead_blk36_mach (.cons bzRead_blk37_mach (.cons bzRead_blk38_mach (.cons bzRead_blk39_mach (.cons bzRead_blk40_mach (.cons bzRead_blk41_mach (.cons bzRead_blk42_mach (.cons bzRead_blk43_mach (.cons bzRead_blk44_mach (.cons bzRead_blk45_mach (.cons bzRead_blk46_mach (.cons bzRead_blk47_mach .nil))))))))))))))
    (ListForall2.append_zipIdx 24 (ListForall2.append_zipIdx 12 (.cons bzRead_blk0_lift (.cons bzRead_blk1_lift (.cons bzRead_blk2_lift (.cons bzRead_blk3_lift (.cons bzRead_blk4_lift (.cons bzRead_blk5_lift (.cons bzRead_blk6_lift (.cons bzRead_blk7_lift (.cons bzRead_blk8_lift (.cons bzRead_blk9_lift (.cons bzRead_blk10_lift (.cons bzRead_blk11_lift .nil)))))))))))) (.cons bzRead_blk12_lift (.cons bzRead_blk13_lift (.cons bzRead_blk14_lift (.cons bzRead_blk15_lift (.cons bzRead_blk16_lift (.cons bzRead_blk17_lift (.cons bzRead_blk18_lift (.cons bzRead_blk19_lift (.cons bzRead_blk20_lift (.cons bzRead_blk21_lift (.cons bzRead_blk22_lift (.cons bzRead_blk23_lift .nil))))))))))))) (ListForall2.append_zipIdx 36 (.cons bzRead_blk24_lift (.cons bzRead_blk25_lift (.cons bzRead_blk26_lift (.cons bzRead_blk27_lift (.cons bzRead_blk28_lift (.cons bzRead_blk29_lift (.cons bzRead_blk30_lift (.cons bzRead_blk31_lift (.cons bzRead_blk32_lift (.cons bzRead_blk33_lift (.cons bzRead_blk34_lift (.cons bzRead_blk35_lift .nil)))))))))))) (.cons bzRead_blk36_lift (.cons bzRead_blk37_lift (.cons bzRead_blk38_lift (.cons bzRead_blk39_lift (.cons bzRead_blk40_lift (.cons bzRead_blk41_lift (.cons bzRead_blk42_lift (.cons bzRead_blk43_lift (.cons bzRead_blk44_lift (.cons bzRead_blk45_lift (.cons bzRead_blk46_lift (.cons bzRead_blk47_lift .nil))))))))))))))

theorem bzRead_all64 : bzReadHints.allBlockIn64 = true := by
  decide +kernel

theorem bzRead_relocs_eq : bZ2_bzReadAtom.relocs = [{ offset := 0xc0, kind := .call26, target := .sym "ferror" false, addend := 0 }, { offset := 0xd4, kind := .call26, target := .atom myfeofAtomId 0, addend := 0 }, { offset := 0xf0, kind := .call26, target := .sym "fread" false, addend := 0 }, { offset := 0x100, kind := .call26, target := .sym "ferror" false, addend := 0 }, { offset := 0x118, kind := .call26, target := .sym "BZ2_bzDecompress" false, addend := 0 }, { offset := 0x12c, kind := .call26, target := .atom myfeofAtomId 0, addend := 0 }] := rfl

-- Call/tail-call relocation offsets by target:
--   .atom myfeofAtomId 0 => [0xd4, 0x12c]
--   .sym "BZ2_bzDecompress" false => [0x118]
--   .sym "ferror" false => [0xc0, 0x100]
--   .sym "fread" false => [0xf0]
theorem bzRead_noVen (pl : LinkPlacement) {sym : TargetRef}
    (hven : ∀ off ∈ [0xc0, 0xd4, 0xf0, 0x100, 0x118, 0x12c], pl.veneerAt bZ2_bzReadAtom.id off = none) :
    ∀ r ∈ bZ2_bzReadAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt bZ2_bzReadAtom.id r.offset = none := by
  intro r hr hkind _
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hall : (bZ2_bzReadAtom.relocs.all fun r =>
      !(r.kind == .call26 || r.kind == .jump26) || ([0xc0, 0xd4, 0xf0, 0x100, 0x118, 0x12c].contains r.offset)) = true := by
    decide +kernel
  have hmem := List.all_eq_true.mp hall r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h] at hnot
  · exact hcon

theorem bzRead_noVen_at (pl : LinkPlacement) {sym : TargetRef} (offs : List Nat)
    (hven : ∀ off ∈ offs, pl.veneerAt bZ2_bzReadAtom.id off = none)
    (hoffs : (bZ2_bzReadAtom.relocs.all fun r =>
      !((r.kind == .call26 || r.kind == .jump26) && (r.target == sym)) || offs.contains r.offset) = true := by decide +kernel) :
    ∀ r ∈ bZ2_bzReadAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt bZ2_bzReadAtom.id r.offset = none := by
  intro r hr hkind hsym
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hmem := List.all_eq_true.mp hoffs r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h, hsym] at hnot
  · exact hcon

end Bzip2ProofLib.Decomp.BZ2_bzRead
