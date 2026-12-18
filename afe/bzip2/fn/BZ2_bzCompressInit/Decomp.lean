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
# Decompiled `LowIR` + Translation Certificate for `bzCompressInit` (`.text.BZ2_bzCompressInit`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Bzip2ProofLib.Decomp.BZ2_bzCompressInit

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift Bzip2ProofLib.Atoms.Bzlib

-- SymId 0: atom:init_RLAtomId (1 args -> 0 rets)
-- SymId 1: atom:prepare_new_blockAtomId (1 args -> 0 rets)
-- SymId 2: atom:default_bzallocAtomId (0 args -> 0 rets)
-- SymId 3: atom:default_bzfreeAtomId (0 args -> 0 rets)

private def bzCompressInit_blkBytes_0 : List (BitVec 8) :=
  [0xfd#8, 0x7b#8, 0xbc#8, 0xa9#8, 0xf4#8, 0x4f#8, 0x03#8, 0xa9#8, 0xf3#8, 0x03#8, 0x00#8, 0xaa#8, 0x20#8, 0x00#8, 0x80#8, 0x12#8, 0xf8#8, 0x5f#8, 0x01#8, 0xa9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0xf6#8, 0x57#8, 0x02#8, 0xa9#8, 0xf3#8, 0x0b#8, 0x00#8, 0xb4#8]

@[expose] def bzCompressInit_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex (.sp) 0xffffffffffffffc0#64) },
      { inst := .stp .W64 (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x30#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 19#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVN (.gpr 0#5) 0x1#16 0 },
      { inst := .stp .W64 (.gpr 24#5) (.gpr 23#5) (.Offset (.sp) 0x10#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 29#5) (.sp) 0#12 false },
      { inst := .stp .W64 (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0x20#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 19#5) 0x17c#64 } }

private def bzCompressInit_blkBytes_1 : List (BitVec 8) :=
  [0x28#8, 0x28#8, 0x00#8, 0x51#8, 0xf5#8, 0x03#8, 0x01#8, 0x2a#8, 0x1f#8, 0x25#8, 0x00#8, 0x31#8, 0x63#8, 0x0b#8, 0x00#8, 0x54#8]

@[expose] def bzCompressInit_blk_1 : FnMachBlock :=
  { startOff := 32,
    insts := [
      { inst := .addSubImm .W32 .SUB (.gpr 8#5) (.gpr 1#5) 10#12 false },
      { inst := .logicalShift .W32 .ORR (.gpr 21#5) (.xzr) (.gpr 1#5) .LSL 0 },
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 8#5) 9#12 false }
    ],
    term := some { inst := .bCond .CC 0x16c#64 } }

private def bzCompressInit_blkBytes_2 : List (BitVec 8) :=
  [0x7f#8, 0xe8#8, 0x03#8, 0x71#8, 0x28#8, 0x0b#8, 0x00#8, 0x54#8]

@[expose] def bzCompressInit_blk_2 : FnMachBlock :=
  { startOff := 48,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 3#5) 250#12 false }
    ],
    term := some { inst := .bCond .HI 0x164#64 } }

private def bzCompressInit_blkBytes_3 : List (BitVec 8) :=
  [0x68#8, 0x1e#8, 0x40#8, 0xf9#8, 0x7f#8, 0x00#8, 0x00#8, 0x71#8, 0xc9#8, 0x03#8, 0x80#8, 0x52#8, 0x37#8, 0x01#8, 0x83#8, 0x1a#8, 0x88#8, 0x00#8, 0x00#8, 0xb5#8]

@[expose] def bzCompressInit_blk_3 : FnMachBlock :=
  { startOff := 56,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x38#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 3#5) 0#12 false },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x1e#16 0 },
      { inst := .condSelect .W32 .CSEL (.gpr 23#5) (.gpr 9#5) (.gpr 3#5) .EQ }
    ],
    term := some { inst := .cbz .W64 true (.gpr 8#5) 0x10#64 } }

private def bzCompressInit_blkBytes_4 : List (BitVec 8) :=
  [0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x00#8, 0x91#8, 0x68#8, 0x1e#8, 0x00#8, 0xf9#8]

@[expose] def bzCompressInit_blk_4 : FnMachBlock :=
  { startOff := 76,
    insts := [
      { inst := .nop, reloc := .adrpAdd 2 (.atom default_bzallocAtomId 0) 0 (.gpr 8#5) },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.gpr 19#5) 0x38#64) }
    ],
    term := none }

private def bzCompressInit_blkBytes_5 : List (BitVec 8) :=
  [0x69#8, 0x22#8, 0x40#8, 0xf9#8, 0xf8#8, 0x03#8, 0x02#8, 0x2a#8, 0x89#8, 0x00#8, 0x00#8, 0xb5#8]

@[expose] def bzCompressInit_blk_5 : FnMachBlock :=
  { startOff := 88,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 19#5) 0x40#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 24#5) (.xzr) (.gpr 2#5) .LSL 0 }
    ],
    term := some { inst := .cbz .W64 true (.gpr 9#5) 0x10#64 } }

private def bzCompressInit_blkBytes_6 : List (BitVec 8) :=
  [0x09#8, 0x00#8, 0x00#8, 0x90#8, 0x29#8, 0x01#8, 0x00#8, 0x91#8, 0x69#8, 0x22#8, 0x00#8, 0xf9#8]

@[expose] def bzCompressInit_blk_6 : FnMachBlock :=
  { startOff := 100,
    insts := [
      { inst := .nop, reloc := .adrpAdd 3 (.atom default_bzfreeAtomId 0) 0 (.gpr 9#5) },
      { inst := .str .X64 (.gpr 9#5) (.Offset (.gpr 19#5) 0x40#64) }
    ],
    term := none }

private def bzCompressInit_blkBytes_7 : List (BitVec 8) :=
  [0x60#8, 0x26#8, 0x40#8, 0xf9#8, 0x01#8, 0x3b#8, 0x9b#8, 0x52#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x01#8, 0x3f#8, 0xd6#8, 0xa0#8, 0x08#8, 0x00#8, 0xb4#8]

@[expose] def bzCompressInit_blk_7 : FnMachBlock :=
  { startOff := 112,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset (.gpr 19#5) 0x48#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0xd9d8#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .blr (.gpr 8#5), reloc := .blr 3 1 }
    ],
    term := some { inst := .cbz .W64 false (.gpr 0#5) 0x114#64 } }

private def bzCompressInit_blkBytes_8 : List (BitVec 8) :=
  [0x08#8, 0x50#8, 0x83#8, 0x52#8, 0x1f#8, 0xfc#8, 0x01#8, 0xa9#8, 0xf4#8, 0x03#8, 0x00#8, 0xaa#8, 0xc8#8, 0x00#8, 0xa0#8, 0x72#8, 0x1f#8, 0x14#8, 0x00#8, 0xf9#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0xb6#8, 0x7e#8, 0x08#8, 0x1b#8, 0x68#8, 0x1e#8, 0x40#8, 0xf9#8, 0x60#8, 0x26#8, 0x40#8, 0xf9#8, 0x93#8, 0x02#8, 0x00#8, 0xf9#8, 0xe1#8, 0x03#8, 0x16#8, 0x2a#8, 0x00#8, 0x01#8, 0x3f#8, 0xd6#8, 0x68#8, 0x26#8, 0x40#8, 0xf9#8, 0x69#8, 0x1e#8, 0x40#8, 0xf9#8, 0xc1#8, 0x22#8, 0x02#8, 0x11#8, 0x80#8, 0x0e#8, 0x00#8, 0xf9#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0xe0#8, 0x03#8, 0x08#8, 0xaa#8, 0x20#8, 0x01#8, 0x3f#8, 0xd6#8, 0x68#8, 0x26#8, 0x40#8, 0xf9#8, 0x69#8, 0x1e#8, 0x40#8, 0xf9#8, 0xe1#8, 0x83#8, 0x0e#8, 0x32#8, 0x80#8, 0x12#8, 0x00#8, 0xf9#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0xe0#8, 0x03#8, 0x08#8, 0xaa#8, 0x20#8, 0x01#8, 0x3f#8, 0xd6#8, 0x81#8, 0x0e#8, 0x40#8, 0xf9#8, 0x80#8, 0x16#8, 0x00#8, 0xf9#8, 0xa1#8, 0x03#8, 0x00#8, 0xb4#8]

@[expose] def bzCompressInit_blk_8 : FnMachBlock :=
  { startOff := 132,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x1a80#16 0 },
      { inst := .stp .W64 (.xzr) (.xzr) (.Offset (.gpr 0#5) 0x18#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 20#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVK (.gpr 8#5) 0x6#16 16 },
      { inst := .str .X64 (.xzr) (.Offset (.gpr 0#5) 0x28#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .dataProc3 .W32 .MADD (.gpr 22#5) (.gpr 21#5) (.gpr 8#5) (.xzr) },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x38#64) },
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset (.gpr 19#5) 0x48#64) },
      { inst := .str .X64 (.gpr 19#5) (.Offset (.gpr 20#5) 0x0#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 1#5) (.xzr) (.gpr 22#5) .LSL 0 },
      { inst := .blr (.gpr 8#5), reloc := .blr 3 1 },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x48#64) },
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 19#5) 0x38#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 1#5) (.gpr 22#5) 136#12 false },
      { inst := .str .X64 (.gpr 0#5) (.Offset (.gpr 20#5) 0x18#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 8#5) .LSL 0 },
      { inst := .blr (.gpr 9#5), reloc := .blr 3 1 },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x48#64) },
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 19#5) 0x38#64) },
      { inst := .logicalImm .W32 .ORR (.gpr 1#5) (.xzr) 0x4000400040004#64 },
      { inst := .str .X64 (.gpr 0#5) (.Offset (.gpr 20#5) 0x20#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 8#5) .LSL 0 },
      { inst := .blr (.gpr 9#5), reloc := .blr 3 1 },
      { inst := .ldr .W64 .X64 false (.gpr 1#5) (.Offset (.gpr 20#5) 0x18#64) },
      { inst := .str .X64 (.gpr 0#5) (.Offset (.gpr 20#5) 0x28#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 1#5) 0x74#64 } }

private def bzCompressInit_blkBytes_9 : List (BitVec 8) :=
  [0x88#8, 0x12#8, 0x40#8, 0xf9#8, 0x28#8, 0x03#8, 0x00#8, 0xb4#8]

@[expose] def bzCompressInit_blk_9 : FnMachBlock :=
  { startOff := 248,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 20#5) 0x20#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 8#5) 0x64#64 } }

private def bzCompressInit_blkBytes_10 : List (BitVec 8) :=
  [0x00#8, 0x03#8, 0x00#8, 0xb4#8]

@[expose] def bzCompressInit_blk_10 : FnMachBlock :=
  { startOff := 256,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 0#5) 0x60#64 } }

private def bzCompressInit_blkBytes_11 : List (BitVec 8) :=
  [0x09#8, 0xd4#8, 0x90#8, 0x52#8, 0xea#8, 0x03#8, 0x1f#8, 0xb2#8, 0xe0#8, 0x03#8, 0x14#8, 0xaa#8, 0x29#8, 0x00#8, 0xa0#8, 0x72#8, 0x9f#8, 0x96#8, 0x02#8, 0xb9#8, 0xa9#8, 0x7e#8, 0x09#8, 0x1b#8, 0x9f#8, 0x8e#8, 0x02#8, 0xb9#8, 0x95#8, 0x9a#8, 0x02#8, 0xb9#8, 0x98#8, 0x92#8, 0x02#8, 0xb9#8, 0x29#8, 0x4d#8, 0x00#8, 0x51#8, 0x8a#8, 0x06#8, 0x00#8, 0xf9#8, 0x89#8, 0x72#8, 0x00#8, 0xb9#8, 0x97#8, 0x5a#8, 0x00#8, 0xb9#8, 0x81#8, 0xfe#8, 0x04#8, 0xa9#8, 0x81#8, 0xa2#8, 0x03#8, 0xa9#8, 0x74#8, 0x1a#8, 0x00#8, 0xf9#8, 0x7f#8, 0xc2#8, 0x00#8, 0xf8#8, 0x7f#8, 0x42#8, 0x02#8, 0xf8#8]

@[expose] def bzCompressInit_blk_11 : FnMachBlock :=
  { startOff := 260,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x86a0#16 0 },
      { inst := .logicalImm .W64 .ORR (.gpr 10#5) (.xzr) 0x200000002#64 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVK (.gpr 9#5) 0x1#16 16 },
      { inst := .str .W32 (.xzr) (.Offset (.gpr 20#5) 0x294#64) },
      { inst := .dataProc3 .W32 .MADD (.gpr 9#5) (.gpr 21#5) (.gpr 9#5) (.xzr) },
      { inst := .str .W32 (.xzr) (.Offset (.gpr 20#5) 0x28c#64) },
      { inst := .str .W32 (.gpr 21#5) (.Offset (.gpr 20#5) 0x298#64) },
      { inst := .str .W32 (.gpr 24#5) (.Offset (.gpr 20#5) 0x290#64) },
      { inst := .addSubImm .W32 .SUB (.gpr 9#5) (.gpr 9#5) 19#12 false },
      { inst := .str .X64 (.gpr 10#5) (.Offset (.gpr 20#5) 0x8#64) },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 20#5) 0x70#64) },
      { inst := .str .W32 (.gpr 23#5) (.Offset (.gpr 20#5) 0x58#64) },
      { inst := .stp .W64 (.gpr 1#5) (.xzr) (.Offset (.gpr 20#5) 0x48#64) },
      { inst := .stp .W64 (.gpr 1#5) (.gpr 8#5) (.Offset (.gpr 20#5) 0x38#64) },
      { inst := .str .X64 (.gpr 20#5) (.Offset (.gpr 19#5) 0x30#64) },
      { inst := .str .X64 (.xzr) (.UnscaledOffset (.gpr 19#5) 0xc#64) },
      { inst := .str .X64 (.xzr) (.UnscaledOffset (.gpr 19#5) 0x24#64) }
    ],
    term := none }

private def bzCompressInit_blkBytes_12 : List (BitVec 8) :=
  [0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x14#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x1f#8, 0x2a#8, 0x0f#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def bzCompressInit_blk_12 : FnMachBlock :=
  { startOff := 332,
    insts := [
      { inst := .bl 0x0#64, reloc := .call26 0 (.atom init_RLAtomId 0) 1 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 1 (.atom prepare_new_blockAtomId 0) 1 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 0#5) (.xzr) (.xzr) .LSL 0 }
    ],
    term := some { inst := .b 0x3c#64 } }

private def bzCompressInit_blkBytes_13 : List (BitVec 8) :=
  [0x68#8, 0x02#8, 0x44#8, 0xa9#8, 0x00#8, 0x01#8, 0x3f#8, 0xd6#8]

@[expose] def bzCompressInit_blk_13 : FnMachBlock :=
  { startOff := 352,
    insts := [
      { inst := .ldp .W64 false (.gpr 8#5) (.gpr 0#5) (.Offset (.gpr 19#5) 0x40#64) },
      { inst := .blr (.gpr 8#5), reloc := .blr 1 0 }
    ],
    term := none }

private def bzCompressInit_blkBytes_14 : List (BitVec 8) :=
  [0x81#8, 0x12#8, 0x40#8, 0xf9#8, 0x61#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def bzCompressInit_blk_14 : FnMachBlock :=
  { startOff := 360,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 1#5) (.Offset (.gpr 20#5) 0x20#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 1#5) 0xc#64 } }

private def bzCompressInit_blkBytes_15 : List (BitVec 8) :=
  [0x68#8, 0x02#8, 0x44#8, 0xa9#8, 0x00#8, 0x01#8, 0x3f#8, 0xd6#8]

@[expose] def bzCompressInit_blk_15 : FnMachBlock :=
  { startOff := 368,
    insts := [
      { inst := .ldp .W64 false (.gpr 8#5) (.gpr 0#5) (.Offset (.gpr 19#5) 0x40#64) },
      { inst := .blr (.gpr 8#5), reloc := .blr 1 0 }
    ],
    term := none }

private def bzCompressInit_blkBytes_16 : List (BitVec 8) :=
  [0x81#8, 0x16#8, 0x40#8, 0xf9#8, 0x61#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def bzCompressInit_blk_16 : FnMachBlock :=
  { startOff := 376,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 1#5) (.Offset (.gpr 20#5) 0x28#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 1#5) 0xc#64 } }

private def bzCompressInit_blkBytes_17 : List (BitVec 8) :=
  [0x68#8, 0x02#8, 0x44#8, 0xa9#8, 0x00#8, 0x01#8, 0x3f#8, 0xd6#8]

@[expose] def bzCompressInit_blk_17 : FnMachBlock :=
  { startOff := 384,
    insts := [
      { inst := .ldp .W64 false (.gpr 8#5) (.gpr 0#5) (.Offset (.gpr 19#5) 0x40#64) },
      { inst := .blr (.gpr 8#5), reloc := .blr 1 0 }
    ],
    term := none }

private def bzCompressInit_blkBytes_18 : List (BitVec 8) :=
  [0x68#8, 0x02#8, 0x44#8, 0xa9#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8, 0x00#8, 0x01#8, 0x3f#8, 0xd6#8]

@[expose] def bzCompressInit_blk_18 : FnMachBlock :=
  { startOff := 392,
    insts := [
      { inst := .ldp .W64 false (.gpr 8#5) (.gpr 0#5) (.Offset (.gpr 19#5) 0x40#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .blr (.gpr 8#5), reloc := .blr 2 0 }
    ],
    term := none }

private def bzCompressInit_blkBytes_19 : List (BitVec 8) :=
  [0x40#8, 0x00#8, 0x80#8, 0x12#8]

@[expose] def bzCompressInit_blk_19 : FnMachBlock :=
  { startOff := 404,
    insts := [
      { inst := .moveWide .W32 .MOVN (.gpr 0#5) 0x2#16 0 }
    ],
    term := none }

private def bzCompressInit_blkBytes_20 : List (BitVec 8) :=
  [0xf4#8, 0x4f#8, 0x43#8, 0xa9#8, 0xf6#8, 0x57#8, 0x42#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x41#8, 0xa9#8, 0xfd#8, 0x7b#8, 0xc4#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def bzCompressInit_blk_20 : FnMachBlock :=
  { startOff := 408,
    insts := [
      { inst := .ldp .W64 false (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x30#64) },
      { inst := .ldp .W64 false (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0x20#64) },
      { inst := .ldp .W64 false (.gpr 24#5) (.gpr 23#5) (.Offset (.sp) 0x10#64) },
      { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex (.sp) 0x40#64) }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

@[expose] def bzCompressInitMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [(.atom init_RLAtomId 0, 1, 0), (.atom prepare_new_blockAtomId 0, 1, 0), (.atom default_bzallocAtomId 0, 0, 0), (.atom default_bzfreeAtomId 0, 0, 0)],
    blocks := (List.append [bzCompressInit_blk_0, bzCompressInit_blk_1, bzCompressInit_blk_2, bzCompressInit_blk_3, bzCompressInit_blk_4, bzCompressInit_blk_5, bzCompressInit_blk_6, bzCompressInit_blk_7, bzCompressInit_blk_8, bzCompressInit_blk_9] [bzCompressInit_blk_10, bzCompressInit_blk_11, bzCompressInit_blk_12, bzCompressInit_blk_13, bzCompressInit_blk_14, bzCompressInit_blk_15, bzCompressInit_blk_16, bzCompressInit_blk_17, bzCompressInit_blk_18, bzCompressInit_blk_19, bzCompressInit_blk_20]) }

@[expose] def bzCompressInit_blockIns_c0 : List FnBlockInHint := [
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 1#5, .i64), (.gpr 0#5, .i64), (.gpr 3#5, .i64), (.gpr 19#5, .i64), (.gpr 2#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 3#5, .i64), (.gpr 0#5, .i64), (.gpr 19#5, .i64), (.gpr 2#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 3#5, .i64), (.gpr 2#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 2#5, .i64), (.gpr 21#5, .i64), (.gpr 23#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 2#5, .i64), (.gpr 8#5, .i64), (.gpr 21#5, .i64), (.gpr 23#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 8#5, .i64), (.gpr 21#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 8#5, .i64), (.gpr 21#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.gpr 19#5, .i64), (.gpr 0#5, .i64), (.gpr 21#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.gpr 1#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 21#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.gpr 1#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.gpr 21#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.gpr 1#5, .i64), (.gpr 8#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 20#5, .i64)], hasFlags := false }
]

@[expose] def bzCompressInit_blockIns_c1 : List FnBlockInHint := [
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x24), (.slot 3, .savedCallee .x23), (.slot 4, .savedCallee .x22), (.slot 5, .savedCallee .x21), (.slot 6, .savedCallee .x20), (.slot 7, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false }
]

@[expose] def bzCompressInitHints : FnHints :=
  { layout := {
      frameSize := 64,
      maxCalleeStack := 0,
      regions := [.slot 0 0 8, .slot 1 8 8, .slot 2 16 8, .slot 3 24 8, .slot 4 32 8, .slot 5 40 8, .slot 6 48 8, .slot 7 56 8] },
    blockIns := (List.append bzCompressInit_blockIns_c0 bzCompressInit_blockIns_c1),
    retRegs := [(.gpr 0#5, .i64)] }

-- Block 0 (%0=x0, %1=x1, %2=x2, %3=x3)
@[expose] def bzCompressInit_ir_0 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %4
      .pure .or64 [0, 4],  -- %5
      .pure (.const32 0xfffffffe#32) [],  -- %6
      .pure .zext32to64 [0],  -- %7
      .pure .zext32to64 [1]  -- %8
    ],
    term := .condBr (.eqZero64 3) 20 [1] 1 [7, 0, 5, 3, 6] }

-- Block 1 (%0=x1, %1=x0, %2=x3, %3=x19, %4=x2)
@[expose] def bzCompressInit_ir_1 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [4],  -- %5
      .pure (.const32 0xa#32) [],  -- %6
      .pure .sub32 [1, 0],  -- %7
      .pure (.const32 0x0#32) [],  -- %8
      .pure .trunc64to32 [8],  -- %9
      .pure .or32 [1, 0],  -- %10
      .pure (.const32 0x9#32) [],  -- %11
      .pure .add32 [4, 0],  -- %12
      .pure .addFlags32 [5, 1],  -- %13
      .pure .zext32to64 [3]  -- %14
    ],
    term := .condBr (.flags .CC 1) 20 [13] 2 [12, 13, 11, 10, 0] }

-- Block 2 (%0=x3, %1=x0, %2=x19, %3=x2, %4=x21)
@[expose] def bzCompressInit_ir_2 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [4],  -- %5
      .pure (.const32 0xfa#32) [],  -- %6
      .pure .sub32 [1, 0],  -- %7
      .pure .subFlags32 [2, 1]  -- %8
    ],
    term := .condBr (.flags .HI 0) 20 [7] 3 [6, 8, 5, 4] }

-- Block 3 (%0=x19, %1=x3, %2=x2, %3=x21)
@[expose] def bzCompressInit_ir_3 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x38#64) [],  -- %4
      .pure .add64 [4, 0],  -- %5
      .load .X64 false true 0,  -- %6
      .pure .trunc64to32 [5],  -- %7
      .pure (.const32 0x0#32) [],  -- %8
      .pure .sub32 [1, 0],  -- %9
      .pure .subFlags32 [2, 1],  -- %10
      .pure (.const32 0x1e#32) [],  -- %11
      .pure .trunc64to32 [10],  -- %12
      .pure (.csel32 .EQ) [1, 0, 2],  -- %13
      .pure .zext32to64 [0],  -- %14
      .pure .zext32to64 [1]  -- %15
    ],
    term := .condBr (.neZero64 9) 5 [15, 13, 9, 12, 1] 4 [15, 13, 12, 0] }

-- Block 4 (%0=x19, %1=x2, %2=x21, %3=x23)
@[expose] def bzCompressInit_ir_4 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.symAddr 2 0) [],  -- %4
      .pure (.const64 0x38#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .store .X64 0 2  -- effect
    ],
    term := .jump 5 [6, 5, 2, 4, 3] }

-- Block 5 (%0=x19, %1=x2, %2=x8, %3=x21, %4=x23)
@[expose] def bzCompressInit_ir_5 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x40#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .load .X64 false true 0,  -- %7
      .pure (.const32 0x0#32) [],  -- %8
      .pure .trunc64to32 [7],  -- %9
      .pure .or32 [1, 0],  -- %10
      .pure .zext32to64 [0],  -- %11
      .pure .zext32to64 [1]  -- %12
    ],
    term := .condBr (.neZero64 5) 7 [12, 10, 9, 1, 8] 6 [12, 10, 9, 0, 8] }

-- Block 6 (%0=x19, %1=x8, %2=x21, %3=x24, %4=x23)
@[expose] def bzCompressInit_ir_6 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.symAddr 3 0) [],  -- %5
      .pure (.const64 0x40#64) [],  -- %6
      .pure .add64 [6, 0],  -- %7
      .store .X64 0 2  -- effect
    ],
    term := .jump 7 [7, 6, 5, 4, 3] }

-- Block 7 (%0=x19, %1=x8, %2=x21, %3=x24, %4=x23)
@[expose] def bzCompressInit_ir_7 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x48#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .load .X64 false true 0,  -- %7
      .pure (.const32 0xd9d8#32) [],  -- %8
      .pure (.const32 0x1#32) [],  -- %9
      .pure .zext32to64 [1],  -- %10
      .pure .zext32to64 [1],  -- %11
      .callIndirect 10 [4, 1, 0] 1  -- %12
    ],
    term := .condBr (.eqZero64 0) 19 [] 8 [0, 10, 12, 9, 8] }

-- Block 8 (%0=x0, %1=x21, %2=x19, %3=x24, %4=x23)
@[expose] def bzCompressInit_ir_8 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x1a80#32) [],  -- %5
      .pure (.const64 0x18#64) [],  -- %6
      .pure .add64 [6, 0],  -- %7
      .pure (.const64 0x0#64) [],  -- %8
      .pure (.const64 0x0#64) [],  -- %9
      .storePair64 2 1 0,  -- effect
      .pure (.const64 0x0#64) [],  -- %10
      .pure .or64 [0, 10],  -- %11
      .pure (.const32 0xffff#32) [],  -- %12
      .pure .and32 [7, 0],  -- %13
      .pure (.const32 0x60000#32) [],  -- %14
      .pure .or32 [1, 0],  -- %15
      .pure (.const64 0x28#64) [],  -- %16
      .pure .add64 [16, 0],  -- %17
      .pure (.const64 0x0#64) [],  -- %18
      .store .X64 1 0,  -- effect
      .pure (.const32 0x1#32) [],  -- %19
      .pure .trunc64to32 [18],  -- %20
      .pure .mul32 [0, 5],  -- %21
      .pure (.const64 0x38#64) [],  -- %22
      .pure .add64 [20, 0],  -- %23
      .load .X64 false true 0,  -- %24
      .pure (.const64 0x48#64) [],  -- %25
      .pure .add64 [23, 0],  -- %26
      .load .X64 false true 0,  -- %27
      .store .X64 16 25,  -- effect
      .pure (.const32 0x0#32) [],  -- %28
      .pure .or32 [0, 7],  -- %29
      .pure .zext32to64 [0],  -- %30
      .pure .zext32to64 [11],  -- %31
      .callIndirect 7 [4, 1, 0] 1,  -- %32
      .pure (.const64 0x48#64) [],  -- %33
      .pure .add64 [31, 0],  -- %34
      .load .X64 false true 0,  -- %35
      .pure (.const64 0x38#64) [],  -- %36
      .pure .add64 [34, 0],  -- %37
      .load .X64 false true 0,  -- %38
      .pure (.const32 0x88#32) [],  -- %39
      .pure .add32 [18, 0],  -- %40
      .pure (.const64 0x18#64) [],  -- %41
      .pure .add64 [30, 0],  -- %42
      .store .X64 0 10,  -- effect
      .pure (.const32 0x1#32) [],  -- %43
      .pure (.const64 0x0#64) [],  -- %44
      .pure .or64 [0, 9],  -- %45
      .pure .zext32to64 [5],  -- %46
      .pure .zext32to64 [3],  -- %47
      .callIndirect 9 [2, 1, 0] 1,  -- %48
      .pure (.const64 0x48#64) [],  -- %49
      .pure .add64 [47, 0],  -- %50
      .load .X64 false true 0,  -- %51
      .pure (.const64 0x38#64) [],  -- %52
      .pure .add64 [50, 0],  -- %53
      .load .X64 false true 0,  -- %54
      .pure (.const32 0x0#32) [],  -- %55
      .pure (.const32 0x40004#32) [],  -- %56
      .pure .or32 [1, 0],  -- %57
      .pure (.const64 0x20#64) [],  -- %58
      .pure .add64 [47, 0],  -- %59
      .store .X64 0 11,  -- effect
      .pure (.const32 0x1#32) [],  -- %60
      .pure (.const64 0x0#64) [],  -- %61
      .pure .or64 [0, 10],  -- %62
      .pure .zext32to64 [5],  -- %63
      .pure .zext32to64 [3],  -- %64
      .callIndirect 10 [2, 1, 0] 1,  -- %65
      .pure (.const64 0x18#64) [],  -- %66
      .pure .add64 [55, 0],  -- %67
      .load .X64 false true 0,  -- %68
      .pure (.const64 0x28#64) [],  -- %69
      .pure .add64 [58, 0],  -- %70
      .store .X64 0 5  -- effect
    ],
    term := .condBr (.eqZero64 2) 14 [59, 68] 9 [59, 68, 5, 69, 67, 66, 2] }

-- Block 9 (%0=x20, %1=x19, %2=x0, %3=x21, %4=x24, %5=x23, %6=x1)
@[expose] def bzCompressInit_ir_9 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x20#64) [],  -- %7
      .pure .add64 [7, 0],  -- %8
      .load .X64 false true 0  -- %9
    ],
    term := .condBr (.eqZero64 0) 13 [8, 9] 10 [7, 8, 9, 6, 5, 4, 3, 0] }

-- Block 10 (%0=x0, %1=x19, %2=x20, %3=x21, %4=x24, %5=x23, %6=x1, %7=x8)
@[expose] def bzCompressInit_ir_10 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 7) 13 [6, 5] 11 [5, 4, 3, 2, 1, 0, 6] }

-- Block 11 (%0=x20, %1=x21, %2=x24, %3=x23, %4=x1, %5=x8, %6=x19)
@[expose] def bzCompressInit_ir_11 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x86a0#32) [],  -- %7
      .pure (.const64 0x0#64) [],  -- %8
      .pure (.const64 0x200000002#64) [],  -- %9
      .pure .or64 [1, 0],  -- %10
      .pure (.const64 0x0#64) [],  -- %11
      .pure .or64 [0, 11],  -- %12
      .pure (.const32 0xffff#32) [],  -- %13
      .pure .and32 [6, 0],  -- %14
      .pure (.const32 0x10000#32) [],  -- %15
      .pure .or32 [1, 0],  -- %16
      .pure (.const64 0x294#64) [],  -- %17
      .pure .add64 [17, 0],  -- %18
      .pure (.const32 0x0#32) [],  -- %19
      .store .W32 1 0,  -- effect
      .pure .trunc64to32 [18],  -- %20
      .pure .mul32 [0, 4],  -- %21
      .pure (.const64 0x28c#64) [],  -- %22
      .pure .add64 [22, 0],  -- %23
      .pure (.const32 0x0#32) [],  -- %24
      .store .W32 1 0,  -- effect
      .pure (.const64 0x298#64) [],  -- %25
      .pure .add64 [25, 0],  -- %26
      .pure .trunc64to32 [25],  -- %27
      .store .W32 1 0,  -- effect
      .pure (.const64 0x290#64) [],  -- %28
      .pure .add64 [28, 0],  -- %29
      .pure .trunc64to32 [27],  -- %30
      .store .W32 1 0,  -- effect
      .pure (.const32 0x13#32) [],  -- %31
      .pure .sub32 [10, 0],  -- %32
      .pure (.const64 0x8#64) [],  -- %33
      .pure .add64 [33, 0],  -- %34
      .store .X64 0 24,  -- effect
      .pure (.const64 0x70#64) [],  -- %35
      .pure .add64 [35, 0],  -- %36
      .store .W32 0 4,  -- effect
      .pure (.const64 0x58#64) [],  -- %37
      .pure .add64 [37, 0],  -- %38
      .pure .trunc64to32 [35],  -- %39
      .store .W32 1 0,  -- effect
      .pure (.const64 0x48#64) [],  -- %40
      .pure .add64 [40, 0],  -- %41
      .pure (.const64 0x0#64) [],  -- %42
      .storePair64 1 38 0,  -- effect
      .pure (.const64 0x38#64) [],  -- %43
      .pure .add64 [43, 0],  -- %44
      .storePair64 0 40 39,  -- effect
      .pure (.const64 0x30#64) [],  -- %45
      .pure .add64 [39, 0],  -- %46
      .store .X64 0 46,  -- effect
      .pure (.const64 0xc#64) [],  -- %47
      .pure .add64 [41, 0],  -- %48
      .pure (.const64 0x0#64) [],  -- %49
      .store .X64 1 0,  -- effect
      .pure (.const64 0x24#64) [],  -- %50
      .pure .add64 [44, 0],  -- %51
      .pure (.const64 0x0#64) [],  -- %52
      .store .X64 1 0  -- effect
    ],
    term := .jump 12 [40, 52] }

-- Block 12 (%0=x0, %1=x20)
@[expose] def bzCompressInit_ir_12 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .call 0 [1] 0,  -- call (void)
      .pure (.const64 0x0#64) [],  -- %2
      .pure .or64 [0, 1],  -- %3
      .call 1 [0] 0,  -- call (void)
      .pure (.const32 0x0#32) [],  -- %4
      .pure (.const32 0x0#32) [],  -- %5
      .pure .or32 [1, 0],  -- %6
      .pure .zext32to64 [0]  -- %7
    ],
    term := .jump 20 [0] }

-- Block 13 (%0=x19, %1=x20)
@[expose] def bzCompressInit_ir_13 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x40#64) [],  -- %2
      .pure .add64 [2, 0],  -- %3
      .loadPair64 0,  -- %4..%5
      .callIndirect 1 [0] 0  -- call (void)
    ],
    term := .jump 14 [4, 5] }

-- Block 14 (%0=x20, %1=x19)
@[expose] def bzCompressInit_ir_14 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x20#64) [],  -- %2
      .pure .add64 [2, 0],  -- %3
      .load .X64 false true 0  -- %4
    ],
    term := .condBr (.eqZero64 0) 16 [4, 3] 15 [3, 4] }

-- Block 15 (%0=x19, %1=x20)
@[expose] def bzCompressInit_ir_15 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x40#64) [],  -- %2
      .pure .add64 [2, 0],  -- %3
      .loadPair64 0,  -- %4..%5
      .callIndirect 1 [0] 0  -- call (void)
    ],
    term := .jump 16 [4, 5] }

-- Block 16 (%0=x20, %1=x19)
@[expose] def bzCompressInit_ir_16 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x28#64) [],  -- %2
      .pure .add64 [2, 0],  -- %3
      .load .X64 false true 0  -- %4
    ],
    term := .condBr (.eqZero64 0) 18 [3, 4] 17 [3, 4] }

-- Block 17 (%0=x19, %1=x20)
@[expose] def bzCompressInit_ir_17 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x40#64) [],  -- %2
      .pure .add64 [2, 0],  -- %3
      .loadPair64 0,  -- %4..%5
      .callIndirect 1 [0] 0  -- call (void)
    ],
    term := .jump 18 [5, 4] }

-- Block 18 (%0=x19, %1=x20)
@[expose] def bzCompressInit_ir_18 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x40#64) [],  -- %2
      .pure .add64 [2, 0],  -- %3
      .loadPair64 0,  -- %4..%5
      .pure (.const64 0x0#64) [],  -- %6
      .pure .or64 [0, 5],  -- %7
      .callIndirect 3 [2, 0] 0  -- call (void)
    ],
    term := .jump 19 [] }

-- Block 19 (no params)
@[expose] def bzCompressInit_ir_19 : BasicBlock :=
  { params := [],
    ops := [
      .pure (.const32 0xfffffffd#32) [],  -- %0
      .pure .zext32to64 [0]  -- %1
    ],
    term := .jump 20 [0] }

-- Block 20 (%0=x0)
@[expose] def bzCompressInit_ir_20 : BasicBlock :=
  { params := [.i64],
    ops := [
    ],
    term := .ret [0] }

@[expose] def bzCompressInitIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64, .i64, .i64, .i64],
    retTys := [.i64],
    allocas := [],
    blocks := (List.append [bzCompressInit_ir_0, bzCompressInit_ir_1, bzCompressInit_ir_2, bzCompressInit_ir_3, bzCompressInit_ir_4, bzCompressInit_ir_5, bzCompressInit_ir_6, bzCompressInit_ir_7, bzCompressInit_ir_8, bzCompressInit_ir_9] [bzCompressInit_ir_10, bzCompressInit_ir_11, bzCompressInit_ir_12, bzCompressInit_ir_13, bzCompressInit_ir_14, bzCompressInit_ir_15, bzCompressInit_ir_16, bzCompressInit_ir_17, bzCompressInit_ir_18, bzCompressInit_ir_19, bzCompressInit_ir_20]) }

private def bzCompressInitBlockOffs : List Nat := (List.append [0, 32, 48, 56, 76, 88, 100, 112, 132, 248] [256, 260, 332, 352, 360, 368, 376, 384, 392, 404, 408])

private def bzCompressInitChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  (List.append [([], bzCompressInit_blkBytes_0), ([], bzCompressInit_blkBytes_1), ([], bzCompressInit_blkBytes_2), ([], bzCompressInit_blkBytes_3), ([], bzCompressInit_blkBytes_4), ([], bzCompressInit_blkBytes_5), ([], bzCompressInit_blkBytes_6), ([], bzCompressInit_blkBytes_7), ([], bzCompressInit_blkBytes_8), ([], bzCompressInit_blkBytes_9)] [([], bzCompressInit_blkBytes_10), ([], bzCompressInit_blkBytes_11), ([], bzCompressInit_blkBytes_12), ([], bzCompressInit_blkBytes_13), ([], bzCompressInit_blkBytes_14), ([], bzCompressInit_blkBytes_15), ([], bzCompressInit_blkBytes_16), ([], bzCompressInit_blkBytes_17), ([], bzCompressInit_blkBytes_18), ([], bzCompressInit_blkBytes_19), ([], bzCompressInit_blkBytes_20)])

private def bzCompressInitTail : List (BitVec 8) := []

private theorem bzCompressInit_meta_ok :
    checkFnCertMeta bZ2_bzCompressInitAtom bzCompressInitMachCFG bzCompressInitHints bzCompressInitIR bzCompressInitChunks bzCompressInitTail bzCompressInitBlockOffs = true := by
  decide +kernel

private theorem bzCompressInit_blk0_mach :
    checkFnMachBlockBytes bZ2_bzCompressInitAtom.relocs bzCompressInit_blkBytes_0 bzCompressInit_blk_0 = true := by
  decide +kernel
private theorem bzCompressInit_blk0_lift :
    (liftFnBlockFast bzCompressInitBlockOffs bzCompressInitHints 0 bzCompressInit_blk_0 == some bzCompressInit_ir_0) = true := by
  decide +kernel
private theorem bzCompressInit_blk1_mach :
    checkFnMachBlockBytes bZ2_bzCompressInitAtom.relocs bzCompressInit_blkBytes_1 bzCompressInit_blk_1 = true := by
  decide +kernel
private theorem bzCompressInit_blk1_lift :
    (liftFnBlockFast bzCompressInitBlockOffs bzCompressInitHints 1 bzCompressInit_blk_1 == some bzCompressInit_ir_1) = true := by
  decide +kernel
private theorem bzCompressInit_blk2_mach :
    checkFnMachBlockBytes bZ2_bzCompressInitAtom.relocs bzCompressInit_blkBytes_2 bzCompressInit_blk_2 = true := by
  decide +kernel
private theorem bzCompressInit_blk2_lift :
    (liftFnBlockFast bzCompressInitBlockOffs bzCompressInitHints 2 bzCompressInit_blk_2 == some bzCompressInit_ir_2) = true := by
  decide +kernel
private theorem bzCompressInit_blk3_mach :
    checkFnMachBlockBytes bZ2_bzCompressInitAtom.relocs bzCompressInit_blkBytes_3 bzCompressInit_blk_3 = true := by
  decide +kernel
private theorem bzCompressInit_blk3_lift :
    (liftFnBlockFast bzCompressInitBlockOffs bzCompressInitHints 3 bzCompressInit_blk_3 == some bzCompressInit_ir_3) = true := by
  decide +kernel
private theorem bzCompressInit_blk4_mach :
    checkFnMachBlockBytes bZ2_bzCompressInitAtom.relocs bzCompressInit_blkBytes_4 bzCompressInit_blk_4 = true := by
  decide +kernel
private theorem bzCompressInit_blk4_lift :
    (liftFnBlockFast bzCompressInitBlockOffs bzCompressInitHints 4 bzCompressInit_blk_4 == some bzCompressInit_ir_4) = true := by
  decide +kernel
private theorem bzCompressInit_blk5_mach :
    checkFnMachBlockBytes bZ2_bzCompressInitAtom.relocs bzCompressInit_blkBytes_5 bzCompressInit_blk_5 = true := by
  decide +kernel
private theorem bzCompressInit_blk5_lift :
    (liftFnBlockFast bzCompressInitBlockOffs bzCompressInitHints 5 bzCompressInit_blk_5 == some bzCompressInit_ir_5) = true := by
  decide +kernel
private theorem bzCompressInit_blk6_mach :
    checkFnMachBlockBytes bZ2_bzCompressInitAtom.relocs bzCompressInit_blkBytes_6 bzCompressInit_blk_6 = true := by
  decide +kernel
private theorem bzCompressInit_blk6_lift :
    (liftFnBlockFast bzCompressInitBlockOffs bzCompressInitHints 6 bzCompressInit_blk_6 == some bzCompressInit_ir_6) = true := by
  decide +kernel
private theorem bzCompressInit_blk7_mach :
    checkFnMachBlockBytes bZ2_bzCompressInitAtom.relocs bzCompressInit_blkBytes_7 bzCompressInit_blk_7 = true := by
  decide +kernel
private theorem bzCompressInit_blk7_lift :
    (liftFnBlockFast bzCompressInitBlockOffs bzCompressInitHints 7 bzCompressInit_blk_7 == some bzCompressInit_ir_7) = true := by
  decide +kernel
private theorem bzCompressInit_blk8_mach :
    checkFnMachBlockBytes bZ2_bzCompressInitAtom.relocs bzCompressInit_blkBytes_8 bzCompressInit_blk_8 = true := by
  decide +kernel
private theorem bzCompressInit_blk8_lift :
    (liftFnBlockFast bzCompressInitBlockOffs bzCompressInitHints 8 bzCompressInit_blk_8 == some bzCompressInit_ir_8) = true := by
  decide +kernel
private theorem bzCompressInit_blk9_mach :
    checkFnMachBlockBytes bZ2_bzCompressInitAtom.relocs bzCompressInit_blkBytes_9 bzCompressInit_blk_9 = true := by
  decide +kernel
private theorem bzCompressInit_blk9_lift :
    (liftFnBlockFast bzCompressInitBlockOffs bzCompressInitHints 9 bzCompressInit_blk_9 == some bzCompressInit_ir_9) = true := by
  decide +kernel
private theorem bzCompressInit_blk10_mach :
    checkFnMachBlockBytes bZ2_bzCompressInitAtom.relocs bzCompressInit_blkBytes_10 bzCompressInit_blk_10 = true := by
  decide +kernel
private theorem bzCompressInit_blk10_lift :
    (liftFnBlockFast bzCompressInitBlockOffs bzCompressInitHints 10 bzCompressInit_blk_10 == some bzCompressInit_ir_10) = true := by
  decide +kernel
private theorem bzCompressInit_blk11_mach :
    checkFnMachBlockBytes bZ2_bzCompressInitAtom.relocs bzCompressInit_blkBytes_11 bzCompressInit_blk_11 = true := by
  decide +kernel
private theorem bzCompressInit_blk11_lift :
    (liftFnBlockFast bzCompressInitBlockOffs bzCompressInitHints 11 bzCompressInit_blk_11 == some bzCompressInit_ir_11) = true := by
  decide +kernel
private theorem bzCompressInit_blk12_mach :
    checkFnMachBlockBytes bZ2_bzCompressInitAtom.relocs bzCompressInit_blkBytes_12 bzCompressInit_blk_12 = true := by
  decide +kernel
private theorem bzCompressInit_blk12_lift :
    (liftFnBlockFast bzCompressInitBlockOffs bzCompressInitHints 12 bzCompressInit_blk_12 == some bzCompressInit_ir_12) = true := by
  decide +kernel
private theorem bzCompressInit_blk13_mach :
    checkFnMachBlockBytes bZ2_bzCompressInitAtom.relocs bzCompressInit_blkBytes_13 bzCompressInit_blk_13 = true := by
  decide +kernel
private theorem bzCompressInit_blk13_lift :
    (liftFnBlockFast bzCompressInitBlockOffs bzCompressInitHints 13 bzCompressInit_blk_13 == some bzCompressInit_ir_13) = true := by
  decide +kernel
private theorem bzCompressInit_blk14_mach :
    checkFnMachBlockBytes bZ2_bzCompressInitAtom.relocs bzCompressInit_blkBytes_14 bzCompressInit_blk_14 = true := by
  decide +kernel
private theorem bzCompressInit_blk14_lift :
    (liftFnBlockFast bzCompressInitBlockOffs bzCompressInitHints 14 bzCompressInit_blk_14 == some bzCompressInit_ir_14) = true := by
  decide +kernel
private theorem bzCompressInit_blk15_mach :
    checkFnMachBlockBytes bZ2_bzCompressInitAtom.relocs bzCompressInit_blkBytes_15 bzCompressInit_blk_15 = true := by
  decide +kernel
private theorem bzCompressInit_blk15_lift :
    (liftFnBlockFast bzCompressInitBlockOffs bzCompressInitHints 15 bzCompressInit_blk_15 == some bzCompressInit_ir_15) = true := by
  decide +kernel
private theorem bzCompressInit_blk16_mach :
    checkFnMachBlockBytes bZ2_bzCompressInitAtom.relocs bzCompressInit_blkBytes_16 bzCompressInit_blk_16 = true := by
  decide +kernel
private theorem bzCompressInit_blk16_lift :
    (liftFnBlockFast bzCompressInitBlockOffs bzCompressInitHints 16 bzCompressInit_blk_16 == some bzCompressInit_ir_16) = true := by
  decide +kernel
private theorem bzCompressInit_blk17_mach :
    checkFnMachBlockBytes bZ2_bzCompressInitAtom.relocs bzCompressInit_blkBytes_17 bzCompressInit_blk_17 = true := by
  decide +kernel
private theorem bzCompressInit_blk17_lift :
    (liftFnBlockFast bzCompressInitBlockOffs bzCompressInitHints 17 bzCompressInit_blk_17 == some bzCompressInit_ir_17) = true := by
  decide +kernel
private theorem bzCompressInit_blk18_mach :
    checkFnMachBlockBytes bZ2_bzCompressInitAtom.relocs bzCompressInit_blkBytes_18 bzCompressInit_blk_18 = true := by
  decide +kernel
private theorem bzCompressInit_blk18_lift :
    (liftFnBlockFast bzCompressInitBlockOffs bzCompressInitHints 18 bzCompressInit_blk_18 == some bzCompressInit_ir_18) = true := by
  decide +kernel
private theorem bzCompressInit_blk19_mach :
    checkFnMachBlockBytes bZ2_bzCompressInitAtom.relocs bzCompressInit_blkBytes_19 bzCompressInit_blk_19 = true := by
  decide +kernel
private theorem bzCompressInit_blk19_lift :
    (liftFnBlockFast bzCompressInitBlockOffs bzCompressInitHints 19 bzCompressInit_blk_19 == some bzCompressInit_ir_19) = true := by
  decide +kernel
private theorem bzCompressInit_blk20_mach :
    checkFnMachBlockBytes bZ2_bzCompressInitAtom.relocs bzCompressInit_blkBytes_20 bzCompressInit_blk_20 = true := by
  decide +kernel
private theorem bzCompressInit_blk20_lift :
    (liftFnBlockFast bzCompressInitBlockOffs bzCompressInitHints 20 bzCompressInit_blk_20 == some bzCompressInit_ir_20) = true := by
  decide +kernel

theorem bzCompressInit_decompiled :
    checkFnDecompiled bZ2_bzCompressInitAtom bzCompressInitMachCFG bzCompressInitHints bzCompressInitIR = true :=
  checkFnDecompiled_of_perBlock bzCompressInitChunks bzCompressInitTail bzCompressInitBlockOffs bzCompressInit_meta_ok
    (ListForall2.append (.cons bzCompressInit_blk0_mach (.cons bzCompressInit_blk1_mach (.cons bzCompressInit_blk2_mach (.cons bzCompressInit_blk3_mach (.cons bzCompressInit_blk4_mach (.cons bzCompressInit_blk5_mach (.cons bzCompressInit_blk6_mach (.cons bzCompressInit_blk7_mach (.cons bzCompressInit_blk8_mach (.cons bzCompressInit_blk9_mach .nil)))))))))) (.cons bzCompressInit_blk10_mach (.cons bzCompressInit_blk11_mach (.cons bzCompressInit_blk12_mach (.cons bzCompressInit_blk13_mach (.cons bzCompressInit_blk14_mach (.cons bzCompressInit_blk15_mach (.cons bzCompressInit_blk16_mach (.cons bzCompressInit_blk17_mach (.cons bzCompressInit_blk18_mach (.cons bzCompressInit_blk19_mach (.cons bzCompressInit_blk20_mach .nil))))))))))))
    (ListForall2.append_zipIdx 10 (.cons bzCompressInit_blk0_lift (.cons bzCompressInit_blk1_lift (.cons bzCompressInit_blk2_lift (.cons bzCompressInit_blk3_lift (.cons bzCompressInit_blk4_lift (.cons bzCompressInit_blk5_lift (.cons bzCompressInit_blk6_lift (.cons bzCompressInit_blk7_lift (.cons bzCompressInit_blk8_lift (.cons bzCompressInit_blk9_lift .nil)))))))))) (.cons bzCompressInit_blk10_lift (.cons bzCompressInit_blk11_lift (.cons bzCompressInit_blk12_lift (.cons bzCompressInit_blk13_lift (.cons bzCompressInit_blk14_lift (.cons bzCompressInit_blk15_lift (.cons bzCompressInit_blk16_lift (.cons bzCompressInit_blk17_lift (.cons bzCompressInit_blk18_lift (.cons bzCompressInit_blk19_lift (.cons bzCompressInit_blk20_lift .nil))))))))))))

theorem bzCompressInit_all64 : bzCompressInitHints.allBlockIn64 = true := by
  decide +kernel

theorem bzCompressInit_relocs_eq : bZ2_bzCompressInitAtom.relocs = [{ offset := 0x4c, kind := .adrpHi21, target := .atom default_bzallocAtomId 0, addend := 0 }, { offset := 0x50, kind := .addLo12, target := .atom default_bzallocAtomId 0, addend := 0 }, { offset := 0x64, kind := .adrpHi21, target := .atom default_bzfreeAtomId 0, addend := 0 }, { offset := 0x68, kind := .addLo12, target := .atom default_bzfreeAtomId 0, addend := 0 }, { offset := 0x14c, kind := .call26, target := .atom init_RLAtomId 0, addend := 0 }, { offset := 0x154, kind := .call26, target := .atom prepare_new_blockAtomId 0, addend := 0 }] := rfl

-- Call/tail-call relocation offsets by target:
--   .atom init_RLAtomId 0 => [0x14c]
--   .atom prepare_new_blockAtomId 0 => [0x154]
theorem bzCompressInit_noVen (pl : LinkPlacement) {sym : TargetRef}
    (hven : ∀ off ∈ [0x14c, 0x154], pl.veneerAt bZ2_bzCompressInitAtom.id off = none) :
    ∀ r ∈ bZ2_bzCompressInitAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt bZ2_bzCompressInitAtom.id r.offset = none := by
  intro r hr hkind _
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hall : (bZ2_bzCompressInitAtom.relocs.all fun r =>
      !(r.kind == .call26 || r.kind == .jump26) || ([0x14c, 0x154].contains r.offset)) = true := by
    decide +kernel
  have hmem := List.all_eq_true.mp hall r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h] at hnot
  · exact hcon

theorem bzCompressInit_noVen_at (pl : LinkPlacement) {sym : TargetRef} (offs : List Nat)
    (hven : ∀ off ∈ offs, pl.veneerAt bZ2_bzCompressInitAtom.id off = none)
    (hoffs : (bZ2_bzCompressInitAtom.relocs.all fun r =>
      !((r.kind == .call26 || r.kind == .jump26) && (r.target == sym)) || offs.contains r.offset) = true := by decide +kernel) :
    ∀ r ∈ bZ2_bzCompressInitAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt bZ2_bzCompressInitAtom.id r.offset = none := by
  intro r hr hkind hsym
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hmem := List.all_eq_true.mp hoffs r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h, hsym] at hnot
  · exact hcon

end Bzip2ProofLib.Decomp.BZ2_bzCompressInit
