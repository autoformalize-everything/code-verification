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
# Decompiled `LowIR` + Translation Certificate for `bzWriteClose64` (`.text.BZ2_bzWriteClose64`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Bzip2ProofLib.Decomp.BZ2_bzWriteClose64

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift Bzip2ProofLib.Atoms.Bzlib

-- SymId 0: BZ2_bzCompress (2 args -> 1 rets)
-- SymId 1: BZ2_bzCompressEnd (1 args -> 1 rets)
-- SymId 2: ferror (1 args -> 1 rets)
-- SymId 3: fflush (1 args -> 1 rets)
-- SymId 4: free (1 args -> 0 rets)
-- SymId 5: fwrite (4 args -> 1 rets)

private def bzWriteClose64_blkBytes_0 : List (BitVec 8) :=
  [0xff#8, 0xc3#8, 0x01#8, 0xd1#8, 0xfd#8, 0x7b#8, 0x01#8, 0xa9#8, 0xfd#8, 0x43#8, 0x00#8, 0x91#8, 0xfc#8, 0x6f#8, 0x02#8, 0xa9#8, 0xfa#8, 0x67#8, 0x03#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x04#8, 0xa9#8, 0xf6#8, 0x57#8, 0x05#8, 0xa9#8, 0xf4#8, 0x4f#8, 0x06#8, 0xa9#8, 0x61#8, 0x07#8, 0x00#8, 0xb4#8]

@[expose] def bzWriteClose64_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .addSubImm .W64 .SUB (.sp) (.sp) 112#12 false },
      { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.Offset (.sp) 0x10#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 29#5) (.sp) 16#12 false },
      { inst := .stp .W64 (.gpr 28#5) (.gpr 27#5) (.Offset (.sp) 0x20#64) },
      { inst := .stp .W64 (.gpr 26#5) (.gpr 25#5) (.Offset (.sp) 0x30#64) },
      { inst := .stp .W64 (.gpr 24#5) (.gpr 23#5) (.Offset (.sp) 0x40#64) },
      { inst := .stp .W64 (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0x50#64) },
      { inst := .stp .W64 (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x60#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 1#5) 0xec#64 } }

private def bzWriteClose64_blkBytes_1 : List (BitVec 8) :=
  [0x88#8, 0x72#8, 0x82#8, 0x52#8, 0xf3#8, 0x03#8, 0x01#8, 0xaa#8, 0x28#8, 0x68#8, 0x68#8, 0x38#8, 0x48#8, 0x07#8, 0x00#8, 0x34#8]

@[expose] def bzWriteClose64_blk_1 : FnMachBlock :=
  { startOff := 36,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x1394#16 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 19#5) (.xzr) (.gpr 1#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.RegOffset (.gpr 1#5) (.gpr 8#5) .UXTX 0) }
    ],
    term := some { inst := .cbz .W32 false (.gpr 8#5) 0xe8#64 } }

private def bzWriteClose64_blkBytes_2 : List (BitVec 8) :=
  [0xc2#8, 0x07#8, 0x00#8, 0x34#8]

@[expose] def bzWriteClose64_blk_2 : FnMachBlock :=
  { startOff := 52,
    insts := [
    ],
    term := some { inst := .cbz .W32 false (.gpr 2#5) 0xf8#64 } }

private def bzWriteClose64_blkBytes_3 : List (BitVec 8) :=
  [0x43#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def bzWriteClose64_blk_3 : FnMachBlock :=
  { startOff := 56,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 3#5) 0x8#64 } }

private def bzWriteClose64_blkBytes_4 : List (BitVec 8) :=
  [0x7f#8, 0x00#8, 0x00#8, 0xb9#8]

@[expose] def bzWriteClose64_blk_4 : FnMachBlock :=
  { startOff := 60,
    insts := [
      { inst := .str .W32 (.xzr) (.Offset (.gpr 3#5) 0x0#64) }
    ],
    term := none }

private def bzWriteClose64_blkBytes_5 : List (BitVec 8) :=
  [0x44#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def bzWriteClose64_blk_5 : FnMachBlock :=
  { startOff := 64,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 4#5) 0x8#64 } }

private def bzWriteClose64_blkBytes_6 : List (BitVec 8) :=
  [0x9f#8, 0x00#8, 0x00#8, 0xb9#8]

@[expose] def bzWriteClose64_blk_6 : FnMachBlock :=
  { startOff := 68,
    insts := [
      { inst := .str .W32 (.xzr) (.Offset (.gpr 4#5) 0x0#64) }
    ],
    term := none }

private def bzWriteClose64_blkBytes_7 : List (BitVec 8) :=
  [0x45#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def bzWriteClose64_blk_7 : FnMachBlock :=
  { startOff := 72,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 5#5) 0x8#64 } }

private def bzWriteClose64_blkBytes_8 : List (BitVec 8) :=
  [0xbf#8, 0x00#8, 0x00#8, 0xb9#8]

@[expose] def bzWriteClose64_blk_8 : FnMachBlock :=
  { startOff := 76,
    insts := [
      { inst := .str .W32 (.xzr) (.Offset (.gpr 5#5) 0x0#64) }
    ],
    term := none }

private def bzWriteClose64_blkBytes_9 : List (BitVec 8) :=
  [0x46#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def bzWriteClose64_blk_9 : FnMachBlock :=
  { startOff := 80,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 6#5) 0x8#64 } }

private def bzWriteClose64_blkBytes_10 : List (BitVec 8) :=
  [0xdf#8, 0x00#8, 0x00#8, 0xb9#8]

@[expose] def bzWriteClose64_blk_10 : FnMachBlock :=
  { startOff := 84,
    insts := [
      { inst := .str .W32 (.xzr) (.Offset (.gpr 6#5) 0x0#64) }
    ],
    term := none }

private def bzWriteClose64_blkBytes_11 : List (BitVec 8) :=
  [0x42#8, 0x02#8, 0x00#8, 0x35#8]

@[expose] def bzWriteClose64_blk_11 : FnMachBlock :=
  { startOff := 88,
    insts := [
    ],
    term := some { inst := .cbz .W32 true (.gpr 2#5) 0x48#64 } }

private def bzWriteClose64_blkBytes_12 : List (BitVec 8) :=
  [0x68#8, 0xea#8, 0x53#8, 0xb9#8, 0xfa#8, 0x03#8, 0x03#8, 0xaa#8, 0xf8#8, 0x03#8, 0x04#8, 0xaa#8, 0xf9#8, 0x03#8, 0x05#8, 0xaa#8, 0xf6#8, 0x03#8, 0x00#8, 0xaa#8, 0xe6#8, 0x07#8, 0x00#8, 0xf9#8, 0x88#8, 0x09#8, 0x00#8, 0x34#8]

@[expose] def bzWriteClose64_blk_12 : FnMachBlock :=
  { startOff := 92,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x13e8#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 26#5) (.xzr) (.gpr 3#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 24#5) (.xzr) (.gpr 4#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 25#5) (.xzr) (.gpr 5#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 22#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .str .X64 (.gpr 6#5) (.Offset (.sp) 0x8#64) }
    ],
    term := some { inst := .cbz .W32 false (.gpr 8#5) 0x130#64 } }

private def bzWriteClose64_blkBytes_13 : List (BitVec 8) :=
  [0x74#8, 0x02#8, 0x40#8, 0xf9#8, 0xe0#8, 0x03#8, 0x14#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe6#8, 0x07#8, 0x40#8, 0xf9#8, 0xe8#8, 0x03#8, 0x00#8, 0x2a#8, 0xe0#8, 0x03#8, 0x16#8, 0xaa#8, 0xe5#8, 0x03#8, 0x19#8, 0xaa#8, 0xe4#8, 0x03#8, 0x18#8, 0xaa#8, 0xe3#8, 0x03#8, 0x1a#8, 0xaa#8, 0x68#8, 0x0c#8, 0x00#8, 0x34#8]

@[expose] def bzWriteClose64_blk_13 : FnMachBlock :=
  { startOff := 120,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 20#5) (.Offset (.gpr 19#5) 0x0#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 2 (.sym "ferror" false) 1 1 },
      { inst := .ldr .W64 .X64 false (.gpr 6#5) (.Offset (.sp) 0x8#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 8#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 22#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 5#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 4#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 3#5) (.xzr) (.gpr 26#5) .LSL 0 }
    ],
    term := some { inst := .cbz .W32 false (.gpr 8#5) 0x18c#64 } }

private def bzWriteClose64_blkBytes_14 : List (BitVec 8) :=
  [0x63#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def bzWriteClose64_blk_14 : FnMachBlock :=
  { startOff := 160,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 3#5) 0xc#64 } }

private def bzWriteClose64_blkBytes_15 : List (BitVec 8) :=
  [0x68#8, 0xa6#8, 0x53#8, 0xb9#8, 0x68#8, 0x00#8, 0x00#8, 0xb9#8]

@[expose] def bzWriteClose64_blk_15 : FnMachBlock :=
  { startOff := 164,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x13a4#64) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 3#5) 0x0#64) }
    ],
    term := none }

private def bzWriteClose64_blkBytes_16 : List (BitVec 8) :=
  [0x64#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def bzWriteClose64_blk_16 : FnMachBlock :=
  { startOff := 172,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 4#5) 0xc#64 } }

private def bzWriteClose64_blkBytes_17 : List (BitVec 8) :=
  [0x68#8, 0xaa#8, 0x53#8, 0xb9#8, 0x88#8, 0x00#8, 0x00#8, 0xb9#8]

@[expose] def bzWriteClose64_blk_17 : FnMachBlock :=
  { startOff := 176,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x13a8#64) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 4#5) 0x0#64) }
    ],
    term := none }

private def bzWriteClose64_blkBytes_18 : List (BitVec 8) :=
  [0x65#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def bzWriteClose64_blk_18 : FnMachBlock :=
  { startOff := 184,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 5#5) 0xc#64 } }

private def bzWriteClose64_blkBytes_19 : List (BitVec 8) :=
  [0x68#8, 0xbe#8, 0x53#8, 0xb9#8, 0xa8#8, 0x00#8, 0x00#8, 0xb9#8]

@[expose] def bzWriteClose64_blk_19 : FnMachBlock :=
  { startOff := 188,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x13bc#64) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 5#5) 0x0#64) }
    ],
    term := none }

private def bzWriteClose64_blkBytes_20 : List (BitVec 8) :=
  [0x66#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def bzWriteClose64_blk_20 : FnMachBlock :=
  { startOff := 196,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 6#5) 0xc#64 } }

private def bzWriteClose64_blkBytes_21 : List (BitVec 8) :=
  [0x68#8, 0xc2#8, 0x53#8, 0xb9#8, 0xc8#8, 0x00#8, 0x00#8, 0xb9#8]

@[expose] def bzWriteClose64_blk_21 : FnMachBlock :=
  { startOff := 200,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x13c0#64) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 6#5) 0x0#64) }
    ],
    term := none }

private def bzWriteClose64_blkBytes_22 : List (BitVec 8) :=
  [0x40#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def bzWriteClose64_blk_22 : FnMachBlock :=
  { startOff := 208,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 0#5) 0x8#64 } }

private def bzWriteClose64_blkBytes_23 : List (BitVec 8) :=
  [0x1f#8, 0x00#8, 0x00#8, 0xb9#8]

@[expose] def bzWriteClose64_blk_23 : FnMachBlock :=
  { startOff := 212,
    insts := [
      { inst := .str .W32 (.xzr) (.Offset (.gpr 0#5) 0x0#64) }
    ],
    term := none }

private def bzWriteClose64_blkBytes_24 : List (BitVec 8) :=
  [0x08#8, 0x73#8, 0x82#8, 0x52#8, 0x7f#8, 0xea#8, 0x13#8, 0xb9#8, 0x60#8, 0x02#8, 0x08#8, 0x8b#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xf4#8, 0x4f#8, 0x46#8, 0xa9#8, 0xf6#8, 0x57#8, 0x45#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x44#8, 0xa9#8, 0xfa#8, 0x67#8, 0x43#8, 0xa9#8, 0xfc#8, 0x6f#8, 0x42#8, 0xa9#8, 0xfd#8, 0x7b#8, 0x41#8, 0xa9#8, 0xff#8, 0xc3#8, 0x01#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def bzWriteClose64_blk_24 : FnMachBlock :=
  { startOff := 216,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x1398#16 0 },
      { inst := .str .W32 (.xzr) (.Offset (.gpr 19#5) 0x13e8#64) },
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 19#5) (.gpr 8#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym "BZ2_bzCompressEnd" false) 1 1 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .ldp .W64 false (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x60#64) },
      { inst := .ldp .W64 false (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0x50#64) },
      { inst := .ldp .W64 false (.gpr 24#5) (.gpr 23#5) (.Offset (.sp) 0x40#64) },
      { inst := .ldp .W64 false (.gpr 26#5) (.gpr 25#5) (.Offset (.sp) 0x30#64) },
      { inst := .ldp .W64 false (.gpr 28#5) (.gpr 27#5) (.Offset (.sp) 0x20#64) },
      { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.Offset (.sp) 0x10#64) },
      { inst := .addSubImm .W64 .ADD (.sp) (.sp) 112#12 false }
    ],
    term := some { inst := .b 0x0#64, reloc := .jump26 4 (.sym "free" false) 1 } }

private def bzWriteClose64_blkBytes_25 : List (BitVec 8) :=
  [0xc0#8, 0x03#8, 0x00#8, 0xb4#8]

@[expose] def bzWriteClose64_blk_25 : FnMachBlock :=
  { startOff := 268,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 0#5) 0x78#64 } }

private def bzWriteClose64_blkBytes_26 : List (BitVec 8) :=
  [0x1f#8, 0x00#8, 0x00#8, 0xb9#8, 0x1c#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def bzWriteClose64_blk_26 : FnMachBlock :=
  { startOff := 272,
    insts := [
      { inst := .str .W32 (.xzr) (.Offset (.gpr 0#5) 0x0#64) }
    ],
    term := some { inst := .b 0x70#64 } }

private def bzWriteClose64_blkBytes_27 : List (BitVec 8) :=
  [0x60#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def bzWriteClose64_blk_27 : FnMachBlock :=
  { startOff := 280,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 0#5) 0xc#64 } }

private def bzWriteClose64_blkBytes_28 : List (BitVec 8) :=
  [0x08#8, 0x00#8, 0x80#8, 0x12#8, 0x08#8, 0x00#8, 0x00#8, 0xb9#8]

@[expose] def bzWriteClose64_blk_28 : FnMachBlock :=
  { startOff := 284,
    insts := [
      { inst := .moveWide .W32 .MOVN (.gpr 8#5) 0x0#16 0 },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 0#5) 0x0#64) }
    ],
    term := none }

private def bzWriteClose64_blkBytes_29 : List (BitVec 8) :=
  [0x08#8, 0x00#8, 0x80#8, 0x12#8, 0x16#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def bzWriteClose64_blk_29 : FnMachBlock :=
  { startOff := 292,
    insts := [
      { inst := .moveWide .W32 .MOVN (.gpr 8#5) 0x0#16 0 }
    ],
    term := some { inst := .b 0x58#64 } }

private def bzWriteClose64_blkBytes_30 : List (BitVec 8) :=
  [0x68#8, 0x02#8, 0x40#8, 0xf9#8, 0xf4#8, 0x03#8, 0x00#8, 0xaa#8, 0xf5#8, 0x03#8, 0x06#8, 0xaa#8, 0xf8#8, 0x03#8, 0x05#8, 0xaa#8, 0xf6#8, 0x03#8, 0x04#8, 0xaa#8, 0xf9#8, 0x03#8, 0x03#8, 0xaa#8, 0xe0#8, 0x03#8, 0x08#8, 0xaa#8, 0xf7#8, 0x03#8, 0x02#8, 0x2a#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe2#8, 0x03#8, 0x17#8, 0x2a#8, 0xe3#8, 0x03#8, 0x19#8, 0xaa#8, 0xe4#8, 0x03#8, 0x16#8, 0xaa#8, 0xe5#8, 0x03#8, 0x18#8, 0xaa#8, 0xe6#8, 0x03#8, 0x15#8, 0xaa#8, 0xe8#8, 0x03#8, 0x00#8, 0x2a#8, 0xe0#8, 0x03#8, 0x14#8, 0xaa#8, 0x68#8, 0xf6#8, 0xff#8, 0x34#8]

@[expose] def bzWriteClose64_blk_30 : FnMachBlock :=
  { startOff := 300,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x0#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 20#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 21#5) (.xzr) (.gpr 6#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 24#5) (.xzr) (.gpr 5#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 22#5) (.xzr) (.gpr 4#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 25#5) (.xzr) (.gpr 3#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 8#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 23#5) (.xzr) (.gpr 2#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 2 (.sym "ferror" false) 1 1 },
      { inst := .logicalShift .W32 .ORR (.gpr 2#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 3#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 4#5) (.xzr) (.gpr 22#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 5#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 6#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 8#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 20#5) .LSL 0 }
    ],
    term := some { inst := .cbz .W32 false (.gpr 8#5) 0xfffffffffffffecc#64 } }

private def bzWriteClose64_blkBytes_31 : List (BitVec 8) :=
  [0x60#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def bzWriteClose64_blk_31 : FnMachBlock :=
  { startOff := 368,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 0#5) 0xc#64 } }

private def bzWriteClose64_blkBytes_32 : List (BitVec 8) :=
  [0xa8#8, 0x00#8, 0x80#8, 0x12#8, 0x08#8, 0x00#8, 0x00#8, 0xb9#8]

@[expose] def bzWriteClose64_blk_32 : FnMachBlock :=
  { startOff := 372,
    insts := [
      { inst := .moveWide .W32 .MOVN (.gpr 8#5) 0x5#16 0 },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 0#5) 0x0#64) }
    ],
    term := none }

private def bzWriteClose64_blkBytes_33 : List (BitVec 8) :=
  [0xa8#8, 0x00#8, 0x80#8, 0x12#8]

@[expose] def bzWriteClose64_blk_33 : FnMachBlock :=
  { startOff := 380,
    insts := [
      { inst := .moveWide .W32 .MOVN (.gpr 8#5) 0x5#16 0 }
    ],
    term := none }

private def bzWriteClose64_blkBytes_34 : List (BitVec 8) :=
  [0x68#8, 0xea#8, 0x13#8, 0xb9#8]

@[expose] def bzWriteClose64_blk_34 : FnMachBlock :=
  { startOff := 384,
    insts := [
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 19#5) 0x13e8#64) }
    ],
    term := none }

private def bzWriteClose64_blkBytes_35 : List (BitVec 8) :=
  [0xf4#8, 0x4f#8, 0x46#8, 0xa9#8, 0xf6#8, 0x57#8, 0x45#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x44#8, 0xa9#8, 0xfa#8, 0x67#8, 0x43#8, 0xa9#8, 0xfc#8, 0x6f#8, 0x42#8, 0xa9#8, 0xfd#8, 0x7b#8, 0x41#8, 0xa9#8, 0xff#8, 0xc3#8, 0x01#8, 0x91#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def bzWriteClose64_blk_35 : FnMachBlock :=
  { startOff := 388,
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

private def bzWriteClose64_blkBytes_36 : List (BitVec 8) :=
  [0x1b#8, 0x73#8, 0x82#8, 0x52#8, 0x7c#8, 0x22#8, 0x00#8, 0x91#8, 0x17#8, 0x71#8, 0x82#8, 0x52#8, 0x03#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def bzWriteClose64_blk_36 : FnMachBlock :=
  { startOff := 420,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 27#5) 0x1398#16 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 28#5) (.gpr 19#5) 8#12 false },
      { inst := .moveWide .W32 .MOVZ (.gpr 23#5) 0x1388#16 0 }
    ],
    term := some { inst := .b 0xc#64 } }

private def bzWriteClose64_blkBytes_37 : List (BitVec 8) :=
  [0x9f#8, 0x12#8, 0x00#8, 0x71#8, 0x00#8, 0xf6#8, 0xff#8, 0x54#8]

@[expose] def bzWriteClose64_blk_37 : FnMachBlock :=
  { startOff := 436,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 20#5) 4#12 false }
    ],
    term := some { inst := .bCond .EQ 0xfffffffffffffec0#64 } }

private def bzWriteClose64_blkBytes_38 : List (BitVec 8) :=
  [0x60#8, 0x02#8, 0x1b#8, 0x8b#8, 0x41#8, 0x00#8, 0x80#8, 0x52#8, 0x77#8, 0xba#8, 0x13#8, 0xb9#8, 0x7c#8, 0xda#8, 0x09#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xf4#8, 0x03#8, 0x00#8, 0x2a#8, 0x1f#8, 0x08#8, 0x00#8, 0x71#8, 0x0d#8, 0x04#8, 0x00#8, 0x54#8]

@[expose] def bzWriteClose64_blk_38 : FnMachBlock :=
  { startOff := 444,
    insts := [
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 19#5) (.gpr 27#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x2#16 0 },
      { inst := .str .W32 (.gpr 23#5) (.Offset (.gpr 19#5) 0x13b8#64) },
      { inst := .str .X64 (.gpr 28#5) (.Offset (.gpr 19#5) 0x13b0#64) },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym "BZ2_bzCompress" false) 2 1 },
      { inst := .logicalShift .W32 .ORR (.gpr 20#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 0#5) 2#12 false }
    ],
    term := some { inst := .bCond .LE 0x80#64 } }

private def bzWriteClose64_blkBytes_39 : List (BitVec 8) :=
  [0x68#8, 0xba#8, 0x53#8, 0xb9#8, 0x09#8, 0x7d#8, 0x03#8, 0x53#8, 0x3f#8, 0xc1#8, 0x09#8, 0x71#8, 0x68#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def bzWriteClose64_blk_39 : FnMachBlock :=
  { startOff := 476,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x13b8#64) },
      { inst := .bitfield .W32 .UBFM (.gpr 9#5) (.gpr 8#5) 3 31 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 9#5) 624#12 false }
    ],
    term := some { inst := .bCond .HI 0xffffffffffffffcc#64 } }

private def bzWriteClose64_blkBytes_40 : List (BitVec 8) :=
  [0x63#8, 0x02#8, 0x40#8, 0xf9#8, 0xf5#8, 0x02#8, 0x08#8, 0xcb#8, 0x60#8, 0x22#8, 0x00#8, 0x91#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0xe2#8, 0x03#8, 0x15#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xbf#8, 0x02#8, 0x00#8, 0x6b#8, 0x81#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def bzWriteClose64_blk_40 : FnMachBlock :=
  { startOff := 492,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 3#5) (.Offset (.gpr 19#5) 0x0#64) },
      { inst := .addSubShift .W64 .SUB (.gpr 21#5) (.gpr 23#5) (.gpr 8#5) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 19#5) 8#12 false },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x1#16 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 5 (.sym "fwrite" false) 4 1 },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 21#5) (.gpr 0#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0x10#64 } }

private def bzWriteClose64_blkBytes_41 : List (BitVec 8) :=
  [0x60#8, 0x02#8, 0x40#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x00#8, 0xfd#8, 0xff#8, 0x34#8]

@[expose] def bzWriteClose64_blk_41 : FnMachBlock :=
  { startOff := 524,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset (.gpr 19#5) 0x0#64) },
      { inst := .bl 0x0#64, reloc := .call26 2 (.sym "ferror" false) 1 1 }
    ],
    term := some { inst := .cbz .W32 false (.gpr 0#5) 0xffffffffffffffa0#64 } }

private def bzWriteClose64_blkBytes_42 : List (BitVec 8) :=
  [0x36#8, 0xfb#8, 0xff#8, 0xb4#8]

@[expose] def bzWriteClose64_blk_42 : FnMachBlock :=
  { startOff := 536,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 22#5) 0xffffffffffffff64#64 } }

private def bzWriteClose64_blkBytes_43 : List (BitVec 8) :=
  [0xa8#8, 0x00#8, 0x80#8, 0x12#8, 0xc8#8, 0x02#8, 0x00#8, 0xb9#8, 0xd6#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def bzWriteClose64_blk_43 : FnMachBlock :=
  { startOff := 540,
    insts := [
      { inst := .moveWide .W32 .MOVN (.gpr 8#5) 0x5#16 0 },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 22#5) 0x0#64) }
    ],
    term := some { inst := .b 0xffffffffffffff58#64 } }

private def bzWriteClose64_blkBytes_44 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x14#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x60#8, 0x02#8, 0x40#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe6#8, 0x07#8, 0x40#8, 0xf9#8, 0xe3#8, 0x03#8, 0x1a#8, 0xaa#8, 0xe4#8, 0x03#8, 0x18#8, 0xaa#8, 0xe5#8, 0x03#8, 0x19#8, 0xaa#8, 0xe8#8, 0x03#8, 0x00#8, 0x2a#8, 0xe0#8, 0x03#8, 0x16#8, 0xaa#8, 0x08#8, 0xf9#8, 0xff#8, 0x35#8]

@[expose] def bzWriteClose64_blk_44 : FnMachBlock :=
  { startOff := 552,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 3 (.sym "fflush" false) 1 1 },
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset (.gpr 19#5) 0x0#64) },
      { inst := .bl 0x0#64, reloc := .call26 2 (.sym "ferror" false) 1 1 },
      { inst := .ldr .W64 .X64 false (.gpr 6#5) (.Offset (.sp) 0x8#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 3#5) (.xzr) (.gpr 26#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 4#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 5#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 8#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 22#5) .LSL 0 }
    ],
    term := some { inst := .cbz .W32 true (.gpr 8#5) 0xffffffffffffff20#64 } }

private def bzWriteClose64_blkBytes_45 : List (BitVec 8) :=
  [0x93#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def bzWriteClose64_blk_45 : FnMachBlock :=
  { startOff := 596,
    insts := [
    ],
    term := some { inst := .b 0xfffffffffffffe4c#64 } }

private def bzWriteClose64_blkBytes_46 : List (BitVec 8) :=
  [0x56#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def bzWriteClose64_blk_46 : FnMachBlock :=
  { startOff := 600,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 22#5) 0x8#64 } }

private def bzWriteClose64_blkBytes_47 : List (BitVec 8) :=
  [0xd4#8, 0x02#8, 0x00#8, 0xb9#8]

@[expose] def bzWriteClose64_blk_47 : FnMachBlock :=
  { startOff := 604,
    insts := [
      { inst := .str .W32 (.gpr 20#5) (.Offset (.gpr 22#5) 0x0#64) }
    ],
    term := none }

private def bzWriteClose64_blkBytes_48 : List (BitVec 8) :=
  [0x74#8, 0xea#8, 0x13#8, 0xb9#8, 0xc8#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def bzWriteClose64_blk_48 : FnMachBlock :=
  { startOff := 608,
    insts := [
      { inst := .str .W32 (.gpr 20#5) (.Offset (.gpr 19#5) 0x13e8#64) }
    ],
    term := some { inst := .b 0xffffffffffffff20#64 } }

@[expose] def bzWriteClose64MachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [(.sym "BZ2_bzCompress" false, 2, 1), (.sym "BZ2_bzCompressEnd" false, 1, 1), (.sym "ferror" false, 1, 1), (.sym "fflush" false, 1, 1), (.sym "free" false, 1, 0), (.sym "fwrite" false, 4, 1)],
    blocks := (List.append (List.append [bzWriteClose64_blk_0, bzWriteClose64_blk_1, bzWriteClose64_blk_2, bzWriteClose64_blk_3, bzWriteClose64_blk_4, bzWriteClose64_blk_5, bzWriteClose64_blk_6, bzWriteClose64_blk_7, bzWriteClose64_blk_8, bzWriteClose64_blk_9, bzWriteClose64_blk_10, bzWriteClose64_blk_11] [bzWriteClose64_blk_12, bzWriteClose64_blk_13, bzWriteClose64_blk_14, bzWriteClose64_blk_15, bzWriteClose64_blk_16, bzWriteClose64_blk_17, bzWriteClose64_blk_18, bzWriteClose64_blk_19, bzWriteClose64_blk_20, bzWriteClose64_blk_21, bzWriteClose64_blk_22, bzWriteClose64_blk_23]) (List.append [bzWriteClose64_blk_24, bzWriteClose64_blk_25, bzWriteClose64_blk_26, bzWriteClose64_blk_27, bzWriteClose64_blk_28, bzWriteClose64_blk_29, bzWriteClose64_blk_30, bzWriteClose64_blk_31, bzWriteClose64_blk_32, bzWriteClose64_blk_33, bzWriteClose64_blk_34, bzWriteClose64_blk_35] [bzWriteClose64_blk_36, bzWriteClose64_blk_37, bzWriteClose64_blk_38, bzWriteClose64_blk_39, bzWriteClose64_blk_40, bzWriteClose64_blk_41, bzWriteClose64_blk_42, bzWriteClose64_blk_43, bzWriteClose64_blk_44, bzWriteClose64_blk_45, bzWriteClose64_blk_46, bzWriteClose64_blk_47, bzWriteClose64_blk_48])) }

@[expose] def bzWriteClose64_blockIns_c0 : List FnBlockInHint := [
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64), (.gpr 4#5, .i64), (.gpr 5#5, .i64), (.gpr 6#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 1#5, .i64), (.gpr 0#5, .i64), (.gpr 2#5, .i64), (.gpr 6#5, .i64), (.gpr 5#5, .i64), (.gpr 4#5, .i64), (.gpr 3#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 2#5, .i64), (.gpr 19#5, .i64), (.gpr 0#5, .i64), (.gpr 6#5, .i64), (.gpr 5#5, .i64), (.gpr 4#5, .i64), (.gpr 3#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 3#5, .i64), (.gpr 4#5, .i64), (.gpr 5#5, .i64), (.gpr 6#5, .i64), (.gpr 2#5, .i64), (.gpr 19#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 3#5, .i64), (.gpr 4#5, .i64), (.gpr 5#5, .i64), (.gpr 6#5, .i64), (.gpr 2#5, .i64), (.gpr 19#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 4#5, .i64), (.gpr 5#5, .i64), (.gpr 6#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64), (.gpr 19#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 4#5, .i64), (.gpr 5#5, .i64), (.gpr 6#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64), (.gpr 19#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 5#5, .i64), (.gpr 6#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64), (.gpr 19#5, .i64), (.gpr 4#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 5#5, .i64), (.gpr 6#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64), (.gpr 19#5, .i64), (.gpr 4#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 6#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64), (.gpr 19#5, .i64), (.gpr 4#5, .i64), (.gpr 5#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 6#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64), (.gpr 19#5, .i64), (.gpr 4#5, .i64), (.gpr 5#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 2#5, .i64), (.gpr 3#5, .i64), (.gpr 19#5, .i64), (.gpr 4#5, .i64), (.gpr 5#5, .i64), (.gpr 0#5, .i64), (.gpr 6#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 3#5, .i64), (.gpr 4#5, .i64), (.gpr 5#5, .i64), (.gpr 0#5, .i64), (.gpr 6#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.slot 0, .i64), (.gpr 22#5, .i64), (.gpr 25#5, .i64), (.gpr 24#5, .i64), (.gpr 26#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 3#5, .i64), (.gpr 4#5, .i64), (.gpr 19#5, .i64), (.gpr 5#5, .i64), (.gpr 6#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 3#5, .i64), (.gpr 4#5, .i64), (.gpr 5#5, .i64), (.gpr 6#5, .i64), (.gpr 0#5, .i64)], hasFlags := false }
]

@[expose] def bzWriteClose64_blockIns_c1 : List FnBlockInHint := [
  { spOff := (-112), symLocs := [(.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 4#5, .i64), (.gpr 5#5, .i64), (.gpr 19#5, .i64), (.gpr 6#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 4#5, .i64), (.gpr 5#5, .i64), (.gpr 6#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 5#5, .i64), (.gpr 6#5, .i64), (.gpr 19#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 5#5, .i64), (.gpr 6#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 6#5, .i64), (.gpr 0#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 6#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 0#5, .i64), (.gpr 6#5, .i64), (.gpr 5#5, .i64), (.gpr 4#5, .i64), (.gpr 3#5, .i64), (.gpr 2#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 19#5, .i64)], hasFlags := false }
]

@[expose] def bzWriteClose64_blockIns_c2 : List FnBlockInHint := [
  { spOff := (-112), symLocs := [(.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 22#5, .i64), (.slot 0, .i64), (.gpr 25#5, .i64), (.gpr 24#5, .i64), (.gpr 26#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.gpr 19#5, .i64), (.slot 0, .i64), (.gpr 22#5, .i64), (.gpr 25#5, .i64), (.gpr 24#5, .i64), (.gpr 26#5, .i64), (.gpr 27#5, .i64), (.gpr 23#5, .i64), (.gpr 28#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 27#5, .i64), (.gpr 23#5, .i64), (.gpr 28#5, .i64), (.gpr 22#5, .i64), (.slot 0, .i64), (.gpr 25#5, .i64), (.gpr 24#5, .i64), (.gpr 26#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 23#5, .i64), (.slot 0, .i64), (.gpr 22#5, .i64), (.gpr 25#5, .i64), (.gpr 24#5, .i64), (.gpr 26#5, .i64), (.gpr 27#5, .i64), (.gpr 28#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 23#5, .i64), (.gpr 8#5, .i64), (.gpr 22#5, .i64), (.gpr 20#5, .i64), (.slot 0, .i64), (.gpr 25#5, .i64), (.gpr 24#5, .i64), (.gpr 26#5, .i64), (.gpr 27#5, .i64), (.gpr 28#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 22#5, .i64), (.slot 0, .i64), (.gpr 25#5, .i64), (.gpr 24#5, .i64), (.gpr 26#5, .i64), (.gpr 27#5, .i64), (.gpr 23#5, .i64), (.gpr 28#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 22#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 22#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.gpr 19#5, .i64), (.slot 0, .i64), (.gpr 26#5, .i64), (.gpr 24#5, .i64), (.gpr 25#5, .i64), (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 3#5, .i64), (.gpr 4#5, .i64), (.gpr 19#5, .i64), (.gpr 5#5, .i64), (.gpr 6#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 22#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64)], hasFlags := false }
]

@[expose] def bzWriteClose64_blockIns_c3 : List FnBlockInHint := [
  { spOff := (-112), symLocs := [(.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 20#5, .i64)], hasFlags := false }
]

@[expose] def bzWriteClose64Hints : FnHints :=
  { layout := {
      frameSize := 112,
      maxCalleeStack := 0,
      regions := [.pad 0 8, .slot 0 8 8, .slot 1 16 8, .slot 2 24 8, .slot 3 32 8, .slot 4 40 8, .slot 5 48 8, .slot 6 56 8, .slot 7 64 8, .slot 8 72 8, .slot 9 80 8, .slot 10 88 8, .slot 11 96 8, .slot 12 104 8] },
    blockIns := (List.append (List.append bzWriteClose64_blockIns_c0 bzWriteClose64_blockIns_c1) (List.append bzWriteClose64_blockIns_c2 bzWriteClose64_blockIns_c3)),
    retRegs := [] }

-- Block 0 (%0=x0, %1=x1, %2=x2, %3=x3, %4=x4, %5=x5, %6=x6)
@[expose] def bzWriteClose64_ir_0 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 5) 25 [6] 1 [5, 6, 4, 0, 1, 2, 3] }

-- Block 1 (%0=x1, %1=x0, %2=x2, %3=x6, %4=x5, %5=x4, %6=x3)
@[expose] def bzWriteClose64_ir_1 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x1394#32) [],  -- %7
      .pure (.const64 0x0#64) [],  -- %8
      .pure .or64 [0, 8],  -- %9
      .pure .zext32to64 [2],  -- %10
      .pure .add64 [10, 0],  -- %11
      .load .B8 false false 0  -- %12
    ],
    term := .condBr (.eqZero32 0) 27 [11, 3] 2 [10, 3, 11, 9, 8, 7, 6] }

-- Block 2 (%0=x2, %1=x19, %2=x0, %3=x6, %4=x5, %5=x4, %6=x3)
@[expose] def bzWriteClose64_ir_2 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [6]  -- %7
    ],
    term := .condBr (.eqZero32 0) 30 [6, 5, 4, 3, 2, 1, 7] 3 [1, 2, 3, 4, 7, 6, 5] }

-- Block 3 (%0=x3, %1=x4, %2=x5, %3=x6, %4=x2, %5=x19, %6=x0)
@[expose] def bzWriteClose64_ir_3 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 6) 5 [5, 4, 3, 2, 6, 1, 0] 4 [6, 5, 4, 3, 2, 1, 0] }

-- Block 4 (%0=x3, %1=x4, %2=x5, %3=x6, %4=x2, %5=x19, %6=x0)
@[expose] def bzWriteClose64_ir_4 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %7
      .store .W32 7 0  -- effect
    ],
    term := .jump 5 [6, 5, 4, 3, 7, 2, 1] }

-- Block 5 (%0=x4, %1=x5, %2=x6, %3=x2, %4=x3, %5=x19, %6=x0)
@[expose] def bzWriteClose64_ir_5 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 6) 7 [5, 4, 3, 2, 1, 6, 0] 6 [6, 5, 4, 3, 2, 1, 0] }

-- Block 6 (%0=x4, %1=x5, %2=x6, %3=x2, %4=x3, %5=x19, %6=x0)
@[expose] def bzWriteClose64_ir_6 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %7
      .store .W32 7 0  -- effect
    ],
    term := .jump 7 [6, 5, 4, 3, 2, 7, 1] }

-- Block 7 (%0=x5, %1=x6, %2=x2, %3=x3, %4=x19, %5=x4, %6=x0)
@[expose] def bzWriteClose64_ir_7 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 6) 9 [5, 4, 3, 2, 1, 6, 0] 8 [6, 5, 4, 3, 2, 1, 0] }

-- Block 8 (%0=x5, %1=x6, %2=x2, %3=x3, %4=x19, %5=x4, %6=x0)
@[expose] def bzWriteClose64_ir_8 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %7
      .store .W32 7 0  -- effect
    ],
    term := .jump 9 [6, 5, 4, 3, 2, 7, 1] }

-- Block 9 (%0=x6, %1=x2, %2=x3, %3=x19, %4=x4, %5=x5, %6=x0)
@[expose] def bzWriteClose64_ir_9 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 6) 11 [5, 4, 3, 2, 1, 0, 6] 10 [6, 5, 4, 3, 2, 1, 0] }

-- Block 10 (%0=x6, %1=x2, %2=x3, %3=x19, %4=x4, %5=x5, %6=x0)
@[expose] def bzWriteClose64_ir_10 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %7
      .store .W32 7 0  -- effect
    ],
    term := .jump 11 [6, 5, 4, 3, 2, 1, 7] }

-- Block 11 (%0=x2, %1=x3, %2=x19, %3=x4, %4=x5, %5=x0, %6=x6)
@[expose] def bzWriteClose64_ir_11 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [6]  -- %7
    ],
    term := .condBr (.neZero32 0) 14 [6, 4, 5, 3, 1, 2] 12 [5, 6, 4, 3, 2, 1] }

-- Block 12 (%0=x19, %1=x3, %2=x4, %3=x5, %4=x0, %5=x6)
@[expose] def bzWriteClose64_ir_12 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x13e8#64) [],  -- %6
      .pure .add64 [6, 0],  -- %7
      .load .W32 false false 0,  -- %8
      .pure (.const64 0x0#64) [],  -- %9
      .pure .or64 [0, 8],  -- %10
      .pure (.const64 0x0#64) [],  -- %11
      .pure .or64 [0, 9],  -- %12
      .pure (.const64 0x0#64) [],  -- %13
      .pure .or64 [0, 10],  -- %14
      .pure (.const64 0x0#64) [],  -- %15
      .pure .or64 [0, 11]  -- %16
    ],
    term := .condBr (.eqZero32 8) 36 [16, 0, 11, 2, 4, 6] 13 [16, 11, 0, 2, 4, 6] }

-- Block 13 (%0=x19, %1=slot0, %2=x22, %3=x25, %4=x24, %5=x26)
@[expose] def bzWriteClose64_ir_13 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .X64 false true 5,  -- %6
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [0, 1],  -- %8
      .call 2 [0] 1,  -- %9
      .pure (.const32 0x0#32) [],  -- %10
      .pure .trunc64to32 [1],  -- %11
      .pure .or32 [1, 0],  -- %12
      .pure (.const64 0x0#64) [],  -- %13
      .pure .or64 [0, 11],  -- %14
      .pure (.const64 0x0#64) [],  -- %15
      .pure .or64 [0, 12],  -- %16
      .pure (.const64 0x0#64) [],  -- %17
      .pure .or64 [0, 13],  -- %18
      .pure (.const64 0x0#64) [],  -- %19
      .pure .or64 [0, 14]  -- %20
    ],
    term := .condBr (.eqZero32 8) 44 [14, 20, 19, 15, 16, 17, 18] 14 [0, 2, 20, 4, 19, 6] }

-- Block 14 (%0=x3, %1=x4, %2=x19, %3=x5, %4=x6, %5=x0)
@[expose] def bzWriteClose64_ir_14 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 5) 16 [4, 2, 3, 1, 0] 15 [3, 5, 4, 2, 1, 0] }

-- Block 15 (%0=x19, %1=x3, %2=x4, %3=x5, %4=x6, %5=x0)
@[expose] def bzWriteClose64_ir_15 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x13a4#64) [],  -- %6
      .pure .add64 [6, 0],  -- %7
      .load .W32 false false 0,  -- %8
      .store .W32 7 0  -- effect
    ],
    term := .jump 16 [6, 5, 8, 4, 3] }

-- Block 16 (%0=x4, %1=x5, %2=x19, %3=x6, %4=x0)
@[expose] def bzWriteClose64_ir_16 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 4) 18 [3, 1, 2, 0] 17 [2, 4, 3, 1, 0] }

-- Block 17 (%0=x19, %1=x4, %2=x5, %3=x6, %4=x0)
@[expose] def bzWriteClose64_ir_17 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x13a8#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .load .W32 false false 0,  -- %7
      .store .W32 6 0  -- effect
    ],
    term := .jump 18 [5, 4, 7, 3] }

-- Block 18 (%0=x5, %1=x6, %2=x19, %3=x0)
@[expose] def bzWriteClose64_ir_18 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 3) 20 [2, 0, 1] 19 [1, 3, 2, 0] }

-- Block 19 (%0=x19, %1=x5, %2=x6, %3=x0)
@[expose] def bzWriteClose64_ir_19 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x13bc#64) [],  -- %4
      .pure .add64 [4, 0],  -- %5
      .load .W32 false false 0,  -- %6
      .store .W32 5 0  -- effect
    ],
    term := .jump 20 [4, 3, 6] }

-- Block 20 (%0=x6, %1=x0, %2=x19)
@[expose] def bzWriteClose64_ir_20 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 2) 22 [1, 0] 21 [0, 2, 1] }

-- Block 21 (%0=x19, %1=x6, %2=x0)
@[expose] def bzWriteClose64_ir_21 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0x13c0#64) [],  -- %3
      .pure .add64 [3, 0],  -- %4
      .load .W32 false false 0,  -- %5
      .store .W32 4 0  -- effect
    ],
    term := .jump 22 [3, 5] }

-- Block 22 (%0=x0, %1=x19)
@[expose] def bzWriteClose64_ir_22 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 1) 24 [0] 23 [1, 0] }

-- Block 23 (%0=x0, %1=x19)
@[expose] def bzWriteClose64_ir_23 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %2
      .store .W32 2 0  -- effect
    ],
    term := .jump 24 [1] }

-- Block 24 (%0=x19)
@[expose] def bzWriteClose64_ir_24 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const32 0x1398#32) [],  -- %1
      .pure (.const64 0x13e8#64) [],  -- %2
      .pure .add64 [2, 0],  -- %3
      .pure (.const32 0x0#32) [],  -- %4
      .store .W32 1 0,  -- effect
      .pure .zext32to64 [3],  -- %5
      .pure .add64 [5, 0],  -- %6
      .call 1 [0] 1,  -- %7
      .pure (.const64 0x0#64) [],  -- %8
      .pure .or64 [0, 8]  -- %9
    ],
    term := .tailCall 4 [0] }

-- Block 25 (%0=x0)
@[expose] def bzWriteClose64_ir_25 : BasicBlock :=
  { params := [.i64],
    ops := [
    ],
    term := .condBr (.eqZero64 0) 35 [] 26 [0] }

-- Block 26 (%0=x0)
@[expose] def bzWriteClose64_ir_26 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %1
      .store .W32 1 0  -- effect
    ],
    term := .jump 35 [] }

-- Block 27 (%0=x0, %1=x19)
@[expose] def bzWriteClose64_ir_27 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 1) 29 [0] 28 [1, 0] }

-- Block 28 (%0=x0, %1=x19)
@[expose] def bzWriteClose64_ir_28 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const32 0xffffffff#32) [],  -- %2
      .store .W32 2 0  -- effect
    ],
    term := .jump 29 [1] }

-- Block 29 (%0=x19)
@[expose] def bzWriteClose64_ir_29 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const32 0xffffffff#32) [],  -- %1
      .pure .zext32to64 [0]  -- %2
    ],
    term := .jump 34 [2, 0] }

-- Block 30 (%0=x19, %1=x0, %2=x6, %3=x5, %4=x4, %5=x3, %6=x2)
@[expose] def bzWriteClose64_ir_30 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .X64 false true 6,  -- %7
      .pure (.const64 0x0#64) [],  -- %8
      .pure .or64 [0, 7],  -- %9
      .pure (.const64 0x0#64) [],  -- %10
      .pure .or64 [0, 8],  -- %11
      .pure (.const64 0x0#64) [],  -- %12
      .pure .or64 [0, 9],  -- %13
      .pure (.const64 0x0#64) [],  -- %14
      .pure .or64 [0, 10],  -- %15
      .pure (.const64 0x0#64) [],  -- %16
      .pure .or64 [0, 11],  -- %17
      .pure (.const64 0x0#64) [],  -- %18
      .pure .or64 [0, 11],  -- %19
      .pure (.const32 0x0#32) [],  -- %20
      .pure .trunc64to32 [14],  -- %21
      .pure .or32 [1, 0],  -- %22
      .call 2 [3] 1,  -- %23
      .pure (.const32 0x0#32) [],  -- %24
      .pure .or32 [0, 2],  -- %25
      .pure (.const64 0x0#64) [],  -- %26
      .pure .or64 [0, 9],  -- %27
      .pure (.const64 0x0#64) [],  -- %28
      .pure .or64 [0, 13],  -- %29
      .pure (.const64 0x0#64) [],  -- %30
      .pure .or64 [0, 17],  -- %31
      .pure (.const64 0x0#64) [],  -- %32
      .pure .or64 [0, 21],  -- %33
      .pure (.const32 0x0#32) [],  -- %34
      .pure .trunc64to32 [11],  -- %35
      .pure .or32 [1, 0],  -- %36
      .pure (.const64 0x0#64) [],  -- %37
      .pure .or64 [0, 28],  -- %38
      .pure .zext32to64 [13]  -- %39
    ],
    term := .condBr (.eqZero32 3) 3 [12, 10, 8, 6, 0, 39, 1] 31 [1, 39] }

-- Block 31 (%0=x0, %1=x19)
@[expose] def bzWriteClose64_ir_31 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 1) 33 [0] 32 [1, 0] }

-- Block 32 (%0=x0, %1=x19)
@[expose] def bzWriteClose64_ir_32 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const32 0xfffffffa#32) [],  -- %2
      .store .W32 2 0  -- effect
    ],
    term := .jump 33 [1] }

-- Block 33 (%0=x19)
@[expose] def bzWriteClose64_ir_33 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const32 0xfffffffa#32) [],  -- %1
      .pure .zext32to64 [0]  -- %2
    ],
    term := .jump 34 [2, 0] }

-- Block 34 (%0=x19, %1=x8)
@[expose] def bzWriteClose64_ir_34 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x13e8#64) [],  -- %2
      .pure .add64 [2, 0],  -- %3
      .pure .trunc64to32 [2],  -- %4
      .store .W32 1 0  -- effect
    ],
    term := .jump 35 [] }

-- Block 35 (no params)
@[expose] def bzWriteClose64_ir_35 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .ret [] }

-- Block 36 (%0=x19, %1=x22, %2=slot0, %3=x25, %4=x24, %5=x26)
@[expose] def bzWriteClose64_ir_36 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x1398#32) [],  -- %6
      .pure (.const64 0x8#64) [],  -- %7
      .pure .add64 [7, 0],  -- %8
      .pure (.const32 0x1388#32) [],  -- %9
      .pure .zext32to64 [3],  -- %10
      .pure .zext32to64 [1]  -- %11
    ],
    term := .jump 38 [11, 1, 0, 3, 10, 9, 8, 7, 6] }

-- Block 37 (%0=x20, %1=x19, %2=slot0, %3=x22, %4=x25, %5=x24, %6=x26, %7=x27, %8=x23, %9=x28)
@[expose] def bzWriteClose64_ir_37 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [9],  -- %10
      .pure (.const32 0x4#32) [],  -- %11
      .pure .sub32 [1, 0],  -- %12
      .pure .subFlags32 [2, 1]  -- %13
    ],
    term := .condBr (.flags .EQ 0) 13 [12, 11, 10, 9, 8, 7] 38 [12, 6, 5, 4, 10, 11, 9, 8, 7] }

-- Block 38 (%0=x19, %1=x27, %2=x23, %3=x28, %4=x22, %5=slot0, %6=x25, %7=x24, %8=x26)
@[expose] def bzWriteClose64_ir_38 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .add64 [8, 7],  -- %9
      .pure (.const32 0x2#32) [],  -- %10
      .pure (.const64 0x13b8#64) [],  -- %11
      .pure .add64 [11, 0],  -- %12
      .pure .trunc64to32 [10],  -- %13
      .store .W32 1 0,  -- effect
      .pure (.const64 0x13b0#64) [],  -- %14
      .pure .add64 [14, 0],  -- %15
      .store .X64 0 12,  -- effect
      .pure .zext32to64 [5],  -- %16
      .call 0 [7, 0] 1,  -- %17
      .pure (.const32 0x0#32) [],  -- %18
      .pure .trunc64to32 [1],  -- %19
      .pure .or32 [1, 0],  -- %20
      .pure .trunc64to32 [3],  -- %21
      .pure (.const32 0x2#32) [],  -- %22
      .pure .sub32 [1, 0],  -- %23
      .pure .subFlags32 [2, 1],  -- %24
      .pure .zext32to64 [4],  -- %25
      .pure .zext32to64 [5]  -- %26
    ],
    term := .condBr (.flags .LE 2) 46 [22, 26, 1] 39 [26, 0, 24, 21, 22, 20, 19, 18, 25, 23] }

-- Block 39 (%0=x19, %1=x20, %2=x23, %3=slot0, %4=x22, %5=x25, %6=x24, %7=x26, %8=x27, %9=x28)
@[expose] def bzWriteClose64_ir_39 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x13b8#64) [],  -- %10
      .pure .add64 [10, 0],  -- %11
      .load .W32 false false 0,  -- %12
      .pure (.lsr32Imm 3) [0],  -- %13
      .pure (.const32 0x270#32) [],  -- %14
      .pure .sub32 [1, 0],  -- %15
      .pure .subFlags32 [2, 1],  -- %16
      .pure .zext32to64 [4]  -- %17
    ],
    term := .condBr (.flags .HI 1) 37 [16, 17, 14, 13, 12, 11, 10, 9, 15, 8] 40 [17, 15, 0, 13, 16, 14, 12, 11, 10, 9, 8] }

-- Block 40 (%0=x19, %1=x23, %2=x8, %3=x22, %4=x20, %5=slot0, %6=x25, %7=x24, %8=x26, %9=x27, %10=x28)
@[expose] def bzWriteClose64_ir_40 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .X64 false true 10,  -- %11
      .pure .sub64 [10, 9],  -- %12
      .pure (.const64 0x8#64) [],  -- %13
      .pure .add64 [13, 0],  -- %14
      .pure (.const32 0x1#32) [],  -- %15
      .pure (.const64 0x0#64) [],  -- %16
      .pure .or64 [0, 4],  -- %17
      .pure .zext32to64 [2],  -- %18
      .call 5 [4, 0, 1, 7] 1,  -- %19
      .pure .trunc64to32 [7],  -- %20
      .pure .trunc64to32 [1],  -- %21
      .pure .sub32 [1, 0],  -- %22
      .pure .subFlags32 [2, 1]  -- %23
    ],
    term := .condBr (.flags .NE 0) 42 [20, 23] 41 [23, 19, 20, 18, 17, 16, 15, 14, 22, 13] }

-- Block 41 (%0=x19, %1=x20, %2=x22, %3=slot0, %4=x25, %5=x24, %6=x26, %7=x27, %8=x23, %9=x28)
@[expose] def bzWriteClose64_ir_41 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .X64 false true 9,  -- %10
      .call 2 [0] 1,  -- %11
      .pure .trunc64to32 [0]  -- %12
    ],
    term := .condBr (.eqZero32 0) 37 [11, 12, 9, 10, 8, 7, 6, 5, 4, 3] 42 [10, 12] }

-- Block 42 (%0=x22, %1=x19)
@[expose] def bzWriteClose64_ir_42 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 1) 33 [0] 43 [1, 0] }

-- Block 43 (%0=x22, %1=x19)
@[expose] def bzWriteClose64_ir_43 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const32 0xfffffffa#32) [],  -- %2
      .store .W32 2 0  -- effect
    ],
    term := .jump 33 [1] }

-- Block 44 (%0=x20, %1=x19, %2=slot0, %3=x26, %4=x24, %5=x25, %6=x22)
@[expose] def bzWriteClose64_ir_44 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [0, 7],  -- %8
      .call 3 [0] 1,  -- %9
      .load .X64 false true 8,  -- %10
      .call 2 [0] 1,  -- %11
      .pure (.const64 0x0#64) [],  -- %12
      .pure .or64 [0, 9],  -- %13
      .pure (.const64 0x0#64) [],  -- %14
      .pure .or64 [0, 10],  -- %15
      .pure (.const64 0x0#64) [],  -- %16
      .pure .or64 [0, 11],  -- %17
      .pure (.const32 0x0#32) [],  -- %18
      .pure .trunc64to32 [7],  -- %19
      .pure .or32 [1, 0],  -- %20
      .pure (.const64 0x0#64) [],  -- %21
      .pure .or64 [0, 15]  -- %22
    ],
    term := .condBr (.neZero32 2) 31 [0, 21] 45 [9, 7, 21, 5, 20, 0] }

-- Block 45 (%0=x3, %1=x4, %2=x19, %3=x5, %4=x6, %5=x0)
@[expose] def bzWriteClose64_ir_45 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .jump 14 [5, 4, 3, 2, 1, 0] }

-- Block 46 (%0=x22, %1=x19, %2=x20)
@[expose] def bzWriteClose64_ir_46 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 2) 48 [1, 0] 47 [2, 0, 1] }

-- Block 47 (%0=x22, %1=x20, %2=x19)
@[expose] def bzWriteClose64_ir_47 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [1],  -- %3
      .store .W32 3 0  -- effect
    ],
    term := .jump 48 [1, 2] }

-- Block 48 (%0=x19, %1=x20)
@[expose] def bzWriteClose64_ir_48 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x13e8#64) [],  -- %2
      .pure .add64 [2, 0],  -- %3
      .pure .trunc64to32 [2],  -- %4
      .store .W32 1 0  -- effect
    ],
    term := .jump 35 [] }

@[expose] def bzWriteClose64IR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    retTys := [],
    allocas := [],
    blocks := (List.append (List.append [bzWriteClose64_ir_0, bzWriteClose64_ir_1, bzWriteClose64_ir_2, bzWriteClose64_ir_3, bzWriteClose64_ir_4, bzWriteClose64_ir_5, bzWriteClose64_ir_6, bzWriteClose64_ir_7, bzWriteClose64_ir_8, bzWriteClose64_ir_9, bzWriteClose64_ir_10, bzWriteClose64_ir_11] [bzWriteClose64_ir_12, bzWriteClose64_ir_13, bzWriteClose64_ir_14, bzWriteClose64_ir_15, bzWriteClose64_ir_16, bzWriteClose64_ir_17, bzWriteClose64_ir_18, bzWriteClose64_ir_19, bzWriteClose64_ir_20, bzWriteClose64_ir_21, bzWriteClose64_ir_22, bzWriteClose64_ir_23]) (List.append [bzWriteClose64_ir_24, bzWriteClose64_ir_25, bzWriteClose64_ir_26, bzWriteClose64_ir_27, bzWriteClose64_ir_28, bzWriteClose64_ir_29, bzWriteClose64_ir_30, bzWriteClose64_ir_31, bzWriteClose64_ir_32, bzWriteClose64_ir_33, bzWriteClose64_ir_34, bzWriteClose64_ir_35] [bzWriteClose64_ir_36, bzWriteClose64_ir_37, bzWriteClose64_ir_38, bzWriteClose64_ir_39, bzWriteClose64_ir_40, bzWriteClose64_ir_41, bzWriteClose64_ir_42, bzWriteClose64_ir_43, bzWriteClose64_ir_44, bzWriteClose64_ir_45, bzWriteClose64_ir_46, bzWriteClose64_ir_47, bzWriteClose64_ir_48])) }

private def bzWriteClose64BlockOffs : List Nat := (List.append (List.append [0, 36, 52, 56, 60, 64, 68, 72, 76, 80, 84, 88] [92, 120, 160, 164, 172, 176, 184, 188, 196, 200, 208, 212]) (List.append [216, 268, 272, 280, 284, 292, 300, 368, 372, 380, 384, 388] [420, 436, 444, 476, 492, 524, 536, 540, 552, 596, 600, 604, 608]))

private def bzWriteClose64Chunks : List (List (BitVec 8) × List (BitVec 8)) :=
  (List.append (List.append [([], bzWriteClose64_blkBytes_0), ([], bzWriteClose64_blkBytes_1), ([], bzWriteClose64_blkBytes_2), ([], bzWriteClose64_blkBytes_3), ([], bzWriteClose64_blkBytes_4), ([], bzWriteClose64_blkBytes_5), ([], bzWriteClose64_blkBytes_6), ([], bzWriteClose64_blkBytes_7), ([], bzWriteClose64_blkBytes_8), ([], bzWriteClose64_blkBytes_9), ([], bzWriteClose64_blkBytes_10), ([], bzWriteClose64_blkBytes_11)] [([], bzWriteClose64_blkBytes_12), ([], bzWriteClose64_blkBytes_13), ([], bzWriteClose64_blkBytes_14), ([], bzWriteClose64_blkBytes_15), ([], bzWriteClose64_blkBytes_16), ([], bzWriteClose64_blkBytes_17), ([], bzWriteClose64_blkBytes_18), ([], bzWriteClose64_blkBytes_19), ([], bzWriteClose64_blkBytes_20), ([], bzWriteClose64_blkBytes_21), ([], bzWriteClose64_blkBytes_22), ([], bzWriteClose64_blkBytes_23)]) (List.append [([], bzWriteClose64_blkBytes_24), ([], bzWriteClose64_blkBytes_25), ([], bzWriteClose64_blkBytes_26), ([], bzWriteClose64_blkBytes_27), ([], bzWriteClose64_blkBytes_28), ([], bzWriteClose64_blkBytes_29), ([], bzWriteClose64_blkBytes_30), ([], bzWriteClose64_blkBytes_31), ([], bzWriteClose64_blkBytes_32), ([], bzWriteClose64_blkBytes_33), ([], bzWriteClose64_blkBytes_34), ([], bzWriteClose64_blkBytes_35)] [([], bzWriteClose64_blkBytes_36), ([], bzWriteClose64_blkBytes_37), ([], bzWriteClose64_blkBytes_38), ([], bzWriteClose64_blkBytes_39), ([], bzWriteClose64_blkBytes_40), ([], bzWriteClose64_blkBytes_41), ([], bzWriteClose64_blkBytes_42), ([], bzWriteClose64_blkBytes_43), ([], bzWriteClose64_blkBytes_44), ([], bzWriteClose64_blkBytes_45), ([], bzWriteClose64_blkBytes_46), ([], bzWriteClose64_blkBytes_47), ([], bzWriteClose64_blkBytes_48)]))

private def bzWriteClose64Tail : List (BitVec 8) := []

private theorem bzWriteClose64_meta_ok :
    checkFnCertMeta bZ2_bzWriteClose64Atom bzWriteClose64MachCFG bzWriteClose64Hints bzWriteClose64IR bzWriteClose64Chunks bzWriteClose64Tail bzWriteClose64BlockOffs = true := by
  decide +kernel

private theorem bzWriteClose64_blk0_mach :
    checkFnMachBlockBytes bZ2_bzWriteClose64Atom.relocs bzWriteClose64_blkBytes_0 bzWriteClose64_blk_0 = true := by
  decide +kernel
private theorem bzWriteClose64_blk0_lift :
    (liftFnBlockFast bzWriteClose64BlockOffs bzWriteClose64Hints 0 bzWriteClose64_blk_0 == some bzWriteClose64_ir_0) = true := by
  decide +kernel
private theorem bzWriteClose64_blk1_mach :
    checkFnMachBlockBytes bZ2_bzWriteClose64Atom.relocs bzWriteClose64_blkBytes_1 bzWriteClose64_blk_1 = true := by
  decide +kernel
private theorem bzWriteClose64_blk1_lift :
    (liftFnBlockFast bzWriteClose64BlockOffs bzWriteClose64Hints 1 bzWriteClose64_blk_1 == some bzWriteClose64_ir_1) = true := by
  decide +kernel
private theorem bzWriteClose64_blk2_mach :
    checkFnMachBlockBytes bZ2_bzWriteClose64Atom.relocs bzWriteClose64_blkBytes_2 bzWriteClose64_blk_2 = true := by
  decide +kernel
private theorem bzWriteClose64_blk2_lift :
    (liftFnBlockFast bzWriteClose64BlockOffs bzWriteClose64Hints 2 bzWriteClose64_blk_2 == some bzWriteClose64_ir_2) = true := by
  decide +kernel
private theorem bzWriteClose64_blk3_mach :
    checkFnMachBlockBytes bZ2_bzWriteClose64Atom.relocs bzWriteClose64_blkBytes_3 bzWriteClose64_blk_3 = true := by
  decide +kernel
private theorem bzWriteClose64_blk3_lift :
    (liftFnBlockFast bzWriteClose64BlockOffs bzWriteClose64Hints 3 bzWriteClose64_blk_3 == some bzWriteClose64_ir_3) = true := by
  decide +kernel
private theorem bzWriteClose64_blk4_mach :
    checkFnMachBlockBytes bZ2_bzWriteClose64Atom.relocs bzWriteClose64_blkBytes_4 bzWriteClose64_blk_4 = true := by
  decide +kernel
private theorem bzWriteClose64_blk4_lift :
    (liftFnBlockFast bzWriteClose64BlockOffs bzWriteClose64Hints 4 bzWriteClose64_blk_4 == some bzWriteClose64_ir_4) = true := by
  decide +kernel
private theorem bzWriteClose64_blk5_mach :
    checkFnMachBlockBytes bZ2_bzWriteClose64Atom.relocs bzWriteClose64_blkBytes_5 bzWriteClose64_blk_5 = true := by
  decide +kernel
private theorem bzWriteClose64_blk5_lift :
    (liftFnBlockFast bzWriteClose64BlockOffs bzWriteClose64Hints 5 bzWriteClose64_blk_5 == some bzWriteClose64_ir_5) = true := by
  decide +kernel
private theorem bzWriteClose64_blk6_mach :
    checkFnMachBlockBytes bZ2_bzWriteClose64Atom.relocs bzWriteClose64_blkBytes_6 bzWriteClose64_blk_6 = true := by
  decide +kernel
private theorem bzWriteClose64_blk6_lift :
    (liftFnBlockFast bzWriteClose64BlockOffs bzWriteClose64Hints 6 bzWriteClose64_blk_6 == some bzWriteClose64_ir_6) = true := by
  decide +kernel
private theorem bzWriteClose64_blk7_mach :
    checkFnMachBlockBytes bZ2_bzWriteClose64Atom.relocs bzWriteClose64_blkBytes_7 bzWriteClose64_blk_7 = true := by
  decide +kernel
private theorem bzWriteClose64_blk7_lift :
    (liftFnBlockFast bzWriteClose64BlockOffs bzWriteClose64Hints 7 bzWriteClose64_blk_7 == some bzWriteClose64_ir_7) = true := by
  decide +kernel
private theorem bzWriteClose64_blk8_mach :
    checkFnMachBlockBytes bZ2_bzWriteClose64Atom.relocs bzWriteClose64_blkBytes_8 bzWriteClose64_blk_8 = true := by
  decide +kernel
private theorem bzWriteClose64_blk8_lift :
    (liftFnBlockFast bzWriteClose64BlockOffs bzWriteClose64Hints 8 bzWriteClose64_blk_8 == some bzWriteClose64_ir_8) = true := by
  decide +kernel
private theorem bzWriteClose64_blk9_mach :
    checkFnMachBlockBytes bZ2_bzWriteClose64Atom.relocs bzWriteClose64_blkBytes_9 bzWriteClose64_blk_9 = true := by
  decide +kernel
private theorem bzWriteClose64_blk9_lift :
    (liftFnBlockFast bzWriteClose64BlockOffs bzWriteClose64Hints 9 bzWriteClose64_blk_9 == some bzWriteClose64_ir_9) = true := by
  decide +kernel
private theorem bzWriteClose64_blk10_mach :
    checkFnMachBlockBytes bZ2_bzWriteClose64Atom.relocs bzWriteClose64_blkBytes_10 bzWriteClose64_blk_10 = true := by
  decide +kernel
private theorem bzWriteClose64_blk10_lift :
    (liftFnBlockFast bzWriteClose64BlockOffs bzWriteClose64Hints 10 bzWriteClose64_blk_10 == some bzWriteClose64_ir_10) = true := by
  decide +kernel
private theorem bzWriteClose64_blk11_mach :
    checkFnMachBlockBytes bZ2_bzWriteClose64Atom.relocs bzWriteClose64_blkBytes_11 bzWriteClose64_blk_11 = true := by
  decide +kernel
private theorem bzWriteClose64_blk11_lift :
    (liftFnBlockFast bzWriteClose64BlockOffs bzWriteClose64Hints 11 bzWriteClose64_blk_11 == some bzWriteClose64_ir_11) = true := by
  decide +kernel
private theorem bzWriteClose64_blk12_mach :
    checkFnMachBlockBytes bZ2_bzWriteClose64Atom.relocs bzWriteClose64_blkBytes_12 bzWriteClose64_blk_12 = true := by
  decide +kernel
private theorem bzWriteClose64_blk12_lift :
    (liftFnBlockFast bzWriteClose64BlockOffs bzWriteClose64Hints 12 bzWriteClose64_blk_12 == some bzWriteClose64_ir_12) = true := by
  decide +kernel
private theorem bzWriteClose64_blk13_mach :
    checkFnMachBlockBytes bZ2_bzWriteClose64Atom.relocs bzWriteClose64_blkBytes_13 bzWriteClose64_blk_13 = true := by
  decide +kernel
private theorem bzWriteClose64_blk13_lift :
    (liftFnBlockFast bzWriteClose64BlockOffs bzWriteClose64Hints 13 bzWriteClose64_blk_13 == some bzWriteClose64_ir_13) = true := by
  decide +kernel
private theorem bzWriteClose64_blk14_mach :
    checkFnMachBlockBytes bZ2_bzWriteClose64Atom.relocs bzWriteClose64_blkBytes_14 bzWriteClose64_blk_14 = true := by
  decide +kernel
private theorem bzWriteClose64_blk14_lift :
    (liftFnBlockFast bzWriteClose64BlockOffs bzWriteClose64Hints 14 bzWriteClose64_blk_14 == some bzWriteClose64_ir_14) = true := by
  decide +kernel
private theorem bzWriteClose64_blk15_mach :
    checkFnMachBlockBytes bZ2_bzWriteClose64Atom.relocs bzWriteClose64_blkBytes_15 bzWriteClose64_blk_15 = true := by
  decide +kernel
private theorem bzWriteClose64_blk15_lift :
    (liftFnBlockFast bzWriteClose64BlockOffs bzWriteClose64Hints 15 bzWriteClose64_blk_15 == some bzWriteClose64_ir_15) = true := by
  decide +kernel
private theorem bzWriteClose64_blk16_mach :
    checkFnMachBlockBytes bZ2_bzWriteClose64Atom.relocs bzWriteClose64_blkBytes_16 bzWriteClose64_blk_16 = true := by
  decide +kernel
private theorem bzWriteClose64_blk16_lift :
    (liftFnBlockFast bzWriteClose64BlockOffs bzWriteClose64Hints 16 bzWriteClose64_blk_16 == some bzWriteClose64_ir_16) = true := by
  decide +kernel
private theorem bzWriteClose64_blk17_mach :
    checkFnMachBlockBytes bZ2_bzWriteClose64Atom.relocs bzWriteClose64_blkBytes_17 bzWriteClose64_blk_17 = true := by
  decide +kernel
private theorem bzWriteClose64_blk17_lift :
    (liftFnBlockFast bzWriteClose64BlockOffs bzWriteClose64Hints 17 bzWriteClose64_blk_17 == some bzWriteClose64_ir_17) = true := by
  decide +kernel
private theorem bzWriteClose64_blk18_mach :
    checkFnMachBlockBytes bZ2_bzWriteClose64Atom.relocs bzWriteClose64_blkBytes_18 bzWriteClose64_blk_18 = true := by
  decide +kernel
private theorem bzWriteClose64_blk18_lift :
    (liftFnBlockFast bzWriteClose64BlockOffs bzWriteClose64Hints 18 bzWriteClose64_blk_18 == some bzWriteClose64_ir_18) = true := by
  decide +kernel
private theorem bzWriteClose64_blk19_mach :
    checkFnMachBlockBytes bZ2_bzWriteClose64Atom.relocs bzWriteClose64_blkBytes_19 bzWriteClose64_blk_19 = true := by
  decide +kernel
private theorem bzWriteClose64_blk19_lift :
    (liftFnBlockFast bzWriteClose64BlockOffs bzWriteClose64Hints 19 bzWriteClose64_blk_19 == some bzWriteClose64_ir_19) = true := by
  decide +kernel
private theorem bzWriteClose64_blk20_mach :
    checkFnMachBlockBytes bZ2_bzWriteClose64Atom.relocs bzWriteClose64_blkBytes_20 bzWriteClose64_blk_20 = true := by
  decide +kernel
private theorem bzWriteClose64_blk20_lift :
    (liftFnBlockFast bzWriteClose64BlockOffs bzWriteClose64Hints 20 bzWriteClose64_blk_20 == some bzWriteClose64_ir_20) = true := by
  decide +kernel
private theorem bzWriteClose64_blk21_mach :
    checkFnMachBlockBytes bZ2_bzWriteClose64Atom.relocs bzWriteClose64_blkBytes_21 bzWriteClose64_blk_21 = true := by
  decide +kernel
private theorem bzWriteClose64_blk21_lift :
    (liftFnBlockFast bzWriteClose64BlockOffs bzWriteClose64Hints 21 bzWriteClose64_blk_21 == some bzWriteClose64_ir_21) = true := by
  decide +kernel
private theorem bzWriteClose64_blk22_mach :
    checkFnMachBlockBytes bZ2_bzWriteClose64Atom.relocs bzWriteClose64_blkBytes_22 bzWriteClose64_blk_22 = true := by
  decide +kernel
private theorem bzWriteClose64_blk22_lift :
    (liftFnBlockFast bzWriteClose64BlockOffs bzWriteClose64Hints 22 bzWriteClose64_blk_22 == some bzWriteClose64_ir_22) = true := by
  decide +kernel
private theorem bzWriteClose64_blk23_mach :
    checkFnMachBlockBytes bZ2_bzWriteClose64Atom.relocs bzWriteClose64_blkBytes_23 bzWriteClose64_blk_23 = true := by
  decide +kernel
private theorem bzWriteClose64_blk23_lift :
    (liftFnBlockFast bzWriteClose64BlockOffs bzWriteClose64Hints 23 bzWriteClose64_blk_23 == some bzWriteClose64_ir_23) = true := by
  decide +kernel
private theorem bzWriteClose64_blk24_mach :
    checkFnMachBlockBytes bZ2_bzWriteClose64Atom.relocs bzWriteClose64_blkBytes_24 bzWriteClose64_blk_24 = true := by
  decide +kernel
private theorem bzWriteClose64_blk24_lift :
    (liftFnBlockFast bzWriteClose64BlockOffs bzWriteClose64Hints 24 bzWriteClose64_blk_24 == some bzWriteClose64_ir_24) = true := by
  decide +kernel
private theorem bzWriteClose64_blk25_mach :
    checkFnMachBlockBytes bZ2_bzWriteClose64Atom.relocs bzWriteClose64_blkBytes_25 bzWriteClose64_blk_25 = true := by
  decide +kernel
private theorem bzWriteClose64_blk25_lift :
    (liftFnBlockFast bzWriteClose64BlockOffs bzWriteClose64Hints 25 bzWriteClose64_blk_25 == some bzWriteClose64_ir_25) = true := by
  decide +kernel
private theorem bzWriteClose64_blk26_mach :
    checkFnMachBlockBytes bZ2_bzWriteClose64Atom.relocs bzWriteClose64_blkBytes_26 bzWriteClose64_blk_26 = true := by
  decide +kernel
private theorem bzWriteClose64_blk26_lift :
    (liftFnBlockFast bzWriteClose64BlockOffs bzWriteClose64Hints 26 bzWriteClose64_blk_26 == some bzWriteClose64_ir_26) = true := by
  decide +kernel
private theorem bzWriteClose64_blk27_mach :
    checkFnMachBlockBytes bZ2_bzWriteClose64Atom.relocs bzWriteClose64_blkBytes_27 bzWriteClose64_blk_27 = true := by
  decide +kernel
private theorem bzWriteClose64_blk27_lift :
    (liftFnBlockFast bzWriteClose64BlockOffs bzWriteClose64Hints 27 bzWriteClose64_blk_27 == some bzWriteClose64_ir_27) = true := by
  decide +kernel
private theorem bzWriteClose64_blk28_mach :
    checkFnMachBlockBytes bZ2_bzWriteClose64Atom.relocs bzWriteClose64_blkBytes_28 bzWriteClose64_blk_28 = true := by
  decide +kernel
private theorem bzWriteClose64_blk28_lift :
    (liftFnBlockFast bzWriteClose64BlockOffs bzWriteClose64Hints 28 bzWriteClose64_blk_28 == some bzWriteClose64_ir_28) = true := by
  decide +kernel
private theorem bzWriteClose64_blk29_mach :
    checkFnMachBlockBytes bZ2_bzWriteClose64Atom.relocs bzWriteClose64_blkBytes_29 bzWriteClose64_blk_29 = true := by
  decide +kernel
private theorem bzWriteClose64_blk29_lift :
    (liftFnBlockFast bzWriteClose64BlockOffs bzWriteClose64Hints 29 bzWriteClose64_blk_29 == some bzWriteClose64_ir_29) = true := by
  decide +kernel
private theorem bzWriteClose64_blk30_mach :
    checkFnMachBlockBytes bZ2_bzWriteClose64Atom.relocs bzWriteClose64_blkBytes_30 bzWriteClose64_blk_30 = true := by
  decide +kernel
private theorem bzWriteClose64_blk30_lift :
    (liftFnBlockFast bzWriteClose64BlockOffs bzWriteClose64Hints 30 bzWriteClose64_blk_30 == some bzWriteClose64_ir_30) = true := by
  decide +kernel
private theorem bzWriteClose64_blk31_mach :
    checkFnMachBlockBytes bZ2_bzWriteClose64Atom.relocs bzWriteClose64_blkBytes_31 bzWriteClose64_blk_31 = true := by
  decide +kernel
private theorem bzWriteClose64_blk31_lift :
    (liftFnBlockFast bzWriteClose64BlockOffs bzWriteClose64Hints 31 bzWriteClose64_blk_31 == some bzWriteClose64_ir_31) = true := by
  decide +kernel
private theorem bzWriteClose64_blk32_mach :
    checkFnMachBlockBytes bZ2_bzWriteClose64Atom.relocs bzWriteClose64_blkBytes_32 bzWriteClose64_blk_32 = true := by
  decide +kernel
private theorem bzWriteClose64_blk32_lift :
    (liftFnBlockFast bzWriteClose64BlockOffs bzWriteClose64Hints 32 bzWriteClose64_blk_32 == some bzWriteClose64_ir_32) = true := by
  decide +kernel
private theorem bzWriteClose64_blk33_mach :
    checkFnMachBlockBytes bZ2_bzWriteClose64Atom.relocs bzWriteClose64_blkBytes_33 bzWriteClose64_blk_33 = true := by
  decide +kernel
private theorem bzWriteClose64_blk33_lift :
    (liftFnBlockFast bzWriteClose64BlockOffs bzWriteClose64Hints 33 bzWriteClose64_blk_33 == some bzWriteClose64_ir_33) = true := by
  decide +kernel
private theorem bzWriteClose64_blk34_mach :
    checkFnMachBlockBytes bZ2_bzWriteClose64Atom.relocs bzWriteClose64_blkBytes_34 bzWriteClose64_blk_34 = true := by
  decide +kernel
private theorem bzWriteClose64_blk34_lift :
    (liftFnBlockFast bzWriteClose64BlockOffs bzWriteClose64Hints 34 bzWriteClose64_blk_34 == some bzWriteClose64_ir_34) = true := by
  decide +kernel
private theorem bzWriteClose64_blk35_mach :
    checkFnMachBlockBytes bZ2_bzWriteClose64Atom.relocs bzWriteClose64_blkBytes_35 bzWriteClose64_blk_35 = true := by
  decide +kernel
private theorem bzWriteClose64_blk35_lift :
    (liftFnBlockFast bzWriteClose64BlockOffs bzWriteClose64Hints 35 bzWriteClose64_blk_35 == some bzWriteClose64_ir_35) = true := by
  decide +kernel
private theorem bzWriteClose64_blk36_mach :
    checkFnMachBlockBytes bZ2_bzWriteClose64Atom.relocs bzWriteClose64_blkBytes_36 bzWriteClose64_blk_36 = true := by
  decide +kernel
private theorem bzWriteClose64_blk36_lift :
    (liftFnBlockFast bzWriteClose64BlockOffs bzWriteClose64Hints 36 bzWriteClose64_blk_36 == some bzWriteClose64_ir_36) = true := by
  decide +kernel
private theorem bzWriteClose64_blk37_mach :
    checkFnMachBlockBytes bZ2_bzWriteClose64Atom.relocs bzWriteClose64_blkBytes_37 bzWriteClose64_blk_37 = true := by
  decide +kernel
private theorem bzWriteClose64_blk37_lift :
    (liftFnBlockFast bzWriteClose64BlockOffs bzWriteClose64Hints 37 bzWriteClose64_blk_37 == some bzWriteClose64_ir_37) = true := by
  decide +kernel
private theorem bzWriteClose64_blk38_mach :
    checkFnMachBlockBytes bZ2_bzWriteClose64Atom.relocs bzWriteClose64_blkBytes_38 bzWriteClose64_blk_38 = true := by
  decide +kernel
private theorem bzWriteClose64_blk38_lift :
    (liftFnBlockFast bzWriteClose64BlockOffs bzWriteClose64Hints 38 bzWriteClose64_blk_38 == some bzWriteClose64_ir_38) = true := by
  decide +kernel
private theorem bzWriteClose64_blk39_mach :
    checkFnMachBlockBytes bZ2_bzWriteClose64Atom.relocs bzWriteClose64_blkBytes_39 bzWriteClose64_blk_39 = true := by
  decide +kernel
private theorem bzWriteClose64_blk39_lift :
    (liftFnBlockFast bzWriteClose64BlockOffs bzWriteClose64Hints 39 bzWriteClose64_blk_39 == some bzWriteClose64_ir_39) = true := by
  decide +kernel
private theorem bzWriteClose64_blk40_mach :
    checkFnMachBlockBytes bZ2_bzWriteClose64Atom.relocs bzWriteClose64_blkBytes_40 bzWriteClose64_blk_40 = true := by
  decide +kernel
private theorem bzWriteClose64_blk40_lift :
    (liftFnBlockFast bzWriteClose64BlockOffs bzWriteClose64Hints 40 bzWriteClose64_blk_40 == some bzWriteClose64_ir_40) = true := by
  decide +kernel
private theorem bzWriteClose64_blk41_mach :
    checkFnMachBlockBytes bZ2_bzWriteClose64Atom.relocs bzWriteClose64_blkBytes_41 bzWriteClose64_blk_41 = true := by
  decide +kernel
private theorem bzWriteClose64_blk41_lift :
    (liftFnBlockFast bzWriteClose64BlockOffs bzWriteClose64Hints 41 bzWriteClose64_blk_41 == some bzWriteClose64_ir_41) = true := by
  decide +kernel
private theorem bzWriteClose64_blk42_mach :
    checkFnMachBlockBytes bZ2_bzWriteClose64Atom.relocs bzWriteClose64_blkBytes_42 bzWriteClose64_blk_42 = true := by
  decide +kernel
private theorem bzWriteClose64_blk42_lift :
    (liftFnBlockFast bzWriteClose64BlockOffs bzWriteClose64Hints 42 bzWriteClose64_blk_42 == some bzWriteClose64_ir_42) = true := by
  decide +kernel
private theorem bzWriteClose64_blk43_mach :
    checkFnMachBlockBytes bZ2_bzWriteClose64Atom.relocs bzWriteClose64_blkBytes_43 bzWriteClose64_blk_43 = true := by
  decide +kernel
private theorem bzWriteClose64_blk43_lift :
    (liftFnBlockFast bzWriteClose64BlockOffs bzWriteClose64Hints 43 bzWriteClose64_blk_43 == some bzWriteClose64_ir_43) = true := by
  decide +kernel
private theorem bzWriteClose64_blk44_mach :
    checkFnMachBlockBytes bZ2_bzWriteClose64Atom.relocs bzWriteClose64_blkBytes_44 bzWriteClose64_blk_44 = true := by
  decide +kernel
private theorem bzWriteClose64_blk44_lift :
    (liftFnBlockFast bzWriteClose64BlockOffs bzWriteClose64Hints 44 bzWriteClose64_blk_44 == some bzWriteClose64_ir_44) = true := by
  decide +kernel
private theorem bzWriteClose64_blk45_mach :
    checkFnMachBlockBytes bZ2_bzWriteClose64Atom.relocs bzWriteClose64_blkBytes_45 bzWriteClose64_blk_45 = true := by
  decide +kernel
private theorem bzWriteClose64_blk45_lift :
    (liftFnBlockFast bzWriteClose64BlockOffs bzWriteClose64Hints 45 bzWriteClose64_blk_45 == some bzWriteClose64_ir_45) = true := by
  decide +kernel
private theorem bzWriteClose64_blk46_mach :
    checkFnMachBlockBytes bZ2_bzWriteClose64Atom.relocs bzWriteClose64_blkBytes_46 bzWriteClose64_blk_46 = true := by
  decide +kernel
private theorem bzWriteClose64_blk46_lift :
    (liftFnBlockFast bzWriteClose64BlockOffs bzWriteClose64Hints 46 bzWriteClose64_blk_46 == some bzWriteClose64_ir_46) = true := by
  decide +kernel
private theorem bzWriteClose64_blk47_mach :
    checkFnMachBlockBytes bZ2_bzWriteClose64Atom.relocs bzWriteClose64_blkBytes_47 bzWriteClose64_blk_47 = true := by
  decide +kernel
private theorem bzWriteClose64_blk47_lift :
    (liftFnBlockFast bzWriteClose64BlockOffs bzWriteClose64Hints 47 bzWriteClose64_blk_47 == some bzWriteClose64_ir_47) = true := by
  decide +kernel
private theorem bzWriteClose64_blk48_mach :
    checkFnMachBlockBytes bZ2_bzWriteClose64Atom.relocs bzWriteClose64_blkBytes_48 bzWriteClose64_blk_48 = true := by
  decide +kernel
private theorem bzWriteClose64_blk48_lift :
    (liftFnBlockFast bzWriteClose64BlockOffs bzWriteClose64Hints 48 bzWriteClose64_blk_48 == some bzWriteClose64_ir_48) = true := by
  decide +kernel

theorem bzWriteClose64_decompiled :
    checkFnDecompiled bZ2_bzWriteClose64Atom bzWriteClose64MachCFG bzWriteClose64Hints bzWriteClose64IR = true :=
  checkFnDecompiled_of_perBlock bzWriteClose64Chunks bzWriteClose64Tail bzWriteClose64BlockOffs bzWriteClose64_meta_ok
    (ListForall2.append (ListForall2.append (.cons bzWriteClose64_blk0_mach (.cons bzWriteClose64_blk1_mach (.cons bzWriteClose64_blk2_mach (.cons bzWriteClose64_blk3_mach (.cons bzWriteClose64_blk4_mach (.cons bzWriteClose64_blk5_mach (.cons bzWriteClose64_blk6_mach (.cons bzWriteClose64_blk7_mach (.cons bzWriteClose64_blk8_mach (.cons bzWriteClose64_blk9_mach (.cons bzWriteClose64_blk10_mach (.cons bzWriteClose64_blk11_mach .nil)))))))))))) (.cons bzWriteClose64_blk12_mach (.cons bzWriteClose64_blk13_mach (.cons bzWriteClose64_blk14_mach (.cons bzWriteClose64_blk15_mach (.cons bzWriteClose64_blk16_mach (.cons bzWriteClose64_blk17_mach (.cons bzWriteClose64_blk18_mach (.cons bzWriteClose64_blk19_mach (.cons bzWriteClose64_blk20_mach (.cons bzWriteClose64_blk21_mach (.cons bzWriteClose64_blk22_mach (.cons bzWriteClose64_blk23_mach .nil))))))))))))) (ListForall2.append (.cons bzWriteClose64_blk24_mach (.cons bzWriteClose64_blk25_mach (.cons bzWriteClose64_blk26_mach (.cons bzWriteClose64_blk27_mach (.cons bzWriteClose64_blk28_mach (.cons bzWriteClose64_blk29_mach (.cons bzWriteClose64_blk30_mach (.cons bzWriteClose64_blk31_mach (.cons bzWriteClose64_blk32_mach (.cons bzWriteClose64_blk33_mach (.cons bzWriteClose64_blk34_mach (.cons bzWriteClose64_blk35_mach .nil)))))))))))) (.cons bzWriteClose64_blk36_mach (.cons bzWriteClose64_blk37_mach (.cons bzWriteClose64_blk38_mach (.cons bzWriteClose64_blk39_mach (.cons bzWriteClose64_blk40_mach (.cons bzWriteClose64_blk41_mach (.cons bzWriteClose64_blk42_mach (.cons bzWriteClose64_blk43_mach (.cons bzWriteClose64_blk44_mach (.cons bzWriteClose64_blk45_mach (.cons bzWriteClose64_blk46_mach (.cons bzWriteClose64_blk47_mach (.cons bzWriteClose64_blk48_mach .nil)))))))))))))))
    (ListForall2.append_zipIdx 24 (ListForall2.append_zipIdx 12 (.cons bzWriteClose64_blk0_lift (.cons bzWriteClose64_blk1_lift (.cons bzWriteClose64_blk2_lift (.cons bzWriteClose64_blk3_lift (.cons bzWriteClose64_blk4_lift (.cons bzWriteClose64_blk5_lift (.cons bzWriteClose64_blk6_lift (.cons bzWriteClose64_blk7_lift (.cons bzWriteClose64_blk8_lift (.cons bzWriteClose64_blk9_lift (.cons bzWriteClose64_blk10_lift (.cons bzWriteClose64_blk11_lift .nil)))))))))))) (.cons bzWriteClose64_blk12_lift (.cons bzWriteClose64_blk13_lift (.cons bzWriteClose64_blk14_lift (.cons bzWriteClose64_blk15_lift (.cons bzWriteClose64_blk16_lift (.cons bzWriteClose64_blk17_lift (.cons bzWriteClose64_blk18_lift (.cons bzWriteClose64_blk19_lift (.cons bzWriteClose64_blk20_lift (.cons bzWriteClose64_blk21_lift (.cons bzWriteClose64_blk22_lift (.cons bzWriteClose64_blk23_lift .nil))))))))))))) (ListForall2.append_zipIdx 36 (.cons bzWriteClose64_blk24_lift (.cons bzWriteClose64_blk25_lift (.cons bzWriteClose64_blk26_lift (.cons bzWriteClose64_blk27_lift (.cons bzWriteClose64_blk28_lift (.cons bzWriteClose64_blk29_lift (.cons bzWriteClose64_blk30_lift (.cons bzWriteClose64_blk31_lift (.cons bzWriteClose64_blk32_lift (.cons bzWriteClose64_blk33_lift (.cons bzWriteClose64_blk34_lift (.cons bzWriteClose64_blk35_lift .nil)))))))))))) (.cons bzWriteClose64_blk36_lift (.cons bzWriteClose64_blk37_lift (.cons bzWriteClose64_blk38_lift (.cons bzWriteClose64_blk39_lift (.cons bzWriteClose64_blk40_lift (.cons bzWriteClose64_blk41_lift (.cons bzWriteClose64_blk42_lift (.cons bzWriteClose64_blk43_lift (.cons bzWriteClose64_blk44_lift (.cons bzWriteClose64_blk45_lift (.cons bzWriteClose64_blk46_lift (.cons bzWriteClose64_blk47_lift (.cons bzWriteClose64_blk48_lift .nil)))))))))))))))

theorem bzWriteClose64_all64 : bzWriteClose64Hints.allBlockIn64 = true := by
  decide +kernel

theorem bzWriteClose64_relocs_eq : bZ2_bzWriteClose64Atom.relocs = [{ offset := 0x80, kind := .call26, target := .sym "ferror" false, addend := 0 }, { offset := 0xe4, kind := .call26, target := .sym "BZ2_bzCompressEnd" false, addend := 0 }, { offset := 0x108, kind := .jump26, target := .sym "free" false, addend := 0 }, { offset := 0x14c, kind := .call26, target := .sym "ferror" false, addend := 0 }, { offset := 0x1cc, kind := .call26, target := .sym "BZ2_bzCompress" false, addend := 0 }, { offset := 0x200, kind := .call26, target := .sym "fwrite" false, addend := 0 }, { offset := 0x210, kind := .call26, target := .sym "ferror" false, addend := 0 }, { offset := 0x22c, kind := .call26, target := .sym "fflush" false, addend := 0 }, { offset := 0x234, kind := .call26, target := .sym "ferror" false, addend := 0 }] := rfl

-- Call/tail-call relocation offsets by target:
--   .sym "BZ2_bzCompress" false => [0x1cc]
--   .sym "BZ2_bzCompressEnd" false => [0xe4]
--   .sym "ferror" false => [0x80, 0x14c, 0x210, 0x234]
--   .sym "fflush" false => [0x22c]
--   .sym "free" false => [0x108]
--   .sym "fwrite" false => [0x200]
theorem bzWriteClose64_noVen (pl : LinkPlacement) {sym : TargetRef}
    (hven : ∀ off ∈ [0x80, 0xe4, 0x108, 0x14c, 0x1cc, 0x200, 0x210, 0x22c, 0x234], pl.veneerAt bZ2_bzWriteClose64Atom.id off = none) :
    ∀ r ∈ bZ2_bzWriteClose64Atom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt bZ2_bzWriteClose64Atom.id r.offset = none := by
  intro r hr hkind _
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hall : (bZ2_bzWriteClose64Atom.relocs.all fun r =>
      !(r.kind == .call26 || r.kind == .jump26) || ([0x80, 0xe4, 0x108, 0x14c, 0x1cc, 0x200, 0x210, 0x22c, 0x234].contains r.offset)) = true := by
    decide +kernel
  have hmem := List.all_eq_true.mp hall r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h] at hnot
  · exact hcon

theorem bzWriteClose64_noVen_at (pl : LinkPlacement) {sym : TargetRef} (offs : List Nat)
    (hven : ∀ off ∈ offs, pl.veneerAt bZ2_bzWriteClose64Atom.id off = none)
    (hoffs : (bZ2_bzWriteClose64Atom.relocs.all fun r =>
      !((r.kind == .call26 || r.kind == .jump26) && (r.target == sym)) || offs.contains r.offset) = true := by decide +kernel) :
    ∀ r ∈ bZ2_bzWriteClose64Atom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt bZ2_bzWriteClose64Atom.id r.offset = none := by
  intro r hr hkind hsym
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hmem := List.all_eq_true.mp hoffs r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h, hsym] at hnot
  · exact hcon

end Bzip2ProofLib.Decomp.BZ2_bzWriteClose64
