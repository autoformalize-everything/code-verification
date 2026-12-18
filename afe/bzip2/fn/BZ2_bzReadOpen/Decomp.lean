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
# Decompiled `LowIR` + Translation Certificate for `bzReadOpen` (`.text.BZ2_bzReadOpen`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Bzip2ProofLib.Decomp.BZ2_bzReadOpen

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift Bzip2ProofLib.Atoms.Bzlib

-- SymId 0: BZ2_bzDecompressInit (3 args -> 1 rets)
-- SymId 1: ferror (1 args -> 1 rets)
-- SymId 2: free (1 args -> 0 rets)
-- SymId 3: malloc (1 args -> 1 rets)

private def bzReadOpen_blkBytes_0 : List (BitVec 8) :=
  [0x40#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def bzReadOpen_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 0#5) 0x8#64 } }

private def bzReadOpen_blkBytes_1 : List (BitVec 8) :=
  [0x1f#8, 0x00#8, 0x00#8, 0xb9#8]

@[expose] def bzReadOpen_blk_1 : FnMachBlock :=
  { startOff := 4,
    insts := [
      { inst := .str .W32 (.xzr) (.Offset (.gpr 0#5) 0x0#64) }
    ],
    term := none }

private def bzReadOpen_blkBytes_2 : List (BitVec 8) :=
  [0xfd#8, 0x7b#8, 0xbb#8, 0xa9#8, 0xf9#8, 0x0b#8, 0x00#8, 0xf9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0xf8#8, 0x5f#8, 0x02#8, 0xa9#8, 0xf6#8, 0x57#8, 0x03#8, 0xa9#8, 0xf4#8, 0x4f#8, 0x04#8, 0xa9#8, 0x61#8, 0x01#8, 0x00#8, 0xb4#8]

@[expose] def bzReadOpen_blk_2 : FnMachBlock :=
  { startOff := 8,
    insts := [
      { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex (.sp) 0xffffffffffffffb0#64) },
      { inst := .str .X64 (.gpr 25#5) (.Offset (.sp) 0x10#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 29#5) (.sp) 0#12 false },
      { inst := .stp .W64 (.gpr 24#5) (.gpr 23#5) (.Offset (.sp) 0x20#64) },
      { inst := .stp .W64 (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0x30#64) },
      { inst := .stp .W64 (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x40#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 1#5) 0x2c#64 } }

private def bzReadOpen_blkBytes_3 : List (BitVec 8) :=
  [0x5f#8, 0x10#8, 0x00#8, 0x71#8, 0x28#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def bzReadOpen_blk_3 : FnMachBlock :=
  { startOff := 36,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 2#5) 4#12 false }
    ],
    term := some { inst := .bCond .HI 0x24#64 } }

private def bzReadOpen_blkBytes_4 : List (BitVec 8) :=
  [0x7f#8, 0x04#8, 0x00#8, 0x71#8, 0xe8#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def bzReadOpen_blk_4 : FnMachBlock :=
  { startOff := 44,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 3#5) 1#12 false }
    ],
    term := some { inst := .bCond .HI 0x1c#64 } }

private def bzReadOpen_blkBytes_5 : List (BitVec 8) :=
  [0x44#8, 0x00#8, 0x00#8, 0xb5#8]

@[expose] def bzReadOpen_blk_5 : FnMachBlock :=
  { startOff := 52,
    insts := [
    ],
    term := some { inst := .cbz .W64 true (.gpr 4#5) 0x8#64 } }

private def bzReadOpen_blkBytes_6 : List (BitVec 8) :=
  [0xa5#8, 0x00#8, 0x00#8, 0x35#8]

@[expose] def bzReadOpen_blk_6 : FnMachBlock :=
  { startOff := 56,
    insts := [
    ],
    term := some { inst := .cbz .W32 true (.gpr 5#5) 0x14#64 } }

private def bzReadOpen_blkBytes_7 : List (BitVec 8) :=
  [0xe4#8, 0x01#8, 0x00#8, 0xb4#8]

@[expose] def bzReadOpen_blk_7 : FnMachBlock :=
  { startOff := 60,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 4#5) 0x3c#64 } }

private def bzReadOpen_blkBytes_8 : List (BitVec 8) :=
  [0x28#8, 0x71#8, 0x82#8, 0x52#8, 0xbf#8, 0x00#8, 0x08#8, 0x6b#8, 0x83#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def bzReadOpen_blk_8 : FnMachBlock :=
  { startOff := 64,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x1389#16 0 },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 5#5) (.gpr 8#5) .LSL 0 }
    ],
    term := some { inst := .bCond .CC 0x30#64 } }

private def bzReadOpen_blkBytes_9 : List (BitVec 8) :=
  [0xf3#8, 0x03#8, 0x1f#8, 0xaa#8, 0x60#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def bzReadOpen_blk_9 : FnMachBlock :=
  { startOff := 76,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 19#5) (.xzr) (.xzr) .LSL 0 }
    ],
    term := some { inst := .cbz .W64 false (.gpr 0#5) 0xc#64 } }

private def bzReadOpen_blkBytes_10 : List (BitVec 8) :=
  [0x29#8, 0x00#8, 0x80#8, 0x12#8, 0x09#8, 0x00#8, 0x00#8, 0xb9#8]

@[expose] def bzReadOpen_blk_10 : FnMachBlock :=
  { startOff := 84,
    insts := [
      { inst := .moveWide .W32 .MOVN (.gpr 9#5) 0x1#16 0 },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 0#5) 0x0#64) }
    ],
    term := none }

private def bzReadOpen_blkBytes_11 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xf4#8, 0x4f#8, 0x44#8, 0xa9#8, 0xf6#8, 0x57#8, 0x43#8, 0xa9#8, 0xf9#8, 0x0b#8, 0x40#8, 0xf9#8, 0xf8#8, 0x5f#8, 0x42#8, 0xa9#8, 0xfd#8, 0x7b#8, 0xc5#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def bzReadOpen_blk_11 : FnMachBlock :=
  { startOff := 92,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .ldp .W64 false (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x40#64) },
      { inst := .ldp .W64 false (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0x30#64) },
      { inst := .ldr .W64 .X64 false (.gpr 25#5) (.Offset (.sp) 0x10#64) },
      { inst := .ldp .W64 false (.gpr 24#5) (.gpr 23#5) (.Offset (.sp) 0x20#64) },
      { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex (.sp) 0x50#64) }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

private def bzReadOpen_blkBytes_12 : List (BitVec 8) :=
  [0xf4#8, 0x03#8, 0x00#8, 0xaa#8, 0xe0#8, 0x03#8, 0x01#8, 0xaa#8, 0xf8#8, 0x03#8, 0x05#8, 0x2a#8, 0xf3#8, 0x03#8, 0x04#8, 0xaa#8, 0xf7#8, 0x03#8, 0x02#8, 0x2a#8, 0xf6#8, 0x03#8, 0x03#8, 0x2a#8, 0xf9#8, 0x03#8, 0x01#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xc0#8, 0x00#8, 0x00#8, 0x34#8]

@[expose] def bzReadOpen_blk_12 : FnMachBlock :=
  { startOff := 120,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 20#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 1#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 24#5) (.xzr) (.gpr 5#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 19#5) (.xzr) (.gpr 4#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 23#5) (.xzr) (.gpr 2#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 22#5) (.xzr) (.gpr 3#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 25#5) (.xzr) (.gpr 1#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym "ferror" false) 1 1 }
    ],
    term := some { inst := .cbz .W32 false (.gpr 0#5) 0x18#64 } }

private def bzReadOpen_blkBytes_13 : List (BitVec 8) :=
  [0xf3#8, 0x03#8, 0x1f#8, 0xaa#8, 0xf4#8, 0xfd#8, 0xff#8, 0xb4#8]

@[expose] def bzReadOpen_blk_13 : FnMachBlock :=
  { startOff := 156,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 19#5) (.xzr) (.xzr) .LSL 0 }
    ],
    term := some { inst := .cbz .W64 false (.gpr 20#5) 0xffffffffffffffbc#64 } }

private def bzReadOpen_blkBytes_14 : List (BitVec 8) :=
  [0xa9#8, 0x00#8, 0x80#8, 0x12#8, 0x89#8, 0x02#8, 0x00#8, 0xb9#8, 0xec#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def bzReadOpen_blk_14 : FnMachBlock :=
  { startOff := 164,
    insts := [
      { inst := .moveWide .W32 .MOVN (.gpr 9#5) 0x5#16 0 },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 20#5) 0x0#64) }
    ],
    term := some { inst := .b 0xffffffffffffffb0#64 } }

private def bzReadOpen_blkBytes_15 : List (BitVec 8) :=
  [0x00#8, 0x7e#8, 0x82#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xc0#8, 0x04#8, 0x00#8, 0xb4#8]

@[expose] def bzReadOpen_blk_15 : FnMachBlock :=
  { startOff := 176,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 0#5) 0x13f0#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 3 (.sym "malloc" false) 1 1 }
    ],
    term := some { inst := .cbz .W64 false (.gpr 0#5) 0x98#64 } }

private def bzReadOpen_blkBytes_16 : List (BitVec 8) :=
  [0x15#8, 0x04#8, 0x40#8, 0x91#8, 0x54#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def bzReadOpen_blk_16 : FnMachBlock :=
  { startOff := 188,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 21#5) (.gpr 0#5) 1#12 true }
    ],
    term := some { inst := .cbz .W64 false (.gpr 20#5) 0x8#64 } }

private def bzReadOpen_blkBytes_17 : List (BitVec 8) :=
  [0x9f#8, 0x02#8, 0x00#8, 0xb9#8]

@[expose] def bzReadOpen_blk_17 : FnMachBlock :=
  { startOff := 196,
    insts := [
      { inst := .str .W32 (.xzr) (.Offset (.gpr 20#5) 0x0#64) }
    ],
    term := none }

private def bzReadOpen_blkBytes_18 : List (BitVec 8) :=
  [0x1f#8, 0x07#8, 0x00#8, 0x71#8, 0x08#8, 0x73#8, 0x82#8, 0x52#8, 0xe2#8, 0x03#8, 0x16#8, 0x2a#8, 0xe1#8, 0x03#8, 0x17#8, 0x2a#8, 0x1f#8, 0xe8#8, 0x13#8, 0xb9#8, 0xbf#8, 0xb2#8, 0x0f#8, 0x39#8, 0x19#8, 0x00#8, 0x00#8, 0xf9#8, 0x1f#8, 0x90#8, 0x13#8, 0xb9#8, 0xbf#8, 0x52#8, 0x0e#8, 0x39#8, 0x1f#8, 0xe8#8, 0x09#8, 0xf9#8, 0x1f#8, 0xf0#8, 0x09#8, 0xf9#8, 0x1f#8, 0xec#8, 0x09#8, 0xf9#8, 0x8b#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def bzReadOpen_blk_18 : FnMachBlock :=
  { startOff := 200,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 24#5) 1#12 false },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x1398#16 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 2#5) (.xzr) (.gpr 22#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 1#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .str .W32 (.xzr) (.Offset (.gpr 0#5) 0x13e8#64) },
      { inst := .str .B8 (.xzr) (.Offset (.gpr 21#5) 0x3ec#64) },
      { inst := .str .X64 (.gpr 25#5) (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .str .W32 (.xzr) (.Offset (.gpr 0#5) 0x1390#64) },
      { inst := .str .B8 (.xzr) (.Offset (.gpr 21#5) 0x394#64) },
      { inst := .str .X64 (.xzr) (.Offset (.gpr 0#5) 0x13d0#64) },
      { inst := .str .X64 (.xzr) (.Offset (.gpr 0#5) 0x13e0#64) },
      { inst := .str .X64 (.xzr) (.Offset (.gpr 0#5) 0x13d8#64) }
    ],
    term := some { inst := .bCond .LT 0x30#64 } }

private def bzReadOpen_blkBytes_19 : List (BitVec 8) :=
  [0xeb#8, 0x03#8, 0x1f#8, 0x2a#8, 0x09#8, 0x20#8, 0x00#8, 0x91#8, 0x0a#8, 0x07#8, 0x00#8, 0x11#8]

@[expose] def bzReadOpen_blk_19 : FnMachBlock :=
  { startOff := 252,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 9#5) (.gpr 0#5) 8#12 false },
      { inst := .addSubImm .W32 .ADD (.gpr 10#5) (.gpr 24#5) 1#12 false }
    ],
    term := none }

private def bzReadOpen_blkBytes_20 : List (BitVec 8) :=
  [0x6c#8, 0x16#8, 0x40#8, 0x38#8, 0x4a#8, 0x05#8, 0x00#8, 0x51#8, 0x2c#8, 0xc9#8, 0x2b#8, 0x38#8, 0x5f#8, 0x05#8, 0x00#8, 0x71#8, 0x0b#8, 0x90#8, 0x53#8, 0xb9#8, 0x6b#8, 0x05#8, 0x00#8, 0x11#8, 0x0b#8, 0x90#8, 0x13#8, 0xb9#8, 0x28#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def bzReadOpen_blk_20 : FnMachBlock :=
  { startOff := 264,
    insts := [
      { inst := .ldr .W32 .B8 false (.gpr 12#5) (.PostIndex (.gpr 19#5) 0x1#64) },
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 10#5) 1#12 false },
      { inst := .str .B8 (.gpr 12#5) (.RegOffset (.gpr 9#5) (.gpr 11#5) .SXTW 0) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 10#5) 1#12 false },
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.gpr 0#5) 0x1390#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 11#5) (.gpr 11#5) 1#12 false },
      { inst := .str .W32 (.gpr 11#5) (.Offset (.gpr 0#5) 0x1390#64) }
    ],
    term := some { inst := .bCond .HI 0xffffffffffffffe4#64 } }

private def bzReadOpen_blkBytes_21 : List (BitVec 8) :=
  [0xf3#8, 0x03#8, 0x00#8, 0xaa#8, 0x00#8, 0x00#8, 0x08#8, 0x8b#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x80#8, 0x01#8, 0x00#8, 0x34#8]

@[expose] def bzReadOpen_blk_21 : FnMachBlock :=
  { startOff := 296,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 19#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 8#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym "BZ2_bzDecompressInit" false) 3 1 }
    ],
    term := some { inst := .cbz .W32 false (.gpr 0#5) 0x30#64 } }

private def bzReadOpen_blkBytes_22 : List (BitVec 8) :=
  [0x54#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def bzReadOpen_blk_22 : FnMachBlock :=
  { startOff := 312,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 20#5) 0x8#64 } }

private def bzReadOpen_blkBytes_23 : List (BitVec 8) :=
  [0x80#8, 0x02#8, 0x00#8, 0xb9#8]

@[expose] def bzReadOpen_blk_23 : FnMachBlock :=
  { startOff := 316,
    insts := [
      { inst := .str .W32 (.gpr 0#5) (.Offset (.gpr 20#5) 0x0#64) }
    ],
    term := none }

private def bzReadOpen_blkBytes_24 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xf3#8, 0x03#8, 0x1f#8, 0xaa#8, 0xc4#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def bzReadOpen_blk_24 : FnMachBlock :=
  { startOff := 320,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 2 (.sym "free" false) 1 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 19#5) (.xzr) (.xzr) .LSL 0 }
    ],
    term := some { inst := .b 0xffffffffffffff10#64 } }

private def bzReadOpen_blkBytes_25 : List (BitVec 8) :=
  [0xf3#8, 0x03#8, 0x1f#8, 0xaa#8, 0x54#8, 0xf8#8, 0xff#8, 0xb4#8]

@[expose] def bzReadOpen_blk_25 : FnMachBlock :=
  { startOff := 336,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 19#5) (.xzr) (.xzr) .LSL 0 }
    ],
    term := some { inst := .cbz .W64 false (.gpr 20#5) 0xffffffffffffff08#64 } }

private def bzReadOpen_blkBytes_26 : List (BitVec 8) :=
  [0x49#8, 0x00#8, 0x80#8, 0x12#8, 0x89#8, 0x02#8, 0x00#8, 0xb9#8, 0xbf#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def bzReadOpen_blk_26 : FnMachBlock :=
  { startOff := 344,
    insts := [
      { inst := .moveWide .W32 .MOVN (.gpr 9#5) 0x2#16 0 },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 20#5) 0x0#64) }
    ],
    term := some { inst := .b 0xfffffffffffffefc#64 } }

private def bzReadOpen_blkBytes_27 : List (BitVec 8) :=
  [0x69#8, 0x92#8, 0x53#8, 0xb9#8, 0x6a#8, 0x22#8, 0x00#8, 0x91#8, 0x6a#8, 0xce#8, 0x09#8, 0xf9#8, 0x2a#8, 0x00#8, 0x80#8, 0x52#8, 0x69#8, 0xa2#8, 0x13#8, 0xb9#8, 0xaa#8, 0xb2#8, 0x0f#8, 0x39#8, 0xb8#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def bzReadOpen_blk_27 : FnMachBlock :=
  { startOff := 356,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.Offset (.gpr 19#5) 0x1390#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 10#5) (.gpr 19#5) 8#12 false },
      { inst := .str .X64 (.gpr 10#5) (.Offset (.gpr 19#5) 0x1398#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 10#5) 0x1#16 0 },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 19#5) 0x13a0#64) },
      { inst := .str .B8 (.gpr 10#5) (.Offset (.gpr 21#5) 0x3ec#64) }
    ],
    term := some { inst := .b 0xfffffffffffffee0#64 } }

@[expose] def bzReadOpenMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [(.sym "BZ2_bzDecompressInit" false, 3, 1), (.sym "ferror" false, 1, 1), (.sym "free" false, 1, 0), (.sym "malloc" false, 1, 1)],
    blocks := (List.append [bzReadOpen_blk_0, bzReadOpen_blk_1, bzReadOpen_blk_2, bzReadOpen_blk_3, bzReadOpen_blk_4, bzReadOpen_blk_5, bzReadOpen_blk_6, bzReadOpen_blk_7, bzReadOpen_blk_8, bzReadOpen_blk_9, bzReadOpen_blk_10, bzReadOpen_blk_11, bzReadOpen_blk_12, bzReadOpen_blk_13] [bzReadOpen_blk_14, bzReadOpen_blk_15, bzReadOpen_blk_16, bzReadOpen_blk_17, bzReadOpen_blk_18, bzReadOpen_blk_19, bzReadOpen_blk_20, bzReadOpen_blk_21, bzReadOpen_blk_22, bzReadOpen_blk_23, bzReadOpen_blk_24, bzReadOpen_blk_25, bzReadOpen_blk_26, bzReadOpen_blk_27]) }

@[expose] def bzReadOpen_blockIns_c0 : List FnBlockInHint := [
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64), (.gpr 4#5, .i64), (.gpr 5#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64), (.gpr 4#5, .i64), (.gpr 5#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 1#5, .i64), (.gpr 0#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64), (.gpr 4#5, .i64), (.gpr 5#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 2#5, .i64), (.gpr 0#5, .i64), (.gpr 3#5, .i64), (.gpr 4#5, .i64), (.gpr 5#5, .i64), (.gpr 1#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 3#5, .i64), (.gpr 0#5, .i64), (.gpr 4#5, .i64), (.gpr 5#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 4#5, .i64), (.gpr 5#5, .i64), (.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 5#5, .i64), (.gpr 0#5, .i64), (.gpr 4#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 4#5, .i64), (.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 5#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 5#5, .i64), (.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 4#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 5#5, .i64), (.gpr 4#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.gpr 24#5, .i64), (.gpr 22#5, .i64), (.gpr 23#5, .i64), (.gpr 25#5, .i64), (.gpr 19#5, .i64)], hasFlags := false }
]

@[expose] def bzReadOpen_blockIns_c1 : List FnBlockInHint := [
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64), (.gpr 22#5, .i64), (.gpr 23#5, .i64), (.gpr 25#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.gpr 24#5, .i64), (.gpr 22#5, .i64), (.gpr 23#5, .i64), (.gpr 0#5, .i64), (.gpr 21#5, .i64), (.gpr 25#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 24#5, .i64), (.gpr 22#5, .i64), (.gpr 23#5, .i64), (.gpr 0#5, .i64), (.gpr 21#5, .i64), (.gpr 25#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 24#5, .i64), (.gpr 19#5, .i64), (.gpr 8#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 10#5, .i64), (.gpr 9#5, .i64), (.gpr 11#5, .i64), (.gpr 0#5, .i64), (.gpr 8#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 8#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.gpr 19#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.gpr 0#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false }
]

@[expose] def bzReadOpenHints : FnHints :=
  { layout := {
      frameSize := 80,
      maxCalleeStack := 0,
      regions := [.slot 0 0 8, .slot 1 8 8, .slot 2 16 8, .pad 24 8, .slot 3 32 8, .slot 4 40 8, .slot 5 48 8, .slot 6 56 8, .slot 7 64 8, .slot 8 72 8] },
    blockIns := (List.append bzReadOpen_blockIns_c0 bzReadOpen_blockIns_c1),
    retRegs := [(.gpr 0#5, .i64)] }

-- Block 0 (%0=x0, %1=x1, %2=x2, %3=x3, %4=x4, %5=x5)
@[expose] def bzReadOpen_ir_0 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 5) 2 [4, 5, 3, 2, 1, 0] 1 [5, 4, 3, 2, 1, 0] }

-- Block 1 (%0=x0, %1=x1, %2=x2, %3=x3, %4=x4, %5=x5)
@[expose] def bzReadOpen_ir_1 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %6
      .store .W32 6 0  -- effect
    ],
    term := .jump 2 [5, 6, 4, 3, 2, 1] }

-- Block 2 (%0=x1, %1=x0, %2=x2, %3=x3, %4=x4, %5=x5)
@[expose] def bzReadOpen_ir_2 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 5) 9 [4] 3 [3, 4, 2, 1, 0, 5] }

-- Block 3 (%0=x2, %1=x0, %2=x3, %3=x4, %4=x5, %5=x1)
@[expose] def bzReadOpen_ir_3 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [5],  -- %6
      .pure (.const32 0x4#32) [],  -- %7
      .pure .sub32 [1, 0],  -- %8
      .pure .subFlags32 [2, 1]  -- %9
    ],
    term := .condBr (.flags .HI 0) 9 [8] 4 [7, 8, 6, 5, 4, 9] }

-- Block 4 (%0=x3, %1=x0, %2=x4, %3=x5, %4=x1, %5=x2)
@[expose] def bzReadOpen_ir_4 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [5],  -- %6
      .pure (.const32 0x1#32) [],  -- %7
      .pure .sub32 [1, 0],  -- %8
      .pure .subFlags32 [2, 1]  -- %9
    ],
    term := .condBr (.flags .HI 0) 9 [8] 5 [7, 6, 8, 5, 4, 9] }

-- Block 5 (%0=x4, %1=x5, %2=x0, %3=x1, %4=x2, %5=x3)
@[expose] def bzReadOpen_ir_5 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.neZero64 5) 7 [5, 3, 2, 4, 1, 0] 6 [4, 3, 5, 2, 1, 0] }

-- Block 6 (%0=x5, %1=x0, %2=x4, %3=x1, %4=x2, %5=x3)
@[expose] def bzReadOpen_ir_6 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [5]  -- %6
    ],
    term := .condBr (.neZero32 0) 9 [5] 7 [4, 5, 3, 6, 2, 1] }

-- Block 7 (%0=x4, %1=x0, %2=x1, %3=x5, %4=x2, %5=x3)
@[expose] def bzReadOpen_ir_7 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 5) 12 [4, 3, 2, 5, 1, 0] 8 [2, 4, 3, 5, 1, 0] }

-- Block 8 (%0=x5, %1=x0, %2=x1, %3=x4, %4=x2, %5=x3)
@[expose] def bzReadOpen_ir_8 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x1389#32) [],  -- %6
      .pure .trunc64to32 [6],  -- %7
      .pure .sub32 [0, 1],  -- %8
      .pure .subFlags32 [1, 2]  -- %9
    ],
    term := .condBr (.flags .CC 0) 12 [8, 7, 9, 6, 5, 4] 9 [8] }

-- Block 9 (%0=x0)
@[expose] def bzReadOpen_ir_9 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %1
      .pure (.const64 0x0#64) [],  -- %2
      .pure .or64 [1, 0]  -- %3
    ],
    term := .condBr (.eqZero64 3) 11 [0] 10 [3, 0] }

-- Block 10 (%0=x0, %1=x19)
@[expose] def bzReadOpen_ir_10 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const32 0xfffffffe#32) [],  -- %2
      .store .W32 2 0  -- effect
    ],
    term := .jump 11 [1] }

-- Block 11 (%0=x19)
@[expose] def bzReadOpen_ir_11 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %1
      .pure .or64 [0, 1]  -- %2
    ],
    term := .ret [0] }

-- Block 12 (%0=x0, %1=x1, %2=x5, %3=x4, %4=x2, %5=x3)
@[expose] def bzReadOpen_ir_12 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %6
      .pure .or64 [0, 6],  -- %7
      .pure (.const64 0x0#64) [],  -- %8
      .pure .or64 [0, 7],  -- %9
      .pure (.const32 0x0#32) [],  -- %10
      .pure .trunc64to32 [8],  -- %11
      .pure .or32 [1, 0],  -- %12
      .pure (.const64 0x0#64) [],  -- %13
      .pure .or64 [0, 10],  -- %14
      .pure (.const32 0x0#32) [],  -- %15
      .pure .trunc64to32 [11],  -- %16
      .pure .or32 [1, 0],  -- %17
      .pure (.const32 0x0#32) [],  -- %18
      .pure .trunc64to32 [13],  -- %19
      .pure .or32 [1, 0],  -- %20
      .pure (.const64 0x0#64) [],  -- %21
      .pure .or64 [0, 20],  -- %22
      .call 1 [13] 1,  -- %23
      .pure .trunc64to32 [0],  -- %24
      .pure .zext32to64 [12],  -- %25
      .pure .zext32to64 [5],  -- %26
      .pure .zext32to64 [9]  -- %27
    ],
    term := .condBr (.eqZero32 3) 15 [20, 2, 1, 0, 5, 13] 13 [20] }

-- Block 13 (%0=x20)
@[expose] def bzReadOpen_ir_13 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %1
      .pure (.const64 0x0#64) [],  -- %2
      .pure .or64 [1, 0]  -- %3
    ],
    term := .condBr (.eqZero64 3) 11 [0] 14 [3, 0] }

-- Block 14 (%0=x20, %1=x19)
@[expose] def bzReadOpen_ir_14 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const32 0xfffffffa#32) [],  -- %2
      .store .W32 2 0  -- effect
    ],
    term := .jump 11 [1] }

-- Block 15 (%0=x20, %1=x24, %2=x22, %3=x23, %4=x25, %5=x19)
@[expose] def bzReadOpen_ir_15 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x13f0#32) [],  -- %6
      .pure .zext32to64 [0],  -- %7
      .call 3 [0] 1  -- %8
    ],
    term := .condBr (.eqZero64 0) 25 [8] 16 [0, 8, 7, 6, 5, 4, 3] }

-- Block 16 (%0=x0, %1=x20, %2=x24, %3=x22, %4=x23, %5=x25, %6=x19)
@[expose] def bzReadOpen_ir_16 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x1000#64) [],  -- %7
      .pure .add64 [7, 0]  -- %8
    ],
    term := .condBr (.eqZero64 7) 18 [6, 5, 4, 8, 0, 3, 7, 2] 17 [7, 6, 5, 4, 8, 0, 3, 2] }

-- Block 17 (%0=x20, %1=x24, %2=x22, %3=x23, %4=x0, %5=x21, %6=x25, %7=x19)
@[expose] def bzReadOpen_ir_17 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %8
      .store .W32 8 0  -- effect
    ],
    term := .jump 18 [7, 6, 5, 4, 3, 2, 8, 1] }

-- Block 18 (%0=x24, %1=x22, %2=x23, %3=x0, %4=x21, %5=x25, %6=x20, %7=x19)
@[expose] def bzReadOpen_ir_18 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [7],  -- %8
      .pure (.const32 0x1#32) [],  -- %9
      .pure .sub32 [1, 0],  -- %10
      .pure .subFlags32 [2, 1],  -- %11
      .pure (.const32 0x1398#32) [],  -- %12
      .pure (.const32 0x0#32) [],  -- %13
      .pure .trunc64to32 [12],  -- %14
      .pure .or32 [1, 0],  -- %15
      .pure (.const32 0x0#32) [],  -- %16
      .pure .trunc64to32 [14],  -- %17
      .pure .or32 [1, 0],  -- %18
      .pure (.const64 0x13e8#64) [],  -- %19
      .pure .add64 [16, 0],  -- %20
      .pure (.const32 0x0#32) [],  -- %21
      .store .W32 1 0,  -- effect
      .pure (.const64 0x3ec#64) [],  -- %22
      .pure .add64 [18, 0],  -- %23
      .pure (.const32 0x0#32) [],  -- %24
      .store .B8 1 0,  -- effect
      .store .X64 21 19,  -- effect
      .pure (.const64 0x1390#64) [],  -- %25
      .pure .add64 [22, 0],  -- %26
      .pure (.const32 0x0#32) [],  -- %27
      .store .W32 1 0,  -- effect
      .pure (.const64 0x394#64) [],  -- %28
      .pure .add64 [24, 0],  -- %29
      .pure (.const32 0x0#32) [],  -- %30
      .store .B8 1 0,  -- effect
      .pure (.const64 0x13d0#64) [],  -- %31
      .pure .add64 [28, 0],  -- %32
      .pure (.const64 0x0#64) [],  -- %33
      .store .X64 1 0,  -- effect
      .pure (.const64 0x13e0#64) [],  -- %34
      .pure .add64 [31, 0],  -- %35
      .pure (.const64 0x0#64) [],  -- %36
      .store .X64 1 0,  -- effect
      .pure (.const64 0x13d8#64) [],  -- %37
      .pure .add64 [34, 0],  -- %38
      .pure (.const64 0x0#64) [],  -- %39
      .store .X64 1 0,  -- effect
      .pure .zext32to64 [27],  -- %40
      .pure .zext32to64 [22],  -- %41
      .pure .zext32to64 [26],  -- %42
      .pure .zext32to64 [30],  -- %43
      .pure .zext32to64 [25],  -- %44
      .pure .zext32to64 [29]  -- %45
    ],
    term := .condBr (.flags .LT 34) 21 [42, 5, 4, 3, 41, 39] 19 [42, 45, 38, 2, 1, 0, 41, 39] }

-- Block 19 (%0=x0, %1=x24, %2=x19, %3=x8, %4=x1, %5=x2, %6=x21, %7=x20)
@[expose] def bzReadOpen_ir_19 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %8
      .pure (.const32 0x0#32) [],  -- %9
      .pure .or32 [1, 0],  -- %10
      .pure (.const64 0x8#64) [],  -- %11
      .pure .add64 [11, 0],  -- %12
      .pure .trunc64to32 [11],  -- %13
      .pure (.const32 0x1#32) [],  -- %14
      .pure .add32 [1, 0],  -- %15
      .pure .zext32to64 [0],  -- %16
      .pure .zext32to64 [6]  -- %17
    ],
    term := .jump 20 [15, 1, 5, 0, 17, 14, 13, 12, 11, 10] }

-- Block 20 (%0=x19, %1=x10, %2=x9, %3=x11, %4=x0, %5=x8, %6=x1, %7=x2, %8=x21, %9=x20)
@[expose] def bzReadOpen_ir_20 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x1#64) [],  -- %10
      .pure .add64 [10, 0],  -- %11
      .load .B8 false false 11,  -- %12
      .pure .trunc64to32 [11],  -- %13
      .pure (.const32 0x1#32) [],  -- %14
      .pure .sub32 [1, 0],  -- %15
      .pure .trunc64to32 [12],  -- %16
      .pure .sext32to64 [0],  -- %17
      .pure .add64 [15, 0],  -- %18
      .store .B8 0 6,  -- effect
      .pure (.const32 0x1#32) [],  -- %19
      .pure .sub32 [4, 0],  -- %20
      .pure .subFlags32 [5, 1],  -- %21
      .pure (.const64 0x1390#64) [],  -- %22
      .pure .add64 [18, 0],  -- %23
      .load .W32 false false 0,  -- %24
      .pure (.const32 0x1#32) [],  -- %25
      .pure .add32 [1, 0],  -- %26
      .pure (.const64 0x1390#64) [],  -- %27
      .pure .add64 [23, 0],  -- %28
      .store .W32 0 2,  -- effect
      .pure .zext32to64 [13],  -- %29
      .pure .zext32to64 [3]  -- %30
    ],
    term := .condBr (.flags .HI 9) 20 [19, 1, 28, 0, 26, 25, 24, 23, 22, 21] 21 [26, 25, 24, 23, 22, 21] }

-- Block 21 (%0=x0, %1=x8, %2=x1, %3=x2, %4=x21, %5=x20)
@[expose] def bzReadOpen_ir_21 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %6
      .pure .or64 [0, 6],  -- %7
      .pure .add64 [7, 6],  -- %8
      .call 0 [0, 6, 5] 1,  -- %9
      .pure .trunc64to32 [0]  -- %10
    ],
    term := .condBr (.eqZero32 0) 27 [3, 6] 22 [5, 3, 1] }

-- Block 22 (%0=x20, %1=x19, %2=x0)
@[expose] def bzReadOpen_ir_22 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 2) 24 [1] 23 [2, 0, 1] }

-- Block 23 (%0=x20, %1=x0, %2=x19)
@[expose] def bzReadOpen_ir_23 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [1],  -- %3
      .store .W32 3 0  -- effect
    ],
    term := .jump 24 [1] }

-- Block 24 (%0=x19)
@[expose] def bzReadOpen_ir_24 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %1
      .pure .or64 [0, 1],  -- %2
      .call 2 [0] 0,  -- call (void)
      .pure (.const64 0x0#64) [],  -- %3
      .pure (.const64 0x0#64) [],  -- %4
      .pure .or64 [1, 0]  -- %5
    ],
    term := .jump 11 [0] }

-- Block 25 (%0=x20)
@[expose] def bzReadOpen_ir_25 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %1
      .pure (.const64 0x0#64) [],  -- %2
      .pure .or64 [1, 0]  -- %3
    ],
    term := .condBr (.eqZero64 3) 11 [0] 26 [3, 0] }

-- Block 26 (%0=x20, %1=x19)
@[expose] def bzReadOpen_ir_26 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const32 0xfffffffd#32) [],  -- %2
      .store .W32 2 0  -- effect
    ],
    term := .jump 11 [1] }

-- Block 27 (%0=x19, %1=x21)
@[expose] def bzReadOpen_ir_27 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x1390#64) [],  -- %2
      .pure .add64 [2, 0],  -- %3
      .load .W32 false false 0,  -- %4
      .pure (.const64 0x8#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .pure (.const64 0x1398#64) [],  -- %7
      .pure .add64 [7, 0],  -- %8
      .store .X64 0 2,  -- effect
      .pure (.const32 0x1#32) [],  -- %9
      .pure (.const64 0x13a0#64) [],  -- %10
      .pure .add64 [10, 0],  -- %11
      .store .W32 0 7,  -- effect
      .pure (.const64 0x3ec#64) [],  -- %12
      .pure .add64 [11, 0],  -- %13
      .store .B8 0 4  -- effect
    ],
    term := .jump 11 [13] }

@[expose] def bzReadOpenIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64, .i64, .i64, .i64, .i64, .i64],
    retTys := [.i64],
    allocas := [],
    blocks := (List.append [bzReadOpen_ir_0, bzReadOpen_ir_1, bzReadOpen_ir_2, bzReadOpen_ir_3, bzReadOpen_ir_4, bzReadOpen_ir_5, bzReadOpen_ir_6, bzReadOpen_ir_7, bzReadOpen_ir_8, bzReadOpen_ir_9, bzReadOpen_ir_10, bzReadOpen_ir_11, bzReadOpen_ir_12, bzReadOpen_ir_13] [bzReadOpen_ir_14, bzReadOpen_ir_15, bzReadOpen_ir_16, bzReadOpen_ir_17, bzReadOpen_ir_18, bzReadOpen_ir_19, bzReadOpen_ir_20, bzReadOpen_ir_21, bzReadOpen_ir_22, bzReadOpen_ir_23, bzReadOpen_ir_24, bzReadOpen_ir_25, bzReadOpen_ir_26, bzReadOpen_ir_27]) }

private def bzReadOpenBlockOffs : List Nat := (List.append [0, 4, 8, 36, 44, 52, 56, 60, 64, 76, 84, 92, 120, 156] [164, 176, 188, 196, 200, 252, 264, 296, 312, 316, 320, 336, 344, 356])

private def bzReadOpenChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  (List.append [([], bzReadOpen_blkBytes_0), ([], bzReadOpen_blkBytes_1), ([], bzReadOpen_blkBytes_2), ([], bzReadOpen_blkBytes_3), ([], bzReadOpen_blkBytes_4), ([], bzReadOpen_blkBytes_5), ([], bzReadOpen_blkBytes_6), ([], bzReadOpen_blkBytes_7), ([], bzReadOpen_blkBytes_8), ([], bzReadOpen_blkBytes_9), ([], bzReadOpen_blkBytes_10), ([], bzReadOpen_blkBytes_11), ([], bzReadOpen_blkBytes_12), ([], bzReadOpen_blkBytes_13)] [([], bzReadOpen_blkBytes_14), ([], bzReadOpen_blkBytes_15), ([], bzReadOpen_blkBytes_16), ([], bzReadOpen_blkBytes_17), ([], bzReadOpen_blkBytes_18), ([], bzReadOpen_blkBytes_19), ([], bzReadOpen_blkBytes_20), ([], bzReadOpen_blkBytes_21), ([], bzReadOpen_blkBytes_22), ([], bzReadOpen_blkBytes_23), ([], bzReadOpen_blkBytes_24), ([], bzReadOpen_blkBytes_25), ([], bzReadOpen_blkBytes_26), ([], bzReadOpen_blkBytes_27)])

private def bzReadOpenTail : List (BitVec 8) := []

private theorem bzReadOpen_meta_ok :
    checkFnCertMeta bZ2_bzReadOpenAtom bzReadOpenMachCFG bzReadOpenHints bzReadOpenIR bzReadOpenChunks bzReadOpenTail bzReadOpenBlockOffs = true := by
  decide +kernel

private theorem bzReadOpen_blk0_mach :
    checkFnMachBlockBytes bZ2_bzReadOpenAtom.relocs bzReadOpen_blkBytes_0 bzReadOpen_blk_0 = true := by
  decide +kernel
private theorem bzReadOpen_blk0_lift :
    (liftFnBlockFast bzReadOpenBlockOffs bzReadOpenHints 0 bzReadOpen_blk_0 == some bzReadOpen_ir_0) = true := by
  decide +kernel
private theorem bzReadOpen_blk1_mach :
    checkFnMachBlockBytes bZ2_bzReadOpenAtom.relocs bzReadOpen_blkBytes_1 bzReadOpen_blk_1 = true := by
  decide +kernel
private theorem bzReadOpen_blk1_lift :
    (liftFnBlockFast bzReadOpenBlockOffs bzReadOpenHints 1 bzReadOpen_blk_1 == some bzReadOpen_ir_1) = true := by
  decide +kernel
private theorem bzReadOpen_blk2_mach :
    checkFnMachBlockBytes bZ2_bzReadOpenAtom.relocs bzReadOpen_blkBytes_2 bzReadOpen_blk_2 = true := by
  decide +kernel
private theorem bzReadOpen_blk2_lift :
    (liftFnBlockFast bzReadOpenBlockOffs bzReadOpenHints 2 bzReadOpen_blk_2 == some bzReadOpen_ir_2) = true := by
  decide +kernel
private theorem bzReadOpen_blk3_mach :
    checkFnMachBlockBytes bZ2_bzReadOpenAtom.relocs bzReadOpen_blkBytes_3 bzReadOpen_blk_3 = true := by
  decide +kernel
private theorem bzReadOpen_blk3_lift :
    (liftFnBlockFast bzReadOpenBlockOffs bzReadOpenHints 3 bzReadOpen_blk_3 == some bzReadOpen_ir_3) = true := by
  decide +kernel
private theorem bzReadOpen_blk4_mach :
    checkFnMachBlockBytes bZ2_bzReadOpenAtom.relocs bzReadOpen_blkBytes_4 bzReadOpen_blk_4 = true := by
  decide +kernel
private theorem bzReadOpen_blk4_lift :
    (liftFnBlockFast bzReadOpenBlockOffs bzReadOpenHints 4 bzReadOpen_blk_4 == some bzReadOpen_ir_4) = true := by
  decide +kernel
private theorem bzReadOpen_blk5_mach :
    checkFnMachBlockBytes bZ2_bzReadOpenAtom.relocs bzReadOpen_blkBytes_5 bzReadOpen_blk_5 = true := by
  decide +kernel
private theorem bzReadOpen_blk5_lift :
    (liftFnBlockFast bzReadOpenBlockOffs bzReadOpenHints 5 bzReadOpen_blk_5 == some bzReadOpen_ir_5) = true := by
  decide +kernel
private theorem bzReadOpen_blk6_mach :
    checkFnMachBlockBytes bZ2_bzReadOpenAtom.relocs bzReadOpen_blkBytes_6 bzReadOpen_blk_6 = true := by
  decide +kernel
private theorem bzReadOpen_blk6_lift :
    (liftFnBlockFast bzReadOpenBlockOffs bzReadOpenHints 6 bzReadOpen_blk_6 == some bzReadOpen_ir_6) = true := by
  decide +kernel
private theorem bzReadOpen_blk7_mach :
    checkFnMachBlockBytes bZ2_bzReadOpenAtom.relocs bzReadOpen_blkBytes_7 bzReadOpen_blk_7 = true := by
  decide +kernel
private theorem bzReadOpen_blk7_lift :
    (liftFnBlockFast bzReadOpenBlockOffs bzReadOpenHints 7 bzReadOpen_blk_7 == some bzReadOpen_ir_7) = true := by
  decide +kernel
private theorem bzReadOpen_blk8_mach :
    checkFnMachBlockBytes bZ2_bzReadOpenAtom.relocs bzReadOpen_blkBytes_8 bzReadOpen_blk_8 = true := by
  decide +kernel
private theorem bzReadOpen_blk8_lift :
    (liftFnBlockFast bzReadOpenBlockOffs bzReadOpenHints 8 bzReadOpen_blk_8 == some bzReadOpen_ir_8) = true := by
  decide +kernel
private theorem bzReadOpen_blk9_mach :
    checkFnMachBlockBytes bZ2_bzReadOpenAtom.relocs bzReadOpen_blkBytes_9 bzReadOpen_blk_9 = true := by
  decide +kernel
private theorem bzReadOpen_blk9_lift :
    (liftFnBlockFast bzReadOpenBlockOffs bzReadOpenHints 9 bzReadOpen_blk_9 == some bzReadOpen_ir_9) = true := by
  decide +kernel
private theorem bzReadOpen_blk10_mach :
    checkFnMachBlockBytes bZ2_bzReadOpenAtom.relocs bzReadOpen_blkBytes_10 bzReadOpen_blk_10 = true := by
  decide +kernel
private theorem bzReadOpen_blk10_lift :
    (liftFnBlockFast bzReadOpenBlockOffs bzReadOpenHints 10 bzReadOpen_blk_10 == some bzReadOpen_ir_10) = true := by
  decide +kernel
private theorem bzReadOpen_blk11_mach :
    checkFnMachBlockBytes bZ2_bzReadOpenAtom.relocs bzReadOpen_blkBytes_11 bzReadOpen_blk_11 = true := by
  decide +kernel
private theorem bzReadOpen_blk11_lift :
    (liftFnBlockFast bzReadOpenBlockOffs bzReadOpenHints 11 bzReadOpen_blk_11 == some bzReadOpen_ir_11) = true := by
  decide +kernel
private theorem bzReadOpen_blk12_mach :
    checkFnMachBlockBytes bZ2_bzReadOpenAtom.relocs bzReadOpen_blkBytes_12 bzReadOpen_blk_12 = true := by
  decide +kernel
private theorem bzReadOpen_blk12_lift :
    (liftFnBlockFast bzReadOpenBlockOffs bzReadOpenHints 12 bzReadOpen_blk_12 == some bzReadOpen_ir_12) = true := by
  decide +kernel
private theorem bzReadOpen_blk13_mach :
    checkFnMachBlockBytes bZ2_bzReadOpenAtom.relocs bzReadOpen_blkBytes_13 bzReadOpen_blk_13 = true := by
  decide +kernel
private theorem bzReadOpen_blk13_lift :
    (liftFnBlockFast bzReadOpenBlockOffs bzReadOpenHints 13 bzReadOpen_blk_13 == some bzReadOpen_ir_13) = true := by
  decide +kernel
private theorem bzReadOpen_blk14_mach :
    checkFnMachBlockBytes bZ2_bzReadOpenAtom.relocs bzReadOpen_blkBytes_14 bzReadOpen_blk_14 = true := by
  decide +kernel
private theorem bzReadOpen_blk14_lift :
    (liftFnBlockFast bzReadOpenBlockOffs bzReadOpenHints 14 bzReadOpen_blk_14 == some bzReadOpen_ir_14) = true := by
  decide +kernel
private theorem bzReadOpen_blk15_mach :
    checkFnMachBlockBytes bZ2_bzReadOpenAtom.relocs bzReadOpen_blkBytes_15 bzReadOpen_blk_15 = true := by
  decide +kernel
private theorem bzReadOpen_blk15_lift :
    (liftFnBlockFast bzReadOpenBlockOffs bzReadOpenHints 15 bzReadOpen_blk_15 == some bzReadOpen_ir_15) = true := by
  decide +kernel
private theorem bzReadOpen_blk16_mach :
    checkFnMachBlockBytes bZ2_bzReadOpenAtom.relocs bzReadOpen_blkBytes_16 bzReadOpen_blk_16 = true := by
  decide +kernel
private theorem bzReadOpen_blk16_lift :
    (liftFnBlockFast bzReadOpenBlockOffs bzReadOpenHints 16 bzReadOpen_blk_16 == some bzReadOpen_ir_16) = true := by
  decide +kernel
private theorem bzReadOpen_blk17_mach :
    checkFnMachBlockBytes bZ2_bzReadOpenAtom.relocs bzReadOpen_blkBytes_17 bzReadOpen_blk_17 = true := by
  decide +kernel
private theorem bzReadOpen_blk17_lift :
    (liftFnBlockFast bzReadOpenBlockOffs bzReadOpenHints 17 bzReadOpen_blk_17 == some bzReadOpen_ir_17) = true := by
  decide +kernel
private theorem bzReadOpen_blk18_mach :
    checkFnMachBlockBytes bZ2_bzReadOpenAtom.relocs bzReadOpen_blkBytes_18 bzReadOpen_blk_18 = true := by
  decide +kernel
private theorem bzReadOpen_blk18_lift :
    (liftFnBlockFast bzReadOpenBlockOffs bzReadOpenHints 18 bzReadOpen_blk_18 == some bzReadOpen_ir_18) = true := by
  decide +kernel
private theorem bzReadOpen_blk19_mach :
    checkFnMachBlockBytes bZ2_bzReadOpenAtom.relocs bzReadOpen_blkBytes_19 bzReadOpen_blk_19 = true := by
  decide +kernel
private theorem bzReadOpen_blk19_lift :
    (liftFnBlockFast bzReadOpenBlockOffs bzReadOpenHints 19 bzReadOpen_blk_19 == some bzReadOpen_ir_19) = true := by
  decide +kernel
private theorem bzReadOpen_blk20_mach :
    checkFnMachBlockBytes bZ2_bzReadOpenAtom.relocs bzReadOpen_blkBytes_20 bzReadOpen_blk_20 = true := by
  decide +kernel
private theorem bzReadOpen_blk20_lift :
    (liftFnBlockFast bzReadOpenBlockOffs bzReadOpenHints 20 bzReadOpen_blk_20 == some bzReadOpen_ir_20) = true := by
  decide +kernel
private theorem bzReadOpen_blk21_mach :
    checkFnMachBlockBytes bZ2_bzReadOpenAtom.relocs bzReadOpen_blkBytes_21 bzReadOpen_blk_21 = true := by
  decide +kernel
private theorem bzReadOpen_blk21_lift :
    (liftFnBlockFast bzReadOpenBlockOffs bzReadOpenHints 21 bzReadOpen_blk_21 == some bzReadOpen_ir_21) = true := by
  decide +kernel
private theorem bzReadOpen_blk22_mach :
    checkFnMachBlockBytes bZ2_bzReadOpenAtom.relocs bzReadOpen_blkBytes_22 bzReadOpen_blk_22 = true := by
  decide +kernel
private theorem bzReadOpen_blk22_lift :
    (liftFnBlockFast bzReadOpenBlockOffs bzReadOpenHints 22 bzReadOpen_blk_22 == some bzReadOpen_ir_22) = true := by
  decide +kernel
private theorem bzReadOpen_blk23_mach :
    checkFnMachBlockBytes bZ2_bzReadOpenAtom.relocs bzReadOpen_blkBytes_23 bzReadOpen_blk_23 = true := by
  decide +kernel
private theorem bzReadOpen_blk23_lift :
    (liftFnBlockFast bzReadOpenBlockOffs bzReadOpenHints 23 bzReadOpen_blk_23 == some bzReadOpen_ir_23) = true := by
  decide +kernel
private theorem bzReadOpen_blk24_mach :
    checkFnMachBlockBytes bZ2_bzReadOpenAtom.relocs bzReadOpen_blkBytes_24 bzReadOpen_blk_24 = true := by
  decide +kernel
private theorem bzReadOpen_blk24_lift :
    (liftFnBlockFast bzReadOpenBlockOffs bzReadOpenHints 24 bzReadOpen_blk_24 == some bzReadOpen_ir_24) = true := by
  decide +kernel
private theorem bzReadOpen_blk25_mach :
    checkFnMachBlockBytes bZ2_bzReadOpenAtom.relocs bzReadOpen_blkBytes_25 bzReadOpen_blk_25 = true := by
  decide +kernel
private theorem bzReadOpen_blk25_lift :
    (liftFnBlockFast bzReadOpenBlockOffs bzReadOpenHints 25 bzReadOpen_blk_25 == some bzReadOpen_ir_25) = true := by
  decide +kernel
private theorem bzReadOpen_blk26_mach :
    checkFnMachBlockBytes bZ2_bzReadOpenAtom.relocs bzReadOpen_blkBytes_26 bzReadOpen_blk_26 = true := by
  decide +kernel
private theorem bzReadOpen_blk26_lift :
    (liftFnBlockFast bzReadOpenBlockOffs bzReadOpenHints 26 bzReadOpen_blk_26 == some bzReadOpen_ir_26) = true := by
  decide +kernel
private theorem bzReadOpen_blk27_mach :
    checkFnMachBlockBytes bZ2_bzReadOpenAtom.relocs bzReadOpen_blkBytes_27 bzReadOpen_blk_27 = true := by
  decide +kernel
private theorem bzReadOpen_blk27_lift :
    (liftFnBlockFast bzReadOpenBlockOffs bzReadOpenHints 27 bzReadOpen_blk_27 == some bzReadOpen_ir_27) = true := by
  decide +kernel

theorem bzReadOpen_decompiled :
    checkFnDecompiled bZ2_bzReadOpenAtom bzReadOpenMachCFG bzReadOpenHints bzReadOpenIR = true :=
  checkFnDecompiled_of_perBlock bzReadOpenChunks bzReadOpenTail bzReadOpenBlockOffs bzReadOpen_meta_ok
    (ListForall2.append (.cons bzReadOpen_blk0_mach (.cons bzReadOpen_blk1_mach (.cons bzReadOpen_blk2_mach (.cons bzReadOpen_blk3_mach (.cons bzReadOpen_blk4_mach (.cons bzReadOpen_blk5_mach (.cons bzReadOpen_blk6_mach (.cons bzReadOpen_blk7_mach (.cons bzReadOpen_blk8_mach (.cons bzReadOpen_blk9_mach (.cons bzReadOpen_blk10_mach (.cons bzReadOpen_blk11_mach (.cons bzReadOpen_blk12_mach (.cons bzReadOpen_blk13_mach .nil)))))))))))))) (.cons bzReadOpen_blk14_mach (.cons bzReadOpen_blk15_mach (.cons bzReadOpen_blk16_mach (.cons bzReadOpen_blk17_mach (.cons bzReadOpen_blk18_mach (.cons bzReadOpen_blk19_mach (.cons bzReadOpen_blk20_mach (.cons bzReadOpen_blk21_mach (.cons bzReadOpen_blk22_mach (.cons bzReadOpen_blk23_mach (.cons bzReadOpen_blk24_mach (.cons bzReadOpen_blk25_mach (.cons bzReadOpen_blk26_mach (.cons bzReadOpen_blk27_mach .nil)))))))))))))))
    (ListForall2.append_zipIdx 14 (.cons bzReadOpen_blk0_lift (.cons bzReadOpen_blk1_lift (.cons bzReadOpen_blk2_lift (.cons bzReadOpen_blk3_lift (.cons bzReadOpen_blk4_lift (.cons bzReadOpen_blk5_lift (.cons bzReadOpen_blk6_lift (.cons bzReadOpen_blk7_lift (.cons bzReadOpen_blk8_lift (.cons bzReadOpen_blk9_lift (.cons bzReadOpen_blk10_lift (.cons bzReadOpen_blk11_lift (.cons bzReadOpen_blk12_lift (.cons bzReadOpen_blk13_lift .nil)))))))))))))) (.cons bzReadOpen_blk14_lift (.cons bzReadOpen_blk15_lift (.cons bzReadOpen_blk16_lift (.cons bzReadOpen_blk17_lift (.cons bzReadOpen_blk18_lift (.cons bzReadOpen_blk19_lift (.cons bzReadOpen_blk20_lift (.cons bzReadOpen_blk21_lift (.cons bzReadOpen_blk22_lift (.cons bzReadOpen_blk23_lift (.cons bzReadOpen_blk24_lift (.cons bzReadOpen_blk25_lift (.cons bzReadOpen_blk26_lift (.cons bzReadOpen_blk27_lift .nil)))))))))))))))

theorem bzReadOpen_all64 : bzReadOpenHints.allBlockIn64 = true := by
  decide +kernel

theorem bzReadOpen_relocs_eq : bZ2_bzReadOpenAtom.relocs = [{ offset := 0x94, kind := .call26, target := .sym "ferror" false, addend := 0 }, { offset := 0xb4, kind := .call26, target := .sym "malloc" false, addend := 0 }, { offset := 0x130, kind := .call26, target := .sym "BZ2_bzDecompressInit" false, addend := 0 }, { offset := 0x144, kind := .call26, target := .sym "free" false, addend := 0 }] := rfl

-- Call/tail-call relocation offsets by target:
--   .sym "BZ2_bzDecompressInit" false => [0x130]
--   .sym "ferror" false => [0x94]
--   .sym "free" false => [0x144]
--   .sym "malloc" false => [0xb4]
theorem bzReadOpen_noVen (pl : LinkPlacement) {sym : TargetRef}
    (hven : ∀ off ∈ [0x94, 0xb4, 0x130, 0x144], pl.veneerAt bZ2_bzReadOpenAtom.id off = none) :
    ∀ r ∈ bZ2_bzReadOpenAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt bZ2_bzReadOpenAtom.id r.offset = none := by
  intro r hr hkind _
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hall : (bZ2_bzReadOpenAtom.relocs.all fun r =>
      !(r.kind == .call26 || r.kind == .jump26) || ([0x94, 0xb4, 0x130, 0x144].contains r.offset)) = true := by
    decide +kernel
  have hmem := List.all_eq_true.mp hall r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h] at hnot
  · exact hcon

theorem bzReadOpen_noVen_at (pl : LinkPlacement) {sym : TargetRef} (offs : List Nat)
    (hven : ∀ off ∈ offs, pl.veneerAt bZ2_bzReadOpenAtom.id off = none)
    (hoffs : (bZ2_bzReadOpenAtom.relocs.all fun r =>
      !((r.kind == .call26 || r.kind == .jump26) && (r.target == sym)) || offs.contains r.offset) = true := by decide +kernel) :
    ∀ r ∈ bZ2_bzReadOpenAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt bZ2_bzReadOpenAtom.id r.offset = none := by
  intro r hr hkind hsym
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hmem := List.all_eq_true.mp hoffs r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h, hsym] at hnot
  · exact hcon

end Bzip2ProofLib.Decomp.BZ2_bzReadOpen
