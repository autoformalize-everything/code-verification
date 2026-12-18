/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Lift.FnSound
public import ProofLib.VDec.Lift.FnCert
public import Bzip2ProofLib.Atoms.Blocksort

/-!
# Decompiled `LowIR` + Translation Certificate for `fallbackSimpleSort` (`.text.fallbackSimpleSort`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Bzip2ProofLib.Decomp.fallbackSimpleSort

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift Bzip2ProofLib.Atoms.Blocksort

private def fallbackSimpleSort_blkBytes_0 : List (BitVec 8) :=
  [0x68#8, 0x00#8, 0x02#8, 0x6b#8, 0xc0#8, 0x08#8, 0x00#8, 0x54#8]

@[expose] def fallbackSimpleSort_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .addSubShift .W32 .SUBS (.gpr 8#5) (.gpr 3#5) (.gpr 2#5) .LSL 0 }
    ],
    term := some { inst := .bCond .EQ 0x118#64 } }

private def fallbackSimpleSort_blkBytes_1 : List (BitVec 8) :=
  [0x1f#8, 0x11#8, 0x00#8, 0x71#8, 0x0b#8, 0x04#8, 0x00#8, 0x54#8]

@[expose] def fallbackSimpleSort_blk_1 : FnMachBlock :=
  { startOff := 8,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 4#12 false }
    ],
    term := some { inst := .bCond .LT 0x80#64 } }

private def fallbackSimpleSort_blkBytes_2 : List (BitVec 8) :=
  [0x69#8, 0x10#8, 0x00#8, 0x51#8, 0x3f#8, 0x01#8, 0x02#8, 0x6b#8, 0xab#8, 0x03#8, 0x00#8, 0x54#8]

@[expose] def fallbackSimpleSort_blk_2 : FnMachBlock :=
  { startOff := 16,
    insts := [
      { inst := .addSubImm .W32 .SUB (.gpr 9#5) (.gpr 3#5) 4#12 false },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 9#5) (.gpr 2#5) .LSL 0 }
    ],
    term := some { inst := .bCond .LT 0x74#64 } }

private def fallbackSimpleSort_blkBytes_3 : List (BitVec 8) :=
  [0x68#8, 0x7c#8, 0x40#8, 0x93#8, 0x2a#8, 0x7d#8, 0x40#8, 0x93#8, 0x49#8, 0x7c#8, 0x40#8, 0x93#8, 0x0b#8, 0x11#8, 0x00#8, 0xd1#8, 0xec#8, 0x03#8, 0x08#8, 0xaa#8, 0x06#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def fallbackSimpleSort_blk_3 : FnMachBlock :=
  { startOff := 28,
    insts := [
      { inst := .bitfield .W64 .SBFM (.gpr 8#5) (.gpr 3#5) 0 31 },
      { inst := .bitfield .W64 .SBFM (.gpr 10#5) (.gpr 9#5) 0 31 },
      { inst := .bitfield .W64 .SBFM (.gpr 9#5) (.gpr 2#5) 0 31 },
      { inst := .addSubImm .W64 .SUB (.gpr 11#5) (.gpr 8#5) 4#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 12#5) (.xzr) (.gpr 8#5) .LSL 0 }
    ],
    term := some { inst := .b 0x18#64 } }

private def fallbackSimpleSort_blkBytes_4 : List (BitVec 8) :=
  [0x5f#8, 0x01#8, 0x09#8, 0xeb#8, 0x4a#8, 0x05#8, 0x00#8, 0xd1#8, 0x8c#8, 0x05#8, 0x00#8, 0xd1#8, 0x0d#8, 0xd8#8, 0x2e#8, 0xb8#8, 0x4d#8, 0x02#8, 0x00#8, 0x54#8]

@[expose] def fallbackSimpleSort_blk_4 : FnMachBlock :=
  { startOff := 52,
    insts := [
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 10#5) (.gpr 9#5) .LSL 0 },
      { inst := .addSubImm .W64 .SUB (.gpr 10#5) (.gpr 10#5) 1#12 false },
      { inst := .addSubImm .W64 .SUB (.gpr 12#5) (.gpr 12#5) 1#12 false },
      { inst := .str .W32 (.gpr 13#5) (.RegOffset (.gpr 0#5) (.gpr 14#5) .SXTW 2) }
    ],
    term := some { inst := .bCond .LE 0x48#64 } }

private def fallbackSimpleSort_blkBytes_5 : List (BitVec 8) :=
  [0x0d#8, 0x78#8, 0xaa#8, 0xb8#8, 0x5f#8, 0x01#8, 0x0b#8, 0xeb#8, 0xee#8, 0x03#8, 0x0a#8, 0x2a#8, 0x0c#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def fallbackSimpleSort_blk_5 : FnMachBlock :=
  { startOff := 72,
    insts := [
      { inst := .ldr .W64 .W32 true (.gpr 13#5) (.RegOffset (.gpr 0#5) (.gpr 10#5) .UXTX 2) },
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 10#5) (.gpr 11#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 14#5) (.xzr) (.gpr 10#5) .LSL 0 }
    ],
    term := some { inst := .bCond .GT 0xffffffffffffffe0#64 } }

private def fallbackSimpleSort_blkBytes_6 : List (BitVec 8) :=
  [0x2f#8, 0x78#8, 0x6d#8, 0xb8#8, 0xee#8, 0x03#8, 0x0a#8, 0x2a#8, 0xf0#8, 0x03#8, 0x0c#8, 0xaa#8]

@[expose] def fallbackSimpleSort_blk_6 : FnMachBlock :=
  { startOff := 88,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 15#5) (.RegOffset (.gpr 1#5) (.gpr 13#5) .UXTX 2) },
      { inst := .logicalShift .W32 .ORR (.gpr 14#5) (.xzr) (.gpr 10#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 16#5) (.xzr) (.gpr 12#5) .LSL 0 }
    ],
    term := none }

private def fallbackSimpleSort_blkBytes_7 : List (BitVec 8) :=
  [0x11#8, 0x78#8, 0x70#8, 0xb8#8, 0x32#8, 0x78#8, 0x71#8, 0xb8#8, 0xff#8, 0x01#8, 0x12#8, 0x6b#8, 0x29#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def fallbackSimpleSort_blk_7 : FnMachBlock :=
  { startOff := 100,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 17#5) (.RegOffset (.gpr 0#5) (.gpr 16#5) .UXTX 2) },
      { inst := .ldr .W32 .W32 false (.gpr 18#5) (.RegOffset (.gpr 1#5) (.gpr 17#5) .UXTX 2) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 15#5) (.gpr 18#5) .LSL 0 }
    ],
    term := some { inst := .bCond .LS 0xffffffffffffffc4#64 } }

private def fallbackSimpleSort_blkBytes_8 : List (BitVec 8) :=
  [0x10#8, 0x12#8, 0x00#8, 0x91#8, 0x11#8, 0xd8#8, 0x2e#8, 0xb8#8, 0xce#8, 0x11#8, 0x00#8, 0x11#8, 0x1f#8, 0x02#8, 0x08#8, 0xeb#8, 0x0d#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def fallbackSimpleSort_blk_8 : FnMachBlock :=
  { startOff := 116,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 16#5) (.gpr 16#5) 4#12 false },
      { inst := .str .W32 (.gpr 17#5) (.RegOffset (.gpr 0#5) (.gpr 14#5) .SXTW 2) },
      { inst := .addSubImm .W32 .ADD (.gpr 14#5) (.gpr 14#5) 4#12 false },
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 16#5) (.gpr 8#5) .LSL 0 }
    ],
    term := some { inst := .bCond .LE 0xffffffffffffffe0#64 } }

private def fallbackSimpleSort_blkBytes_9 : List (BitVec 8) :=
  [0xeb#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def fallbackSimpleSort_blk_9 : FnMachBlock :=
  { startOff := 136,
    insts := [
    ],
    term := some { inst := .b 0xffffffffffffffac#64 } }

private def fallbackSimpleSort_blkBytes_10 : List (BitVec 8) :=
  [0x7f#8, 0x00#8, 0x02#8, 0x6b#8, 0x6d#8, 0x04#8, 0x00#8, 0x54#8]

@[expose] def fallbackSimpleSort_blk_10 : FnMachBlock :=
  { startOff := 140,
    insts := [
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 3#5) (.gpr 2#5) .LSL 0 }
    ],
    term := some { inst := .bCond .LE 0x8c#64 } }

private def fallbackSimpleSort_blkBytes_11 : List (BitVec 8) :=
  [0xe9#8, 0x03#8, 0x03#8, 0x2a#8, 0x4a#8, 0x7c#8, 0x40#8, 0x93#8, 0x0b#8, 0xc8#8, 0x23#8, 0x8b#8, 0x29#8, 0x7d#8, 0x40#8, 0x93#8, 0xe8#8, 0x03#8, 0x1f#8, 0x2a#8, 0xec#8, 0x03#8, 0x09#8, 0xaa#8, 0x08#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def fallbackSimpleSort_blk_11 : FnMachBlock :=
  { startOff := 148,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 9#5) (.xzr) (.gpr 3#5) .LSL 0 },
      { inst := .bitfield .W64 .SBFM (.gpr 10#5) (.gpr 2#5) 0 31 },
      { inst := .addSubExt .W64 .ADD (.gpr 11#5) (.gpr 0#5) (.gpr 3#5) .SXTW 2 },
      { inst := .bitfield .W64 .SBFM (.gpr 9#5) (.gpr 9#5) 0 31 },
      { inst := .logicalShift .W32 .ORR (.gpr 8#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 12#5) (.xzr) (.gpr 9#5) .LSL 0 }
    ],
    term := some { inst := .b 0x20#64 } }

private def fallbackSimpleSort_blkBytes_12 : List (BitVec 8) :=
  [0x6e#8, 0x00#8, 0x0f#8, 0x4b#8]

@[expose] def fallbackSimpleSort_blk_12 : FnMachBlock :=
  { startOff := 176,
    insts := [
      { inst := .addSubShift .W32 .SUB (.gpr 14#5) (.gpr 3#5) (.gpr 15#5) .LSL 0 }
    ],
    term := none }

private def fallbackSimpleSort_blkBytes_13 : List (BitVec 8) :=
  [0x0e#8, 0xc8#8, 0x2e#8, 0x8b#8, 0x9f#8, 0x01#8, 0x0a#8, 0xeb#8, 0x08#8, 0x05#8, 0x00#8, 0x11#8, 0x6b#8, 0x11#8, 0x00#8, 0xd1#8, 0xcd#8, 0xc1#8, 0x1f#8, 0xb8#8, 0xad#8, 0x02#8, 0x00#8, 0x54#8]

@[expose] def fallbackSimpleSort_blk_13 : FnMachBlock :=
  { startOff := 180,
    insts := [
      { inst := .addSubExt .W64 .ADD (.gpr 14#5) (.gpr 0#5) (.gpr 14#5) .SXTW 2 },
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 12#5) (.gpr 10#5) .LSL 0 },
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 8#5) 1#12 false },
      { inst := .addSubImm .W64 .SUB (.gpr 11#5) (.gpr 11#5) 4#12 false },
      { inst := .str .W32 (.gpr 13#5) (.UnscaledOffset (.gpr 14#5) 0xfffffffffffffffc#64) }
    ],
    term := some { inst := .bCond .LE 0x54#64 } }

private def fallbackSimpleSort_blkBytes_14 : List (BitVec 8) :=
  [0xee#8, 0x03#8, 0x0c#8, 0xaa#8, 0x8c#8, 0x05#8, 0x00#8, 0xd1#8, 0x0d#8, 0x78#8, 0xac#8, 0xb8#8, 0xdf#8, 0x01#8, 0x09#8, 0xeb#8, 0xcc#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def fallbackSimpleSort_blk_14 : FnMachBlock :=
  { startOff := 204,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 14#5) (.xzr) (.gpr 12#5) .LSL 0 },
      { inst := .addSubImm .W64 .SUB (.gpr 12#5) (.gpr 12#5) 1#12 false },
      { inst := .ldr .W64 .W32 true (.gpr 13#5) (.RegOffset (.gpr 0#5) (.gpr 12#5) .UXTX 2) },
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 14#5) (.gpr 9#5) .LSL 0 }
    ],
    term := some { inst := .bCond .GT 0xffffffffffffffd8#64 } }

private def fallbackSimpleSort_blkBytes_15 : List (BitVec 8) :=
  [0x2e#8, 0x78#8, 0x6d#8, 0xb8#8, 0xf0#8, 0x03#8, 0x0b#8, 0xaa#8, 0xef#8, 0x03#8, 0x08#8, 0x2a#8, 0xf1#8, 0x03#8, 0x0b#8, 0xaa#8]

@[expose] def fallbackSimpleSort_blk_15 : FnMachBlock :=
  { startOff := 224,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 14#5) (.RegOffset (.gpr 1#5) (.gpr 13#5) .UXTX 2) },
      { inst := .logicalShift .W64 .ORR (.gpr 16#5) (.xzr) (.gpr 11#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 15#5) (.xzr) (.gpr 8#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 17#5) (.xzr) (.gpr 11#5) .LSL 0 }
    ],
    term := none }

private def fallbackSimpleSort_blkBytes_16 : List (BitVec 8) :=
  [0x32#8, 0x46#8, 0x40#8, 0xb8#8, 0x22#8, 0x78#8, 0x72#8, 0xb8#8, 0xdf#8, 0x01#8, 0x02#8, 0x6b#8, 0xa9#8, 0xfd#8, 0xff#8, 0x54#8]

@[expose] def fallbackSimpleSort_blk_16 : FnMachBlock :=
  { startOff := 240,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 18#5) (.PostIndex (.gpr 17#5) 0x4#64) },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.RegOffset (.gpr 1#5) (.gpr 18#5) .UXTX 2) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 14#5) (.gpr 2#5) .LSL 0 }
    ],
    term := some { inst := .bCond .LS 0xffffffffffffffb4#64 } }

private def fallbackSimpleSort_blkBytes_17 : List (BitVec 8) :=
  [0xef#8, 0x05#8, 0x00#8, 0x51#8, 0x12#8, 0xc2#8, 0x1f#8, 0xb8#8, 0xf0#8, 0x03#8, 0x11#8, 0xaa#8, 0xff#8, 0x05#8, 0x00#8, 0x31#8, 0x01#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def fallbackSimpleSort_blk_17 : FnMachBlock :=
  { startOff := 256,
    insts := [
      { inst := .addSubImm .W32 .SUB (.gpr 15#5) (.gpr 15#5) 1#12 false },
      { inst := .str .W32 (.gpr 18#5) (.UnscaledOffset (.gpr 16#5) 0xfffffffffffffffc#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 16#5) (.xzr) (.gpr 17#5) .LSL 0 },
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 15#5) 1#12 false }
    ],
    term := some { inst := .bCond .NE 0xffffffffffffffe0#64 } }

private def fallbackSimpleSort_blkBytes_18 : List (BitVec 8) :=
  [0x6e#8, 0x04#8, 0x00#8, 0x11#8, 0xe7#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def fallbackSimpleSort_blk_18 : FnMachBlock :=
  { startOff := 276,
    insts := [
      { inst := .addSubImm .W32 .ADD (.gpr 14#5) (.gpr 3#5) 1#12 false }
    ],
    term := some { inst := .b 0xffffffffffffff9c#64 } }

private def fallbackSimpleSort_blkBytes_19 : List (BitVec 8) :=
  [0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def fallbackSimpleSort_blk_19 : FnMachBlock :=
  { startOff := 284,
    insts := [
    ],
    term := some { inst := .ret (.gpr 30#5) } }

@[expose] def fallbackSimpleSortMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [],
    blocks := (List.append [fallbackSimpleSort_blk_0, fallbackSimpleSort_blk_1, fallbackSimpleSort_blk_2, fallbackSimpleSort_blk_3, fallbackSimpleSort_blk_4, fallbackSimpleSort_blk_5, fallbackSimpleSort_blk_6, fallbackSimpleSort_blk_7, fallbackSimpleSort_blk_8, fallbackSimpleSort_blk_9] [fallbackSimpleSort_blk_10, fallbackSimpleSort_blk_11, fallbackSimpleSort_blk_12, fallbackSimpleSort_blk_13, fallbackSimpleSort_blk_14, fallbackSimpleSort_blk_15, fallbackSimpleSort_blk_16, fallbackSimpleSort_blk_17, fallbackSimpleSort_blk_18, fallbackSimpleSort_blk_19]) }

@[expose] def fallbackSimpleSort_blockIns_c0 : List FnBlockInHint := [
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 3#5, .i64), (.gpr 2#5, .i64), (.gpr 0#5, .i64), (.gpr 1#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 3#5, .i64), (.gpr 2#5, .i64), (.gpr 0#5, .i64), (.gpr 1#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 3#5, .i64), (.gpr 9#5, .i64), (.gpr 2#5, .i64), (.gpr 0#5, .i64), (.gpr 1#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 10#5, .i64), (.gpr 9#5, .i64), (.gpr 12#5, .i64), (.gpr 0#5, .i64), (.gpr 14#5, .i64), (.gpr 13#5, .i64), (.gpr 3#5, .i64), (.gpr 2#5, .i64), (.gpr 11#5, .i64), (.gpr 1#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 10#5, .i64), (.gpr 11#5, .i64), (.gpr 9#5, .i64), (.gpr 12#5, .i64), (.gpr 1#5, .i64), (.gpr 3#5, .i64), (.gpr 2#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 1#5, .i64), (.gpr 13#5, .i64), (.gpr 10#5, .i64), (.gpr 12#5, .i64), (.gpr 0#5, .i64), (.gpr 9#5, .i64), (.gpr 8#5, .i64), (.gpr 3#5, .i64), (.gpr 2#5, .i64), (.gpr 11#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 16#5, .i64), (.gpr 1#5, .i64), (.gpr 15#5, .i64), (.gpr 10#5, .i64), (.gpr 9#5, .i64), (.gpr 12#5, .i64), (.gpr 14#5, .i64), (.gpr 13#5, .i64), (.gpr 8#5, .i64), (.gpr 3#5, .i64), (.gpr 2#5, .i64), (.gpr 11#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 16#5, .i64), (.gpr 0#5, .i64), (.gpr 14#5, .i64), (.gpr 17#5, .i64), (.gpr 8#5, .i64), (.gpr 1#5, .i64), (.gpr 15#5, .i64), (.gpr 10#5, .i64), (.gpr 9#5, .i64), (.gpr 12#5, .i64), (.gpr 13#5, .i64), (.gpr 3#5, .i64), (.gpr 2#5, .i64), (.gpr 11#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 10#5, .i64), (.gpr 9#5, .i64), (.gpr 12#5, .i64), (.gpr 0#5, .i64), (.gpr 14#5, .i64), (.gpr 13#5, .i64), (.gpr 3#5, .i64), (.gpr 2#5, .i64), (.gpr 11#5, .i64), (.gpr 1#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 3#5, .i64), (.gpr 2#5, .i64), (.gpr 0#5, .i64), (.gpr 1#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 3#5, .i64), (.gpr 2#5, .i64), (.gpr 0#5, .i64), (.gpr 1#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 3#5, .i64), (.gpr 15#5, .i64), (.gpr 0#5, .i64), (.gpr 12#5, .i64), (.gpr 10#5, .i64), (.gpr 8#5, .i64), (.gpr 11#5, .i64), (.gpr 13#5, .i64), (.gpr 9#5, .i64), (.gpr 1#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 14#5, .i64), (.gpr 12#5, .i64), (.gpr 10#5, .i64), (.gpr 8#5, .i64), (.gpr 11#5, .i64), (.gpr 13#5, .i64), (.gpr 9#5, .i64), (.gpr 1#5, .i64), (.gpr 3#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 12#5, .i64), (.gpr 0#5, .i64), (.gpr 9#5, .i64), (.gpr 10#5, .i64), (.gpr 8#5, .i64), (.gpr 11#5, .i64), (.gpr 1#5, .i64), (.gpr 3#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 1#5, .i64), (.gpr 13#5, .i64), (.gpr 11#5, .i64), (.gpr 8#5, .i64), (.gpr 3#5, .i64), (.gpr 0#5, .i64), (.gpr 12#5, .i64), (.gpr 10#5, .i64), (.gpr 9#5, .i64)], hasFlags := false }
]

@[expose] def fallbackSimpleSort_blockIns_c1 : List FnBlockInHint := [
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 17#5, .i64), (.gpr 1#5, .i64), (.gpr 14#5, .i64), (.gpr 3#5, .i64), (.gpr 15#5, .i64), (.gpr 16#5, .i64), (.gpr 0#5, .i64), (.gpr 12#5, .i64), (.gpr 10#5, .i64), (.gpr 8#5, .i64), (.gpr 11#5, .i64), (.gpr 13#5, .i64), (.gpr 9#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 15#5, .i64), (.gpr 16#5, .i64), (.gpr 18#5, .i64), (.gpr 17#5, .i64), (.gpr 1#5, .i64), (.gpr 14#5, .i64), (.gpr 3#5, .i64), (.gpr 0#5, .i64), (.gpr 12#5, .i64), (.gpr 10#5, .i64), (.gpr 8#5, .i64), (.gpr 11#5, .i64), (.gpr 13#5, .i64), (.gpr 9#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 3#5, .i64), (.gpr 0#5, .i64), (.gpr 12#5, .i64), (.gpr 10#5, .i64), (.gpr 8#5, .i64), (.gpr 11#5, .i64), (.gpr 13#5, .i64), (.gpr 9#5, .i64), (.gpr 1#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [], hasFlags := false }
]

@[expose] def fallbackSimpleSortHints : FnHints :=
  { layout := {
      frameSize := 0,
      maxCalleeStack := 0,
      regions := [] },
    blockIns := (List.append fallbackSimpleSort_blockIns_c0 fallbackSimpleSort_blockIns_c1),
    retRegs := [] }

-- Block 0 (%0=x0, %1=x1, %2=x2, %3=x3)
@[expose] def fallbackSimpleSort_ir_0 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [0],  -- %4
      .pure .trunc64to32 [2],  -- %5
      .pure .sub32 [1, 0],  -- %6
      .pure .subFlags32 [2, 1],  -- %7
      .pure .zext32to64 [1]  -- %8
    ],
    term := .condBr (.flags .EQ 1) 19 [] 1 [0, 5, 6, 8, 7] }

-- Block 1 (%0=x8, %1=x3, %2=x2, %3=x0, %4=x1)
@[expose] def fallbackSimpleSort_ir_1 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [4],  -- %5
      .pure (.const32 0x4#32) [],  -- %6
      .pure .sub32 [1, 0],  -- %7
      .pure .subFlags32 [2, 1]  -- %8
    ],
    term := .condBr (.flags .LT 0) 10 [7, 6, 5, 4] 2 [7, 6, 5, 4] }

-- Block 2 (%0=x3, %1=x2, %2=x0, %3=x1)
@[expose] def fallbackSimpleSort_ir_2 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [3],  -- %4
      .pure (.const32 0x4#32) [],  -- %5
      .pure .sub32 [1, 0],  -- %6
      .pure .trunc64to32 [5],  -- %7
      .pure .sub32 [1, 0],  -- %8
      .pure .subFlags32 [2, 1],  -- %9
      .pure .zext32to64 [3]  -- %10
    ],
    term := .condBr (.flags .LT 1) 10 [10, 9, 8, 7] 3 [10, 0, 9, 8, 7] }

-- Block 3 (%0=x3, %1=x9, %2=x2, %3=x0, %4=x1)
@[expose] def fallbackSimpleSort_ir_3 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.sbfm64 0 31) [4],  -- %5
      .pure (.sbfm64 0 31) [4],  -- %6
      .pure (.sbfm64 0 31) [4],  -- %7
      .pure (.const64 0x4#64) [],  -- %8
      .pure .sub64 [3, 0],  -- %9
      .pure (.const64 0x0#64) [],  -- %10
      .pure .or64 [0, 5]  -- %11
    ],
    term := .jump 5 [8, 5, 2, 4, 0, 7, 11, 9, 6] }

-- Block 4 (%0=x10, %1=x9, %2=x12, %3=x0, %4=x14, %5=x13, %6=x3, %7=x2, %8=x11, %9=x1, %10=x8)
@[expose] def fallbackSimpleSort_ir_4 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .sub64 [10, 9],  -- %11
      .pure .subFlags64 [11, 10],  -- %12
      .pure (.const64 0x1#64) [],  -- %13
      .pure .sub64 [13, 0],  -- %14
      .pure (.const64 0x1#64) [],  -- %15
      .pure .sub64 [13, 0],  -- %16
      .pure .trunc64to32 [12],  -- %17
      .pure .sext32to64 [0],  -- %18
      .pure (.shl64Imm 2) [0],  -- %19
      .pure .add64 [16, 0],  -- %20
      .pure .trunc64to32 [15],  -- %21
      .store .W32 1 0  -- effect
    ],
    term := .condBr (.flags .LE 9) 10 [15, 14, 18, 12] 5 [18, 7, 13, 20, 5, 12, 15, 14, 11] }

-- Block 5 (%0=x0, %1=x10, %2=x11, %3=x9, %4=x12, %5=x1, %6=x3, %7=x2, %8=x8)
@[expose] def fallbackSimpleSort_ir_5 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.shl64Imm 2) [7],  -- %9
      .pure .add64 [9, 0],  -- %10
      .load .W32 true true 0,  -- %11
      .pure .sub64 [10, 9],  -- %12
      .pure .subFlags64 [11, 10],  -- %13
      .pure (.const32 0x0#32) [],  -- %14
      .pure .trunc64to32 [13],  -- %15
      .pure .or32 [1, 0],  -- %16
      .pure .zext32to64 [0]  -- %17
    ],
    term := .condBr (.flags .GT 4) 4 [16, 14, 13, 17, 0, 6, 11, 10, 15, 12, 9] 6 [12, 6, 16, 13, 17, 14, 9, 11, 10, 15] }

-- Block 6 (%0=x1, %1=x13, %2=x10, %3=x12, %4=x0, %5=x9, %6=x8, %7=x3, %8=x2, %9=x11)
@[expose] def fallbackSimpleSort_ir_6 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.shl64Imm 2) [8],  -- %10
      .pure .add64 [10, 0],  -- %11
      .load .W32 false false 0,  -- %12
      .pure (.const32 0x0#32) [],  -- %13
      .pure .trunc64to32 [11],  -- %14
      .pure .or32 [1, 0],  -- %15
      .pure (.const64 0x0#64) [],  -- %16
      .pure .or64 [0, 13],  -- %17
      .pure .zext32to64 [5],  -- %18
      .pure .zext32to64 [3]  -- %19
    ],
    term := .jump 7 [15, 2, 19, 1, 17, 14, 16, 0, 18, 13, 12, 11, 10] }

-- Block 7 (%0=x0, %1=x16, %2=x1, %3=x15, %4=x10, %5=x9, %6=x12, %7=x14, %8=x13, %9=x8, %10=x3, %11=x2, %12=x11)
@[expose] def fallbackSimpleSort_ir_7 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.shl64Imm 2) [11],  -- %13
      .pure .add64 [13, 0],  -- %14
      .load .W32 false false 0,  -- %15
      .pure .zext32to64 [0],  -- %16
      .pure (.shl64Imm 2) [0],  -- %17
      .pure .add64 [15, 0],  -- %18
      .load .W32 false false 0,  -- %19
      .pure .trunc64to32 [16],  -- %20
      .pure .sub32 [0, 1],  -- %21
      .pure .subFlags32 [1, 2],  -- %22
      .pure .zext32to64 [7]  -- %23
    ],
    term := .condBr (.flags .LS 1) 4 [19, 18, 17, 23, 16, 15, 13, 12, 11, 21, 14] 8 [22, 23, 16, 0, 14, 21, 20, 19, 18, 17, 15, 13, 12, 11] }

-- Block 8 (%0=x16, %1=x0, %2=x14, %3=x17, %4=x8, %5=x1, %6=x15, %7=x10, %8=x9, %9=x12, %10=x13, %11=x3, %12=x2, %13=x11)
@[expose] def fallbackSimpleSort_ir_8 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x4#64) [],  -- %14
      .pure .add64 [14, 0],  -- %15
      .pure .trunc64to32 [13],  -- %16
      .pure .sext32to64 [0],  -- %17
      .pure (.shl64Imm 2) [0],  -- %18
      .pure .add64 [17, 0],  -- %19
      .pure .trunc64to32 [16],  -- %20
      .store .W32 1 0,  -- effect
      .pure .trunc64to32 [18],  -- %21
      .pure (.const32 0x4#32) [],  -- %22
      .pure .add32 [1, 0],  -- %23
      .pure .sub64 [8, 19],  -- %24
      .pure .subFlags64 [9, 20],  -- %25
      .pure .zext32to64 [2],  -- %26
      .pure .zext32to64 [3]  -- %27
    ],
    term := .condBr (.flags .LE 2) 7 [26, 12, 22, 21, 20, 19, 18, 1, 17, 23, 16, 15, 14] 9 [20, 19, 18, 26, 0, 17, 16, 15, 14, 22, 23] }

-- Block 9 (%0=x10, %1=x9, %2=x12, %3=x0, %4=x14, %5=x13, %6=x3, %7=x2, %8=x11, %9=x1, %10=x8)
@[expose] def fallbackSimpleSort_ir_9 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .jump 4 [10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] }

-- Block 10 (%0=x3, %1=x2, %2=x0, %3=x1)
@[expose] def fallbackSimpleSort_ir_10 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [3],  -- %4
      .pure .trunc64to32 [3],  -- %5
      .pure .sub32 [1, 0],  -- %6
      .pure .subFlags32 [2, 1]  -- %7
    ],
    term := .condBr (.flags .LE 0) 19 [] 11 [7, 6, 5, 4] }

-- Block 11 (%0=x3, %1=x2, %2=x0, %3=x1)
@[expose] def fallbackSimpleSort_ir_11 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %4
      .pure .trunc64to32 [4],  -- %5
      .pure .or32 [1, 0],  -- %6
      .pure (.sbfm64 0 31) [5],  -- %7
      .pure .trunc64to32 [7],  -- %8
      .pure .sext32to64 [0],  -- %9
      .pure (.shl64Imm 2) [0],  -- %10
      .pure .add64 [8, 0],  -- %11
      .pure .zext32to64 [5],  -- %12
      .pure (.sbfm64 0 31) [0],  -- %13
      .pure (.const32 0x0#32) [],  -- %14
      .pure (.const32 0x0#32) [],  -- %15
      .pure .or32 [1, 0],  -- %16
      .pure (.const64 0x0#64) [],  -- %17
      .pure .or64 [0, 4],  -- %18
      .pure .zext32to64 [2]  -- %19
    ],
    term := .jump 14 [1, 17, 6, 12, 0, 8, 16, 19] }

-- Block 12 (%0=x3, %1=x15, %2=x0, %3=x12, %4=x10, %5=x8, %6=x11, %7=x13, %8=x9, %9=x1)
@[expose] def fallbackSimpleSort_ir_12 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [9],  -- %10
      .pure .trunc64to32 [9],  -- %11
      .pure .sub32 [1, 0],  -- %12
      .pure .zext32to64 [0]  -- %13
    ],
    term := .jump 13 [11, 0, 10, 9, 8, 7, 6, 5, 4, 13] }

-- Block 13 (%0=x0, %1=x14, %2=x12, %3=x10, %4=x8, %5=x11, %6=x13, %7=x9, %8=x1, %9=x3)
@[expose] def fallbackSimpleSort_ir_13 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [8],  -- %10
      .pure .sext32to64 [0],  -- %11
      .pure (.shl64Imm 2) [0],  -- %12
      .pure .add64 [12, 0],  -- %13
      .pure .sub64 [11, 10],  -- %14
      .pure .subFlags64 [12, 11],  -- %15
      .pure .trunc64to32 [11],  -- %16
      .pure (.const32 0x1#32) [],  -- %17
      .pure .add32 [1, 0],  -- %18
      .pure (.const64 0x4#64) [],  -- %19
      .pure .sub64 [14, 0],  -- %20
      .pure (.const64 0xfffffffffffffffc#64) [],  -- %21
      .pure .add64 [8, 0],  -- %22
      .pure .trunc64to32 [16],  -- %23
      .store .W32 1 0,  -- effect
      .pure .zext32to64 [5]  -- %24
    ],
    term := .condBr (.flags .LE 9) 19 [] 14 [22, 24, 17, 21, 0, 4, 16, 15] }

-- Block 14 (%0=x12, %1=x0, %2=x9, %3=x10, %4=x8, %5=x11, %6=x1, %7=x3)
@[expose] def fallbackSimpleSort_ir_14 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %8
      .pure .or64 [0, 8],  -- %9
      .pure (.const64 0x1#64) [],  -- %10
      .pure .sub64 [10, 0],  -- %11
      .pure (.shl64Imm 2) [0],  -- %12
      .pure .add64 [11, 0],  -- %13
      .load .W32 true true 0,  -- %14
      .pure .sub64 [5, 12],  -- %15
      .pure .subFlags64 [6, 13]  -- %16
    ],
    term := .condBr (.flags .GT 0) 13 [15, 7, 5, 13, 12, 11, 2, 14, 10, 9] 15 [10, 2, 11, 12, 9, 15, 5, 13, 14] }

-- Block 15 (%0=x1, %1=x13, %2=x11, %3=x8, %4=x3, %5=x0, %6=x12, %7=x10, %8=x9)
@[expose] def fallbackSimpleSort_ir_15 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.shl64Imm 2) [7],  -- %9
      .pure .add64 [9, 0],  -- %10
      .load .W32 false false 0,  -- %11
      .pure (.const64 0x0#64) [],  -- %12
      .pure .or64 [0, 10],  -- %13
      .pure (.const32 0x0#32) [],  -- %14
      .pure .trunc64to32 [11],  -- %15
      .pure .or32 [1, 0],  -- %16
      .pure (.const64 0x0#64) [],  -- %17
      .pure .or64 [0, 15],  -- %18
      .pure .zext32to64 [7],  -- %19
      .pure .zext32to64 [3]  -- %20
    ],
    term := .jump 16 [2, 20, 1, 16, 0, 7, 15, 14, 13, 17, 18, 19, 12] }

-- Block 16 (%0=x17, %1=x1, %2=x14, %3=x3, %4=x15, %5=x16, %6=x0, %7=x12, %8=x10, %9=x8, %10=x11, %11=x13, %12=x9)
@[expose] def fallbackSimpleSort_ir_16 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x4#64) [],  -- %13
      .pure .add64 [13, 0],  -- %14
      .load .W32 false false 14,  -- %15
      .pure .zext32to64 [0],  -- %16
      .pure (.shl64Imm 2) [0],  -- %17
      .pure .add64 [16, 0],  -- %18
      .load .W32 false false 0,  -- %19
      .pure .trunc64to32 [17],  -- %20
      .pure .sub32 [0, 1],  -- %21
      .pure .subFlags32 [1, 2],  -- %22
      .pure .zext32to64 [7]  -- %23
    ],
    term := .condBr (.flags .LS 1) 12 [20, 19, 17, 16, 15, 14, 13, 12, 11, 22] 17 [19, 18, 0, 9, 22, 21, 20, 17, 16, 15, 14, 13, 12, 11] }

-- Block 17 (%0=x15, %1=x16, %2=x18, %3=x17, %4=x1, %5=x14, %6=x3, %7=x0, %8=x12, %9=x10, %10=x8, %11=x11, %12=x13, %13=x9)
@[expose] def fallbackSimpleSort_ir_17 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [13],  -- %14
      .pure (.const32 0x1#32) [],  -- %15
      .pure .sub32 [1, 0],  -- %16
      .pure (.const64 0xfffffffffffffffc#64) [],  -- %17
      .pure .add64 [16, 0],  -- %18
      .pure .trunc64to32 [16],  -- %19
      .store .W32 1 0,  -- effect
      .pure (.const64 0x0#64) [],  -- %20
      .pure .or64 [0, 17],  -- %21
      .pure (.const32 0x1#32) [],  -- %22
      .pure .add32 [6, 0],  -- %23
      .pure .addFlags32 [7, 1],  -- %24
      .pure .zext32to64 [8]  -- %25
    ],
    term := .condBr (.flags .NE 1) 16 [22, 21, 20, 19, 0, 4, 18, 17, 16, 15, 14, 13, 12] 18 [19, 18, 17, 16, 15, 14, 13, 12, 21] }

-- Block 18 (%0=x3, %1=x0, %2=x12, %3=x10, %4=x8, %5=x11, %6=x13, %7=x9, %8=x1)
@[expose] def fallbackSimpleSort_ir_18 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [8],  -- %9
      .pure (.const32 0x1#32) [],  -- %10
      .pure .add32 [1, 0],  -- %11
      .pure .zext32to64 [0]  -- %12
    ],
    term := .jump 13 [11, 0, 10, 9, 8, 7, 6, 5, 4, 12] }

-- Block 19 (no params)
@[expose] def fallbackSimpleSort_ir_19 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .ret [] }

@[expose] def fallbackSimpleSortIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64, .i64, .i64, .i64],
    retTys := [],
    allocas := [],
    blocks := (List.append [fallbackSimpleSort_ir_0, fallbackSimpleSort_ir_1, fallbackSimpleSort_ir_2, fallbackSimpleSort_ir_3, fallbackSimpleSort_ir_4, fallbackSimpleSort_ir_5, fallbackSimpleSort_ir_6, fallbackSimpleSort_ir_7, fallbackSimpleSort_ir_8, fallbackSimpleSort_ir_9] [fallbackSimpleSort_ir_10, fallbackSimpleSort_ir_11, fallbackSimpleSort_ir_12, fallbackSimpleSort_ir_13, fallbackSimpleSort_ir_14, fallbackSimpleSort_ir_15, fallbackSimpleSort_ir_16, fallbackSimpleSort_ir_17, fallbackSimpleSort_ir_18, fallbackSimpleSort_ir_19]) }

private def fallbackSimpleSortBlockOffs : List Nat := (List.append [0, 8, 16, 28, 52, 72, 88, 100, 116, 136] [140, 148, 176, 180, 204, 224, 240, 256, 276, 284])

private def fallbackSimpleSortChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  (List.append [([], fallbackSimpleSort_blkBytes_0), ([], fallbackSimpleSort_blkBytes_1), ([], fallbackSimpleSort_blkBytes_2), ([], fallbackSimpleSort_blkBytes_3), ([], fallbackSimpleSort_blkBytes_4), ([], fallbackSimpleSort_blkBytes_5), ([], fallbackSimpleSort_blkBytes_6), ([], fallbackSimpleSort_blkBytes_7), ([], fallbackSimpleSort_blkBytes_8), ([], fallbackSimpleSort_blkBytes_9)] [([], fallbackSimpleSort_blkBytes_10), ([], fallbackSimpleSort_blkBytes_11), ([], fallbackSimpleSort_blkBytes_12), ([], fallbackSimpleSort_blkBytes_13), ([], fallbackSimpleSort_blkBytes_14), ([], fallbackSimpleSort_blkBytes_15), ([], fallbackSimpleSort_blkBytes_16), ([], fallbackSimpleSort_blkBytes_17), ([], fallbackSimpleSort_blkBytes_18), ([], fallbackSimpleSort_blkBytes_19)])

private def fallbackSimpleSortTail : List (BitVec 8) := []

private theorem fallbackSimpleSort_meta_ok :
    checkFnCertMeta fallbackSimpleSortAtom fallbackSimpleSortMachCFG fallbackSimpleSortHints fallbackSimpleSortIR fallbackSimpleSortChunks fallbackSimpleSortTail fallbackSimpleSortBlockOffs = true := by
  decide +kernel

private theorem fallbackSimpleSort_blk0_mach :
    checkFnMachBlockBytes fallbackSimpleSortAtom.relocs fallbackSimpleSort_blkBytes_0 fallbackSimpleSort_blk_0 = true := by
  decide +kernel
private theorem fallbackSimpleSort_blk0_lift :
    (liftFnBlockFast fallbackSimpleSortBlockOffs fallbackSimpleSortHints 0 fallbackSimpleSort_blk_0 == some fallbackSimpleSort_ir_0) = true := by
  decide +kernel
private theorem fallbackSimpleSort_blk1_mach :
    checkFnMachBlockBytes fallbackSimpleSortAtom.relocs fallbackSimpleSort_blkBytes_1 fallbackSimpleSort_blk_1 = true := by
  decide +kernel
private theorem fallbackSimpleSort_blk1_lift :
    (liftFnBlockFast fallbackSimpleSortBlockOffs fallbackSimpleSortHints 1 fallbackSimpleSort_blk_1 == some fallbackSimpleSort_ir_1) = true := by
  decide +kernel
private theorem fallbackSimpleSort_blk2_mach :
    checkFnMachBlockBytes fallbackSimpleSortAtom.relocs fallbackSimpleSort_blkBytes_2 fallbackSimpleSort_blk_2 = true := by
  decide +kernel
private theorem fallbackSimpleSort_blk2_lift :
    (liftFnBlockFast fallbackSimpleSortBlockOffs fallbackSimpleSortHints 2 fallbackSimpleSort_blk_2 == some fallbackSimpleSort_ir_2) = true := by
  decide +kernel
private theorem fallbackSimpleSort_blk3_mach :
    checkFnMachBlockBytes fallbackSimpleSortAtom.relocs fallbackSimpleSort_blkBytes_3 fallbackSimpleSort_blk_3 = true := by
  decide +kernel
private theorem fallbackSimpleSort_blk3_lift :
    (liftFnBlockFast fallbackSimpleSortBlockOffs fallbackSimpleSortHints 3 fallbackSimpleSort_blk_3 == some fallbackSimpleSort_ir_3) = true := by
  decide +kernel
private theorem fallbackSimpleSort_blk4_mach :
    checkFnMachBlockBytes fallbackSimpleSortAtom.relocs fallbackSimpleSort_blkBytes_4 fallbackSimpleSort_blk_4 = true := by
  decide +kernel
private theorem fallbackSimpleSort_blk4_lift :
    (liftFnBlockFast fallbackSimpleSortBlockOffs fallbackSimpleSortHints 4 fallbackSimpleSort_blk_4 == some fallbackSimpleSort_ir_4) = true := by
  decide +kernel
private theorem fallbackSimpleSort_blk5_mach :
    checkFnMachBlockBytes fallbackSimpleSortAtom.relocs fallbackSimpleSort_blkBytes_5 fallbackSimpleSort_blk_5 = true := by
  decide +kernel
private theorem fallbackSimpleSort_blk5_lift :
    (liftFnBlockFast fallbackSimpleSortBlockOffs fallbackSimpleSortHints 5 fallbackSimpleSort_blk_5 == some fallbackSimpleSort_ir_5) = true := by
  decide +kernel
private theorem fallbackSimpleSort_blk6_mach :
    checkFnMachBlockBytes fallbackSimpleSortAtom.relocs fallbackSimpleSort_blkBytes_6 fallbackSimpleSort_blk_6 = true := by
  decide +kernel
private theorem fallbackSimpleSort_blk6_lift :
    (liftFnBlockFast fallbackSimpleSortBlockOffs fallbackSimpleSortHints 6 fallbackSimpleSort_blk_6 == some fallbackSimpleSort_ir_6) = true := by
  decide +kernel
private theorem fallbackSimpleSort_blk7_mach :
    checkFnMachBlockBytes fallbackSimpleSortAtom.relocs fallbackSimpleSort_blkBytes_7 fallbackSimpleSort_blk_7 = true := by
  decide +kernel
private theorem fallbackSimpleSort_blk7_lift :
    (liftFnBlockFast fallbackSimpleSortBlockOffs fallbackSimpleSortHints 7 fallbackSimpleSort_blk_7 == some fallbackSimpleSort_ir_7) = true := by
  decide +kernel
private theorem fallbackSimpleSort_blk8_mach :
    checkFnMachBlockBytes fallbackSimpleSortAtom.relocs fallbackSimpleSort_blkBytes_8 fallbackSimpleSort_blk_8 = true := by
  decide +kernel
private theorem fallbackSimpleSort_blk8_lift :
    (liftFnBlockFast fallbackSimpleSortBlockOffs fallbackSimpleSortHints 8 fallbackSimpleSort_blk_8 == some fallbackSimpleSort_ir_8) = true := by
  decide +kernel
private theorem fallbackSimpleSort_blk9_mach :
    checkFnMachBlockBytes fallbackSimpleSortAtom.relocs fallbackSimpleSort_blkBytes_9 fallbackSimpleSort_blk_9 = true := by
  decide +kernel
private theorem fallbackSimpleSort_blk9_lift :
    (liftFnBlockFast fallbackSimpleSortBlockOffs fallbackSimpleSortHints 9 fallbackSimpleSort_blk_9 == some fallbackSimpleSort_ir_9) = true := by
  decide +kernel
private theorem fallbackSimpleSort_blk10_mach :
    checkFnMachBlockBytes fallbackSimpleSortAtom.relocs fallbackSimpleSort_blkBytes_10 fallbackSimpleSort_blk_10 = true := by
  decide +kernel
private theorem fallbackSimpleSort_blk10_lift :
    (liftFnBlockFast fallbackSimpleSortBlockOffs fallbackSimpleSortHints 10 fallbackSimpleSort_blk_10 == some fallbackSimpleSort_ir_10) = true := by
  decide +kernel
private theorem fallbackSimpleSort_blk11_mach :
    checkFnMachBlockBytes fallbackSimpleSortAtom.relocs fallbackSimpleSort_blkBytes_11 fallbackSimpleSort_blk_11 = true := by
  decide +kernel
private theorem fallbackSimpleSort_blk11_lift :
    (liftFnBlockFast fallbackSimpleSortBlockOffs fallbackSimpleSortHints 11 fallbackSimpleSort_blk_11 == some fallbackSimpleSort_ir_11) = true := by
  decide +kernel
private theorem fallbackSimpleSort_blk12_mach :
    checkFnMachBlockBytes fallbackSimpleSortAtom.relocs fallbackSimpleSort_blkBytes_12 fallbackSimpleSort_blk_12 = true := by
  decide +kernel
private theorem fallbackSimpleSort_blk12_lift :
    (liftFnBlockFast fallbackSimpleSortBlockOffs fallbackSimpleSortHints 12 fallbackSimpleSort_blk_12 == some fallbackSimpleSort_ir_12) = true := by
  decide +kernel
private theorem fallbackSimpleSort_blk13_mach :
    checkFnMachBlockBytes fallbackSimpleSortAtom.relocs fallbackSimpleSort_blkBytes_13 fallbackSimpleSort_blk_13 = true := by
  decide +kernel
private theorem fallbackSimpleSort_blk13_lift :
    (liftFnBlockFast fallbackSimpleSortBlockOffs fallbackSimpleSortHints 13 fallbackSimpleSort_blk_13 == some fallbackSimpleSort_ir_13) = true := by
  decide +kernel
private theorem fallbackSimpleSort_blk14_mach :
    checkFnMachBlockBytes fallbackSimpleSortAtom.relocs fallbackSimpleSort_blkBytes_14 fallbackSimpleSort_blk_14 = true := by
  decide +kernel
private theorem fallbackSimpleSort_blk14_lift :
    (liftFnBlockFast fallbackSimpleSortBlockOffs fallbackSimpleSortHints 14 fallbackSimpleSort_blk_14 == some fallbackSimpleSort_ir_14) = true := by
  decide +kernel
private theorem fallbackSimpleSort_blk15_mach :
    checkFnMachBlockBytes fallbackSimpleSortAtom.relocs fallbackSimpleSort_blkBytes_15 fallbackSimpleSort_blk_15 = true := by
  decide +kernel
private theorem fallbackSimpleSort_blk15_lift :
    (liftFnBlockFast fallbackSimpleSortBlockOffs fallbackSimpleSortHints 15 fallbackSimpleSort_blk_15 == some fallbackSimpleSort_ir_15) = true := by
  decide +kernel
private theorem fallbackSimpleSort_blk16_mach :
    checkFnMachBlockBytes fallbackSimpleSortAtom.relocs fallbackSimpleSort_blkBytes_16 fallbackSimpleSort_blk_16 = true := by
  decide +kernel
private theorem fallbackSimpleSort_blk16_lift :
    (liftFnBlockFast fallbackSimpleSortBlockOffs fallbackSimpleSortHints 16 fallbackSimpleSort_blk_16 == some fallbackSimpleSort_ir_16) = true := by
  decide +kernel
private theorem fallbackSimpleSort_blk17_mach :
    checkFnMachBlockBytes fallbackSimpleSortAtom.relocs fallbackSimpleSort_blkBytes_17 fallbackSimpleSort_blk_17 = true := by
  decide +kernel
private theorem fallbackSimpleSort_blk17_lift :
    (liftFnBlockFast fallbackSimpleSortBlockOffs fallbackSimpleSortHints 17 fallbackSimpleSort_blk_17 == some fallbackSimpleSort_ir_17) = true := by
  decide +kernel
private theorem fallbackSimpleSort_blk18_mach :
    checkFnMachBlockBytes fallbackSimpleSortAtom.relocs fallbackSimpleSort_blkBytes_18 fallbackSimpleSort_blk_18 = true := by
  decide +kernel
private theorem fallbackSimpleSort_blk18_lift :
    (liftFnBlockFast fallbackSimpleSortBlockOffs fallbackSimpleSortHints 18 fallbackSimpleSort_blk_18 == some fallbackSimpleSort_ir_18) = true := by
  decide +kernel
private theorem fallbackSimpleSort_blk19_mach :
    checkFnMachBlockBytes fallbackSimpleSortAtom.relocs fallbackSimpleSort_blkBytes_19 fallbackSimpleSort_blk_19 = true := by
  decide +kernel
private theorem fallbackSimpleSort_blk19_lift :
    (liftFnBlockFast fallbackSimpleSortBlockOffs fallbackSimpleSortHints 19 fallbackSimpleSort_blk_19 == some fallbackSimpleSort_ir_19) = true := by
  decide +kernel

theorem fallbackSimpleSort_decompiled :
    checkFnDecompiled fallbackSimpleSortAtom fallbackSimpleSortMachCFG fallbackSimpleSortHints fallbackSimpleSortIR = true :=
  checkFnDecompiled_of_perBlock fallbackSimpleSortChunks fallbackSimpleSortTail fallbackSimpleSortBlockOffs fallbackSimpleSort_meta_ok
    (ListForall2.append (.cons fallbackSimpleSort_blk0_mach (.cons fallbackSimpleSort_blk1_mach (.cons fallbackSimpleSort_blk2_mach (.cons fallbackSimpleSort_blk3_mach (.cons fallbackSimpleSort_blk4_mach (.cons fallbackSimpleSort_blk5_mach (.cons fallbackSimpleSort_blk6_mach (.cons fallbackSimpleSort_blk7_mach (.cons fallbackSimpleSort_blk8_mach (.cons fallbackSimpleSort_blk9_mach .nil)))))))))) (.cons fallbackSimpleSort_blk10_mach (.cons fallbackSimpleSort_blk11_mach (.cons fallbackSimpleSort_blk12_mach (.cons fallbackSimpleSort_blk13_mach (.cons fallbackSimpleSort_blk14_mach (.cons fallbackSimpleSort_blk15_mach (.cons fallbackSimpleSort_blk16_mach (.cons fallbackSimpleSort_blk17_mach (.cons fallbackSimpleSort_blk18_mach (.cons fallbackSimpleSort_blk19_mach .nil)))))))))))
    (ListForall2.append_zipIdx 10 (.cons fallbackSimpleSort_blk0_lift (.cons fallbackSimpleSort_blk1_lift (.cons fallbackSimpleSort_blk2_lift (.cons fallbackSimpleSort_blk3_lift (.cons fallbackSimpleSort_blk4_lift (.cons fallbackSimpleSort_blk5_lift (.cons fallbackSimpleSort_blk6_lift (.cons fallbackSimpleSort_blk7_lift (.cons fallbackSimpleSort_blk8_lift (.cons fallbackSimpleSort_blk9_lift .nil)))))))))) (.cons fallbackSimpleSort_blk10_lift (.cons fallbackSimpleSort_blk11_lift (.cons fallbackSimpleSort_blk12_lift (.cons fallbackSimpleSort_blk13_lift (.cons fallbackSimpleSort_blk14_lift (.cons fallbackSimpleSort_blk15_lift (.cons fallbackSimpleSort_blk16_lift (.cons fallbackSimpleSort_blk17_lift (.cons fallbackSimpleSort_blk18_lift (.cons fallbackSimpleSort_blk19_lift .nil)))))))))))

theorem fallbackSimpleSort_all64 : fallbackSimpleSortHints.allBlockIn64 = true := by
  decide +kernel

theorem fallbackSimpleSort_relocs_eq : fallbackSimpleSortAtom.relocs = [] := rfl

end Bzip2ProofLib.Decomp.fallbackSimpleSort
