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
# Decompiled `LowIR` + Translation Certificate for `mainGtU` (`.text.mainGtU`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Bzip2ProofLib.Decomp.mainGtU

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift Bzip2ProofLib.Atoms.Blocksort

private def mainGtU_blkBytes_0 : List (BitVec 8) :=
  [0x48#8, 0x48#8, 0x60#8, 0x38#8, 0x49#8, 0x48#8, 0x61#8, 0x38#8, 0x1f#8, 0x01#8, 0x09#8, 0x6b#8, 0xc1#8, 0x14#8, 0x00#8, 0x54#8]

@[expose] def mainGtU_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.RegOffset (.gpr 2#5) (.gpr 0#5) .UXTW 0) },
      { inst := .ldr .W32 .B8 false (.gpr 9#5) (.RegOffset (.gpr 2#5) (.gpr 1#5) .UXTW 0) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 8#5) (.gpr 9#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0x298#64 } }

private def mainGtU_blkBytes_1 : List (BitVec 8) :=
  [0x08#8, 0x04#8, 0x00#8, 0x11#8, 0x29#8, 0x04#8, 0x00#8, 0x11#8, 0x48#8, 0x48#8, 0x68#8, 0x38#8, 0x49#8, 0x48#8, 0x69#8, 0x38#8, 0x1f#8, 0x01#8, 0x09#8, 0x6b#8, 0x01#8, 0x14#8, 0x00#8, 0x54#8]

@[expose] def mainGtU_blk_1 : FnMachBlock :=
  { startOff := 16,
    insts := [
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 0#5) 1#12 false },
      { inst := .addSubImm .W32 .ADD (.gpr 9#5) (.gpr 1#5) 1#12 false },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.RegOffset (.gpr 2#5) (.gpr 8#5) .UXTW 0) },
      { inst := .ldr .W32 .B8 false (.gpr 9#5) (.RegOffset (.gpr 2#5) (.gpr 9#5) .UXTW 0) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 8#5) (.gpr 9#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0x280#64 } }

private def mainGtU_blkBytes_2 : List (BitVec 8) :=
  [0x08#8, 0x08#8, 0x00#8, 0x11#8, 0x29#8, 0x08#8, 0x00#8, 0x11#8, 0x48#8, 0x48#8, 0x68#8, 0x38#8, 0x49#8, 0x48#8, 0x69#8, 0x38#8, 0x1f#8, 0x01#8, 0x09#8, 0x6b#8, 0x41#8, 0x13#8, 0x00#8, 0x54#8]

@[expose] def mainGtU_blk_2 : FnMachBlock :=
  { startOff := 40,
    insts := [
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 0#5) 2#12 false },
      { inst := .addSubImm .W32 .ADD (.gpr 9#5) (.gpr 1#5) 2#12 false },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.RegOffset (.gpr 2#5) (.gpr 8#5) .UXTW 0) },
      { inst := .ldr .W32 .B8 false (.gpr 9#5) (.RegOffset (.gpr 2#5) (.gpr 9#5) .UXTW 0) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 8#5) (.gpr 9#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0x268#64 } }

private def mainGtU_blkBytes_3 : List (BitVec 8) :=
  [0x08#8, 0x0c#8, 0x00#8, 0x11#8, 0x29#8, 0x0c#8, 0x00#8, 0x11#8, 0x48#8, 0x48#8, 0x68#8, 0x38#8, 0x49#8, 0x48#8, 0x69#8, 0x38#8, 0x1f#8, 0x01#8, 0x09#8, 0x6b#8, 0x81#8, 0x12#8, 0x00#8, 0x54#8]

@[expose] def mainGtU_blk_3 : FnMachBlock :=
  { startOff := 64,
    insts := [
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 0#5) 3#12 false },
      { inst := .addSubImm .W32 .ADD (.gpr 9#5) (.gpr 1#5) 3#12 false },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.RegOffset (.gpr 2#5) (.gpr 8#5) .UXTW 0) },
      { inst := .ldr .W32 .B8 false (.gpr 9#5) (.RegOffset (.gpr 2#5) (.gpr 9#5) .UXTW 0) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 8#5) (.gpr 9#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0x250#64 } }

private def mainGtU_blkBytes_4 : List (BitVec 8) :=
  [0x08#8, 0x10#8, 0x00#8, 0x11#8, 0x29#8, 0x10#8, 0x00#8, 0x11#8, 0x48#8, 0x48#8, 0x68#8, 0x38#8, 0x49#8, 0x48#8, 0x69#8, 0x38#8, 0x1f#8, 0x01#8, 0x09#8, 0x6b#8, 0xc1#8, 0x11#8, 0x00#8, 0x54#8]

@[expose] def mainGtU_blk_4 : FnMachBlock :=
  { startOff := 88,
    insts := [
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 0#5) 4#12 false },
      { inst := .addSubImm .W32 .ADD (.gpr 9#5) (.gpr 1#5) 4#12 false },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.RegOffset (.gpr 2#5) (.gpr 8#5) .UXTW 0) },
      { inst := .ldr .W32 .B8 false (.gpr 9#5) (.RegOffset (.gpr 2#5) (.gpr 9#5) .UXTW 0) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 8#5) (.gpr 9#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0x238#64 } }

private def mainGtU_blkBytes_5 : List (BitVec 8) :=
  [0x08#8, 0x14#8, 0x00#8, 0x11#8, 0x29#8, 0x14#8, 0x00#8, 0x11#8, 0x48#8, 0x48#8, 0x68#8, 0x38#8, 0x49#8, 0x48#8, 0x69#8, 0x38#8, 0x1f#8, 0x01#8, 0x09#8, 0x6b#8, 0x01#8, 0x11#8, 0x00#8, 0x54#8]

@[expose] def mainGtU_blk_5 : FnMachBlock :=
  { startOff := 112,
    insts := [
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 0#5) 5#12 false },
      { inst := .addSubImm .W32 .ADD (.gpr 9#5) (.gpr 1#5) 5#12 false },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.RegOffset (.gpr 2#5) (.gpr 8#5) .UXTW 0) },
      { inst := .ldr .W32 .B8 false (.gpr 9#5) (.RegOffset (.gpr 2#5) (.gpr 9#5) .UXTW 0) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 8#5) (.gpr 9#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0x220#64 } }

private def mainGtU_blkBytes_6 : List (BitVec 8) :=
  [0x08#8, 0x18#8, 0x00#8, 0x11#8, 0x29#8, 0x18#8, 0x00#8, 0x11#8, 0x48#8, 0x48#8, 0x68#8, 0x38#8, 0x49#8, 0x48#8, 0x69#8, 0x38#8, 0x1f#8, 0x01#8, 0x09#8, 0x6b#8, 0x41#8, 0x10#8, 0x00#8, 0x54#8]

@[expose] def mainGtU_blk_6 : FnMachBlock :=
  { startOff := 136,
    insts := [
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 0#5) 6#12 false },
      { inst := .addSubImm .W32 .ADD (.gpr 9#5) (.gpr 1#5) 6#12 false },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.RegOffset (.gpr 2#5) (.gpr 8#5) .UXTW 0) },
      { inst := .ldr .W32 .B8 false (.gpr 9#5) (.RegOffset (.gpr 2#5) (.gpr 9#5) .UXTW 0) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 8#5) (.gpr 9#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0x208#64 } }

private def mainGtU_blkBytes_7 : List (BitVec 8) :=
  [0x08#8, 0x1c#8, 0x00#8, 0x11#8, 0x29#8, 0x1c#8, 0x00#8, 0x11#8, 0x48#8, 0x48#8, 0x68#8, 0x38#8, 0x49#8, 0x48#8, 0x69#8, 0x38#8, 0x1f#8, 0x01#8, 0x09#8, 0x6b#8, 0x81#8, 0x0f#8, 0x00#8, 0x54#8]

@[expose] def mainGtU_blk_7 : FnMachBlock :=
  { startOff := 160,
    insts := [
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 0#5) 7#12 false },
      { inst := .addSubImm .W32 .ADD (.gpr 9#5) (.gpr 1#5) 7#12 false },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.RegOffset (.gpr 2#5) (.gpr 8#5) .UXTW 0) },
      { inst := .ldr .W32 .B8 false (.gpr 9#5) (.RegOffset (.gpr 2#5) (.gpr 9#5) .UXTW 0) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 8#5) (.gpr 9#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0x1f0#64 } }

private def mainGtU_blkBytes_8 : List (BitVec 8) :=
  [0x08#8, 0x20#8, 0x00#8, 0x11#8, 0x29#8, 0x20#8, 0x00#8, 0x11#8, 0x48#8, 0x48#8, 0x68#8, 0x38#8, 0x49#8, 0x48#8, 0x69#8, 0x38#8, 0x1f#8, 0x01#8, 0x09#8, 0x6b#8, 0xc1#8, 0x0e#8, 0x00#8, 0x54#8]

@[expose] def mainGtU_blk_8 : FnMachBlock :=
  { startOff := 184,
    insts := [
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 0#5) 8#12 false },
      { inst := .addSubImm .W32 .ADD (.gpr 9#5) (.gpr 1#5) 8#12 false },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.RegOffset (.gpr 2#5) (.gpr 8#5) .UXTW 0) },
      { inst := .ldr .W32 .B8 false (.gpr 9#5) (.RegOffset (.gpr 2#5) (.gpr 9#5) .UXTW 0) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 8#5) (.gpr 9#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0x1d8#64 } }

private def mainGtU_blkBytes_9 : List (BitVec 8) :=
  [0x08#8, 0x24#8, 0x00#8, 0x11#8, 0x29#8, 0x24#8, 0x00#8, 0x11#8, 0x48#8, 0x48#8, 0x68#8, 0x38#8, 0x49#8, 0x48#8, 0x69#8, 0x38#8, 0x1f#8, 0x01#8, 0x09#8, 0x6b#8, 0x01#8, 0x0e#8, 0x00#8, 0x54#8]

@[expose] def mainGtU_blk_9 : FnMachBlock :=
  { startOff := 208,
    insts := [
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 0#5) 9#12 false },
      { inst := .addSubImm .W32 .ADD (.gpr 9#5) (.gpr 1#5) 9#12 false },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.RegOffset (.gpr 2#5) (.gpr 8#5) .UXTW 0) },
      { inst := .ldr .W32 .B8 false (.gpr 9#5) (.RegOffset (.gpr 2#5) (.gpr 9#5) .UXTW 0) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 8#5) (.gpr 9#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0x1c0#64 } }

private def mainGtU_blkBytes_10 : List (BitVec 8) :=
  [0x08#8, 0x28#8, 0x00#8, 0x11#8, 0x29#8, 0x28#8, 0x00#8, 0x11#8, 0x48#8, 0x48#8, 0x68#8, 0x38#8, 0x49#8, 0x48#8, 0x69#8, 0x38#8, 0x1f#8, 0x01#8, 0x09#8, 0x6b#8, 0x41#8, 0x0d#8, 0x00#8, 0x54#8]

@[expose] def mainGtU_blk_10 : FnMachBlock :=
  { startOff := 232,
    insts := [
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 0#5) 10#12 false },
      { inst := .addSubImm .W32 .ADD (.gpr 9#5) (.gpr 1#5) 10#12 false },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.RegOffset (.gpr 2#5) (.gpr 8#5) .UXTW 0) },
      { inst := .ldr .W32 .B8 false (.gpr 9#5) (.RegOffset (.gpr 2#5) (.gpr 9#5) .UXTW 0) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 8#5) (.gpr 9#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0x1a8#64 } }

private def mainGtU_blkBytes_11 : List (BitVec 8) :=
  [0x08#8, 0x2c#8, 0x00#8, 0x11#8, 0x29#8, 0x2c#8, 0x00#8, 0x11#8, 0x48#8, 0x48#8, 0x68#8, 0x38#8, 0x49#8, 0x48#8, 0x69#8, 0x38#8, 0x1f#8, 0x01#8, 0x09#8, 0x6b#8, 0x81#8, 0x0c#8, 0x00#8, 0x54#8]

@[expose] def mainGtU_blk_11 : FnMachBlock :=
  { startOff := 256,
    insts := [
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 0#5) 11#12 false },
      { inst := .addSubImm .W32 .ADD (.gpr 9#5) (.gpr 1#5) 11#12 false },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.RegOffset (.gpr 2#5) (.gpr 8#5) .UXTW 0) },
      { inst := .ldr .W32 .B8 false (.gpr 9#5) (.RegOffset (.gpr 2#5) (.gpr 9#5) .UXTW 0) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 8#5) (.gpr 9#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0x190#64 } }

private def mainGtU_blkBytes_12 : List (BitVec 8) :=
  [0x09#8, 0x30#8, 0x00#8, 0x11#8, 0x2a#8, 0x30#8, 0x00#8, 0x11#8, 0x88#8, 0x40#8, 0x00#8, 0x11#8]

@[expose] def mainGtU_blk_12 : FnMachBlock :=
  { startOff := 280,
    insts := [
      { inst := .addSubImm .W32 .ADD (.gpr 9#5) (.gpr 0#5) 12#12 false },
      { inst := .addSubImm .W32 .ADD (.gpr 10#5) (.gpr 1#5) 12#12 false },
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 4#5) 16#12 false }
    ],
    term := none }

private def mainGtU_blkBytes_13 : List (BitVec 8) :=
  [0xe9#8, 0x03#8, 0x09#8, 0x2a#8, 0xea#8, 0x03#8, 0x0a#8, 0x2a#8, 0x4b#8, 0x68#8, 0x69#8, 0x38#8, 0x4c#8, 0x68#8, 0x6a#8, 0x38#8, 0x7f#8, 0x01#8, 0x0c#8, 0x6b#8, 0x61#8, 0x0b#8, 0x00#8, 0x54#8]

@[expose] def mainGtU_blk_13 : FnMachBlock :=
  { startOff := 292,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 9#5) (.xzr) (.gpr 9#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 10#5) (.xzr) (.gpr 10#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 11#5) (.RegOffset (.gpr 2#5) (.gpr 9#5) .UXTX 0) },
      { inst := .ldr .W32 .B8 false (.gpr 12#5) (.RegOffset (.gpr 2#5) (.gpr 10#5) .UXTX 0) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 11#5) (.gpr 12#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0x16c#64 } }

private def mainGtU_blkBytes_14 : List (BitVec 8) :=
  [0x6b#8, 0x78#8, 0x69#8, 0x78#8, 0x6c#8, 0x78#8, 0x6a#8, 0x78#8, 0x7f#8, 0x01#8, 0x0c#8, 0x6b#8, 0xe1#8, 0x0a#8, 0x00#8, 0x54#8]

@[expose] def mainGtU_blk_14 : FnMachBlock :=
  { startOff := 316,
    insts := [
      { inst := .ldr .W32 .H16 false (.gpr 11#5) (.RegOffset (.gpr 3#5) (.gpr 9#5) .UXTX 1) },
      { inst := .ldr .W32 .H16 false (.gpr 12#5) (.RegOffset (.gpr 3#5) (.gpr 10#5) .UXTX 1) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 11#5) (.gpr 12#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0x15c#64 } }

private def mainGtU_blkBytes_15 : List (BitVec 8) :=
  [0x2b#8, 0x05#8, 0x00#8, 0x11#8, 0x4c#8, 0x05#8, 0x00#8, 0x11#8, 0x4d#8, 0x48#8, 0x6b#8, 0x38#8, 0x4e#8, 0x48#8, 0x6c#8, 0x38#8, 0xbf#8, 0x01#8, 0x0e#8, 0x6b#8, 0x21#8, 0x0a#8, 0x00#8, 0x54#8]

@[expose] def mainGtU_blk_15 : FnMachBlock :=
  { startOff := 332,
    insts := [
      { inst := .addSubImm .W32 .ADD (.gpr 11#5) (.gpr 9#5) 1#12 false },
      { inst := .addSubImm .W32 .ADD (.gpr 12#5) (.gpr 10#5) 1#12 false },
      { inst := .ldr .W32 .B8 false (.gpr 13#5) (.RegOffset (.gpr 2#5) (.gpr 11#5) .UXTW 0) },
      { inst := .ldr .W32 .B8 false (.gpr 14#5) (.RegOffset (.gpr 2#5) (.gpr 12#5) .UXTW 0) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 13#5) (.gpr 14#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0x144#64 } }

private def mainGtU_blkBytes_16 : List (BitVec 8) :=
  [0x6b#8, 0x58#8, 0x6b#8, 0x78#8, 0x6c#8, 0x58#8, 0x6c#8, 0x78#8, 0x7f#8, 0x01#8, 0x0c#8, 0x6b#8, 0xa1#8, 0x09#8, 0x00#8, 0x54#8]

@[expose] def mainGtU_blk_16 : FnMachBlock :=
  { startOff := 356,
    insts := [
      { inst := .ldr .W32 .H16 false (.gpr 11#5) (.RegOffset (.gpr 3#5) (.gpr 11#5) .UXTW 1) },
      { inst := .ldr .W32 .H16 false (.gpr 12#5) (.RegOffset (.gpr 3#5) (.gpr 12#5) .UXTW 1) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 11#5) (.gpr 12#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0x134#64 } }

private def mainGtU_blkBytes_17 : List (BitVec 8) :=
  [0x2b#8, 0x09#8, 0x00#8, 0x11#8, 0x4c#8, 0x09#8, 0x00#8, 0x11#8, 0x4d#8, 0x48#8, 0x6b#8, 0x38#8, 0x4e#8, 0x48#8, 0x6c#8, 0x38#8, 0xbf#8, 0x01#8, 0x0e#8, 0x6b#8, 0xe1#8, 0x08#8, 0x00#8, 0x54#8]

@[expose] def mainGtU_blk_17 : FnMachBlock :=
  { startOff := 372,
    insts := [
      { inst := .addSubImm .W32 .ADD (.gpr 11#5) (.gpr 9#5) 2#12 false },
      { inst := .addSubImm .W32 .ADD (.gpr 12#5) (.gpr 10#5) 2#12 false },
      { inst := .ldr .W32 .B8 false (.gpr 13#5) (.RegOffset (.gpr 2#5) (.gpr 11#5) .UXTW 0) },
      { inst := .ldr .W32 .B8 false (.gpr 14#5) (.RegOffset (.gpr 2#5) (.gpr 12#5) .UXTW 0) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 13#5) (.gpr 14#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0x11c#64 } }

private def mainGtU_blkBytes_18 : List (BitVec 8) :=
  [0x6b#8, 0x58#8, 0x6b#8, 0x78#8, 0x6c#8, 0x58#8, 0x6c#8, 0x78#8, 0x7f#8, 0x01#8, 0x0c#8, 0x6b#8, 0x61#8, 0x08#8, 0x00#8, 0x54#8]

@[expose] def mainGtU_blk_18 : FnMachBlock :=
  { startOff := 396,
    insts := [
      { inst := .ldr .W32 .H16 false (.gpr 11#5) (.RegOffset (.gpr 3#5) (.gpr 11#5) .UXTW 1) },
      { inst := .ldr .W32 .H16 false (.gpr 12#5) (.RegOffset (.gpr 3#5) (.gpr 12#5) .UXTW 1) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 11#5) (.gpr 12#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0x10c#64 } }

private def mainGtU_blkBytes_19 : List (BitVec 8) :=
  [0x2b#8, 0x0d#8, 0x00#8, 0x11#8, 0x4c#8, 0x0d#8, 0x00#8, 0x11#8, 0x4d#8, 0x48#8, 0x6b#8, 0x38#8, 0x4e#8, 0x48#8, 0x6c#8, 0x38#8, 0xbf#8, 0x01#8, 0x0e#8, 0x6b#8, 0xa1#8, 0x07#8, 0x00#8, 0x54#8]

@[expose] def mainGtU_blk_19 : FnMachBlock :=
  { startOff := 412,
    insts := [
      { inst := .addSubImm .W32 .ADD (.gpr 11#5) (.gpr 9#5) 3#12 false },
      { inst := .addSubImm .W32 .ADD (.gpr 12#5) (.gpr 10#5) 3#12 false },
      { inst := .ldr .W32 .B8 false (.gpr 13#5) (.RegOffset (.gpr 2#5) (.gpr 11#5) .UXTW 0) },
      { inst := .ldr .W32 .B8 false (.gpr 14#5) (.RegOffset (.gpr 2#5) (.gpr 12#5) .UXTW 0) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 13#5) (.gpr 14#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0xf4#64 } }

private def mainGtU_blkBytes_20 : List (BitVec 8) :=
  [0x6b#8, 0x58#8, 0x6b#8, 0x78#8, 0x6c#8, 0x58#8, 0x6c#8, 0x78#8, 0x7f#8, 0x01#8, 0x0c#8, 0x6b#8, 0x21#8, 0x07#8, 0x00#8, 0x54#8]

@[expose] def mainGtU_blk_20 : FnMachBlock :=
  { startOff := 436,
    insts := [
      { inst := .ldr .W32 .H16 false (.gpr 11#5) (.RegOffset (.gpr 3#5) (.gpr 11#5) .UXTW 1) },
      { inst := .ldr .W32 .H16 false (.gpr 12#5) (.RegOffset (.gpr 3#5) (.gpr 12#5) .UXTW 1) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 11#5) (.gpr 12#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0xe4#64 } }

private def mainGtU_blkBytes_21 : List (BitVec 8) :=
  [0x2b#8, 0x11#8, 0x00#8, 0x11#8, 0x4c#8, 0x11#8, 0x00#8, 0x11#8, 0x4d#8, 0x48#8, 0x6b#8, 0x38#8, 0x4e#8, 0x48#8, 0x6c#8, 0x38#8, 0xbf#8, 0x01#8, 0x0e#8, 0x6b#8, 0x61#8, 0x06#8, 0x00#8, 0x54#8]

@[expose] def mainGtU_blk_21 : FnMachBlock :=
  { startOff := 452,
    insts := [
      { inst := .addSubImm .W32 .ADD (.gpr 11#5) (.gpr 9#5) 4#12 false },
      { inst := .addSubImm .W32 .ADD (.gpr 12#5) (.gpr 10#5) 4#12 false },
      { inst := .ldr .W32 .B8 false (.gpr 13#5) (.RegOffset (.gpr 2#5) (.gpr 11#5) .UXTW 0) },
      { inst := .ldr .W32 .B8 false (.gpr 14#5) (.RegOffset (.gpr 2#5) (.gpr 12#5) .UXTW 0) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 13#5) (.gpr 14#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0xcc#64 } }

private def mainGtU_blkBytes_22 : List (BitVec 8) :=
  [0x6b#8, 0x58#8, 0x6b#8, 0x78#8, 0x6c#8, 0x58#8, 0x6c#8, 0x78#8, 0x7f#8, 0x01#8, 0x0c#8, 0x6b#8, 0xe1#8, 0x05#8, 0x00#8, 0x54#8]

@[expose] def mainGtU_blk_22 : FnMachBlock :=
  { startOff := 476,
    insts := [
      { inst := .ldr .W32 .H16 false (.gpr 11#5) (.RegOffset (.gpr 3#5) (.gpr 11#5) .UXTW 1) },
      { inst := .ldr .W32 .H16 false (.gpr 12#5) (.RegOffset (.gpr 3#5) (.gpr 12#5) .UXTW 1) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 11#5) (.gpr 12#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0xbc#64 } }

private def mainGtU_blkBytes_23 : List (BitVec 8) :=
  [0x2b#8, 0x15#8, 0x00#8, 0x11#8, 0x4c#8, 0x15#8, 0x00#8, 0x11#8, 0x4d#8, 0x48#8, 0x6b#8, 0x38#8, 0x4e#8, 0x48#8, 0x6c#8, 0x38#8, 0xbf#8, 0x01#8, 0x0e#8, 0x6b#8, 0x21#8, 0x05#8, 0x00#8, 0x54#8]

@[expose] def mainGtU_blk_23 : FnMachBlock :=
  { startOff := 492,
    insts := [
      { inst := .addSubImm .W32 .ADD (.gpr 11#5) (.gpr 9#5) 5#12 false },
      { inst := .addSubImm .W32 .ADD (.gpr 12#5) (.gpr 10#5) 5#12 false },
      { inst := .ldr .W32 .B8 false (.gpr 13#5) (.RegOffset (.gpr 2#5) (.gpr 11#5) .UXTW 0) },
      { inst := .ldr .W32 .B8 false (.gpr 14#5) (.RegOffset (.gpr 2#5) (.gpr 12#5) .UXTW 0) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 13#5) (.gpr 14#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0xa4#64 } }

private def mainGtU_blkBytes_24 : List (BitVec 8) :=
  [0x6b#8, 0x58#8, 0x6b#8, 0x78#8, 0x6c#8, 0x58#8, 0x6c#8, 0x78#8, 0x7f#8, 0x01#8, 0x0c#8, 0x6b#8, 0xa1#8, 0x04#8, 0x00#8, 0x54#8]

@[expose] def mainGtU_blk_24 : FnMachBlock :=
  { startOff := 516,
    insts := [
      { inst := .ldr .W32 .H16 false (.gpr 11#5) (.RegOffset (.gpr 3#5) (.gpr 11#5) .UXTW 1) },
      { inst := .ldr .W32 .H16 false (.gpr 12#5) (.RegOffset (.gpr 3#5) (.gpr 12#5) .UXTW 1) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 11#5) (.gpr 12#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0x94#64 } }

private def mainGtU_blkBytes_25 : List (BitVec 8) :=
  [0x2b#8, 0x19#8, 0x00#8, 0x11#8, 0x4c#8, 0x19#8, 0x00#8, 0x11#8, 0x4d#8, 0x48#8, 0x6b#8, 0x38#8, 0x4e#8, 0x48#8, 0x6c#8, 0x38#8, 0xbf#8, 0x01#8, 0x0e#8, 0x6b#8, 0xe1#8, 0x03#8, 0x00#8, 0x54#8]

@[expose] def mainGtU_blk_25 : FnMachBlock :=
  { startOff := 532,
    insts := [
      { inst := .addSubImm .W32 .ADD (.gpr 11#5) (.gpr 9#5) 6#12 false },
      { inst := .addSubImm .W32 .ADD (.gpr 12#5) (.gpr 10#5) 6#12 false },
      { inst := .ldr .W32 .B8 false (.gpr 13#5) (.RegOffset (.gpr 2#5) (.gpr 11#5) .UXTW 0) },
      { inst := .ldr .W32 .B8 false (.gpr 14#5) (.RegOffset (.gpr 2#5) (.gpr 12#5) .UXTW 0) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 13#5) (.gpr 14#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0x7c#64 } }

private def mainGtU_blkBytes_26 : List (BitVec 8) :=
  [0x6b#8, 0x58#8, 0x6b#8, 0x78#8, 0x6c#8, 0x58#8, 0x6c#8, 0x78#8, 0x7f#8, 0x01#8, 0x0c#8, 0x6b#8, 0x61#8, 0x03#8, 0x00#8, 0x54#8]

@[expose] def mainGtU_blk_26 : FnMachBlock :=
  { startOff := 556,
    insts := [
      { inst := .ldr .W32 .H16 false (.gpr 11#5) (.RegOffset (.gpr 3#5) (.gpr 11#5) .UXTW 1) },
      { inst := .ldr .W32 .H16 false (.gpr 12#5) (.RegOffset (.gpr 3#5) (.gpr 12#5) .UXTW 1) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 11#5) (.gpr 12#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0x6c#64 } }

private def mainGtU_blkBytes_27 : List (BitVec 8) :=
  [0x2b#8, 0x1d#8, 0x00#8, 0x11#8, 0x4c#8, 0x1d#8, 0x00#8, 0x11#8, 0x4d#8, 0x48#8, 0x6b#8, 0x38#8, 0x4e#8, 0x48#8, 0x6c#8, 0x38#8, 0xbf#8, 0x01#8, 0x0e#8, 0x6b#8, 0xa1#8, 0x02#8, 0x00#8, 0x54#8]

@[expose] def mainGtU_blk_27 : FnMachBlock :=
  { startOff := 572,
    insts := [
      { inst := .addSubImm .W32 .ADD (.gpr 11#5) (.gpr 9#5) 7#12 false },
      { inst := .addSubImm .W32 .ADD (.gpr 12#5) (.gpr 10#5) 7#12 false },
      { inst := .ldr .W32 .B8 false (.gpr 13#5) (.RegOffset (.gpr 2#5) (.gpr 11#5) .UXTW 0) },
      { inst := .ldr .W32 .B8 false (.gpr 14#5) (.RegOffset (.gpr 2#5) (.gpr 12#5) .UXTW 0) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 13#5) (.gpr 14#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0x54#64 } }

private def mainGtU_blkBytes_28 : List (BitVec 8) :=
  [0x6b#8, 0x58#8, 0x6b#8, 0x78#8, 0x6c#8, 0x58#8, 0x6c#8, 0x78#8, 0x7f#8, 0x01#8, 0x0c#8, 0x6b#8, 0x21#8, 0x02#8, 0x00#8, 0x54#8]

@[expose] def mainGtU_blk_28 : FnMachBlock :=
  { startOff := 596,
    insts := [
      { inst := .ldr .W32 .H16 false (.gpr 11#5) (.RegOffset (.gpr 3#5) (.gpr 11#5) .UXTW 1) },
      { inst := .ldr .W32 .H16 false (.gpr 12#5) (.RegOffset (.gpr 3#5) (.gpr 12#5) .UXTW 1) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 11#5) (.gpr 12#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0x44#64 } }

private def mainGtU_blkBytes_29 : List (BitVec 8) :=
  [0x29#8, 0x21#8, 0x00#8, 0x11#8, 0x4a#8, 0x21#8, 0x00#8, 0x11#8, 0xab#8, 0x00#8, 0x40#8, 0xb9#8, 0x3f#8, 0x01#8, 0x04#8, 0x6b#8, 0x08#8, 0x21#8, 0x00#8, 0x51#8, 0xe0#8, 0x03#8, 0x1f#8, 0x2a#8, 0xec#8, 0x33#8, 0x84#8, 0x1a#8, 0x5f#8, 0x01#8, 0x04#8, 0x6b#8, 0x6b#8, 0x05#8, 0x00#8, 0x51#8, 0xed#8, 0x33#8, 0x84#8, 0x1a#8, 0x1f#8, 0x1d#8, 0x00#8, 0x71#8, 0x29#8, 0x01#8, 0x0c#8, 0x4b#8, 0x4a#8, 0x01#8, 0x0d#8, 0x4b#8, 0xab#8, 0x00#8, 0x00#8, 0xb9#8, 0x4c#8, 0xf4#8, 0xff#8, 0x54#8]

@[expose] def mainGtU_blk_29 : FnMachBlock :=
  { startOff := 612,
    insts := [
      { inst := .addSubImm .W32 .ADD (.gpr 9#5) (.gpr 9#5) 8#12 false },
      { inst := .addSubImm .W32 .ADD (.gpr 10#5) (.gpr 10#5) 8#12 false },
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.gpr 5#5) 0x0#64) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 9#5) (.gpr 4#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUB (.gpr 8#5) (.gpr 8#5) 8#12 false },
      { inst := .logicalShift .W32 .ORR (.gpr 0#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .condSelect .W32 .CSEL (.gpr 12#5) (.xzr) (.gpr 4#5) .CC },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 10#5) (.gpr 4#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUB (.gpr 11#5) (.gpr 11#5) 1#12 false },
      { inst := .condSelect .W32 .CSEL (.gpr 13#5) (.xzr) (.gpr 4#5) .CC },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 7#12 false },
      { inst := .addSubShift .W32 .SUB (.gpr 9#5) (.gpr 9#5) (.gpr 12#5) .LSL 0 },
      { inst := .addSubShift .W32 .SUB (.gpr 10#5) (.gpr 10#5) (.gpr 13#5) .LSL 0 },
      { inst := .str .W32 (.gpr 11#5) (.Offset (.gpr 5#5) 0x0#64) }
    ],
    term := some { inst := .bCond .GT 0xfffffffffffffe88#64 } }

private def mainGtU_blkBytes_30 : List (BitVec 8) :=
  [0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def mainGtU_blk_30 : FnMachBlock :=
  { startOff := 672,
    insts := [
    ],
    term := some { inst := .ret (.gpr 30#5) } }

private def mainGtU_blkBytes_31 : List (BitVec 8) :=
  [0xe0#8, 0x97#8, 0x9f#8, 0x1a#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def mainGtU_blk_31 : FnMachBlock :=
  { startOff := 676,
    insts := [
      { inst := .condSelect .W32 .CSINC (.gpr 0#5) (.xzr) (.xzr) .LS }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

@[expose] def mainGtUMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [],
    blocks := (List.append [mainGtU_blk_0, mainGtU_blk_1, mainGtU_blk_2, mainGtU_blk_3, mainGtU_blk_4, mainGtU_blk_5, mainGtU_blk_6, mainGtU_blk_7, mainGtU_blk_8, mainGtU_blk_9, mainGtU_blk_10, mainGtU_blk_11, mainGtU_blk_12, mainGtU_blk_13, mainGtU_blk_14, mainGtU_blk_15] [mainGtU_blk_16, mainGtU_blk_17, mainGtU_blk_18, mainGtU_blk_19, mainGtU_blk_20, mainGtU_blk_21, mainGtU_blk_22, mainGtU_blk_23, mainGtU_blk_24, mainGtU_blk_25, mainGtU_blk_26, mainGtU_blk_27, mainGtU_blk_28, mainGtU_blk_29, mainGtU_blk_30, mainGtU_blk_31]) }

@[expose] def mainGtU_blockIns_c0 : List FnBlockInHint := [
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64), (.gpr 4#5, .i64), (.gpr 5#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64), (.gpr 4#5, .i64), (.gpr 3#5, .i64), (.gpr 5#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64), (.gpr 4#5, .i64), (.gpr 3#5, .i64), (.gpr 5#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64), (.gpr 4#5, .i64), (.gpr 3#5, .i64), (.gpr 5#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64), (.gpr 4#5, .i64), (.gpr 3#5, .i64), (.gpr 5#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64), (.gpr 4#5, .i64), (.gpr 3#5, .i64), (.gpr 5#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64), (.gpr 4#5, .i64), (.gpr 3#5, .i64), (.gpr 5#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64), (.gpr 4#5, .i64), (.gpr 3#5, .i64), (.gpr 5#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64), (.gpr 4#5, .i64), (.gpr 3#5, .i64), (.gpr 5#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64), (.gpr 4#5, .i64), (.gpr 3#5, .i64), (.gpr 5#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64), (.gpr 4#5, .i64), (.gpr 3#5, .i64), (.gpr 5#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64), (.gpr 4#5, .i64), (.gpr 3#5, .i64), (.gpr 5#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 4#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64), (.gpr 5#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 9#5, .i64), (.gpr 10#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64), (.gpr 5#5, .i64), (.gpr 4#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 3#5, .i64), (.gpr 9#5, .i64), (.gpr 10#5, .i64), (.gpr 2#5, .i64), (.gpr 5#5, .i64), (.gpr 4#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 9#5, .i64), (.gpr 10#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64), (.gpr 5#5, .i64), (.gpr 4#5, .i64), (.gpr 8#5, .i64)], hasFlags := false }
]

@[expose] def mainGtU_blockIns_c1 : List FnBlockInHint := [
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 3#5, .i64), (.gpr 11#5, .i64), (.gpr 12#5, .i64), (.gpr 9#5, .i64), (.gpr 10#5, .i64), (.gpr 2#5, .i64), (.gpr 5#5, .i64), (.gpr 4#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 9#5, .i64), (.gpr 10#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64), (.gpr 5#5, .i64), (.gpr 4#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 3#5, .i64), (.gpr 11#5, .i64), (.gpr 12#5, .i64), (.gpr 9#5, .i64), (.gpr 10#5, .i64), (.gpr 2#5, .i64), (.gpr 5#5, .i64), (.gpr 4#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 9#5, .i64), (.gpr 10#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64), (.gpr 5#5, .i64), (.gpr 4#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 3#5, .i64), (.gpr 11#5, .i64), (.gpr 12#5, .i64), (.gpr 9#5, .i64), (.gpr 10#5, .i64), (.gpr 2#5, .i64), (.gpr 5#5, .i64), (.gpr 4#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 9#5, .i64), (.gpr 10#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64), (.gpr 5#5, .i64), (.gpr 4#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 3#5, .i64), (.gpr 11#5, .i64), (.gpr 12#5, .i64), (.gpr 9#5, .i64), (.gpr 10#5, .i64), (.gpr 2#5, .i64), (.gpr 5#5, .i64), (.gpr 4#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 9#5, .i64), (.gpr 10#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64), (.gpr 5#5, .i64), (.gpr 4#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 3#5, .i64), (.gpr 11#5, .i64), (.gpr 12#5, .i64), (.gpr 9#5, .i64), (.gpr 10#5, .i64), (.gpr 2#5, .i64), (.gpr 5#5, .i64), (.gpr 4#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 9#5, .i64), (.gpr 10#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64), (.gpr 5#5, .i64), (.gpr 4#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 3#5, .i64), (.gpr 11#5, .i64), (.gpr 12#5, .i64), (.gpr 9#5, .i64), (.gpr 10#5, .i64), (.gpr 2#5, .i64), (.gpr 5#5, .i64), (.gpr 4#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 9#5, .i64), (.gpr 10#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64), (.gpr 5#5, .i64), (.gpr 4#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 3#5, .i64), (.gpr 11#5, .i64), (.gpr 12#5, .i64), (.gpr 9#5, .i64), (.gpr 10#5, .i64), (.gpr 5#5, .i64), (.gpr 4#5, .i64), (.gpr 8#5, .i64), (.gpr 2#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 9#5, .i64), (.gpr 10#5, .i64), (.gpr 5#5, .i64), (.gpr 4#5, .i64), (.gpr 8#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false },
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [], hasFlags := true }
]

@[expose] def mainGtUHints : FnHints :=
  { layout := {
      frameSize := 0,
      maxCalleeStack := 0,
      regions := [] },
    blockIns := (List.append mainGtU_blockIns_c0 mainGtU_blockIns_c1),
    retRegs := [(.gpr 0#5, .i64)] }

-- Block 0 (%0=x0, %1=x1, %2=x2, %3=x3, %4=x4, %5=x5)
@[expose] def mainGtU_ir_0 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [5],  -- %6
      .pure .zext32to64 [0],  -- %7
      .pure .add64 [5, 0],  -- %8
      .load .B8 false false 0,  -- %9
      .pure .trunc64to32 [8],  -- %10
      .pure .zext32to64 [0],  -- %11
      .pure .add64 [9, 0],  -- %12
      .load .B8 false false 0,  -- %13
      .pure .sub32 [4, 0],  -- %14
      .pure .subFlags32 [5, 1]  -- %15
    ],
    term := .condBr (.flags .NE 0) 31 [0] 1 [15, 14, 13, 11, 12, 10] }

-- Block 1 (%0=x0, %1=x1, %2=x2, %3=x4, %4=x3, %5=x5)
@[expose] def mainGtU_ir_1 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [5],  -- %6
      .pure (.const32 0x1#32) [],  -- %7
      .pure .add32 [1, 0],  -- %8
      .pure .trunc64to32 [7],  -- %9
      .pure (.const32 0x1#32) [],  -- %10
      .pure .add32 [1, 0],  -- %11
      .pure .zext32to64 [3],  -- %12
      .pure .add64 [10, 0],  -- %13
      .load .B8 false false 0,  -- %14
      .pure .zext32to64 [3],  -- %15
      .pure .add64 [13, 0],  -- %16
      .load .B8 false false 0,  -- %17
      .pure .sub32 [3, 0],  -- %18
      .pure .subFlags32 [4, 1]  -- %19
    ],
    term := .condBr (.flags .NE 0) 31 [0] 2 [19, 18, 17, 16, 15, 14] }

-- Block 2 (%0=x0, %1=x1, %2=x2, %3=x4, %4=x3, %5=x5)
@[expose] def mainGtU_ir_2 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [5],  -- %6
      .pure (.const32 0x2#32) [],  -- %7
      .pure .add32 [1, 0],  -- %8
      .pure .trunc64to32 [7],  -- %9
      .pure (.const32 0x2#32) [],  -- %10
      .pure .add32 [1, 0],  -- %11
      .pure .zext32to64 [3],  -- %12
      .pure .add64 [10, 0],  -- %13
      .load .B8 false false 0,  -- %14
      .pure .zext32to64 [3],  -- %15
      .pure .add64 [13, 0],  -- %16
      .load .B8 false false 0,  -- %17
      .pure .sub32 [3, 0],  -- %18
      .pure .subFlags32 [4, 1]  -- %19
    ],
    term := .condBr (.flags .NE 0) 31 [0] 3 [19, 18, 17, 16, 15, 14] }

-- Block 3 (%0=x0, %1=x1, %2=x2, %3=x4, %4=x3, %5=x5)
@[expose] def mainGtU_ir_3 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [5],  -- %6
      .pure (.const32 0x3#32) [],  -- %7
      .pure .add32 [1, 0],  -- %8
      .pure .trunc64to32 [7],  -- %9
      .pure (.const32 0x3#32) [],  -- %10
      .pure .add32 [1, 0],  -- %11
      .pure .zext32to64 [3],  -- %12
      .pure .add64 [10, 0],  -- %13
      .load .B8 false false 0,  -- %14
      .pure .zext32to64 [3],  -- %15
      .pure .add64 [13, 0],  -- %16
      .load .B8 false false 0,  -- %17
      .pure .sub32 [3, 0],  -- %18
      .pure .subFlags32 [4, 1]  -- %19
    ],
    term := .condBr (.flags .NE 0) 31 [0] 4 [19, 18, 17, 16, 15, 14] }

-- Block 4 (%0=x0, %1=x1, %2=x2, %3=x4, %4=x3, %5=x5)
@[expose] def mainGtU_ir_4 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [5],  -- %6
      .pure (.const32 0x4#32) [],  -- %7
      .pure .add32 [1, 0],  -- %8
      .pure .trunc64to32 [7],  -- %9
      .pure (.const32 0x4#32) [],  -- %10
      .pure .add32 [1, 0],  -- %11
      .pure .zext32to64 [3],  -- %12
      .pure .add64 [10, 0],  -- %13
      .load .B8 false false 0,  -- %14
      .pure .zext32to64 [3],  -- %15
      .pure .add64 [13, 0],  -- %16
      .load .B8 false false 0,  -- %17
      .pure .sub32 [3, 0],  -- %18
      .pure .subFlags32 [4, 1]  -- %19
    ],
    term := .condBr (.flags .NE 0) 31 [0] 5 [19, 18, 17, 16, 15, 14] }

-- Block 5 (%0=x0, %1=x1, %2=x2, %3=x4, %4=x3, %5=x5)
@[expose] def mainGtU_ir_5 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [5],  -- %6
      .pure (.const32 0x5#32) [],  -- %7
      .pure .add32 [1, 0],  -- %8
      .pure .trunc64to32 [7],  -- %9
      .pure (.const32 0x5#32) [],  -- %10
      .pure .add32 [1, 0],  -- %11
      .pure .zext32to64 [3],  -- %12
      .pure .add64 [10, 0],  -- %13
      .load .B8 false false 0,  -- %14
      .pure .zext32to64 [3],  -- %15
      .pure .add64 [13, 0],  -- %16
      .load .B8 false false 0,  -- %17
      .pure .sub32 [3, 0],  -- %18
      .pure .subFlags32 [4, 1]  -- %19
    ],
    term := .condBr (.flags .NE 0) 31 [0] 6 [19, 18, 17, 16, 15, 14] }

-- Block 6 (%0=x0, %1=x1, %2=x2, %3=x4, %4=x3, %5=x5)
@[expose] def mainGtU_ir_6 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [5],  -- %6
      .pure (.const32 0x6#32) [],  -- %7
      .pure .add32 [1, 0],  -- %8
      .pure .trunc64to32 [7],  -- %9
      .pure (.const32 0x6#32) [],  -- %10
      .pure .add32 [1, 0],  -- %11
      .pure .zext32to64 [3],  -- %12
      .pure .add64 [10, 0],  -- %13
      .load .B8 false false 0,  -- %14
      .pure .zext32to64 [3],  -- %15
      .pure .add64 [13, 0],  -- %16
      .load .B8 false false 0,  -- %17
      .pure .sub32 [3, 0],  -- %18
      .pure .subFlags32 [4, 1]  -- %19
    ],
    term := .condBr (.flags .NE 0) 31 [0] 7 [19, 18, 17, 16, 15, 14] }

-- Block 7 (%0=x0, %1=x1, %2=x2, %3=x4, %4=x3, %5=x5)
@[expose] def mainGtU_ir_7 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [5],  -- %6
      .pure (.const32 0x7#32) [],  -- %7
      .pure .add32 [1, 0],  -- %8
      .pure .trunc64to32 [7],  -- %9
      .pure (.const32 0x7#32) [],  -- %10
      .pure .add32 [1, 0],  -- %11
      .pure .zext32to64 [3],  -- %12
      .pure .add64 [10, 0],  -- %13
      .load .B8 false false 0,  -- %14
      .pure .zext32to64 [3],  -- %15
      .pure .add64 [13, 0],  -- %16
      .load .B8 false false 0,  -- %17
      .pure .sub32 [3, 0],  -- %18
      .pure .subFlags32 [4, 1]  -- %19
    ],
    term := .condBr (.flags .NE 0) 31 [0] 8 [19, 18, 17, 16, 15, 14] }

-- Block 8 (%0=x0, %1=x1, %2=x2, %3=x4, %4=x3, %5=x5)
@[expose] def mainGtU_ir_8 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [5],  -- %6
      .pure (.const32 0x8#32) [],  -- %7
      .pure .add32 [1, 0],  -- %8
      .pure .trunc64to32 [7],  -- %9
      .pure (.const32 0x8#32) [],  -- %10
      .pure .add32 [1, 0],  -- %11
      .pure .zext32to64 [3],  -- %12
      .pure .add64 [10, 0],  -- %13
      .load .B8 false false 0,  -- %14
      .pure .zext32to64 [3],  -- %15
      .pure .add64 [13, 0],  -- %16
      .load .B8 false false 0,  -- %17
      .pure .sub32 [3, 0],  -- %18
      .pure .subFlags32 [4, 1]  -- %19
    ],
    term := .condBr (.flags .NE 0) 31 [0] 9 [19, 18, 17, 16, 15, 14] }

-- Block 9 (%0=x0, %1=x1, %2=x2, %3=x4, %4=x3, %5=x5)
@[expose] def mainGtU_ir_9 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [5],  -- %6
      .pure (.const32 0x9#32) [],  -- %7
      .pure .add32 [1, 0],  -- %8
      .pure .trunc64to32 [7],  -- %9
      .pure (.const32 0x9#32) [],  -- %10
      .pure .add32 [1, 0],  -- %11
      .pure .zext32to64 [3],  -- %12
      .pure .add64 [10, 0],  -- %13
      .load .B8 false false 0,  -- %14
      .pure .zext32to64 [3],  -- %15
      .pure .add64 [13, 0],  -- %16
      .load .B8 false false 0,  -- %17
      .pure .sub32 [3, 0],  -- %18
      .pure .subFlags32 [4, 1]  -- %19
    ],
    term := .condBr (.flags .NE 0) 31 [0] 10 [19, 18, 17, 16, 15, 14] }

-- Block 10 (%0=x0, %1=x1, %2=x2, %3=x4, %4=x3, %5=x5)
@[expose] def mainGtU_ir_10 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [5],  -- %6
      .pure (.const32 0xa#32) [],  -- %7
      .pure .add32 [1, 0],  -- %8
      .pure .trunc64to32 [7],  -- %9
      .pure (.const32 0xa#32) [],  -- %10
      .pure .add32 [1, 0],  -- %11
      .pure .zext32to64 [3],  -- %12
      .pure .add64 [10, 0],  -- %13
      .load .B8 false false 0,  -- %14
      .pure .zext32to64 [3],  -- %15
      .pure .add64 [13, 0],  -- %16
      .load .B8 false false 0,  -- %17
      .pure .sub32 [3, 0],  -- %18
      .pure .subFlags32 [4, 1]  -- %19
    ],
    term := .condBr (.flags .NE 0) 31 [0] 11 [19, 18, 17, 16, 15, 14] }

-- Block 11 (%0=x0, %1=x1, %2=x2, %3=x4, %4=x3, %5=x5)
@[expose] def mainGtU_ir_11 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [5],  -- %6
      .pure (.const32 0xb#32) [],  -- %7
      .pure .add32 [1, 0],  -- %8
      .pure .trunc64to32 [7],  -- %9
      .pure (.const32 0xb#32) [],  -- %10
      .pure .add32 [1, 0],  -- %11
      .pure .zext32to64 [3],  -- %12
      .pure .add64 [10, 0],  -- %13
      .load .B8 false false 0,  -- %14
      .pure .zext32to64 [3],  -- %15
      .pure .add64 [13, 0],  -- %16
      .load .B8 false false 0,  -- %17
      .pure .sub32 [3, 0],  -- %18
      .pure .subFlags32 [4, 1]  -- %19
    ],
    term := .condBr (.flags .NE 0) 31 [0] 12 [19, 18, 16, 17, 15, 14] }

-- Block 12 (%0=x0, %1=x1, %2=x4, %3=x2, %4=x3, %5=x5)
@[expose] def mainGtU_ir_12 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [5],  -- %6
      .pure (.const32 0xc#32) [],  -- %7
      .pure .add32 [1, 0],  -- %8
      .pure .trunc64to32 [7],  -- %9
      .pure (.const32 0xc#32) [],  -- %10
      .pure .add32 [1, 0],  -- %11
      .pure .trunc64to32 [9],  -- %12
      .pure (.const32 0x10#32) [],  -- %13
      .pure .add32 [1, 0],  -- %14
      .pure .zext32to64 [6],  -- %15
      .pure .zext32to64 [4],  -- %16
      .pure .zext32to64 [2]  -- %17
    ],
    term := .jump 13 [2, 1, 14, 13, 12, 15, 0] }

-- Block 13 (%0=x9, %1=x10, %2=x2, %3=x3, %4=x5, %5=x4, %6=x8)
@[expose] def mainGtU_ir_13 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %7
      .pure .trunc64to32 [7],  -- %8
      .pure .or32 [1, 0],  -- %9
      .pure (.const32 0x0#32) [],  -- %10
      .pure .trunc64to32 [9],  -- %11
      .pure .or32 [1, 0],  -- %12
      .pure .zext32to64 [3],  -- %13
      .pure .add64 [11, 0],  -- %14
      .load .B8 false false 0,  -- %15
      .pure .zext32to64 [3],  -- %16
      .pure .add64 [14, 0],  -- %17
      .load .B8 false false 0,  -- %18
      .pure .sub32 [3, 0],  -- %19
      .pure .subFlags32 [4, 1],  -- %20
      .pure .zext32to64 [11],  -- %21
      .pure .zext32to64 [9]  -- %22
    ],
    term := .condBr (.flags .NE 2) 31 [2] 14 [19, 1, 0, 20, 18, 17, 16] }

-- Block 14 (%0=x3, %1=x9, %2=x10, %3=x2, %4=x5, %5=x4, %6=x8)
@[expose] def mainGtU_ir_14 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.shl64Imm 1) [5],  -- %7
      .pure .add64 [7, 0],  -- %8
      .load .H16 false false 0,  -- %9
      .pure (.shl64Imm 1) [7],  -- %10
      .pure .add64 [10, 0],  -- %11
      .load .H16 false false 0,  -- %12
      .pure .sub32 [3, 0],  -- %13
      .pure .subFlags32 [4, 1]  -- %14
    ],
    term := .condBr (.flags .NE 0) 31 [0] 15 [13, 12, 11, 14, 10, 9, 8] }

-- Block 15 (%0=x9, %1=x10, %2=x2, %3=x3, %4=x5, %5=x4, %6=x8)
@[expose] def mainGtU_ir_15 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [6],  -- %7
      .pure (.const32 0x1#32) [],  -- %8
      .pure .add32 [1, 0],  -- %9
      .pure .trunc64to32 [8],  -- %10
      .pure (.const32 0x1#32) [],  -- %11
      .pure .add32 [1, 0],  -- %12
      .pure .zext32to64 [3],  -- %13
      .pure .add64 [11, 0],  -- %14
      .load .B8 false false 0,  -- %15
      .pure .zext32to64 [3],  -- %16
      .pure .add64 [14, 0],  -- %17
      .load .B8 false false 0,  -- %18
      .pure .sub32 [3, 0],  -- %19
      .pure .subFlags32 [4, 1],  -- %20
      .pure .zext32to64 [11],  -- %21
      .pure .zext32to64 [9]  -- %22
    ],
    term := .condBr (.flags .NE 2) 31 [2] 16 [19, 1, 0, 22, 21, 20, 18, 17, 16] }

-- Block 16 (%0=x3, %1=x11, %2=x12, %3=x9, %4=x10, %5=x2, %6=x5, %7=x4, %8=x8)
@[expose] def mainGtU_ir_16 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [7],  -- %9
      .pure .zext32to64 [0],  -- %10
      .pure (.shl64Imm 1) [0],  -- %11
      .pure .add64 [11, 0],  -- %12
      .load .H16 false false 0,  -- %13
      .pure .trunc64to32 [11],  -- %14
      .pure .zext32to64 [0],  -- %15
      .pure (.shl64Imm 1) [0],  -- %16
      .pure .add64 [16, 0],  -- %17
      .load .H16 false false 0,  -- %18
      .pure .sub32 [5, 0],  -- %19
      .pure .subFlags32 [6, 1]  -- %20
    ],
    term := .condBr (.flags .NE 0) 31 [0] 17 [17, 16, 15, 20, 14, 13, 12] }

-- Block 17 (%0=x9, %1=x10, %2=x2, %3=x3, %4=x5, %5=x4, %6=x8)
@[expose] def mainGtU_ir_17 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [6],  -- %7
      .pure (.const32 0x2#32) [],  -- %8
      .pure .add32 [1, 0],  -- %9
      .pure .trunc64to32 [8],  -- %10
      .pure (.const32 0x2#32) [],  -- %11
      .pure .add32 [1, 0],  -- %12
      .pure .zext32to64 [3],  -- %13
      .pure .add64 [11, 0],  -- %14
      .load .B8 false false 0,  -- %15
      .pure .zext32to64 [3],  -- %16
      .pure .add64 [14, 0],  -- %17
      .load .B8 false false 0,  -- %18
      .pure .sub32 [3, 0],  -- %19
      .pure .subFlags32 [4, 1],  -- %20
      .pure .zext32to64 [11],  -- %21
      .pure .zext32to64 [9]  -- %22
    ],
    term := .condBr (.flags .NE 2) 31 [2] 18 [19, 1, 0, 22, 21, 20, 18, 17, 16] }

-- Block 18 (%0=x3, %1=x11, %2=x12, %3=x9, %4=x10, %5=x2, %6=x5, %7=x4, %8=x8)
@[expose] def mainGtU_ir_18 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [7],  -- %9
      .pure .zext32to64 [0],  -- %10
      .pure (.shl64Imm 1) [0],  -- %11
      .pure .add64 [11, 0],  -- %12
      .load .H16 false false 0,  -- %13
      .pure .trunc64to32 [11],  -- %14
      .pure .zext32to64 [0],  -- %15
      .pure (.shl64Imm 1) [0],  -- %16
      .pure .add64 [16, 0],  -- %17
      .load .H16 false false 0,  -- %18
      .pure .sub32 [5, 0],  -- %19
      .pure .subFlags32 [6, 1]  -- %20
    ],
    term := .condBr (.flags .NE 0) 31 [0] 19 [17, 16, 15, 20, 14, 13, 12] }

-- Block 19 (%0=x9, %1=x10, %2=x2, %3=x3, %4=x5, %5=x4, %6=x8)
@[expose] def mainGtU_ir_19 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [6],  -- %7
      .pure (.const32 0x3#32) [],  -- %8
      .pure .add32 [1, 0],  -- %9
      .pure .trunc64to32 [8],  -- %10
      .pure (.const32 0x3#32) [],  -- %11
      .pure .add32 [1, 0],  -- %12
      .pure .zext32to64 [3],  -- %13
      .pure .add64 [11, 0],  -- %14
      .load .B8 false false 0,  -- %15
      .pure .zext32to64 [3],  -- %16
      .pure .add64 [14, 0],  -- %17
      .load .B8 false false 0,  -- %18
      .pure .sub32 [3, 0],  -- %19
      .pure .subFlags32 [4, 1],  -- %20
      .pure .zext32to64 [11],  -- %21
      .pure .zext32to64 [9]  -- %22
    ],
    term := .condBr (.flags .NE 2) 31 [2] 20 [19, 1, 0, 22, 21, 20, 18, 17, 16] }

-- Block 20 (%0=x3, %1=x11, %2=x12, %3=x9, %4=x10, %5=x2, %6=x5, %7=x4, %8=x8)
@[expose] def mainGtU_ir_20 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [7],  -- %9
      .pure .zext32to64 [0],  -- %10
      .pure (.shl64Imm 1) [0],  -- %11
      .pure .add64 [11, 0],  -- %12
      .load .H16 false false 0,  -- %13
      .pure .trunc64to32 [11],  -- %14
      .pure .zext32to64 [0],  -- %15
      .pure (.shl64Imm 1) [0],  -- %16
      .pure .add64 [16, 0],  -- %17
      .load .H16 false false 0,  -- %18
      .pure .sub32 [5, 0],  -- %19
      .pure .subFlags32 [6, 1]  -- %20
    ],
    term := .condBr (.flags .NE 0) 31 [0] 21 [17, 16, 15, 20, 14, 13, 12] }

-- Block 21 (%0=x9, %1=x10, %2=x2, %3=x3, %4=x5, %5=x4, %6=x8)
@[expose] def mainGtU_ir_21 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [6],  -- %7
      .pure (.const32 0x4#32) [],  -- %8
      .pure .add32 [1, 0],  -- %9
      .pure .trunc64to32 [8],  -- %10
      .pure (.const32 0x4#32) [],  -- %11
      .pure .add32 [1, 0],  -- %12
      .pure .zext32to64 [3],  -- %13
      .pure .add64 [11, 0],  -- %14
      .load .B8 false false 0,  -- %15
      .pure .zext32to64 [3],  -- %16
      .pure .add64 [14, 0],  -- %17
      .load .B8 false false 0,  -- %18
      .pure .sub32 [3, 0],  -- %19
      .pure .subFlags32 [4, 1],  -- %20
      .pure .zext32to64 [11],  -- %21
      .pure .zext32to64 [9]  -- %22
    ],
    term := .condBr (.flags .NE 2) 31 [2] 22 [19, 1, 0, 22, 21, 20, 18, 17, 16] }

-- Block 22 (%0=x3, %1=x11, %2=x12, %3=x9, %4=x10, %5=x2, %6=x5, %7=x4, %8=x8)
@[expose] def mainGtU_ir_22 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [7],  -- %9
      .pure .zext32to64 [0],  -- %10
      .pure (.shl64Imm 1) [0],  -- %11
      .pure .add64 [11, 0],  -- %12
      .load .H16 false false 0,  -- %13
      .pure .trunc64to32 [11],  -- %14
      .pure .zext32to64 [0],  -- %15
      .pure (.shl64Imm 1) [0],  -- %16
      .pure .add64 [16, 0],  -- %17
      .load .H16 false false 0,  -- %18
      .pure .sub32 [5, 0],  -- %19
      .pure .subFlags32 [6, 1]  -- %20
    ],
    term := .condBr (.flags .NE 0) 31 [0] 23 [17, 16, 15, 20, 14, 13, 12] }

-- Block 23 (%0=x9, %1=x10, %2=x2, %3=x3, %4=x5, %5=x4, %6=x8)
@[expose] def mainGtU_ir_23 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [6],  -- %7
      .pure (.const32 0x5#32) [],  -- %8
      .pure .add32 [1, 0],  -- %9
      .pure .trunc64to32 [8],  -- %10
      .pure (.const32 0x5#32) [],  -- %11
      .pure .add32 [1, 0],  -- %12
      .pure .zext32to64 [3],  -- %13
      .pure .add64 [11, 0],  -- %14
      .load .B8 false false 0,  -- %15
      .pure .zext32to64 [3],  -- %16
      .pure .add64 [14, 0],  -- %17
      .load .B8 false false 0,  -- %18
      .pure .sub32 [3, 0],  -- %19
      .pure .subFlags32 [4, 1],  -- %20
      .pure .zext32to64 [11],  -- %21
      .pure .zext32to64 [9]  -- %22
    ],
    term := .condBr (.flags .NE 2) 31 [2] 24 [19, 1, 0, 22, 21, 20, 18, 17, 16] }

-- Block 24 (%0=x3, %1=x11, %2=x12, %3=x9, %4=x10, %5=x2, %6=x5, %7=x4, %8=x8)
@[expose] def mainGtU_ir_24 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [7],  -- %9
      .pure .zext32to64 [0],  -- %10
      .pure (.shl64Imm 1) [0],  -- %11
      .pure .add64 [11, 0],  -- %12
      .load .H16 false false 0,  -- %13
      .pure .trunc64to32 [11],  -- %14
      .pure .zext32to64 [0],  -- %15
      .pure (.shl64Imm 1) [0],  -- %16
      .pure .add64 [16, 0],  -- %17
      .load .H16 false false 0,  -- %18
      .pure .sub32 [5, 0],  -- %19
      .pure .subFlags32 [6, 1]  -- %20
    ],
    term := .condBr (.flags .NE 0) 31 [0] 25 [17, 16, 15, 20, 14, 13, 12] }

-- Block 25 (%0=x9, %1=x10, %2=x2, %3=x3, %4=x5, %5=x4, %6=x8)
@[expose] def mainGtU_ir_25 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [6],  -- %7
      .pure (.const32 0x6#32) [],  -- %8
      .pure .add32 [1, 0],  -- %9
      .pure .trunc64to32 [8],  -- %10
      .pure (.const32 0x6#32) [],  -- %11
      .pure .add32 [1, 0],  -- %12
      .pure .zext32to64 [3],  -- %13
      .pure .add64 [11, 0],  -- %14
      .load .B8 false false 0,  -- %15
      .pure .zext32to64 [3],  -- %16
      .pure .add64 [14, 0],  -- %17
      .load .B8 false false 0,  -- %18
      .pure .sub32 [3, 0],  -- %19
      .pure .subFlags32 [4, 1],  -- %20
      .pure .zext32to64 [11],  -- %21
      .pure .zext32to64 [9]  -- %22
    ],
    term := .condBr (.flags .NE 2) 31 [2] 26 [19, 1, 0, 22, 21, 20, 18, 17, 16] }

-- Block 26 (%0=x3, %1=x11, %2=x12, %3=x9, %4=x10, %5=x2, %6=x5, %7=x4, %8=x8)
@[expose] def mainGtU_ir_26 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [7],  -- %9
      .pure .zext32to64 [0],  -- %10
      .pure (.shl64Imm 1) [0],  -- %11
      .pure .add64 [11, 0],  -- %12
      .load .H16 false false 0,  -- %13
      .pure .trunc64to32 [11],  -- %14
      .pure .zext32to64 [0],  -- %15
      .pure (.shl64Imm 1) [0],  -- %16
      .pure .add64 [16, 0],  -- %17
      .load .H16 false false 0,  -- %18
      .pure .sub32 [5, 0],  -- %19
      .pure .subFlags32 [6, 1]  -- %20
    ],
    term := .condBr (.flags .NE 0) 31 [0] 27 [17, 16, 15, 20, 14, 13, 12] }

-- Block 27 (%0=x9, %1=x10, %2=x2, %3=x3, %4=x5, %5=x4, %6=x8)
@[expose] def mainGtU_ir_27 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [6],  -- %7
      .pure (.const32 0x7#32) [],  -- %8
      .pure .add32 [1, 0],  -- %9
      .pure .trunc64to32 [8],  -- %10
      .pure (.const32 0x7#32) [],  -- %11
      .pure .add32 [1, 0],  -- %12
      .pure .zext32to64 [3],  -- %13
      .pure .add64 [11, 0],  -- %14
      .load .B8 false false 0,  -- %15
      .pure .zext32to64 [3],  -- %16
      .pure .add64 [14, 0],  -- %17
      .load .B8 false false 0,  -- %18
      .pure .sub32 [3, 0],  -- %19
      .pure .subFlags32 [4, 1],  -- %20
      .pure .zext32to64 [11],  -- %21
      .pure .zext32to64 [9]  -- %22
    ],
    term := .condBr (.flags .NE 2) 31 [2] 28 [19, 1, 0, 22, 21, 18, 17, 16, 20] }

-- Block 28 (%0=x3, %1=x11, %2=x12, %3=x9, %4=x10, %5=x5, %6=x4, %7=x8, %8=x2)
@[expose] def mainGtU_ir_28 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [7],  -- %9
      .pure .zext32to64 [0],  -- %10
      .pure (.shl64Imm 1) [0],  -- %11
      .pure .add64 [11, 0],  -- %12
      .load .H16 false false 0,  -- %13
      .pure .trunc64to32 [11],  -- %14
      .pure .zext32to64 [0],  -- %15
      .pure (.shl64Imm 1) [0],  -- %16
      .pure .add64 [16, 0],  -- %17
      .load .H16 false false 0,  -- %18
      .pure .sub32 [5, 0],  -- %19
      .pure .subFlags32 [6, 1]  -- %20
    ],
    term := .condBr (.flags .NE 0) 31 [0] 29 [17, 16, 15, 14, 13, 12, 20] }

-- Block 29 (%0=x9, %1=x10, %2=x5, %3=x4, %4=x8, %5=x2, %6=x3)
@[expose] def mainGtU_ir_29 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [6],  -- %7
      .pure (.const32 0x8#32) [],  -- %8
      .pure .add32 [1, 0],  -- %9
      .pure .trunc64to32 [8],  -- %10
      .pure (.const32 0x8#32) [],  -- %11
      .pure .add32 [1, 0],  -- %12
      .load .W32 false false 10,  -- %13
      .pure .trunc64to32 [10],  -- %14
      .pure .sub32 [5, 0],  -- %15
      .pure .subFlags32 [6, 1],  -- %16
      .pure .trunc64to32 [12],  -- %17
      .pure (.const32 0x8#32) [],  -- %18
      .pure .sub32 [1, 0],  -- %19
      .pure (.const32 0x0#32) [],  -- %20
      .pure (.const32 0x0#32) [],  -- %21
      .pure .or32 [1, 0],  -- %22
      .pure (.const32 0x0#32) [],  -- %23
      .pure .trunc64to32 [20],  -- %24
      .pure (.csel32 .CC) [1, 0, 8],  -- %25
      .pure .trunc64to32 [22],  -- %26
      .pure .sub32 [14, 0],  -- %27
      .pure .subFlags32 [15, 1],  -- %28
      .pure (.const32 0x1#32) [],  -- %29
      .pure .sub32 [16, 0],  -- %30
      .pure (.const32 0x0#32) [],  -- %31
      .pure .trunc64to32 [28],  -- %32
      .pure (.csel32 .CC) [1, 0, 4],  -- %33
      .pure (.const32 0x7#32) [],  -- %34
      .pure .sub32 [15, 0],  -- %35
      .pure .subFlags32 [16, 1],  -- %36
      .pure .sub32 [27, 11],  -- %37
      .pure .sub32 [25, 4],  -- %38
      .store .W32 36 8,  -- effect
      .pure .zext32to64 [1],  -- %39
      .pure .zext32to64 [1],  -- %40
      .pure .zext32to64 [21],  -- %41
      .pure .zext32to64 [19]  -- %42
    ],
    term := .condBr (.flags .GT 6) 13 [3, 2, 37, 36, 40, 39, 1] 30 [0] }

-- Block 30 (%0=x0)
@[expose] def mainGtU_ir_30 : BasicBlock :=
  { params := [.i64],
    ops := [
    ],
    term := .ret [0] }

-- Block 31 (%0=flags)
@[expose] def mainGtU_ir_31 : BasicBlock :=
  { params := [.flags],
    ops := [
      .pure (.const32 0x0#32) [],  -- %1
      .pure (.const32 0x0#32) [],  -- %2
      .pure (.csinc32 .LS) [1, 0, 2],  -- %3
      .pure .zext32to64 [0]  -- %4
    ],
    term := .ret [0] }

@[expose] def mainGtUIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64, .i64, .i64, .i64, .i64, .i64],
    retTys := [.i64],
    allocas := [],
    blocks := (List.append [mainGtU_ir_0, mainGtU_ir_1, mainGtU_ir_2, mainGtU_ir_3, mainGtU_ir_4, mainGtU_ir_5, mainGtU_ir_6, mainGtU_ir_7, mainGtU_ir_8, mainGtU_ir_9, mainGtU_ir_10, mainGtU_ir_11, mainGtU_ir_12, mainGtU_ir_13, mainGtU_ir_14, mainGtU_ir_15] [mainGtU_ir_16, mainGtU_ir_17, mainGtU_ir_18, mainGtU_ir_19, mainGtU_ir_20, mainGtU_ir_21, mainGtU_ir_22, mainGtU_ir_23, mainGtU_ir_24, mainGtU_ir_25, mainGtU_ir_26, mainGtU_ir_27, mainGtU_ir_28, mainGtU_ir_29, mainGtU_ir_30, mainGtU_ir_31]) }

private def mainGtUBlockOffs : List Nat := (List.append [0, 16, 40, 64, 88, 112, 136, 160, 184, 208, 232, 256, 280, 292, 316, 332] [356, 372, 396, 412, 436, 452, 476, 492, 516, 532, 556, 572, 596, 612, 672, 676])

private def mainGtUChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  (List.append [([], mainGtU_blkBytes_0), ([], mainGtU_blkBytes_1), ([], mainGtU_blkBytes_2), ([], mainGtU_blkBytes_3), ([], mainGtU_blkBytes_4), ([], mainGtU_blkBytes_5), ([], mainGtU_blkBytes_6), ([], mainGtU_blkBytes_7), ([], mainGtU_blkBytes_8), ([], mainGtU_blkBytes_9), ([], mainGtU_blkBytes_10), ([], mainGtU_blkBytes_11), ([], mainGtU_blkBytes_12), ([], mainGtU_blkBytes_13), ([], mainGtU_blkBytes_14), ([], mainGtU_blkBytes_15)] [([], mainGtU_blkBytes_16), ([], mainGtU_blkBytes_17), ([], mainGtU_blkBytes_18), ([], mainGtU_blkBytes_19), ([], mainGtU_blkBytes_20), ([], mainGtU_blkBytes_21), ([], mainGtU_blkBytes_22), ([], mainGtU_blkBytes_23), ([], mainGtU_blkBytes_24), ([], mainGtU_blkBytes_25), ([], mainGtU_blkBytes_26), ([], mainGtU_blkBytes_27), ([], mainGtU_blkBytes_28), ([], mainGtU_blkBytes_29), ([], mainGtU_blkBytes_30), ([], mainGtU_blkBytes_31)])

private def mainGtUTail : List (BitVec 8) := []

private theorem mainGtU_meta_ok :
    checkFnCertMeta mainGtUAtom mainGtUMachCFG mainGtUHints mainGtUIR mainGtUChunks mainGtUTail mainGtUBlockOffs = true := by
  decide +kernel

private theorem mainGtU_blk0_mach :
    checkFnMachBlockBytes mainGtUAtom.relocs mainGtU_blkBytes_0 mainGtU_blk_0 = true := by
  decide +kernel
private theorem mainGtU_blk0_lift :
    (liftFnBlockFast mainGtUBlockOffs mainGtUHints 0 mainGtU_blk_0 == some mainGtU_ir_0) = true := by
  decide +kernel
private theorem mainGtU_blk1_mach :
    checkFnMachBlockBytes mainGtUAtom.relocs mainGtU_blkBytes_1 mainGtU_blk_1 = true := by
  decide +kernel
private theorem mainGtU_blk1_lift :
    (liftFnBlockFast mainGtUBlockOffs mainGtUHints 1 mainGtU_blk_1 == some mainGtU_ir_1) = true := by
  decide +kernel
private theorem mainGtU_blk2_mach :
    checkFnMachBlockBytes mainGtUAtom.relocs mainGtU_blkBytes_2 mainGtU_blk_2 = true := by
  decide +kernel
private theorem mainGtU_blk2_lift :
    (liftFnBlockFast mainGtUBlockOffs mainGtUHints 2 mainGtU_blk_2 == some mainGtU_ir_2) = true := by
  decide +kernel
private theorem mainGtU_blk3_mach :
    checkFnMachBlockBytes mainGtUAtom.relocs mainGtU_blkBytes_3 mainGtU_blk_3 = true := by
  decide +kernel
private theorem mainGtU_blk3_lift :
    (liftFnBlockFast mainGtUBlockOffs mainGtUHints 3 mainGtU_blk_3 == some mainGtU_ir_3) = true := by
  decide +kernel
private theorem mainGtU_blk4_mach :
    checkFnMachBlockBytes mainGtUAtom.relocs mainGtU_blkBytes_4 mainGtU_blk_4 = true := by
  decide +kernel
private theorem mainGtU_blk4_lift :
    (liftFnBlockFast mainGtUBlockOffs mainGtUHints 4 mainGtU_blk_4 == some mainGtU_ir_4) = true := by
  decide +kernel
private theorem mainGtU_blk5_mach :
    checkFnMachBlockBytes mainGtUAtom.relocs mainGtU_blkBytes_5 mainGtU_blk_5 = true := by
  decide +kernel
private theorem mainGtU_blk5_lift :
    (liftFnBlockFast mainGtUBlockOffs mainGtUHints 5 mainGtU_blk_5 == some mainGtU_ir_5) = true := by
  decide +kernel
private theorem mainGtU_blk6_mach :
    checkFnMachBlockBytes mainGtUAtom.relocs mainGtU_blkBytes_6 mainGtU_blk_6 = true := by
  decide +kernel
private theorem mainGtU_blk6_lift :
    (liftFnBlockFast mainGtUBlockOffs mainGtUHints 6 mainGtU_blk_6 == some mainGtU_ir_6) = true := by
  decide +kernel
private theorem mainGtU_blk7_mach :
    checkFnMachBlockBytes mainGtUAtom.relocs mainGtU_blkBytes_7 mainGtU_blk_7 = true := by
  decide +kernel
private theorem mainGtU_blk7_lift :
    (liftFnBlockFast mainGtUBlockOffs mainGtUHints 7 mainGtU_blk_7 == some mainGtU_ir_7) = true := by
  decide +kernel
private theorem mainGtU_blk8_mach :
    checkFnMachBlockBytes mainGtUAtom.relocs mainGtU_blkBytes_8 mainGtU_blk_8 = true := by
  decide +kernel
private theorem mainGtU_blk8_lift :
    (liftFnBlockFast mainGtUBlockOffs mainGtUHints 8 mainGtU_blk_8 == some mainGtU_ir_8) = true := by
  decide +kernel
private theorem mainGtU_blk9_mach :
    checkFnMachBlockBytes mainGtUAtom.relocs mainGtU_blkBytes_9 mainGtU_blk_9 = true := by
  decide +kernel
private theorem mainGtU_blk9_lift :
    (liftFnBlockFast mainGtUBlockOffs mainGtUHints 9 mainGtU_blk_9 == some mainGtU_ir_9) = true := by
  decide +kernel
private theorem mainGtU_blk10_mach :
    checkFnMachBlockBytes mainGtUAtom.relocs mainGtU_blkBytes_10 mainGtU_blk_10 = true := by
  decide +kernel
private theorem mainGtU_blk10_lift :
    (liftFnBlockFast mainGtUBlockOffs mainGtUHints 10 mainGtU_blk_10 == some mainGtU_ir_10) = true := by
  decide +kernel
private theorem mainGtU_blk11_mach :
    checkFnMachBlockBytes mainGtUAtom.relocs mainGtU_blkBytes_11 mainGtU_blk_11 = true := by
  decide +kernel
private theorem mainGtU_blk11_lift :
    (liftFnBlockFast mainGtUBlockOffs mainGtUHints 11 mainGtU_blk_11 == some mainGtU_ir_11) = true := by
  decide +kernel
private theorem mainGtU_blk12_mach :
    checkFnMachBlockBytes mainGtUAtom.relocs mainGtU_blkBytes_12 mainGtU_blk_12 = true := by
  decide +kernel
private theorem mainGtU_blk12_lift :
    (liftFnBlockFast mainGtUBlockOffs mainGtUHints 12 mainGtU_blk_12 == some mainGtU_ir_12) = true := by
  decide +kernel
private theorem mainGtU_blk13_mach :
    checkFnMachBlockBytes mainGtUAtom.relocs mainGtU_blkBytes_13 mainGtU_blk_13 = true := by
  decide +kernel
private theorem mainGtU_blk13_lift :
    (liftFnBlockFast mainGtUBlockOffs mainGtUHints 13 mainGtU_blk_13 == some mainGtU_ir_13) = true := by
  decide +kernel
private theorem mainGtU_blk14_mach :
    checkFnMachBlockBytes mainGtUAtom.relocs mainGtU_blkBytes_14 mainGtU_blk_14 = true := by
  decide +kernel
private theorem mainGtU_blk14_lift :
    (liftFnBlockFast mainGtUBlockOffs mainGtUHints 14 mainGtU_blk_14 == some mainGtU_ir_14) = true := by
  decide +kernel
private theorem mainGtU_blk15_mach :
    checkFnMachBlockBytes mainGtUAtom.relocs mainGtU_blkBytes_15 mainGtU_blk_15 = true := by
  decide +kernel
private theorem mainGtU_blk15_lift :
    (liftFnBlockFast mainGtUBlockOffs mainGtUHints 15 mainGtU_blk_15 == some mainGtU_ir_15) = true := by
  decide +kernel
private theorem mainGtU_blk16_mach :
    checkFnMachBlockBytes mainGtUAtom.relocs mainGtU_blkBytes_16 mainGtU_blk_16 = true := by
  decide +kernel
private theorem mainGtU_blk16_lift :
    (liftFnBlockFast mainGtUBlockOffs mainGtUHints 16 mainGtU_blk_16 == some mainGtU_ir_16) = true := by
  decide +kernel
private theorem mainGtU_blk17_mach :
    checkFnMachBlockBytes mainGtUAtom.relocs mainGtU_blkBytes_17 mainGtU_blk_17 = true := by
  decide +kernel
private theorem mainGtU_blk17_lift :
    (liftFnBlockFast mainGtUBlockOffs mainGtUHints 17 mainGtU_blk_17 == some mainGtU_ir_17) = true := by
  decide +kernel
private theorem mainGtU_blk18_mach :
    checkFnMachBlockBytes mainGtUAtom.relocs mainGtU_blkBytes_18 mainGtU_blk_18 = true := by
  decide +kernel
private theorem mainGtU_blk18_lift :
    (liftFnBlockFast mainGtUBlockOffs mainGtUHints 18 mainGtU_blk_18 == some mainGtU_ir_18) = true := by
  decide +kernel
private theorem mainGtU_blk19_mach :
    checkFnMachBlockBytes mainGtUAtom.relocs mainGtU_blkBytes_19 mainGtU_blk_19 = true := by
  decide +kernel
private theorem mainGtU_blk19_lift :
    (liftFnBlockFast mainGtUBlockOffs mainGtUHints 19 mainGtU_blk_19 == some mainGtU_ir_19) = true := by
  decide +kernel
private theorem mainGtU_blk20_mach :
    checkFnMachBlockBytes mainGtUAtom.relocs mainGtU_blkBytes_20 mainGtU_blk_20 = true := by
  decide +kernel
private theorem mainGtU_blk20_lift :
    (liftFnBlockFast mainGtUBlockOffs mainGtUHints 20 mainGtU_blk_20 == some mainGtU_ir_20) = true := by
  decide +kernel
private theorem mainGtU_blk21_mach :
    checkFnMachBlockBytes mainGtUAtom.relocs mainGtU_blkBytes_21 mainGtU_blk_21 = true := by
  decide +kernel
private theorem mainGtU_blk21_lift :
    (liftFnBlockFast mainGtUBlockOffs mainGtUHints 21 mainGtU_blk_21 == some mainGtU_ir_21) = true := by
  decide +kernel
private theorem mainGtU_blk22_mach :
    checkFnMachBlockBytes mainGtUAtom.relocs mainGtU_blkBytes_22 mainGtU_blk_22 = true := by
  decide +kernel
private theorem mainGtU_blk22_lift :
    (liftFnBlockFast mainGtUBlockOffs mainGtUHints 22 mainGtU_blk_22 == some mainGtU_ir_22) = true := by
  decide +kernel
private theorem mainGtU_blk23_mach :
    checkFnMachBlockBytes mainGtUAtom.relocs mainGtU_blkBytes_23 mainGtU_blk_23 = true := by
  decide +kernel
private theorem mainGtU_blk23_lift :
    (liftFnBlockFast mainGtUBlockOffs mainGtUHints 23 mainGtU_blk_23 == some mainGtU_ir_23) = true := by
  decide +kernel
private theorem mainGtU_blk24_mach :
    checkFnMachBlockBytes mainGtUAtom.relocs mainGtU_blkBytes_24 mainGtU_blk_24 = true := by
  decide +kernel
private theorem mainGtU_blk24_lift :
    (liftFnBlockFast mainGtUBlockOffs mainGtUHints 24 mainGtU_blk_24 == some mainGtU_ir_24) = true := by
  decide +kernel
private theorem mainGtU_blk25_mach :
    checkFnMachBlockBytes mainGtUAtom.relocs mainGtU_blkBytes_25 mainGtU_blk_25 = true := by
  decide +kernel
private theorem mainGtU_blk25_lift :
    (liftFnBlockFast mainGtUBlockOffs mainGtUHints 25 mainGtU_blk_25 == some mainGtU_ir_25) = true := by
  decide +kernel
private theorem mainGtU_blk26_mach :
    checkFnMachBlockBytes mainGtUAtom.relocs mainGtU_blkBytes_26 mainGtU_blk_26 = true := by
  decide +kernel
private theorem mainGtU_blk26_lift :
    (liftFnBlockFast mainGtUBlockOffs mainGtUHints 26 mainGtU_blk_26 == some mainGtU_ir_26) = true := by
  decide +kernel
private theorem mainGtU_blk27_mach :
    checkFnMachBlockBytes mainGtUAtom.relocs mainGtU_blkBytes_27 mainGtU_blk_27 = true := by
  decide +kernel
private theorem mainGtU_blk27_lift :
    (liftFnBlockFast mainGtUBlockOffs mainGtUHints 27 mainGtU_blk_27 == some mainGtU_ir_27) = true := by
  decide +kernel
private theorem mainGtU_blk28_mach :
    checkFnMachBlockBytes mainGtUAtom.relocs mainGtU_blkBytes_28 mainGtU_blk_28 = true := by
  decide +kernel
private theorem mainGtU_blk28_lift :
    (liftFnBlockFast mainGtUBlockOffs mainGtUHints 28 mainGtU_blk_28 == some mainGtU_ir_28) = true := by
  decide +kernel
private theorem mainGtU_blk29_mach :
    checkFnMachBlockBytes mainGtUAtom.relocs mainGtU_blkBytes_29 mainGtU_blk_29 = true := by
  decide +kernel
private theorem mainGtU_blk29_lift :
    (liftFnBlockFast mainGtUBlockOffs mainGtUHints 29 mainGtU_blk_29 == some mainGtU_ir_29) = true := by
  decide +kernel
private theorem mainGtU_blk30_mach :
    checkFnMachBlockBytes mainGtUAtom.relocs mainGtU_blkBytes_30 mainGtU_blk_30 = true := by
  decide +kernel
private theorem mainGtU_blk30_lift :
    (liftFnBlockFast mainGtUBlockOffs mainGtUHints 30 mainGtU_blk_30 == some mainGtU_ir_30) = true := by
  decide +kernel
private theorem mainGtU_blk31_mach :
    checkFnMachBlockBytes mainGtUAtom.relocs mainGtU_blkBytes_31 mainGtU_blk_31 = true := by
  decide +kernel
private theorem mainGtU_blk31_lift :
    (liftFnBlockFast mainGtUBlockOffs mainGtUHints 31 mainGtU_blk_31 == some mainGtU_ir_31) = true := by
  decide +kernel

theorem mainGtU_decompiled :
    checkFnDecompiled mainGtUAtom mainGtUMachCFG mainGtUHints mainGtUIR = true :=
  checkFnDecompiled_of_perBlock mainGtUChunks mainGtUTail mainGtUBlockOffs mainGtU_meta_ok
    (ListForall2.append (.cons mainGtU_blk0_mach (.cons mainGtU_blk1_mach (.cons mainGtU_blk2_mach (.cons mainGtU_blk3_mach (.cons mainGtU_blk4_mach (.cons mainGtU_blk5_mach (.cons mainGtU_blk6_mach (.cons mainGtU_blk7_mach (.cons mainGtU_blk8_mach (.cons mainGtU_blk9_mach (.cons mainGtU_blk10_mach (.cons mainGtU_blk11_mach (.cons mainGtU_blk12_mach (.cons mainGtU_blk13_mach (.cons mainGtU_blk14_mach (.cons mainGtU_blk15_mach .nil)))))))))))))))) (.cons mainGtU_blk16_mach (.cons mainGtU_blk17_mach (.cons mainGtU_blk18_mach (.cons mainGtU_blk19_mach (.cons mainGtU_blk20_mach (.cons mainGtU_blk21_mach (.cons mainGtU_blk22_mach (.cons mainGtU_blk23_mach (.cons mainGtU_blk24_mach (.cons mainGtU_blk25_mach (.cons mainGtU_blk26_mach (.cons mainGtU_blk27_mach (.cons mainGtU_blk28_mach (.cons mainGtU_blk29_mach (.cons mainGtU_blk30_mach (.cons mainGtU_blk31_mach .nil)))))))))))))))))
    (ListForall2.append_zipIdx 16 (.cons mainGtU_blk0_lift (.cons mainGtU_blk1_lift (.cons mainGtU_blk2_lift (.cons mainGtU_blk3_lift (.cons mainGtU_blk4_lift (.cons mainGtU_blk5_lift (.cons mainGtU_blk6_lift (.cons mainGtU_blk7_lift (.cons mainGtU_blk8_lift (.cons mainGtU_blk9_lift (.cons mainGtU_blk10_lift (.cons mainGtU_blk11_lift (.cons mainGtU_blk12_lift (.cons mainGtU_blk13_lift (.cons mainGtU_blk14_lift (.cons mainGtU_blk15_lift .nil)))))))))))))))) (.cons mainGtU_blk16_lift (.cons mainGtU_blk17_lift (.cons mainGtU_blk18_lift (.cons mainGtU_blk19_lift (.cons mainGtU_blk20_lift (.cons mainGtU_blk21_lift (.cons mainGtU_blk22_lift (.cons mainGtU_blk23_lift (.cons mainGtU_blk24_lift (.cons mainGtU_blk25_lift (.cons mainGtU_blk26_lift (.cons mainGtU_blk27_lift (.cons mainGtU_blk28_lift (.cons mainGtU_blk29_lift (.cons mainGtU_blk30_lift (.cons mainGtU_blk31_lift .nil)))))))))))))))))

theorem mainGtU_all64 : mainGtUHints.allBlockIn64 = true := by
  decide +kernel

theorem mainGtU_relocs_eq : mainGtUAtom.relocs = [] := rfl

end Bzip2ProofLib.Decomp.mainGtU
