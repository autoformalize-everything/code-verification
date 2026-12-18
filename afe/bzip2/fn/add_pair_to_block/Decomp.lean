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
# Decompiled `LowIR` + Translation Certificate for `add_pair_to_block` (`.text.add_pair_to_block`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Bzip2ProofLib.Decomp.add_pair_to_block

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift Bzip2ProofLib.Atoms.Bzlib

-- SymId 0: BZ2_crc32Table (0 args -> 0 rets)

private def add_pair_to_block_blkBytes_0 : List (BitVec 8) :=
  [0x08#8, 0xa4#8, 0x4b#8, 0x29#8, 0x3f#8, 0x05#8, 0x00#8, 0x71#8, 0x8b#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def add_pair_to_block_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .ldp .W32 false (.gpr 8#5) (.gpr 9#5) (.Offset (.gpr 0#5) 0x5c#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 9#5) 1#12 false }
    ],
    term := some { inst := .bCond .LT 0x30#64 } }

private def add_pair_to_block_blkBytes_1 : List (BitVec 8) :=
  [0x0b#8, 0x88#8, 0x42#8, 0xb9#8, 0x0a#8, 0x1d#8, 0x00#8, 0x12#8, 0x0c#8, 0x00#8, 0x00#8, 0x90#8, 0x8c#8, 0x01#8, 0x00#8, 0x91#8, 0xed#8, 0x03#8, 0x09#8, 0x2a#8]

@[expose] def add_pair_to_block_blk_1 : FnMachBlock :=
  { startOff := 12,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.gpr 0#5) 0x288#64) },
      { inst := .logicalImm .W32 .AND (.gpr 10#5) (.gpr 8#5) 0xff000000ff#64 },
      { inst := .nop, reloc := .adrpAdd 0 (.sym "BZ2_crc32Table" false) 0 (.gpr 12#5) },
      { inst := .logicalShift .W32 .ORR (.gpr 13#5) (.xzr) (.gpr 9#5) .LSL 0 }
    ],
    term := none }

private def add_pair_to_block_blkBytes_2 : List (BitVec 8) :=
  [0x4e#8, 0x61#8, 0x4b#8, 0x4a#8, 0xad#8, 0x05#8, 0x00#8, 0x71#8, 0x8e#8, 0x59#8, 0x6e#8, 0xb8#8, 0xcb#8, 0x21#8, 0x0b#8, 0x4a#8, 0x0b#8, 0x88#8, 0x02#8, 0xb9#8, 0x61#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def add_pair_to_block_blk_2 : FnMachBlock :=
  { startOff := 32,
    insts := [
      { inst := .logicalShift .W32 .EOR (.gpr 14#5) (.gpr 10#5) (.gpr 11#5) .LSR 24 },
      { inst := .addSubImm .W32 .SUBS (.gpr 13#5) (.gpr 13#5) 1#12 false },
      { inst := .ldr .W32 .W32 false (.gpr 14#5) (.RegOffset (.gpr 12#5) (.gpr 14#5) .UXTW 2) },
      { inst := .logicalShift .W32 .EOR (.gpr 11#5) (.gpr 14#5) (.gpr 11#5) .LSL 8 },
      { inst := .str .W32 (.gpr 11#5) (.Offset (.gpr 0#5) 0x288#64) }
    ],
    term := some { inst := .bCond .NE 0xffffffffffffffec#64 } }

private def add_pair_to_block_blkBytes_3 : List (BitVec 8) :=
  [0x0a#8, 0x00#8, 0x02#8, 0x91#8, 0x3f#8, 0x0d#8, 0x00#8, 0x71#8, 0x2b#8, 0x00#8, 0x80#8, 0x52#8, 0x4b#8, 0x69#8, 0x28#8, 0x38#8, 0xa0#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def add_pair_to_block_blk_3 : FnMachBlock :=
  { startOff := 56,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 10#5) (.gpr 0#5) 128#12 false },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 9#5) 3#12 false },
      { inst := .moveWide .W32 .MOVZ (.gpr 11#5) 0x1#16 0 },
      { inst := .str .B8 (.gpr 11#5) (.RegOffset (.gpr 10#5) (.gpr 8#5) .UXTX 0) }
    ],
    term := some { inst := .bCond .EQ 0x34#64 } }

private def add_pair_to_block_blkBytes_4 : List (BitVec 8) :=
  [0x3f#8, 0x09#8, 0x00#8, 0x71#8, 0xe0#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def add_pair_to_block_blk_4 : FnMachBlock :=
  { startOff := 76,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 9#5) 2#12 false }
    ],
    term := some { inst := .bCond .EQ 0x1c#64 } }

private def add_pair_to_block_blkBytes_5 : List (BitVec 8) :=
  [0x3f#8, 0x05#8, 0x00#8, 0x71#8, 0xe1#8, 0x02#8, 0x00#8, 0x54#8]

@[expose] def add_pair_to_block_blk_5 : FnMachBlock :=
  { startOff := 84,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 9#5) 1#12 false }
    ],
    term := some { inst := .bCond .NE 0x5c#64 } }

private def add_pair_to_block_blkBytes_6 : List (BitVec 8) :=
  [0x09#8, 0x20#8, 0x40#8, 0xf9#8, 0x0a#8, 0x6c#8, 0x80#8, 0xb9#8, 0x28#8, 0x69#8, 0x2a#8, 0x38#8, 0x30#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def add_pair_to_block_blk_6 : FnMachBlock :=
  { startOff := 92,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 0#5) 0x40#64) },
      { inst := .ldr .W64 .W32 true (.gpr 10#5) (.Offset (.gpr 0#5) 0x6c#64) },
      { inst := .str .B8 (.gpr 8#5) (.RegOffset (.gpr 9#5) (.gpr 10#5) .UXTX 0) }
    ],
    term := some { inst := .b 0xc0#64 } }

private def add_pair_to_block_blkBytes_7 : List (BitVec 8) :=
  [0x09#8, 0x20#8, 0x40#8, 0xf9#8, 0x0a#8, 0x6c#8, 0x80#8, 0xb9#8, 0x28#8, 0x69#8, 0x2a#8, 0x38#8, 0x09#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def add_pair_to_block_blk_7 : FnMachBlock :=
  { startOff := 108,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 0#5) 0x40#64) },
      { inst := .ldr .W64 .W32 true (.gpr 10#5) (.Offset (.gpr 0#5) 0x6c#64) },
      { inst := .str .B8 (.gpr 8#5) (.RegOffset (.gpr 9#5) (.gpr 10#5) .UXTX 0) }
    ],
    term := some { inst := .b 0x24#64 } }

private def add_pair_to_block_blkBytes_8 : List (BitVec 8) :=
  [0x09#8, 0x20#8, 0x40#8, 0xf9#8, 0x0a#8, 0x6c#8, 0x80#8, 0xb9#8, 0x28#8, 0x69#8, 0x2a#8, 0x38#8, 0x09#8, 0x6c#8, 0x80#8, 0xb9#8, 0x0a#8, 0x20#8, 0x40#8, 0xf9#8, 0x29#8, 0x05#8, 0x00#8, 0x91#8, 0x09#8, 0x6c#8, 0x00#8, 0xb9#8, 0x48#8, 0x69#8, 0x29#8, 0x38#8]

@[expose] def add_pair_to_block_blk_8 : FnMachBlock :=
  { startOff := 124,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 0#5) 0x40#64) },
      { inst := .ldr .W64 .W32 true (.gpr 10#5) (.Offset (.gpr 0#5) 0x6c#64) },
      { inst := .str .B8 (.gpr 8#5) (.RegOffset (.gpr 9#5) (.gpr 10#5) .UXTX 0) },
      { inst := .ldr .W64 .W32 true (.gpr 9#5) (.Offset (.gpr 0#5) 0x6c#64) },
      { inst := .ldr .W64 .X64 false (.gpr 10#5) (.Offset (.gpr 0#5) 0x40#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 9#5) (.gpr 9#5) 1#12 false },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 0#5) 0x6c#64) },
      { inst := .str .B8 (.gpr 8#5) (.RegOffset (.gpr 10#5) (.gpr 9#5) .UXTX 0) }
    ],
    term := none }

private def add_pair_to_block_blkBytes_9 : List (BitVec 8) :=
  [0x09#8, 0x6c#8, 0x80#8, 0xb9#8, 0x0a#8, 0x20#8, 0x40#8, 0xf9#8, 0x29#8, 0x05#8, 0x00#8, 0x91#8, 0x09#8, 0x6c#8, 0x00#8, 0xb9#8, 0x48#8, 0x69#8, 0x29#8, 0x38#8, 0x1e#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def add_pair_to_block_blk_9 : FnMachBlock :=
  { startOff := 156,
    insts := [
      { inst := .ldr .W64 .W32 true (.gpr 9#5) (.Offset (.gpr 0#5) 0x6c#64) },
      { inst := .ldr .W64 .X64 false (.gpr 10#5) (.Offset (.gpr 0#5) 0x40#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 9#5) (.gpr 9#5) 1#12 false },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 0#5) 0x6c#64) },
      { inst := .str .B8 (.gpr 8#5) (.RegOffset (.gpr 10#5) (.gpr 9#5) .UXTX 0) }
    ],
    term := some { inst := .b 0x78#64 } }

private def add_pair_to_block_blkBytes_10 : List (BitVec 8) :=
  [0x29#8, 0x7d#8, 0x40#8, 0x93#8, 0x49#8, 0x01#8, 0x09#8, 0x8b#8, 0x2a#8, 0x00#8, 0x80#8, 0x52#8, 0x2a#8, 0xc1#8, 0x1f#8, 0x38#8, 0x09#8, 0x20#8, 0x40#8, 0xf9#8, 0x0a#8, 0x6c#8, 0x80#8, 0xb9#8, 0x28#8, 0x69#8, 0x2a#8, 0x38#8, 0x09#8, 0x6c#8, 0x80#8, 0xb9#8, 0x0a#8, 0x20#8, 0x40#8, 0xf9#8, 0x29#8, 0x05#8, 0x00#8, 0x91#8, 0x09#8, 0x6c#8, 0x00#8, 0xb9#8, 0x48#8, 0x69#8, 0x29#8, 0x38#8, 0x09#8, 0x6c#8, 0x80#8, 0xb9#8, 0x0a#8, 0x20#8, 0x40#8, 0xf9#8, 0x29#8, 0x05#8, 0x00#8, 0x91#8, 0x09#8, 0x6c#8, 0x00#8, 0xb9#8, 0x48#8, 0x69#8, 0x29#8, 0x38#8, 0x09#8, 0x6c#8, 0x80#8, 0xb9#8, 0x0a#8, 0x20#8, 0x40#8, 0xf9#8, 0x29#8, 0x05#8, 0x00#8, 0x91#8, 0x09#8, 0x6c#8, 0x00#8, 0xb9#8, 0x48#8, 0x69#8, 0x29#8, 0x38#8, 0x08#8, 0x6c#8, 0x80#8, 0xb9#8, 0x09#8, 0x80#8, 0x41#8, 0x39#8, 0x0a#8, 0x20#8, 0x40#8, 0xf9#8, 0x08#8, 0x05#8, 0x00#8, 0x91#8, 0x29#8, 0x11#8, 0x00#8, 0x51#8, 0x08#8, 0x6c#8, 0x00#8, 0xb9#8, 0x49#8, 0x69#8, 0x28#8, 0x38#8]

@[expose] def add_pair_to_block_blk_10 : FnMachBlock :=
  { startOff := 180,
    insts := [
      { inst := .bitfield .W64 .SBFM (.gpr 9#5) (.gpr 9#5) 0 31 },
      { inst := .addSubShift .W64 .ADD (.gpr 9#5) (.gpr 10#5) (.gpr 9#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 10#5) 0x1#16 0 },
      { inst := .str .B8 (.gpr 10#5) (.UnscaledOffset (.gpr 9#5) 0xfffffffffffffffc#64) },
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 0#5) 0x40#64) },
      { inst := .ldr .W64 .W32 true (.gpr 10#5) (.Offset (.gpr 0#5) 0x6c#64) },
      { inst := .str .B8 (.gpr 8#5) (.RegOffset (.gpr 9#5) (.gpr 10#5) .UXTX 0) },
      { inst := .ldr .W64 .W32 true (.gpr 9#5) (.Offset (.gpr 0#5) 0x6c#64) },
      { inst := .ldr .W64 .X64 false (.gpr 10#5) (.Offset (.gpr 0#5) 0x40#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 9#5) (.gpr 9#5) 1#12 false },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 0#5) 0x6c#64) },
      { inst := .str .B8 (.gpr 8#5) (.RegOffset (.gpr 10#5) (.gpr 9#5) .UXTX 0) },
      { inst := .ldr .W64 .W32 true (.gpr 9#5) (.Offset (.gpr 0#5) 0x6c#64) },
      { inst := .ldr .W64 .X64 false (.gpr 10#5) (.Offset (.gpr 0#5) 0x40#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 9#5) (.gpr 9#5) 1#12 false },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 0#5) 0x6c#64) },
      { inst := .str .B8 (.gpr 8#5) (.RegOffset (.gpr 10#5) (.gpr 9#5) .UXTX 0) },
      { inst := .ldr .W64 .W32 true (.gpr 9#5) (.Offset (.gpr 0#5) 0x6c#64) },
      { inst := .ldr .W64 .X64 false (.gpr 10#5) (.Offset (.gpr 0#5) 0x40#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 9#5) (.gpr 9#5) 1#12 false },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 0#5) 0x6c#64) },
      { inst := .str .B8 (.gpr 8#5) (.RegOffset (.gpr 10#5) (.gpr 9#5) .UXTX 0) },
      { inst := .ldr .W64 .W32 true (.gpr 8#5) (.Offset (.gpr 0#5) 0x6c#64) },
      { inst := .ldr .W32 .B8 false (.gpr 9#5) (.Offset (.gpr 0#5) 0x60#64) },
      { inst := .ldr .W64 .X64 false (.gpr 10#5) (.Offset (.gpr 0#5) 0x40#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.gpr 8#5) 1#12 false },
      { inst := .addSubImm .W32 .SUB (.gpr 9#5) (.gpr 9#5) 4#12 false },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 0#5) 0x6c#64) },
      { inst := .str .B8 (.gpr 9#5) (.RegOffset (.gpr 10#5) (.gpr 8#5) .UXTX 0) }
    ],
    term := none }

private def add_pair_to_block_blkBytes_11 : List (BitVec 8) :=
  [0x08#8, 0x6c#8, 0x40#8, 0xb9#8, 0x08#8, 0x05#8, 0x00#8, 0x11#8, 0x08#8, 0x6c#8, 0x00#8, 0xb9#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def add_pair_to_block_blk_11 : FnMachBlock :=
  { startOff := 296,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x6c#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 8#5) 1#12 false },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 0#5) 0x6c#64) }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

@[expose] def add_pair_to_blockMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [(.sym "BZ2_crc32Table" false, 0, 0)],
    blocks := [add_pair_to_block_blk_0, add_pair_to_block_blk_1, add_pair_to_block_blk_2, add_pair_to_block_blk_3, add_pair_to_block_blk_4, add_pair_to_block_blk_5, add_pair_to_block_blk_6, add_pair_to_block_blk_7, add_pair_to_block_blk_8, add_pair_to_block_blk_9, add_pair_to_block_blk_10, add_pair_to_block_blk_11] }

@[expose] def add_pair_to_blockHints : FnHints :=
  { layout := {
      frameSize := 0,
      maxCalleeStack := 0,
      regions := [] },
    blockIns := [
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 8#5, .i64), (.gpr 9#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 10#5, .i64), (.gpr 11#5, .i64), (.gpr 13#5, .i64), (.gpr 12#5, .i64), (.gpr 0#5, .i64), (.gpr 9#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 9#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 9#5, .i64), (.gpr 0#5, .i64), (.gpr 8#5, .i64), (.gpr 10#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 9#5, .i64), (.gpr 10#5, .i64), (.gpr 0#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 9#5, .i64), (.gpr 10#5, .i64), (.gpr 0#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false }
    ],
    retRegs := [] }

-- Block 0 (%0=x0)
@[expose] def add_pair_to_block_ir_0 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const64 0x5c#64) [],  -- %1
      .pure .add64 [1, 0],  -- %2
      .load .X64 false true 0,  -- %3
      .pure .trunc64to32 [0],  -- %4
      .pure (.lsr64Imm 32) [1],  -- %5
      .pure .trunc64to32 [0],  -- %6
      .pure (.const32 0x1#32) [],  -- %7
      .pure .sub32 [1, 0],  -- %8
      .pure .subFlags32 [2, 1],  -- %9
      .pure .zext32to64 [3],  -- %10
      .pure .zext32to64 [6],  -- %11
      .pure .zext32to64 [7],  -- %12
      .pure .zext32to64 [6]  -- %13
    ],
    term := .condBr (.flags .LT 4) 3 [13, 3, 2] 1 [13, 1, 0] }

-- Block 1 (%0=x0, %1=x8, %2=x9)
@[expose] def add_pair_to_block_ir_1 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0x288#64) [],  -- %3
      .pure .add64 [3, 0],  -- %4
      .load .W32 false false 0,  -- %5
      .pure .trunc64to32 [4],  -- %6
      .pure (.const32 0xff#32) [],  -- %7
      .pure .and32 [1, 0],  -- %8
      .pure (.symAddr 0 0) [],  -- %9
      .pure (.const32 0x0#32) [],  -- %10
      .pure .trunc64to32 [8],  -- %11
      .pure .or32 [1, 0],  -- %12
      .pure .zext32to64 [4],  -- %13
      .pure .zext32to64 [8],  -- %14
      .pure .zext32to64 [2]  -- %15
    ],
    term := .jump 2 [2, 1, 0, 6, 15, 13, 14] }

-- Block 2 (%0=x10, %1=x11, %2=x13, %3=x12, %4=x0, %5=x9, %6=x8)
@[expose] def add_pair_to_block_ir_2 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [6],  -- %7
      .pure .trunc64to32 [6],  -- %8
      .pure (.lsr32Imm 24) [0],  -- %9
      .pure .xor32 [2, 0],  -- %10
      .pure .trunc64to32 [8],  -- %11
      .pure (.const32 0x1#32) [],  -- %12
      .pure .sub32 [1, 0],  -- %13
      .pure .subFlags32 [2, 1],  -- %14
      .pure .zext32to64 [4],  -- %15
      .pure (.shl64Imm 2) [0],  -- %16
      .pure .add64 [13, 0],  -- %17
      .load .W32 false false 0,  -- %18
      .pure .trunc64to32 [17],  -- %19
      .pure (.shl32Imm 8) [0],  -- %20
      .pure .xor32 [2, 0],  -- %21
      .pure (.const64 0x288#64) [],  -- %22
      .pure .add64 [18, 0],  -- %23
      .store .W32 0 2,  -- effect
      .pure .zext32to64 [2],  -- %24
      .pure .zext32to64 [11]  -- %25
    ],
    term := .condBr (.flags .NE 11) 2 [25, 1, 0, 22, 21, 20, 19] 3 [21, 20, 19] }

-- Block 3 (%0=x0, %1=x9, %2=x8)
@[expose] def add_pair_to_block_ir_3 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0x80#64) [],  -- %3
      .pure .add64 [3, 0],  -- %4
      .pure .trunc64to32 [3],  -- %5
      .pure (.const32 0x3#32) [],  -- %6
      .pure .sub32 [1, 0],  -- %7
      .pure .subFlags32 [2, 1],  -- %8
      .pure (.const32 0x1#32) [],  -- %9
      .pure .add64 [5, 7],  -- %10
      .store .B8 0 1  -- effect
    ],
    term := .condBr (.flags .EQ 2) 8 [10, 8] 4 [9, 10, 8, 6] }

-- Block 4 (%0=x9, %1=x0, %2=x8, %3=x10)
@[expose] def add_pair_to_block_ir_4 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [3],  -- %4
      .pure (.const32 0x2#32) [],  -- %5
      .pure .sub32 [1, 0],  -- %6
      .pure .subFlags32 [2, 1]  -- %7
    ],
    term := .condBr (.flags .EQ 0) 7 [6, 5] 5 [7, 4, 6, 5] }

-- Block 5 (%0=x9, %1=x10, %2=x0, %3=x8)
@[expose] def add_pair_to_block_ir_5 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [3],  -- %4
      .pure (.const32 0x1#32) [],  -- %5
      .pure .sub32 [1, 0],  -- %6
      .pure .subFlags32 [2, 1]  -- %7
    ],
    term := .condBr (.flags .NE 0) 10 [7, 6, 5, 4] 6 [5, 4] }

-- Block 6 (%0=x0, %1=x8)
@[expose] def add_pair_to_block_ir_6 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x40#64) [],  -- %2
      .pure .add64 [2, 0],  -- %3
      .load .X64 false true 0,  -- %4
      .pure (.const64 0x6c#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .load .W32 true true 0,  -- %7
      .pure .add64 [3, 0],  -- %8
      .pure .trunc64to32 [7],  -- %9
      .store .B8 1 0  -- effect
    ],
    term := .jump 11 [9] }

-- Block 7 (%0=x0, %1=x8)
@[expose] def add_pair_to_block_ir_7 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x40#64) [],  -- %2
      .pure .add64 [2, 0],  -- %3
      .load .X64 false true 0,  -- %4
      .pure (.const64 0x6c#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .load .W32 true true 0,  -- %7
      .pure .add64 [3, 0],  -- %8
      .pure .trunc64to32 [7],  -- %9
      .store .B8 1 0  -- effect
    ],
    term := .jump 9 [9, 8] }

-- Block 8 (%0=x0, %1=x8)
@[expose] def add_pair_to_block_ir_8 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x40#64) [],  -- %2
      .pure .add64 [2, 0],  -- %3
      .load .X64 false true 0,  -- %4
      .pure (.const64 0x6c#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .load .W32 true true 0,  -- %7
      .pure .add64 [3, 0],  -- %8
      .pure .trunc64to32 [7],  -- %9
      .store .B8 1 0,  -- effect
      .pure (.const64 0x6c#64) [],  -- %10
      .pure .add64 [10, 0],  -- %11
      .load .W32 true true 0,  -- %12
      .pure (.const64 0x40#64) [],  -- %13
      .pure .add64 [13, 0],  -- %14
      .load .X64 false true 0,  -- %15
      .pure (.const64 0x1#64) [],  -- %16
      .pure .add64 [4, 0],  -- %17
      .pure (.const64 0x6c#64) [],  -- %18
      .pure .add64 [18, 0],  -- %19
      .pure .trunc64to32 [2],  -- %20
      .store .W32 1 0,  -- effect
      .pure .add64 [5, 3],  -- %21
      .pure .trunc64to32 [20],  -- %22
      .store .B8 1 0  -- effect
    ],
    term := .jump 9 [22, 21] }

-- Block 9 (%0=x0, %1=x8)
@[expose] def add_pair_to_block_ir_9 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x6c#64) [],  -- %2
      .pure .add64 [2, 0],  -- %3
      .load .W32 true true 0,  -- %4
      .pure (.const64 0x40#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .load .X64 false true 0,  -- %7
      .pure (.const64 0x1#64) [],  -- %8
      .pure .add64 [4, 0],  -- %9
      .pure (.const64 0x6c#64) [],  -- %10
      .pure .add64 [10, 0],  -- %11
      .pure .trunc64to32 [2],  -- %12
      .store .W32 1 0,  -- effect
      .pure .add64 [5, 3],  -- %13
      .pure .trunc64to32 [12],  -- %14
      .store .B8 1 0  -- effect
    ],
    term := .jump 11 [14] }

-- Block 10 (%0=x9, %1=x10, %2=x0, %3=x8)
@[expose] def add_pair_to_block_ir_10 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.sbfm64 0 31) [3],  -- %4
      .pure .add64 [3, 0],  -- %5
      .pure (.const32 0x1#32) [],  -- %6
      .pure (.const64 0xfffffffffffffffc#64) [],  -- %7
      .pure .add64 [2, 0],  -- %8
      .store .B8 0 2,  -- effect
      .pure (.const64 0x40#64) [],  -- %9
      .pure .add64 [7, 0],  -- %10
      .load .X64 false true 0,  -- %11
      .pure (.const64 0x6c#64) [],  -- %12
      .pure .add64 [10, 0],  -- %13
      .load .W32 true true 0,  -- %14
      .pure .add64 [3, 0],  -- %15
      .pure .trunc64to32 [12],  -- %16
      .store .B8 1 0,  -- effect
      .pure (.const64 0x6c#64) [],  -- %17
      .pure .add64 [15, 0],  -- %18
      .load .W32 true true 0,  -- %19
      .pure (.const64 0x40#64) [],  -- %20
      .pure .add64 [18, 0],  -- %21
      .load .X64 false true 0,  -- %22
      .pure (.const64 0x1#64) [],  -- %23
      .pure .add64 [4, 0],  -- %24
      .pure (.const64 0x6c#64) [],  -- %25
      .pure .add64 [23, 0],  -- %26
      .pure .trunc64to32 [2],  -- %27
      .store .W32 1 0,  -- effect
      .pure .add64 [5, 3],  -- %28
      .pure .trunc64to32 [25],  -- %29
      .store .B8 1 0,  -- effect
      .pure (.const64 0x6c#64) [],  -- %30
      .pure .add64 [28, 0],  -- %31
      .load .W32 true true 0,  -- %32
      .pure (.const64 0x40#64) [],  -- %33
      .pure .add64 [31, 0],  -- %34
      .load .X64 false true 0,  -- %35
      .pure (.const64 0x1#64) [],  -- %36
      .pure .add64 [4, 0],  -- %37
      .pure (.const64 0x6c#64) [],  -- %38
      .pure .add64 [36, 0],  -- %39
      .pure .trunc64to32 [2],  -- %40
      .store .W32 1 0,  -- effect
      .pure .add64 [5, 3],  -- %41
      .pure .trunc64to32 [38],  -- %42
      .store .B8 1 0,  -- effect
      .pure (.const64 0x6c#64) [],  -- %43
      .pure .add64 [41, 0],  -- %44
      .load .W32 true true 0,  -- %45
      .pure (.const64 0x40#64) [],  -- %46
      .pure .add64 [44, 0],  -- %47
      .load .X64 false true 0,  -- %48
      .pure (.const64 0x1#64) [],  -- %49
      .pure .add64 [4, 0],  -- %50
      .pure (.const64 0x6c#64) [],  -- %51
      .pure .add64 [49, 0],  -- %52
      .pure .trunc64to32 [2],  -- %53
      .store .W32 1 0,  -- effect
      .pure .add64 [5, 3],  -- %54
      .pure .trunc64to32 [51],  -- %55
      .store .B8 1 0,  -- effect
      .pure (.const64 0x6c#64) [],  -- %56
      .pure .add64 [54, 0],  -- %57
      .load .W32 true true 0,  -- %58
      .pure (.const64 0x60#64) [],  -- %59
      .pure .add64 [57, 0],  -- %60
      .load .B8 false false 0,  -- %61
      .pure (.const64 0x40#64) [],  -- %62
      .pure .add64 [60, 0],  -- %63
      .load .X64 false true 0,  -- %64
      .pure (.const64 0x1#64) [],  -- %65
      .pure .add64 [7, 0],  -- %66
      .pure (.const32 0x4#32) [],  -- %67
      .pure .sub32 [6, 0],  -- %68
      .pure (.const64 0x6c#64) [],  -- %69
      .pure .add64 [67, 0],  -- %70
      .pure .trunc64to32 [4],  -- %71
      .store .W32 1 0,  -- effect
      .pure .add64 [7, 5],  -- %72
      .store .B8 0 4  -- effect
    ],
    term := .jump 11 [70] }

-- Block 11 (%0=x0)
@[expose] def add_pair_to_block_ir_11 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const64 0x6c#64) [],  -- %1
      .pure .add64 [1, 0],  -- %2
      .load .W32 false false 0,  -- %3
      .pure (.const32 0x1#32) [],  -- %4
      .pure .add32 [1, 0],  -- %5
      .pure (.const64 0x6c#64) [],  -- %6
      .pure .add64 [6, 0],  -- %7
      .store .W32 0 2  -- effect
    ],
    term := .ret [] }

@[expose] def add_pair_to_blockIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64],
    retTys := [],
    allocas := [],
    blocks := [add_pair_to_block_ir_0, add_pair_to_block_ir_1, add_pair_to_block_ir_2, add_pair_to_block_ir_3, add_pair_to_block_ir_4, add_pair_to_block_ir_5, add_pair_to_block_ir_6, add_pair_to_block_ir_7, add_pair_to_block_ir_8, add_pair_to_block_ir_9, add_pair_to_block_ir_10, add_pair_to_block_ir_11] }

private def add_pair_to_blockBlockOffs : List Nat := [0, 12, 32, 56, 76, 84, 92, 108, 124, 156, 180, 296]

private def add_pair_to_blockChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  [([], add_pair_to_block_blkBytes_0), ([], add_pair_to_block_blkBytes_1), ([], add_pair_to_block_blkBytes_2), ([], add_pair_to_block_blkBytes_3), ([], add_pair_to_block_blkBytes_4), ([], add_pair_to_block_blkBytes_5), ([], add_pair_to_block_blkBytes_6), ([], add_pair_to_block_blkBytes_7), ([], add_pair_to_block_blkBytes_8), ([], add_pair_to_block_blkBytes_9), ([], add_pair_to_block_blkBytes_10), ([], add_pair_to_block_blkBytes_11)]

private def add_pair_to_blockTail : List (BitVec 8) := []

private theorem add_pair_to_block_meta_ok :
    checkFnCertMeta add_pair_to_blockAtom add_pair_to_blockMachCFG add_pair_to_blockHints add_pair_to_blockIR add_pair_to_blockChunks add_pair_to_blockTail add_pair_to_blockBlockOffs = true := by
  decide +kernel

private theorem add_pair_to_block_blk0_mach :
    checkFnMachBlockBytes add_pair_to_blockAtom.relocs add_pair_to_block_blkBytes_0 add_pair_to_block_blk_0 = true := by
  decide +kernel
private theorem add_pair_to_block_blk0_lift :
    (liftFnBlockFast add_pair_to_blockBlockOffs add_pair_to_blockHints 0 add_pair_to_block_blk_0 == some add_pair_to_block_ir_0) = true := by
  decide +kernel
private theorem add_pair_to_block_blk1_mach :
    checkFnMachBlockBytes add_pair_to_blockAtom.relocs add_pair_to_block_blkBytes_1 add_pair_to_block_blk_1 = true := by
  decide +kernel
private theorem add_pair_to_block_blk1_lift :
    (liftFnBlockFast add_pair_to_blockBlockOffs add_pair_to_blockHints 1 add_pair_to_block_blk_1 == some add_pair_to_block_ir_1) = true := by
  decide +kernel
private theorem add_pair_to_block_blk2_mach :
    checkFnMachBlockBytes add_pair_to_blockAtom.relocs add_pair_to_block_blkBytes_2 add_pair_to_block_blk_2 = true := by
  decide +kernel
private theorem add_pair_to_block_blk2_lift :
    (liftFnBlockFast add_pair_to_blockBlockOffs add_pair_to_blockHints 2 add_pair_to_block_blk_2 == some add_pair_to_block_ir_2) = true := by
  decide +kernel
private theorem add_pair_to_block_blk3_mach :
    checkFnMachBlockBytes add_pair_to_blockAtom.relocs add_pair_to_block_blkBytes_3 add_pair_to_block_blk_3 = true := by
  decide +kernel
private theorem add_pair_to_block_blk3_lift :
    (liftFnBlockFast add_pair_to_blockBlockOffs add_pair_to_blockHints 3 add_pair_to_block_blk_3 == some add_pair_to_block_ir_3) = true := by
  decide +kernel
private theorem add_pair_to_block_blk4_mach :
    checkFnMachBlockBytes add_pair_to_blockAtom.relocs add_pair_to_block_blkBytes_4 add_pair_to_block_blk_4 = true := by
  decide +kernel
private theorem add_pair_to_block_blk4_lift :
    (liftFnBlockFast add_pair_to_blockBlockOffs add_pair_to_blockHints 4 add_pair_to_block_blk_4 == some add_pair_to_block_ir_4) = true := by
  decide +kernel
private theorem add_pair_to_block_blk5_mach :
    checkFnMachBlockBytes add_pair_to_blockAtom.relocs add_pair_to_block_blkBytes_5 add_pair_to_block_blk_5 = true := by
  decide +kernel
private theorem add_pair_to_block_blk5_lift :
    (liftFnBlockFast add_pair_to_blockBlockOffs add_pair_to_blockHints 5 add_pair_to_block_blk_5 == some add_pair_to_block_ir_5) = true := by
  decide +kernel
private theorem add_pair_to_block_blk6_mach :
    checkFnMachBlockBytes add_pair_to_blockAtom.relocs add_pair_to_block_blkBytes_6 add_pair_to_block_blk_6 = true := by
  decide +kernel
private theorem add_pair_to_block_blk6_lift :
    (liftFnBlockFast add_pair_to_blockBlockOffs add_pair_to_blockHints 6 add_pair_to_block_blk_6 == some add_pair_to_block_ir_6) = true := by
  decide +kernel
private theorem add_pair_to_block_blk7_mach :
    checkFnMachBlockBytes add_pair_to_blockAtom.relocs add_pair_to_block_blkBytes_7 add_pair_to_block_blk_7 = true := by
  decide +kernel
private theorem add_pair_to_block_blk7_lift :
    (liftFnBlockFast add_pair_to_blockBlockOffs add_pair_to_blockHints 7 add_pair_to_block_blk_7 == some add_pair_to_block_ir_7) = true := by
  decide +kernel
private theorem add_pair_to_block_blk8_mach :
    checkFnMachBlockBytes add_pair_to_blockAtom.relocs add_pair_to_block_blkBytes_8 add_pair_to_block_blk_8 = true := by
  decide +kernel
private theorem add_pair_to_block_blk8_lift :
    (liftFnBlockFast add_pair_to_blockBlockOffs add_pair_to_blockHints 8 add_pair_to_block_blk_8 == some add_pair_to_block_ir_8) = true := by
  decide +kernel
private theorem add_pair_to_block_blk9_mach :
    checkFnMachBlockBytes add_pair_to_blockAtom.relocs add_pair_to_block_blkBytes_9 add_pair_to_block_blk_9 = true := by
  decide +kernel
private theorem add_pair_to_block_blk9_lift :
    (liftFnBlockFast add_pair_to_blockBlockOffs add_pair_to_blockHints 9 add_pair_to_block_blk_9 == some add_pair_to_block_ir_9) = true := by
  decide +kernel
private theorem add_pair_to_block_blk10_mach :
    checkFnMachBlockBytes add_pair_to_blockAtom.relocs add_pair_to_block_blkBytes_10 add_pair_to_block_blk_10 = true := by
  decide +kernel
private theorem add_pair_to_block_blk10_lift :
    (liftFnBlockFast add_pair_to_blockBlockOffs add_pair_to_blockHints 10 add_pair_to_block_blk_10 == some add_pair_to_block_ir_10) = true := by
  decide +kernel
private theorem add_pair_to_block_blk11_mach :
    checkFnMachBlockBytes add_pair_to_blockAtom.relocs add_pair_to_block_blkBytes_11 add_pair_to_block_blk_11 = true := by
  decide +kernel
private theorem add_pair_to_block_blk11_lift :
    (liftFnBlockFast add_pair_to_blockBlockOffs add_pair_to_blockHints 11 add_pair_to_block_blk_11 == some add_pair_to_block_ir_11) = true := by
  decide +kernel

theorem add_pair_to_block_decompiled :
    checkFnDecompiled add_pair_to_blockAtom add_pair_to_blockMachCFG add_pair_to_blockHints add_pair_to_blockIR = true :=
  checkFnDecompiled_of_perBlock add_pair_to_blockChunks add_pair_to_blockTail add_pair_to_blockBlockOffs add_pair_to_block_meta_ok
    (.cons add_pair_to_block_blk0_mach (.cons add_pair_to_block_blk1_mach (.cons add_pair_to_block_blk2_mach (.cons add_pair_to_block_blk3_mach (.cons add_pair_to_block_blk4_mach (.cons add_pair_to_block_blk5_mach (.cons add_pair_to_block_blk6_mach (.cons add_pair_to_block_blk7_mach (.cons add_pair_to_block_blk8_mach (.cons add_pair_to_block_blk9_mach (.cons add_pair_to_block_blk10_mach (.cons add_pair_to_block_blk11_mach .nil))))))))))))
    (.cons add_pair_to_block_blk0_lift (.cons add_pair_to_block_blk1_lift (.cons add_pair_to_block_blk2_lift (.cons add_pair_to_block_blk3_lift (.cons add_pair_to_block_blk4_lift (.cons add_pair_to_block_blk5_lift (.cons add_pair_to_block_blk6_lift (.cons add_pair_to_block_blk7_lift (.cons add_pair_to_block_blk8_lift (.cons add_pair_to_block_blk9_lift (.cons add_pair_to_block_blk10_lift (.cons add_pair_to_block_blk11_lift .nil))))))))))))

theorem add_pair_to_block_all64 : add_pair_to_blockHints.allBlockIn64 = true := by
  decide +kernel

theorem add_pair_to_block_relocs_eq : add_pair_to_blockAtom.relocs = [{ offset := 0x14, kind := .adrpHi21, target := .sym "BZ2_crc32Table" false, addend := 0 }, { offset := 0x18, kind := .addLo12, target := .sym "BZ2_crc32Table" false, addend := 0 }] := rfl

end Bzip2ProofLib.Decomp.add_pair_to_block
