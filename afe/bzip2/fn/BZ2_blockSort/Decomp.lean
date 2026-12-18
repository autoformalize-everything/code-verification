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
# Decompiled `LowIR` + Translation Certificate for `blockSort` (`.text.BZ2_blockSort`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Bzip2ProofLib.Decomp.BZ2_blockSort

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift Bzip2ProofLib.Atoms.Blocksort

-- SymId 0: BZ2_bz__AssertH__fail (1 args -> 0 rets)
-- SymId 1: atom:fallbackSortAtomId (5 args -> 0 rets)
-- SymId 2: atom:mainSortAtomId (7 args -> 0 rets)
-- SymId 3: fprintf (8 args -> 0 rets)
-- SymId 4: fwrite (4 args -> 1 rets)
-- SymId 5: stderr (0 args -> 0 rets)
-- SymId 6: atom:str1_1_off0AtomId (0 args -> 0 rets)
-- SymId 7: atom:str1_1_off26AtomId (0 args -> 0 rets)

private def blockSort_blkBytes_0 : List (BitVec 8) :=
  [0xfd#8, 0x7b#8, 0xbb#8, 0xa9#8, 0xf6#8, 0x57#8, 0x03#8, 0xa9#8, 0x15#8, 0x6c#8, 0x40#8, 0xb9#8, 0x08#8, 0xe2#8, 0x84#8, 0x52#8, 0xf8#8, 0x5f#8, 0x02#8, 0xa9#8, 0x16#8, 0x14#8, 0x40#8, 0xf9#8, 0x17#8, 0x90#8, 0x42#8, 0xb9#8, 0xf4#8, 0x4f#8, 0x04#8, 0xa9#8, 0xf3#8, 0x03#8, 0x00#8, 0xaa#8, 0xbf#8, 0x02#8, 0x08#8, 0x6b#8, 0x14#8, 0x1c#8, 0x40#8, 0xf9#8, 0xf9#8, 0x0b#8, 0x00#8, 0xf9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0xeb#8, 0x03#8, 0x00#8, 0x54#8]

@[expose] def blockSort_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex (.sp) 0xffffffffffffffb0#64) },
      { inst := .stp .W64 (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0x30#64) },
      { inst := .ldr .W32 .W32 false (.gpr 21#5) (.Offset (.gpr 0#5) 0x6c#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x2710#16 0 },
      { inst := .stp .W64 (.gpr 24#5) (.gpr 23#5) (.Offset (.sp) 0x20#64) },
      { inst := .ldr .W64 .X64 false (.gpr 22#5) (.Offset (.gpr 0#5) 0x28#64) },
      { inst := .ldr .W32 .W32 false (.gpr 23#5) (.Offset (.gpr 0#5) 0x290#64) },
      { inst := .stp .W64 (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x40#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 19#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 21#5) (.gpr 8#5) .LSL 0 },
      { inst := .ldr .W64 .X64 false (.gpr 20#5) (.Offset (.gpr 0#5) 0x38#64) },
      { inst := .str .X64 (.gpr 25#5) (.Offset (.sp) 0x10#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 29#5) (.sp) 0#12 false }
    ],
    term := some { inst := .bCond .LT 0x7c#64 } }

private def blockSort_blkBytes_1 : List (BitVec 8) :=
  [0x68#8, 0x5a#8, 0x40#8, 0xb9#8, 0x89#8, 0x0c#8, 0x80#8, 0x52#8, 0x61#8, 0x22#8, 0x40#8, 0xf9#8, 0xa6#8, 0x73#8, 0x00#8, 0x91#8, 0xe0#8, 0x03#8, 0x14#8, 0xaa#8, 0xe3#8, 0x03#8, 0x16#8, 0xaa#8, 0x1f#8, 0x05#8, 0x00#8, 0x71#8, 0xe4#8, 0x03#8, 0x15#8, 0x2a#8, 0xe5#8, 0x03#8, 0x17#8, 0x2a#8, 0x08#8, 0xc5#8, 0x9f#8, 0x1a#8, 0x1f#8, 0x91#8, 0x01#8, 0x71#8, 0x08#8, 0xb1#8, 0x89#8, 0x1a#8, 0x69#8, 0x15#8, 0x80#8, 0x52#8, 0x08#8, 0x05#8, 0x00#8, 0x51#8, 0x08#8, 0x1d#8, 0x00#8, 0x12#8, 0x08#8, 0x7d#8, 0x09#8, 0x1b#8, 0x08#8, 0x7d#8, 0x09#8, 0x53#8, 0xb8#8, 0x7e#8, 0x08#8, 0x1b#8, 0xa8#8, 0x02#8, 0x00#8, 0x12#8, 0xa8#8, 0x02#8, 0x08#8, 0x0b#8, 0x08#8, 0x89#8, 0x00#8, 0x11#8, 0x22#8, 0x00#8, 0x08#8, 0x8b#8, 0xb8#8, 0x1f#8, 0x00#8, 0xb9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xb9#8, 0x1f#8, 0x40#8, 0xb9#8, 0xff#8, 0x0e#8, 0x00#8, 0x71#8, 0x4a#8, 0x04#8, 0x00#8, 0x54#8]

@[expose] def blockSort_blk_1 : FnMachBlock :=
  { startOff := 56,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x58#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x64#16 0 },
      { inst := .ldr .W64 .X64 false (.gpr 1#5) (.Offset (.gpr 19#5) 0x40#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 6#5) (.gpr 29#5) 28#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 3#5) (.xzr) (.gpr 22#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 1#12 false },
      { inst := .logicalShift .W32 .ORR (.gpr 4#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 5#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .condSelect .W32 .CSINC (.gpr 8#5) (.gpr 8#5) (.xzr) .GT },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 100#12 false },
      { inst := .condSelect .W32 .CSEL (.gpr 8#5) (.gpr 8#5) (.gpr 9#5) .LT },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0xab#16 0 },
      { inst := .addSubImm .W32 .SUB (.gpr 8#5) (.gpr 8#5) 1#12 false },
      { inst := .logicalImm .W32 .AND (.gpr 8#5) (.gpr 8#5) 0xff000000ff#64 },
      { inst := .dataProc3 .W32 .MADD (.gpr 8#5) (.gpr 8#5) (.gpr 9#5) (.xzr) },
      { inst := .bitfield .W32 .UBFM (.gpr 8#5) (.gpr 8#5) 9 31 },
      { inst := .dataProc3 .W32 .MADD (.gpr 24#5) (.gpr 21#5) (.gpr 8#5) (.xzr) },
      { inst := .logicalImm .W32 .AND (.gpr 8#5) (.gpr 21#5) 0x100000001#64 },
      { inst := .addSubShift .W32 .ADD (.gpr 8#5) (.gpr 21#5) (.gpr 8#5) .LSL 0 },
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 8#5) 34#12 false },
      { inst := .addSubShift .W64 .ADD (.gpr 2#5) (.gpr 1#5) (.gpr 8#5) .LSL 0 },
      { inst := .str .W32 (.gpr 24#5) (.Offset (.gpr 29#5) 0x1c#64) },
      { inst := .bl 0x0#64, reloc := .call26 2 (.atom mainSortAtomId 0) 7 0 },
      { inst := .ldr .W32 .W32 false (.gpr 25#5) (.Offset (.gpr 29#5) 0x1c#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 23#5) 3#12 false }
    ],
    term := some { inst := .bCond .GE 0x88#64 } }

private def blockSort_blkBytes_2 : List (BitVec 8) :=
  [0x19#8, 0x01#8, 0xf8#8, 0x36#8]

@[expose] def blockSort_blk_2 : FnMachBlock :=
  { startOff := 164,
    insts := [
    ],
    term := some { inst := .tbz .W32 false (.gpr 25#5) 31 0x20#64 } }

private def blockSort_blkBytes_3 : List (BitVec 8) :=
  [0xff#8, 0x0a#8, 0x00#8, 0x71#8, 0x8a#8, 0x05#8, 0x00#8, 0x54#8]

@[expose] def blockSort_blk_3 : FnMachBlock :=
  { startOff := 168,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 23#5) 2#12 false }
    ],
    term := some { inst := .bCond .GE 0xb0#64 } }

private def blockSort_blkBytes_4 : List (BitVec 8) :=
  [0x60#8, 0x86#8, 0x41#8, 0xa9#8, 0xe2#8, 0x03#8, 0x16#8, 0xaa#8, 0xe3#8, 0x03#8, 0x15#8, 0x2a#8, 0xe4#8, 0x03#8, 0x17#8, 0x2a#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8]

@[expose] def blockSort_blk_4 : FnMachBlock :=
  { startOff := 176,
    insts := [
      { inst := .ldp .W64 false (.gpr 0#5) (.gpr 1#5) (.Offset (.gpr 19#5) 0x18#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 22#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 3#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 4#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 1 (.atom fallbackSortAtomId 0) 5 0 }
    ],
    term := none }

private def blockSort_blkBytes_5 : List (BitVec 8) :=
  [0x68#8, 0x6e#8, 0x40#8, 0xb9#8, 0x09#8, 0x00#8, 0x80#8, 0x12#8, 0x69#8, 0x32#8, 0x00#8, 0xb9#8, 0x1f#8, 0x05#8, 0x00#8, 0x71#8, 0xeb#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def blockSort_blk_5 : FnMachBlock :=
  { startOff := 196,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x6c#64) },
      { inst := .moveWide .W32 .MOVN (.gpr 9#5) 0x0#16 0 },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 19#5) 0x30#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 1#12 false }
    ],
    term := some { inst := .bCond .LT 0x1c#64 } }

private def blockSort_blkBytes_6 : List (BitVec 8) :=
  [0xe9#8, 0x03#8, 0x1f#8, 0xaa#8]

@[expose] def blockSort_blk_6 : FnMachBlock :=
  { startOff := 216,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 9#5) (.xzr) (.xzr) .LSL 0 }
    ],
    term := none }

private def blockSort_blkBytes_7 : List (BitVec 8) :=
  [0x8a#8, 0x7a#8, 0x69#8, 0xb8#8, 0x6a#8, 0x01#8, 0x00#8, 0x34#8]

@[expose] def blockSort_blk_7 : FnMachBlock :=
  { startOff := 220,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.RegOffset (.gpr 20#5) (.gpr 9#5) .UXTX 2) }
    ],
    term := some { inst := .cbz .W32 false (.gpr 10#5) 0x2c#64 } }

private def blockSort_blkBytes_8 : List (BitVec 8) :=
  [0x29#8, 0x05#8, 0x00#8, 0x91#8, 0x1f#8, 0x01#8, 0x09#8, 0xeb#8, 0x81#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def blockSort_blk_8 : FnMachBlock :=
  { startOff := 228,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 9#5) (.gpr 9#5) 1#12 false },
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 8#5) (.gpr 9#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0xfffffffffffffff0#64 } }

private def blockSort_blkBytes_9 : List (BitVec 8) :=
  [0xf4#8, 0x4f#8, 0x44#8, 0xa9#8, 0x60#8, 0x7d#8, 0x80#8, 0x52#8, 0xf6#8, 0x57#8, 0x43#8, 0xa9#8, 0xf9#8, 0x0b#8, 0x40#8, 0xf9#8, 0xf8#8, 0x5f#8, 0x42#8, 0xa9#8, 0xfd#8, 0x7b#8, 0xc5#8, 0xa8#8, 0x00#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def blockSort_blk_9 : FnMachBlock :=
  { startOff := 240,
    insts := [
      { inst := .ldp .W64 false (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x40#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 0#5) 0x3eb#16 0 },
      { inst := .ldp .W64 false (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0x30#64) },
      { inst := .ldr .W64 .X64 false (.gpr 25#5) (.Offset (.sp) 0x10#64) },
      { inst := .ldp .W64 false (.gpr 24#5) (.gpr 23#5) (.Offset (.sp) 0x20#64) },
      { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex (.sp) 0x50#64) }
    ],
    term := some { inst := .b 0x0#64, reloc := .jump26 0 (.sym "BZ2_bz__AssertH__fail" false) 1 } }

private def blockSort_blkBytes_10 : List (BitVec 8) :=
  [0x69#8, 0x32#8, 0x00#8, 0xb9#8, 0xf4#8, 0x4f#8, 0x44#8, 0xa9#8, 0xf6#8, 0x57#8, 0x43#8, 0xa9#8, 0xf9#8, 0x0b#8, 0x40#8, 0xf9#8, 0xf8#8, 0x5f#8, 0x42#8, 0xa9#8, 0xfd#8, 0x7b#8, 0xc5#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def blockSort_blk_10 : FnMachBlock :=
  { startOff := 268,
    insts := [
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 19#5) 0x30#64) },
      { inst := .ldp .W64 false (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x40#64) },
      { inst := .ldp .W64 false (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0x30#64) },
      { inst := .ldr .W64 .X64 false (.gpr 25#5) (.Offset (.sp) 0x10#64) },
      { inst := .ldp .W64 false (.gpr 24#5) (.gpr 23#5) (.Offset (.sp) 0x20#64) },
      { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex (.sp) 0x50#64) }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

private def blockSort_blkBytes_11 : List (BitVec 8) :=
  []

@[expose] def blockSort_blk_11 : FnMachBlock :=
  { startOff := 296,
    insts := [
    ],
    term := none,
    isUnreachable := true }

private def blockSort_blkBytes_12 : List (BitVec 8) :=
  [0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x00#8, 0x00#8, 0x00#8, 0x90#8, 0x00#8, 0x00#8, 0x00#8, 0x91#8, 0x03#8, 0x01#8, 0x40#8, 0xf9#8, 0xa1#8, 0x06#8, 0x80#8, 0x52#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xce#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def blockSort_blk_12 : FnMachBlock :=
  { startOff := 348,
    insts := [
      { inst := .adr true (.gpr 8#5) 0x0#64, reloc := .adrpPage 5 (.sym "stderr" false) (0) (.gpr 8#5) },
      { inst := .nop, reloc := .adrpAdd 7 (.atom str1_1_off26AtomId 0) 0 (.gpr 0#5) },
      { inst := .ldr .W64 .X64 false (.gpr 3#5) (.Offset (.gpr 8#5) 0x0#64), reloc := .ldstLo12 5 (.sym "stderr" false) (0) .ldst64Lo12 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x35#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 4 (.sym "fwrite" false) 4 1 }
    ],
    term := some { inst := .b 0xffffffffffffff38#64 } }

@[expose] def blockSortMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [(.sym "BZ2_bz__AssertH__fail" false, 1, 0), (.atom fallbackSortAtomId 0, 5, 0), (.atom mainSortAtomId 0, 7, 0), (.sym "fprintf" false, 8, 0), (.sym "fwrite" false, 4, 1), (.sym "stderr" false, 0, 0), (.atom str1_1_off0AtomId 0, 0, 0), (.atom str1_1_off26AtomId 0, 0, 0)],
    blocks := [blockSort_blk_0, blockSort_blk_1, blockSort_blk_2, blockSort_blk_3, blockSort_blk_4, blockSort_blk_5, blockSort_blk_6, blockSort_blk_7, blockSort_blk_8, blockSort_blk_9, blockSort_blk_10, blockSort_blk_11, blockSort_blk_12] }

@[expose] def blockSortHints : FnHints :=
  { layout := {
      frameSize := 80,
      maxCalleeStack := 0,
      regions := [.slot 0 0 8, .slot 1 8 8, .slot 2 16 8, .pad 24 4, .alloca 0 28 4, .slot 3 32 8, .slot 4 40 8, .slot 5 48 8, .slot 6 56 8, .slot 7 64 8, .slot 8 72 8] },
    blockIns := [
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false },
      { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .entrySp (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 23#5, .i64)], hasFlags := false },
      { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 25#5, .i64), (.gpr 19#5, .i64), (.gpr 23#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
      { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 23#5, .i64), (.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
      { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
      { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
      { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.gpr 19#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
      { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.gpr 9#5, .i64), (.gpr 19#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
      { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 9#5, .i64), (.gpr 8#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
      { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [], hasFlags := false },
      { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 9#5, .i64)], hasFlags := false },
      { spOff := (-80), symLocs := [], ssaLocs := [], hasFlags := false },
      { spOff := (-80), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x25), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64)], hasFlags := false }
    ],
    retRegs := [] }

-- Block 0 (%0=x0)
@[expose] def blockSort_ir_0 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const64 0x6c#64) [],  -- %1
      .pure .add64 [1, 0],  -- %2
      .load .W32 false false 0,  -- %3
      .pure (.const32 0x2710#32) [],  -- %4
      .pure (.const64 0x28#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .load .X64 false true 0,  -- %7
      .pure (.const64 0x290#64) [],  -- %8
      .pure .add64 [8, 0],  -- %9
      .load .W32 false false 0,  -- %10
      .pure (.const64 0x0#64) [],  -- %11
      .pure .or64 [0, 11],  -- %12
      .pure .sub32 [9, 8],  -- %13
      .pure .subFlags32 [10, 9],  -- %14
      .pure (.const64 0x38#64) [],  -- %15
      .pure .add64 [15, 0],  -- %16
      .load .X64 false true 0,  -- %17
      .pure .zext32to64 [14],  -- %18
      .pure .zext32to64 [8],  -- %19
      .pure .zext32to64 [16],  -- %20
      .pure .zext32to64 [10]  -- %21
    ],
    term := .condBr (.flags .LT 7) 4 [9, 14, 3, 2, 4] 1 [9, 4, 14, 1, 0] }

-- Block 1 (%0=x19, %1=x20, %2=x22, %3=x21, %4=x23)
@[expose] def blockSort_ir_1 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x58#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .load .W32 false false 0,  -- %7
      .pure (.const32 0x64#32) [],  -- %8
      .pure (.const64 0x40#64) [],  -- %9
      .pure .add64 [9, 0],  -- %10
      .load .X64 false true 0,  -- %11
      .pure (.const64 0x0#64) [],  -- %12
      .pure .or64 [0, 11],  -- %13
      .pure (.const64 0x0#64) [],  -- %14
      .pure .or64 [0, 12],  -- %15
      .pure (.const32 0x1#32) [],  -- %16
      .pure .sub32 [9, 0],  -- %17
      .pure .subFlags32 [10, 1],  -- %18
      .pure (.const32 0x0#32) [],  -- %19
      .pure .trunc64to32 [16],  -- %20
      .pure .or32 [1, 0],  -- %21
      .pure (.const32 0x0#32) [],  -- %22
      .pure .trunc64to32 [18],  -- %23
      .pure .or32 [1, 0],  -- %24
      .pure (.const32 0x0#32) [],  -- %25
      .pure (.csinc32 .GT) [18, 0, 7],  -- %26
      .pure (.const32 0x64#32) [],  -- %27
      .pure .sub32 [1, 0],  -- %28
      .pure .subFlags32 [2, 1],  -- %29
      .pure (.csel32 .LT) [3, 21, 0],  -- %30
      .pure (.const32 0xab#32) [],  -- %31
      .pure (.const32 0x1#32) [],  -- %32
      .pure .sub32 [2, 0],  -- %33
      .pure (.const32 0xff#32) [],  -- %34
      .pure .and32 [1, 0],  -- %35
      .pure .mul32 [0, 4],  -- %36
      .pure (.lsr32Imm 9) [0],  -- %37
      .pure .trunc64to32 [34],  -- %38
      .pure .mul32 [0, 1],  -- %39
      .pure .trunc64to32 [36],  -- %40
      .pure (.const32 0x1#32) [],  -- %41
      .pure .and32 [1, 0],  -- %42
      .pure .trunc64to32 [39],  -- %43
      .pure .add32 [0, 1],  -- %44
      .pure (.const32 0x22#32) [],  -- %45
      .pure .add32 [1, 0],  -- %46
      .pure .zext32to64 [0],  -- %47
      .pure .add64 [36, 0],  -- %48
      .pure (.allocaAddr 0 0) [],  -- %49
      .store .W32 0 10,  -- effect
      .pure .zext32to64 [28],  -- %50
      .pure .zext32to64 [26],  -- %51
      .pure (.allocaAddr 0 0) [],  -- %52
      .call 2 [39, 41, 4, 37, 2, 1, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 0) [],  -- %53
      .load .W32 false false 0,  -- %54
      .pure .trunc64to32 [50],  -- %55
      .pure (.const32 0x3#32) [],  -- %56
      .pure .sub32 [1, 0],  -- %57
      .pure .subFlags32 [2, 1],  -- %58
      .pure .zext32to64 [4]  -- %59
    ],
    term := .condBr (.flags .GE 1) 11 [] 2 [0, 59, 55, 57, 56, 58] }

-- Block 2 (%0=x25, %1=x19, %2=x23, %3=x22, %4=x21, %5=x20)
@[expose] def blockSort_ir_2 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.bitZero64 5 31) 5 [4, 0] 3 [3, 4, 2, 1, 0] }

-- Block 3 (%0=x23, %1=x19, %2=x22, %3=x21, %4=x20)
@[expose] def blockSort_ir_3 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [4],  -- %5
      .pure (.const32 0x2#32) [],  -- %6
      .pure .sub32 [1, 0],  -- %7
      .pure .subFlags32 [2, 1]  -- %8
    ],
    term := .condBr (.flags .GE 0) 12 [7, 6, 5, 8, 4] 4 [7, 6, 5, 8, 4] }

-- Block 4 (%0=x19, %1=x22, %2=x21, %3=x23, %4=x20)
@[expose] def blockSort_ir_4 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x18#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .loadPair64 0,  -- %7..%8
      .pure (.const64 0x0#64) [],  -- %9
      .pure .or64 [0, 8],  -- %10
      .pure (.const32 0x0#32) [],  -- %11
      .pure .trunc64to32 [9],  -- %12
      .pure .or32 [1, 0],  -- %13
      .pure (.const32 0x0#32) [],  -- %14
      .pure .trunc64to32 [11],  -- %15
      .pure .or32 [1, 0],  -- %16
      .pure .zext32to64 [3],  -- %17
      .pure .zext32to64 [1],  -- %18
      .call 1 [11, 10, 8, 1, 0] 0  -- call (void)
    ],
    term := .jump 5 [18, 14] }

-- Block 5 (%0=x19, %1=x20)
@[expose] def blockSort_ir_5 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x6c#64) [],  -- %2
      .pure .add64 [2, 0],  -- %3
      .load .W32 false false 0,  -- %4
      .pure (.const32 0xffffffff#32) [],  -- %5
      .pure (.const64 0x30#64) [],  -- %6
      .pure .add64 [6, 0],  -- %7
      .store .W32 0 2,  -- effect
      .pure (.const32 0x1#32) [],  -- %8
      .pure .sub32 [4, 0],  -- %9
      .pure .subFlags32 [5, 1],  -- %10
      .pure .zext32to64 [6]  -- %11
    ],
    term := .condBr (.flags .LT 1) 9 [] 6 [10, 11, 0] }

-- Block 6 (%0=x20, %1=x19, %2=x8)
@[expose] def blockSort_ir_6 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %3
      .pure (.const64 0x0#64) [],  -- %4
      .pure .or64 [1, 0]  -- %5
    ],
    term := .jump 7 [5, 0, 4, 3] }

-- Block 7 (%0=x20, %1=x9, %2=x19, %3=x8)
@[expose] def blockSort_ir_7 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.shl64Imm 2) [2],  -- %4
      .pure .add64 [4, 0],  -- %5
      .load .W32 false false 0  -- %6
    ],
    term := .condBr (.eqZero32 0) 10 [4, 5] 8 [5, 3, 6, 4] }

-- Block 8 (%0=x9, %1=x8, %2=x20, %3=x19)
@[expose] def blockSort_ir_8 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x1#64) [],  -- %4
      .pure .add64 [4, 0],  -- %5
      .pure .sub64 [4, 0],  -- %6
      .pure .subFlags64 [5, 1]  -- %7
    ],
    term := .condBr (.flags .NE 0) 7 [5, 2, 4, 6] 9 [] }

-- Block 9 (no params)
@[expose] def blockSort_ir_9 : BasicBlock :=
  { params := [],
    ops := [
      .pure (.const32 0x3eb#32) [],  -- %0
      .pure .zext32to64 [0]  -- %1
    ],
    term := .tailCall 0 [0] }

-- Block 10 (%0=x19, %1=x9)
@[expose] def blockSort_ir_10 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x30#64) [],  -- %2
      .pure .add64 [2, 0],  -- %3
      .pure .trunc64to32 [2],  -- %4
      .store .W32 1 0  -- effect
    ],
    term := .ret [] }

-- Block 11 (no params)
@[expose] def blockSort_ir_11 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

-- Block 12 (%0=x19, %1=x22, %2=x21, %3=x23, %4=x20)
@[expose] def blockSort_ir_12 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.symAddr 7 0) [],  -- %5
      .pure (.symAddr 5 0) [],  -- %6
      .load .X64 false true 0,  -- %7
      .pure (.const32 0x35#32) [],  -- %8
      .pure (.const32 0x1#32) [],  -- %9
      .pure .zext32to64 [1],  -- %10
      .pure .zext32to64 [1],  -- %11
      .call 4 [6, 1, 0, 4] 1  -- %12
    ],
    term := .jump 4 [12, 11, 10, 9, 8] }

@[expose] def blockSortIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64],
    retTys := [],
    allocas := [4],
    blocks := [blockSort_ir_0, blockSort_ir_1, blockSort_ir_2, blockSort_ir_3, blockSort_ir_4, blockSort_ir_5, blockSort_ir_6, blockSort_ir_7, blockSort_ir_8, blockSort_ir_9, blockSort_ir_10, blockSort_ir_11, blockSort_ir_12] }

private def blockSortBlockOffs : List Nat := [0, 56, 164, 168, 176, 196, 216, 220, 228, 240, 268, 296, 348]

private def blockSortChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  [([], blockSort_blkBytes_0), ([], blockSort_blkBytes_1), ([], blockSort_blkBytes_2), ([], blockSort_blkBytes_3), ([], blockSort_blkBytes_4), ([], blockSort_blkBytes_5), ([], blockSort_blkBytes_6), ([], blockSort_blkBytes_7), ([], blockSort_blkBytes_8), ([], blockSort_blkBytes_9), ([], blockSort_blkBytes_10), ([], blockSort_blkBytes_11), ([0x02#8, 0x03#8, 0x19#8, 0x4b#8, 0xa1#8, 0x02#8, 0x23#8, 0x1e#8, 0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x40#8, 0x00#8, 0x22#8, 0x1e#8, 0x00#8, 0x01#8, 0x40#8, 0xf9#8, 0x01#8, 0x00#8, 0x00#8, 0x90#8, 0x21#8, 0x00#8, 0x00#8, 0x91#8, 0xe3#8, 0x03#8, 0x15#8, 0x2a#8, 0x00#8, 0x18#8, 0x21#8, 0x1e#8, 0x00#8, 0xc0#8, 0x22#8, 0x1e#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x99#8, 0xfb#8, 0xff#8, 0x36#8, 0xd4#8, 0xff#8, 0xff#8, 0x17#8], blockSort_blkBytes_12)]

private def blockSortTail : List (BitVec 8) := []

private theorem blockSort_meta_ok :
    checkFnCertMeta bZ2_blockSortAtom blockSortMachCFG blockSortHints blockSortIR blockSortChunks blockSortTail blockSortBlockOffs = true := by
  decide +kernel

private theorem blockSort_blk0_mach :
    checkFnMachBlockBytes bZ2_blockSortAtom.relocs blockSort_blkBytes_0 blockSort_blk_0 = true := by
  decide +kernel
private theorem blockSort_blk0_lift :
    (liftFnBlockFast blockSortBlockOffs blockSortHints 0 blockSort_blk_0 == some blockSort_ir_0) = true := by
  decide +kernel
private theorem blockSort_blk1_mach :
    checkFnMachBlockBytes bZ2_blockSortAtom.relocs blockSort_blkBytes_1 blockSort_blk_1 = true := by
  decide +kernel
private theorem blockSort_blk1_lift :
    (liftFnBlockFast blockSortBlockOffs blockSortHints 1 blockSort_blk_1 == some blockSort_ir_1) = true := by
  decide +kernel
private theorem blockSort_blk2_mach :
    checkFnMachBlockBytes bZ2_blockSortAtom.relocs blockSort_blkBytes_2 blockSort_blk_2 = true := by
  decide +kernel
private theorem blockSort_blk2_lift :
    (liftFnBlockFast blockSortBlockOffs blockSortHints 2 blockSort_blk_2 == some blockSort_ir_2) = true := by
  decide +kernel
private theorem blockSort_blk3_mach :
    checkFnMachBlockBytes bZ2_blockSortAtom.relocs blockSort_blkBytes_3 blockSort_blk_3 = true := by
  decide +kernel
private theorem blockSort_blk3_lift :
    (liftFnBlockFast blockSortBlockOffs blockSortHints 3 blockSort_blk_3 == some blockSort_ir_3) = true := by
  decide +kernel
private theorem blockSort_blk4_mach :
    checkFnMachBlockBytes bZ2_blockSortAtom.relocs blockSort_blkBytes_4 blockSort_blk_4 = true := by
  decide +kernel
private theorem blockSort_blk4_lift :
    (liftFnBlockFast blockSortBlockOffs blockSortHints 4 blockSort_blk_4 == some blockSort_ir_4) = true := by
  decide +kernel
private theorem blockSort_blk5_mach :
    checkFnMachBlockBytes bZ2_blockSortAtom.relocs blockSort_blkBytes_5 blockSort_blk_5 = true := by
  decide +kernel
private theorem blockSort_blk5_lift :
    (liftFnBlockFast blockSortBlockOffs blockSortHints 5 blockSort_blk_5 == some blockSort_ir_5) = true := by
  decide +kernel
private theorem blockSort_blk6_mach :
    checkFnMachBlockBytes bZ2_blockSortAtom.relocs blockSort_blkBytes_6 blockSort_blk_6 = true := by
  decide +kernel
private theorem blockSort_blk6_lift :
    (liftFnBlockFast blockSortBlockOffs blockSortHints 6 blockSort_blk_6 == some blockSort_ir_6) = true := by
  decide +kernel
private theorem blockSort_blk7_mach :
    checkFnMachBlockBytes bZ2_blockSortAtom.relocs blockSort_blkBytes_7 blockSort_blk_7 = true := by
  decide +kernel
private theorem blockSort_blk7_lift :
    (liftFnBlockFast blockSortBlockOffs blockSortHints 7 blockSort_blk_7 == some blockSort_ir_7) = true := by
  decide +kernel
private theorem blockSort_blk8_mach :
    checkFnMachBlockBytes bZ2_blockSortAtom.relocs blockSort_blkBytes_8 blockSort_blk_8 = true := by
  decide +kernel
private theorem blockSort_blk8_lift :
    (liftFnBlockFast blockSortBlockOffs blockSortHints 8 blockSort_blk_8 == some blockSort_ir_8) = true := by
  decide +kernel
private theorem blockSort_blk9_mach :
    checkFnMachBlockBytes bZ2_blockSortAtom.relocs blockSort_blkBytes_9 blockSort_blk_9 = true := by
  decide +kernel
private theorem blockSort_blk9_lift :
    (liftFnBlockFast blockSortBlockOffs blockSortHints 9 blockSort_blk_9 == some blockSort_ir_9) = true := by
  decide +kernel
private theorem blockSort_blk10_mach :
    checkFnMachBlockBytes bZ2_blockSortAtom.relocs blockSort_blkBytes_10 blockSort_blk_10 = true := by
  decide +kernel
private theorem blockSort_blk10_lift :
    (liftFnBlockFast blockSortBlockOffs blockSortHints 10 blockSort_blk_10 == some blockSort_ir_10) = true := by
  decide +kernel
private theorem blockSort_blk11_mach :
    checkFnMachBlockBytes bZ2_blockSortAtom.relocs blockSort_blkBytes_11 blockSort_blk_11 = true := by
  decide +kernel
private theorem blockSort_blk11_lift :
    (liftFnBlockFast blockSortBlockOffs blockSortHints 11 blockSort_blk_11 == some blockSort_ir_11) = true := by
  decide +kernel
private theorem blockSort_blk12_mach :
    checkFnMachBlockBytes bZ2_blockSortAtom.relocs blockSort_blkBytes_12 blockSort_blk_12 = true := by
  decide +kernel
private theorem blockSort_blk12_lift :
    (liftFnBlockFast blockSortBlockOffs blockSortHints 12 blockSort_blk_12 == some blockSort_ir_12) = true := by
  decide +kernel

theorem blockSort_decompiled :
    checkFnDecompiled bZ2_blockSortAtom blockSortMachCFG blockSortHints blockSortIR = true :=
  checkFnDecompiled_of_perBlock blockSortChunks blockSortTail blockSortBlockOffs blockSort_meta_ok
    (.cons blockSort_blk0_mach (.cons blockSort_blk1_mach (.cons blockSort_blk2_mach (.cons blockSort_blk3_mach (.cons blockSort_blk4_mach (.cons blockSort_blk5_mach (.cons blockSort_blk6_mach (.cons blockSort_blk7_mach (.cons blockSort_blk8_mach (.cons blockSort_blk9_mach (.cons blockSort_blk10_mach (.cons blockSort_blk11_mach (.cons blockSort_blk12_mach .nil)))))))))))))
    (.cons blockSort_blk0_lift (.cons blockSort_blk1_lift (.cons blockSort_blk2_lift (.cons blockSort_blk3_lift (.cons blockSort_blk4_lift (.cons blockSort_blk5_lift (.cons blockSort_blk6_lift (.cons blockSort_blk7_lift (.cons blockSort_blk8_lift (.cons blockSort_blk9_lift (.cons blockSort_blk10_lift (.cons blockSort_blk11_lift (.cons blockSort_blk12_lift .nil)))))))))))))

theorem blockSort_all64 : blockSortHints.allBlockIn64 = true := by
  decide +kernel

theorem blockSort_relocs_eq : bZ2_blockSortAtom.relocs = [{ offset := 0x94, kind := .call26, target := .atom mainSortAtomId 0, addend := 0 }, { offset := 0xc0, kind := .call26, target := .atom fallbackSortAtomId 0, addend := 0 }, { offset := 0x108, kind := .jump26, target := .sym "BZ2_bz__AssertH__fail" false, addend := 0 }, { offset := 0x130, kind := .adrpHi21, target := .sym "stderr" false, addend := 0 }, { offset := 0x138, kind := .ldst64Lo12, target := .sym "stderr" false, addend := 0 }, { offset := 0x13c, kind := .adrpHi21, target := .atom str1_1_off0AtomId 0, addend := 0 }, { offset := 0x140, kind := .addLo12, target := .atom str1_1_off0AtomId 0, addend := 0 }, { offset := 0x150, kind := .call26, target := .sym "fprintf" false, addend := 0 }, { offset := 0x15c, kind := .adrpHi21, target := .sym "stderr" false, addend := 0 }, { offset := 0x160, kind := .adrpHi21, target := .atom str1_1_off26AtomId 0, addend := 0 }, { offset := 0x164, kind := .addLo12, target := .atom str1_1_off26AtomId 0, addend := 0 }, { offset := 0x168, kind := .ldst64Lo12, target := .sym "stderr" false, addend := 0 }, { offset := 0x174, kind := .call26, target := .sym "fwrite" false, addend := 0 }] := rfl

-- Call/tail-call relocation offsets by target:
--   .atom fallbackSortAtomId 0 => [0xc0]
--   .atom mainSortAtomId 0 => [0x94]
--   .sym "BZ2_bz__AssertH__fail" false => [0x108]
--   .sym "fprintf" false => [0x150]
--   .sym "fwrite" false => [0x174]
theorem blockSort_noVen (pl : LinkPlacement) {sym : TargetRef}
    (hven : ∀ off ∈ [0x94, 0xc0, 0x108, 0x150, 0x174], pl.veneerAt bZ2_blockSortAtom.id off = none) :
    ∀ r ∈ bZ2_blockSortAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt bZ2_blockSortAtom.id r.offset = none := by
  intro r hr hkind _
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hall : (bZ2_blockSortAtom.relocs.all fun r =>
      !(r.kind == .call26 || r.kind == .jump26) || ([0x94, 0xc0, 0x108, 0x150, 0x174].contains r.offset)) = true := by
    decide +kernel
  have hmem := List.all_eq_true.mp hall r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h] at hnot
  · exact hcon

theorem blockSort_noVen_at (pl : LinkPlacement) {sym : TargetRef} (offs : List Nat)
    (hven : ∀ off ∈ offs, pl.veneerAt bZ2_blockSortAtom.id off = none)
    (hoffs : (bZ2_blockSortAtom.relocs.all fun r =>
      !((r.kind == .call26 || r.kind == .jump26) && (r.target == sym)) || offs.contains r.offset) = true := by decide +kernel) :
    ∀ r ∈ bZ2_blockSortAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt bZ2_blockSortAtom.id r.offset = none := by
  intro r hr hkind hsym
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hmem := List.all_eq_true.mp hoffs r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h, hsym] at hnot
  · exact hcon

end Bzip2ProofLib.Decomp.BZ2_blockSort
