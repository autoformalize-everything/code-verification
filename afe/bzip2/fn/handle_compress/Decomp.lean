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
# Decompiled `LowIR` + Translation Certificate for `handle_compress` (`.text.handle_compress`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Bzip2ProofLib.Decomp.handle_compress

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift Bzip2ProofLib.Atoms.Bzlib

-- SymId 0: BZ2_compressBlock (2 args -> 0 rets)
-- SymId 1: atom:copy_input_until_stopAtomId (1 args -> 1 rets)
-- SymId 2: atom:copy_output_until_stopAtomId (1 args -> 1 rets)
-- SymId 3: atom:flush_RLAtomId (1 args -> 0 rets)
-- SymId 4: atom:isempty_RLAtomId (1 args -> 1 rets)
-- SymId 5: atom:prepare_new_blockAtomId (1 args -> 0 rets)

private def handle_compress_blkBytes_0 : List (BitVec 8) :=
  [0xfd#8, 0x7b#8, 0xbc#8, 0xa9#8, 0xf4#8, 0x4f#8, 0x03#8, 0xa9#8, 0x13#8, 0x18#8, 0x40#8, 0xf9#8, 0xf4#8, 0x03#8, 0x1f#8, 0x2a#8, 0xf7#8, 0x0b#8, 0x00#8, 0xf9#8, 0x57#8, 0x00#8, 0x80#8, 0x52#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0xf6#8, 0x57#8, 0x02#8, 0xa9#8, 0xf5#8, 0x03#8, 0x1f#8, 0x2a#8, 0x36#8, 0x00#8, 0x80#8, 0x52#8, 0x04#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def handle_compress_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex (.sp) 0xffffffffffffffc0#64) },
      { inst := .stp .W64 (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x30#64) },
      { inst := .ldr .W64 .X64 false (.gpr 19#5) (.Offset (.gpr 0#5) 0x30#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 20#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .str .X64 (.gpr 23#5) (.Offset (.sp) 0x10#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 23#5) 0x2#16 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 29#5) (.sp) 0#12 false },
      { inst := .stp .W64 (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0x20#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 21#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 22#5) 0x1#16 0 }
    ],
    term := some { inst := .b 0x10#64 } }

private def handle_compress_blkBytes_1 : List (BitVec 8) :=
  [0x68#8, 0x02#8, 0x40#8, 0xf9#8, 0x08#8, 0x09#8, 0x40#8, 0xb9#8, 0x28#8, 0x07#8, 0x00#8, 0x34#8]

@[expose] def handle_compress_blk_1 : FnMachBlock :=
  { startOff := 44,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 8#5) 0x8#64) }
    ],
    term := some { inst := .cbz .W32 false (.gpr 8#5) 0xe4#64 } }

private def handle_compress_blkBytes_2 : List (BitVec 8) :=
  [0x68#8, 0x0e#8, 0x40#8, 0xb9#8]

@[expose] def handle_compress_blk_2 : FnMachBlock :=
  { startOff := 56,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 19#5) 0xc#64) }
    ],
    term := none }

private def handle_compress_blkBytes_3 : List (BitVec 8) :=
  [0x1f#8, 0x09#8, 0x00#8, 0x71#8, 0xe0#8, 0x03#8, 0x00#8, 0x54#8]

@[expose] def handle_compress_blk_3 : FnMachBlock :=
  { startOff := 60,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 2#12 false }
    ],
    term := some { inst := .bCond .EQ 0x7c#64 } }

private def handle_compress_blkBytes_4 : List (BitVec 8) :=
  [0x1f#8, 0x05#8, 0x00#8, 0x71#8, 0xa1#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def handle_compress_blk_4 : FnMachBlock :=
  { startOff := 68,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 1#12 false }
    ],
    term := some { inst := .bCond .NE 0xfffffffffffffff4#64 } }

private def handle_compress_blkBytes_5 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x69#8, 0xa2#8, 0x4e#8, 0x29#8, 0x0a#8, 0x1c#8, 0x00#8, 0x12#8, 0x54#8, 0x01#8, 0x14#8, 0x2a#8, 0x1f#8, 0x01#8, 0x09#8, 0x6b#8, 0xab#8, 0x05#8, 0x00#8, 0x54#8]

@[expose] def handle_compress_blk_5 : FnMachBlock :=
  { startOff := 76,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 2 (.atom copy_output_until_stopAtomId 0) 1 1 },
      { inst := .ldp .W32 false (.gpr 9#5) (.gpr 8#5) (.Offset (.gpr 19#5) 0x74#64) },
      { inst := .logicalImm .W32 .AND (.gpr 10#5) (.gpr 0#5) 0xff000000ff#64 },
      { inst := .logicalShift .W32 .ORR (.gpr 20#5) (.gpr 10#5) (.gpr 20#5) .LSL 0 },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 8#5) (.gpr 9#5) .LSL 0 }
    ],
    term := some { inst := .bCond .LT 0xb4#64 } }

private def handle_compress_blkBytes_6 : List (BitVec 8) :=
  [0x68#8, 0x0a#8, 0x40#8, 0xb9#8, 0x1f#8, 0x11#8, 0x00#8, 0x71#8, 0xe1#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def handle_compress_blk_6 : FnMachBlock :=
  { startOff := 104,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x8#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 4#12 false }
    ],
    term := some { inst := .bCond .NE 0x1c#64 } }

private def handle_compress_blkBytes_7 : List (BitVec 8) :=
  [0x68#8, 0x12#8, 0x40#8, 0xb9#8, 0xa8#8, 0x00#8, 0x00#8, 0x35#8]

@[expose] def handle_compress_blk_7 : FnMachBlock :=
  { startOff := 116,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x10#64) }
    ],
    term := some { inst := .cbz .W32 true (.gpr 8#5) 0x14#64 } }

private def handle_compress_blkBytes_8 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x08#8, 0x1c#8, 0x00#8, 0x12#8, 0x88#8, 0x04#8, 0x00#8, 0x37#8]

@[expose] def handle_compress_blk_8 : FnMachBlock :=
  { startOff := 124,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 4 (.atom isempty_RLAtomId 0) 1 1 },
      { inst := .logicalImm .W32 .AND (.gpr 8#5) (.gpr 0#5) 0xff000000ff#64 }
    ],
    term := some { inst := .tbz .W32 true (.gpr 8#5) 0 0x90#64 } }

private def handle_compress_blkBytes_9 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x68#8, 0x0a#8, 0x40#8, 0xb9#8, 0x77#8, 0x0e#8, 0x00#8, 0xb9#8, 0x1f#8, 0x0d#8, 0x00#8, 0x71#8, 0xe1#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def handle_compress_blk_9 : FnMachBlock :=
  { startOff := 140,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 5 (.atom prepare_new_blockAtomId 0) 1 0 },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x8#64) },
      { inst := .str .W32 (.gpr 23#5) (.Offset (.gpr 19#5) 0xc#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 3#12 false }
    ],
    term := some { inst := .bCond .NE 0x1c#64 } }

private def handle_compress_blkBytes_10 : List (BitVec 8) :=
  [0x68#8, 0x12#8, 0x40#8, 0xb9#8, 0xa8#8, 0x00#8, 0x00#8, 0x35#8]

@[expose] def handle_compress_blk_10 : FnMachBlock :=
  { startOff := 164,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x10#64) }
    ],
    term := some { inst := .cbz .W32 true (.gpr 8#5) 0x14#64 } }

private def handle_compress_blkBytes_11 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x1f#8, 0x1c#8, 0x00#8, 0x72#8, 0x01#8, 0x03#8, 0x00#8, 0x54#8]

@[expose] def handle_compress_blk_11 : FnMachBlock :=
  { startOff := 172,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 4 (.atom isempty_RLAtomId 0) 1 1 },
      { inst := .logicalImm .W32 .ANDS (.xzr) (.gpr 0#5) 0xff000000ff#64 }
    ],
    term := some { inst := .bCond .NE 0x60#64 } }

private def handle_compress_blkBytes_12 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x68#8, 0x0a#8, 0x40#8, 0xb9#8, 0x09#8, 0x1c#8, 0x00#8, 0x12#8, 0x35#8, 0x01#8, 0x15#8, 0x2a#8, 0x1f#8, 0x09#8, 0x00#8, 0x71#8, 0x60#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def handle_compress_blk_12 : FnMachBlock :=
  { startOff := 188,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 1 (.atom copy_input_until_stopAtomId 0) 1 1 },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x8#64) },
      { inst := .logicalImm .W32 .AND (.gpr 9#5) (.gpr 0#5) 0xff000000ff#64 },
      { inst := .logicalShift .W32 .ORR (.gpr 21#5) (.gpr 9#5) (.gpr 21#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 2#12 false }
    ],
    term := some { inst := .bCond .EQ 0xc#64 } }

private def handle_compress_blkBytes_13 : List (BitVec 8) :=
  [0x68#8, 0x12#8, 0x40#8, 0xb9#8, 0xc8#8, 0x00#8, 0x00#8, 0x34#8]

@[expose] def handle_compress_blk_13 : FnMachBlock :=
  { startOff := 216,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x10#64) }
    ],
    term := some { inst := .cbz .W32 false (.gpr 8#5) 0x18#64 } }

private def handle_compress_blkBytes_14 : List (BitVec 8) :=
  [0x68#8, 0xa6#8, 0x4d#8, 0x29#8, 0x1f#8, 0x01#8, 0x09#8, 0x6b#8, 0x2b#8, 0xfa#8, 0xff#8, 0x54#8]

@[expose] def handle_compress_blk_14 : FnMachBlock :=
  { startOff := 224,
    insts := [
      { inst := .ldp .W32 false (.gpr 8#5) (.gpr 9#5) (.Offset (.gpr 19#5) 0x6c#64) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 8#5) (.gpr 9#5) .LSL 0 }
    ],
    term := some { inst := .bCond .LT 0xffffffffffffff44#64 } }

private def handle_compress_blkBytes_15 : List (BitVec 8) :=
  [0xe1#8, 0x03#8, 0x1f#8, 0x2a#8, 0x06#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def handle_compress_blk_15 : FnMachBlock :=
  { startOff := 236,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 1#5) (.xzr) (.xzr) .LSL 0 }
    ],
    term := some { inst := .b 0x18#64 } }

private def handle_compress_blkBytes_16 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x68#8, 0x0a#8, 0x40#8, 0xb9#8, 0x1f#8, 0x11#8, 0x00#8, 0x71#8, 0xe1#8, 0x17#8, 0x9f#8, 0x1a#8]

@[expose] def handle_compress_blk_16 : FnMachBlock :=
  { startOff := 244,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom flush_RLAtomId 0) 1 0 },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x8#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 4#12 false },
      { inst := .condSelect .W32 .CSINC (.gpr 1#5) (.xzr) (.xzr) .NE }
    ],
    term := none }

private def handle_compress_blkBytes_17 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x76#8, 0x0e#8, 0x00#8, 0xb9#8, 0xc9#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def handle_compress_blk_17 : FnMachBlock :=
  { startOff := 264,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym "BZ2_compressBlock" false) 2 0 },
      { inst := .str .W32 (.gpr 22#5) (.Offset (.gpr 19#5) 0xc#64) }
    ],
    term := some { inst := .b 0xffffffffffffff24#64 } }

private def handle_compress_blkBytes_18 : List (BitVec 8) :=
  [0xa8#8, 0x02#8, 0x14#8, 0x2a#8, 0xf4#8, 0x4f#8, 0x43#8, 0xa9#8, 0xf6#8, 0x57#8, 0x42#8, 0xa9#8, 0x1f#8, 0x1d#8, 0x00#8, 0x72#8, 0xf7#8, 0x0b#8, 0x40#8, 0xf9#8, 0xe0#8, 0x07#8, 0x9f#8, 0x1a#8, 0xfd#8, 0x7b#8, 0xc4#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def handle_compress_blk_18 : FnMachBlock :=
  { startOff := 280,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 8#5) (.gpr 21#5) (.gpr 20#5) .LSL 0 },
      { inst := .ldp .W64 false (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x30#64) },
      { inst := .ldp .W64 false (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0x20#64) },
      { inst := .logicalImm .W32 .ANDS (.xzr) (.gpr 8#5) 0xff000000ff#64 },
      { inst := .ldr .W64 .X64 false (.gpr 23#5) (.Offset (.sp) 0x10#64) },
      { inst := .condSelect .W32 .CSINC (.gpr 0#5) (.xzr) (.xzr) .EQ },
      { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex (.sp) 0x40#64) }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

@[expose] def handle_compressMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [(.sym "BZ2_compressBlock" false, 2, 0), (.atom copy_input_until_stopAtomId 0, 1, 1), (.atom copy_output_until_stopAtomId 0, 1, 1), (.atom flush_RLAtomId 0, 1, 0), (.atom isempty_RLAtomId 0, 1, 1), (.atom prepare_new_blockAtomId 0, 1, 0)],
    blocks := (List.append [handle_compress_blk_0, handle_compress_blk_1, handle_compress_blk_2, handle_compress_blk_3, handle_compress_blk_4, handle_compress_blk_5, handle_compress_blk_6, handle_compress_blk_7, handle_compress_blk_8] [handle_compress_blk_9, handle_compress_blk_10, handle_compress_blk_11, handle_compress_blk_12, handle_compress_blk_13, handle_compress_blk_14, handle_compress_blk_15, handle_compress_blk_16, handle_compress_blk_17, handle_compress_blk_18]) }

@[expose] def handle_compress_blockIns_c0 : List FnBlockInHint := [
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x23), (.slot 3, .savedCallee .x22), (.slot 4, .savedCallee .x21), (.slot 5, .savedCallee .x20), (.slot 6, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 22#5, .i64), (.gpr 23#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x23), (.slot 3, .savedCallee .x22), (.slot 4, .savedCallee .x21), (.slot 5, .savedCallee .x20), (.slot 6, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 22#5, .i64), (.gpr 23#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x23), (.slot 3, .savedCallee .x22), (.slot 4, .savedCallee .x21), (.slot 5, .savedCallee .x20), (.slot 6, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 22#5, .i64), (.gpr 23#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x23), (.slot 3, .savedCallee .x22), (.slot 4, .savedCallee .x21), (.slot 5, .savedCallee .x20), (.slot 6, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 21#5, .i64), (.gpr 23#5, .i64), (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x23), (.slot 3, .savedCallee .x22), (.slot 4, .savedCallee .x21), (.slot 5, .savedCallee .x20), (.slot 6, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 21#5, .i64), (.gpr 23#5, .i64), (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x23), (.slot 3, .savedCallee .x22), (.slot 4, .savedCallee .x21), (.slot 5, .savedCallee .x20), (.slot 6, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 23#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x23), (.slot 3, .savedCallee .x22), (.slot 4, .savedCallee .x21), (.slot 5, .savedCallee .x20), (.slot 6, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 23#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x23), (.slot 3, .savedCallee .x22), (.slot 4, .savedCallee .x21), (.slot 5, .savedCallee .x20), (.slot 6, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 23#5, .i64), (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x23), (.slot 3, .savedCallee .x22), (.slot 4, .savedCallee .x21), (.slot 5, .savedCallee .x20), (.slot 6, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 23#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x23), (.slot 3, .savedCallee .x22), (.slot 4, .savedCallee .x21), (.slot 5, .savedCallee .x20), (.slot 6, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 22#5, .i64), (.gpr 23#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x23), (.slot 3, .savedCallee .x22), (.slot 4, .savedCallee .x21), (.slot 5, .savedCallee .x20), (.slot 6, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 22#5, .i64), (.gpr 23#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x23), (.slot 3, .savedCallee .x22), (.slot 4, .savedCallee .x21), (.slot 5, .savedCallee .x20), (.slot 6, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 22#5, .i64), (.gpr 23#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x23), (.slot 3, .savedCallee .x22), (.slot 4, .savedCallee .x21), (.slot 5, .savedCallee .x20), (.slot 6, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 23#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x23), (.slot 3, .savedCallee .x22), (.slot 4, .savedCallee .x21), (.slot 5, .savedCallee .x20), (.slot 6, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 22#5, .i64), (.gpr 23#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x23), (.slot 3, .savedCallee .x22), (.slot 4, .savedCallee .x21), (.slot 5, .savedCallee .x20), (.slot 6, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 23#5, .i64)], hasFlags := false }
]

@[expose] def handle_compress_blockIns_c1 : List FnBlockInHint := [
  { spOff := (-64), symLocs := [(.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x23), (.slot 3, .savedCallee .x22), (.slot 4, .savedCallee .x21), (.slot 5, .savedCallee .x20), (.slot 6, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 23#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x23), (.slot 3, .savedCallee .x22), (.slot 4, .savedCallee .x21), (.slot 5, .savedCallee .x20), (.slot 6, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 1#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 23#5, .i64)], hasFlags := false },
  { spOff := (-64), symLocs := [(.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x23), (.slot 3, .savedCallee .x22), (.slot 4, .savedCallee .x21), (.slot 5, .savedCallee .x20), (.slot 6, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 20#5, .i64)], hasFlags := false }
]

@[expose] def handle_compressHints : FnHints :=
  { layout := {
      frameSize := 64,
      maxCalleeStack := 0,
      regions := [.slot 0 0 8, .slot 1 8 8, .slot 2 16 8, .pad 24 8, .slot 3 32 8, .slot 4 40 8, .slot 5 48 8, .slot 6 56 8] },
    blockIns := (List.append handle_compress_blockIns_c0 handle_compress_blockIns_c1),
    retRegs := [(.gpr 0#5, .i64)] }

-- Block 0 (%0=x0)
@[expose] def handle_compress_ir_0 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const64 0x30#64) [],  -- %1
      .pure .add64 [1, 0],  -- %2
      .load .X64 false true 0,  -- %3
      .pure (.const32 0x0#32) [],  -- %4
      .pure (.const32 0x0#32) [],  -- %5
      .pure .or32 [1, 0],  -- %6
      .pure (.const32 0x2#32) [],  -- %7
      .pure (.const32 0x0#32) [],  -- %8
      .pure (.const32 0x0#32) [],  -- %9
      .pure .or32 [1, 0],  -- %10
      .pure (.const32 0x1#32) [],  -- %11
      .pure .zext32to64 [1],  -- %12
      .pure .zext32to64 [6],  -- %13
      .pure .zext32to64 [2],  -- %14
      .pure .zext32to64 [7]  -- %15
    ],
    term := .jump 2 [12, 3, 2, 1, 0] }

-- Block 1 (%0=x19, %1=x21, %2=x20, %3=x22, %4=x23)
@[expose] def handle_compress_ir_1 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .X64 false true 4,  -- %5
      .pure (.const64 0x8#64) [],  -- %6
      .pure .add64 [1, 0],  -- %7
      .load .W32 false false 0  -- %8
    ],
    term := .condBr (.eqZero32 0) 18 [7, 6] 2 [8, 7, 6, 5, 4] }

-- Block 2 (%0=x19, %1=x21, %2=x20, %3=x22, %4=x23)
@[expose] def handle_compress_ir_2 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0xc#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .load .W32 false false 0,  -- %7
      .pure .zext32to64 [0]  -- %8
    ],
    term := .jump 3 [0, 8, 7, 6, 5, 4] }

-- Block 3 (%0=x8, %1=x19, %2=x21, %3=x20, %4=x22, %5=x23)
@[expose] def handle_compress_ir_3 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [5],  -- %6
      .pure (.const32 0x2#32) [],  -- %7
      .pure .sub32 [1, 0],  -- %8
      .pure .subFlags32 [2, 1]  -- %9
    ],
    term := .condBr (.flags .EQ 0) 12 [8, 7, 6, 5, 4] 4 [9, 8, 6, 7, 4, 5] }

-- Block 4 (%0=x8, %1=x19, %2=x20, %3=x21, %4=x23, %5=x22)
@[expose] def handle_compress_ir_4 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [5],  -- %6
      .pure (.const32 0x1#32) [],  -- %7
      .pure .sub32 [1, 0],  -- %8
      .pure .subFlags32 [2, 1]  -- %9
    ],
    term := .condBr (.flags .NE 0) 3 [9, 8, 6, 7, 4, 5] 5 [8, 7, 6, 5, 4] }

-- Block 5 (%0=x19, %1=x20, %2=x21, %3=x23, %4=x22)
@[expose] def handle_compress_ir_5 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %5
      .pure .or64 [0, 5],  -- %6
      .call 2 [0] 1,  -- %7
      .pure (.const64 0x74#64) [],  -- %8
      .pure .add64 [8, 0],  -- %9
      .load .X64 false true 0,  -- %10
      .pure .trunc64to32 [0],  -- %11
      .pure (.lsr64Imm 32) [1],  -- %12
      .pure .trunc64to32 [0],  -- %13
      .pure .trunc64to32 [6],  -- %14
      .pure (.const32 0xff#32) [],  -- %15
      .pure .and32 [1, 0],  -- %16
      .pure .trunc64to32 [15],  -- %17
      .pure .or32 [1, 0],  -- %18
      .pure .sub32 [5, 7],  -- %19
      .pure .subFlags32 [6, 8],  -- %20
      .pure .zext32to64 [2],  -- %21
      .pure .zext32to64 [3]  -- %22
    ],
    term := .condBr (.flags .LT 2) 18 [20, 1] 6 [22, 19, 20, 0, 18] }

-- Block 6 (%0=x19, %1=x23, %2=x21, %3=x20, %4=x22)
@[expose] def handle_compress_ir_6 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x8#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .load .W32 false false 0,  -- %7
      .pure (.const32 0x4#32) [],  -- %8
      .pure .sub32 [1, 0],  -- %9
      .pure .subFlags32 [2, 1]  -- %10
    ],
    term := .condBr (.flags .NE 0) 9 [10, 9, 8, 7, 6] 7 [10, 9, 8, 7, 6] }

-- Block 7 (%0=x19, %1=x23, %2=x21, %3=x20, %4=x22)
@[expose] def handle_compress_ir_7 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x10#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .load .W32 false false 0  -- %7
    ],
    term := .condBr (.neZero32 0) 9 [7, 6, 5, 4, 3] 8 [7, 5, 4, 6, 3] }

-- Block 8 (%0=x19, %1=x21, %2=x20, %3=x23, %4=x22)
@[expose] def handle_compress_ir_8 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %5
      .pure .or64 [0, 5],  -- %6
      .call 4 [0] 1,  -- %7
      .pure .trunc64to32 [0],  -- %8
      .pure (.const32 0xff#32) [],  -- %9
      .pure .and32 [1, 0],  -- %10
      .pure .zext32to64 [0]  -- %11
    ],
    term := .condBr (.bitOne64 0 0) 18 [10, 9] 9 [11, 8, 10, 9, 7] }

-- Block 9 (%0=x19, %1=x23, %2=x21, %3=x20, %4=x22)
@[expose] def handle_compress_ir_9 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %5
      .pure .or64 [0, 5],  -- %6
      .call 5 [0] 0,  -- call (void)
      .pure (.const64 0x8#64) [],  -- %7
      .pure .add64 [7, 0],  -- %8
      .load .W32 false false 0,  -- %9
      .pure (.const64 0xc#64) [],  -- %10
      .pure .add64 [10, 0],  -- %11
      .pure .trunc64to32 [10],  -- %12
      .store .W32 1 0,  -- effect
      .pure (.const32 0x3#32) [],  -- %13
      .pure .sub32 [4, 0],  -- %14
      .pure .subFlags32 [5, 1]  -- %15
    ],
    term := .condBr (.flags .NE 0) 12 [15, 13, 12, 11, 14] 10 [15, 13, 12, 11, 14] }

-- Block 10 (%0=x19, %1=x21, %2=x20, %3=x22, %4=x23)
@[expose] def handle_compress_ir_10 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x10#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .load .W32 false false 0  -- %7
    ],
    term := .condBr (.neZero32 0) 12 [7, 6, 5, 4, 3] 11 [7, 6, 5, 4, 3] }

-- Block 11 (%0=x19, %1=x21, %2=x20, %3=x22, %4=x23)
@[expose] def handle_compress_ir_11 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %5
      .pure .or64 [0, 5],  -- %6
      .call 4 [0] 1,  -- %7
      .pure .trunc64to32 [0],  -- %8
      .pure (.const32 0xff#32) [],  -- %9
      .pure .and32 [1, 0],  -- %10
      .pure .andFlags32 [2, 1]  -- %11
    ],
    term := .condBr (.flags .NE 0) 18 [10, 9] 12 [11, 10, 9, 8, 7] }

-- Block 12 (%0=x19, %1=x21, %2=x20, %3=x22, %4=x23)
@[expose] def handle_compress_ir_12 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %5
      .pure .or64 [0, 5],  -- %6
      .call 1 [0] 1,  -- %7
      .pure (.const64 0x8#64) [],  -- %8
      .pure .add64 [8, 0],  -- %9
      .load .W32 false false 0,  -- %10
      .pure .trunc64to32 [3],  -- %11
      .pure (.const32 0xff#32) [],  -- %12
      .pure .and32 [1, 0],  -- %13
      .pure .trunc64to32 [12],  -- %14
      .pure .or32 [1, 0],  -- %15
      .pure (.const32 0x2#32) [],  -- %16
      .pure .sub32 [6, 0],  -- %17
      .pure .subFlags32 [7, 1],  -- %18
      .pure .zext32to64 [3],  -- %19
      .pure .zext32to64 [4]  -- %20
    ],
    term := .condBr (.flags .EQ 2) 14 [20, 1, 18, 17, 16] 13 [20, 17, 0, 18, 16] }

-- Block 13 (%0=x19, %1=x22, %2=x21, %3=x20, %4=x23)
@[expose] def handle_compress_ir_13 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x10#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .load .W32 false false 0  -- %7
    ],
    term := .condBr (.eqZero32 0) 16 [7, 6, 5, 4, 3] 14 [7, 5, 4, 6, 3] }

-- Block 14 (%0=x19, %1=x21, %2=x20, %3=x22, %4=x23)
@[expose] def handle_compress_ir_14 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x6c#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .load .X64 false true 0,  -- %7
      .pure .trunc64to32 [0],  -- %8
      .pure (.lsr64Imm 32) [1],  -- %9
      .pure .trunc64to32 [0],  -- %10
      .pure .sub32 [2, 0],  -- %11
      .pure .subFlags32 [3, 1]  -- %12
    ],
    term := .condBr (.flags .LT 0) 1 [12, 11, 10, 9, 8] 15 [12, 9, 11, 10, 8] }

-- Block 15 (%0=x19, %1=x22, %2=x21, %3=x20, %4=x23)
@[expose] def handle_compress_ir_15 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %5
      .pure (.const32 0x0#32) [],  -- %6
      .pure .or32 [1, 0],  -- %7
      .pure .zext32to64 [0]  -- %8
    ],
    term := .jump 17 [8, 0, 7, 6, 5, 4] }

-- Block 16 (%0=x19, %1=x22, %2=x21, %3=x20, %4=x23)
@[expose] def handle_compress_ir_16 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %5
      .pure .or64 [0, 5],  -- %6
      .call 3 [0] 0,  -- call (void)
      .pure (.const64 0x8#64) [],  -- %7
      .pure .add64 [7, 0],  -- %8
      .load .W32 false false 0,  -- %9
      .pure (.const32 0x4#32) [],  -- %10
      .pure .sub32 [1, 0],  -- %11
      .pure .subFlags32 [2, 1],  -- %12
      .pure (.const32 0x0#32) [],  -- %13
      .pure (.const32 0x0#32) [],  -- %14
      .pure (.csinc32 .NE) [1, 0, 2],  -- %15
      .pure .zext32to64 [0]  -- %16
    ],
    term := .jump 17 [16, 0, 15, 14, 13, 12] }

-- Block 17 (%0=x19, %1=x1, %2=x22, %3=x21, %4=x20, %5=x23)
@[expose] def handle_compress_ir_17 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %6
      .pure .or64 [0, 6],  -- %7
      .call 0 [0, 6] 0,  -- call (void)
      .pure (.const64 0xc#64) [],  -- %8
      .pure .add64 [8, 0],  -- %9
      .pure .trunc64to32 [7],  -- %10
      .store .W32 1 0  -- effect
    ],
    term := .jump 2 [10, 7, 6, 8, 5] }

-- Block 18 (%0=x21, %1=x20)
@[expose] def handle_compress_ir_18 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure .trunc64to32 [1],  -- %2
      .pure .trunc64to32 [1],  -- %3
      .pure .or32 [1, 0],  -- %4
      .pure (.const32 0xff#32) [],  -- %5
      .pure .and32 [1, 0],  -- %6
      .pure .andFlags32 [2, 1],  -- %7
      .pure (.const32 0x0#32) [],  -- %8
      .pure (.const32 0x0#32) [],  -- %9
      .pure (.csinc32 .EQ) [1, 0, 2],  -- %10
      .pure .zext32to64 [0]  -- %11
    ],
    term := .ret [0] }

@[expose] def handle_compressIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64],
    retTys := [.i64],
    allocas := [],
    blocks := (List.append [handle_compress_ir_0, handle_compress_ir_1, handle_compress_ir_2, handle_compress_ir_3, handle_compress_ir_4, handle_compress_ir_5, handle_compress_ir_6, handle_compress_ir_7, handle_compress_ir_8] [handle_compress_ir_9, handle_compress_ir_10, handle_compress_ir_11, handle_compress_ir_12, handle_compress_ir_13, handle_compress_ir_14, handle_compress_ir_15, handle_compress_ir_16, handle_compress_ir_17, handle_compress_ir_18]) }

private def handle_compressBlockOffs : List Nat := (List.append [0, 44, 56, 60, 68, 76, 104, 116, 124] [140, 164, 172, 188, 216, 224, 236, 244, 264, 280])

private def handle_compressChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  (List.append [([], handle_compress_blkBytes_0), ([], handle_compress_blkBytes_1), ([], handle_compress_blkBytes_2), ([], handle_compress_blkBytes_3), ([], handle_compress_blkBytes_4), ([], handle_compress_blkBytes_5), ([], handle_compress_blkBytes_6), ([], handle_compress_blkBytes_7), ([], handle_compress_blkBytes_8)] [([], handle_compress_blkBytes_9), ([], handle_compress_blkBytes_10), ([], handle_compress_blkBytes_11), ([], handle_compress_blkBytes_12), ([], handle_compress_blkBytes_13), ([], handle_compress_blkBytes_14), ([], handle_compress_blkBytes_15), ([], handle_compress_blkBytes_16), ([], handle_compress_blkBytes_17), ([], handle_compress_blkBytes_18)])

private def handle_compressTail : List (BitVec 8) := []

private theorem handle_compress_meta_ok :
    checkFnCertMeta handle_compressAtom handle_compressMachCFG handle_compressHints handle_compressIR handle_compressChunks handle_compressTail handle_compressBlockOffs = true := by
  decide +kernel

private theorem handle_compress_blk0_mach :
    checkFnMachBlockBytes handle_compressAtom.relocs handle_compress_blkBytes_0 handle_compress_blk_0 = true := by
  decide +kernel
private theorem handle_compress_blk0_lift :
    (liftFnBlockFast handle_compressBlockOffs handle_compressHints 0 handle_compress_blk_0 == some handle_compress_ir_0) = true := by
  decide +kernel
private theorem handle_compress_blk1_mach :
    checkFnMachBlockBytes handle_compressAtom.relocs handle_compress_blkBytes_1 handle_compress_blk_1 = true := by
  decide +kernel
private theorem handle_compress_blk1_lift :
    (liftFnBlockFast handle_compressBlockOffs handle_compressHints 1 handle_compress_blk_1 == some handle_compress_ir_1) = true := by
  decide +kernel
private theorem handle_compress_blk2_mach :
    checkFnMachBlockBytes handle_compressAtom.relocs handle_compress_blkBytes_2 handle_compress_blk_2 = true := by
  decide +kernel
private theorem handle_compress_blk2_lift :
    (liftFnBlockFast handle_compressBlockOffs handle_compressHints 2 handle_compress_blk_2 == some handle_compress_ir_2) = true := by
  decide +kernel
private theorem handle_compress_blk3_mach :
    checkFnMachBlockBytes handle_compressAtom.relocs handle_compress_blkBytes_3 handle_compress_blk_3 = true := by
  decide +kernel
private theorem handle_compress_blk3_lift :
    (liftFnBlockFast handle_compressBlockOffs handle_compressHints 3 handle_compress_blk_3 == some handle_compress_ir_3) = true := by
  decide +kernel
private theorem handle_compress_blk4_mach :
    checkFnMachBlockBytes handle_compressAtom.relocs handle_compress_blkBytes_4 handle_compress_blk_4 = true := by
  decide +kernel
private theorem handle_compress_blk4_lift :
    (liftFnBlockFast handle_compressBlockOffs handle_compressHints 4 handle_compress_blk_4 == some handle_compress_ir_4) = true := by
  decide +kernel
private theorem handle_compress_blk5_mach :
    checkFnMachBlockBytes handle_compressAtom.relocs handle_compress_blkBytes_5 handle_compress_blk_5 = true := by
  decide +kernel
private theorem handle_compress_blk5_lift :
    (liftFnBlockFast handle_compressBlockOffs handle_compressHints 5 handle_compress_blk_5 == some handle_compress_ir_5) = true := by
  decide +kernel
private theorem handle_compress_blk6_mach :
    checkFnMachBlockBytes handle_compressAtom.relocs handle_compress_blkBytes_6 handle_compress_blk_6 = true := by
  decide +kernel
private theorem handle_compress_blk6_lift :
    (liftFnBlockFast handle_compressBlockOffs handle_compressHints 6 handle_compress_blk_6 == some handle_compress_ir_6) = true := by
  decide +kernel
private theorem handle_compress_blk7_mach :
    checkFnMachBlockBytes handle_compressAtom.relocs handle_compress_blkBytes_7 handle_compress_blk_7 = true := by
  decide +kernel
private theorem handle_compress_blk7_lift :
    (liftFnBlockFast handle_compressBlockOffs handle_compressHints 7 handle_compress_blk_7 == some handle_compress_ir_7) = true := by
  decide +kernel
private theorem handle_compress_blk8_mach :
    checkFnMachBlockBytes handle_compressAtom.relocs handle_compress_blkBytes_8 handle_compress_blk_8 = true := by
  decide +kernel
private theorem handle_compress_blk8_lift :
    (liftFnBlockFast handle_compressBlockOffs handle_compressHints 8 handle_compress_blk_8 == some handle_compress_ir_8) = true := by
  decide +kernel
private theorem handle_compress_blk9_mach :
    checkFnMachBlockBytes handle_compressAtom.relocs handle_compress_blkBytes_9 handle_compress_blk_9 = true := by
  decide +kernel
private theorem handle_compress_blk9_lift :
    (liftFnBlockFast handle_compressBlockOffs handle_compressHints 9 handle_compress_blk_9 == some handle_compress_ir_9) = true := by
  decide +kernel
private theorem handle_compress_blk10_mach :
    checkFnMachBlockBytes handle_compressAtom.relocs handle_compress_blkBytes_10 handle_compress_blk_10 = true := by
  decide +kernel
private theorem handle_compress_blk10_lift :
    (liftFnBlockFast handle_compressBlockOffs handle_compressHints 10 handle_compress_blk_10 == some handle_compress_ir_10) = true := by
  decide +kernel
private theorem handle_compress_blk11_mach :
    checkFnMachBlockBytes handle_compressAtom.relocs handle_compress_blkBytes_11 handle_compress_blk_11 = true := by
  decide +kernel
private theorem handle_compress_blk11_lift :
    (liftFnBlockFast handle_compressBlockOffs handle_compressHints 11 handle_compress_blk_11 == some handle_compress_ir_11) = true := by
  decide +kernel
private theorem handle_compress_blk12_mach :
    checkFnMachBlockBytes handle_compressAtom.relocs handle_compress_blkBytes_12 handle_compress_blk_12 = true := by
  decide +kernel
private theorem handle_compress_blk12_lift :
    (liftFnBlockFast handle_compressBlockOffs handle_compressHints 12 handle_compress_blk_12 == some handle_compress_ir_12) = true := by
  decide +kernel
private theorem handle_compress_blk13_mach :
    checkFnMachBlockBytes handle_compressAtom.relocs handle_compress_blkBytes_13 handle_compress_blk_13 = true := by
  decide +kernel
private theorem handle_compress_blk13_lift :
    (liftFnBlockFast handle_compressBlockOffs handle_compressHints 13 handle_compress_blk_13 == some handle_compress_ir_13) = true := by
  decide +kernel
private theorem handle_compress_blk14_mach :
    checkFnMachBlockBytes handle_compressAtom.relocs handle_compress_blkBytes_14 handle_compress_blk_14 = true := by
  decide +kernel
private theorem handle_compress_blk14_lift :
    (liftFnBlockFast handle_compressBlockOffs handle_compressHints 14 handle_compress_blk_14 == some handle_compress_ir_14) = true := by
  decide +kernel
private theorem handle_compress_blk15_mach :
    checkFnMachBlockBytes handle_compressAtom.relocs handle_compress_blkBytes_15 handle_compress_blk_15 = true := by
  decide +kernel
private theorem handle_compress_blk15_lift :
    (liftFnBlockFast handle_compressBlockOffs handle_compressHints 15 handle_compress_blk_15 == some handle_compress_ir_15) = true := by
  decide +kernel
private theorem handle_compress_blk16_mach :
    checkFnMachBlockBytes handle_compressAtom.relocs handle_compress_blkBytes_16 handle_compress_blk_16 = true := by
  decide +kernel
private theorem handle_compress_blk16_lift :
    (liftFnBlockFast handle_compressBlockOffs handle_compressHints 16 handle_compress_blk_16 == some handle_compress_ir_16) = true := by
  decide +kernel
private theorem handle_compress_blk17_mach :
    checkFnMachBlockBytes handle_compressAtom.relocs handle_compress_blkBytes_17 handle_compress_blk_17 = true := by
  decide +kernel
private theorem handle_compress_blk17_lift :
    (liftFnBlockFast handle_compressBlockOffs handle_compressHints 17 handle_compress_blk_17 == some handle_compress_ir_17) = true := by
  decide +kernel
private theorem handle_compress_blk18_mach :
    checkFnMachBlockBytes handle_compressAtom.relocs handle_compress_blkBytes_18 handle_compress_blk_18 = true := by
  decide +kernel
private theorem handle_compress_blk18_lift :
    (liftFnBlockFast handle_compressBlockOffs handle_compressHints 18 handle_compress_blk_18 == some handle_compress_ir_18) = true := by
  decide +kernel

theorem handle_compress_decompiled :
    checkFnDecompiled handle_compressAtom handle_compressMachCFG handle_compressHints handle_compressIR = true :=
  checkFnDecompiled_of_perBlock handle_compressChunks handle_compressTail handle_compressBlockOffs handle_compress_meta_ok
    (ListForall2.append (.cons handle_compress_blk0_mach (.cons handle_compress_blk1_mach (.cons handle_compress_blk2_mach (.cons handle_compress_blk3_mach (.cons handle_compress_blk4_mach (.cons handle_compress_blk5_mach (.cons handle_compress_blk6_mach (.cons handle_compress_blk7_mach (.cons handle_compress_blk8_mach .nil))))))))) (.cons handle_compress_blk9_mach (.cons handle_compress_blk10_mach (.cons handle_compress_blk11_mach (.cons handle_compress_blk12_mach (.cons handle_compress_blk13_mach (.cons handle_compress_blk14_mach (.cons handle_compress_blk15_mach (.cons handle_compress_blk16_mach (.cons handle_compress_blk17_mach (.cons handle_compress_blk18_mach .nil)))))))))))
    (ListForall2.append_zipIdx 9 (.cons handle_compress_blk0_lift (.cons handle_compress_blk1_lift (.cons handle_compress_blk2_lift (.cons handle_compress_blk3_lift (.cons handle_compress_blk4_lift (.cons handle_compress_blk5_lift (.cons handle_compress_blk6_lift (.cons handle_compress_blk7_lift (.cons handle_compress_blk8_lift .nil))))))))) (.cons handle_compress_blk9_lift (.cons handle_compress_blk10_lift (.cons handle_compress_blk11_lift (.cons handle_compress_blk12_lift (.cons handle_compress_blk13_lift (.cons handle_compress_blk14_lift (.cons handle_compress_blk15_lift (.cons handle_compress_blk16_lift (.cons handle_compress_blk17_lift (.cons handle_compress_blk18_lift .nil)))))))))))

theorem handle_compress_all64 : handle_compressHints.allBlockIn64 = true := by
  decide +kernel

theorem handle_compress_relocs_eq : handle_compressAtom.relocs = [{ offset := 0x50, kind := .call26, target := .atom copy_output_until_stopAtomId 0, addend := 0 }, { offset := 0x80, kind := .call26, target := .atom isempty_RLAtomId 0, addend := 0 }, { offset := 0x90, kind := .call26, target := .atom prepare_new_blockAtomId 0, addend := 0 }, { offset := 0xb0, kind := .call26, target := .atom isempty_RLAtomId 0, addend := 0 }, { offset := 0xc0, kind := .call26, target := .atom copy_input_until_stopAtomId 0, addend := 0 }, { offset := 0xf8, kind := .call26, target := .atom flush_RLAtomId 0, addend := 0 }, { offset := 0x10c, kind := .call26, target := .sym "BZ2_compressBlock" false, addend := 0 }] := rfl

-- Call/tail-call relocation offsets by target:
--   .atom copy_input_until_stopAtomId 0 => [0xc0]
--   .atom copy_output_until_stopAtomId 0 => [0x50]
--   .atom flush_RLAtomId 0 => [0xf8]
--   .atom isempty_RLAtomId 0 => [0x80, 0xb0]
--   .atom prepare_new_blockAtomId 0 => [0x90]
--   .sym "BZ2_compressBlock" false => [0x10c]
theorem handle_compress_noVen (pl : LinkPlacement) {sym : TargetRef}
    (hven : ∀ off ∈ [0x50, 0x80, 0x90, 0xb0, 0xc0, 0xf8, 0x10c], pl.veneerAt handle_compressAtom.id off = none) :
    ∀ r ∈ handle_compressAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt handle_compressAtom.id r.offset = none := by
  intro r hr hkind _
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hall : (handle_compressAtom.relocs.all fun r =>
      !(r.kind == .call26 || r.kind == .jump26) || ([0x50, 0x80, 0x90, 0xb0, 0xc0, 0xf8, 0x10c].contains r.offset)) = true := by
    decide +kernel
  have hmem := List.all_eq_true.mp hall r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h] at hnot
  · exact hcon

theorem handle_compress_noVen_at (pl : LinkPlacement) {sym : TargetRef} (offs : List Nat)
    (hven : ∀ off ∈ offs, pl.veneerAt handle_compressAtom.id off = none)
    (hoffs : (handle_compressAtom.relocs.all fun r =>
      !((r.kind == .call26 || r.kind == .jump26) && (r.target == sym)) || offs.contains r.offset) = true := by decide +kernel) :
    ∀ r ∈ handle_compressAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt handle_compressAtom.id r.offset = none := by
  intro r hr hkind hsym
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hmem := List.all_eq_true.mp hoffs r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h, hsym] at hnot
  · exact hcon

end Bzip2ProofLib.Decomp.handle_compress
