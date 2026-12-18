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
# Decompiled `LowIR` + Translation Certificate for `bzclose` (`.text.BZ2_bzclose`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Bzip2ProofLib.Decomp.BZ2_bzclose

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift Bzip2ProofLib.Atoms.Bzlib

-- SymId 0: BZ2_bzReadClose (2 args -> 0 rets)
-- SymId 1: BZ2_bzWriteClose (5 args -> 0 rets)
-- SymId 2: fclose (1 args -> 1 rets)
-- SymId 3: stdin (0 args -> 0 rets)
-- SymId 4: stdout (0 args -> 0 rets)

private def bzclose_blkBytes_0 : List (BitVec 8) :=
  [0x00#8, 0x05#8, 0x00#8, 0xb4#8]

@[expose] def bzclose_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 0#5) 0xa0#64 } }

private def bzclose_blkBytes_1 : List (BitVec 8) :=
  [0xff#8, 0xc3#8, 0x00#8, 0xd1#8, 0x88#8, 0x72#8, 0x82#8, 0x52#8, 0xfd#8, 0x7b#8, 0x01#8, 0xa9#8, 0xfd#8, 0x43#8, 0x00#8, 0x91#8, 0xf4#8, 0x4f#8, 0x02#8, 0xa9#8, 0x08#8, 0x68#8, 0x68#8, 0x38#8, 0x13#8, 0x00#8, 0x40#8, 0xf9#8, 0xf4#8, 0x03#8, 0x00#8, 0xaa#8, 0xa0#8, 0x13#8, 0x00#8, 0xd1#8, 0xe8#8, 0x01#8, 0x00#8, 0x34#8]

@[expose] def bzclose_blk_1 : FnMachBlock :=
  { startOff := 4,
    insts := [
      { inst := .addSubImm .W64 .SUB (.sp) (.sp) 48#12 false },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x1394#16 0 },
      { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.Offset (.sp) 0x10#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 29#5) (.sp) 16#12 false },
      { inst := .stp .W64 (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x20#64) },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.RegOffset (.gpr 0#5) (.gpr 8#5) .UXTX 0) },
      { inst := .ldr .W64 .X64 false (.gpr 19#5) (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 20#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .addSubImm .W64 .SUB (.gpr 0#5) (.gpr 29#5) 4#12 false }
    ],
    term := some { inst := .cbz .W32 false (.gpr 8#5) 0x3c#64 } }

private def bzclose_blkBytes_2 : List (BitVec 8) :=
  [0xe1#8, 0x03#8, 0x14#8, 0xaa#8, 0xe2#8, 0x03#8, 0x1f#8, 0x2a#8, 0xe3#8, 0x03#8, 0x1f#8, 0xaa#8, 0xe4#8, 0x03#8, 0x1f#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xa8#8, 0xc3#8, 0x5f#8, 0xb8#8, 0x48#8, 0x01#8, 0x00#8, 0x34#8]

@[expose] def bzclose_blk_2 : FnMachBlock :=
  { startOff := 44,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 2#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 3#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 4#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym "BZ2_bzWriteClose" false) 5 0 },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffffc#64) }
    ],
    term := some { inst := .cbz .W32 false (.gpr 8#5) 0x28#64 } }

private def bzclose_blkBytes_3 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x1f#8, 0xaa#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0xe3#8, 0x03#8, 0x1f#8, 0xaa#8, 0xe4#8, 0x03#8, 0x1f#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x03#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def bzclose_blk_3 : FnMachBlock :=
  { startOff := 72,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 3#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 4#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym "BZ2_bzWriteClose" false) 5 0 }
    ],
    term := some { inst := .b 0xc#64 } }

private def bzclose_blkBytes_4 : List (BitVec 8) :=
  [0xe1#8, 0x03#8, 0x14#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8]

@[expose] def bzclose_blk_4 : FnMachBlock :=
  { startOff := 100,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym "BZ2_bzReadClose" false) 2 0 }
    ],
    term := none }

private def bzclose_blkBytes_5 : List (BitVec 8) :=
  [0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x40#8, 0xf9#8, 0x7f#8, 0x02#8, 0x08#8, 0xeb#8, 0xe0#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def bzclose_blk_5 : FnMachBlock :=
  { startOff := 108,
    insts := [
      { inst := .adr true (.gpr 8#5) 0x0#64, reloc := .adrpPage 3 (.sym "stdin" false) (0) (.gpr 8#5) },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 8#5) 0x0#64), reloc := .ldstLo12 3 (.sym "stdin" false) (0) .ldst64Lo12 },
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 19#5) (.gpr 8#5) .LSL 0 }
    ],
    term := some { inst := .bCond .EQ 0x1c#64 } }

private def bzclose_blkBytes_6 : List (BitVec 8) :=
  [0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x40#8, 0xf9#8, 0x7f#8, 0x02#8, 0x08#8, 0xeb#8, 0x60#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def bzclose_blk_6 : FnMachBlock :=
  { startOff := 124,
    insts := [
      { inst := .adr true (.gpr 8#5) 0x0#64, reloc := .adrpPage 4 (.sym "stdout" false) (0) (.gpr 8#5) },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 8#5) 0x0#64), reloc := .ldstLo12 4 (.sym "stdout" false) (0) .ldst64Lo12 },
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 19#5) (.gpr 8#5) .LSL 0 }
    ],
    term := some { inst := .bCond .EQ 0xc#64 } }

private def bzclose_blkBytes_7 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8]

@[expose] def bzclose_blk_7 : FnMachBlock :=
  { startOff := 140,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 2 (.sym "fclose" false) 1 1 }
    ],
    term := none }

private def bzclose_blkBytes_8 : List (BitVec 8) :=
  [0xf4#8, 0x4f#8, 0x42#8, 0xa9#8, 0xfd#8, 0x7b#8, 0x41#8, 0xa9#8, 0xff#8, 0xc3#8, 0x00#8, 0x91#8]

@[expose] def bzclose_blk_8 : FnMachBlock :=
  { startOff := 148,
    insts := [
      { inst := .ldp .W64 false (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x20#64) },
      { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.Offset (.sp) 0x10#64) },
      { inst := .addSubImm .W64 .ADD (.sp) (.sp) 48#12 false }
    ],
    term := none }

private def bzclose_blkBytes_9 : List (BitVec 8) :=
  [0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def bzclose_blk_9 : FnMachBlock :=
  { startOff := 160,
    insts := [
    ],
    term := some { inst := .ret (.gpr 30#5) } }

@[expose] def bzcloseMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [(.sym "BZ2_bzReadClose" false, 2, 0), (.sym "BZ2_bzWriteClose" false, 5, 0), (.sym "fclose" false, 1, 1), (.sym "stdin" false, 0, 0), (.sym "stdout" false, 0, 0)],
    blocks := [bzclose_blk_0, bzclose_blk_1, bzclose_blk_2, bzclose_blk_3, bzclose_blk_4, bzclose_blk_5, bzclose_blk_6, bzclose_blk_7, bzclose_blk_8, bzclose_blk_9] }

@[expose] def bzcloseHints : FnHints :=
  { layout := {
      frameSize := 48,
      maxCalleeStack := 0,
      regions := [.pad 0 12, .alloca 0 12 4, .slot 0 16 8, .slot 1 24 8, .slot 2 32 8, .slot 3 40 8] },
    blockIns := [
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false },
      { spOff := (-48), symLocs := [(.gpr 0#5, .entrySp (-36)), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .entrySp (-32)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x20), (.slot 3, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
      { spOff := (-48), symLocs := [(.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x20), (.slot 3, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
      { spOff := (-48), symLocs := [(.gpr 0#5, .entrySp (-36)), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x20), (.slot 3, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
      { spOff := (-48), symLocs := [(.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x20), (.slot 3, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64)], hasFlags := false },
      { spOff := (-48), symLocs := [(.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x20), (.slot 3, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64)], hasFlags := false },
      { spOff := (-48), symLocs := [(.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x20), (.slot 3, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64)], hasFlags := false },
      { spOff := (-48), symLocs := [(.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x20), (.slot 3, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false }
    ],
    retRegs := [(.gpr 0#5, .i64)] }

-- Block 0 (%0=x0)
@[expose] def bzclose_ir_0 : BasicBlock :=
  { params := [.i64],
    ops := [
    ],
    term := .condBr (.eqZero64 0) 9 [0] 1 [0] }

-- Block 1 (%0=x0)
@[expose] def bzclose_ir_1 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const32 0x1394#32) [],  -- %1
      .pure .zext32to64 [0],  -- %2
      .pure .add64 [2, 0],  -- %3
      .load .B8 false false 0,  -- %4
      .load .X64 false true 4,  -- %5
      .pure (.const64 0x0#64) [],  -- %6
      .pure .or64 [0, 6]  -- %7
    ],
    term := .condBr (.eqZero32 3) 4 [0, 2] 2 [0, 2] }

-- Block 2 (%0=x20, %1=x19)
@[expose] def bzclose_ir_2 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %2
      .pure .or64 [0, 2],  -- %3
      .pure (.const32 0x0#32) [],  -- %4
      .pure (.const32 0x0#32) [],  -- %5
      .pure .or32 [1, 0],  -- %6
      .pure (.const64 0x0#64) [],  -- %7
      .pure (.const64 0x0#64) [],  -- %8
      .pure .or64 [1, 0],  -- %9
      .pure (.const64 0x0#64) [],  -- %10
      .pure (.const64 0x0#64) [],  -- %11
      .pure .or64 [1, 0],  -- %12
      .pure (.allocaAddr 0 0) [],  -- %13
      .pure .zext32to64 [7],  -- %14
      .call 1 [1, 11, 0, 5, 2] 0,  -- call (void)
      .pure (.allocaAddr 0 4) [],  -- %15
      .pure (.const64 0xfffffffffffffffc#64) [],  -- %16
      .pure .add64 [1, 0],  -- %17
      .load .W32 false false 0  -- %18
    ],
    term := .condBr (.eqZero32 0) 5 [17] 3 [18, 17] }

-- Block 3 (%0=x20, %1=x19)
@[expose] def bzclose_ir_3 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %2
      .pure (.const64 0x0#64) [],  -- %3
      .pure .or64 [1, 0],  -- %4
      .pure (.const64 0x0#64) [],  -- %5
      .pure .or64 [0, 5],  -- %6
      .pure (.const32 0x1#32) [],  -- %7
      .pure (.const64 0x0#64) [],  -- %8
      .pure (.const64 0x0#64) [],  -- %9
      .pure .or64 [1, 0],  -- %10
      .pure (.const64 0x0#64) [],  -- %11
      .pure (.const64 0x0#64) [],  -- %12
      .pure .or64 [1, 0],  -- %13
      .pure .zext32to64 [6],  -- %14
      .call 1 [10, 8, 0, 4, 1] 0  -- call (void)
    ],
    term := .jump 5 [13] }

-- Block 4 (%0=x20, %1=x19)
@[expose] def bzclose_ir_4 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %2
      .pure .or64 [0, 2],  -- %3
      .pure (.allocaAddr 0 0) [],  -- %4
      .call 0 [0, 1] 0  -- call (void)
    ],
    term := .jump 5 [3] }

-- Block 5 (%0=x19)
@[expose] def bzclose_ir_5 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.symAddr 3 0) [],  -- %1
      .load .X64 false true 0,  -- %2
      .pure .sub64 [2, 0],  -- %3
      .pure .subFlags64 [3, 1],  -- %4
      .undef64  -- %5
    ],
    term := .condBr (.flags .EQ 1) 8 [0] 6 [5] }

-- Block 6 (%0=x19)
@[expose] def bzclose_ir_6 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.symAddr 4 0) [],  -- %1
      .load .X64 false true 0,  -- %2
      .pure .sub64 [2, 0],  -- %3
      .pure .subFlags64 [3, 1],  -- %4
      .undef64  -- %5
    ],
    term := .condBr (.flags .EQ 1) 8 [0] 7 [5] }

-- Block 7 (%0=x19)
@[expose] def bzclose_ir_7 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %1
      .pure .or64 [0, 1],  -- %2
      .call 2 [0] 1  -- %3
    ],
    term := .jump 8 [0] }

-- Block 8 (%0=x0)
@[expose] def bzclose_ir_8 : BasicBlock :=
  { params := [.i64],
    ops := [
    ],
    term := .jump 9 [0] }

-- Block 9 (%0=x0)
@[expose] def bzclose_ir_9 : BasicBlock :=
  { params := [.i64],
    ops := [
    ],
    term := .ret [0] }

@[expose] def bzcloseIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64],
    retTys := [.i64],
    allocas := [4],
    blocks := [bzclose_ir_0, bzclose_ir_1, bzclose_ir_2, bzclose_ir_3, bzclose_ir_4, bzclose_ir_5, bzclose_ir_6, bzclose_ir_7, bzclose_ir_8, bzclose_ir_9] }

private def bzcloseBlockOffs : List Nat := [0, 4, 44, 72, 100, 108, 124, 140, 148, 160]

private def bzcloseChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  [([], bzclose_blkBytes_0), ([], bzclose_blkBytes_1), ([], bzclose_blkBytes_2), ([], bzclose_blkBytes_3), ([], bzclose_blkBytes_4), ([], bzclose_blkBytes_5), ([], bzclose_blkBytes_6), ([], bzclose_blkBytes_7), ([], bzclose_blkBytes_8), ([], bzclose_blkBytes_9)]

private def bzcloseTail : List (BitVec 8) := []

private theorem bzclose_meta_ok :
    checkFnCertMeta bZ2_bzcloseAtom bzcloseMachCFG bzcloseHints bzcloseIR bzcloseChunks bzcloseTail bzcloseBlockOffs = true := by
  decide +kernel

private theorem bzclose_blk0_mach :
    checkFnMachBlockBytes bZ2_bzcloseAtom.relocs bzclose_blkBytes_0 bzclose_blk_0 = true := by
  decide +kernel
private theorem bzclose_blk0_lift :
    (liftFnBlockFast bzcloseBlockOffs bzcloseHints 0 bzclose_blk_0 == some bzclose_ir_0) = true := by
  decide +kernel
private theorem bzclose_blk1_mach :
    checkFnMachBlockBytes bZ2_bzcloseAtom.relocs bzclose_blkBytes_1 bzclose_blk_1 = true := by
  decide +kernel
private theorem bzclose_blk1_lift :
    (liftFnBlockFast bzcloseBlockOffs bzcloseHints 1 bzclose_blk_1 == some bzclose_ir_1) = true := by
  decide +kernel
private theorem bzclose_blk2_mach :
    checkFnMachBlockBytes bZ2_bzcloseAtom.relocs bzclose_blkBytes_2 bzclose_blk_2 = true := by
  decide +kernel
private theorem bzclose_blk2_lift :
    (liftFnBlockFast bzcloseBlockOffs bzcloseHints 2 bzclose_blk_2 == some bzclose_ir_2) = true := by
  decide +kernel
private theorem bzclose_blk3_mach :
    checkFnMachBlockBytes bZ2_bzcloseAtom.relocs bzclose_blkBytes_3 bzclose_blk_3 = true := by
  decide +kernel
private theorem bzclose_blk3_lift :
    (liftFnBlockFast bzcloseBlockOffs bzcloseHints 3 bzclose_blk_3 == some bzclose_ir_3) = true := by
  decide +kernel
private theorem bzclose_blk4_mach :
    checkFnMachBlockBytes bZ2_bzcloseAtom.relocs bzclose_blkBytes_4 bzclose_blk_4 = true := by
  decide +kernel
private theorem bzclose_blk4_lift :
    (liftFnBlockFast bzcloseBlockOffs bzcloseHints 4 bzclose_blk_4 == some bzclose_ir_4) = true := by
  decide +kernel
private theorem bzclose_blk5_mach :
    checkFnMachBlockBytes bZ2_bzcloseAtom.relocs bzclose_blkBytes_5 bzclose_blk_5 = true := by
  decide +kernel
private theorem bzclose_blk5_lift :
    (liftFnBlockFast bzcloseBlockOffs bzcloseHints 5 bzclose_blk_5 == some bzclose_ir_5) = true := by
  decide +kernel
private theorem bzclose_blk6_mach :
    checkFnMachBlockBytes bZ2_bzcloseAtom.relocs bzclose_blkBytes_6 bzclose_blk_6 = true := by
  decide +kernel
private theorem bzclose_blk6_lift :
    (liftFnBlockFast bzcloseBlockOffs bzcloseHints 6 bzclose_blk_6 == some bzclose_ir_6) = true := by
  decide +kernel
private theorem bzclose_blk7_mach :
    checkFnMachBlockBytes bZ2_bzcloseAtom.relocs bzclose_blkBytes_7 bzclose_blk_7 = true := by
  decide +kernel
private theorem bzclose_blk7_lift :
    (liftFnBlockFast bzcloseBlockOffs bzcloseHints 7 bzclose_blk_7 == some bzclose_ir_7) = true := by
  decide +kernel
private theorem bzclose_blk8_mach :
    checkFnMachBlockBytes bZ2_bzcloseAtom.relocs bzclose_blkBytes_8 bzclose_blk_8 = true := by
  decide +kernel
private theorem bzclose_blk8_lift :
    (liftFnBlockFast bzcloseBlockOffs bzcloseHints 8 bzclose_blk_8 == some bzclose_ir_8) = true := by
  decide +kernel
private theorem bzclose_blk9_mach :
    checkFnMachBlockBytes bZ2_bzcloseAtom.relocs bzclose_blkBytes_9 bzclose_blk_9 = true := by
  decide +kernel
private theorem bzclose_blk9_lift :
    (liftFnBlockFast bzcloseBlockOffs bzcloseHints 9 bzclose_blk_9 == some bzclose_ir_9) = true := by
  decide +kernel

theorem bzclose_decompiled :
    checkFnDecompiled bZ2_bzcloseAtom bzcloseMachCFG bzcloseHints bzcloseIR = true :=
  checkFnDecompiled_of_perBlock bzcloseChunks bzcloseTail bzcloseBlockOffs bzclose_meta_ok
    (.cons bzclose_blk0_mach (.cons bzclose_blk1_mach (.cons bzclose_blk2_mach (.cons bzclose_blk3_mach (.cons bzclose_blk4_mach (.cons bzclose_blk5_mach (.cons bzclose_blk6_mach (.cons bzclose_blk7_mach (.cons bzclose_blk8_mach (.cons bzclose_blk9_mach .nil))))))))))
    (.cons bzclose_blk0_lift (.cons bzclose_blk1_lift (.cons bzclose_blk2_lift (.cons bzclose_blk3_lift (.cons bzclose_blk4_lift (.cons bzclose_blk5_lift (.cons bzclose_blk6_lift (.cons bzclose_blk7_lift (.cons bzclose_blk8_lift (.cons bzclose_blk9_lift .nil))))))))))

theorem bzclose_all64 : bzcloseHints.allBlockIn64 = true := by
  decide +kernel

theorem bzclose_relocs_eq : bZ2_bzcloseAtom.relocs = [{ offset := 0x3c, kind := .call26, target := .sym "BZ2_bzWriteClose" false, addend := 0 }, { offset := 0x5c, kind := .call26, target := .sym "BZ2_bzWriteClose" false, addend := 0 }, { offset := 0x68, kind := .call26, target := .sym "BZ2_bzReadClose" false, addend := 0 }, { offset := 0x6c, kind := .adrpHi21, target := .sym "stdin" false, addend := 0 }, { offset := 0x70, kind := .ldst64Lo12, target := .sym "stdin" false, addend := 0 }, { offset := 0x7c, kind := .adrpHi21, target := .sym "stdout" false, addend := 0 }, { offset := 0x80, kind := .ldst64Lo12, target := .sym "stdout" false, addend := 0 }, { offset := 0x90, kind := .call26, target := .sym "fclose" false, addend := 0 }] := rfl

-- Call/tail-call relocation offsets by target:
--   .sym "BZ2_bzReadClose" false => [0x68]
--   .sym "BZ2_bzWriteClose" false => [0x3c, 0x5c]
--   .sym "fclose" false => [0x90]
theorem bzclose_noVen (pl : LinkPlacement) {sym : TargetRef}
    (hven : ∀ off ∈ [0x3c, 0x5c, 0x68, 0x90], pl.veneerAt bZ2_bzcloseAtom.id off = none) :
    ∀ r ∈ bZ2_bzcloseAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt bZ2_bzcloseAtom.id r.offset = none := by
  intro r hr hkind _
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hall : (bZ2_bzcloseAtom.relocs.all fun r =>
      !(r.kind == .call26 || r.kind == .jump26) || ([0x3c, 0x5c, 0x68, 0x90].contains r.offset)) = true := by
    decide +kernel
  have hmem := List.all_eq_true.mp hall r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h] at hnot
  · exact hcon

theorem bzclose_noVen_at (pl : LinkPlacement) {sym : TargetRef} (offs : List Nat)
    (hven : ∀ off ∈ offs, pl.veneerAt bZ2_bzcloseAtom.id off = none)
    (hoffs : (bZ2_bzcloseAtom.relocs.all fun r =>
      !((r.kind == .call26 || r.kind == .jump26) && (r.target == sym)) || offs.contains r.offset) = true := by decide +kernel) :
    ∀ r ∈ bZ2_bzcloseAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt bZ2_bzcloseAtom.id r.offset = none := by
  intro r hr hkind hsym
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hmem := List.all_eq_true.mp hoffs r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h, hsym] at hnot
  · exact hcon

end Bzip2ProofLib.Decomp.BZ2_bzclose
