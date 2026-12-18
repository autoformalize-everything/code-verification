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
# Decompiled `LowIR` + Translation Certificate for `bzReadClose` (`.text.BZ2_bzReadClose`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Bzip2ProofLib.Decomp.BZ2_bzReadClose

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift Bzip2ProofLib.Atoms.Bzlib

-- SymId 0: BZ2_bzDecompressEnd (1 args -> 1 rets)
-- SymId 1: free (1 args -> 0 rets)

private def bzReadClose_blkBytes_0 : List (BitVec 8) :=
  [0x28#8, 0x04#8, 0x40#8, 0x91#8, 0x20#8, 0x01#8, 0x00#8, 0xb4#8]

@[expose] def bzReadClose_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.gpr 1#5) 1#12 true }
    ],
    term := some { inst := .cbz .W64 false (.gpr 0#5) 0x24#64 } }

private def bzReadClose_blkBytes_1 : List (BitVec 8) :=
  [0x1f#8, 0x00#8, 0x00#8, 0xb9#8, 0xa1#8, 0x01#8, 0x00#8, 0xb4#8]

@[expose] def bzReadClose_blk_1 : FnMachBlock :=
  { startOff := 8,
    insts := [
      { inst := .str .W32 (.xzr) (.Offset (.gpr 0#5) 0x0#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 1#5) 0x34#64 } }

private def bzReadClose_blkBytes_2 : List (BitVec 8) :=
  [0x09#8, 0x51#8, 0x4e#8, 0x39#8, 0x3f#8, 0xe8#8, 0x13#8, 0xb9#8, 0x69#8, 0x01#8, 0x00#8, 0x34#8]

@[expose] def bzReadClose_blk_2 : FnMachBlock :=
  { startOff := 16,
    insts := [
      { inst := .ldr .W32 .B8 false (.gpr 9#5) (.Offset (.gpr 8#5) 0x394#64) },
      { inst := .str .W32 (.xzr) (.Offset (.gpr 1#5) 0x13e8#64) }
    ],
    term := some { inst := .cbz .W32 false (.gpr 9#5) 0x2c#64 } }

private def bzReadClose_blkBytes_3 : List (BitVec 8) :=
  [0x08#8, 0x00#8, 0x80#8, 0x12#8, 0x08#8, 0x00#8, 0x00#8, 0xb9#8, 0x05#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def bzReadClose_blk_3 : FnMachBlock :=
  { startOff := 28,
    insts := [
      { inst := .moveWide .W32 .MOVN (.gpr 8#5) 0x0#16 0 },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 0#5) 0x0#64) }
    ],
    term := some { inst := .b 0x14#64 } }

private def bzReadClose_blkBytes_4 : List (BitVec 8) :=
  [0xc1#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def bzReadClose_blk_4 : FnMachBlock :=
  { startOff := 40,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 1#5) 0x18#64 } }

private def bzReadClose_blkBytes_5 : List (BitVec 8) :=
  [0x09#8, 0x51#8, 0x4e#8, 0x39#8, 0x3f#8, 0xe8#8, 0x13#8, 0xb9#8, 0x89#8, 0x00#8, 0x00#8, 0x34#8]

@[expose] def bzReadClose_blk_5 : FnMachBlock :=
  { startOff := 44,
    insts := [
      { inst := .ldr .W32 .B8 false (.gpr 9#5) (.Offset (.gpr 8#5) 0x394#64) },
      { inst := .str .W32 (.xzr) (.Offset (.gpr 1#5) 0x13e8#64) }
    ],
    term := some { inst := .cbz .W32 false (.gpr 9#5) 0x10#64 } }

private def bzReadClose_blkBytes_6 : List (BitVec 8) :=
  [0x08#8, 0x00#8, 0x80#8, 0x12#8, 0x28#8, 0xe8#8, 0x13#8, 0xb9#8]

@[expose] def bzReadClose_blk_6 : FnMachBlock :=
  { startOff := 56,
    insts := [
      { inst := .moveWide .W32 .MOVN (.gpr 8#5) 0x0#16 0 },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 1#5) 0x13e8#64) }
    ],
    term := none }

private def bzReadClose_blkBytes_7 : List (BitVec 8) :=
  [0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def bzReadClose_blk_7 : FnMachBlock :=
  { startOff := 64,
    insts := [
    ],
    term := some { inst := .ret (.gpr 30#5) } }

private def bzReadClose_blkBytes_8 : List (BitVec 8) :=
  [0x08#8, 0xb1#8, 0x4f#8, 0x39#8, 0x68#8, 0x01#8, 0x00#8, 0x34#8]

@[expose] def bzReadClose_blk_8 : FnMachBlock :=
  { startOff := 68,
    insts := [
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.Offset (.gpr 8#5) 0x3ec#64) }
    ],
    term := some { inst := .cbz .W32 false (.gpr 8#5) 0x2c#64 } }

private def bzReadClose_blkBytes_9 : List (BitVec 8) :=
  [0xfd#8, 0x7b#8, 0xbe#8, 0xa9#8, 0x08#8, 0x73#8, 0x82#8, 0x52#8, 0xf3#8, 0x0b#8, 0x00#8, 0xf9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0x20#8, 0x00#8, 0x08#8, 0x8b#8, 0xf3#8, 0x03#8, 0x01#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe1#8, 0x03#8, 0x13#8, 0xaa#8, 0xf3#8, 0x0b#8, 0x40#8, 0xf9#8, 0xfd#8, 0x7b#8, 0xc2#8, 0xa8#8]

@[expose] def bzReadClose_blk_9 : FnMachBlock :=
  { startOff := 76,
    insts := [
      { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex (.sp) 0xffffffffffffffe0#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x1398#16 0 },
      { inst := .str .X64 (.gpr 19#5) (.Offset (.sp) 0x10#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 29#5) (.sp) 0#12 false },
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 1#5) (.gpr 8#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 19#5) (.xzr) (.gpr 1#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym "BZ2_bzDecompressEnd" false) 1 1 },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .ldr .W64 .X64 false (.gpr 19#5) (.Offset (.sp) 0x10#64) },
      { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex (.sp) 0x20#64) }
    ],
    term := none }

private def bzReadClose_blkBytes_10 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x01#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def bzReadClose_blk_10 : FnMachBlock :=
  { startOff := 116,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 1#5) .LSL 0 }
    ],
    term := some { inst := .b 0x0#64, reloc := .jump26 1 (.sym "free" false) 1 } }

@[expose] def bzReadCloseMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [(.sym "BZ2_bzDecompressEnd" false, 1, 1), (.sym "free" false, 1, 0)],
    blocks := [bzReadClose_blk_0, bzReadClose_blk_1, bzReadClose_blk_2, bzReadClose_blk_3, bzReadClose_blk_4, bzReadClose_blk_5, bzReadClose_blk_6, bzReadClose_blk_7, bzReadClose_blk_8, bzReadClose_blk_9, bzReadClose_blk_10] }

@[expose] def bzReadCloseHints : FnHints :=
  { layout := {
      frameSize := 32,
      maxCalleeStack := 0,
      regions := [.slot 0 0 8, .slot 1 8 8, .slot 2 16 8, .pad 24 8] },
    blockIns := [
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 1#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 1#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 1#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 1#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 1#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 1#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 1#5, .i64)], hasFlags := false }
    ],
    retRegs := [] }

-- Block 0 (%0=x0, %1=x1)
@[expose] def bzReadClose_ir_0 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x1000#64) [],  -- %2
      .pure .add64 [1, 0]  -- %3
    ],
    term := .condBr (.eqZero64 3) 4 [2, 0] 1 [3, 2, 0] }

-- Block 1 (%0=x0, %1=x1, %2=x8)
@[expose] def bzReadClose_ir_1 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %3
      .store .W32 3 0  -- effect
    ],
    term := .condBr (.eqZero64 2) 7 [] 2 [1, 2, 3] }

-- Block 2 (%0=x8, %1=x1, %2=x0)
@[expose] def bzReadClose_ir_2 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0x394#64) [],  -- %3
      .pure .add64 [3, 0],  -- %4
      .load .B8 false false 0,  -- %5
      .pure (.const64 0x13e8#64) [],  -- %6
      .pure .add64 [5, 0],  -- %7
      .pure (.const32 0x0#32) [],  -- %8
      .store .W32 1 0  -- effect
    ],
    term := .condBr (.eqZero32 3) 8 [8, 7] 3 [6, 7] }

-- Block 3 (%0=x0, %1=x1)
@[expose] def bzReadClose_ir_3 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const32 0xffffffff#32) [],  -- %2
      .store .W32 2 0  -- effect
    ],
    term := .jump 6 [1] }

-- Block 4 (%0=x1, %1=x8)
@[expose] def bzReadClose_ir_4 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 1) 7 [] 5 [0, 1] }

-- Block 5 (%0=x8, %1=x1)
@[expose] def bzReadClose_ir_5 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x394#64) [],  -- %2
      .pure .add64 [2, 0],  -- %3
      .load .B8 false false 0,  -- %4
      .pure (.const64 0x13e8#64) [],  -- %5
      .pure .add64 [4, 0],  -- %6
      .pure (.const32 0x0#32) [],  -- %7
      .store .W32 1 0  -- effect
    ],
    term := .condBr (.eqZero32 3) 8 [7, 6] 6 [6] }

-- Block 6 (%0=x1)
@[expose] def bzReadClose_ir_6 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const32 0xffffffff#32) [],  -- %1
      .pure (.const64 0x13e8#64) [],  -- %2
      .pure .add64 [2, 0],  -- %3
      .store .W32 0 2  -- effect
    ],
    term := .jump 7 [] }

-- Block 7 (no params)
@[expose] def bzReadClose_ir_7 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .ret [] }

-- Block 8 (%0=x8, %1=x1)
@[expose] def bzReadClose_ir_8 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x3ec#64) [],  -- %2
      .pure .add64 [2, 0],  -- %3
      .load .B8 false false 0  -- %4
    ],
    term := .condBr (.eqZero32 0) 10 [3] 9 [3] }

-- Block 9 (%0=x1)
@[expose] def bzReadClose_ir_9 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const32 0x1398#32) [],  -- %1
      .pure .zext32to64 [0],  -- %2
      .pure .add64 [2, 0],  -- %3
      .pure (.const64 0x0#64) [],  -- %4
      .pure .or64 [0, 4],  -- %5
      .call 0 [2] 1,  -- %6
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [0, 2]  -- %8
    ],
    term := .jump 10 [0] }

-- Block 10 (%0=x1)
@[expose] def bzReadClose_ir_10 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %1
      .pure .or64 [0, 1]  -- %2
    ],
    term := .tailCall 1 [0] }

@[expose] def bzReadCloseIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64, .i64],
    retTys := [],
    allocas := [],
    blocks := [bzReadClose_ir_0, bzReadClose_ir_1, bzReadClose_ir_2, bzReadClose_ir_3, bzReadClose_ir_4, bzReadClose_ir_5, bzReadClose_ir_6, bzReadClose_ir_7, bzReadClose_ir_8, bzReadClose_ir_9, bzReadClose_ir_10] }

private def bzReadCloseBlockOffs : List Nat := [0, 8, 16, 28, 40, 44, 56, 64, 68, 76, 116]

private def bzReadCloseChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  [([], bzReadClose_blkBytes_0), ([], bzReadClose_blkBytes_1), ([], bzReadClose_blkBytes_2), ([], bzReadClose_blkBytes_3), ([], bzReadClose_blkBytes_4), ([], bzReadClose_blkBytes_5), ([], bzReadClose_blkBytes_6), ([], bzReadClose_blkBytes_7), ([], bzReadClose_blkBytes_8), ([], bzReadClose_blkBytes_9), ([], bzReadClose_blkBytes_10)]

private def bzReadCloseTail : List (BitVec 8) := []

private theorem bzReadClose_meta_ok :
    checkFnCertMeta bZ2_bzReadCloseAtom bzReadCloseMachCFG bzReadCloseHints bzReadCloseIR bzReadCloseChunks bzReadCloseTail bzReadCloseBlockOffs = true := by
  decide +kernel

private theorem bzReadClose_blk0_mach :
    checkFnMachBlockBytes bZ2_bzReadCloseAtom.relocs bzReadClose_blkBytes_0 bzReadClose_blk_0 = true := by
  decide +kernel
private theorem bzReadClose_blk0_lift :
    (liftFnBlockFast bzReadCloseBlockOffs bzReadCloseHints 0 bzReadClose_blk_0 == some bzReadClose_ir_0) = true := by
  decide +kernel
private theorem bzReadClose_blk1_mach :
    checkFnMachBlockBytes bZ2_bzReadCloseAtom.relocs bzReadClose_blkBytes_1 bzReadClose_blk_1 = true := by
  decide +kernel
private theorem bzReadClose_blk1_lift :
    (liftFnBlockFast bzReadCloseBlockOffs bzReadCloseHints 1 bzReadClose_blk_1 == some bzReadClose_ir_1) = true := by
  decide +kernel
private theorem bzReadClose_blk2_mach :
    checkFnMachBlockBytes bZ2_bzReadCloseAtom.relocs bzReadClose_blkBytes_2 bzReadClose_blk_2 = true := by
  decide +kernel
private theorem bzReadClose_blk2_lift :
    (liftFnBlockFast bzReadCloseBlockOffs bzReadCloseHints 2 bzReadClose_blk_2 == some bzReadClose_ir_2) = true := by
  decide +kernel
private theorem bzReadClose_blk3_mach :
    checkFnMachBlockBytes bZ2_bzReadCloseAtom.relocs bzReadClose_blkBytes_3 bzReadClose_blk_3 = true := by
  decide +kernel
private theorem bzReadClose_blk3_lift :
    (liftFnBlockFast bzReadCloseBlockOffs bzReadCloseHints 3 bzReadClose_blk_3 == some bzReadClose_ir_3) = true := by
  decide +kernel
private theorem bzReadClose_blk4_mach :
    checkFnMachBlockBytes bZ2_bzReadCloseAtom.relocs bzReadClose_blkBytes_4 bzReadClose_blk_4 = true := by
  decide +kernel
private theorem bzReadClose_blk4_lift :
    (liftFnBlockFast bzReadCloseBlockOffs bzReadCloseHints 4 bzReadClose_blk_4 == some bzReadClose_ir_4) = true := by
  decide +kernel
private theorem bzReadClose_blk5_mach :
    checkFnMachBlockBytes bZ2_bzReadCloseAtom.relocs bzReadClose_blkBytes_5 bzReadClose_blk_5 = true := by
  decide +kernel
private theorem bzReadClose_blk5_lift :
    (liftFnBlockFast bzReadCloseBlockOffs bzReadCloseHints 5 bzReadClose_blk_5 == some bzReadClose_ir_5) = true := by
  decide +kernel
private theorem bzReadClose_blk6_mach :
    checkFnMachBlockBytes bZ2_bzReadCloseAtom.relocs bzReadClose_blkBytes_6 bzReadClose_blk_6 = true := by
  decide +kernel
private theorem bzReadClose_blk6_lift :
    (liftFnBlockFast bzReadCloseBlockOffs bzReadCloseHints 6 bzReadClose_blk_6 == some bzReadClose_ir_6) = true := by
  decide +kernel
private theorem bzReadClose_blk7_mach :
    checkFnMachBlockBytes bZ2_bzReadCloseAtom.relocs bzReadClose_blkBytes_7 bzReadClose_blk_7 = true := by
  decide +kernel
private theorem bzReadClose_blk7_lift :
    (liftFnBlockFast bzReadCloseBlockOffs bzReadCloseHints 7 bzReadClose_blk_7 == some bzReadClose_ir_7) = true := by
  decide +kernel
private theorem bzReadClose_blk8_mach :
    checkFnMachBlockBytes bZ2_bzReadCloseAtom.relocs bzReadClose_blkBytes_8 bzReadClose_blk_8 = true := by
  decide +kernel
private theorem bzReadClose_blk8_lift :
    (liftFnBlockFast bzReadCloseBlockOffs bzReadCloseHints 8 bzReadClose_blk_8 == some bzReadClose_ir_8) = true := by
  decide +kernel
private theorem bzReadClose_blk9_mach :
    checkFnMachBlockBytes bZ2_bzReadCloseAtom.relocs bzReadClose_blkBytes_9 bzReadClose_blk_9 = true := by
  decide +kernel
private theorem bzReadClose_blk9_lift :
    (liftFnBlockFast bzReadCloseBlockOffs bzReadCloseHints 9 bzReadClose_blk_9 == some bzReadClose_ir_9) = true := by
  decide +kernel
private theorem bzReadClose_blk10_mach :
    checkFnMachBlockBytes bZ2_bzReadCloseAtom.relocs bzReadClose_blkBytes_10 bzReadClose_blk_10 = true := by
  decide +kernel
private theorem bzReadClose_blk10_lift :
    (liftFnBlockFast bzReadCloseBlockOffs bzReadCloseHints 10 bzReadClose_blk_10 == some bzReadClose_ir_10) = true := by
  decide +kernel

theorem bzReadClose_decompiled :
    checkFnDecompiled bZ2_bzReadCloseAtom bzReadCloseMachCFG bzReadCloseHints bzReadCloseIR = true :=
  checkFnDecompiled_of_perBlock bzReadCloseChunks bzReadCloseTail bzReadCloseBlockOffs bzReadClose_meta_ok
    (.cons bzReadClose_blk0_mach (.cons bzReadClose_blk1_mach (.cons bzReadClose_blk2_mach (.cons bzReadClose_blk3_mach (.cons bzReadClose_blk4_mach (.cons bzReadClose_blk5_mach (.cons bzReadClose_blk6_mach (.cons bzReadClose_blk7_mach (.cons bzReadClose_blk8_mach (.cons bzReadClose_blk9_mach (.cons bzReadClose_blk10_mach .nil)))))))))))
    (.cons bzReadClose_blk0_lift (.cons bzReadClose_blk1_lift (.cons bzReadClose_blk2_lift (.cons bzReadClose_blk3_lift (.cons bzReadClose_blk4_lift (.cons bzReadClose_blk5_lift (.cons bzReadClose_blk6_lift (.cons bzReadClose_blk7_lift (.cons bzReadClose_blk8_lift (.cons bzReadClose_blk9_lift (.cons bzReadClose_blk10_lift .nil)))))))))))

theorem bzReadClose_all64 : bzReadCloseHints.allBlockIn64 = true := by
  decide +kernel

theorem bzReadClose_relocs_eq : bZ2_bzReadCloseAtom.relocs = [{ offset := 0x64, kind := .call26, target := .sym "BZ2_bzDecompressEnd" false, addend := 0 }, { offset := 0x78, kind := .jump26, target := .sym "free" false, addend := 0 }] := rfl

-- Call/tail-call relocation offsets by target:
--   .sym "BZ2_bzDecompressEnd" false => [0x64]
--   .sym "free" false => [0x78]
theorem bzReadClose_noVen (pl : LinkPlacement) {sym : TargetRef}
    (hven : ∀ off ∈ [0x64, 0x78], pl.veneerAt bZ2_bzReadCloseAtom.id off = none) :
    ∀ r ∈ bZ2_bzReadCloseAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt bZ2_bzReadCloseAtom.id r.offset = none := by
  intro r hr hkind _
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hall : (bZ2_bzReadCloseAtom.relocs.all fun r =>
      !(r.kind == .call26 || r.kind == .jump26) || ([0x64, 0x78].contains r.offset)) = true := by
    decide +kernel
  have hmem := List.all_eq_true.mp hall r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h] at hnot
  · exact hcon

theorem bzReadClose_noVen_at (pl : LinkPlacement) {sym : TargetRef} (offs : List Nat)
    (hven : ∀ off ∈ offs, pl.veneerAt bZ2_bzReadCloseAtom.id off = none)
    (hoffs : (bZ2_bzReadCloseAtom.relocs.all fun r =>
      !((r.kind == .call26 || r.kind == .jump26) && (r.target == sym)) || offs.contains r.offset) = true := by decide +kernel) :
    ∀ r ∈ bZ2_bzReadCloseAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt bZ2_bzReadCloseAtom.id r.offset = none := by
  intro r hr hkind hsym
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hmem := List.all_eq_true.mp hoffs r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h, hsym] at hnot
  · exact hcon

end Bzip2ProofLib.Decomp.BZ2_bzReadClose
