/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Lift.FnSound
public import ProofLib.VDec.Lift.FnCert
public import Bzip2ProofLib.Atoms.Compress

/-!
# Decompiled `LowIR` + Translation Certificate for `bsFinishWrite` (`.text.bsFinishWrite`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Bzip2ProofLib.Decomp.bsFinishWrite

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift Bzip2ProofLib.Atoms.Compress

private def bsFinishWrite_blkBytes_0 : List (BitVec 8) :=
  [0x08#8, 0x84#8, 0x42#8, 0xb9#8, 0x1f#8, 0x05#8, 0x00#8, 0x71#8, 0x0b#8, 0x02#8, 0x00#8, 0x54#8]

@[expose] def bsFinishWrite_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x284#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 1#12 false }
    ],
    term := some { inst := .bCond .LT 0x40#64 } }

private def bsFinishWrite_blkBytes_1 : List (BitVec 8) :=
  [0x09#8, 0x80#8, 0x42#8, 0xb9#8, 0x08#8, 0x74#8, 0x40#8, 0xb9#8]

@[expose] def bsFinishWrite_blk_1 : FnMachBlock :=
  { startOff := 12,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.Offset (.gpr 0#5) 0x280#64) },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x74#64) }
    ],
    term := none }

private def bsFinishWrite_blkBytes_2 : List (BitVec 8) :=
  [0x0a#8, 0x28#8, 0x40#8, 0xf9#8, 0x29#8, 0x7d#8, 0x18#8, 0x53#8, 0x49#8, 0xc9#8, 0x28#8, 0x38#8, 0x09#8, 0x80#8, 0x42#8, 0xb9#8, 0x08#8, 0x74#8, 0x40#8, 0xb9#8, 0x0a#8, 0x84#8, 0x42#8, 0xb9#8, 0x29#8, 0x5d#8, 0x18#8, 0x53#8, 0x08#8, 0x05#8, 0x00#8, 0x11#8, 0x4a#8, 0x21#8, 0x00#8, 0x71#8, 0x08#8, 0x74#8, 0x00#8, 0xb9#8, 0x09#8, 0x80#8, 0x02#8, 0xb9#8, 0x0a#8, 0x84#8, 0x02#8, 0xb9#8, 0x8c#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def bsFinishWrite_blk_2 : FnMachBlock :=
  { startOff := 20,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 10#5) (.Offset (.gpr 0#5) 0x50#64) },
      { inst := .bitfield .W32 .UBFM (.gpr 9#5) (.gpr 9#5) 24 31 },
      { inst := .str .B8 (.gpr 9#5) (.RegOffset (.gpr 10#5) (.gpr 8#5) .SXTW 0) },
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.Offset (.gpr 0#5) 0x280#64) },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x74#64) },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 0#5) 0x284#64) },
      { inst := .bitfield .W32 .UBFM (.gpr 9#5) (.gpr 9#5) 24 23 },
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 8#5) 1#12 false },
      { inst := .addSubImm .W32 .SUBS (.gpr 10#5) (.gpr 10#5) 8#12 false },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 0#5) 0x74#64) },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 0#5) 0x280#64) },
      { inst := .str .W32 (.gpr 10#5) (.Offset (.gpr 0#5) 0x284#64) }
    ],
    term := some { inst := .bCond .GT 0xffffffffffffffd0#64 } }

private def bsFinishWrite_blkBytes_3 : List (BitVec 8) :=
  [0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def bsFinishWrite_blk_3 : FnMachBlock :=
  { startOff := 72,
    insts := [
    ],
    term := some { inst := .ret (.gpr 30#5) } }

@[expose] def bsFinishWriteMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [],
    blocks := [bsFinishWrite_blk_0, bsFinishWrite_blk_1, bsFinishWrite_blk_2, bsFinishWrite_blk_3] }

@[expose] def bsFinishWriteHints : FnHints :=
  { layout := {
      frameSize := 0,
      maxCalleeStack := 0,
      regions := [] },
    blockIns := [
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 9#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [], hasFlags := false }
    ],
    retRegs := [] }

-- Block 0 (%0=x0)
@[expose] def bsFinishWrite_ir_0 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const64 0x284#64) [],  -- %1
      .pure .add64 [1, 0],  -- %2
      .load .W32 false false 0,  -- %3
      .pure (.const32 0x1#32) [],  -- %4
      .pure .sub32 [1, 0],  -- %5
      .pure .subFlags32 [2, 1]  -- %6
    ],
    term := .condBr (.flags .LT 0) 3 [] 1 [6] }

-- Block 1 (%0=x0)
@[expose] def bsFinishWrite_ir_1 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const64 0x280#64) [],  -- %1
      .pure .add64 [1, 0],  -- %2
      .load .W32 false false 0,  -- %3
      .pure (.const64 0x74#64) [],  -- %4
      .pure .add64 [4, 0],  -- %5
      .load .W32 false false 0,  -- %6
      .pure .zext32to64 [3],  -- %7
      .pure .zext32to64 [1]  -- %8
    ],
    term := .jump 2 [8, 1, 0] }

-- Block 2 (%0=x0, %1=x9, %2=x8)
@[expose] def bsFinishWrite_ir_2 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0x50#64) [],  -- %3
      .pure .add64 [3, 0],  -- %4
      .load .X64 false true 0,  -- %5
      .pure .trunc64to32 [4],  -- %6
      .pure (.lsr32Imm 24) [0],  -- %7
      .pure .trunc64to32 [5],  -- %8
      .pure .sext32to64 [0],  -- %9
      .pure .add64 [4, 0],  -- %10
      .store .B8 0 3,  -- effect
      .pure (.const64 0x280#64) [],  -- %11
      .pure .add64 [11, 0],  -- %12
      .load .W32 false false 0,  -- %13
      .pure (.const64 0x74#64) [],  -- %14
      .pure .add64 [14, 0],  -- %15
      .load .W32 false false 0,  -- %16
      .pure (.const64 0x284#64) [],  -- %17
      .pure .add64 [17, 0],  -- %18
      .load .W32 false false 0,  -- %19
      .pure (.shl32Imm 8) [6],  -- %20
      .pure (.const32 0x1#32) [],  -- %21
      .pure .add32 [5, 0],  -- %22
      .pure (.const32 0x8#32) [],  -- %23
      .pure .sub32 [4, 0],  -- %24
      .pure .subFlags32 [5, 1],  -- %25
      .pure (.const64 0x74#64) [],  -- %26
      .pure .add64 [26, 0],  -- %27
      .store .W32 0 5,  -- effect
      .pure (.const64 0x280#64) [],  -- %28
      .pure .add64 [28, 0],  -- %29
      .store .W32 0 9,  -- effect
      .pure (.const64 0x284#64) [],  -- %30
      .pure .add64 [30, 0],  -- %31
      .store .W32 0 7,  -- effect
      .pure .zext32to64 [11],  -- %32
      .pure .zext32to64 [10]  -- %33
    ],
    term := .condBr (.flags .GT 8) 2 [33, 1, 0] 3 [] }

-- Block 3 (no params)
@[expose] def bsFinishWrite_ir_3 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .ret [] }

@[expose] def bsFinishWriteIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64],
    retTys := [],
    allocas := [],
    blocks := [bsFinishWrite_ir_0, bsFinishWrite_ir_1, bsFinishWrite_ir_2, bsFinishWrite_ir_3] }

private def bsFinishWriteBlockOffs : List Nat := [0, 12, 20, 72]

private def bsFinishWriteChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  [([], bsFinishWrite_blkBytes_0), ([], bsFinishWrite_blkBytes_1), ([], bsFinishWrite_blkBytes_2), ([], bsFinishWrite_blkBytes_3)]

private def bsFinishWriteTail : List (BitVec 8) := []

private theorem bsFinishWrite_meta_ok :
    checkFnCertMeta bsFinishWriteAtom bsFinishWriteMachCFG bsFinishWriteHints bsFinishWriteIR bsFinishWriteChunks bsFinishWriteTail bsFinishWriteBlockOffs = true := by
  decide +kernel

private theorem bsFinishWrite_blk0_mach :
    checkFnMachBlockBytes bsFinishWriteAtom.relocs bsFinishWrite_blkBytes_0 bsFinishWrite_blk_0 = true := by
  decide +kernel
private theorem bsFinishWrite_blk0_lift :
    (liftFnBlockFast bsFinishWriteBlockOffs bsFinishWriteHints 0 bsFinishWrite_blk_0 == some bsFinishWrite_ir_0) = true := by
  decide +kernel
private theorem bsFinishWrite_blk1_mach :
    checkFnMachBlockBytes bsFinishWriteAtom.relocs bsFinishWrite_blkBytes_1 bsFinishWrite_blk_1 = true := by
  decide +kernel
private theorem bsFinishWrite_blk1_lift :
    (liftFnBlockFast bsFinishWriteBlockOffs bsFinishWriteHints 1 bsFinishWrite_blk_1 == some bsFinishWrite_ir_1) = true := by
  decide +kernel
private theorem bsFinishWrite_blk2_mach :
    checkFnMachBlockBytes bsFinishWriteAtom.relocs bsFinishWrite_blkBytes_2 bsFinishWrite_blk_2 = true := by
  decide +kernel
private theorem bsFinishWrite_blk2_lift :
    (liftFnBlockFast bsFinishWriteBlockOffs bsFinishWriteHints 2 bsFinishWrite_blk_2 == some bsFinishWrite_ir_2) = true := by
  decide +kernel
private theorem bsFinishWrite_blk3_mach :
    checkFnMachBlockBytes bsFinishWriteAtom.relocs bsFinishWrite_blkBytes_3 bsFinishWrite_blk_3 = true := by
  decide +kernel
private theorem bsFinishWrite_blk3_lift :
    (liftFnBlockFast bsFinishWriteBlockOffs bsFinishWriteHints 3 bsFinishWrite_blk_3 == some bsFinishWrite_ir_3) = true := by
  decide +kernel

theorem bsFinishWrite_decompiled :
    checkFnDecompiled bsFinishWriteAtom bsFinishWriteMachCFG bsFinishWriteHints bsFinishWriteIR = true :=
  checkFnDecompiled_of_perBlock bsFinishWriteChunks bsFinishWriteTail bsFinishWriteBlockOffs bsFinishWrite_meta_ok
    (.cons bsFinishWrite_blk0_mach (.cons bsFinishWrite_blk1_mach (.cons bsFinishWrite_blk2_mach (.cons bsFinishWrite_blk3_mach .nil))))
    (.cons bsFinishWrite_blk0_lift (.cons bsFinishWrite_blk1_lift (.cons bsFinishWrite_blk2_lift (.cons bsFinishWrite_blk3_lift .nil))))

theorem bsFinishWrite_all64 : bsFinishWriteHints.allBlockIn64 = true := by
  decide +kernel

theorem bsFinishWrite_relocs_eq : bsFinishWriteAtom.relocs = [] := rfl

end Bzip2ProofLib.Decomp.bsFinishWrite
