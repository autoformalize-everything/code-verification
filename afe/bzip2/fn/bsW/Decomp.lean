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
# Decompiled `LowIR` + Translation Certificate for `bsW` (`.text.bsW`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Bzip2ProofLib.Decomp.bsW

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift Bzip2ProofLib.Atoms.Compress

private def bsW_blkBytes_0 : List (BitVec 8) :=
  [0x09#8, 0x84#8, 0x42#8, 0xb9#8, 0x3f#8, 0x1d#8, 0x00#8, 0x71#8, 0x4d#8, 0x02#8, 0x00#8, 0x54#8]

@[expose] def bsW_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.Offset (.gpr 0#5) 0x284#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 9#5) 7#12 false }
    ],
    term := some { inst := .bCond .LE 0x48#64 } }

private def bsW_blkBytes_1 : List (BitVec 8) :=
  [0x08#8, 0x80#8, 0x42#8, 0xb9#8, 0x0a#8, 0x74#8, 0x40#8, 0xb9#8]

@[expose] def bsW_blk_1 : FnMachBlock :=
  { startOff := 12,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x280#64) },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 0#5) 0x74#64) }
    ],
    term := none }

private def bsW_blkBytes_2 : List (BitVec 8) :=
  [0x09#8, 0x28#8, 0x40#8, 0xf9#8, 0x08#8, 0x7d#8, 0x18#8, 0x53#8, 0x28#8, 0xc9#8, 0x2a#8, 0x38#8, 0x08#8, 0x74#8, 0x40#8, 0xb9#8, 0x09#8, 0x80#8, 0x42#8, 0xb9#8, 0x0b#8, 0x84#8, 0x42#8, 0xb9#8, 0x0a#8, 0x05#8, 0x00#8, 0x11#8, 0x28#8, 0x5d#8, 0x18#8, 0x53#8, 0x69#8, 0x21#8, 0x00#8, 0x51#8, 0x7f#8, 0x3d#8, 0x00#8, 0x71#8, 0x0a#8, 0x74#8, 0x00#8, 0xb9#8, 0x08#8, 0x80#8, 0x02#8, 0xb9#8, 0x09#8, 0x84#8, 0x02#8, 0xb9#8, 0x6c#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def bsW_blk_2 : FnMachBlock :=
  { startOff := 20,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 0#5) 0x50#64) },
      { inst := .bitfield .W32 .UBFM (.gpr 8#5) (.gpr 8#5) 24 31 },
      { inst := .str .B8 (.gpr 8#5) (.RegOffset (.gpr 9#5) (.gpr 10#5) .SXTW 0) },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x74#64) },
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.Offset (.gpr 0#5) 0x280#64) },
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.gpr 0#5) 0x284#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 10#5) (.gpr 8#5) 1#12 false },
      { inst := .bitfield .W32 .UBFM (.gpr 8#5) (.gpr 9#5) 24 23 },
      { inst := .addSubImm .W32 .SUB (.gpr 9#5) (.gpr 11#5) 8#12 false },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 11#5) 15#12 false },
      { inst := .str .W32 (.gpr 10#5) (.Offset (.gpr 0#5) 0x74#64) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 0#5) 0x280#64) },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 0#5) 0x284#64) }
    ],
    term := some { inst := .bCond .GT 0xffffffffffffffcc#64 } }

private def bsW_blkBytes_3 : List (BitVec 8) :=
  [0x02#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def bsW_blk_3 : FnMachBlock :=
  { startOff := 76,
    insts := [
    ],
    term := some { inst := .b 0x8#64 } }

private def bsW_blkBytes_4 : List (BitVec 8) :=
  [0x08#8, 0x80#8, 0x42#8, 0xb9#8]

@[expose] def bsW_blk_4 : FnMachBlock :=
  { startOff := 80,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x280#64) }
    ],
    term := none }

private def bsW_blkBytes_5 : List (BitVec 8) :=
  [0x29#8, 0x01#8, 0x01#8, 0x0b#8, 0xea#8, 0x03#8, 0x09#8, 0x4b#8, 0x09#8, 0x84#8, 0x02#8, 0xb9#8, 0x4a#8, 0x20#8, 0xca#8, 0x1a#8, 0x08#8, 0x01#8, 0x0a#8, 0x2a#8, 0x08#8, 0x80#8, 0x02#8, 0xb9#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def bsW_blk_5 : FnMachBlock :=
  { startOff := 84,
    insts := [
      { inst := .addSubShift .W32 .ADD (.gpr 9#5) (.gpr 9#5) (.gpr 1#5) .LSL 0 },
      { inst := .addSubShift .W32 .SUB (.gpr 10#5) (.xzr) (.gpr 9#5) .LSL 0 },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 0#5) 0x284#64) },
      { inst := .dataProc2 .W32 .LSLV (.gpr 10#5) (.gpr 2#5) (.gpr 10#5) },
      { inst := .logicalShift .W32 .ORR (.gpr 8#5) (.gpr 8#5) (.gpr 10#5) .LSL 0 },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 0#5) 0x280#64) }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

@[expose] def bsWMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [],
    blocks := [bsW_blk_0, bsW_blk_1, bsW_blk_2, bsW_blk_3, bsW_blk_4, bsW_blk_5] }

@[expose] def bsWHints : FnHints :=
  { layout := {
      frameSize := 0,
      maxCalleeStack := 0,
      regions := [] },
    blockIns := [
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 8#5, .i64), (.gpr 10#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 9#5, .i64), (.gpr 1#5, .i64), (.gpr 0#5, .i64), (.gpr 2#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 9#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 9#5, .i64), (.gpr 1#5, .i64), (.gpr 0#5, .i64), (.gpr 2#5, .i64), (.gpr 8#5, .i64)], hasFlags := false }
    ],
    retRegs := [] }

-- Block 0 (%0=x0, %1=x1, %2=x2)
@[expose] def bsW_ir_0 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0x284#64) [],  -- %3
      .pure .add64 [3, 0],  -- %4
      .load .W32 false false 0,  -- %5
      .pure (.const32 0x7#32) [],  -- %6
      .pure .sub32 [1, 0],  -- %7
      .pure .subFlags32 [2, 1],  -- %8
      .pure .zext32to64 [3]  -- %9
    ],
    term := .condBr (.flags .LE 1) 4 [9, 0, 8, 7] 1 [9, 8, 7] }

-- Block 1 (%0=x0, %1=x1, %2=x2)
@[expose] def bsW_ir_1 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0x280#64) [],  -- %3
      .pure .add64 [3, 0],  -- %4
      .load .W32 false false 0,  -- %5
      .pure (.const64 0x74#64) [],  -- %6
      .pure .add64 [6, 0],  -- %7
      .load .W32 false false 0,  -- %8
      .pure .zext32to64 [3],  -- %9
      .pure .zext32to64 [1]  -- %10
    ],
    term := .jump 2 [10, 1, 0, 9, 8] }

-- Block 2 (%0=x0, %1=x8, %2=x10, %3=x1, %4=x2)
@[expose] def bsW_ir_2 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x50#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .load .X64 false true 0,  -- %7
      .pure .trunc64to32 [6],  -- %8
      .pure (.lsr32Imm 24) [0],  -- %9
      .pure .trunc64to32 [7],  -- %10
      .pure .sext32to64 [0],  -- %11
      .pure .add64 [4, 0],  -- %12
      .store .B8 0 3,  -- effect
      .pure (.const64 0x74#64) [],  -- %13
      .pure .add64 [13, 0],  -- %14
      .load .W32 false false 0,  -- %15
      .pure (.const64 0x280#64) [],  -- %16
      .pure .add64 [16, 0],  -- %17
      .load .W32 false false 0,  -- %18
      .pure (.const64 0x284#64) [],  -- %19
      .pure .add64 [19, 0],  -- %20
      .load .W32 false false 0,  -- %21
      .pure (.const32 0x1#32) [],  -- %22
      .pure .add32 [7, 0],  -- %23
      .pure (.shl32Imm 8) [5],  -- %24
      .pure (.const32 0x8#32) [],  -- %25
      .pure .sub32 [4, 0],  -- %26
      .pure (.const32 0xf#32) [],  -- %27
      .pure .sub32 [6, 0],  -- %28
      .pure .subFlags32 [7, 1],  -- %29
      .pure (.const64 0x74#64) [],  -- %30
      .pure .add64 [30, 0],  -- %31
      .store .W32 0 8,  -- effect
      .pure (.const64 0x280#64) [],  -- %32
      .pure .add64 [32, 0],  -- %33
      .store .W32 0 9,  -- effect
      .pure (.const64 0x284#64) [],  -- %34
      .pure .add64 [34, 0],  -- %35
      .store .W32 0 9,  -- effect
      .pure .zext32to64 [11],  -- %36
      .pure .zext32to64 [13],  -- %37
      .pure .zext32to64 [11],  -- %38
      .pure .zext32to64 [14]  -- %39
    ],
    term := .condBr (.flags .GT 10) 2 [39, 3, 2, 36, 35] 3 [1, 36, 39, 35, 0] }

-- Block 3 (%0=x9, %1=x1, %2=x0, %3=x2, %4=x8)
@[expose] def bsW_ir_3 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .jump 5 [4, 3, 2, 1, 0] }

-- Block 4 (%0=x0, %1=x9, %2=x1, %3=x2)
@[expose] def bsW_ir_4 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x280#64) [],  -- %4
      .pure .add64 [4, 0],  -- %5
      .load .W32 false false 0,  -- %6
      .pure .zext32to64 [0]  -- %7
    ],
    term := .jump 5 [6, 5, 7, 4, 0] }

-- Block 5 (%0=x9, %1=x1, %2=x0, %3=x2, %4=x8)
@[expose] def bsW_ir_5 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [4],  -- %5
      .pure .trunc64to32 [4],  -- %6
      .pure .add32 [1, 0],  -- %7
      .pure (.const32 0x0#32) [],  -- %8
      .pure .sub32 [0, 1],  -- %9
      .pure (.const64 0x284#64) [],  -- %10
      .pure .add64 [8, 0],  -- %11
      .store .W32 0 4,  -- effect
      .pure .trunc64to32 [8],  -- %12
      .pure .shl32 [0, 3],  -- %13
      .pure .trunc64to32 [9],  -- %14
      .pure .or32 [0, 1],  -- %15
      .pure (.const64 0x280#64) [],  -- %16
      .pure .add64 [14, 0],  -- %17
      .store .W32 0 2  -- effect
    ],
    term := .ret [] }

@[expose] def bsWIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64, .i64, .i64],
    retTys := [],
    allocas := [],
    blocks := [bsW_ir_0, bsW_ir_1, bsW_ir_2, bsW_ir_3, bsW_ir_4, bsW_ir_5] }

private def bsWBlockOffs : List Nat := [0, 12, 20, 76, 80, 84]

private def bsWChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  [([], bsW_blkBytes_0), ([], bsW_blkBytes_1), ([], bsW_blkBytes_2), ([], bsW_blkBytes_3), ([], bsW_blkBytes_4), ([], bsW_blkBytes_5)]

private def bsWTail : List (BitVec 8) := []

private theorem bsW_meta_ok :
    checkFnCertMeta bsWAtom bsWMachCFG bsWHints bsWIR bsWChunks bsWTail bsWBlockOffs = true := by
  decide +kernel

private theorem bsW_blk0_mach :
    checkFnMachBlockBytes bsWAtom.relocs bsW_blkBytes_0 bsW_blk_0 = true := by
  decide +kernel
private theorem bsW_blk0_lift :
    (liftFnBlockFast bsWBlockOffs bsWHints 0 bsW_blk_0 == some bsW_ir_0) = true := by
  decide +kernel
private theorem bsW_blk1_mach :
    checkFnMachBlockBytes bsWAtom.relocs bsW_blkBytes_1 bsW_blk_1 = true := by
  decide +kernel
private theorem bsW_blk1_lift :
    (liftFnBlockFast bsWBlockOffs bsWHints 1 bsW_blk_1 == some bsW_ir_1) = true := by
  decide +kernel
private theorem bsW_blk2_mach :
    checkFnMachBlockBytes bsWAtom.relocs bsW_blkBytes_2 bsW_blk_2 = true := by
  decide +kernel
private theorem bsW_blk2_lift :
    (liftFnBlockFast bsWBlockOffs bsWHints 2 bsW_blk_2 == some bsW_ir_2) = true := by
  decide +kernel
private theorem bsW_blk3_mach :
    checkFnMachBlockBytes bsWAtom.relocs bsW_blkBytes_3 bsW_blk_3 = true := by
  decide +kernel
private theorem bsW_blk3_lift :
    (liftFnBlockFast bsWBlockOffs bsWHints 3 bsW_blk_3 == some bsW_ir_3) = true := by
  decide +kernel
private theorem bsW_blk4_mach :
    checkFnMachBlockBytes bsWAtom.relocs bsW_blkBytes_4 bsW_blk_4 = true := by
  decide +kernel
private theorem bsW_blk4_lift :
    (liftFnBlockFast bsWBlockOffs bsWHints 4 bsW_blk_4 == some bsW_ir_4) = true := by
  decide +kernel
private theorem bsW_blk5_mach :
    checkFnMachBlockBytes bsWAtom.relocs bsW_blkBytes_5 bsW_blk_5 = true := by
  decide +kernel
private theorem bsW_blk5_lift :
    (liftFnBlockFast bsWBlockOffs bsWHints 5 bsW_blk_5 == some bsW_ir_5) = true := by
  decide +kernel

theorem bsW_decompiled :
    checkFnDecompiled bsWAtom bsWMachCFG bsWHints bsWIR = true :=
  checkFnDecompiled_of_perBlock bsWChunks bsWTail bsWBlockOffs bsW_meta_ok
    (.cons bsW_blk0_mach (.cons bsW_blk1_mach (.cons bsW_blk2_mach (.cons bsW_blk3_mach (.cons bsW_blk4_mach (.cons bsW_blk5_mach .nil))))))
    (.cons bsW_blk0_lift (.cons bsW_blk1_lift (.cons bsW_blk2_lift (.cons bsW_blk3_lift (.cons bsW_blk4_lift (.cons bsW_blk5_lift .nil))))))

theorem bsW_all64 : bsWHints.allBlockIn64 = true := by
  decide +kernel

theorem bsW_relocs_eq : bsWAtom.relocs = [] := rfl

end Bzip2ProofLib.Decomp.bsW
