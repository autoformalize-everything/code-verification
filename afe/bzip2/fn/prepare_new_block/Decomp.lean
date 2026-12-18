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
# Decompiled `LowIR` + Translation Certificate for `prepare_new_block` (`.text.prepare_new_block`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Bzip2ProofLib.Decomp.prepare_new_block

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift Bzip2ProofLib.Atoms.Bzlib

private def prepare_new_block_blkBytes_0 : List (BitVec 8) :=
  [0x00#8, 0xe4#8, 0x00#8, 0x6f#8, 0x08#8, 0x00#8, 0x80#8, 0x12#8, 0x1f#8, 0x6c#8, 0x00#8, 0xb9#8, 0x08#8, 0x88#8, 0x02#8, 0xb9#8, 0x08#8, 0x94#8, 0x42#8, 0xb9#8, 0x1f#8, 0x40#8, 0x07#8, 0xf8#8, 0x08#8, 0x05#8, 0x00#8, 0x11#8, 0x00#8, 0x00#8, 0x04#8, 0xad#8, 0x00#8, 0x00#8, 0x05#8, 0xad#8, 0x00#8, 0x00#8, 0x06#8, 0xad#8, 0x00#8, 0x00#8, 0x07#8, 0xad#8, 0x00#8, 0x00#8, 0x08#8, 0xad#8, 0x00#8, 0x00#8, 0x09#8, 0xad#8, 0x00#8, 0x00#8, 0x0a#8, 0xad#8, 0x00#8, 0x00#8, 0x0b#8, 0xad#8, 0x08#8, 0x94#8, 0x02#8, 0xb9#8]

@[expose] def prepare_new_block_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .simdImmShift true true 0#4 0#3 28#5 0#5 0#5 },
      { inst := .moveWide .W32 .MOVN (.gpr 8#5) 0x0#16 0 },
      { inst := .str .W32 (.xzr) (.Offset (.gpr 0#5) 0x6c#64) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 0#5) 0x288#64) },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x294#64) },
      { inst := .str .X64 (.xzr) (.UnscaledOffset (.gpr 0#5) 0x74#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 8#5) 1#12 false },
      { inst := .stpSimd .Q128 0#5 0#5 (.Offset (.gpr 0#5) 0x80#64) },
      { inst := .stpSimd .Q128 0#5 0#5 (.Offset (.gpr 0#5) 0xa0#64) },
      { inst := .stpSimd .Q128 0#5 0#5 (.Offset (.gpr 0#5) 0xc0#64) },
      { inst := .stpSimd .Q128 0#5 0#5 (.Offset (.gpr 0#5) 0xe0#64) },
      { inst := .stpSimd .Q128 0#5 0#5 (.Offset (.gpr 0#5) 0x100#64) },
      { inst := .stpSimd .Q128 0#5 0#5 (.Offset (.gpr 0#5) 0x120#64) },
      { inst := .stpSimd .Q128 0#5 0#5 (.Offset (.gpr 0#5) 0x140#64) },
      { inst := .stpSimd .Q128 0#5 0#5 (.Offset (.gpr 0#5) 0x160#64) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 0#5) 0x294#64) }
    ],
    term := none }

private def prepare_new_block_blkBytes_1 : List (BitVec 8) :=
  [0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def prepare_new_block_blk_1 : FnMachBlock :=
  { startOff := 64,
    insts := [
    ],
    term := some { inst := .ret (.gpr 30#5) } }

@[expose] def prepare_new_blockMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [],
    blocks := [prepare_new_block_blk_0, prepare_new_block_blk_1] }

@[expose] def prepare_new_blockHints : FnHints :=
  { layout := {
      frameSize := 0,
      maxCalleeStack := 0,
      regions := [] },
    blockIns := [
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [], hasFlags := false }
    ],
    retRegs := [] }

-- Block 0 (%0=x0)
@[expose] def prepare_new_block_ir_0 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const128 0x0#128) [],  -- %1
      .pure (.const32 0xffffffff#32) [],  -- %2
      .pure (.const64 0x6c#64) [],  -- %3
      .pure .add64 [3, 0],  -- %4
      .pure (.const32 0x0#32) [],  -- %5
      .store .W32 1 0,  -- effect
      .pure (.const64 0x288#64) [],  -- %6
      .pure .add64 [6, 0],  -- %7
      .store .W32 0 5,  -- effect
      .pure (.const64 0x294#64) [],  -- %8
      .pure .add64 [8, 0],  -- %9
      .load .W32 false false 0,  -- %10
      .pure (.const64 0x74#64) [],  -- %11
      .pure .add64 [11, 0],  -- %12
      .pure (.const64 0x0#64) [],  -- %13
      .store .X64 1 0,  -- effect
      .pure (.const32 0x1#32) [],  -- %14
      .pure .add32 [4, 0],  -- %15
      .pure (.const64 0x80#64) [],  -- %16
      .pure .add64 [16, 0],  -- %17
      .storePairQ 0 16 16,  -- effect
      .pure (.const64 0xa0#64) [],  -- %18
      .pure .add64 [18, 0],  -- %19
      .storePairQ 0 18 18,  -- effect
      .pure (.const64 0xc0#64) [],  -- %20
      .pure .add64 [20, 0],  -- %21
      .storePairQ 0 20 20,  -- effect
      .pure (.const64 0xe0#64) [],  -- %22
      .pure .add64 [22, 0],  -- %23
      .storePairQ 0 22 22,  -- effect
      .pure (.const64 0x100#64) [],  -- %24
      .pure .add64 [24, 0],  -- %25
      .storePairQ 0 24 24,  -- effect
      .pure (.const64 0x120#64) [],  -- %26
      .pure .add64 [26, 0],  -- %27
      .storePairQ 0 26 26,  -- effect
      .pure (.const64 0x140#64) [],  -- %28
      .pure .add64 [28, 0],  -- %29
      .storePairQ 0 28 28,  -- effect
      .pure (.const64 0x160#64) [],  -- %30
      .pure .add64 [30, 0],  -- %31
      .storePairQ 0 30 30,  -- effect
      .pure (.const64 0x294#64) [],  -- %32
      .pure .add64 [32, 0],  -- %33
      .store .W32 0 18  -- effect
    ],
    term := .jump 1 [] }

-- Block 1 (no params)
@[expose] def prepare_new_block_ir_1 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .ret [] }

@[expose] def prepare_new_blockIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64],
    retTys := [],
    allocas := [],
    blocks := [prepare_new_block_ir_0, prepare_new_block_ir_1] }

private def prepare_new_blockBlockOffs : List Nat := [0, 64]

private def prepare_new_blockChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  [([], prepare_new_block_blkBytes_0), ([], prepare_new_block_blkBytes_1)]

private def prepare_new_blockTail : List (BitVec 8) := []

private theorem prepare_new_block_meta_ok :
    checkFnCertMeta prepare_new_blockAtom prepare_new_blockMachCFG prepare_new_blockHints prepare_new_blockIR prepare_new_blockChunks prepare_new_blockTail prepare_new_blockBlockOffs = true := by
  decide +kernel

private theorem prepare_new_block_blk0_mach :
    checkFnMachBlockBytes prepare_new_blockAtom.relocs prepare_new_block_blkBytes_0 prepare_new_block_blk_0 = true := by
  decide +kernel
private theorem prepare_new_block_blk0_lift :
    (liftFnBlockFast prepare_new_blockBlockOffs prepare_new_blockHints 0 prepare_new_block_blk_0 == some prepare_new_block_ir_0) = true := by
  decide +kernel
private theorem prepare_new_block_blk1_mach :
    checkFnMachBlockBytes prepare_new_blockAtom.relocs prepare_new_block_blkBytes_1 prepare_new_block_blk_1 = true := by
  decide +kernel
private theorem prepare_new_block_blk1_lift :
    (liftFnBlockFast prepare_new_blockBlockOffs prepare_new_blockHints 1 prepare_new_block_blk_1 == some prepare_new_block_ir_1) = true := by
  decide +kernel

theorem prepare_new_block_decompiled :
    checkFnDecompiled prepare_new_blockAtom prepare_new_blockMachCFG prepare_new_blockHints prepare_new_blockIR = true :=
  checkFnDecompiled_of_perBlock prepare_new_blockChunks prepare_new_blockTail prepare_new_blockBlockOffs prepare_new_block_meta_ok
    (.cons prepare_new_block_blk0_mach (.cons prepare_new_block_blk1_mach .nil))
    (.cons prepare_new_block_blk0_lift (.cons prepare_new_block_blk1_lift .nil))

theorem prepare_new_block_all64 : prepare_new_blockHints.allBlockIn64 = true := by
  decide +kernel

theorem prepare_new_block_relocs_eq : prepare_new_blockAtom.relocs = [] := rfl

end Bzip2ProofLib.Decomp.prepare_new_block
