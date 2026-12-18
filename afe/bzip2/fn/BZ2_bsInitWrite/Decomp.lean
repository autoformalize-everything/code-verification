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
# Decompiled `LowIR` + Translation Certificate for `bsInitWrite` (`.text.BZ2_bsInitWrite`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Bzip2ProofLib.Decomp.BZ2_bsInitWrite

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift Bzip2ProofLib.Atoms.Compress

private def bsInitWrite_blkBytes_0 : List (BitVec 8) :=
  [0x1f#8, 0x40#8, 0x01#8, 0xf9#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def bsInitWrite_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .str .X64 (.xzr) (.Offset (.gpr 0#5) 0x280#64) }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

@[expose] def bsInitWriteMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [],
    blocks := [bsInitWrite_blk_0] }

@[expose] def bsInitWriteHints : FnHints :=
  { layout := {
      frameSize := 0,
      maxCalleeStack := 0,
      regions := [] },
    blockIns := [
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false }
    ],
    retRegs := [] }

-- Block 0 (%0=x0)
@[expose] def bsInitWrite_ir_0 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const64 0x280#64) [],  -- %1
      .pure .add64 [1, 0],  -- %2
      .pure (.const64 0x0#64) [],  -- %3
      .store .X64 1 0  -- effect
    ],
    term := .ret [] }

@[expose] def bsInitWriteIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64],
    retTys := [],
    allocas := [],
    blocks := [bsInitWrite_ir_0] }

private def bsInitWriteBlockOffs : List Nat := [0]

private def bsInitWriteChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  [([], bsInitWrite_blkBytes_0)]

private def bsInitWriteTail : List (BitVec 8) := []

private theorem bsInitWrite_meta_ok :
    checkFnCertMeta bZ2_bsInitWriteAtom bsInitWriteMachCFG bsInitWriteHints bsInitWriteIR bsInitWriteChunks bsInitWriteTail bsInitWriteBlockOffs = true := by
  decide +kernel

private theorem bsInitWrite_blk0_mach :
    checkFnMachBlockBytes bZ2_bsInitWriteAtom.relocs bsInitWrite_blkBytes_0 bsInitWrite_blk_0 = true := by
  decide +kernel
private theorem bsInitWrite_blk0_lift :
    (liftFnBlockFast bsInitWriteBlockOffs bsInitWriteHints 0 bsInitWrite_blk_0 == some bsInitWrite_ir_0) = true := by
  decide +kernel

theorem bsInitWrite_decompiled :
    checkFnDecompiled bZ2_bsInitWriteAtom bsInitWriteMachCFG bsInitWriteHints bsInitWriteIR = true :=
  checkFnDecompiled_of_perBlock bsInitWriteChunks bsInitWriteTail bsInitWriteBlockOffs bsInitWrite_meta_ok
    (.cons bsInitWrite_blk0_mach .nil)
    (.cons bsInitWrite_blk0_lift .nil)

theorem bsInitWrite_all64 : bsInitWriteHints.allBlockIn64 = true := by
  decide +kernel

theorem bsInitWrite_relocs_eq : bZ2_bsInitWriteAtom.relocs = [] := rfl

end Bzip2ProofLib.Decomp.BZ2_bsInitWrite
