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
# Decompiled `LowIR` + Translation Certificate for `bzflush` (`.text.BZ2_bzflush`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Bzip2ProofLib.Decomp.BZ2_bzflush

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift Bzip2ProofLib.Atoms.Bzlib

private def bzflush_blkBytes_0 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x1f#8, 0x2a#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def bzflush_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 0#5) (.xzr) (.xzr) .LSL 0 }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

@[expose] def bzflushMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [],
    blocks := [bzflush_blk_0] }

@[expose] def bzflushHints : FnHints :=
  { layout := {
      frameSize := 0,
      maxCalleeStack := 0,
      regions := [] },
    blockIns := [
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [], hasFlags := false }
    ],
    retRegs := [(.gpr 0#5, .i64)] }

-- Block 0 (no params)
@[expose] def bzflush_ir_0 : BasicBlock :=
  { params := [],
    ops := [
      .pure (.const32 0x0#32) [],  -- %0
      .pure (.const32 0x0#32) [],  -- %1
      .pure .or32 [1, 0],  -- %2
      .pure .zext32to64 [0]  -- %3
    ],
    term := .ret [0] }

@[expose] def bzflushIR : IRFn :=
  { name := "",
    entry := 0,
    params := [],
    retTys := [.i64],
    allocas := [],
    blocks := [bzflush_ir_0] }

private def bzflushBlockOffs : List Nat := [0]

private def bzflushChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  [([], bzflush_blkBytes_0)]

private def bzflushTail : List (BitVec 8) := []

private theorem bzflush_meta_ok :
    checkFnCertMeta bZ2_bzflushAtom bzflushMachCFG bzflushHints bzflushIR bzflushChunks bzflushTail bzflushBlockOffs = true := by
  decide +kernel

private theorem bzflush_blk0_mach :
    checkFnMachBlockBytes bZ2_bzflushAtom.relocs bzflush_blkBytes_0 bzflush_blk_0 = true := by
  decide +kernel
private theorem bzflush_blk0_lift :
    (liftFnBlockFast bzflushBlockOffs bzflushHints 0 bzflush_blk_0 == some bzflush_ir_0) = true := by
  decide +kernel

theorem bzflush_decompiled :
    checkFnDecompiled bZ2_bzflushAtom bzflushMachCFG bzflushHints bzflushIR = true :=
  checkFnDecompiled_of_perBlock bzflushChunks bzflushTail bzflushBlockOffs bzflush_meta_ok
    (.cons bzflush_blk0_mach .nil)
    (.cons bzflush_blk0_lift .nil)

theorem bzflush_all64 : bzflushHints.allBlockIn64 = true := by
  decide +kernel

theorem bzflush_relocs_eq : bZ2_bzflushAtom.relocs = [] := rfl

end Bzip2ProofLib.Decomp.BZ2_bzflush
