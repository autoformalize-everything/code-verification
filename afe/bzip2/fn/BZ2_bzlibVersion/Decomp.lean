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
# Decompiled `LowIR` + Translation Certificate for `bzlibVersion` (`.text.BZ2_bzlibVersion`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Bzip2ProofLib.Decomp.BZ2_bzlibVersion

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift Bzip2ProofLib.Atoms.Bzlib

-- SymId 0: atom:str1_1_off607AtomId (0 args -> 0 rets)

private def bzlibVersion_blkBytes_0 : List (BitVec 8) :=
  [0x00#8, 0x00#8, 0x00#8, 0x90#8, 0x00#8, 0x00#8, 0x00#8, 0x91#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def bzlibVersion_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .nop, reloc := .adrpAdd 0 (.atom str1_1_off607AtomId 0) 0 (.gpr 0#5) }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

@[expose] def bzlibVersionMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [(.atom str1_1_off607AtomId 0, 0, 0)],
    blocks := [bzlibVersion_blk_0] }

@[expose] def bzlibVersionHints : FnHints :=
  { layout := {
      frameSize := 0,
      maxCalleeStack := 0,
      regions := [] },
    blockIns := [
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [], hasFlags := false }
    ],
    retRegs := [(.gpr 0#5, .i64)] }

-- Block 0 (no params)
@[expose] def bzlibVersion_ir_0 : BasicBlock :=
  { params := [],
    ops := [
      .pure (.symAddr 0 0) []  -- %0
    ],
    term := .ret [0] }

@[expose] def bzlibVersionIR : IRFn :=
  { name := "",
    entry := 0,
    params := [],
    retTys := [.i64],
    allocas := [],
    blocks := [bzlibVersion_ir_0] }

private def bzlibVersionBlockOffs : List Nat := [0]

private def bzlibVersionChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  [([], bzlibVersion_blkBytes_0)]

private def bzlibVersionTail : List (BitVec 8) := []

private theorem bzlibVersion_meta_ok :
    checkFnCertMeta bZ2_bzlibVersionAtom bzlibVersionMachCFG bzlibVersionHints bzlibVersionIR bzlibVersionChunks bzlibVersionTail bzlibVersionBlockOffs = true := by
  decide +kernel

private theorem bzlibVersion_blk0_mach :
    checkFnMachBlockBytes bZ2_bzlibVersionAtom.relocs bzlibVersion_blkBytes_0 bzlibVersion_blk_0 = true := by
  decide +kernel
private theorem bzlibVersion_blk0_lift :
    (liftFnBlockFast bzlibVersionBlockOffs bzlibVersionHints 0 bzlibVersion_blk_0 == some bzlibVersion_ir_0) = true := by
  decide +kernel

theorem bzlibVersion_decompiled :
    checkFnDecompiled bZ2_bzlibVersionAtom bzlibVersionMachCFG bzlibVersionHints bzlibVersionIR = true :=
  checkFnDecompiled_of_perBlock bzlibVersionChunks bzlibVersionTail bzlibVersionBlockOffs bzlibVersion_meta_ok
    (.cons bzlibVersion_blk0_mach .nil)
    (.cons bzlibVersion_blk0_lift .nil)

theorem bzlibVersion_all64 : bzlibVersionHints.allBlockIn64 = true := by
  decide +kernel

theorem bzlibVersion_relocs_eq : bZ2_bzlibVersionAtom.relocs = [{ offset := 0x0, kind := .adrpHi21, target := .atom str1_1_off607AtomId 0, addend := 0 }, { offset := 0x4, kind := .addLo12, target := .atom str1_1_off607AtomId 0, addend := 0 }] := rfl

end Bzip2ProofLib.Decomp.BZ2_bzlibVersion
