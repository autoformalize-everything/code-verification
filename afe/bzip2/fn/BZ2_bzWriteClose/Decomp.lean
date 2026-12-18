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
# Decompiled `LowIR` + Translation Certificate for `bzWriteClose` (`.text.BZ2_bzWriteClose`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Bzip2ProofLib.Decomp.BZ2_bzWriteClose

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift Bzip2ProofLib.Atoms.Bzlib

-- SymId 0: BZ2_bzWriteClose64 (7 args -> 0 rets)

private def bzWriteClose_blkBytes_0 : List (BitVec 8) :=
  [0xe5#8, 0x03#8, 0x04#8, 0xaa#8, 0xe4#8, 0x03#8, 0x1f#8, 0xaa#8, 0xe6#8, 0x03#8, 0x1f#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def bzWriteClose_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 5#5) (.xzr) (.gpr 4#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 4#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 6#5) (.xzr) (.xzr) .LSL 0 }
    ],
    term := some { inst := .b 0x0#64, reloc := .jump26 0 (.sym "BZ2_bzWriteClose64" false) 7 } }

@[expose] def bzWriteCloseMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [(.sym "BZ2_bzWriteClose64" false, 7, 0)],
    blocks := [bzWriteClose_blk_0] }

@[expose] def bzWriteCloseHints : FnHints :=
  { layout := {
      frameSize := 0,
      maxCalleeStack := 0,
      regions := [] },
    blockIns := [
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64), (.gpr 4#5, .i64)], hasFlags := false }
    ],
    retRegs := [] }

-- Block 0 (%0=x0, %1=x1, %2=x2, %3=x3, %4=x4)
@[expose] def bzWriteClose_ir_0 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %5
      .pure .or64 [0, 1],  -- %6
      .pure (.const64 0x0#64) [],  -- %7
      .pure (.const64 0x0#64) [],  -- %8
      .pure .or64 [1, 0],  -- %9
      .pure (.const64 0x0#64) [],  -- %10
      .pure (.const64 0x0#64) [],  -- %11
      .pure .or64 [1, 0]  -- %12
    ],
    term := .tailCall 0 [12, 11, 10, 9, 3, 6, 0] }

@[expose] def bzWriteCloseIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64, .i64, .i64, .i64, .i64],
    retTys := [],
    allocas := [],
    blocks := [bzWriteClose_ir_0] }

private def bzWriteCloseBlockOffs : List Nat := [0]

private def bzWriteCloseChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  [([], bzWriteClose_blkBytes_0)]

private def bzWriteCloseTail : List (BitVec 8) := []

private theorem bzWriteClose_meta_ok :
    checkFnCertMeta bZ2_bzWriteCloseAtom bzWriteCloseMachCFG bzWriteCloseHints bzWriteCloseIR bzWriteCloseChunks bzWriteCloseTail bzWriteCloseBlockOffs = true := by
  decide +kernel

private theorem bzWriteClose_blk0_mach :
    checkFnMachBlockBytes bZ2_bzWriteCloseAtom.relocs bzWriteClose_blkBytes_0 bzWriteClose_blk_0 = true := by
  decide +kernel
private theorem bzWriteClose_blk0_lift :
    (liftFnBlockFast bzWriteCloseBlockOffs bzWriteCloseHints 0 bzWriteClose_blk_0 == some bzWriteClose_ir_0) = true := by
  decide +kernel

theorem bzWriteClose_decompiled :
    checkFnDecompiled bZ2_bzWriteCloseAtom bzWriteCloseMachCFG bzWriteCloseHints bzWriteCloseIR = true :=
  checkFnDecompiled_of_perBlock bzWriteCloseChunks bzWriteCloseTail bzWriteCloseBlockOffs bzWriteClose_meta_ok
    (.cons bzWriteClose_blk0_mach .nil)
    (.cons bzWriteClose_blk0_lift .nil)

theorem bzWriteClose_all64 : bzWriteCloseHints.allBlockIn64 = true := by
  decide +kernel

theorem bzWriteClose_relocs_eq : bZ2_bzWriteCloseAtom.relocs = [{ offset := 0xc, kind := .jump26, target := .sym "BZ2_bzWriteClose64" false, addend := 0 }] := rfl

theorem bzWriteClose_noVen (pl : LinkPlacement) {sym : TargetRef}
    (hven : ∀ off ∈ [0xc], pl.veneerAt bZ2_bzWriteCloseAtom.id off = none) :
    ∀ r ∈ bZ2_bzWriteCloseAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt bZ2_bzWriteCloseAtom.id r.offset = none := by
  intro r hr hkind _
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hall : (bZ2_bzWriteCloseAtom.relocs.all fun r =>
      !(r.kind == .call26 || r.kind == .jump26) || ([0xc].contains r.offset)) = true := by
    decide +kernel
  have hmem := List.all_eq_true.mp hall r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h] at hnot
  · exact hcon

theorem bzWriteClose_noVen_at (pl : LinkPlacement) {sym : TargetRef} (offs : List Nat)
    (hven : ∀ off ∈ offs, pl.veneerAt bZ2_bzWriteCloseAtom.id off = none)
    (hoffs : (bZ2_bzWriteCloseAtom.relocs.all fun r =>
      !((r.kind == .call26 || r.kind == .jump26) && (r.target == sym)) || offs.contains r.offset) = true := by decide +kernel) :
    ∀ r ∈ bZ2_bzWriteCloseAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt bZ2_bzWriteCloseAtom.id r.offset = none := by
  intro r hr hkind hsym
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hmem := List.all_eq_true.mp hoffs r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h, hsym] at hnot
  · exact hcon

end Bzip2ProofLib.Decomp.BZ2_bzWriteClose
