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
# Decompiled `LowIR` + Translation Certificate for `bzopen` (`.text.BZ2_bzopen`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Bzip2ProofLib.Decomp.BZ2_bzopen

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift Bzip2ProofLib.Atoms.Bzlib

-- SymId 0: atom:bzopen_or_bzdopenAtomId (4 args -> 1 rets)

private def bzopen_blkBytes_0 : List (BitVec 8) :=
  [0xe2#8, 0x03#8, 0x01#8, 0xaa#8, 0x01#8, 0x00#8, 0x80#8, 0x12#8, 0xe3#8, 0x03#8, 0x1f#8, 0x2a#8, 0x00#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def bzopen_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 1#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVN (.gpr 1#5) 0x0#16 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 3#5) (.xzr) (.xzr) .LSL 0 }
    ],
    term := some { inst := .b 0x0#64, reloc := .jump26 0 (.atom bzopen_or_bzdopenAtomId 0) 4 } }

@[expose] def bzopenMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [(.atom bzopen_or_bzdopenAtomId 0, 4, 1)],
    blocks := [bzopen_blk_0] }

@[expose] def bzopenHints : FnHints :=
  { layout := {
      frameSize := 0,
      maxCalleeStack := 0,
      regions := [] },
    blockIns := [
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64)], hasFlags := false }
    ],
    retRegs := [(.gpr 0#5, .i64)] }

-- Block 0 (%0=x0, %1=x1)
@[expose] def bzopen_ir_0 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %2
      .pure .or64 [0, 1],  -- %3
      .pure (.const32 0xffffffff#32) [],  -- %4
      .pure (.const32 0x0#32) [],  -- %5
      .pure (.const32 0x0#32) [],  -- %6
      .pure .or32 [1, 0],  -- %7
      .pure .zext32to64 [3],  -- %8
      .pure .zext32to64 [1]  -- %9
    ],
    term := .tailCall 0 [9, 1, 6, 0] }

@[expose] def bzopenIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64, .i64],
    retTys := [.i64],
    allocas := [],
    blocks := [bzopen_ir_0] }

private def bzopenBlockOffs : List Nat := [0]

private def bzopenChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  [([], bzopen_blkBytes_0)]

private def bzopenTail : List (BitVec 8) := []

private theorem bzopen_meta_ok :
    checkFnCertMeta bZ2_bzopenAtom bzopenMachCFG bzopenHints bzopenIR bzopenChunks bzopenTail bzopenBlockOffs = true := by
  decide +kernel

private theorem bzopen_blk0_mach :
    checkFnMachBlockBytes bZ2_bzopenAtom.relocs bzopen_blkBytes_0 bzopen_blk_0 = true := by
  decide +kernel
private theorem bzopen_blk0_lift :
    (liftFnBlockFast bzopenBlockOffs bzopenHints 0 bzopen_blk_0 == some bzopen_ir_0) = true := by
  decide +kernel

theorem bzopen_decompiled :
    checkFnDecompiled bZ2_bzopenAtom bzopenMachCFG bzopenHints bzopenIR = true :=
  checkFnDecompiled_of_perBlock bzopenChunks bzopenTail bzopenBlockOffs bzopen_meta_ok
    (.cons bzopen_blk0_mach .nil)
    (.cons bzopen_blk0_lift .nil)

theorem bzopen_all64 : bzopenHints.allBlockIn64 = true := by
  decide +kernel

theorem bzopen_relocs_eq : bZ2_bzopenAtom.relocs = [{ offset := 0xc, kind := .jump26, target := .atom bzopen_or_bzdopenAtomId 0, addend := 0 }] := rfl

theorem bzopen_noVen (pl : LinkPlacement) {sym : TargetRef}
    (hven : ∀ off ∈ [0xc], pl.veneerAt bZ2_bzopenAtom.id off = none) :
    ∀ r ∈ bZ2_bzopenAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt bZ2_bzopenAtom.id r.offset = none := by
  intro r hr hkind _
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hall : (bZ2_bzopenAtom.relocs.all fun r =>
      !(r.kind == .call26 || r.kind == .jump26) || ([0xc].contains r.offset)) = true := by
    decide +kernel
  have hmem := List.all_eq_true.mp hall r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h] at hnot
  · exact hcon

theorem bzopen_noVen_at (pl : LinkPlacement) {sym : TargetRef} (offs : List Nat)
    (hven : ∀ off ∈ offs, pl.veneerAt bZ2_bzopenAtom.id off = none)
    (hoffs : (bZ2_bzopenAtom.relocs.all fun r =>
      !((r.kind == .call26 || r.kind == .jump26) && (r.target == sym)) || offs.contains r.offset) = true := by decide +kernel) :
    ∀ r ∈ bZ2_bzopenAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt bZ2_bzopenAtom.id r.offset = none := by
  intro r hr hkind hsym
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hmem := List.all_eq_true.mp hoffs r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h, hsym] at hnot
  · exact hcon

end Bzip2ProofLib.Decomp.BZ2_bzopen
