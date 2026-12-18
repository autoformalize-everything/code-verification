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
# Decompiled `LowIR` + Translation Certificate for `default_bzfree` (`.text.default_bzfree`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Bzip2ProofLib.Decomp.default_bzfree

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift Bzip2ProofLib.Atoms.Bzlib

-- SymId 0: free (1 args -> 0 rets)

private def default_bzfree_blkBytes_0 : List (BitVec 8) :=
  [0x61#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def default_bzfree_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 1#5) 0xc#64 } }

private def default_bzfree_blkBytes_1 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x01#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def default_bzfree_blk_1 : FnMachBlock :=
  { startOff := 4,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 1#5) .LSL 0 }
    ],
    term := some { inst := .b 0x0#64, reloc := .jump26 0 (.sym "free" false) 1 } }

private def default_bzfree_blkBytes_2 : List (BitVec 8) :=
  [0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def default_bzfree_blk_2 : FnMachBlock :=
  { startOff := 12,
    insts := [
    ],
    term := some { inst := .ret (.gpr 30#5) } }

@[expose] def default_bzfreeMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [(.sym "free" false, 1, 0)],
    blocks := [default_bzfree_blk_0, default_bzfree_blk_1, default_bzfree_blk_2] }

@[expose] def default_bzfreeHints : FnHints :=
  { layout := {
      frameSize := 0,
      maxCalleeStack := 0,
      regions := [] },
    blockIns := [
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 1#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [], hasFlags := false }
    ],
    retRegs := [] }

-- Block 0 (%0=x0, %1=x1)
@[expose] def default_bzfree_ir_0 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 0) 2 [] 1 [0] }

-- Block 1 (%0=x1)
@[expose] def default_bzfree_ir_1 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %1
      .pure .or64 [0, 1]  -- %2
    ],
    term := .tailCall 0 [0] }

-- Block 2 (no params)
@[expose] def default_bzfree_ir_2 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .ret [] }

@[expose] def default_bzfreeIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64, .i64],
    retTys := [],
    allocas := [],
    blocks := [default_bzfree_ir_0, default_bzfree_ir_1, default_bzfree_ir_2] }

private def default_bzfreeBlockOffs : List Nat := [0, 4, 12]

private def default_bzfreeChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  [([], default_bzfree_blkBytes_0), ([], default_bzfree_blkBytes_1), ([], default_bzfree_blkBytes_2)]

private def default_bzfreeTail : List (BitVec 8) := []

private theorem default_bzfree_meta_ok :
    checkFnCertMeta default_bzfreeAtom default_bzfreeMachCFG default_bzfreeHints default_bzfreeIR default_bzfreeChunks default_bzfreeTail default_bzfreeBlockOffs = true := by
  decide +kernel

private theorem default_bzfree_blk0_mach :
    checkFnMachBlockBytes default_bzfreeAtom.relocs default_bzfree_blkBytes_0 default_bzfree_blk_0 = true := by
  decide +kernel
private theorem default_bzfree_blk0_lift :
    (liftFnBlockFast default_bzfreeBlockOffs default_bzfreeHints 0 default_bzfree_blk_0 == some default_bzfree_ir_0) = true := by
  decide +kernel
private theorem default_bzfree_blk1_mach :
    checkFnMachBlockBytes default_bzfreeAtom.relocs default_bzfree_blkBytes_1 default_bzfree_blk_1 = true := by
  decide +kernel
private theorem default_bzfree_blk1_lift :
    (liftFnBlockFast default_bzfreeBlockOffs default_bzfreeHints 1 default_bzfree_blk_1 == some default_bzfree_ir_1) = true := by
  decide +kernel
private theorem default_bzfree_blk2_mach :
    checkFnMachBlockBytes default_bzfreeAtom.relocs default_bzfree_blkBytes_2 default_bzfree_blk_2 = true := by
  decide +kernel
private theorem default_bzfree_blk2_lift :
    (liftFnBlockFast default_bzfreeBlockOffs default_bzfreeHints 2 default_bzfree_blk_2 == some default_bzfree_ir_2) = true := by
  decide +kernel

theorem default_bzfree_decompiled :
    checkFnDecompiled default_bzfreeAtom default_bzfreeMachCFG default_bzfreeHints default_bzfreeIR = true :=
  checkFnDecompiled_of_perBlock default_bzfreeChunks default_bzfreeTail default_bzfreeBlockOffs default_bzfree_meta_ok
    (.cons default_bzfree_blk0_mach (.cons default_bzfree_blk1_mach (.cons default_bzfree_blk2_mach .nil)))
    (.cons default_bzfree_blk0_lift (.cons default_bzfree_blk1_lift (.cons default_bzfree_blk2_lift .nil)))

theorem default_bzfree_all64 : default_bzfreeHints.allBlockIn64 = true := by
  decide +kernel

theorem default_bzfree_relocs_eq : default_bzfreeAtom.relocs = [{ offset := 0x8, kind := .jump26, target := .sym "free" false, addend := 0 }] := rfl

theorem default_bzfree_noVen (pl : LinkPlacement) {sym : TargetRef}
    (hven : ∀ off ∈ [0x8], pl.veneerAt default_bzfreeAtom.id off = none) :
    ∀ r ∈ default_bzfreeAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt default_bzfreeAtom.id r.offset = none := by
  intro r hr hkind _
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hall : (default_bzfreeAtom.relocs.all fun r =>
      !(r.kind == .call26 || r.kind == .jump26) || ([0x8].contains r.offset)) = true := by
    decide +kernel
  have hmem := List.all_eq_true.mp hall r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h] at hnot
  · exact hcon

theorem default_bzfree_noVen_at (pl : LinkPlacement) {sym : TargetRef} (offs : List Nat)
    (hven : ∀ off ∈ offs, pl.veneerAt default_bzfreeAtom.id off = none)
    (hoffs : (default_bzfreeAtom.relocs.all fun r =>
      !((r.kind == .call26 || r.kind == .jump26) && (r.target == sym)) || offs.contains r.offset) = true := by decide +kernel) :
    ∀ r ∈ default_bzfreeAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt default_bzfreeAtom.id r.offset = none := by
  intro r hr hkind hsym
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hmem := List.all_eq_true.mp hoffs r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h, hsym] at hnot
  · exact hcon

end Bzip2ProofLib.Decomp.default_bzfree
