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
# Decompiled `LowIR` + Translation Certificate for `bsPutUChar` (`.text.bsPutUChar`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Bzip2ProofLib.Decomp.bsPutUChar

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift Bzip2ProofLib.Atoms.Compress

-- SymId 0: atom:bsWAtomId (3 args -> 0 rets)

private def bsPutUChar_blkBytes_0 : List (BitVec 8) :=
  [0x22#8, 0x1c#8, 0x00#8, 0x12#8, 0x01#8, 0x01#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def bsPutUChar_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .logicalImm .W32 .AND (.gpr 2#5) (.gpr 1#5) 0xff000000ff#64 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x8#16 0 }
    ],
    term := some { inst := .b 0x0#64, reloc := .jump26 0 (.atom bsWAtomId 0) 3 } }

@[expose] def bsPutUCharMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [(.atom bsWAtomId 0, 3, 0)],
    blocks := [bsPutUChar_blk_0] }

@[expose] def bsPutUCharHints : FnHints :=
  { layout := {
      frameSize := 0,
      maxCalleeStack := 0,
      regions := [] },
    blockIns := [
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64)], hasFlags := false }
    ],
    retRegs := [] }

-- Block 0 (%0=x0, %1=x1)
@[expose] def bsPutUChar_ir_0 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure .trunc64to32 [0],  -- %2
      .pure (.const32 0xff#32) [],  -- %3
      .pure .and32 [1, 0],  -- %4
      .pure (.const32 0x8#32) [],  -- %5
      .pure .zext32to64 [0],  -- %6
      .pure .zext32to64 [2]  -- %7
    ],
    term := .tailCall 0 [7, 1, 0] }

@[expose] def bsPutUCharIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64, .i64],
    retTys := [],
    allocas := [],
    blocks := [bsPutUChar_ir_0] }

private def bsPutUCharBlockOffs : List Nat := [0]

private def bsPutUCharChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  [([], bsPutUChar_blkBytes_0)]

private def bsPutUCharTail : List (BitVec 8) := []

private theorem bsPutUChar_meta_ok :
    checkFnCertMeta bsPutUCharAtom bsPutUCharMachCFG bsPutUCharHints bsPutUCharIR bsPutUCharChunks bsPutUCharTail bsPutUCharBlockOffs = true := by
  decide +kernel

private theorem bsPutUChar_blk0_mach :
    checkFnMachBlockBytes bsPutUCharAtom.relocs bsPutUChar_blkBytes_0 bsPutUChar_blk_0 = true := by
  decide +kernel
private theorem bsPutUChar_blk0_lift :
    (liftFnBlockFast bsPutUCharBlockOffs bsPutUCharHints 0 bsPutUChar_blk_0 == some bsPutUChar_ir_0) = true := by
  decide +kernel

theorem bsPutUChar_decompiled :
    checkFnDecompiled bsPutUCharAtom bsPutUCharMachCFG bsPutUCharHints bsPutUCharIR = true :=
  checkFnDecompiled_of_perBlock bsPutUCharChunks bsPutUCharTail bsPutUCharBlockOffs bsPutUChar_meta_ok
    (.cons bsPutUChar_blk0_mach .nil)
    (.cons bsPutUChar_blk0_lift .nil)

theorem bsPutUChar_all64 : bsPutUCharHints.allBlockIn64 = true := by
  decide +kernel

theorem bsPutUChar_relocs_eq : bsPutUCharAtom.relocs = [{ offset := 0x8, kind := .jump26, target := .atom bsWAtomId 0, addend := 0 }] := rfl

theorem bsPutUChar_noVen (pl : LinkPlacement) {sym : TargetRef}
    (hven : ∀ off ∈ [0x8], pl.veneerAt bsPutUCharAtom.id off = none) :
    ∀ r ∈ bsPutUCharAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt bsPutUCharAtom.id r.offset = none := by
  intro r hr hkind _
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hall : (bsPutUCharAtom.relocs.all fun r =>
      !(r.kind == .call26 || r.kind == .jump26) || ([0x8].contains r.offset)) = true := by
    decide +kernel
  have hmem := List.all_eq_true.mp hall r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h] at hnot
  · exact hcon

theorem bsPutUChar_noVen_at (pl : LinkPlacement) {sym : TargetRef} (offs : List Nat)
    (hven : ∀ off ∈ offs, pl.veneerAt bsPutUCharAtom.id off = none)
    (hoffs : (bsPutUCharAtom.relocs.all fun r =>
      !((r.kind == .call26 || r.kind == .jump26) && (r.target == sym)) || offs.contains r.offset) = true := by decide +kernel) :
    ∀ r ∈ bsPutUCharAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt bsPutUCharAtom.id r.offset = none := by
  intro r hr hkind hsym
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hmem := List.all_eq_true.mp hoffs r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h, hsym] at hnot
  · exact hcon

end Bzip2ProofLib.Decomp.bsPutUChar
