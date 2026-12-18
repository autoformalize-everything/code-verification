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
# Decompiled `LowIR` + Translation Certificate for `default_bzalloc` (`.text.default_bzalloc`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Bzip2ProofLib.Decomp.default_bzalloc

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift Bzip2ProofLib.Atoms.Bzlib

-- SymId 0: malloc (1 args -> 1 rets)

private def default_bzalloc_blkBytes_0 : List (BitVec 8) :=
  [0x48#8, 0x7c#8, 0x01#8, 0x1b#8, 0x00#8, 0x7d#8, 0x40#8, 0x93#8, 0x00#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def default_bzalloc_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .dataProc3 .W32 .MADD (.gpr 8#5) (.gpr 2#5) (.gpr 1#5) (.xzr) },
      { inst := .bitfield .W64 .SBFM (.gpr 0#5) (.gpr 8#5) 0 31 }
    ],
    term := some { inst := .b 0x0#64, reloc := .jump26 0 (.sym "malloc" false) 1 } }

@[expose] def default_bzallocMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [(.sym "malloc" false, 1, 1)],
    blocks := [default_bzalloc_blk_0] }

@[expose] def default_bzallocHints : FnHints :=
  { layout := {
      frameSize := 0,
      maxCalleeStack := 0,
      regions := [] },
    blockIns := [
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64)], hasFlags := false }
    ],
    retRegs := [(.gpr 0#5, .i64)] }

-- Block 0 (%0=x0, %1=x1, %2=x2)
@[expose] def default_bzalloc_ir_0 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [0],  -- %3
      .pure .trunc64to32 [2],  -- %4
      .pure .mul32 [1, 0],  -- %5
      .pure .zext32to64 [0],  -- %6
      .pure (.sbfm64 0 31) [0]  -- %7
    ],
    term := .tailCall 0 [0] }

@[expose] def default_bzallocIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64, .i64, .i64],
    retTys := [.i64],
    allocas := [],
    blocks := [default_bzalloc_ir_0] }

private def default_bzallocBlockOffs : List Nat := [0]

private def default_bzallocChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  [([], default_bzalloc_blkBytes_0)]

private def default_bzallocTail : List (BitVec 8) := []

private theorem default_bzalloc_meta_ok :
    checkFnCertMeta default_bzallocAtom default_bzallocMachCFG default_bzallocHints default_bzallocIR default_bzallocChunks default_bzallocTail default_bzallocBlockOffs = true := by
  decide +kernel

private theorem default_bzalloc_blk0_mach :
    checkFnMachBlockBytes default_bzallocAtom.relocs default_bzalloc_blkBytes_0 default_bzalloc_blk_0 = true := by
  decide +kernel
private theorem default_bzalloc_blk0_lift :
    (liftFnBlockFast default_bzallocBlockOffs default_bzallocHints 0 default_bzalloc_blk_0 == some default_bzalloc_ir_0) = true := by
  decide +kernel

theorem default_bzalloc_decompiled :
    checkFnDecompiled default_bzallocAtom default_bzallocMachCFG default_bzallocHints default_bzallocIR = true :=
  checkFnDecompiled_of_perBlock default_bzallocChunks default_bzallocTail default_bzallocBlockOffs default_bzalloc_meta_ok
    (.cons default_bzalloc_blk0_mach .nil)
    (.cons default_bzalloc_blk0_lift .nil)

theorem default_bzalloc_all64 : default_bzallocHints.allBlockIn64 = true := by
  decide +kernel

theorem default_bzalloc_relocs_eq : default_bzallocAtom.relocs = [{ offset := 0x8, kind := .jump26, target := .sym "malloc" false, addend := 0 }] := rfl

theorem default_bzalloc_noVen (pl : LinkPlacement) {sym : TargetRef}
    (hven : ∀ off ∈ [0x8], pl.veneerAt default_bzallocAtom.id off = none) :
    ∀ r ∈ default_bzallocAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt default_bzallocAtom.id r.offset = none := by
  intro r hr hkind _
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hall : (default_bzallocAtom.relocs.all fun r =>
      !(r.kind == .call26 || r.kind == .jump26) || ([0x8].contains r.offset)) = true := by
    decide +kernel
  have hmem := List.all_eq_true.mp hall r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h] at hnot
  · exact hcon

theorem default_bzalloc_noVen_at (pl : LinkPlacement) {sym : TargetRef} (offs : List Nat)
    (hven : ∀ off ∈ offs, pl.veneerAt default_bzallocAtom.id off = none)
    (hoffs : (default_bzallocAtom.relocs.all fun r =>
      !((r.kind == .call26 || r.kind == .jump26) && (r.target == sym)) || offs.contains r.offset) = true := by decide +kernel) :
    ∀ r ∈ default_bzallocAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt default_bzallocAtom.id r.offset = none := by
  intro r hr hkind hsym
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hmem := List.all_eq_true.mp hoffs r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h, hsym] at hnot
  · exact hcon

end Bzip2ProofLib.Decomp.default_bzalloc
