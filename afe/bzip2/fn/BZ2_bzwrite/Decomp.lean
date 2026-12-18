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
# Decompiled `LowIR` + Translation Certificate for `bzwrite` (`.text.BZ2_bzwrite`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Bzip2ProofLib.Decomp.BZ2_bzwrite

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift Bzip2ProofLib.Atoms.Bzlib

-- SymId 0: BZ2_bzWrite (4 args -> 0 rets)

private def bzwrite_blkBytes_0 : List (BitVec 8) :=
  [0xfd#8, 0x7b#8, 0xbe#8, 0xa9#8, 0xf3#8, 0x0b#8, 0x00#8, 0xf9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0xf3#8, 0x03#8, 0x02#8, 0x2a#8, 0xe2#8, 0x03#8, 0x01#8, 0xaa#8, 0xe1#8, 0x03#8, 0x00#8, 0xaa#8, 0xa0#8, 0x73#8, 0x00#8, 0x91#8, 0xe3#8, 0x03#8, 0x13#8, 0x2a#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xa8#8, 0x1f#8, 0x40#8, 0xb9#8, 0x1f#8, 0x01#8, 0x00#8, 0x71#8, 0x60#8, 0x02#8, 0x9f#8, 0x5a#8, 0xf3#8, 0x0b#8, 0x40#8, 0xf9#8, 0xfd#8, 0x7b#8, 0xc2#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def bzwrite_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex (.sp) 0xffffffffffffffe0#64) },
      { inst := .str .X64 (.gpr 19#5) (.Offset (.sp) 0x10#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 29#5) (.sp) 0#12 false },
      { inst := .logicalShift .W32 .ORR (.gpr 19#5) (.xzr) (.gpr 2#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 1#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 29#5) 28#12 false },
      { inst := .logicalShift .W32 .ORR (.gpr 3#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym "BZ2_bzWrite" false) 4 0 },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 29#5) 0x1c#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 0#12 false },
      { inst := .condSelect .W32 .CSINV (.gpr 0#5) (.gpr 19#5) (.xzr) .EQ },
      { inst := .ldr .W64 .X64 false (.gpr 19#5) (.Offset (.sp) 0x10#64) },
      { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex (.sp) 0x20#64) }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

@[expose] def bzwriteMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [(.sym "BZ2_bzWrite" false, 4, 0)],
    blocks := [bzwrite_blk_0] }

@[expose] def bzwriteHints : FnHints :=
  { layout := {
      frameSize := 32,
      maxCalleeStack := 0,
      regions := [.slot 0 0 8, .slot 1 8 8, .slot 2 16 8, .pad 24 4, .alloca 0 28 4] },
    blockIns := [
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64)], hasFlags := false }
    ],
    retRegs := [(.gpr 0#5, .i64)] }

-- Block 0 (%0=x0, %1=x1, %2=x2)
@[expose] def bzwrite_ir_0 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %3
      .pure .trunc64to32 [1],  -- %4
      .pure .or32 [1, 0],  -- %5
      .pure (.const64 0x0#64) [],  -- %6
      .pure .or64 [0, 5],  -- %7
      .pure (.const64 0x0#64) [],  -- %8
      .pure .or64 [0, 8],  -- %9
      .pure (.const32 0x0#32) [],  -- %10
      .pure .or32 [0, 5],  -- %11
      .pure (.allocaAddr 0 0) [],  -- %12
      .pure .zext32to64 [1],  -- %13
      .call 0 [1, 4, 6, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 0) [],  -- %14
      .load .W32 false false 0,  -- %15
      .pure (.const32 0x0#32) [],  -- %16
      .pure .sub32 [1, 0],  -- %17
      .pure .subFlags32 [2, 1],  -- %18
      .pure (.const32 0x0#32) [],  -- %19
      .pure (.csinv32 .EQ) [14, 0, 1],  -- %20
      .pure .zext32to64 [0]  -- %21
    ],
    term := .ret [0] }

@[expose] def bzwriteIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64, .i64, .i64],
    retTys := [.i64],
    allocas := [4],
    blocks := [bzwrite_ir_0] }

private def bzwriteBlockOffs : List Nat := [0]

private def bzwriteChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  [([], bzwrite_blkBytes_0)]

private def bzwriteTail : List (BitVec 8) := []

private theorem bzwrite_meta_ok :
    checkFnCertMeta bZ2_bzwriteAtom bzwriteMachCFG bzwriteHints bzwriteIR bzwriteChunks bzwriteTail bzwriteBlockOffs = true := by
  decide +kernel

private theorem bzwrite_blk0_mach :
    checkFnMachBlockBytes bZ2_bzwriteAtom.relocs bzwrite_blkBytes_0 bzwrite_blk_0 = true := by
  decide +kernel
private theorem bzwrite_blk0_lift :
    (liftFnBlockFast bzwriteBlockOffs bzwriteHints 0 bzwrite_blk_0 == some bzwrite_ir_0) = true := by
  decide +kernel

theorem bzwrite_decompiled :
    checkFnDecompiled bZ2_bzwriteAtom bzwriteMachCFG bzwriteHints bzwriteIR = true :=
  checkFnDecompiled_of_perBlock bzwriteChunks bzwriteTail bzwriteBlockOffs bzwrite_meta_ok
    (.cons bzwrite_blk0_mach .nil)
    (.cons bzwrite_blk0_lift .nil)

theorem bzwrite_all64 : bzwriteHints.allBlockIn64 = true := by
  decide +kernel

theorem bzwrite_relocs_eq : bZ2_bzwriteAtom.relocs = [{ offset := 0x20, kind := .call26, target := .sym "BZ2_bzWrite" false, addend := 0 }] := rfl

theorem bzwrite_noVen (pl : LinkPlacement) {sym : TargetRef}
    (hven : ∀ off ∈ [0x20], pl.veneerAt bZ2_bzwriteAtom.id off = none) :
    ∀ r ∈ bZ2_bzwriteAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt bZ2_bzwriteAtom.id r.offset = none := by
  intro r hr hkind _
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hall : (bZ2_bzwriteAtom.relocs.all fun r =>
      !(r.kind == .call26 || r.kind == .jump26) || ([0x20].contains r.offset)) = true := by
    decide +kernel
  have hmem := List.all_eq_true.mp hall r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h] at hnot
  · exact hcon

theorem bzwrite_noVen_at (pl : LinkPlacement) {sym : TargetRef} (offs : List Nat)
    (hven : ∀ off ∈ offs, pl.veneerAt bZ2_bzwriteAtom.id off = none)
    (hoffs : (bZ2_bzwriteAtom.relocs.all fun r =>
      !((r.kind == .call26 || r.kind == .jump26) && (r.target == sym)) || offs.contains r.offset) = true := by decide +kernel) :
    ∀ r ∈ bZ2_bzwriteAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt bZ2_bzwriteAtom.id r.offset = none := by
  intro r hr hkind hsym
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hmem := List.all_eq_true.mp hoffs r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h, hsym] at hnot
  · exact hcon

end Bzip2ProofLib.Decomp.BZ2_bzwrite
