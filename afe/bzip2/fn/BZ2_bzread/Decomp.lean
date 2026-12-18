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
# Decompiled `LowIR` + Translation Certificate for `bzread` (`.text.BZ2_bzread`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Bzip2ProofLib.Decomp.BZ2_bzread

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift Bzip2ProofLib.Atoms.Bzlib

-- SymId 0: BZ2_bzRead (4 args -> 1 rets)

private def bzread_blkBytes_0 : List (BitVec 8) :=
  [0x09#8, 0xe8#8, 0x53#8, 0xb9#8, 0x3f#8, 0x11#8, 0x00#8, 0x71#8, 0x61#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def bzread_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.Offset (.gpr 0#5) 0x13e8#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 9#5) 4#12 false }
    ],
    term := some { inst := .bCond .NE 0xc#64 } }

private def bzread_blkBytes_1 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x1f#8, 0x2a#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def bzread_blk_1 : FnMachBlock :=
  { startOff := 12,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 0#5) (.xzr) (.xzr) .LSL 0 }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

private def bzread_blkBytes_2 : List (BitVec 8) :=
  [0xff#8, 0x83#8, 0x00#8, 0xd1#8, 0xfd#8, 0x7b#8, 0x01#8, 0xa9#8, 0xfd#8, 0x43#8, 0x00#8, 0x91#8, 0xe8#8, 0x03#8, 0x00#8, 0xaa#8, 0xe3#8, 0x03#8, 0x02#8, 0x2a#8, 0xe2#8, 0x03#8, 0x01#8, 0xaa#8, 0xa0#8, 0x13#8, 0x00#8, 0xd1#8, 0xe1#8, 0x03#8, 0x08#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xa8#8, 0xc3#8, 0x5f#8, 0xb8#8, 0xfd#8, 0x7b#8, 0x41#8, 0xa9#8, 0x1f#8, 0x79#8, 0x1d#8, 0x72#8, 0x00#8, 0x00#8, 0x9f#8, 0x5a#8, 0xff#8, 0x83#8, 0x00#8, 0x91#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def bzread_blk_2 : FnMachBlock :=
  { startOff := 20,
    insts := [
      { inst := .addSubImm .W64 .SUB (.sp) (.sp) 32#12 false },
      { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.Offset (.sp) 0x10#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 29#5) (.sp) 16#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 8#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 3#5) (.xzr) (.gpr 2#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 1#5) .LSL 0 },
      { inst := .addSubImm .W64 .SUB (.gpr 0#5) (.gpr 29#5) 4#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 8#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym "BZ2_bzRead" false) 4 1 },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffffc#64) },
      { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.Offset (.sp) 0x10#64) },
      { inst := .logicalImm .W32 .ANDS (.xzr) (.gpr 8#5) 0xfffffffbfffffffb#64 },
      { inst := .condSelect .W32 .CSINV (.gpr 0#5) (.gpr 0#5) (.xzr) .EQ },
      { inst := .addSubImm .W64 .ADD (.sp) (.sp) 32#12 false }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

@[expose] def bzreadMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [(.sym "BZ2_bzRead" false, 4, 1)],
    blocks := [bzread_blk_0, bzread_blk_1, bzread_blk_2] }

@[expose] def bzreadHints : FnHints :=
  { layout := {
      frameSize := 32,
      maxCalleeStack := 0,
      regions := [.pad 0 12, .alloca 0 12 4, .slot 0 16 8, .slot 1 24 8] },
    blockIns := [
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 2#5, .i64), (.gpr 1#5, .i64)], hasFlags := false }
    ],
    retRegs := [(.gpr 0#5, .i64)] }

-- Block 0 (%0=x0, %1=x1, %2=x2)
@[expose] def bzread_ir_0 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0x13e8#64) [],  -- %3
      .pure .add64 [3, 0],  -- %4
      .load .W32 false false 0,  -- %5
      .pure (.const32 0x4#32) [],  -- %6
      .pure .sub32 [1, 0],  -- %7
      .pure .subFlags32 [2, 1]  -- %8
    ],
    term := .condBr (.flags .NE 0) 2 [8, 6, 7] 1 [] }

-- Block 1 (no params)
@[expose] def bzread_ir_1 : BasicBlock :=
  { params := [],
    ops := [
      .pure (.const32 0x0#32) [],  -- %0
      .pure (.const32 0x0#32) [],  -- %1
      .pure .or32 [1, 0],  -- %2
      .pure .zext32to64 [0]  -- %3
    ],
    term := .ret [0] }

-- Block 2 (%0=x0, %1=x2, %2=x1)
@[expose] def bzread_ir_2 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %3
      .pure .or64 [0, 3],  -- %4
      .pure (.const32 0x0#32) [],  -- %5
      .pure .trunc64to32 [4],  -- %6
      .pure .or32 [1, 0],  -- %7
      .pure (.const64 0x0#64) [],  -- %8
      .pure .or64 [0, 6],  -- %9
      .pure (.const64 0x0#64) [],  -- %10
      .pure .or64 [0, 6],  -- %11
      .pure (.allocaAddr 0 0) [],  -- %12
      .pure .zext32to64 [5],  -- %13
      .call 0 [1, 2, 4, 0] 1,  -- %14
      .pure (.allocaAddr 0 4) [],  -- %15
      .pure (.const64 0xfffffffffffffffc#64) [],  -- %16
      .pure .add64 [1, 0],  -- %17
      .load .W32 false false 0,  -- %18
      .pure (.const32 0xfffffffb#32) [],  -- %19
      .pure .and32 [1, 0],  -- %20
      .pure .andFlags32 [2, 1],  -- %21
      .pure .trunc64to32 [7],  -- %22
      .pure (.const32 0x0#32) [],  -- %23
      .pure (.csinv32 .EQ) [1, 0, 2],  -- %24
      .pure .zext32to64 [0]  -- %25
    ],
    term := .ret [0] }

@[expose] def bzreadIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64, .i64, .i64],
    retTys := [.i64],
    allocas := [4],
    blocks := [bzread_ir_0, bzread_ir_1, bzread_ir_2] }

private def bzreadBlockOffs : List Nat := [0, 12, 20]

private def bzreadChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  [([], bzread_blkBytes_0), ([], bzread_blkBytes_1), ([], bzread_blkBytes_2)]

private def bzreadTail : List (BitVec 8) := []

private theorem bzread_meta_ok :
    checkFnCertMeta bZ2_bzreadAtom bzreadMachCFG bzreadHints bzreadIR bzreadChunks bzreadTail bzreadBlockOffs = true := by
  decide +kernel

private theorem bzread_blk0_mach :
    checkFnMachBlockBytes bZ2_bzreadAtom.relocs bzread_blkBytes_0 bzread_blk_0 = true := by
  decide +kernel
private theorem bzread_blk0_lift :
    (liftFnBlockFast bzreadBlockOffs bzreadHints 0 bzread_blk_0 == some bzread_ir_0) = true := by
  decide +kernel
private theorem bzread_blk1_mach :
    checkFnMachBlockBytes bZ2_bzreadAtom.relocs bzread_blkBytes_1 bzread_blk_1 = true := by
  decide +kernel
private theorem bzread_blk1_lift :
    (liftFnBlockFast bzreadBlockOffs bzreadHints 1 bzread_blk_1 == some bzread_ir_1) = true := by
  decide +kernel
private theorem bzread_blk2_mach :
    checkFnMachBlockBytes bZ2_bzreadAtom.relocs bzread_blkBytes_2 bzread_blk_2 = true := by
  decide +kernel
private theorem bzread_blk2_lift :
    (liftFnBlockFast bzreadBlockOffs bzreadHints 2 bzread_blk_2 == some bzread_ir_2) = true := by
  decide +kernel

theorem bzread_decompiled :
    checkFnDecompiled bZ2_bzreadAtom bzreadMachCFG bzreadHints bzreadIR = true :=
  checkFnDecompiled_of_perBlock bzreadChunks bzreadTail bzreadBlockOffs bzread_meta_ok
    (.cons bzread_blk0_mach (.cons bzread_blk1_mach (.cons bzread_blk2_mach .nil)))
    (.cons bzread_blk0_lift (.cons bzread_blk1_lift (.cons bzread_blk2_lift .nil)))

theorem bzread_all64 : bzreadHints.allBlockIn64 = true := by
  decide +kernel

theorem bzread_relocs_eq : bZ2_bzreadAtom.relocs = [{ offset := 0x34, kind := .call26, target := .sym "BZ2_bzRead" false, addend := 0 }] := rfl

theorem bzread_noVen (pl : LinkPlacement) {sym : TargetRef}
    (hven : ∀ off ∈ [0x34], pl.veneerAt bZ2_bzreadAtom.id off = none) :
    ∀ r ∈ bZ2_bzreadAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt bZ2_bzreadAtom.id r.offset = none := by
  intro r hr hkind _
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hall : (bZ2_bzreadAtom.relocs.all fun r =>
      !(r.kind == .call26 || r.kind == .jump26) || ([0x34].contains r.offset)) = true := by
    decide +kernel
  have hmem := List.all_eq_true.mp hall r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h] at hnot
  · exact hcon

theorem bzread_noVen_at (pl : LinkPlacement) {sym : TargetRef} (offs : List Nat)
    (hven : ∀ off ∈ offs, pl.veneerAt bZ2_bzreadAtom.id off = none)
    (hoffs : (bZ2_bzreadAtom.relocs.all fun r =>
      !((r.kind == .call26 || r.kind == .jump26) && (r.target == sym)) || offs.contains r.offset) = true := by decide +kernel) :
    ∀ r ∈ bZ2_bzreadAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt bZ2_bzreadAtom.id r.offset = none := by
  intro r hr hkind hsym
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hmem := List.all_eq_true.mp hoffs r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h, hsym] at hnot
  · exact hcon

end Bzip2ProofLib.Decomp.BZ2_bzread
