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
# Decompiled `LowIR` + Translation Certificate for `myfeof` (`.text.myfeof`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Bzip2ProofLib.Decomp.myfeof

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift Bzip2ProofLib.Atoms.Bzlib

-- SymId 0: fgetc (1 args -> 1 rets)
-- SymId 1: ungetc (2 args -> 1 rets)

private def myfeof_blkBytes_0 : List (BitVec 8) :=
  [0xfd#8, 0x7b#8, 0xbe#8, 0xa9#8, 0xf3#8, 0x0b#8, 0x00#8, 0xf9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0xf3#8, 0x03#8, 0x00#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x1f#8, 0x04#8, 0x00#8, 0x31#8, 0xa0#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def myfeof_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex (.sp) 0xffffffffffffffe0#64) },
      { inst := .str .X64 (.gpr 19#5) (.Offset (.sp) 0x10#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 29#5) (.sp) 0#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 19#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym "fgetc" false) 1 1 },
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 0#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0x14#64 } }

private def myfeof_blkBytes_1 : List (BitVec 8) :=
  [0xe1#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x1f#8, 0x2a#8, 0x02#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def myfeof_blk_1 : FnMachBlock :=
  { startOff := 28,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym "ungetc" false) 2 1 },
      { inst := .logicalShift .W32 .ORR (.gpr 0#5) (.xzr) (.xzr) .LSL 0 }
    ],
    term := some { inst := .b 0x8#64 } }

private def myfeof_blkBytes_2 : List (BitVec 8) :=
  [0x20#8, 0x00#8, 0x80#8, 0x52#8]

@[expose] def myfeof_blk_2 : FnMachBlock :=
  { startOff := 44,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 0#5) 0x1#16 0 }
    ],
    term := none }

private def myfeof_blkBytes_3 : List (BitVec 8) :=
  [0xf3#8, 0x0b#8, 0x40#8, 0xf9#8, 0xfd#8, 0x7b#8, 0xc2#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def myfeof_blk_3 : FnMachBlock :=
  { startOff := 48,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 19#5) (.Offset (.sp) 0x10#64) },
      { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex (.sp) 0x20#64) }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

@[expose] def myfeofMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [(.sym "fgetc" false, 1, 1), (.sym "ungetc" false, 2, 1)],
    blocks := [myfeof_blk_0, myfeof_blk_1, myfeof_blk_2, myfeof_blk_3] }

@[expose] def myfeofHints : FnHints :=
  { layout := {
      frameSize := 32,
      maxCalleeStack := 0,
      regions := [.slot 0 0 8, .slot 1 8 8, .slot 2 16 8, .pad 24 8] },
    blockIns := [
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false },
      { spOff := (-32), symLocs := [(.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
      { spOff := (-32), symLocs := [(.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x19)], ssaLocs := [], hasFlags := false },
      { spOff := (-32), symLocs := [(.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false }
    ],
    retRegs := [(.gpr 0#5, .i64)] }

-- Block 0 (%0=x0)
@[expose] def myfeof_ir_0 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %1
      .pure .or64 [0, 1],  -- %2
      .call 0 [2] 1,  -- %3
      .pure .trunc64to32 [0],  -- %4
      .pure (.const32 0x1#32) [],  -- %5
      .pure .add32 [1, 0],  -- %6
      .pure .addFlags32 [2, 1]  -- %7
    ],
    term := .condBr (.flags .EQ 0) 2 [] 1 [5, 4] }

-- Block 1 (%0=x19, %1=x0)
@[expose] def myfeof_ir_1 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %2
      .pure .or64 [0, 2],  -- %3
      .call 1 [2, 0] 1,  -- %4
      .pure (.const32 0x0#32) [],  -- %5
      .pure (.const32 0x0#32) [],  -- %6
      .pure .or32 [1, 0],  -- %7
      .pure .zext32to64 [0]  -- %8
    ],
    term := .jump 3 [0] }

-- Block 2 (no params)
@[expose] def myfeof_ir_2 : BasicBlock :=
  { params := [],
    ops := [
      .pure (.const32 0x1#32) [],  -- %0
      .pure .zext32to64 [0]  -- %1
    ],
    term := .jump 3 [0] }

-- Block 3 (%0=x0)
@[expose] def myfeof_ir_3 : BasicBlock :=
  { params := [.i64],
    ops := [
    ],
    term := .ret [0] }

@[expose] def myfeofIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64],
    retTys := [.i64],
    allocas := [],
    blocks := [myfeof_ir_0, myfeof_ir_1, myfeof_ir_2, myfeof_ir_3] }

private def myfeofBlockOffs : List Nat := [0, 28, 44, 48]

private def myfeofChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  [([], myfeof_blkBytes_0), ([], myfeof_blkBytes_1), ([], myfeof_blkBytes_2), ([], myfeof_blkBytes_3)]

private def myfeofTail : List (BitVec 8) := []

private theorem myfeof_meta_ok :
    checkFnCertMeta myfeofAtom myfeofMachCFG myfeofHints myfeofIR myfeofChunks myfeofTail myfeofBlockOffs = true := by
  decide +kernel

private theorem myfeof_blk0_mach :
    checkFnMachBlockBytes myfeofAtom.relocs myfeof_blkBytes_0 myfeof_blk_0 = true := by
  decide +kernel
private theorem myfeof_blk0_lift :
    (liftFnBlockFast myfeofBlockOffs myfeofHints 0 myfeof_blk_0 == some myfeof_ir_0) = true := by
  decide +kernel
private theorem myfeof_blk1_mach :
    checkFnMachBlockBytes myfeofAtom.relocs myfeof_blkBytes_1 myfeof_blk_1 = true := by
  decide +kernel
private theorem myfeof_blk1_lift :
    (liftFnBlockFast myfeofBlockOffs myfeofHints 1 myfeof_blk_1 == some myfeof_ir_1) = true := by
  decide +kernel
private theorem myfeof_blk2_mach :
    checkFnMachBlockBytes myfeofAtom.relocs myfeof_blkBytes_2 myfeof_blk_2 = true := by
  decide +kernel
private theorem myfeof_blk2_lift :
    (liftFnBlockFast myfeofBlockOffs myfeofHints 2 myfeof_blk_2 == some myfeof_ir_2) = true := by
  decide +kernel
private theorem myfeof_blk3_mach :
    checkFnMachBlockBytes myfeofAtom.relocs myfeof_blkBytes_3 myfeof_blk_3 = true := by
  decide +kernel
private theorem myfeof_blk3_lift :
    (liftFnBlockFast myfeofBlockOffs myfeofHints 3 myfeof_blk_3 == some myfeof_ir_3) = true := by
  decide +kernel

theorem myfeof_decompiled :
    checkFnDecompiled myfeofAtom myfeofMachCFG myfeofHints myfeofIR = true :=
  checkFnDecompiled_of_perBlock myfeofChunks myfeofTail myfeofBlockOffs myfeof_meta_ok
    (.cons myfeof_blk0_mach (.cons myfeof_blk1_mach (.cons myfeof_blk2_mach (.cons myfeof_blk3_mach .nil))))
    (.cons myfeof_blk0_lift (.cons myfeof_blk1_lift (.cons myfeof_blk2_lift (.cons myfeof_blk3_lift .nil))))

theorem myfeof_all64 : myfeofHints.allBlockIn64 = true := by
  decide +kernel

theorem myfeof_relocs_eq : myfeofAtom.relocs = [{ offset := 0x10, kind := .call26, target := .sym "fgetc" false, addend := 0 }, { offset := 0x20, kind := .call26, target := .sym "ungetc" false, addend := 0 }] := rfl

-- Call/tail-call relocation offsets by target:
--   .sym "fgetc" false => [0x10]
--   .sym "ungetc" false => [0x20]
theorem myfeof_noVen (pl : LinkPlacement) {sym : TargetRef}
    (hven : ∀ off ∈ [0x10, 0x20], pl.veneerAt myfeofAtom.id off = none) :
    ∀ r ∈ myfeofAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt myfeofAtom.id r.offset = none := by
  intro r hr hkind _
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hall : (myfeofAtom.relocs.all fun r =>
      !(r.kind == .call26 || r.kind == .jump26) || ([0x10, 0x20].contains r.offset)) = true := by
    decide +kernel
  have hmem := List.all_eq_true.mp hall r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h] at hnot
  · exact hcon

theorem myfeof_noVen_at (pl : LinkPlacement) {sym : TargetRef} (offs : List Nat)
    (hven : ∀ off ∈ offs, pl.veneerAt myfeofAtom.id off = none)
    (hoffs : (myfeofAtom.relocs.all fun r =>
      !((r.kind == .call26 || r.kind == .jump26) && (r.target == sym)) || offs.contains r.offset) = true := by decide +kernel) :
    ∀ r ∈ myfeofAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt myfeofAtom.id r.offset = none := by
  intro r hr hkind hsym
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hmem := List.all_eq_true.mp hoffs r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h, hsym] at hnot
  · exact hcon

end Bzip2ProofLib.Decomp.myfeof
