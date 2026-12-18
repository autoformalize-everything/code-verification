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
# Decompiled `LowIR` + Translation Certificate for `bz__AssertH__fail` (`.text.unlikely.BZ2_bz__AssertH__fail`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Bzip2ProofLib.Decomp.BZ2_bz__AssertH__fail

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift Bzip2ProofLib.Atoms.Bzlib

-- SymId 0: exit (1 args -> 0 rets)
-- SymId 1: fprintf (8 args -> 0 rets)
-- SymId 2: fwrite (4 args -> 1 rets)
-- SymId 3: stderr (0 args -> 0 rets)
-- SymId 4: atom:str1_1_off0AtomId (0 args -> 0 rets)
-- SymId 5: atom:str1_1_off607AtomId (0 args -> 0 rets)

private def bz__AssertH__fail_blkBytes_0 : List (BitVec 8) :=
  [0xfd#8, 0x7b#8, 0xbe#8, 0xa9#8, 0xf4#8, 0x4f#8, 0x01#8, 0xa9#8, 0x14#8, 0x00#8, 0x00#8, 0x90#8, 0xf3#8, 0x03#8, 0x00#8, 0x2a#8, 0x88#8, 0x02#8, 0x40#8, 0xf9#8, 0x01#8, 0x00#8, 0x00#8, 0x90#8, 0x21#8, 0x00#8, 0x00#8, 0x91#8, 0x03#8, 0x00#8, 0x00#8, 0x90#8, 0x63#8, 0x00#8, 0x00#8, 0x91#8, 0xe2#8, 0x03#8, 0x13#8, 0x2a#8, 0xe0#8, 0x03#8, 0x08#8, 0xaa#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x7f#8, 0xbe#8, 0x0f#8, 0x71#8, 0xe1#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def bz__AssertH__fail_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex (.sp) 0xffffffffffffffe0#64) },
      { inst := .stp .W64 (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x10#64) },
      { inst := .adr true (.gpr 20#5) 0x0#64, reloc := .adrpPage 3 (.sym "stderr" false) (0) (.gpr 20#5) },
      { inst := .logicalShift .W32 .ORR (.gpr 19#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 20#5) 0x0#64), reloc := .ldstLo12 3 (.sym "stderr" false) (0) .ldst64Lo12 },
      { inst := .nop, reloc := .adrpAdd 4 (.atom str1_1_off0AtomId 0) 0 (.gpr 1#5) },
      { inst := .nop, reloc := .adrpAdd 5 (.atom str1_1_off607AtomId 0) 0 (.gpr 3#5) },
      { inst := .logicalShift .W32 .ORR (.gpr 2#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 8#5) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 29#5) (.sp) 0#12 false },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym "fprintf" false) 8 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 19#5) 1007#12 false }
    ],
    term := some { inst := .bCond .NE 0x1c#64 } }

private def bz__AssertH__fail_blkBytes_1 : List (BitVec 8) :=
  []

@[expose] def bz__AssertH__fail_blk_1 : FnMachBlock :=
  { startOff := 60,
    insts := [
    ],
    term := none,
    isUnreachable := true }

private def bz__AssertH__fail_blkBytes_2 : List (BitVec 8) :=
  []

@[expose] def bz__AssertH__fail_blk_2 : FnMachBlock :=
  { startOff := 84,
    insts := [
    ],
    term := none,
    isUnreachable := true }

@[expose] def bz__AssertH__failMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [(.sym "exit" false, 1, 0), (.sym "fprintf" false, 8, 0), (.sym "fwrite" false, 4, 1), (.sym "stderr" false, 0, 0), (.atom str1_1_off0AtomId 0, 0, 0), (.atom str1_1_off607AtomId 0, 0, 0)],
    blocks := [bz__AssertH__fail_blk_0, bz__AssertH__fail_blk_1, bz__AssertH__fail_blk_2] }

@[expose] def bz__AssertH__failHints : FnHints :=
  { layout := {
      frameSize := 32,
      maxCalleeStack := 0,
      regions := [.slot 0 0 8, .slot 1 8 8, .slot 2 16 8, .slot 3 24 8] },
    blockIns := [
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false },
      { spOff := (-32), symLocs := [], ssaLocs := [], hasFlags := false },
      { spOff := (-32), symLocs := [], ssaLocs := [], hasFlags := false }
    ],
    retRegs := [] }

-- Block 0 (%0=x0)
@[expose] def bz__AssertH__fail_ir_0 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %1
      .pure .trunc64to32 [1],  -- %2
      .pure .or32 [1, 0],  -- %3
      .pure (.symAddr 3 0) [],  -- %4
      .load .X64 false true 0,  -- %5
      .pure (.symAddr 4 0) [],  -- %6
      .pure (.symAddr 5 0) [],  -- %7
      .pure (.const32 0x0#32) [],  -- %8
      .pure .or32 [0, 5],  -- %9
      .pure (.const64 0x0#64) [],  -- %10
      .pure .or64 [0, 5],  -- %11
      .pure .zext32to64 [2],  -- %12
      .undef64,  -- %13
      .undef64,  -- %14
      .undef64,  -- %15
      .undef64,  -- %16
      .call 1 [5, 10, 4, 9, 3, 2, 1, 0] 0,  -- call (void)
      .pure (.const32 0x3ef#32) [],  -- %17
      .pure .sub32 [14, 0],  -- %18
      .pure .subFlags32 [15, 1]  -- %19
    ],
    term := .condBr (.flags .NE 0) 2 [] 1 [] }

-- Block 1 (no params)
@[expose] def bz__AssertH__fail_ir_1 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

-- Block 2 (no params)
@[expose] def bz__AssertH__fail_ir_2 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

@[expose] def bz__AssertH__failIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64],
    retTys := [],
    allocas := [],
    blocks := [bz__AssertH__fail_ir_0, bz__AssertH__fail_ir_1, bz__AssertH__fail_ir_2] }

private def bz__AssertH__failBlockOffs : List Nat := [0, 60, 84]

private def bz__AssertH__failChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  [([], bz__AssertH__fail_blkBytes_0), ([], bz__AssertH__fail_blkBytes_1), ([0x83#8, 0x02#8, 0x40#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x90#8, 0x00#8, 0x00#8, 0x00#8, 0x91#8, 0x01#8, 0x84#8, 0x80#8, 0x52#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8], bz__AssertH__fail_blkBytes_2)]

private def bz__AssertH__failTail : List (BitVec 8) := [0x60#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8]

private theorem bz__AssertH__fail_meta_ok :
    checkFnCertMeta bZ2_bz_AssertH_failAtom bz__AssertH__failMachCFG bz__AssertH__failHints bz__AssertH__failIR bz__AssertH__failChunks bz__AssertH__failTail bz__AssertH__failBlockOffs = true := by
  decide +kernel

private theorem bz__AssertH__fail_blk0_mach :
    checkFnMachBlockBytes bZ2_bz_AssertH_failAtom.relocs bz__AssertH__fail_blkBytes_0 bz__AssertH__fail_blk_0 = true := by
  decide +kernel
private theorem bz__AssertH__fail_blk0_lift :
    (liftFnBlockFast bz__AssertH__failBlockOffs bz__AssertH__failHints 0 bz__AssertH__fail_blk_0 == some bz__AssertH__fail_ir_0) = true := by
  decide +kernel
private theorem bz__AssertH__fail_blk1_mach :
    checkFnMachBlockBytes bZ2_bz_AssertH_failAtom.relocs bz__AssertH__fail_blkBytes_1 bz__AssertH__fail_blk_1 = true := by
  decide +kernel
private theorem bz__AssertH__fail_blk1_lift :
    (liftFnBlockFast bz__AssertH__failBlockOffs bz__AssertH__failHints 1 bz__AssertH__fail_blk_1 == some bz__AssertH__fail_ir_1) = true := by
  decide +kernel
private theorem bz__AssertH__fail_blk2_mach :
    checkFnMachBlockBytes bZ2_bz_AssertH_failAtom.relocs bz__AssertH__fail_blkBytes_2 bz__AssertH__fail_blk_2 = true := by
  decide +kernel
private theorem bz__AssertH__fail_blk2_lift :
    (liftFnBlockFast bz__AssertH__failBlockOffs bz__AssertH__failHints 2 bz__AssertH__fail_blk_2 == some bz__AssertH__fail_ir_2) = true := by
  decide +kernel

theorem bz__AssertH__fail_decompiled :
    checkFnDecompiled bZ2_bz_AssertH_failAtom bz__AssertH__failMachCFG bz__AssertH__failHints bz__AssertH__failIR = true :=
  checkFnDecompiled_of_perBlock bz__AssertH__failChunks bz__AssertH__failTail bz__AssertH__failBlockOffs bz__AssertH__fail_meta_ok
    (.cons bz__AssertH__fail_blk0_mach (.cons bz__AssertH__fail_blk1_mach (.cons bz__AssertH__fail_blk2_mach .nil)))
    (.cons bz__AssertH__fail_blk0_lift (.cons bz__AssertH__fail_blk1_lift (.cons bz__AssertH__fail_blk2_lift .nil)))

theorem bz__AssertH__fail_all64 : bz__AssertH__failHints.allBlockIn64 = true := by
  decide +kernel

theorem bz__AssertH__fail_relocs_eq : bZ2_bz_AssertH_failAtom.relocs = [{ offset := 0x8, kind := .adrpHi21, target := .sym "stderr" false, addend := 0 }, { offset := 0x10, kind := .ldst64Lo12, target := .sym "stderr" false, addend := 0 }, { offset := 0x14, kind := .adrpHi21, target := .atom str1_1_off0AtomId 0, addend := 0 }, { offset := 0x18, kind := .addLo12, target := .atom str1_1_off0AtomId 0, addend := 0 }, { offset := 0x1c, kind := .adrpHi21, target := .atom str1_1_off607AtomId 0, addend := 0 }, { offset := 0x20, kind := .addLo12, target := .atom str1_1_off607AtomId 0, addend := 0 }, { offset := 0x30, kind := .call26, target := .sym "fprintf" false, addend := 0 }, { offset := 0x3c, kind := .ldst64Lo12, target := .sym "stderr" false, addend := 0 }, { offset := 0x40, kind := .adrpHi21, target := .atom str1_1_off19dAtomId 0, addend := 0 }, { offset := 0x44, kind := .addLo12, target := .atom str1_1_off19dAtomId 0, addend := 0 }, { offset := 0x50, kind := .call26, target := .sym "fwrite" false, addend := 0 }, { offset := 0x58, kind := .call26, target := .sym "exit" false, addend := 0 }] := rfl

-- Call/tail-call relocation offsets by target:
--   .sym "exit" false => [0x58]
--   .sym "fprintf" false => [0x30]
--   .sym "fwrite" false => [0x50]
theorem bz__AssertH__fail_noVen (pl : LinkPlacement) {sym : TargetRef}
    (hven : ∀ off ∈ [0x30, 0x50, 0x58], pl.veneerAt bZ2_bz_AssertH_failAtom.id off = none) :
    ∀ r ∈ bZ2_bz_AssertH_failAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt bZ2_bz_AssertH_failAtom.id r.offset = none := by
  intro r hr hkind _
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hall : (bZ2_bz_AssertH_failAtom.relocs.all fun r =>
      !(r.kind == .call26 || r.kind == .jump26) || ([0x30, 0x50, 0x58].contains r.offset)) = true := by
    decide +kernel
  have hmem := List.all_eq_true.mp hall r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h] at hnot
  · exact hcon

theorem bz__AssertH__fail_noVen_at (pl : LinkPlacement) {sym : TargetRef} (offs : List Nat)
    (hven : ∀ off ∈ offs, pl.veneerAt bZ2_bz_AssertH_failAtom.id off = none)
    (hoffs : (bZ2_bz_AssertH_failAtom.relocs.all fun r =>
      !((r.kind == .call26 || r.kind == .jump26) && (r.target == sym)) || offs.contains r.offset) = true := by decide +kernel) :
    ∀ r ∈ bZ2_bz_AssertH_failAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt bZ2_bz_AssertH_failAtom.id r.offset = none := by
  intro r hr hkind hsym
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hmem := List.all_eq_true.mp hoffs r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h, hsym] at hnot
  · exact hcon

end Bzip2ProofLib.Decomp.BZ2_bz__AssertH__fail
