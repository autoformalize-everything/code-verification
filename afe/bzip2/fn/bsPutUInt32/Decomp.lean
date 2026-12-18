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
# Decompiled `LowIR` + Translation Certificate for `bsPutUInt32` (`.text.bsPutUInt32`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Bzip2ProofLib.Decomp.bsPutUInt32

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift Bzip2ProofLib.Atoms.Compress

-- SymId 0: atom:bsWAtomId (3 args -> 0 rets)

private def bsPutUInt32_blkBytes_0 : List (BitVec 8) :=
  [0xfd#8, 0x7b#8, 0xbe#8, 0xa9#8, 0x22#8, 0x7c#8, 0x18#8, 0x53#8, 0xf4#8, 0x4f#8, 0x01#8, 0xa9#8, 0xf3#8, 0x03#8, 0x01#8, 0x2a#8, 0x01#8, 0x01#8, 0x80#8, 0x52#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0xf4#8, 0x03#8, 0x00#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x62#8, 0x5e#8, 0x10#8, 0x53#8, 0xe0#8, 0x03#8, 0x14#8, 0xaa#8, 0x01#8, 0x01#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x62#8, 0x3e#8, 0x08#8, 0x53#8, 0xe0#8, 0x03#8, 0x14#8, 0xaa#8, 0x01#8, 0x01#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x62#8, 0x1e#8, 0x00#8, 0x12#8, 0xe0#8, 0x03#8, 0x14#8, 0xaa#8, 0x01#8, 0x01#8, 0x80#8, 0x52#8, 0xf4#8, 0x4f#8, 0x41#8, 0xa9#8, 0xfd#8, 0x7b#8, 0xc2#8, 0xa8#8, 0x00#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def bsPutUInt32_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex (.sp) 0xffffffffffffffe0#64) },
      { inst := .bitfield .W32 .UBFM (.gpr 2#5) (.gpr 1#5) 24 31 },
      { inst := .stp .W64 (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x10#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 19#5) (.xzr) (.gpr 1#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x8#16 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 29#5) (.sp) 0#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 20#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.atom bsWAtomId 0) 3 0 },
      { inst := .bitfield .W32 .UBFM (.gpr 2#5) (.gpr 19#5) 16 23 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x8#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.atom bsWAtomId 0) 3 0 },
      { inst := .bitfield .W32 .UBFM (.gpr 2#5) (.gpr 19#5) 8 15 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x8#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.atom bsWAtomId 0) 3 0 },
      { inst := .logicalImm .W32 .AND (.gpr 2#5) (.gpr 19#5) 0xff000000ff#64 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x8#16 0 },
      { inst := .ldp .W64 false (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x10#64) },
      { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex (.sp) 0x20#64) }
    ],
    term := some { inst := .b 0x0#64, reloc := .jump26 0 (.atom bsWAtomId 0) 3 } }

@[expose] def bsPutUInt32MachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [(.atom bsWAtomId 0, 3, 0)],
    blocks := [bsPutUInt32_blk_0] }

@[expose] def bsPutUInt32Hints : FnHints :=
  { layout := {
      frameSize := 32,
      maxCalleeStack := 0,
      regions := [.slot 0 0 8, .slot 1 8 8, .slot 2 16 8, .slot 3 24 8] },
    blockIns := [
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64)], hasFlags := false }
    ],
    retRegs := [] }

-- Block 0 (%0=x0, %1=x1)
@[expose] def bsPutUInt32_ir_0 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure .trunc64to32 [0],  -- %2
      .pure (.lsr32Imm 24) [0],  -- %3
      .pure (.const32 0x0#32) [],  -- %4
      .pure .trunc64to32 [3],  -- %5
      .pure .or32 [1, 0],  -- %6
      .pure (.const32 0x8#32) [],  -- %7
      .pure (.const64 0x0#64) [],  -- %8
      .pure .or64 [0, 8],  -- %9
      .pure .zext32to64 [2],  -- %10
      .pure .zext32to64 [7],  -- %11
      .call 0 [11, 1, 0] 0,  -- call (void)
      .pure (.lsr32Imm 16) [5],  -- %12
      .pure (.const32 0xff#32) [],  -- %13
      .pure .and32 [1, 0],  -- %14
      .pure (.const64 0x0#64) [],  -- %15
      .pure .or64 [0, 6],  -- %16
      .pure (.const32 0x8#32) [],  -- %17
      .pure .zext32to64 [0],  -- %18
      .pure .zext32to64 [4],  -- %19
      .call 0 [3, 1, 0] 0,  -- call (void)
      .pure (.lsr32Imm 8) [13],  -- %20
      .pure (.const32 0xff#32) [],  -- %21
      .pure .and32 [1, 0],  -- %22
      .pure (.const64 0x0#64) [],  -- %23
      .pure .or64 [0, 14],  -- %24
      .pure (.const32 0x8#32) [],  -- %25
      .pure .zext32to64 [0],  -- %26
      .pure .zext32to64 [4],  -- %27
      .call 0 [3, 1, 0] 0,  -- call (void)
      .pure (.const32 0xff#32) [],  -- %28
      .pure .and32 [22, 0],  -- %29
      .pure (.const64 0x0#64) [],  -- %30
      .pure .or64 [0, 21],  -- %31
      .pure (.const32 0x8#32) [],  -- %32
      .pure .zext32to64 [0],  -- %33
      .pure .zext32to64 [4]  -- %34
    ],
    term := .tailCall 0 [3, 1, 0] }

@[expose] def bsPutUInt32IR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64, .i64],
    retTys := [],
    allocas := [],
    blocks := [bsPutUInt32_ir_0] }

private def bsPutUInt32BlockOffs : List Nat := [0]

private def bsPutUInt32Chunks : List (List (BitVec 8) × List (BitVec 8)) :=
  [([], bsPutUInt32_blkBytes_0)]

private def bsPutUInt32Tail : List (BitVec 8) := []

private theorem bsPutUInt32_meta_ok :
    checkFnCertMeta bsPutUInt32Atom bsPutUInt32MachCFG bsPutUInt32Hints bsPutUInt32IR bsPutUInt32Chunks bsPutUInt32Tail bsPutUInt32BlockOffs = true := by
  decide +kernel

private theorem bsPutUInt32_blk0_mach :
    checkFnMachBlockBytes bsPutUInt32Atom.relocs bsPutUInt32_blkBytes_0 bsPutUInt32_blk_0 = true := by
  decide +kernel
private theorem bsPutUInt32_blk0_lift :
    (liftFnBlockFast bsPutUInt32BlockOffs bsPutUInt32Hints 0 bsPutUInt32_blk_0 == some bsPutUInt32_ir_0) = true := by
  decide +kernel

theorem bsPutUInt32_decompiled :
    checkFnDecompiled bsPutUInt32Atom bsPutUInt32MachCFG bsPutUInt32Hints bsPutUInt32IR = true :=
  checkFnDecompiled_of_perBlock bsPutUInt32Chunks bsPutUInt32Tail bsPutUInt32BlockOffs bsPutUInt32_meta_ok
    (.cons bsPutUInt32_blk0_mach .nil)
    (.cons bsPutUInt32_blk0_lift .nil)

theorem bsPutUInt32_all64 : bsPutUInt32Hints.allBlockIn64 = true := by
  decide +kernel

theorem bsPutUInt32_relocs_eq : bsPutUInt32Atom.relocs = [{ offset := 0x1c, kind := .call26, target := .atom bsWAtomId 0, addend := 0 }, { offset := 0x2c, kind := .call26, target := .atom bsWAtomId 0, addend := 0 }, { offset := 0x3c, kind := .call26, target := .atom bsWAtomId 0, addend := 0 }, { offset := 0x54, kind := .jump26, target := .atom bsWAtomId 0, addend := 0 }] := rfl

theorem bsPutUInt32_noVen (pl : LinkPlacement) {sym : TargetRef}
    (hven : ∀ off ∈ [0x1c, 0x2c, 0x3c, 0x54], pl.veneerAt bsPutUInt32Atom.id off = none) :
    ∀ r ∈ bsPutUInt32Atom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt bsPutUInt32Atom.id r.offset = none := by
  intro r hr hkind _
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hall : (bsPutUInt32Atom.relocs.all fun r =>
      !(r.kind == .call26 || r.kind == .jump26) || ([0x1c, 0x2c, 0x3c, 0x54].contains r.offset)) = true := by
    decide +kernel
  have hmem := List.all_eq_true.mp hall r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h] at hnot
  · exact hcon

theorem bsPutUInt32_noVen_at (pl : LinkPlacement) {sym : TargetRef} (offs : List Nat)
    (hven : ∀ off ∈ offs, pl.veneerAt bsPutUInt32Atom.id off = none)
    (hoffs : (bsPutUInt32Atom.relocs.all fun r =>
      !((r.kind == .call26 || r.kind == .jump26) && (r.target == sym)) || offs.contains r.offset) = true := by decide +kernel) :
    ∀ r ∈ bsPutUInt32Atom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt bsPutUInt32Atom.id r.offset = none := by
  intro r hr hkind hsym
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hmem := List.all_eq_true.mp hoffs r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h, hsym] at hnot
  · exact hcon

end Bzip2ProofLib.Decomp.bsPutUInt32
