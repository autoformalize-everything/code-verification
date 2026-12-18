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
# Decompiled `LowIR` + Translation Certificate for `flush_RL` (`.text.flush_RL`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Bzip2ProofLib.Decomp.flush_RL

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift Bzip2ProofLib.Atoms.Bzlib

-- SymId 0: atom:add_pair_to_blockAtomId (1 args -> 0 rets)
-- SymId 1: atom:init_RLAtomId (1 args -> 0 rets)

private def flush_RL_blkBytes_0 : List (BitVec 8) :=
  [0x08#8, 0x5c#8, 0x40#8, 0xb9#8, 0x1f#8, 0xfd#8, 0x03#8, 0x71#8, 0x28#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def flush_RL_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x5c#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 255#12 false }
    ],
    term := some { inst := .bCond .HI 0x24#64 } }

private def flush_RL_blkBytes_1 : List (BitVec 8) :=
  [0xfd#8, 0x7b#8, 0xbe#8, 0xa9#8, 0xf3#8, 0x0b#8, 0x00#8, 0xf9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0xf3#8, 0x03#8, 0x00#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xf3#8, 0x0b#8, 0x40#8, 0xf9#8, 0xfd#8, 0x7b#8, 0xc2#8, 0xa8#8]

@[expose] def flush_RL_blk_1 : FnMachBlock :=
  { startOff := 12,
    insts := [
      { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex (.sp) 0xffffffffffffffe0#64) },
      { inst := .str .X64 (.gpr 19#5) (.Offset (.sp) 0x10#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 29#5) (.sp) 0#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 19#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.atom add_pair_to_blockAtomId 0) 1 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .ldr .W64 .X64 false (.gpr 19#5) (.Offset (.sp) 0x10#64) },
      { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex (.sp) 0x20#64) }
    ],
    term := none }

private def flush_RL_blkBytes_2 : List (BitVec 8) :=
  [0x00#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def flush_RL_blk_2 : FnMachBlock :=
  { startOff := 44,
    insts := [
    ],
    term := some { inst := .b 0x0#64, reloc := .jump26 1 (.atom init_RLAtomId 0) 1 } }

@[expose] def flush_RLMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [(.atom add_pair_to_blockAtomId 0, 1, 0), (.atom init_RLAtomId 0, 1, 0)],
    blocks := [flush_RL_blk_0, flush_RL_blk_1, flush_RL_blk_2] }

@[expose] def flush_RLHints : FnHints :=
  { layout := {
      frameSize := 32,
      maxCalleeStack := 0,
      regions := [.slot 0 0 8, .slot 1 8 8, .slot 2 16 8, .pad 24 8] },
    blockIns := [
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false }
    ],
    retRegs := [] }

-- Block 0 (%0=x0)
@[expose] def flush_RL_ir_0 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const64 0x5c#64) [],  -- %1
      .pure .add64 [1, 0],  -- %2
      .load .W32 false false 0,  -- %3
      .pure (.const32 0xff#32) [],  -- %4
      .pure .sub32 [1, 0],  -- %5
      .pure .subFlags32 [2, 1]  -- %6
    ],
    term := .condBr (.flags .HI 0) 2 [6] 1 [6] }

-- Block 1 (%0=x0)
@[expose] def flush_RL_ir_1 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %1
      .pure .or64 [0, 1],  -- %2
      .call 0 [2] 0,  -- call (void)
      .pure (.const64 0x0#64) [],  -- %3
      .pure .or64 [0, 1]  -- %4
    ],
    term := .jump 2 [0] }

-- Block 2 (%0=x0)
@[expose] def flush_RL_ir_2 : BasicBlock :=
  { params := [.i64],
    ops := [
    ],
    term := .tailCall 1 [0] }

@[expose] def flush_RLIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64],
    retTys := [],
    allocas := [],
    blocks := [flush_RL_ir_0, flush_RL_ir_1, flush_RL_ir_2] }

private def flush_RLBlockOffs : List Nat := [0, 12, 44]

private def flush_RLChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  [([], flush_RL_blkBytes_0), ([], flush_RL_blkBytes_1), ([], flush_RL_blkBytes_2)]

private def flush_RLTail : List (BitVec 8) := []

private theorem flush_RL_meta_ok :
    checkFnCertMeta flush_RLAtom flush_RLMachCFG flush_RLHints flush_RLIR flush_RLChunks flush_RLTail flush_RLBlockOffs = true := by
  decide +kernel

private theorem flush_RL_blk0_mach :
    checkFnMachBlockBytes flush_RLAtom.relocs flush_RL_blkBytes_0 flush_RL_blk_0 = true := by
  decide +kernel
private theorem flush_RL_blk0_lift :
    (liftFnBlockFast flush_RLBlockOffs flush_RLHints 0 flush_RL_blk_0 == some flush_RL_ir_0) = true := by
  decide +kernel
private theorem flush_RL_blk1_mach :
    checkFnMachBlockBytes flush_RLAtom.relocs flush_RL_blkBytes_1 flush_RL_blk_1 = true := by
  decide +kernel
private theorem flush_RL_blk1_lift :
    (liftFnBlockFast flush_RLBlockOffs flush_RLHints 1 flush_RL_blk_1 == some flush_RL_ir_1) = true := by
  decide +kernel
private theorem flush_RL_blk2_mach :
    checkFnMachBlockBytes flush_RLAtom.relocs flush_RL_blkBytes_2 flush_RL_blk_2 = true := by
  decide +kernel
private theorem flush_RL_blk2_lift :
    (liftFnBlockFast flush_RLBlockOffs flush_RLHints 2 flush_RL_blk_2 == some flush_RL_ir_2) = true := by
  decide +kernel

theorem flush_RL_decompiled :
    checkFnDecompiled flush_RLAtom flush_RLMachCFG flush_RLHints flush_RLIR = true :=
  checkFnDecompiled_of_perBlock flush_RLChunks flush_RLTail flush_RLBlockOffs flush_RL_meta_ok
    (.cons flush_RL_blk0_mach (.cons flush_RL_blk1_mach (.cons flush_RL_blk2_mach .nil)))
    (.cons flush_RL_blk0_lift (.cons flush_RL_blk1_lift (.cons flush_RL_blk2_lift .nil)))

theorem flush_RL_all64 : flush_RLHints.allBlockIn64 = true := by
  decide +kernel

theorem flush_RL_relocs_eq : flush_RLAtom.relocs = [{ offset := 0x1c, kind := .call26, target := .atom add_pair_to_blockAtomId 0, addend := 0 }, { offset := 0x2c, kind := .jump26, target := .atom init_RLAtomId 0, addend := 0 }] := rfl

-- Call/tail-call relocation offsets by target:
--   .atom add_pair_to_blockAtomId 0 => [0x1c]
--   .atom init_RLAtomId 0 => [0x2c]
theorem flush_RL_noVen (pl : LinkPlacement) {sym : TargetRef}
    (hven : ∀ off ∈ [0x1c, 0x2c], pl.veneerAt flush_RLAtom.id off = none) :
    ∀ r ∈ flush_RLAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt flush_RLAtom.id r.offset = none := by
  intro r hr hkind _
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hall : (flush_RLAtom.relocs.all fun r =>
      !(r.kind == .call26 || r.kind == .jump26) || ([0x1c, 0x2c].contains r.offset)) = true := by
    decide +kernel
  have hmem := List.all_eq_true.mp hall r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h] at hnot
  · exact hcon

theorem flush_RL_noVen_at (pl : LinkPlacement) {sym : TargetRef} (offs : List Nat)
    (hven : ∀ off ∈ offs, pl.veneerAt flush_RLAtom.id off = none)
    (hoffs : (flush_RLAtom.relocs.all fun r =>
      !((r.kind == .call26 || r.kind == .jump26) && (r.target == sym)) || offs.contains r.offset) = true := by decide +kernel) :
    ∀ r ∈ flush_RLAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt flush_RLAtom.id r.offset = none := by
  intro r hr hkind hsym
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hmem := List.all_eq_true.mp hoffs r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h, hsym] at hnot
  · exact hcon

end Bzip2ProofLib.Decomp.flush_RL
