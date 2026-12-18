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
# Decompiled `LowIR` + Translation Certificate for `bzerror` (`.text.BZ2_bzerror`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Bzip2ProofLib.Decomp.BZ2_bzerror

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift Bzip2ProofLib.Atoms.Bzlib

-- SymId 0: atom:bzerrorstringsAtomId (0 args -> 0 rets)

private def bzerror_blkBytes_0 : List (BitVec 8) :=
  [0x08#8, 0xe8#8, 0x53#8, 0xb9#8, 0x0a#8, 0x00#8, 0x00#8, 0x90#8, 0x4a#8, 0x01#8, 0x00#8, 0x91#8, 0x08#8, 0x7d#8, 0x88#8, 0x0a#8, 0xe9#8, 0x03#8, 0x08#8, 0x4b#8, 0x28#8, 0x00#8, 0x00#8, 0xb9#8, 0x40#8, 0x59#8, 0x69#8, 0xf8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def bzerror_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x13e8#64) },
      { inst := .nop, reloc := .adrpAdd 0 (.atom bzerrorstringsAtomId 0) 0 (.gpr 10#5) },
      { inst := .logicalShift .W32 .AND (.gpr 8#5) (.gpr 8#5) (.gpr 8#5) .ASR 31 },
      { inst := .addSubShift .W32 .SUB (.gpr 9#5) (.xzr) (.gpr 8#5) .LSL 0 },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 1#5) 0x0#64) },
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.RegOffset (.gpr 10#5) (.gpr 9#5) .UXTW 3) }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

@[expose] def bzerrorMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [(.atom bzerrorstringsAtomId 0, 0, 0)],
    blocks := [bzerror_blk_0] }

@[expose] def bzerrorHints : FnHints :=
  { layout := {
      frameSize := 0,
      maxCalleeStack := 0,
      regions := [] },
    blockIns := [
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64)], hasFlags := false }
    ],
    retRegs := [(.gpr 0#5, .i64)] }

-- Block 0 (%0=x0, %1=x1)
@[expose] def bzerror_ir_0 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x13e8#64) [],  -- %2
      .pure .add64 [2, 0],  -- %3
      .load .W32 false false 0,  -- %4
      .pure (.symAddr 0 0) [],  -- %5
      .pure (.asr32Imm 31) [1],  -- %6
      .pure .and32 [2, 0],  -- %7
      .pure (.const32 0x0#32) [],  -- %8
      .pure .sub32 [0, 1],  -- %9
      .store .W32 8 2,  -- effect
      .pure .zext32to64 [0],  -- %10
      .pure (.shl64Imm 3) [0],  -- %11
      .pure .add64 [6, 0],  -- %12
      .load .X64 false true 0  -- %13
    ],
    term := .ret [0] }

@[expose] def bzerrorIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64, .i64],
    retTys := [.i64],
    allocas := [],
    blocks := [bzerror_ir_0] }

private def bzerrorBlockOffs : List Nat := [0]

private def bzerrorChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  [([], bzerror_blkBytes_0)]

private def bzerrorTail : List (BitVec 8) := []

private theorem bzerror_meta_ok :
    checkFnCertMeta bZ2_bzerrorAtom bzerrorMachCFG bzerrorHints bzerrorIR bzerrorChunks bzerrorTail bzerrorBlockOffs = true := by
  decide +kernel

private theorem bzerror_blk0_mach :
    checkFnMachBlockBytes bZ2_bzerrorAtom.relocs bzerror_blkBytes_0 bzerror_blk_0 = true := by
  decide +kernel
private theorem bzerror_blk0_lift :
    (liftFnBlockFast bzerrorBlockOffs bzerrorHints 0 bzerror_blk_0 == some bzerror_ir_0) = true := by
  decide +kernel

theorem bzerror_decompiled :
    checkFnDecompiled bZ2_bzerrorAtom bzerrorMachCFG bzerrorHints bzerrorIR = true :=
  checkFnDecompiled_of_perBlock bzerrorChunks bzerrorTail bzerrorBlockOffs bzerror_meta_ok
    (.cons bzerror_blk0_mach .nil)
    (.cons bzerror_blk0_lift .nil)

theorem bzerror_all64 : bzerrorHints.allBlockIn64 = true := by
  decide +kernel

theorem bzerror_relocs_eq : bZ2_bzerrorAtom.relocs = [{ offset := 0x4, kind := .adrpHi21, target := .atom bzerrorstringsAtomId 0, addend := 0 }, { offset := 0x8, kind := .addLo12, target := .atom bzerrorstringsAtomId 0, addend := 0 }] := rfl

end Bzip2ProofLib.Decomp.BZ2_bzerror
