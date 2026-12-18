/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Lift.FnSound
public import ProofLib.VDec.Lift.FnCert
public import Bzip2ProofLib.Atoms.Blocksort

/-!
# Decompiled `LowIR` + Translation Certificate for `mmed3` (`.text.mmed3`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Bzip2ProofLib.Decomp.mmed3

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift Bzip2ProofLib.Atoms.Blocksort

private def mmed3_blkBytes_0 : List (BitVec 8) :=
  [0x28#8, 0x1c#8, 0x00#8, 0x12#8, 0x09#8, 0x1c#8, 0x00#8, 0x12#8, 0x4a#8, 0x1c#8, 0x00#8, 0x12#8, 0x3f#8, 0x01#8, 0x08#8, 0x6b#8, 0x2b#8, 0x31#8, 0x88#8, 0x1a#8, 0x28#8, 0x81#8, 0x88#8, 0x1a#8, 0x7f#8, 0x01#8, 0x0a#8, 0x6b#8, 0x69#8, 0x81#8, 0x8a#8, 0x1a#8, 0x1f#8, 0x01#8, 0x0a#8, 0x6b#8, 0x20#8, 0x81#8, 0x88#8, 0x1a#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def mmed3_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .logicalImm .W32 .AND (.gpr 8#5) (.gpr 1#5) 0xff000000ff#64 },
      { inst := .logicalImm .W32 .AND (.gpr 9#5) (.gpr 0#5) 0xff000000ff#64 },
      { inst := .logicalImm .W32 .AND (.gpr 10#5) (.gpr 2#5) 0xff000000ff#64 },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 9#5) (.gpr 8#5) .LSL 0 },
      { inst := .condSelect .W32 .CSEL (.gpr 11#5) (.gpr 9#5) (.gpr 8#5) .CC },
      { inst := .condSelect .W32 .CSEL (.gpr 8#5) (.gpr 9#5) (.gpr 8#5) .HI },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 11#5) (.gpr 10#5) .LSL 0 },
      { inst := .condSelect .W32 .CSEL (.gpr 9#5) (.gpr 11#5) (.gpr 10#5) .HI },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 8#5) (.gpr 10#5) .LSL 0 },
      { inst := .condSelect .W32 .CSEL (.gpr 0#5) (.gpr 9#5) (.gpr 8#5) .HI }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

@[expose] def mmed3MachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [],
    blocks := [mmed3_blk_0] }

@[expose] def mmed3Hints : FnHints :=
  { layout := {
      frameSize := 0,
      maxCalleeStack := 0,
      regions := [] },
    blockIns := [
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64)], hasFlags := false }
    ],
    retRegs := [(.gpr 0#5, .i64)] }

-- Block 0 (%0=x0, %1=x1, %2=x2)
@[expose] def mmed3_ir_0 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [1],  -- %3
      .pure (.const32 0xff#32) [],  -- %4
      .pure .and32 [1, 0],  -- %5
      .pure .trunc64to32 [5],  -- %6
      .pure (.const32 0xff#32) [],  -- %7
      .pure .and32 [1, 0],  -- %8
      .pure .trunc64to32 [6],  -- %9
      .pure (.const32 0xff#32) [],  -- %10
      .pure .and32 [1, 0],  -- %11
      .pure .sub32 [3, 6],  -- %12
      .pure .subFlags32 [4, 7],  -- %13
      .pure (.csel32 .CC) [5, 8, 0],  -- %14
      .pure (.csel32 .HI) [6, 9, 1],  -- %15
      .pure .sub32 [1, 4],  -- %16
      .pure .subFlags32 [2, 5],  -- %17
      .pure (.csel32 .HI) [3, 6, 0],  -- %18
      .pure .sub32 [3, 7],  -- %19
      .pure .subFlags32 [4, 8],  -- %20
      .pure (.csel32 .HI) [2, 5, 0],  -- %21
      .pure .zext32to64 [0]  -- %22
    ],
    term := .ret [0] }

@[expose] def mmed3IR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64, .i64, .i64],
    retTys := [.i64],
    allocas := [],
    blocks := [mmed3_ir_0] }

private def mmed3BlockOffs : List Nat := [0]

private def mmed3Chunks : List (List (BitVec 8) × List (BitVec 8)) :=
  [([], mmed3_blkBytes_0)]

private def mmed3Tail : List (BitVec 8) := []

private theorem mmed3_meta_ok :
    checkFnCertMeta mmed3Atom mmed3MachCFG mmed3Hints mmed3IR mmed3Chunks mmed3Tail mmed3BlockOffs = true := by
  decide +kernel

private theorem mmed3_blk0_mach :
    checkFnMachBlockBytes mmed3Atom.relocs mmed3_blkBytes_0 mmed3_blk_0 = true := by
  decide +kernel
private theorem mmed3_blk0_lift :
    (liftFnBlockFast mmed3BlockOffs mmed3Hints 0 mmed3_blk_0 == some mmed3_ir_0) = true := by
  decide +kernel

theorem mmed3_decompiled :
    checkFnDecompiled mmed3Atom mmed3MachCFG mmed3Hints mmed3IR = true :=
  checkFnDecompiled_of_perBlock mmed3Chunks mmed3Tail mmed3BlockOffs mmed3_meta_ok
    (.cons mmed3_blk0_mach .nil)
    (.cons mmed3_blk0_lift .nil)

theorem mmed3_all64 : mmed3Hints.allBlockIn64 = true := by
  decide +kernel

theorem mmed3_relocs_eq : mmed3Atom.relocs = [] := rfl

end Bzip2ProofLib.Decomp.mmed3
