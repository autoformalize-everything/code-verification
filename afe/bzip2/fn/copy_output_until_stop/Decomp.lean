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
# Decompiled `LowIR` + Translation Certificate for `copy_output_until_stop` (`.text.copy_output_until_stop`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Bzip2ProofLib.Decomp.copy_output_until_stop

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift Bzip2ProofLib.Atoms.Bzlib

private def copy_output_until_stop_blkBytes_0 : List (BitVec 8) :=
  [0x08#8, 0x00#8, 0x40#8, 0xf9#8, 0x09#8, 0x21#8, 0x40#8, 0xb9#8, 0x49#8, 0x06#8, 0x00#8, 0x34#8]

@[expose] def copy_output_until_stop_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.Offset (.gpr 8#5) 0x20#64) }
    ],
    term := some { inst := .cbz .W32 false (.gpr 9#5) 0xc8#64 } }

private def copy_output_until_stop_blkBytes_1 : List (BitVec 8) :=
  [0x0a#8, 0xa4#8, 0x4e#8, 0x29#8, 0x29#8, 0x7d#8, 0x40#8, 0x93#8, 0x3f#8, 0x01#8, 0x0a#8, 0x6b#8, 0xca#8, 0x05#8, 0x00#8, 0x54#8]

@[expose] def copy_output_until_stop_blk_1 : FnMachBlock :=
  { startOff := 12,
    insts := [
      { inst := .ldp .W32 false (.gpr 10#5) (.gpr 9#5) (.Offset (.gpr 0#5) 0x74#64) },
      { inst := .bitfield .W64 .SBFM (.gpr 9#5) (.gpr 9#5) 0 31 },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 9#5) (.gpr 10#5) .LSL 0 }
    ],
    term := some { inst := .bCond .GE 0xb8#64 } }

private def copy_output_until_stop_blkBytes_2 : List (BitVec 8) :=
  [0x0a#8, 0x28#8, 0x40#8, 0xf9#8, 0x08#8, 0x0d#8, 0x40#8, 0xf9#8, 0x49#8, 0x69#8, 0x69#8, 0x38#8, 0x09#8, 0x01#8, 0x00#8, 0x39#8, 0x0a#8, 0x00#8, 0x40#8, 0xf9#8, 0x08#8, 0x78#8, 0x40#8, 0xb9#8, 0x4b#8, 0x31#8, 0x44#8, 0x29#8, 0x49#8, 0x0d#8, 0x40#8, 0xf9#8, 0x08#8, 0x05#8, 0x00#8, 0x11#8, 0x08#8, 0x78#8, 0x00#8, 0xb9#8, 0x29#8, 0x05#8, 0x00#8, 0x91#8, 0x6b#8, 0x05#8, 0x00#8, 0x51#8, 0x8c#8, 0x05#8, 0x00#8, 0x31#8, 0x49#8, 0x0d#8, 0x00#8, 0xf9#8, 0x4b#8, 0x31#8, 0x04#8, 0x29#8, 0x83#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def copy_output_until_stop_blk_2 : FnMachBlock :=
  { startOff := 28,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 10#5) (.Offset (.gpr 0#5) 0x50#64) },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 8#5) 0x18#64) },
      { inst := .ldr .W32 .B8 false (.gpr 9#5) (.RegOffset (.gpr 10#5) (.gpr 9#5) .UXTX 0) },
      { inst := .str .B8 (.gpr 9#5) (.Offset (.gpr 8#5) 0x0#64) },
      { inst := .ldr .W64 .X64 false (.gpr 10#5) (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x78#64) },
      { inst := .ldp .W32 false (.gpr 11#5) (.gpr 12#5) (.Offset (.gpr 10#5) 0x20#64) },
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 10#5) 0x18#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 8#5) 1#12 false },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 0#5) 0x78#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 9#5) (.gpr 9#5) 1#12 false },
      { inst := .addSubImm .W32 .SUB (.gpr 11#5) (.gpr 11#5) 1#12 false },
      { inst := .addSubImm .W32 .ADDS (.gpr 12#5) (.gpr 12#5) 1#12 false },
      { inst := .str .X64 (.gpr 9#5) (.Offset (.gpr 10#5) 0x18#64) },
      { inst := .stp .W32 (.gpr 11#5) (.gpr 12#5) (.Offset (.gpr 10#5) 0x20#64) }
    ],
    term := some { inst := .bCond .CC 0x10#64 } }

private def copy_output_until_stop_blkBytes_3 : List (BitVec 8) :=
  [0x4c#8, 0x29#8, 0x40#8, 0xb9#8, 0x8c#8, 0x05#8, 0x00#8, 0x11#8, 0x4c#8, 0x29#8, 0x00#8, 0xb9#8]

@[expose] def copy_output_until_stop_blk_3 : FnMachBlock :=
  { startOff := 92,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 12#5) (.Offset (.gpr 10#5) 0x28#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 12#5) (.gpr 12#5) 1#12 false },
      { inst := .str .W32 (.gpr 12#5) (.Offset (.gpr 10#5) 0x28#64) }
    ],
    term := none }

private def copy_output_until_stop_blkBytes_4 : List (BitVec 8) :=
  [0x8b#8, 0x00#8, 0x00#8, 0x35#8]

@[expose] def copy_output_until_stop_blk_4 : FnMachBlock :=
  { startOff := 104,
    insts := [
    ],
    term := some { inst := .cbz .W32 true (.gpr 11#5) 0x10#64 } }

private def copy_output_until_stop_blkBytes_5 : List (BitVec 8) :=
  [0x20#8, 0x00#8, 0x80#8, 0x52#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def copy_output_until_stop_blk_5 : FnMachBlock :=
  { startOff := 108,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 0#5) 0x1#16 0 }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

private def copy_output_until_stop_blkBytes_6 : List (BitVec 8) :=
  [0xcb#8, 0xff#8, 0xff#8, 0x34#8]

@[expose] def copy_output_until_stop_blk_6 : FnMachBlock :=
  { startOff := 116,
    insts := [
    ],
    term := some { inst := .cbz .W32 false (.gpr 11#5) 0xfffffffffffffff8#64 } }

private def copy_output_until_stop_blkBytes_7 : List (BitVec 8) :=
  [0x0a#8, 0x74#8, 0x40#8, 0xb9#8, 0x1f#8, 0x01#8, 0x0a#8, 0x6b#8, 0x6a#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def copy_output_until_stop_blk_7 : FnMachBlock :=
  { startOff := 120,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 0#5) 0x74#64) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 8#5) (.gpr 10#5) .LSL 0 }
    ],
    term := some { inst := .bCond .GE 0xffffffffffffffec#64 } }

private def copy_output_until_stop_blkBytes_8 : List (BitVec 8) :=
  [0x0a#8, 0x28#8, 0x40#8, 0xf9#8, 0x48#8, 0xc9#8, 0x68#8, 0x38#8, 0x28#8, 0x01#8, 0x00#8, 0x39#8, 0x0a#8, 0x00#8, 0x40#8, 0xf9#8, 0x08#8, 0x78#8, 0x40#8, 0xb9#8, 0x4b#8, 0x31#8, 0x44#8, 0x29#8, 0x49#8, 0x0d#8, 0x40#8, 0xf9#8, 0x08#8, 0x05#8, 0x00#8, 0x11#8, 0x08#8, 0x78#8, 0x00#8, 0xb9#8, 0x29#8, 0x05#8, 0x00#8, 0x91#8, 0x6b#8, 0x05#8, 0x00#8, 0x51#8, 0x8c#8, 0x05#8, 0x00#8, 0x31#8, 0x49#8, 0x0d#8, 0x00#8, 0xf9#8, 0x4b#8, 0x31#8, 0x04#8, 0x29#8, 0xc3#8, 0xfd#8, 0xff#8, 0x54#8]

@[expose] def copy_output_until_stop_blk_8 : FnMachBlock :=
  { startOff := 132,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 10#5) (.Offset (.gpr 0#5) 0x50#64) },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.RegOffset (.gpr 10#5) (.gpr 8#5) .SXTW 0) },
      { inst := .str .B8 (.gpr 8#5) (.Offset (.gpr 9#5) 0x0#64) },
      { inst := .ldr .W64 .X64 false (.gpr 10#5) (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x78#64) },
      { inst := .ldp .W32 false (.gpr 11#5) (.gpr 12#5) (.Offset (.gpr 10#5) 0x20#64) },
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 10#5) 0x18#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 8#5) 1#12 false },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 0#5) 0x78#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 9#5) (.gpr 9#5) 1#12 false },
      { inst := .addSubImm .W32 .SUB (.gpr 11#5) (.gpr 11#5) 1#12 false },
      { inst := .addSubImm .W32 .ADDS (.gpr 12#5) (.gpr 12#5) 1#12 false },
      { inst := .str .X64 (.gpr 9#5) (.Offset (.gpr 10#5) 0x18#64) },
      { inst := .stp .W32 (.gpr 11#5) (.gpr 12#5) (.Offset (.gpr 10#5) 0x20#64) }
    ],
    term := some { inst := .bCond .CC 0xffffffffffffffb8#64 } }

private def copy_output_until_stop_blkBytes_9 : List (BitVec 8) :=
  [0x4c#8, 0x29#8, 0x40#8, 0xb9#8, 0x8c#8, 0x05#8, 0x00#8, 0x11#8, 0x4c#8, 0x29#8, 0x00#8, 0xb9#8, 0xea#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def copy_output_until_stop_blk_9 : FnMachBlock :=
  { startOff := 192,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 12#5) (.Offset (.gpr 10#5) 0x28#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 12#5) (.gpr 12#5) 1#12 false },
      { inst := .str .W32 (.gpr 12#5) (.Offset (.gpr 10#5) 0x28#64) }
    ],
    term := some { inst := .b 0xffffffffffffffa8#64 } }

private def copy_output_until_stop_blkBytes_10 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x1f#8, 0x2a#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def copy_output_until_stop_blk_10 : FnMachBlock :=
  { startOff := 208,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 0#5) (.xzr) (.xzr) .LSL 0 }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

@[expose] def copy_output_until_stopMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [],
    blocks := [copy_output_until_stop_blk_0, copy_output_until_stop_blk_1, copy_output_until_stop_blk_2, copy_output_until_stop_blk_3, copy_output_until_stop_blk_4, copy_output_until_stop_blk_5, copy_output_until_stop_blk_6, copy_output_until_stop_blk_7, copy_output_until_stop_blk_8, copy_output_until_stop_blk_9, copy_output_until_stop_blk_10] }

@[expose] def copy_output_until_stopHints : FnHints :=
  { layout := {
      frameSize := 0,
      maxCalleeStack := 0,
      regions := [] },
    blockIns := [
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 8#5, .i64), (.gpr 9#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 10#5, .i64), (.gpr 11#5, .i64), (.gpr 0#5, .i64), (.gpr 8#5, .i64), (.gpr 9#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 11#5, .i64), (.gpr 0#5, .i64), (.gpr 8#5, .i64), (.gpr 9#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 11#5, .i64), (.gpr 0#5, .i64), (.gpr 8#5, .i64), (.gpr 9#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 8#5, .i64), (.gpr 9#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 8#5, .i64), (.gpr 9#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 10#5, .i64), (.gpr 11#5, .i64), (.gpr 0#5, .i64), (.gpr 8#5, .i64), (.gpr 9#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [], hasFlags := false }
    ],
    retRegs := [(.gpr 0#5, .i64)] }

-- Block 0 (%0=x0)
@[expose] def copy_output_until_stop_ir_0 : BasicBlock :=
  { params := [.i64],
    ops := [
      .load .X64 false true 0,  -- %1
      .pure (.const64 0x20#64) [],  -- %2
      .pure .add64 [1, 0],  -- %3
      .load .W32 false false 0  -- %4
    ],
    term := .condBr (.eqZero32 0) 10 [] 1 [4, 3] }

-- Block 1 (%0=x0, %1=x8)
@[expose] def copy_output_until_stop_ir_1 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x74#64) [],  -- %2
      .pure .add64 [2, 0],  -- %3
      .load .X64 false true 0,  -- %4
      .pure .trunc64to32 [0],  -- %5
      .pure (.lsr64Imm 32) [1],  -- %6
      .pure .trunc64to32 [0],  -- %7
      .pure .zext32to64 [0],  -- %8
      .pure (.sbfm64 0 31) [0],  -- %9
      .pure .trunc64to32 [0],  -- %10
      .pure .sub32 [0, 5],  -- %11
      .pure .subFlags32 [1, 6]  -- %12
    ],
    term := .condBr (.flags .GE 0) 10 [] 2 [12, 11, 3] }

-- Block 2 (%0=x0, %1=x8, %2=x9)
@[expose] def copy_output_until_stop_ir_2 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0x50#64) [],  -- %3
      .pure .add64 [3, 0],  -- %4
      .load .X64 false true 0,  -- %5
      .pure (.const64 0x18#64) [],  -- %6
      .pure .add64 [5, 0],  -- %7
      .load .X64 false true 0,  -- %8
      .pure .add64 [3, 6],  -- %9
      .load .B8 false false 0,  -- %10
      .store .B8 2 0,  -- effect
      .load .X64 false true 10,  -- %11
      .pure (.const64 0x78#64) [],  -- %12
      .pure .add64 [12, 0],  -- %13
      .load .W32 false false 0,  -- %14
      .pure (.const64 0x20#64) [],  -- %15
      .pure .add64 [4, 0],  -- %16
      .load .X64 false true 0,  -- %17
      .pure .trunc64to32 [0],  -- %18
      .pure (.lsr64Imm 32) [1],  -- %19
      .pure .trunc64to32 [0],  -- %20
      .pure (.const64 0x18#64) [],  -- %21
      .pure .add64 [10, 0],  -- %22
      .load .X64 false true 0,  -- %23
      .pure (.const32 0x1#32) [],  -- %24
      .pure .add32 [10, 0],  -- %25
      .pure (.const64 0x78#64) [],  -- %26
      .pure .add64 [26, 0],  -- %27
      .store .W32 0 2,  -- effect
      .pure (.const64 0x1#64) [],  -- %28
      .pure .add64 [5, 0],  -- %29
      .pure (.const32 0x1#32) [],  -- %30
      .pure .sub32 [12, 0],  -- %31
      .pure (.const32 0x1#32) [],  -- %32
      .pure .add32 [12, 0],  -- %33
      .pure .addFlags32 [13, 1],  -- %34
      .pure (.const64 0x18#64) [],  -- %35
      .pure .add64 [24, 0],  -- %36
      .store .X64 0 7,  -- effect
      .pure .zext32to64 [5],  -- %37
      .pure .zext32to64 [4],  -- %38
      .pure (.shl64Imm 32) [0],  -- %39
      .pure .or64 [2, 0],  -- %40
      .pure (.const64 0x20#64) [],  -- %41
      .pure .add64 [30, 0],  -- %42
      .store .X64 0 2,  -- effect
      .pure .zext32to64 [11],  -- %43
      .pure .zext32to64 [18],  -- %44
      .pure .zext32to64 [13],  -- %45
      .pure .zext32to64 [20]  -- %46
    ],
    term := .condBr (.flags .CC 12) 4 [3, 46, 2, 17] 3 [35, 1, 46, 0, 17] }

-- Block 3 (%0=x10, %1=x11, %2=x0, %3=x8, %4=x9)
@[expose] def copy_output_until_stop_ir_3 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x28#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .load .W32 false false 0,  -- %7
      .pure (.const32 0x1#32) [],  -- %8
      .pure .add32 [1, 0],  -- %9
      .pure (.const64 0x28#64) [],  -- %10
      .pure .add64 [10, 0],  -- %11
      .store .W32 0 2  -- effect
    ],
    term := .jump 4 [10, 9, 8, 7] }

-- Block 4 (%0=x11, %1=x0, %2=x8, %3=x9)
@[expose] def copy_output_until_stop_ir_4 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [3]  -- %4
    ],
    term := .condBr (.neZero32 0) 7 [3, 2, 1] 5 [] }

-- Block 5 (no params)
@[expose] def copy_output_until_stop_ir_5 : BasicBlock :=
  { params := [],
    ops := [
      .pure (.const32 0x1#32) [],  -- %0
      .pure .zext32to64 [0]  -- %1
    ],
    term := .ret [0] }

-- Block 6 (%0=x11, %1=x0, %2=x8, %3=x9)
@[expose] def copy_output_until_stop_ir_6 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [3]  -- %4
    ],
    term := .condBr (.eqZero32 0) 5 [] 7 [3, 2, 1] }

-- Block 7 (%0=x0, %1=x8, %2=x9)
@[expose] def copy_output_until_stop_ir_7 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0x74#64) [],  -- %3
      .pure .add64 [3, 0],  -- %4
      .load .W32 false false 0,  -- %5
      .pure .trunc64to32 [4],  -- %6
      .pure .sub32 [0, 1],  -- %7
      .pure .subFlags32 [1, 2]  -- %8
    ],
    term := .condBr (.flags .GE 0) 5 [] 8 [8, 7, 6] }

-- Block 8 (%0=x0, %1=x8, %2=x9)
@[expose] def copy_output_until_stop_ir_8 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0x50#64) [],  -- %3
      .pure .add64 [3, 0],  -- %4
      .load .X64 false true 0,  -- %5
      .pure .trunc64to32 [4],  -- %6
      .pure .sext32to64 [0],  -- %7
      .pure .add64 [2, 0],  -- %8
      .load .B8 false false 0,  -- %9
      .store .B8 7 0,  -- effect
      .load .X64 false true 9,  -- %10
      .pure (.const64 0x78#64) [],  -- %11
      .pure .add64 [11, 0],  -- %12
      .load .W32 false false 0,  -- %13
      .pure (.const64 0x20#64) [],  -- %14
      .pure .add64 [4, 0],  -- %15
      .load .X64 false true 0,  -- %16
      .pure .trunc64to32 [0],  -- %17
      .pure (.lsr64Imm 32) [1],  -- %18
      .pure .trunc64to32 [0],  -- %19
      .pure (.const64 0x18#64) [],  -- %20
      .pure .add64 [10, 0],  -- %21
      .load .X64 false true 0,  -- %22
      .pure (.const32 0x1#32) [],  -- %23
      .pure .add32 [10, 0],  -- %24
      .pure (.const64 0x78#64) [],  -- %25
      .pure .add64 [25, 0],  -- %26
      .store .W32 0 2,  -- effect
      .pure (.const64 0x1#64) [],  -- %27
      .pure .add64 [5, 0],  -- %28
      .pure (.const32 0x1#32) [],  -- %29
      .pure .sub32 [12, 0],  -- %30
      .pure (.const32 0x1#32) [],  -- %31
      .pure .add32 [12, 0],  -- %32
      .pure .addFlags32 [13, 1],  -- %33
      .pure (.const64 0x18#64) [],  -- %34
      .pure .add64 [24, 0],  -- %35
      .store .X64 0 7,  -- effect
      .pure .zext32to64 [5],  -- %36
      .pure .zext32to64 [4],  -- %37
      .pure (.shl64Imm 32) [0],  -- %38
      .pure .or64 [2, 0],  -- %39
      .pure (.const64 0x20#64) [],  -- %40
      .pure .add64 [30, 0],  -- %41
      .store .X64 0 2,  -- effect
      .pure .zext32to64 [11],  -- %42
      .pure .zext32to64 [18],  -- %43
      .pure .zext32to64 [13],  -- %44
      .pure .zext32to64 [20]  -- %45
    ],
    term := .condBr (.flags .CC 12) 6 [3, 45, 2, 17] 9 [35, 1, 45, 0, 17] }

-- Block 9 (%0=x10, %1=x11, %2=x0, %3=x8, %4=x9)
@[expose] def copy_output_until_stop_ir_9 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x28#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .load .W32 false false 0,  -- %7
      .pure (.const32 0x1#32) [],  -- %8
      .pure .add32 [1, 0],  -- %9
      .pure (.const64 0x28#64) [],  -- %10
      .pure .add64 [10, 0],  -- %11
      .store .W32 0 2  -- effect
    ],
    term := .jump 6 [10, 9, 8, 7] }

-- Block 10 (no params)
@[expose] def copy_output_until_stop_ir_10 : BasicBlock :=
  { params := [],
    ops := [
      .pure (.const32 0x0#32) [],  -- %0
      .pure (.const32 0x0#32) [],  -- %1
      .pure .or32 [1, 0],  -- %2
      .pure .zext32to64 [0]  -- %3
    ],
    term := .ret [0] }

@[expose] def copy_output_until_stopIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64],
    retTys := [.i64],
    allocas := [],
    blocks := [copy_output_until_stop_ir_0, copy_output_until_stop_ir_1, copy_output_until_stop_ir_2, copy_output_until_stop_ir_3, copy_output_until_stop_ir_4, copy_output_until_stop_ir_5, copy_output_until_stop_ir_6, copy_output_until_stop_ir_7, copy_output_until_stop_ir_8, copy_output_until_stop_ir_9, copy_output_until_stop_ir_10] }

private def copy_output_until_stopBlockOffs : List Nat := [0, 12, 28, 92, 104, 108, 116, 120, 132, 192, 208]

private def copy_output_until_stopChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  [([], copy_output_until_stop_blkBytes_0), ([], copy_output_until_stop_blkBytes_1), ([], copy_output_until_stop_blkBytes_2), ([], copy_output_until_stop_blkBytes_3), ([], copy_output_until_stop_blkBytes_4), ([], copy_output_until_stop_blkBytes_5), ([], copy_output_until_stop_blkBytes_6), ([], copy_output_until_stop_blkBytes_7), ([], copy_output_until_stop_blkBytes_8), ([], copy_output_until_stop_blkBytes_9), ([], copy_output_until_stop_blkBytes_10)]

private def copy_output_until_stopTail : List (BitVec 8) := []

private theorem copy_output_until_stop_meta_ok :
    checkFnCertMeta copy_output_until_stopAtom copy_output_until_stopMachCFG copy_output_until_stopHints copy_output_until_stopIR copy_output_until_stopChunks copy_output_until_stopTail copy_output_until_stopBlockOffs = true := by
  decide +kernel

private theorem copy_output_until_stop_blk0_mach :
    checkFnMachBlockBytes copy_output_until_stopAtom.relocs copy_output_until_stop_blkBytes_0 copy_output_until_stop_blk_0 = true := by
  decide +kernel
private theorem copy_output_until_stop_blk0_lift :
    (liftFnBlockFast copy_output_until_stopBlockOffs copy_output_until_stopHints 0 copy_output_until_stop_blk_0 == some copy_output_until_stop_ir_0) = true := by
  decide +kernel
private theorem copy_output_until_stop_blk1_mach :
    checkFnMachBlockBytes copy_output_until_stopAtom.relocs copy_output_until_stop_blkBytes_1 copy_output_until_stop_blk_1 = true := by
  decide +kernel
private theorem copy_output_until_stop_blk1_lift :
    (liftFnBlockFast copy_output_until_stopBlockOffs copy_output_until_stopHints 1 copy_output_until_stop_blk_1 == some copy_output_until_stop_ir_1) = true := by
  decide +kernel
private theorem copy_output_until_stop_blk2_mach :
    checkFnMachBlockBytes copy_output_until_stopAtom.relocs copy_output_until_stop_blkBytes_2 copy_output_until_stop_blk_2 = true := by
  decide +kernel
private theorem copy_output_until_stop_blk2_lift :
    (liftFnBlockFast copy_output_until_stopBlockOffs copy_output_until_stopHints 2 copy_output_until_stop_blk_2 == some copy_output_until_stop_ir_2) = true := by
  decide +kernel
private theorem copy_output_until_stop_blk3_mach :
    checkFnMachBlockBytes copy_output_until_stopAtom.relocs copy_output_until_stop_blkBytes_3 copy_output_until_stop_blk_3 = true := by
  decide +kernel
private theorem copy_output_until_stop_blk3_lift :
    (liftFnBlockFast copy_output_until_stopBlockOffs copy_output_until_stopHints 3 copy_output_until_stop_blk_3 == some copy_output_until_stop_ir_3) = true := by
  decide +kernel
private theorem copy_output_until_stop_blk4_mach :
    checkFnMachBlockBytes copy_output_until_stopAtom.relocs copy_output_until_stop_blkBytes_4 copy_output_until_stop_blk_4 = true := by
  decide +kernel
private theorem copy_output_until_stop_blk4_lift :
    (liftFnBlockFast copy_output_until_stopBlockOffs copy_output_until_stopHints 4 copy_output_until_stop_blk_4 == some copy_output_until_stop_ir_4) = true := by
  decide +kernel
private theorem copy_output_until_stop_blk5_mach :
    checkFnMachBlockBytes copy_output_until_stopAtom.relocs copy_output_until_stop_blkBytes_5 copy_output_until_stop_blk_5 = true := by
  decide +kernel
private theorem copy_output_until_stop_blk5_lift :
    (liftFnBlockFast copy_output_until_stopBlockOffs copy_output_until_stopHints 5 copy_output_until_stop_blk_5 == some copy_output_until_stop_ir_5) = true := by
  decide +kernel
private theorem copy_output_until_stop_blk6_mach :
    checkFnMachBlockBytes copy_output_until_stopAtom.relocs copy_output_until_stop_blkBytes_6 copy_output_until_stop_blk_6 = true := by
  decide +kernel
private theorem copy_output_until_stop_blk6_lift :
    (liftFnBlockFast copy_output_until_stopBlockOffs copy_output_until_stopHints 6 copy_output_until_stop_blk_6 == some copy_output_until_stop_ir_6) = true := by
  decide +kernel
private theorem copy_output_until_stop_blk7_mach :
    checkFnMachBlockBytes copy_output_until_stopAtom.relocs copy_output_until_stop_blkBytes_7 copy_output_until_stop_blk_7 = true := by
  decide +kernel
private theorem copy_output_until_stop_blk7_lift :
    (liftFnBlockFast copy_output_until_stopBlockOffs copy_output_until_stopHints 7 copy_output_until_stop_blk_7 == some copy_output_until_stop_ir_7) = true := by
  decide +kernel
private theorem copy_output_until_stop_blk8_mach :
    checkFnMachBlockBytes copy_output_until_stopAtom.relocs copy_output_until_stop_blkBytes_8 copy_output_until_stop_blk_8 = true := by
  decide +kernel
private theorem copy_output_until_stop_blk8_lift :
    (liftFnBlockFast copy_output_until_stopBlockOffs copy_output_until_stopHints 8 copy_output_until_stop_blk_8 == some copy_output_until_stop_ir_8) = true := by
  decide +kernel
private theorem copy_output_until_stop_blk9_mach :
    checkFnMachBlockBytes copy_output_until_stopAtom.relocs copy_output_until_stop_blkBytes_9 copy_output_until_stop_blk_9 = true := by
  decide +kernel
private theorem copy_output_until_stop_blk9_lift :
    (liftFnBlockFast copy_output_until_stopBlockOffs copy_output_until_stopHints 9 copy_output_until_stop_blk_9 == some copy_output_until_stop_ir_9) = true := by
  decide +kernel
private theorem copy_output_until_stop_blk10_mach :
    checkFnMachBlockBytes copy_output_until_stopAtom.relocs copy_output_until_stop_blkBytes_10 copy_output_until_stop_blk_10 = true := by
  decide +kernel
private theorem copy_output_until_stop_blk10_lift :
    (liftFnBlockFast copy_output_until_stopBlockOffs copy_output_until_stopHints 10 copy_output_until_stop_blk_10 == some copy_output_until_stop_ir_10) = true := by
  decide +kernel

theorem copy_output_until_stop_decompiled :
    checkFnDecompiled copy_output_until_stopAtom copy_output_until_stopMachCFG copy_output_until_stopHints copy_output_until_stopIR = true :=
  checkFnDecompiled_of_perBlock copy_output_until_stopChunks copy_output_until_stopTail copy_output_until_stopBlockOffs copy_output_until_stop_meta_ok
    (.cons copy_output_until_stop_blk0_mach (.cons copy_output_until_stop_blk1_mach (.cons copy_output_until_stop_blk2_mach (.cons copy_output_until_stop_blk3_mach (.cons copy_output_until_stop_blk4_mach (.cons copy_output_until_stop_blk5_mach (.cons copy_output_until_stop_blk6_mach (.cons copy_output_until_stop_blk7_mach (.cons copy_output_until_stop_blk8_mach (.cons copy_output_until_stop_blk9_mach (.cons copy_output_until_stop_blk10_mach .nil)))))))))))
    (.cons copy_output_until_stop_blk0_lift (.cons copy_output_until_stop_blk1_lift (.cons copy_output_until_stop_blk2_lift (.cons copy_output_until_stop_blk3_lift (.cons copy_output_until_stop_blk4_lift (.cons copy_output_until_stop_blk5_lift (.cons copy_output_until_stop_blk6_lift (.cons copy_output_until_stop_blk7_lift (.cons copy_output_until_stop_blk8_lift (.cons copy_output_until_stop_blk9_lift (.cons copy_output_until_stop_blk10_lift .nil)))))))))))

theorem copy_output_until_stop_all64 : copy_output_until_stopHints.allBlockIn64 = true := by
  decide +kernel

theorem copy_output_until_stop_relocs_eq : copy_output_until_stopAtom.relocs = [] := rfl

end Bzip2ProofLib.Decomp.copy_output_until_stop
