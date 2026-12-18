/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Lift.FnCert
public import Bzip2ProofLib.Atoms.Decompress
public import fn.BZ2_decompress.Decomp.Meta

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Bzip2ProofLib.Decomp.BZ2_decompress

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift Bzip2ProofLib.Atoms.Decompress

@[expose] def decompress_blkBytes_183 : List (BitVec 8) :=
  [0xa3#8, 0x83#8, 0x1b#8, 0xb8#8, 0xe3#8, 0x03#8, 0x1a#8, 0x2a#8, 0xfa#8, 0x03#8, 0x07#8, 0x2a#8, 0x49#8, 0x05#8, 0x80#8, 0x52#8, 0x08#8, 0x21#8, 0x00#8, 0x71#8, 0xe7#8, 0x03#8, 0x0b#8, 0x2a#8, 0x09#8, 0x08#8, 0x00#8, 0xb9#8, 0xcb#8, 0x08#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_183 : FnMachBlock :=
  { startOff := 4496,
    insts := [
      { inst := .str .W32 (.gpr 3#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffb8#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 3#5) (.xzr) (.gpr 26#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 26#5) (.xzr) (.gpr 7#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x2a#16 0 },
      { inst := .addSubImm .W32 .SUBS (.gpr 8#5) (.gpr 8#5) 8#12 false },
      { inst := .logicalShift .W32 .ORR (.gpr 7#5) (.xzr) (.gpr 11#5) .LSL 0 },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 0#5) 0x8#64) }
    ],
    term := some { inst := .bCond .LT 0x118#64 } }

-- Block 183 (%0=x3, %1=x26, %2=x7, %3=x8, %4=x11, %5=x0, %6=x22, %7=x6, %8=x30, %9=x20, %10=x15, %11=x19, %12=x18, %13=x2, %14=x21, %15=x28, %16=x5, %17=x17, %18=x23, %19=x16, %20=x27, %21=x24, %22=x14, %23=x4, %24=x25, %25=x1)
@[expose] def decompress_ir_183 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 136) [],  -- %26
      .pure (.const64 0xffffffffffffffb8#64) [],  -- %27
      .pure .add64 [1, 0],  -- %28
      .pure .trunc64to32 [28],  -- %29
      .store .W32 1 0,  -- effect
      .pure (.const32 0x0#32) [],  -- %30
      .pure .trunc64to32 [29],  -- %31
      .pure .or32 [1, 0],  -- %32
      .pure (.const32 0x0#32) [],  -- %33
      .pure .trunc64to32 [31],  -- %34
      .pure .or32 [1, 0],  -- %35
      .pure (.const32 0x2a#32) [],  -- %36
      .pure .trunc64to32 [33],  -- %37
      .pure (.const32 0x8#32) [],  -- %38
      .pure .sub32 [1, 0],  -- %39
      .pure .subFlags32 [2, 1],  -- %40
      .pure (.const32 0x0#32) [],  -- %41
      .pure .trunc64to32 [37],  -- %42
      .pure .or32 [1, 0],  -- %43
      .pure (.const64 0x8#64) [],  -- %44
      .pure .add64 [39, 0],  -- %45
      .store .W32 0 9,  -- effect
      .pure .zext32to64 [6],  -- %46
      .pure .zext32to64 [3],  -- %47
      .pure .zext32to64 [12],  -- %48
      .pure .zext32to64 [16],  -- %49
      .pure .zext32to64 [10],  -- %50
      .pure .zext32to64 [7],  -- %51
      .pure .zext32to64 [16],  -- %52
      .pure .zext32to64 [20]  -- %53
    ],
    term := .condBr (.flags .LT 13) 193 [48, 7, 6, 5, 4, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28] 184 [48, 3, 2, 1, 0, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28] }

theorem decompress_blk183_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_183 decompress_blk_183 = true := by
  decide +kernel

theorem decompress_blk183_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 183 decompress_blk_183 == some decompress_ir_183) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_184 : List (BitVec 8) :=
  [0x0b#8, 0x20#8, 0x40#8, 0xb9#8]

@[expose] def decompress_blk_184 : FnMachBlock :=
  { startOff := 4528,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.gpr 0#5) 0x20#64) }
    ],
    term := none }

-- Block 184 (%0=x0, %1=x8, %2=x7, %3=x26, %4=x3, %5=x22, %6=x6, %7=x30, %8=x20, %9=x15, %10=x19, %11=x18, %12=x2, %13=x21, %14=x28, %15=x5, %16=x17, %17=x23, %18=x16, %19=x27, %20=x24, %21=x14, %22=x4, %23=x25, %24=x1)
@[expose] def decompress_ir_184 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x20#64) [],  -- %25
      .pure .add64 [25, 0],  -- %26
      .load .W32 false false 0,  -- %27
      .pure .zext32to64 [0]  -- %28
    ],
    term := .jump 185 [0, 27, 26, 25, 24, 28, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk184_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_184 decompress_blk_184 = true := by
  decide +kernel

theorem decompress_blk184_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 184 decompress_blk_184 == some decompress_ir_184) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_185 : List (BitVec 8) :=
  [0x69#8, 0x25#8, 0xc8#8, 0x1a#8, 0xeb#8, 0x03#8, 0x07#8, 0x2a#8, 0xe7#8, 0x03#8, 0x1a#8, 0x2a#8, 0xfa#8, 0x03#8, 0x03#8, 0x2a#8, 0xa3#8, 0x83#8, 0x5b#8, 0xb8#8, 0x08#8, 0x24#8, 0x00#8, 0xb9#8, 0x29#8, 0x1d#8, 0x00#8, 0x12#8, 0x3f#8, 0xc9#8, 0x01#8, 0x71#8, 0x01#8, 0x5e#8, 0x01#8, 0x54#8]

@[expose] def decompress_blk_185 : FnMachBlock :=
  { startOff := 4532,
    insts := [
      { inst := .dataProc2 .W32 .LSRV (.gpr 9#5) (.gpr 11#5) (.gpr 8#5) },
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.xzr) (.gpr 7#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 7#5) (.xzr) (.gpr 26#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 26#5) (.xzr) (.gpr 3#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 3#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffb8#64) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) },
      { inst := .logicalImm .W32 .AND (.gpr 9#5) (.gpr 9#5) 0xff000000ff#64 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 9#5) 114#12 false }
    ],
    term := some { inst := .bCond .NE 0x2bc0#64 } }

-- Block 185 (%0=x11, %1=x8, %2=x7, %3=x26, %4=x3, %5=x0, %6=x22, %7=x6, %8=x30, %9=x20, %10=x15, %11=x19, %12=x18, %13=x2, %14=x21, %15=x28, %16=x5, %17=x17, %18=x23, %19=x16, %20=x27, %21=x24, %22=x14, %23=x4, %24=x25, %25=x1)
@[expose] def decompress_ir_185 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [25],  -- %26
      .pure .trunc64to32 [25],  -- %27
      .pure .lsr32 [1, 0],  -- %28
      .pure (.const32 0x0#32) [],  -- %29
      .pure .trunc64to32 [27],  -- %30
      .pure .or32 [1, 0],  -- %31
      .pure (.const32 0x0#32) [],  -- %32
      .pure .trunc64to32 [29],  -- %33
      .pure .or32 [1, 0],  -- %34
      .pure (.const32 0x0#32) [],  -- %35
      .pure .trunc64to32 [31],  -- %36
      .pure .or32 [1, 0],  -- %37
      .pure (.allocaAddr 0 136) [],  -- %38
      .pure (.const64 0xffffffffffffffb8#64) [],  -- %39
      .pure .add64 [1, 0],  -- %40
      .load .W32 false false 0,  -- %41
      .pure (.const64 0x24#64) [],  -- %42
      .pure .add64 [37, 0],  -- %43
      .pure .trunc64to32 [42],  -- %44
      .store .W32 1 0,  -- effect
      .pure (.const32 0xff#32) [],  -- %45
      .pure .and32 [17, 0],  -- %46
      .pure (.const32 0x72#32) [],  -- %47
      .pure .sub32 [1, 0],  -- %48
      .pure .subFlags32 [2, 1],  -- %49
      .pure .zext32to64 [18],  -- %50
      .pure .zext32to64 [9],  -- %51
      .pure .zext32to64 [17],  -- %52
      .pure .zext32to64 [15],  -- %53
      .pure .zext32to64 [12],  -- %54
      .pure .zext32to64 [17],  -- %55
      .pure .zext32to64 [21],  -- %56
      .pure .zext32to64 [25]  -- %57
    ],
    term := .condBr (.flags .NE 8) 602 [51, 50, 49, 48, 7, 47, 46, 45, 44, 6, 43, 42, 41, 40, 39, 5, 38, 37, 36, 4, 35, 34, 33, 32] 186 [56, 52, 3, 45, 33, 44, 43, 49, 36, 38, 40, 2, 1, 0, 47, 48, 46, 50, 34, 41, 39, 42, 37, 51, 35, 32] }

theorem decompress_blk185_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_185 decompress_blk_185 = true := by
  decide +kernel

theorem decompress_blk185_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 185 decompress_blk_185 == some decompress_ir_185) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_186 : List (BitVec 8) :=
  [0x69#8, 0x05#8, 0x80#8, 0x52#8, 0x08#8, 0x21#8, 0x00#8, 0x71#8, 0x09#8, 0x08#8, 0x00#8, 0xb9#8, 0x6b#8, 0x02#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_186 : FnMachBlock :=
  { startOff := 4568,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x2b#16 0 },
      { inst := .addSubImm .W32 .SUBS (.gpr 8#5) (.gpr 8#5) 8#12 false },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 0#5) 0x8#64) }
    ],
    term := some { inst := .bCond .LT 0x4c#64 } }

-- Block 186 (%0=x8, %1=x0, %2=x3, %3=x18, %4=x25, %5=x2, %6=x21, %7=x30, %8=x24, %9=x16, %10=x17, %11=x26, %12=x7, %13=x11, %14=x15, %15=x20, %16=x19, %17=x6, %18=x4, %19=x5, %20=x23, %21=x28, %22=x27, %23=x22, %24=x14, %25=x1)
@[expose] def decompress_ir_186 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x2b#32) [],  -- %26
      .pure .trunc64to32 [26],  -- %27
      .pure (.const32 0x8#32) [],  -- %28
      .pure .sub32 [1, 0],  -- %29
      .pure .subFlags32 [2, 1],  -- %30
      .pure (.const64 0x8#64) [],  -- %31
      .pure .add64 [30, 0],  -- %32
      .store .W32 0 6,  -- effect
      .pure .zext32to64 [3],  -- %33
      .pure .zext32to64 [4]  -- %34
    ],
    term := .condBr (.flags .LT 4) 188 [32, 31, 30, 29, 28, 33, 27, 26, 25, 24, 23, 22, 21, 1, 11, 17, 19, 20, 18, 13, 15, 14, 12, 10, 16, 9] 187 [20, 19, 21, 33, 18, 17, 26, 16, 15, 14, 30, 13, 29, 25, 12, 31, 28, 24, 22, 0, 32, 23, 11, 27] }

theorem decompress_blk186_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_186 decompress_blk_186 = true := by
  decide +kernel

theorem decompress_blk186_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 186 decompress_blk_186 == some decompress_ir_186) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_187 : List (BitVec 8) :=
  [0xaf#8, 0xd3#8, 0x3a#8, 0x29#8, 0xf4#8, 0x03#8, 0x0b#8, 0x2a#8, 0x0b#8, 0x20#8, 0x40#8, 0xb9#8, 0xb3#8, 0x1b#8, 0x3c#8, 0xa9#8, 0xe1#8, 0x03#8, 0x18#8, 0x2a#8, 0xe6#8, 0x03#8, 0x04#8, 0xaa#8, 0xe4#8, 0x03#8, 0x05#8, 0xaa#8, 0xe5#8, 0x03#8, 0x17#8, 0x2a#8, 0xf7#8, 0x03#8, 0x19#8, 0xaa#8, 0xee#8, 0x03#8, 0x1c#8, 0x2a#8, 0xfc#8, 0x03#8, 0x02#8, 0xaa#8, 0xf3#8, 0x03#8, 0x10#8, 0x2a#8, 0xf9#8, 0x03#8, 0x1b#8, 0x2a#8, 0xef#8, 0x03#8, 0x12#8, 0x2a#8, 0xf8#8, 0x03#8, 0x15#8, 0x2a#8, 0xfb#8, 0x03#8, 0x11#8, 0x2a#8, 0xa7#8, 0x03#8, 0x1f#8, 0xb8#8, 0x51#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_187 : FnMachBlock :=
  { startOff := 4584,
    insts := [
      { inst := .stp .W32 (.gpr 15#5) (.gpr 20#5) (.Offset (.gpr 29#5) 0xffffffffffffffd4#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 20#5) (.xzr) (.gpr 11#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.gpr 0#5) 0x20#64) },
      { inst := .stp .W64 (.gpr 19#5) (.gpr 6#5) (.Offset (.gpr 29#5) 0xffffffffffffffc0#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 1#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 6#5) (.xzr) (.gpr 4#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 4#5) (.xzr) (.gpr 5#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 5#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 23#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 14#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 28#5) (.xzr) (.gpr 2#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 19#5) (.xzr) (.gpr 16#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 25#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 15#5) (.xzr) (.gpr 18#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 24#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 27#5) (.xzr) (.gpr 17#5) .LSL 0 },
      { inst := .str .W32 (.gpr 7#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff0#64) }
    ],
    term := some { inst := .b 0x144#64 } }

-- Block 187 (%0=x15, %1=x20, %2=x11, %3=x0, %4=x19, %5=x6, %6=x24, %7=x4, %8=x5, %9=x23, %10=x25, %11=x28, %12=x2, %13=x16, %14=x27, %15=x18, %16=x21, %17=x17, %18=x7, %19=x8, %20=x3, %21=x26, %22=x22, %23=x30)
@[expose] def decompress_ir_187 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [23],  -- %24
      .pure .zext32to64 [0],  -- %25
      .pure .trunc64to32 [24],  -- %26
      .pure .zext32to64 [0],  -- %27
      .pure (.shl64Imm 32) [0],  -- %28
      .pure .or64 [3, 0],  -- %29
      .pure (.allocaAddr 0 136) [],  -- %30
      .pure (.const64 0xffffffffffffffd4#64) [],  -- %31
      .pure .add64 [1, 0],  -- %32
      .store .X64 0 3,  -- effect
      .pure (.const32 0x0#32) [],  -- %33
      .pure .trunc64to32 [31],  -- %34
      .pure .or32 [1, 0],  -- %35
      .pure (.const64 0x20#64) [],  -- %36
      .pure .add64 [33, 0],  -- %37
      .load .W32 false false 0,  -- %38
      .pure (.allocaAddr 0 136) [],  -- %39
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %40
      .pure .add64 [1, 0],  -- %41
      .storePair64 0 37 36,  -- effect
      .pure (.const32 0x0#32) [],  -- %42
      .pure .trunc64to32 [36],  -- %43
      .pure .or32 [1, 0],  -- %44
      .pure (.const64 0x0#64) [],  -- %45
      .pure .or64 [0, 38],  -- %46
      .pure (.const64 0x0#64) [],  -- %47
      .pure .or64 [0, 39],  -- %48
      .pure (.const32 0x0#32) [],  -- %49
      .pure .trunc64to32 [40],  -- %50
      .pure .or32 [1, 0],  -- %51
      .pure (.const64 0x0#64) [],  -- %52
      .pure .or64 [0, 42],  -- %53
      .pure (.const32 0x0#32) [],  -- %54
      .pure .trunc64to32 [43],  -- %55
      .pure .or32 [1, 0],  -- %56
      .pure (.const64 0x0#64) [],  -- %57
      .pure .or64 [0, 45],  -- %58
      .pure (.const32 0x0#32) [],  -- %59
      .pure .trunc64to32 [46],  -- %60
      .pure .or32 [1, 0],  -- %61
      .pure (.const32 0x0#32) [],  -- %62
      .pure .trunc64to32 [48],  -- %63
      .pure .or32 [1, 0],  -- %64
      .pure (.const32 0x0#32) [],  -- %65
      .pure .trunc64to32 [50],  -- %66
      .pure .or32 [1, 0],  -- %67
      .pure (.const32 0x0#32) [],  -- %68
      .pure .trunc64to32 [52],  -- %69
      .pure .or32 [1, 0],  -- %70
      .pure (.const32 0x0#32) [],  -- %71
      .pure .trunc64to32 [54],  -- %72
      .pure .or32 [1, 0],  -- %73
      .pure (.allocaAddr 0 136) [],  -- %74
      .pure (.const64 0xfffffffffffffff0#64) [],  -- %75
      .pure .add64 [1, 0],  -- %76
      .pure .trunc64to32 [58],  -- %77
      .store .W32 1 0,  -- effect
      .pure .zext32to64 [39],  -- %78
      .pure .zext32to64 [5],  -- %79
      .pure .zext32to64 [9],  -- %80
      .pure .zext32to64 [13],  -- %81
      .pure .zext32to64 [17],  -- %82
      .pure .zext32to64 [21],  -- %83
      .pure .zext32to64 [48],  -- %84
      .pure .zext32to64 [28],  -- %85
      .pure .zext32to64 [34],  -- %86
      .pure .zext32to64 [42]  -- %87
    ],
    term := .jump 199 [9, 68, 84, 67, 66, 8, 7, 6, 5, 4, 29, 3, 2, 34, 1, 39, 41, 0, 65, 64] }

theorem decompress_blk187_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_187 decompress_blk_187 = true := by
  decide +kernel

theorem decompress_blk187_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 187 decompress_blk_187 == some decompress_ir_187) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_188 : List (BitVec 8) :=
  [0xe9#8, 0x03#8, 0x03#8, 0x2a#8, 0xf2#8, 0x4b#8, 0x00#8, 0xb9#8, 0xf2#8, 0x03#8, 0x19#8, 0xaa#8, 0xf9#8, 0x03#8, 0x02#8, 0xaa#8, 0xe2#8, 0x03#8, 0x15#8, 0x2a#8, 0xf5#8, 0x03#8, 0x09#8, 0x2a#8, 0x09#8, 0x00#8, 0x40#8, 0xf9#8, 0xe3#8, 0x03#8, 0x1e#8, 0x2a#8, 0xfe#8, 0x03#8, 0x18#8, 0x2a#8, 0xf8#8, 0x03#8, 0x10#8, 0x2a#8, 0xf0#8, 0x03#8, 0x11#8, 0x2a#8, 0xf1#8, 0x03#8, 0x1a#8, 0x2a#8, 0x2a#8, 0x09#8, 0x40#8, 0xb9#8, 0xfa#8, 0x03#8, 0x07#8, 0x2a#8, 0xe7#8, 0x03#8, 0x0b#8, 0x2a#8, 0x4a#8, 0x05#8, 0x00#8, 0x51#8, 0x04#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_188 : FnMachBlock :=
  { startOff := 4656,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 9#5) (.xzr) (.gpr 3#5) .LSL 0 },
      { inst := .str .W32 (.gpr 18#5) (.Offset (.sp) 0x48#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 18#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 25#5) (.xzr) (.gpr 2#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 2#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 21#5) (.xzr) (.gpr 9#5) .LSL 0 },
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 3#5) (.xzr) (.gpr 30#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 30#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 24#5) (.xzr) (.gpr 16#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 16#5) (.xzr) (.gpr 17#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 17#5) (.xzr) (.gpr 26#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 9#5) 0x8#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 26#5) (.xzr) (.gpr 7#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 7#5) (.xzr) (.gpr 11#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .b 0x10#64 } }

-- Block 188 (%0=x3, %1=x18, %2=x25, %3=x2, %4=x21, %5=x0, %6=x30, %7=x24, %8=x16, %9=x17, %10=x26, %11=x7, %12=x11, %13=x8, %14=x22, %15=x6, %16=x20, %17=x15, %18=x19, %19=x28, %20=x5, %21=x23, %22=x27, %23=x14, %24=x4, %25=x1)
@[expose] def decompress_ir_188 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %26
      .pure .trunc64to32 [26],  -- %27
      .pure .or32 [1, 0],  -- %28
      .pure (.allocaAddr 0 48) [],  -- %29
      .pure .trunc64to32 [28],  -- %30
      .store .W32 1 0,  -- effect
      .pure (.const64 0x0#64) [],  -- %31
      .pure .or64 [0, 29],  -- %32
      .pure (.const64 0x0#64) [],  -- %33
      .pure .or64 [0, 30],  -- %34
      .pure (.const32 0x0#32) [],  -- %35
      .pure .trunc64to32 [31],  -- %36
      .pure .or32 [1, 0],  -- %37
      .pure (.const32 0x0#32) [],  -- %38
      .pure .or32 [0, 10],  -- %39
      .load .X64 false true 34,  -- %40
      .pure (.const32 0x0#32) [],  -- %41
      .pure .trunc64to32 [35],  -- %42
      .pure .or32 [1, 0],  -- %43
      .pure (.const32 0x0#32) [],  -- %44
      .pure .trunc64to32 [37],  -- %45
      .pure .or32 [1, 0],  -- %46
      .pure (.const32 0x0#32) [],  -- %47
      .pure .trunc64to32 [39],  -- %48
      .pure .or32 [1, 0],  -- %49
      .pure (.const32 0x0#32) [],  -- %50
      .pure .trunc64to32 [41],  -- %51
      .pure .or32 [1, 0],  -- %52
      .pure (.const32 0x0#32) [],  -- %53
      .pure .trunc64to32 [43],  -- %54
      .pure .or32 [1, 0],  -- %55
      .pure (.const64 0x8#64) [],  -- %56
      .pure .add64 [16, 0],  -- %57
      .load .W32 false false 0,  -- %58
      .pure (.const32 0x0#32) [],  -- %59
      .pure .trunc64to32 [48],  -- %60
      .pure .or32 [1, 0],  -- %61
      .pure (.const32 0x0#32) [],  -- %62
      .pure .trunc64to32 [50],  -- %63
      .pure .or32 [1, 0],  -- %64
      .pure (.const32 0x1#32) [],  -- %65
      .pure .sub32 [7, 0],  -- %66
      .pure .zext32to64 [0],  -- %67
      .pure .zext32to64 [28],  -- %68
      .pure .zext32to64 [31],  -- %69
      .pure .zext32to64 [5],  -- %70
      .pure .zext32to64 [9],  -- %71
      .pure .zext32to64 [16],  -- %72
      .pure .zext32to64 [20],  -- %73
      .pure .zext32to64 [24],  -- %74
      .pure .zext32to64 [28],  -- %75
      .pure .zext32to64 [32]  -- %76
    ],
    term := .jump 190 [9, 8, 7, 42, 44, 6, 5, 4, 3, 2, 1, 0, 36, 71, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51] }

theorem decompress_blk188_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_188 decompress_blk_188 = true := by
  decide +kernel

theorem decompress_blk188_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 188 decompress_blk_188 == some decompress_ir_188) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_189 : List (BitVec 8) :=
  [0x08#8, 0x21#8, 0x00#8, 0x31#8, 0x4a#8, 0x05#8, 0x00#8, 0x51#8, 0x45#8, 0x05#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_189 : FnMachBlock :=
  { startOff := 4724,
    insts := [
      { inst := .addSubImm .W32 .ADDS (.gpr 8#5) (.gpr 8#5) 8#12 false },
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .bCond .PL 0xa8#64 } }

-- Block 189 (%0=x8, %1=x10, %2=x15, %3=x20, %4=x30, %5=x19, %6=x6, %7=x3, %8=x4, %9=x5, %10=x23, %11=x18, %12=x26, %13=x28, %14=x7, %15=x25, %16=x24, %17=x27, %18=x2, %19=x16, %20=x17, %21=x21, %22=x11, %23=x0, %24=x9, %25=x22, %26=x14, %27=x1)
@[expose] def decompress_ir_189 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [27],  -- %28
      .pure (.const32 0x8#32) [],  -- %29
      .pure .add32 [1, 0],  -- %30
      .pure .addFlags32 [2, 1],  -- %31
      .pure .trunc64to32 [30],  -- %32
      .pure (.const32 0x1#32) [],  -- %33
      .pure .sub32 [1, 0],  -- %34
      .pure .zext32to64 [4],  -- %35
      .pure .zext32to64 [1],  -- %36
      .pure .zext32to64 [6]  -- %37
    ],
    term := .condBr (.flags .PL 6) 198 [35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 2, 14, 12] 190 [1, 16, 19, 22, 26, 23, 25, 17, 18, 21, 33, 30, 13, 14, 0, 12, 31, 34, 35, 32, 24, 28, 27, 20, 11, 29, 10] }

theorem decompress_blk189_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_189 decompress_blk_189 = true := by
  decide +kernel

theorem decompress_blk189_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 189 decompress_blk_189 == some decompress_ir_189) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_190 : List (BitVec 8) :=
  [0x5f#8, 0x05#8, 0x00#8, 0x31#8, 0x00#8, 0x43#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_190 : FnMachBlock :=
  { startOff := 4736,
    insts := [
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0x860#64 } }

-- Block 190 (%0=x10, %1=x21, %2=x2, %3=x25, %4=x18, %5=x7, %6=x26, %7=x17, %8=x16, %9=x24, %10=x30, %11=x3, %12=x9, %13=x0, %14=x8, %15=x22, %16=x6, %17=x20, %18=x15, %19=x19, %20=x28, %21=x5, %22=x23, %23=x27, %24=x14, %25=x4, %26=x1)
@[expose] def decompress_ir_190 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [26],  -- %27
      .pure (.const32 0x1#32) [],  -- %28
      .pure .add32 [1, 0],  -- %29
      .pure .addFlags32 [2, 1]  -- %30
    ],
    term := .condBr (.flags .EQ 0) 274 [29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] 191 [18, 17, 16, 30, 12, 13, 20, 11, 14, 19, 5, 9, 8, 26, 24, 10, 25, 27, 21, 7, 28, 22, 23, 29, 15, 6, 4] }

theorem decompress_blk190_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_190 decompress_blk_190 = true := by
  decide +kernel

theorem decompress_blk190_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 190 decompress_blk_190 == some decompress_ir_190) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_191 : List (BitVec 8) :=
  [0x2c#8, 0x01#8, 0x40#8, 0xf9#8, 0x0b#8, 0x20#8, 0x40#8, 0xb9#8, 0x8d#8, 0x15#8, 0x40#8, 0x38#8, 0x2c#8, 0x01#8, 0x00#8, 0xf9#8, 0x0c#8, 0x41#8, 0x00#8, 0x11#8, 0xab#8, 0x21#8, 0x0b#8, 0x2a#8, 0x2d#8, 0x0d#8, 0x40#8, 0xb9#8, 0x0b#8, 0x30#8, 0x04#8, 0x29#8, 0xac#8, 0x05#8, 0x00#8, 0x31#8, 0x2a#8, 0x31#8, 0x01#8, 0x29#8, 0x23#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_191 : FnMachBlock :=
  { startOff := 4744,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 12#5) (.Offset (.gpr 9#5) 0x0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.gpr 0#5) 0x20#64) },
      { inst := .ldr .W32 .B8 false (.gpr 13#5) (.PostIndex (.gpr 12#5) 0x1#64) },
      { inst := .str .X64 (.gpr 12#5) (.Offset (.gpr 9#5) 0x0#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 12#5) (.gpr 8#5) 16#12 false },
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.gpr 13#5) (.gpr 11#5) .LSL 8 },
      { inst := .ldr .W32 .W32 false (.gpr 13#5) (.Offset (.gpr 9#5) 0xc#64) },
      { inst := .stp .W32 (.gpr 11#5) (.gpr 12#5) (.Offset (.gpr 0#5) 0x20#64) },
      { inst := .addSubImm .W32 .ADDS (.gpr 12#5) (.gpr 13#5) 1#12 false },
      { inst := .stp .W32 (.gpr 10#5) (.gpr 12#5) (.Offset (.gpr 9#5) 0x8#64) }
    ],
    term := some { inst := .bCond .CC 0xffffffffffffffc4#64 } }

-- Block 191 (%0=x9, %1=x0, %2=x8, %3=x10, %4=x15, %5=x20, %6=x30, %7=x19, %8=x6, %9=x3, %10=x4, %11=x5, %12=x23, %13=x18, %14=x26, %15=x28, %16=x7, %17=x25, %18=x24, %19=x27, %20=x2, %21=x16, %22=x17, %23=x21, %24=x22, %25=x14, %26=x1)
@[expose] def decompress_ir_191 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .X64 false true 26,  -- %27
      .pure (.const64 0x20#64) [],  -- %28
      .pure .add64 [27, 0],  -- %29
      .load .W32 false false 0,  -- %30
      .pure (.const64 0x1#64) [],  -- %31
      .pure .add64 [4, 0],  -- %32
      .load .B8 false false 5,  -- %33
      .store .X64 33 1,  -- effect
      .pure .trunc64to32 [31],  -- %34
      .pure (.const32 0x10#32) [],  -- %35
      .pure .add32 [1, 0],  -- %36
      .pure (.shl32Imm 8) [6],  -- %37
      .pure .or32 [4, 0],  -- %38
      .pure (.const64 0xc#64) [],  -- %39
      .pure .add64 [39, 0],  -- %40
      .load .W32 false false 0,  -- %41
      .pure .zext32to64 [3],  -- %42
      .pure .zext32to64 [6],  -- %43
      .pure (.shl64Imm 32) [0],  -- %44
      .pure .or64 [2, 0],  -- %45
      .pure (.const64 0x20#64) [],  -- %46
      .pure .add64 [45, 0],  -- %47
      .store .X64 0 2,  -- effect
      .pure (.const32 0x1#32) [],  -- %48
      .pure .add32 [7, 0],  -- %49
      .pure .addFlags32 [8, 1],  -- %50
      .pure .trunc64to32 [47],  -- %51
      .pure .zext32to64 [0],  -- %52
      .pure .zext32to64 [3],  -- %53
      .pure (.shl64Imm 32) [0],  -- %54
      .pure .or64 [2, 0],  -- %55
      .pure (.const64 0x8#64) [],  -- %56
      .pure .add64 [56, 0],  -- %57
      .store .X64 0 2,  -- effect
      .pure .zext32to64 [19],  -- %58
      .pure .zext32to64 [20]  -- %59
    ],
    term := .condBr (.flags .CC 9) 189 [57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 1, 58, 59, 35, 34, 33] 192 [59, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 0, 58, 35, 34, 33] }

theorem decompress_blk191_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_191 decompress_blk_191 = true := by
  decide +kernel

theorem decompress_blk191_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 191 decompress_blk_191 == some decompress_ir_191) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_192 : List (BitVec 8) :=
  [0x2c#8, 0x11#8, 0x40#8, 0xb9#8, 0x8c#8, 0x05#8, 0x00#8, 0x11#8, 0x2c#8, 0x11#8, 0x00#8, 0xb9#8, 0xed#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_192 : FnMachBlock :=
  { startOff := 4788,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 12#5) (.gpr 12#5) 1#12 false },
      { inst := .str .W32 (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) }
    ],
    term := some { inst := .b 0xffffffffffffffb4#64 } }

-- Block 192 (%0=x9, %1=x8, %2=x10, %3=x15, %4=x20, %5=x30, %6=x19, %7=x6, %8=x3, %9=x4, %10=x5, %11=x23, %12=x18, %13=x26, %14=x28, %15=x7, %16=x25, %17=x24, %18=x27, %19=x2, %20=x16, %21=x17, %22=x21, %23=x11, %24=x0, %25=x22, %26=x14, %27=x1)
@[expose] def decompress_ir_192 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x10#64) [],  -- %28
      .pure .add64 [28, 0],  -- %29
      .load .W32 false false 0,  -- %30
      .pure (.const32 0x1#32) [],  -- %31
      .pure .add32 [1, 0],  -- %32
      .pure (.const64 0x10#64) [],  -- %33
      .pure .add64 [33, 0],  -- %34
      .store .W32 0 2  -- effect
    ],
    term := .jump 189 [33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 34, 9, 8, 7] }

theorem decompress_blk192_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_192 decompress_blk_192 = true := by
  decide +kernel

theorem decompress_blk192_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 192 decompress_blk_192 == some decompress_ir_192) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_193 : List (BitVec 8) :=
  [0x09#8, 0x00#8, 0x40#8, 0xf9#8, 0x2a#8, 0x09#8, 0x40#8, 0xb9#8, 0x4a#8, 0x05#8, 0x00#8, 0x51#8, 0x04#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_193 : FnMachBlock :=
  { startOff := 4804,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 9#5) 0x8#64) },
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .b 0x10#64 } }

-- Block 193 (%0=x0, %1=x8, %2=x7, %3=x26, %4=x3, %5=x22, %6=x6, %7=x30, %8=x20, %9=x15, %10=x19, %11=x18, %12=x2, %13=x21, %14=x28, %15=x5, %16=x17, %17=x23, %18=x16, %19=x27, %20=x24, %21=x14, %22=x4, %23=x25, %24=x1)
@[expose] def decompress_ir_193 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .X64 false true 24,  -- %25
      .pure (.const64 0x8#64) [],  -- %26
      .pure .add64 [1, 0],  -- %27
      .load .W32 false false 0,  -- %28
      .pure (.const32 0x1#32) [],  -- %29
      .pure .sub32 [1, 0],  -- %30
      .pure .zext32to64 [0]  -- %31
    ],
    term := .jump 195 [0, 6, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7] }

theorem decompress_blk193_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_193 decompress_blk_193 = true := by
  decide +kernel

theorem decompress_blk193_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 193 decompress_blk_193 == some decompress_ir_193) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_194 : List (BitVec 8) :=
  [0x08#8, 0x21#8, 0x00#8, 0x31#8, 0x4a#8, 0x05#8, 0x00#8, 0x51#8, 0xc5#8, 0xf6#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_194 : FnMachBlock :=
  { startOff := 4820,
    insts := [
      { inst := .addSubImm .W32 .ADDS (.gpr 8#5) (.gpr 8#5) 8#12 false },
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .bCond .PL 0xfffffffffffffed8#64 } }

-- Block 194 (%0=x8, %1=x10, %2=x11, %3=x7, %4=x26, %5=x3, %6=x0, %7=x9, %8=x22, %9=x6, %10=x30, %11=x20, %12=x15, %13=x19, %14=x18, %15=x2, %16=x21, %17=x28, %18=x5, %19=x17, %20=x23, %21=x16, %22=x27, %23=x24, %24=x14, %25=x4, %26=x25, %27=x1)
@[expose] def decompress_ir_194 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [27],  -- %28
      .pure (.const32 0x8#32) [],  -- %29
      .pure .add32 [1, 0],  -- %30
      .pure .addFlags32 [2, 1],  -- %31
      .pure .trunc64to32 [30],  -- %32
      .pure (.const32 0x1#32) [],  -- %33
      .pure .sub32 [1, 0],  -- %34
      .pure .zext32to64 [4],  -- %35
      .pure .zext32to64 [1],  -- %36
      .pure .zext32to64 [6]  -- %37
    ],
    term := .condBr (.flags .PL 6) 185 [35, 2, 34, 33, 32, 31, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10] 195 [1, 30, 31, 0, 34, 33, 32, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10] }

theorem decompress_blk194_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_194 decompress_blk_194 = true := by
  decide +kernel

theorem decompress_blk194_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 194 decompress_blk_194 == some decompress_ir_194) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_195 : List (BitVec 8) :=
  [0x5f#8, 0x05#8, 0x00#8, 0x31#8, 0xe0#8, 0xdd#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_195 : FnMachBlock :=
  { startOff := 4832,
    insts := [
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0x1bbc#64 } }

-- Block 195 (%0=x10, %1=x9, %2=x0, %3=x8, %4=x7, %5=x26, %6=x3, %7=x22, %8=x6, %9=x30, %10=x20, %11=x15, %12=x19, %13=x18, %14=x2, %15=x21, %16=x28, %17=x5, %18=x17, %19=x23, %20=x16, %21=x27, %22=x24, %23=x14, %24=x4, %25=x25, %26=x1)
@[expose] def decompress_ir_195 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [26],  -- %27
      .pure (.const32 0x1#32) [],  -- %28
      .pure .add32 [1, 0],  -- %29
      .pure .addFlags32 [2, 1]  -- %30
    ],
    term := .condBr (.flags .EQ 0) 471 [26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] 196 [29, 28, 27, 30, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk195_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_195 decompress_blk_195 = true := by
  decide +kernel

theorem decompress_blk195_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 195 decompress_blk_195 == some decompress_ir_195) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_196 : List (BitVec 8) :=
  [0x2c#8, 0x01#8, 0x40#8, 0xf9#8, 0x0b#8, 0x20#8, 0x40#8, 0xb9#8, 0x8d#8, 0x15#8, 0x40#8, 0x38#8, 0x2c#8, 0x01#8, 0x00#8, 0xf9#8, 0x0c#8, 0x41#8, 0x00#8, 0x11#8, 0xab#8, 0x21#8, 0x0b#8, 0x2a#8, 0x2d#8, 0x0d#8, 0x40#8, 0xb9#8, 0x0b#8, 0x30#8, 0x04#8, 0x29#8, 0xac#8, 0x05#8, 0x00#8, 0x31#8, 0x2a#8, 0x31#8, 0x01#8, 0x29#8, 0x23#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_196 : FnMachBlock :=
  { startOff := 4840,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 12#5) (.Offset (.gpr 9#5) 0x0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.gpr 0#5) 0x20#64) },
      { inst := .ldr .W32 .B8 false (.gpr 13#5) (.PostIndex (.gpr 12#5) 0x1#64) },
      { inst := .str .X64 (.gpr 12#5) (.Offset (.gpr 9#5) 0x0#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 12#5) (.gpr 8#5) 16#12 false },
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.gpr 13#5) (.gpr 11#5) .LSL 8 },
      { inst := .ldr .W32 .W32 false (.gpr 13#5) (.Offset (.gpr 9#5) 0xc#64) },
      { inst := .stp .W32 (.gpr 11#5) (.gpr 12#5) (.Offset (.gpr 0#5) 0x20#64) },
      { inst := .addSubImm .W32 .ADDS (.gpr 12#5) (.gpr 13#5) 1#12 false },
      { inst := .stp .W32 (.gpr 10#5) (.gpr 12#5) (.Offset (.gpr 9#5) 0x8#64) }
    ],
    term := some { inst := .bCond .CC 0xffffffffffffffc4#64 } }

-- Block 196 (%0=x9, %1=x0, %2=x8, %3=x10, %4=x7, %5=x26, %6=x3, %7=x22, %8=x6, %9=x30, %10=x20, %11=x15, %12=x19, %13=x18, %14=x2, %15=x21, %16=x28, %17=x5, %18=x17, %19=x23, %20=x16, %21=x27, %22=x24, %23=x14, %24=x4, %25=x25, %26=x1)
@[expose] def decompress_ir_196 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .X64 false true 26,  -- %27
      .pure (.const64 0x20#64) [],  -- %28
      .pure .add64 [27, 0],  -- %29
      .load .W32 false false 0,  -- %30
      .pure (.const64 0x1#64) [],  -- %31
      .pure .add64 [4, 0],  -- %32
      .load .B8 false false 5,  -- %33
      .store .X64 33 1,  -- effect
      .pure .trunc64to32 [31],  -- %34
      .pure (.const32 0x10#32) [],  -- %35
      .pure .add32 [1, 0],  -- %36
      .pure (.shl32Imm 8) [6],  -- %37
      .pure .or32 [4, 0],  -- %38
      .pure (.const64 0xc#64) [],  -- %39
      .pure .add64 [39, 0],  -- %40
      .load .W32 false false 0,  -- %41
      .pure .zext32to64 [3],  -- %42
      .pure .zext32to64 [6],  -- %43
      .pure (.shl64Imm 32) [0],  -- %44
      .pure .or64 [2, 0],  -- %45
      .pure (.const64 0x20#64) [],  -- %46
      .pure .add64 [45, 0],  -- %47
      .store .X64 0 2,  -- effect
      .pure (.const32 0x1#32) [],  -- %48
      .pure .add32 [7, 0],  -- %49
      .pure .addFlags32 [8, 1],  -- %50
      .pure .trunc64to32 [47],  -- %51
      .pure .zext32to64 [0],  -- %52
      .pure .zext32to64 [3],  -- %53
      .pure (.shl64Imm 32) [0],  -- %54
      .pure .or64 [2, 0],  -- %55
      .pure (.const64 0x8#64) [],  -- %56
      .pure .add64 [56, 0],  -- %57
      .store .X64 0 2,  -- effect
      .pure .zext32to64 [19],  -- %58
      .pure .zext32to64 [20]  -- %59
    ],
    term := .condBr (.flags .CC 9) 194 [57, 56, 1, 55, 54, 53, 58, 59, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33] 197 [59, 57, 56, 0, 55, 54, 53, 58, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33] }

theorem decompress_blk196_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_196 decompress_blk_196 = true := by
  decide +kernel

theorem decompress_blk196_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 196 decompress_blk_196 == some decompress_ir_196) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_197 : List (BitVec 8) :=
  [0x2c#8, 0x11#8, 0x40#8, 0xb9#8, 0x8c#8, 0x05#8, 0x00#8, 0x11#8, 0x2c#8, 0x11#8, 0x00#8, 0xb9#8, 0xed#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_197 : FnMachBlock :=
  { startOff := 4884,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 12#5) (.gpr 12#5) 1#12 false },
      { inst := .str .W32 (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) }
    ],
    term := some { inst := .b 0xffffffffffffffb4#64 } }

-- Block 197 (%0=x9, %1=x8, %2=x10, %3=x11, %4=x7, %5=x26, %6=x3, %7=x0, %8=x22, %9=x6, %10=x30, %11=x20, %12=x15, %13=x19, %14=x18, %15=x2, %16=x21, %17=x28, %18=x5, %19=x17, %20=x23, %21=x16, %22=x27, %23=x24, %24=x14, %25=x4, %26=x25, %27=x1)
@[expose] def decompress_ir_197 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x10#64) [],  -- %28
      .pure .add64 [28, 0],  -- %29
      .load .W32 false false 0,  -- %30
      .pure (.const32 0x1#32) [],  -- %31
      .pure .add32 [1, 0],  -- %32
      .pure (.const64 0x10#64) [],  -- %33
      .pure .add64 [33, 0],  -- %34
      .store .W32 0 2  -- effect
    ],
    term := .jump 194 [33, 32, 31, 30, 29, 28, 27, 34, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7] }

theorem decompress_blk197_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_197 decompress_blk_197 = true := by
  decide +kernel

theorem decompress_blk197_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 197 decompress_blk_197 == some decompress_ir_197) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_198 : List (BitVec 8) :=
  [0xaf#8, 0xd3#8, 0x3a#8, 0x29#8, 0xef#8, 0x4b#8, 0x40#8, 0xb9#8, 0xe1#8, 0x03#8, 0x1e#8, 0x2a#8, 0xb3#8, 0x1b#8, 0x3c#8, 0xa9#8, 0xfe#8, 0x03#8, 0x03#8, 0x2a#8, 0xe6#8, 0x03#8, 0x04#8, 0xaa#8, 0xe4#8, 0x03#8, 0x05#8, 0xaa#8, 0xe5#8, 0x03#8, 0x17#8, 0x2a#8, 0xf7#8, 0x03#8, 0x12#8, 0xaa#8, 0xba#8, 0x03#8, 0x1f#8, 0xb8#8, 0xee#8, 0x03#8, 0x1c#8, 0x2a#8, 0xf4#8, 0x03#8, 0x07#8, 0x2a#8, 0xfc#8, 0x03#8, 0x19#8, 0xaa#8, 0xf3#8, 0x03#8, 0x18#8, 0x2a#8, 0xf9#8, 0x03#8, 0x1b#8, 0x2a#8, 0xf8#8, 0x03#8, 0x02#8, 0x2a#8, 0xfb#8, 0x03#8, 0x10#8, 0x2a#8, 0xfa#8, 0x03#8, 0x11#8, 0x2a#8, 0xe3#8, 0x03#8, 0x15#8, 0x2a#8]

@[expose] def decompress_blk_198 : FnMachBlock :=
  { startOff := 4900,
    insts := [
      { inst := .stp .W32 (.gpr 15#5) (.gpr 20#5) (.Offset (.gpr 29#5) 0xffffffffffffffd4#64) },
      { inst := .ldr .W32 .W32 false (.gpr 15#5) (.Offset (.sp) 0x48#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 1#5) (.xzr) (.gpr 30#5) .LSL 0 },
      { inst := .stp .W64 (.gpr 19#5) (.gpr 6#5) (.Offset (.gpr 29#5) 0xffffffffffffffc0#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 30#5) (.xzr) (.gpr 3#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 6#5) (.xzr) (.gpr 4#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 4#5) (.xzr) (.gpr 5#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 5#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 23#5) (.xzr) (.gpr 18#5) .LSL 0 },
      { inst := .str .W32 (.gpr 26#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff0#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 14#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 20#5) (.xzr) (.gpr 7#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 28#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 19#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 25#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 24#5) (.xzr) (.gpr 2#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 27#5) (.xzr) (.gpr 16#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 26#5) (.xzr) (.gpr 17#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 3#5) (.xzr) (.gpr 21#5) .LSL 0 }
    ],
    term := none }

-- Block 198 (%0=x15, %1=x20, %2=x30, %3=x19, %4=x6, %5=x3, %6=x4, %7=x5, %8=x23, %9=x18, %10=x26, %11=x28, %12=x7, %13=x25, %14=x24, %15=x27, %16=x2, %17=x16, %18=x17, %19=x21, %20=x11, %21=x8, %22=x0, %23=x22)
@[expose] def decompress_ir_198 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [23],  -- %24
      .pure .zext32to64 [0],  -- %25
      .pure .trunc64to32 [24],  -- %26
      .pure .zext32to64 [0],  -- %27
      .pure (.shl64Imm 32) [0],  -- %28
      .pure .or64 [3, 0],  -- %29
      .pure (.allocaAddr 0 136) [],  -- %30
      .pure (.const64 0xffffffffffffffd4#64) [],  -- %31
      .pure .add64 [1, 0],  -- %32
      .store .X64 0 3,  -- effect
      .pure (.allocaAddr 0 48) [],  -- %33
      .load .W32 false false 0,  -- %34
      .pure (.const32 0x0#32) [],  -- %35
      .pure .trunc64to32 [33],  -- %36
      .pure .or32 [1, 0],  -- %37
      .pure (.allocaAddr 0 136) [],  -- %38
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %39
      .pure .add64 [1, 0],  -- %40
      .storePair64 0 37 36,  -- effect
      .pure (.const32 0x0#32) [],  -- %41
      .pure .trunc64to32 [36],  -- %42
      .pure .or32 [1, 0],  -- %43
      .pure (.const64 0x0#64) [],  -- %44
      .pure .or64 [0, 38],  -- %45
      .pure (.const64 0x0#64) [],  -- %46
      .pure .or64 [0, 39],  -- %47
      .pure (.const32 0x0#32) [],  -- %48
      .pure .trunc64to32 [40],  -- %49
      .pure .or32 [1, 0],  -- %50
      .pure (.const64 0x0#64) [],  -- %51
      .pure .or64 [0, 42],  -- %52
      .pure (.allocaAddr 0 136) [],  -- %53
      .pure (.const64 0xfffffffffffffff0#64) [],  -- %54
      .pure .add64 [1, 0],  -- %55
      .pure .trunc64to32 [45],  -- %56
      .store .W32 1 0,  -- effect
      .pure (.const32 0x0#32) [],  -- %57
      .pure .trunc64to32 [46],  -- %58
      .pure .or32 [1, 0],  -- %59
      .pure (.const32 0x0#32) [],  -- %60
      .pure .trunc64to32 [48],  -- %61
      .pure .or32 [1, 0],  -- %62
      .pure (.const64 0x0#64) [],  -- %63
      .pure .or64 [0, 50],  -- %64
      .pure (.const32 0x0#32) [],  -- %65
      .pure .trunc64to32 [51],  -- %66
      .pure .or32 [1, 0],  -- %67
      .pure (.const32 0x0#32) [],  -- %68
      .pure .trunc64to32 [53],  -- %69
      .pure .or32 [1, 0],  -- %70
      .pure (.const32 0x0#32) [],  -- %71
      .pure .trunc64to32 [55],  -- %72
      .pure .or32 [1, 0],  -- %73
      .pure (.const32 0x0#32) [],  -- %74
      .pure .trunc64to32 [57],  -- %75
      .pure .or32 [1, 0],  -- %76
      .pure (.const32 0x0#32) [],  -- %77
      .pure .trunc64to32 [59],  -- %78
      .pure .or32 [1, 0],  -- %79
      .pure (.const32 0x0#32) [],  -- %80
      .pure .trunc64to32 [61],  -- %81
      .pure .or32 [1, 0],  -- %82
      .pure .zext32to64 [0],  -- %83
      .pure .zext32to64 [4],  -- %84
      .pure .zext32to64 [8],  -- %85
      .pure .zext32to64 [12],  -- %86
      .pure .zext32to64 [52],  -- %87
      .pure .zext32to64 [17],  -- %88
      .pure .zext32to64 [21],  -- %89
      .pure .zext32to64 [27],  -- %90
      .pure .zext32to64 [31],  -- %91
      .pure .zext32to64 [41],  -- %92
      .pure .zext32to64 [55],  -- %93
      .pure .zext32to64 [50]  -- %94
    ],
    term := .jump 199 [74, 73, 72, 11, 10, 9, 8, 7, 6, 5, 30, 4, 3, 42, 2, 47, 49, 1, 71, 0] }

theorem decompress_blk198_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_198 decompress_blk_198 = true := by
  decide +kernel

theorem decompress_blk198_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 198 decompress_blk_198 == some decompress_ir_198) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_199 : List (BitVec 8) :=
  [0x69#8, 0x25#8, 0xc8#8, 0x1a#8, 0x08#8, 0x24#8, 0x00#8, 0xb9#8, 0x29#8, 0x1d#8, 0x00#8, 0x12#8, 0x3f#8, 0x15#8, 0x01#8, 0x71#8, 0x81#8, 0xbf#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_199 : FnMachBlock :=
  { startOff := 4976,
    insts := [
      { inst := .dataProc2 .W32 .LSRV (.gpr 9#5) (.gpr 11#5) (.gpr 8#5) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) },
      { inst := .logicalImm .W32 .AND (.gpr 9#5) (.gpr 9#5) 0xff000000ff#64 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 9#5) 69#12 false }
    ],
    term := some { inst := .bCond .NE 0x17f0#64 } }

-- Block 199 (%0=x11, %1=x8, %2=x0, %3=x3, %4=x26, %5=x27, %6=x24, %7=x15, %8=x25, %9=x19, %10=x28, %11=x20, %12=x14, %13=x23, %14=x5, %15=x4, %16=x6, %17=x1, %18=x22, %19=x30)
@[expose] def decompress_ir_199 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [19],  -- %20
      .pure .trunc64to32 [19],  -- %21
      .pure .lsr32 [1, 0],  -- %22
      .pure (.const64 0x24#64) [],  -- %23
      .pure .add64 [21, 0],  -- %24
      .pure .trunc64to32 [23],  -- %25
      .store .W32 1 0,  -- effect
      .pure (.const32 0xff#32) [],  -- %26
      .pure .and32 [4, 0],  -- %27
      .pure (.const32 0x45#32) [],  -- %28
      .pure .sub32 [1, 0],  -- %29
      .pure .subFlags32 [2, 1]  -- %30
    ],
    term := .condBr (.flags .NE 0) 445 [25, 24, 23, 22, 20, 19, 18, 21, 17, 16, 15, 14, 13, 12, 11, 27, 26] 200 [27, 26, 29, 28, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11] }

theorem decompress_blk199_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_199 decompress_blk_199 = true := by
  decide +kernel

theorem decompress_blk199_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 199 decompress_blk_199 == some decompress_ir_199) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_200 : List (BitVec 8) :=
  [0xa3#8, 0x83#8, 0x1b#8, 0xb8#8, 0xe3#8, 0x03#8, 0x1a#8, 0x2a#8, 0x89#8, 0x05#8, 0x80#8, 0x52#8, 0x08#8, 0x21#8, 0x00#8, 0x71#8, 0x09#8, 0x08#8, 0x00#8, 0xb9#8, 0x4b#8, 0x1c#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_200 : FnMachBlock :=
  { startOff := 4996,
    insts := [
      { inst := .str .W32 (.gpr 3#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffb8#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 3#5) (.xzr) (.gpr 26#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x2c#16 0 },
      { inst := .addSubImm .W32 .SUBS (.gpr 8#5) (.gpr 8#5) 8#12 false },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 0#5) 0x8#64) }
    ],
    term := some { inst := .bCond .LT 0x388#64 } }

-- Block 200 (%0=x3, %1=x26, %2=x8, %3=x0, %4=x27, %5=x24, %6=x15, %7=x25, %8=x19, %9=x28, %10=x20, %11=x14, %12=x23, %13=x5, %14=x4, %15=x6, %16=x1, %17=x22, %18=x30)
@[expose] def decompress_ir_200 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 136) [],  -- %19
      .pure (.const64 0xffffffffffffffb8#64) [],  -- %20
      .pure .add64 [1, 0],  -- %21
      .pure .trunc64to32 [21],  -- %22
      .store .W32 1 0,  -- effect
      .pure (.const32 0x0#32) [],  -- %23
      .pure .trunc64to32 [22],  -- %24
      .pure .or32 [1, 0],  -- %25
      .pure (.const32 0x2c#32) [],  -- %26
      .pure .trunc64to32 [24],  -- %27
      .pure (.const32 0x8#32) [],  -- %28
      .pure .sub32 [1, 0],  -- %29
      .pure .subFlags32 [2, 1],  -- %30
      .pure (.const64 0x8#64) [],  -- %31
      .pure .add64 [28, 0],  -- %32
      .store .W32 0 6,  -- effect
      .pure .zext32to64 [3],  -- %33
      .pure .zext32to64 [8],  -- %34
      .pure .zext32to64 [5],  -- %35
      .pure .zext32to64 [10]  -- %36
    ],
    term := .condBr (.flags .LT 6) 244 [33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 3, 2, 19, 18] 201 [32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 33, 1, 0, 19, 18] }

theorem decompress_blk200_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_200 decompress_blk_200 = true := by
  decide +kernel

theorem decompress_blk200_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 200 decompress_blk_200 == some decompress_ir_200) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_201 : List (BitVec 8) :=
  [0xf1#8, 0x03#8, 0x1b#8, 0x2a#8, 0xf5#8, 0x03#8, 0x18#8, 0x2a#8, 0xf2#8, 0x03#8, 0x0f#8, 0x2a#8, 0xfb#8, 0x03#8, 0x19#8, 0x2a#8, 0xf0#8, 0x03#8, 0x13#8, 0x2a#8, 0xe2#8, 0x03#8, 0x1c#8, 0xaa#8, 0xe7#8, 0x03#8, 0x14#8, 0x2a#8, 0xfc#8, 0x03#8, 0x0e#8, 0x2a#8, 0xf9#8, 0x03#8, 0x17#8, 0xaa#8, 0xaf#8, 0xd3#8, 0x7a#8, 0x29#8, 0xf7#8, 0x03#8, 0x05#8, 0x2a#8, 0xe5#8, 0x03#8, 0x04#8, 0xaa#8, 0xe4#8, 0x03#8, 0x06#8, 0xaa#8, 0xb3#8, 0x1b#8, 0x7c#8, 0xa9#8, 0xf8#8, 0x03#8, 0x01#8, 0x2a#8, 0xae#8, 0x07#8, 0x7e#8, 0xa9#8, 0x0b#8, 0x20#8, 0x40#8, 0xb9#8, 0xba#8, 0x03#8, 0x5f#8, 0xb8#8]

@[expose] def decompress_blk_201 : FnMachBlock :=
  { startOff := 5020,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 17#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 21#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 18#5) (.xzr) (.gpr 15#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 27#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 16#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 7#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 28#5) (.xzr) (.gpr 14#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 25#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .ldp .W32 false (.gpr 15#5) (.gpr 20#5) (.Offset (.gpr 29#5) 0xffffffffffffffd4#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 23#5) (.xzr) (.gpr 5#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 5#5) (.xzr) (.gpr 4#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 4#5) (.xzr) (.gpr 6#5) .LSL 0 },
      { inst := .ldp .W64 false (.gpr 19#5) (.gpr 6#5) (.Offset (.gpr 29#5) 0xffffffffffffffc0#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 24#5) (.xzr) (.gpr 1#5) .LSL 0 },
      { inst := .ldp .W64 false (.gpr 14#5) (.gpr 1#5) (.Offset (.gpr 29#5) 0xffffffffffffffe0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.gpr 0#5) 0x20#64) },
      { inst := .ldr .W32 .W32 false (.gpr 26#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff0#64) }
    ],
    term := none }

-- Block 201 (%0=x27, %1=x24, %2=x15, %3=x25, %4=x19, %5=x28, %6=x20, %7=x14, %8=x23, %9=x5, %10=x4, %11=x6, %12=x1, %13=x0, %14=x8, %15=x3, %16=x22, %17=x30)
@[expose] def decompress_ir_201 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %18
      .pure .trunc64to32 [18],  -- %19
      .pure .or32 [1, 0],  -- %20
      .pure (.const32 0x0#32) [],  -- %21
      .pure .trunc64to32 [20],  -- %22
      .pure .or32 [1, 0],  -- %23
      .pure (.const32 0x0#32) [],  -- %24
      .pure .trunc64to32 [22],  -- %25
      .pure .or32 [1, 0],  -- %26
      .pure (.const32 0x0#32) [],  -- %27
      .pure .trunc64to32 [24],  -- %28
      .pure .or32 [1, 0],  -- %29
      .pure (.const32 0x0#32) [],  -- %30
      .pure .trunc64to32 [26],  -- %31
      .pure .or32 [1, 0],  -- %32
      .pure (.const64 0x0#64) [],  -- %33
      .pure .or64 [0, 28],  -- %34
      .pure (.const32 0x0#32) [],  -- %35
      .pure .trunc64to32 [29],  -- %36
      .pure .or32 [1, 0],  -- %37
      .pure (.const32 0x0#32) [],  -- %38
      .pure .trunc64to32 [31],  -- %39
      .pure .or32 [1, 0],  -- %40
      .pure (.const64 0x0#64) [],  -- %41
      .pure .or64 [0, 33],  -- %42
      .pure (.allocaAddr 0 136) [],  -- %43
      .pure (.const64 0xffffffffffffffd4#64) [],  -- %44
      .pure .add64 [1, 0],  -- %45
      .load .X64 false true 0,  -- %46
      .pure .trunc64to32 [0],  -- %47
      .pure (.lsr64Imm 32) [1],  -- %48
      .pure .trunc64to32 [0],  -- %49
      .pure (.const32 0x0#32) [],  -- %50
      .pure .trunc64to32 [41],  -- %51
      .pure .or32 [1, 0],  -- %52
      .pure (.const64 0x0#64) [],  -- %53
      .pure .or64 [0, 43],  -- %54
      .pure (.const64 0x0#64) [],  -- %55
      .pure .or64 [0, 44],  -- %56
      .pure (.allocaAddr 0 136) [],  -- %57
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %58
      .pure .add64 [1, 0],  -- %59
      .loadPair64 0,  -- %60..%61
      .pure (.const32 0x0#32) [],  -- %62
      .pure .trunc64to32 [50],  -- %63
      .pure .or32 [1, 0],  -- %64
      .pure (.allocaAddr 0 136) [],  -- %65
      .pure (.const64 0xffffffffffffffe0#64) [],  -- %66
      .pure .add64 [1, 0],  -- %67
      .loadPair64 0,  -- %68..%69
      .pure (.const64 0x20#64) [],  -- %70
      .pure .add64 [57, 0],  -- %71
      .load .W32 false false 0,  -- %72
      .pure (.allocaAddr 0 136) [],  -- %73
      .pure (.const64 0xfffffffffffffff0#64) [],  -- %74
      .pure .add64 [1, 0],  -- %75
      .load .W32 false false 0,  -- %76
      .pure .zext32to64 [4],  -- %77
      .pure .zext32to64 [40],  -- %78
      .pure .zext32to64 [2],  -- %79
      .pure .zext32to64 [30],  -- %80
      .pure .zext32to64 [33],  -- %81
      .pure .zext32to64 [55],  -- %82
      .pure .zext32to64 [59],  -- %83
      .pure .zext32to64 [43],  -- %84
      .pure .zext32to64 [64],  -- %85
      .pure .zext32to64 [33],  -- %86
      .pure .zext32to64 [54],  -- %87
      .pure .zext32to64 [58],  -- %88
      .pure .zext32to64 [24]  -- %89
    ],
    term := .jump 202 [12, 75, 11, 76, 10, 74, 73, 28, 72, 9, 8, 29, 7, 55, 6, 5, 35, 4, 3, 2, 1, 0, 21, 33, 47, 20] }

theorem decompress_blk201_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_201 decompress_blk_201 = true := by
  decide +kernel

theorem decompress_blk201_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 201 decompress_blk_201 == some decompress_ir_201) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_202 : List (BitVec 8) :=
  [0x69#8, 0x25#8, 0xc8#8, 0x1a#8, 0xeb#8, 0x03#8, 0x07#8, 0x2a#8, 0x08#8, 0x24#8, 0x00#8, 0xb9#8, 0x29#8, 0x1d#8, 0x00#8, 0x12#8, 0x3f#8, 0xe1#8, 0x00#8, 0x71#8, 0x61#8, 0x0c#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_202 : FnMachBlock :=
  { startOff := 5092,
    insts := [
      { inst := .dataProc2 .W32 .LSRV (.gpr 9#5) (.gpr 11#5) (.gpr 8#5) },
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.xzr) (.gpr 7#5) .LSL 0 },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) },
      { inst := .logicalImm .W32 .AND (.gpr 9#5) (.gpr 9#5) 0xff000000ff#64 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 9#5) 56#12 false }
    ],
    term := some { inst := .bCond .NE 0x18c#64 } }

-- Block 202 (%0=x11, %1=x8, %2=x7, %3=x0, %4=x26, %5=x3, %6=x22, %7=x6, %8=x30, %9=x20, %10=x15, %11=x19, %12=x18, %13=x2, %14=x21, %15=x28, %16=x5, %17=x17, %18=x23, %19=x16, %20=x27, %21=x24, %22=x14, %23=x4, %24=x25, %25=x1)
@[expose] def decompress_ir_202 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [25],  -- %26
      .pure .trunc64to32 [25],  -- %27
      .pure .lsr32 [1, 0],  -- %28
      .pure (.const32 0x0#32) [],  -- %29
      .pure .trunc64to32 [27],  -- %30
      .pure .or32 [1, 0],  -- %31
      .pure (.const64 0x24#64) [],  -- %32
      .pure .add64 [29, 0],  -- %33
      .pure .trunc64to32 [32],  -- %34
      .store .W32 1 0,  -- effect
      .pure (.const32 0xff#32) [],  -- %35
      .pure .and32 [7, 0],  -- %36
      .pure (.const32 0x38#32) [],  -- %37
      .pure .sub32 [1, 0],  -- %38
      .pure .subFlags32 [2, 1],  -- %39
      .pure .zext32to64 [8],  -- %40
      .pure .zext32to64 [9]  -- %41
    ],
    term := .condBr (.flags .NE 2) 223 [37, 36, 35, 34, 33, 32, 1, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16] 203 [0, 40, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16] }

theorem decompress_blk202_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_202 decompress_blk_202 = true := by
  decide +kernel

theorem decompress_blk202_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 202 decompress_blk_202 == some decompress_ir_202) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_203 : List (BitVec 8) :=
  [0xe7#8, 0x03#8, 0x0b#8, 0x2a#8, 0xa9#8, 0x05#8, 0x80#8, 0x52#8, 0x08#8, 0x21#8, 0x00#8, 0x71#8, 0x09#8, 0x08#8, 0x00#8, 0xb9#8, 0xab#8, 0x15#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_203 : FnMachBlock :=
  { startOff := 5116,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 7#5) (.xzr) (.gpr 11#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x2d#16 0 },
      { inst := .addSubImm .W32 .SUBS (.gpr 8#5) (.gpr 8#5) 8#12 false },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 0#5) 0x8#64) }
    ],
    term := some { inst := .bCond .LT 0x2b4#64 } }

-- Block 203 (%0=x11, %1=x8, %2=x0, %3=x26, %4=x3, %5=x22, %6=x6, %7=x30, %8=x20, %9=x15, %10=x19, %11=x18, %12=x2, %13=x21, %14=x28, %15=x5, %16=x17, %17=x23, %18=x16, %19=x27, %20=x24, %21=x14, %22=x4, %23=x25, %24=x1)
@[expose] def decompress_ir_203 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %25
      .pure .trunc64to32 [25],  -- %26
      .pure .or32 [1, 0],  -- %27
      .pure (.const32 0x2d#32) [],  -- %28
      .pure .trunc64to32 [27],  -- %29
      .pure (.const32 0x8#32) [],  -- %30
      .pure .sub32 [1, 0],  -- %31
      .pure .subFlags32 [2, 1],  -- %32
      .pure (.const64 0x8#64) [],  -- %33
      .pure .add64 [31, 0],  -- %34
      .store .W32 0 6,  -- effect
      .pure .zext32to64 [3],  -- %35
      .pure .zext32to64 [8],  -- %36
      .pure .zext32to64 [5],  -- %37
      .pure .zext32to64 [10]  -- %38
    ],
    term := .condBr (.flags .LT 6) 239 [36, 3, 2, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14] 204 [36, 1, 0, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14] }

theorem decompress_blk203_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_203 decompress_blk_203 = true := by
  decide +kernel

theorem decompress_blk203_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 203 decompress_blk_203 == some decompress_ir_203) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_204 : List (BitVec 8) :=
  [0x0b#8, 0x20#8, 0x40#8, 0xb9#8]

@[expose] def decompress_blk_204 : FnMachBlock :=
  { startOff := 5136,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.gpr 0#5) 0x20#64) }
    ],
    term := none }

-- Block 204 (%0=x0, %1=x8, %2=x7, %3=x26, %4=x3, %5=x22, %6=x6, %7=x30, %8=x20, %9=x15, %10=x19, %11=x18, %12=x2, %13=x21, %14=x28, %15=x5, %16=x17, %17=x23, %18=x16, %19=x27, %20=x24, %21=x14, %22=x4, %23=x25, %24=x1)
@[expose] def decompress_ir_204 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x20#64) [],  -- %25
      .pure .add64 [25, 0],  -- %26
      .load .W32 false false 0,  -- %27
      .pure .zext32to64 [0]  -- %28
    ],
    term := .jump 205 [0, 27, 26, 28, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk204_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_204 decompress_blk_204 = true := by
  decide +kernel

theorem decompress_blk204_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 204 decompress_blk_204 == some decompress_ir_204) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_205 : List (BitVec 8) :=
  [0x69#8, 0x25#8, 0xc8#8, 0x1a#8, 0xeb#8, 0x03#8, 0x07#8, 0x2a#8, 0x08#8, 0x24#8, 0x00#8, 0xb9#8, 0x29#8, 0x1d#8, 0x00#8, 0x12#8, 0x3f#8, 0x41#8, 0x01#8, 0x71#8, 0xe1#8, 0x0a#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_205 : FnMachBlock :=
  { startOff := 5140,
    insts := [
      { inst := .dataProc2 .W32 .LSRV (.gpr 9#5) (.gpr 11#5) (.gpr 8#5) },
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.xzr) (.gpr 7#5) .LSL 0 },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) },
      { inst := .logicalImm .W32 .AND (.gpr 9#5) (.gpr 9#5) 0xff000000ff#64 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 9#5) 80#12 false }
    ],
    term := some { inst := .bCond .NE 0x15c#64 } }

-- Block 205 (%0=x11, %1=x8, %2=x7, %3=x0, %4=x26, %5=x3, %6=x22, %7=x6, %8=x30, %9=x20, %10=x15, %11=x19, %12=x18, %13=x2, %14=x21, %15=x28, %16=x5, %17=x17, %18=x23, %19=x16, %20=x27, %21=x24, %22=x14, %23=x4, %24=x25, %25=x1)
@[expose] def decompress_ir_205 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [25],  -- %26
      .pure .trunc64to32 [25],  -- %27
      .pure .lsr32 [1, 0],  -- %28
      .pure (.const32 0x0#32) [],  -- %29
      .pure .trunc64to32 [27],  -- %30
      .pure .or32 [1, 0],  -- %31
      .pure (.const64 0x24#64) [],  -- %32
      .pure .add64 [29, 0],  -- %33
      .pure .trunc64to32 [32],  -- %34
      .store .W32 1 0,  -- effect
      .pure (.const32 0xff#32) [],  -- %35
      .pure .and32 [7, 0],  -- %36
      .pure (.const32 0x50#32) [],  -- %37
      .pure .sub32 [1, 0],  -- %38
      .pure .subFlags32 [2, 1],  -- %39
      .pure .zext32to64 [8],  -- %40
      .pure .zext32to64 [9]  -- %41
    ],
    term := .condBr (.flags .NE 2) 223 [37, 36, 35, 34, 33, 32, 1, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16] 206 [0, 40, 38, 37, 36, 30, 34, 20, 18, 31, 32, 25, 23, 17, 26, 28, 22, 21, 29, 27, 24, 35, 33, 19, 16] }

theorem decompress_blk205_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_205 decompress_blk_205 = true := by
  decide +kernel

theorem decompress_blk205_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 205 decompress_blk_205 == some decompress_ir_205) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_206 : List (BitVec 8) :=
  [0xe7#8, 0x03#8, 0x0b#8, 0x2a#8, 0xc9#8, 0x05#8, 0x80#8, 0x52#8, 0x08#8, 0x21#8, 0x00#8, 0x71#8, 0x09#8, 0x08#8, 0x00#8, 0xb9#8, 0x2b#8, 0x11#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_206 : FnMachBlock :=
  { startOff := 5164,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 7#5) (.xzr) (.gpr 11#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x2e#16 0 },
      { inst := .addSubImm .W32 .SUBS (.gpr 8#5) (.gpr 8#5) 8#12 false },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 0#5) 0x8#64) }
    ],
    term := some { inst := .bCond .LT 0x224#64 } }

-- Block 206 (%0=x11, %1=x8, %2=x0, %3=x26, %4=x3, %5=x19, %6=x6, %7=x24, %8=x4, %9=x15, %10=x20, %11=x5, %12=x23, %13=x25, %14=x28, %15=x2, %16=x16, %17=x27, %18=x18, %19=x21, %20=x17, %21=x22, %22=x30, %23=x14, %24=x1)
@[expose] def decompress_ir_206 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %25
      .pure .trunc64to32 [25],  -- %26
      .pure .or32 [1, 0],  -- %27
      .pure (.const32 0x2e#32) [],  -- %28
      .pure .trunc64to32 [27],  -- %29
      .pure (.const32 0x8#32) [],  -- %30
      .pure .sub32 [1, 0],  -- %31
      .pure .subFlags32 [2, 1],  -- %32
      .pure (.const64 0x8#64) [],  -- %33
      .pure .add64 [31, 0],  -- %34
      .store .W32 0 6,  -- effect
      .pure .zext32to64 [3],  -- %35
      .pure .zext32to64 [8],  -- %36
      .pure .zext32to64 [5],  -- %37
      .pure .zext32to64 [10]  -- %38
    ],
    term := .condBr (.flags .LT 6) 234 [36, 3, 2, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14] 207 [36, 1, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 0, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14] }

theorem decompress_blk206_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_206 decompress_blk_206 = true := by
  decide +kernel

theorem decompress_blk206_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 206 decompress_blk_206 == some decompress_ir_206) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_207 : List (BitVec 8) :=
  [0x0b#8, 0x20#8, 0x40#8, 0xb9#8]

@[expose] def decompress_blk_207 : FnMachBlock :=
  { startOff := 5184,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.gpr 0#5) 0x20#64) }
    ],
    term := none }

-- Block 207 (%0=x0, %1=x8, %2=x26, %3=x3, %4=x19, %5=x6, %6=x24, %7=x4, %8=x15, %9=x20, %10=x5, %11=x23, %12=x25, %13=x28, %14=x7, %15=x2, %16=x16, %17=x27, %18=x18, %19=x21, %20=x17, %21=x22, %22=x30, %23=x14, %24=x1)
@[expose] def decompress_ir_207 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x20#64) [],  -- %25
      .pure .add64 [25, 0],  -- %26
      .load .W32 false false 0,  -- %27
      .pure .zext32to64 [0]  -- %28
    ],
    term := .jump 208 [0, 27, 28, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk207_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_207 decompress_blk_207 = true := by
  decide +kernel

theorem decompress_blk207_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 207 decompress_blk_207 == some decompress_ir_207) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_208 : List (BitVec 8) :=
  [0x69#8, 0x25#8, 0xc8#8, 0x1a#8, 0x08#8, 0x24#8, 0x00#8, 0xb9#8, 0x29#8, 0x1d#8, 0x00#8, 0x12#8, 0x3f#8, 0x41#8, 0x02#8, 0x71#8, 0x41#8, 0x52#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_208 : FnMachBlock :=
  { startOff := 5188,
    insts := [
      { inst := .dataProc2 .W32 .LSRV (.gpr 9#5) (.gpr 11#5) (.gpr 8#5) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) },
      { inst := .logicalImm .W32 .AND (.gpr 9#5) (.gpr 9#5) 0xff000000ff#64 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 9#5) 144#12 false }
    ],
    term := some { inst := .bCond .NE 0xa48#64 } }

-- Block 208 (%0=x11, %1=x8, %2=x0, %3=x26, %4=x3, %5=x19, %6=x6, %7=x24, %8=x4, %9=x15, %10=x20, %11=x5, %12=x23, %13=x25, %14=x28, %15=x7, %16=x2, %17=x16, %18=x27, %19=x18, %20=x21, %21=x17, %22=x22, %23=x30, %24=x14, %25=x1)
@[expose] def decompress_ir_208 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [25],  -- %26
      .pure .trunc64to32 [25],  -- %27
      .pure .lsr32 [1, 0],  -- %28
      .pure (.const64 0x24#64) [],  -- %29
      .pure .add64 [27, 0],  -- %30
      .pure .trunc64to32 [29],  -- %31
      .store .W32 1 0,  -- effect
      .pure (.const32 0xff#32) [],  -- %32
      .pure .and32 [4, 0],  -- %33
      .pure (.const32 0x90#32) [],  -- %34
      .pure .sub32 [1, 0],  -- %35
      .pure .subFlags32 [2, 1]  -- %36
    ],
    term := .condBr (.flags .NE 0) 318 [21, 33, 32, 14, 30, 13, 26, 27, 31, 17, 20, 16, 22, 25, 15, 24, 19, 18, 29, 12, 28, 23, 11] 209 [33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 34, 35, 14, 13] }

theorem decompress_blk208_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_208 decompress_blk_208 = true := by
  decide +kernel

theorem decompress_blk208_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 208 decompress_blk_208 == some decompress_ir_208) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_209 : List (BitVec 8) :=
  [0xba#8, 0x03#8, 0x1f#8, 0xb8#8, 0xfa#8, 0x03#8, 0x03#8, 0x2a#8, 0xa3#8, 0x83#8, 0x5b#8, 0xb8#8, 0xb3#8, 0x1b#8, 0x3c#8, 0xa9#8, 0xe1#8, 0x03#8, 0x18#8, 0x2a#8, 0xe6#8, 0x03#8, 0x04#8, 0xaa#8, 0xaf#8, 0xd3#8, 0x3a#8, 0x29#8, 0xe4#8, 0x03#8, 0x05#8, 0xaa#8, 0xe5#8, 0x03#8, 0x17#8, 0x2a#8, 0xf7#8, 0x03#8, 0x19#8, 0xaa#8, 0xee#8, 0x03#8, 0x1c#8, 0x2a#8, 0xf4#8, 0x03#8, 0x07#8, 0x2a#8, 0xfc#8, 0x03#8, 0x02#8, 0xaa#8, 0xf3#8, 0x03#8, 0x10#8, 0x2a#8, 0xf9#8, 0x03#8, 0x1b#8, 0x2a#8, 0xef#8, 0x03#8, 0x12#8, 0x2a#8, 0xf8#8, 0x03#8, 0x15#8, 0x2a#8, 0xfb#8, 0x03#8, 0x11#8, 0x2a#8, 0x1f#8, 0x6c#8, 0x0c#8, 0xb9#8]

@[expose] def decompress_blk_209 : FnMachBlock :=
  { startOff := 5208,
    insts := [
      { inst := .str .W32 (.gpr 26#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff0#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 26#5) (.xzr) (.gpr 3#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 3#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffb8#64) },
      { inst := .stp .W64 (.gpr 19#5) (.gpr 6#5) (.Offset (.gpr 29#5) 0xffffffffffffffc0#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 1#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 6#5) (.xzr) (.gpr 4#5) .LSL 0 },
      { inst := .stp .W32 (.gpr 15#5) (.gpr 20#5) (.Offset (.gpr 29#5) 0xffffffffffffffd4#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 4#5) (.xzr) (.gpr 5#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 5#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 23#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 14#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 20#5) (.xzr) (.gpr 7#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 28#5) (.xzr) (.gpr 2#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 19#5) (.xzr) (.gpr 16#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 25#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 15#5) (.xzr) (.gpr 18#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 24#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 27#5) (.xzr) (.gpr 17#5) .LSL 0 },
      { inst := .str .W32 (.xzr) (.Offset (.gpr 0#5) 0xc6c#64) }
    ],
    term := none }

-- Block 209 (%0=x26, %1=x3, %2=x19, %3=x6, %4=x24, %5=x4, %6=x15, %7=x20, %8=x5, %9=x23, %10=x25, %11=x28, %12=x7, %13=x2, %14=x16, %15=x27, %16=x18, %17=x21, %18=x17, %19=x0, %20=x8, %21=x22, %22=x30)
@[expose] def decompress_ir_209 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 136) [],  -- %23
      .pure (.const64 0xfffffffffffffff0#64) [],  -- %24
      .pure .add64 [1, 0],  -- %25
      .pure .trunc64to32 [25],  -- %26
      .store .W32 1 0,  -- effect
      .pure (.const32 0x0#32) [],  -- %27
      .pure .trunc64to32 [26],  -- %28
      .pure .or32 [1, 0],  -- %29
      .pure (.allocaAddr 0 136) [],  -- %30
      .pure (.const64 0xffffffffffffffb8#64) [],  -- %31
      .pure .add64 [1, 0],  -- %32
      .load .W32 false false 0,  -- %33
      .pure (.allocaAddr 0 136) [],  -- %34
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %35
      .pure .add64 [1, 0],  -- %36
      .storePair64 0 34 33,  -- effect
      .pure (.const32 0x0#32) [],  -- %37
      .pure .trunc64to32 [33],  -- %38
      .pure .or32 [1, 0],  -- %39
      .pure (.const64 0x0#64) [],  -- %40
      .pure .or64 [0, 35],  -- %41
      .pure .trunc64to32 [35],  -- %42
      .pure .zext32to64 [0],  -- %43
      .pure .trunc64to32 [36],  -- %44
      .pure .zext32to64 [0],  -- %45
      .pure (.shl64Imm 32) [0],  -- %46
      .pure .or64 [3, 0],  -- %47
      .pure (.allocaAddr 0 136) [],  -- %48
      .pure (.const64 0xffffffffffffffd4#64) [],  -- %49
      .pure .add64 [1, 0],  -- %50
      .store .X64 0 3,  -- effect
      .pure (.const64 0x0#64) [],  -- %51
      .pure .or64 [0, 43],  -- %52
      .pure (.const32 0x0#32) [],  -- %53
      .pure .trunc64to32 [44],  -- %54
      .pure .or32 [1, 0],  -- %55
      .pure (.const64 0x0#64) [],  -- %56
      .pure .or64 [0, 46],  -- %57
      .pure (.const32 0x0#32) [],  -- %58
      .pure .trunc64to32 [47],  -- %59
      .pure .or32 [1, 0],  -- %60
      .pure (.const32 0x0#32) [],  -- %61
      .pure .trunc64to32 [49],  -- %62
      .pure .or32 [1, 0],  -- %63
      .pure (.const64 0x0#64) [],  -- %64
      .pure .or64 [0, 51],  -- %65
      .pure (.const32 0x0#32) [],  -- %66
      .pure .trunc64to32 [52],  -- %67
      .pure .or32 [1, 0],  -- %68
      .pure (.const32 0x0#32) [],  -- %69
      .pure .trunc64to32 [54],  -- %70
      .pure .or32 [1, 0],  -- %71
      .pure (.const32 0x0#32) [],  -- %72
      .pure .trunc64to32 [56],  -- %73
      .pure .or32 [1, 0],  -- %74
      .pure (.const32 0x0#32) [],  -- %75
      .pure .trunc64to32 [58],  -- %76
      .pure .or32 [1, 0],  -- %77
      .pure (.const32 0x0#32) [],  -- %78
      .pure .trunc64to32 [60],  -- %79
      .pure .or32 [1, 0],  -- %80
      .pure (.const64 0xc6c#64) [],  -- %81
      .pure .add64 [62, 0],  -- %82
      .pure (.const32 0x0#32) [],  -- %83
      .store .W32 1 0,  -- effect
      .pure .zext32to64 [3],  -- %84
      .pure .zext32to64 [7],  -- %85
      .pure .zext32to64 [14],  -- %86
      .pure .zext32to64 [12],  -- %87
      .pure .zext32to64 [24],  -- %88
      .pure .zext32to64 [28],  -- %89
      .pure .zext32to64 [21],  -- %90
      .pure .zext32to64 [35],  -- %91
      .pure .zext32to64 [52],  -- %92
      .pure .zext32to64 [59],  -- %93
      .pure .zext32to64 [64]  -- %94
    ],
    term := .jump 210 [74, 75, 10, 9, 8, 7, 29, 6, 5, 4, 37, 3, 42, 53, 2, 73, 72, 1, 0] }

theorem decompress_blk209_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_209 decompress_blk_209 = true := by
  decide +kernel

theorem decompress_blk209_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 209 decompress_blk_209 == some decompress_ir_209) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_210 : List (BitVec 8) :=
  [0xe9#8, 0x05#8, 0x80#8, 0x52#8, 0x08#8, 0x21#8, 0x00#8, 0x71#8, 0x09#8, 0x08#8, 0x00#8, 0xb9#8, 0x2b#8, 0x0a#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_210 : FnMachBlock :=
  { startOff := 5284,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x2f#16 0 },
      { inst := .addSubImm .W32 .SUBS (.gpr 8#5) (.gpr 8#5) 8#12 false },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 0#5) 0x8#64) }
    ],
    term := some { inst := .bCond .LT 0x144#64 } }

-- Block 210 (%0=x8, %1=x0, %2=x27, %3=x24, %4=x25, %5=x15, %6=x28, %7=x20, %8=x14, %9=x19, %10=x23, %11=x5, %12=x4, %13=x6, %14=x1, %15=x22, %16=x30, %17=x3, %18=x26)
@[expose] def decompress_ir_210 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x2f#32) [],  -- %19
      .pure .trunc64to32 [19],  -- %20
      .pure (.const32 0x8#32) [],  -- %21
      .pure .sub32 [1, 0],  -- %22
      .pure .subFlags32 [2, 1],  -- %23
      .pure (.const64 0x8#64) [],  -- %24
      .pure .add64 [23, 0],  -- %25
      .store .W32 0 6,  -- effect
      .pure .zext32to64 [3],  -- %26
      .pure .zext32to64 [4]  -- %27
    ],
    term := .condBr (.flags .LT 4) 229 [26, 25, 24, 23, 1, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9] 211 [26, 25, 0, 24, 23, 22, 10, 21, 20, 19, 18, 17, 16, 15, 14, 13, 9, 12, 11] }

theorem decompress_blk210_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_210 decompress_blk_210 = true := by
  decide +kernel

theorem decompress_blk210_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 210 decompress_blk_210 == some decompress_ir_210) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_211 : List (BitVec 8) :=
  [0x0b#8, 0x20#8, 0x40#8, 0xb9#8, 0xf1#8, 0x03#8, 0x1b#8, 0x2a#8]

@[expose] def decompress_blk_211 : FnMachBlock :=
  { startOff := 5300,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.gpr 0#5) 0x20#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 17#5) (.xzr) (.gpr 27#5) .LSL 0 }
    ],
    term := none }

-- Block 211 (%0=x0, %1=x27, %2=x8, %3=x24, %4=x25, %5=x15, %6=x3, %7=x28, %8=x20, %9=x14, %10=x19, %11=x23, %12=x5, %13=x4, %14=x6, %15=x1, %16=x26, %17=x22, %18=x30)
@[expose] def decompress_ir_211 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x20#64) [],  -- %19
      .pure .add64 [19, 0],  -- %20
      .load .W32 false false 0,  -- %21
      .pure (.const32 0x0#32) [],  -- %22
      .pure .trunc64to32 [21],  -- %23
      .pure .or32 [1, 0],  -- %24
      .pure .zext32to64 [3],  -- %25
      .pure .zext32to64 [1]  -- %26
    ],
    term := .jump 212 [1, 24, 26, 23, 22, 0, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8] }

theorem decompress_blk211_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_211 decompress_blk_211 = true := by
  decide +kernel

theorem decompress_blk211_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 211 decompress_blk_211 == some decompress_ir_211) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_212 : List (BitVec 8) :=
  [0x69#8, 0x25#8, 0xc8#8, 0x1a#8, 0x0a#8, 0x6c#8, 0x4c#8, 0xb9#8, 0x08#8, 0x24#8, 0x00#8, 0xb9#8, 0x49#8, 0x5d#8, 0x18#8, 0x33#8, 0x09#8, 0x6c#8, 0x0c#8, 0xb9#8]

@[expose] def decompress_blk_212 : FnMachBlock :=
  { startOff := 5308,
    insts := [
      { inst := .dataProc2 .W32 .LSRV (.gpr 9#5) (.gpr 11#5) (.gpr 8#5) },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 0#5) 0xc6c#64) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) },
      { inst := .bitfield .W32 .BFM (.gpr 9#5) (.gpr 10#5) 24 23 },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 0#5) 0xc6c#64) }
    ],
    term := none }

-- Block 212 (%0=x11, %1=x8, %2=x0, %3=x24, %4=x25, %5=x17, %6=x15, %7=x3, %8=x28, %9=x20, %10=x14, %11=x19, %12=x23, %13=x5, %14=x4, %15=x6, %16=x1, %17=x26, %18=x22, %19=x30)
@[expose] def decompress_ir_212 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [19],  -- %20
      .pure .trunc64to32 [19],  -- %21
      .pure .lsr32 [1, 0],  -- %22
      .pure (.const64 0xc6c#64) [],  -- %23
      .pure .add64 [21, 0],  -- %24
      .load .W32 false false 0,  -- %25
      .pure (.const64 0x24#64) [],  -- %26
      .pure .add64 [24, 0],  -- %27
      .pure .trunc64to32 [26],  -- %28
      .store .W32 1 0,  -- effect
      .pure (.bfm32 24 23) [6, 3],  -- %29
      .pure (.const64 0xc6c#64) [],  -- %30
      .pure .add64 [28, 0],  -- %31
      .store .W32 0 2  -- effect
    ],
    term := .jump 213 [30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12] }

theorem decompress_blk212_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_212 decompress_blk_212 = true := by
  decide +kernel

theorem decompress_blk212_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 212 decompress_blk_212 == some decompress_ir_212) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_213 : List (BitVec 8) :=
  [0x09#8, 0x06#8, 0x80#8, 0x52#8, 0x08#8, 0x21#8, 0x00#8, 0x71#8, 0x09#8, 0x08#8, 0x00#8, 0xb9#8, 0x8b#8, 0x05#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_213 : FnMachBlock :=
  { startOff := 5328,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x30#16 0 },
      { inst := .addSubImm .W32 .SUBS (.gpr 8#5) (.gpr 8#5) 8#12 false },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 0#5) 0x8#64) }
    ],
    term := some { inst := .bCond .LT 0xb0#64 } }

-- Block 213 (%0=x8, %1=x0, %2=x24, %3=x25, %4=x17, %5=x15, %6=x3, %7=x28, %8=x20, %9=x14, %10=x19, %11=x23, %12=x5, %13=x4, %14=x6, %15=x1, %16=x26, %17=x22, %18=x30)
@[expose] def decompress_ir_213 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x30#32) [],  -- %19
      .pure .trunc64to32 [19],  -- %20
      .pure (.const32 0x8#32) [],  -- %21
      .pure .sub32 [1, 0],  -- %22
      .pure .subFlags32 [2, 1],  -- %23
      .pure (.const64 0x8#64) [],  -- %24
      .pure .add64 [23, 0],  -- %25
      .store .W32 0 6,  -- effect
      .pure .zext32to64 [3],  -- %26
      .pure .zext32to64 [4]  -- %27
    ],
    term := .condBr (.flags .LT 4) 224 [26, 25, 24, 1, 22, 20, 19, 18, 17, 16, 23, 15, 14, 13, 12, 10, 9, 21, 11] 214 [26, 23, 0, 25, 24, 21, 11, 22, 17, 20, 19, 18, 16, 15, 14, 13, 12, 10, 9] }

theorem decompress_blk213_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_213 decompress_blk_213 = true := by
  decide +kernel

theorem decompress_blk213_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 213 decompress_blk_213 == some decompress_ir_213) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_214 : List (BitVec 8) :=
  [0x0b#8, 0x20#8, 0x40#8, 0xb9#8]

@[expose] def decompress_blk_214 : FnMachBlock :=
  { startOff := 5344,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.gpr 0#5) 0x20#64) }
    ],
    term := none }

-- Block 214 (%0=x0, %1=x17, %2=x8, %3=x24, %4=x25, %5=x3, %6=x26, %7=x15, %8=x19, %9=x28, %10=x20, %11=x14, %12=x23, %13=x5, %14=x4, %15=x6, %16=x1, %17=x22, %18=x30)
@[expose] def decompress_ir_214 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x20#64) [],  -- %19
      .pure .add64 [19, 0],  -- %20
      .load .W32 false false 0,  -- %21
      .pure .zext32to64 [0]  -- %22
    ],
    term := .jump 215 [21, 0, 20, 22, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk214_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_214 decompress_blk_214 = true := by
  decide +kernel

theorem decompress_blk214_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 214 decompress_blk_214 == some decompress_ir_214) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_215 : List (BitVec 8) :=
  [0xfb#8, 0x03#8, 0x11#8, 0x2a#8, 0x69#8, 0x25#8, 0xc8#8, 0x1a#8, 0x0a#8, 0x6c#8, 0x4c#8, 0xb9#8, 0x08#8, 0x24#8, 0x00#8, 0xb9#8, 0x49#8, 0x5d#8, 0x18#8, 0x33#8, 0x09#8, 0x6c#8, 0x0c#8, 0xb9#8]

@[expose] def decompress_blk_215 : FnMachBlock :=
  { startOff := 5348,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 27#5) (.xzr) (.gpr 17#5) .LSL 0 },
      { inst := .dataProc2 .W32 .LSRV (.gpr 9#5) (.gpr 11#5) (.gpr 8#5) },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 0#5) 0xc6c#64) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) },
      { inst := .bitfield .W32 .BFM (.gpr 9#5) (.gpr 10#5) 24 23 },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 0#5) 0xc6c#64) }
    ],
    term := none }

-- Block 215 (%0=x17, %1=x11, %2=x8, %3=x0, %4=x24, %5=x25, %6=x3, %7=x26, %8=x15, %9=x19, %10=x28, %11=x20, %12=x14, %13=x23, %14=x5, %15=x4, %16=x6, %17=x1, %18=x22, %19=x30)
@[expose] def decompress_ir_215 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %20
      .pure .trunc64to32 [20],  -- %21
      .pure .or32 [1, 0],  -- %22
      .pure .trunc64to32 [21],  -- %23
      .pure .trunc64to32 [21],  -- %24
      .pure .lsr32 [1, 0],  -- %25
      .pure (.const64 0xc6c#64) [],  -- %26
      .pure .add64 [23, 0],  -- %27
      .load .W32 false false 0,  -- %28
      .pure (.const64 0x24#64) [],  -- %29
      .pure .add64 [26, 0],  -- %30
      .pure .trunc64to32 [28],  -- %31
      .store .W32 1 0,  -- effect
      .pure (.bfm32 24 23) [6, 3],  -- %32
      .pure (.const64 0xc6c#64) [],  -- %33
      .pure .add64 [30, 0],  -- %34
      .store .W32 0 2,  -- effect
      .pure .zext32to64 [12]  -- %35
    ],
    term := .jump 216 [33, 32, 0, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16] }

theorem decompress_blk215_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_215 decompress_blk_215 = true := by
  decide +kernel

theorem decompress_blk215_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 215 decompress_blk_215 == some decompress_ir_215) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_216 : List (BitVec 8) :=
  [0x29#8, 0x06#8, 0x80#8, 0x52#8, 0x08#8, 0x21#8, 0x00#8, 0x71#8, 0x09#8, 0x08#8, 0x00#8, 0xb9#8, 0x8b#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_216 : FnMachBlock :=
  { startOff := 5372,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x31#16 0 },
      { inst := .addSubImm .W32 .SUBS (.gpr 8#5) (.gpr 8#5) 8#12 false },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 0#5) 0x8#64) }
    ],
    term := some { inst := .bCond .LT 0x10#64 } }

-- Block 216 (%0=x8, %1=x0, %2=x27, %3=x24, %4=x25, %5=x3, %6=x26, %7=x15, %8=x19, %9=x28, %10=x20, %11=x14, %12=x23, %13=x5, %14=x4, %15=x6, %16=x1, %17=x22, %18=x30)
@[expose] def decompress_ir_216 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x31#32) [],  -- %19
      .pure .trunc64to32 [19],  -- %20
      .pure (.const32 0x8#32) [],  -- %21
      .pure .sub32 [1, 0],  -- %22
      .pure .subFlags32 [2, 1],  -- %23
      .pure (.const64 0x8#64) [],  -- %24
      .pure .add64 [23, 0],  -- %25
      .store .W32 0 6,  -- effect
      .pure .zext32to64 [3],  -- %26
      .pure .zext32to64 [4]  -- %27
    ],
    term := .condBr (.flags .LT 4) 218 [26, 25, 24, 23, 1, 20, 18, 17, 16, 19, 15, 22, 14, 13, 12, 11, 10, 9, 21] 217 [26, 22, 0, 21, 25, 24, 20, 23, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9] }

theorem decompress_blk216_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_216 decompress_blk_216 = true := by
  decide +kernel

theorem decompress_blk216_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 216 decompress_blk_216 == some decompress_ir_216) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_217 : List (BitVec 8) :=
  [0x0b#8, 0x20#8, 0x40#8, 0xb9#8, 0xa3#8, 0x83#8, 0x1b#8, 0xb8#8, 0xae#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_217 : FnMachBlock :=
  { startOff := 5388,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.gpr 0#5) 0x20#64) },
      { inst := .str .W32 (.gpr 3#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffb8#64) }
    ],
    term := some { inst := .b 0x2b8#64 } }

-- Block 217 (%0=x0, %1=x3, %2=x8, %3=x26, %4=x27, %5=x24, %6=x15, %7=x25, %8=x19, %9=x28, %10=x20, %11=x14, %12=x23, %13=x5, %14=x4, %15=x6, %16=x1, %17=x22, %18=x30)
@[expose] def decompress_ir_217 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x20#64) [],  -- %19
      .pure .add64 [19, 0],  -- %20
      .load .W32 false false 0,  -- %21
      .pure (.allocaAddr 0 136) [],  -- %22
      .pure (.const64 0xffffffffffffffb8#64) [],  -- %23
      .pure .add64 [1, 0],  -- %24
      .pure .trunc64to32 [23],  -- %25
      .store .W32 1 0,  -- effect
      .pure .zext32to64 [4]  -- %26
    ],
    term := .jump 250 [0, 24, 26, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8] }

theorem decompress_blk217_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_217 decompress_blk_217 = true := by
  decide +kernel

theorem decompress_blk217_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 217 decompress_blk_217 == some decompress_ir_217) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_218 : List (BitVec 8) :=
  [0x09#8, 0x00#8, 0x40#8, 0xf9#8, 0xf1#8, 0x03#8, 0x1b#8, 0x2a#8, 0xf5#8, 0x03#8, 0x18#8, 0x2a#8, 0xfb#8, 0x03#8, 0x19#8, 0x2a#8, 0x2a#8, 0x09#8, 0x40#8, 0xb9#8, 0x4a#8, 0x05#8, 0x00#8, 0x51#8, 0x04#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_218 : FnMachBlock :=
  { startOff := 5400,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 17#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 21#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 27#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 9#5) 0x8#64) },
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .b 0x10#64 } }

-- Block 218 (%0=x0, %1=x27, %2=x24, %3=x25, %4=x8, %5=x15, %6=x28, %7=x20, %8=x14, %9=x19, %10=x23, %11=x3, %12=x5, %13=x4, %14=x6, %15=x1, %16=x22, %17=x30, %18=x26)
@[expose] def decompress_ir_218 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .X64 false true 18,  -- %19
      .pure (.const32 0x0#32) [],  -- %20
      .pure .trunc64to32 [19],  -- %21
      .pure .or32 [1, 0],  -- %22
      .pure (.const32 0x0#32) [],  -- %23
      .pure .trunc64to32 [21],  -- %24
      .pure .or32 [1, 0],  -- %25
      .pure (.const32 0x0#32) [],  -- %26
      .pure .trunc64to32 [23],  -- %27
      .pure .or32 [1, 0],  -- %28
      .pure (.const64 0x8#64) [],  -- %29
      .pure .add64 [10, 0],  -- %30
      .load .W32 false false 0,  -- %31
      .pure (.const32 0x1#32) [],  -- %32
      .pure .sub32 [1, 0],  -- %33
      .pure .zext32to64 [0],  -- %34
      .pure .zext32to64 [12],  -- %35
      .pure .zext32to64 [10],  -- %36
      .pure .zext32to64 [8]  -- %37
    ],
    term := .jump 220 [3, 18, 37, 33, 32, 31, 30, 29, 28, 27, 26, 2, 25, 24, 23, 22, 21, 20, 1, 0, 19, 35, 34] }

theorem decompress_blk218_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_218 decompress_blk_218 = true := by
  decide +kernel

theorem decompress_blk218_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 218 decompress_blk_218 == some decompress_ir_218) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_219 : List (BitVec 8) :=
  [0x08#8, 0x21#8, 0x00#8, 0x31#8, 0x4a#8, 0x05#8, 0x00#8, 0x51#8, 0x45#8, 0x14#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_219 : FnMachBlock :=
  { startOff := 5428,
    insts := [
      { inst := .addSubImm .W32 .ADDS (.gpr 8#5) (.gpr 8#5) 8#12 false },
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .bCond .PL 0x288#64 } }

-- Block 219 (%0=x8, %1=x10, %2=x3, %3=x17, %4=x11, %5=x0, %6=x9, %7=x26, %8=x15, %9=x24, %10=x25, %11=x19, %12=x28, %13=x20, %14=x14, %15=x23, %16=x5, %17=x4, %18=x6, %19=x1, %20=x22, %21=x30, %22=x21, %23=x27)
@[expose] def decompress_ir_219 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [23],  -- %24
      .pure (.const32 0x8#32) [],  -- %25
      .pure .add32 [1, 0],  -- %26
      .pure .addFlags32 [2, 1],  -- %27
      .pure .trunc64to32 [26],  -- %28
      .pure (.const32 0x1#32) [],  -- %29
      .pure .sub32 [1, 0],  -- %30
      .pure .zext32to64 [4],  -- %31
      .pure .zext32to64 [1],  -- %32
      .pure .zext32to64 [6]  -- %33
    ],
    term := .condBr (.flags .PL 6) 249 [31, 30, 29, 2, 28, 26, 24, 25, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12] 220 [1, 27, 28, 0, 25, 21, 20, 19, 22, 18, 31, 30, 17, 16, 15, 14, 13, 12, 11, 10, 26, 24, 23] }

theorem decompress_blk219_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_219 decompress_blk_219 = true := by
  decide +kernel

theorem decompress_blk219_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 219 decompress_blk_219 == some decompress_ir_219) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_220 : List (BitVec 8) :=
  [0x5f#8, 0x05#8, 0x00#8, 0x31#8, 0xe0#8, 0x6b#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_220 : FnMachBlock :=
  { startOff := 5440,
    insts := [
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0xd7c#64 } }

-- Block 220 (%0=x10, %1=x9, %2=x0, %3=x8, %4=x15, %5=x28, %6=x20, %7=x14, %8=x19, %9=x23, %10=x3, %11=x17, %12=x5, %13=x4, %14=x6, %15=x1, %16=x22, %17=x30, %18=x21, %19=x27, %20=x26, %21=x24, %22=x25)
@[expose] def decompress_ir_220 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [22],  -- %23
      .pure (.const32 0x1#32) [],  -- %24
      .pure .add32 [1, 0],  -- %25
      .pure .addFlags32 [2, 1]  -- %26
    ],
    term := .condBr (.flags .EQ 0) 366 [22, 21, 20, 19, 18, 17, 14, 13, 12, 11, 10, 9, 16, 8, 15, 7, 6] 221 [25, 24, 23, 26, 16, 15, 6, 22, 5, 4, 18, 21, 20, 19, 17, 14, 13, 12, 11, 10, 9, 8, 7] }

theorem decompress_blk220_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_220 decompress_blk_220 = true := by
  decide +kernel

theorem decompress_blk220_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 220 decompress_blk_220 == some decompress_ir_220) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_221 : List (BitVec 8) :=
  [0x2c#8, 0x01#8, 0x40#8, 0xf9#8, 0x0b#8, 0x20#8, 0x40#8, 0xb9#8, 0x8d#8, 0x15#8, 0x40#8, 0x38#8, 0x2c#8, 0x01#8, 0x00#8, 0xf9#8, 0x0c#8, 0x41#8, 0x00#8, 0x11#8, 0xab#8, 0x21#8, 0x0b#8, 0x2a#8, 0x2d#8, 0x0d#8, 0x40#8, 0xb9#8, 0x0b#8, 0x30#8, 0x04#8, 0x29#8, 0xac#8, 0x05#8, 0x00#8, 0x31#8, 0x2a#8, 0x31#8, 0x01#8, 0x29#8, 0x23#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_221 : FnMachBlock :=
  { startOff := 5448,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 12#5) (.Offset (.gpr 9#5) 0x0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.gpr 0#5) 0x20#64) },
      { inst := .ldr .W32 .B8 false (.gpr 13#5) (.PostIndex (.gpr 12#5) 0x1#64) },
      { inst := .str .X64 (.gpr 12#5) (.Offset (.gpr 9#5) 0x0#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 12#5) (.gpr 8#5) 16#12 false },
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.gpr 13#5) (.gpr 11#5) .LSL 8 },
      { inst := .ldr .W32 .W32 false (.gpr 13#5) (.Offset (.gpr 9#5) 0xc#64) },
      { inst := .stp .W32 (.gpr 11#5) (.gpr 12#5) (.Offset (.gpr 0#5) 0x20#64) },
      { inst := .addSubImm .W32 .ADDS (.gpr 12#5) (.gpr 13#5) 1#12 false },
      { inst := .stp .W32 (.gpr 10#5) (.gpr 12#5) (.Offset (.gpr 9#5) 0x8#64) }
    ],
    term := some { inst := .bCond .CC 0xffffffffffffffc4#64 } }

-- Block 221 (%0=x9, %1=x0, %2=x8, %3=x10, %4=x3, %5=x17, %6=x26, %7=x15, %8=x24, %9=x25, %10=x19, %11=x28, %12=x20, %13=x14, %14=x23, %15=x5, %16=x4, %17=x6, %18=x1, %19=x22, %20=x30, %21=x21, %22=x27)
@[expose] def decompress_ir_221 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .X64 false true 22,  -- %23
      .pure (.const64 0x20#64) [],  -- %24
      .pure .add64 [23, 0],  -- %25
      .load .W32 false false 0,  -- %26
      .pure (.const64 0x1#64) [],  -- %27
      .pure .add64 [4, 0],  -- %28
      .load .B8 false false 5,  -- %29
      .store .X64 29 1,  -- effect
      .pure .trunc64to32 [27],  -- %30
      .pure (.const32 0x10#32) [],  -- %31
      .pure .add32 [1, 0],  -- %32
      .pure (.shl32Imm 8) [6],  -- %33
      .pure .or32 [4, 0],  -- %34
      .pure (.const64 0xc#64) [],  -- %35
      .pure .add64 [35, 0],  -- %36
      .load .W32 false false 0,  -- %37
      .pure .zext32to64 [3],  -- %38
      .pure .zext32to64 [6],  -- %39
      .pure (.shl64Imm 32) [0],  -- %40
      .pure .or64 [2, 0],  -- %41
      .pure (.const64 0x20#64) [],  -- %42
      .pure .add64 [41, 0],  -- %43
      .store .X64 0 2,  -- effect
      .pure (.const32 0x1#32) [],  -- %44
      .pure .add32 [7, 0],  -- %45
      .pure .addFlags32 [8, 1],  -- %46
      .pure .trunc64to32 [43],  -- %47
      .pure .zext32to64 [0],  -- %48
      .pure .zext32to64 [3],  -- %49
      .pure (.shl64Imm 32) [0],  -- %50
      .pure .or64 [2, 0],  -- %51
      .pure (.const64 0x8#64) [],  -- %52
      .pure .add64 [52, 0],  -- %53
      .store .X64 0 2,  -- effect
      .pure .zext32to64 [19],  -- %54
      .pure .zext32to64 [20]  -- %55
    ],
    term := .condBr (.flags .CC 9) 219 [53, 52, 51, 50, 1, 54, 55, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33] 222 [55, 53, 52, 51, 50, 0, 54, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33] }

theorem decompress_blk221_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_221 decompress_blk_221 = true := by
  decide +kernel

theorem decompress_blk221_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 221 decompress_blk_221 == some decompress_ir_221) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_222 : List (BitVec 8) :=
  [0x2c#8, 0x11#8, 0x40#8, 0xb9#8, 0x8c#8, 0x05#8, 0x00#8, 0x11#8, 0x2c#8, 0x11#8, 0x00#8, 0xb9#8, 0xed#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_222 : FnMachBlock :=
  { startOff := 5492,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 12#5) (.gpr 12#5) 1#12 false },
      { inst := .str .W32 (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) }
    ],
    term := some { inst := .b 0xffffffffffffffb4#64 } }

-- Block 222 (%0=x9, %1=x8, %2=x10, %3=x3, %4=x17, %5=x11, %6=x0, %7=x26, %8=x15, %9=x24, %10=x25, %11=x19, %12=x28, %13=x20, %14=x14, %15=x23, %16=x5, %17=x4, %18=x6, %19=x1, %20=x22, %21=x30, %22=x21, %23=x27)
@[expose] def decompress_ir_222 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x10#64) [],  -- %24
      .pure .add64 [24, 0],  -- %25
      .load .W32 false false 0,  -- %26
      .pure (.const32 0x1#32) [],  -- %27
      .pure .add32 [1, 0],  -- %28
      .pure (.const64 0x10#64) [],  -- %29
      .pure .add64 [29, 0],  -- %30
      .store .W32 0 2  -- effect
    ],
    term := .jump 219 [29, 28, 27, 26, 25, 24, 30, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7] }

theorem decompress_blk222_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_222 decompress_blk_222 = true := by
  decide +kernel

theorem decompress_blk222_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 222 decompress_blk_222 == some decompress_ir_222) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_223 : List (BitVec 8) :=
  [0x60#8, 0x00#8, 0x80#8, 0x12#8, 0x48#8, 0x06#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_223 : FnMachBlock :=
  { startOff := 5508,
    insts := [
      { inst := .moveWide .W32 .MOVN (.gpr 0#5) 0x3#16 0 }
    ],
    term := some { inst := .b 0x1920#64 } }

-- Block 223 (%0=x26, %1=x3, %2=x22, %3=x6, %4=x30, %5=x20, %6=x11, %7=x15, %8=x19, %9=x18, %10=x2, %11=x21, %12=x28, %13=x5, %14=x17, %15=x23, %16=x16, %17=x27, %18=x24, %19=x14, %20=x4, %21=x25, %22=x1)
@[expose] def decompress_ir_223 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0xfffffffc#32) [],  -- %23
      .pure .zext32to64 [0]  -- %24
    ],
    term := .jump 473 [24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 0] }

theorem decompress_blk223_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_223 decompress_blk_223 = true := by
  decide +kernel

theorem decompress_blk223_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 223 decompress_blk_223 == some decompress_ir_223) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_224 : List (BitVec 8) :=
  [0x09#8, 0x00#8, 0x40#8, 0xf9#8, 0xf5#8, 0x03#8, 0x18#8, 0x2a#8, 0xfb#8, 0x03#8, 0x19#8, 0x2a#8, 0x2a#8, 0x09#8, 0x40#8, 0xb9#8, 0x4a#8, 0x05#8, 0x00#8, 0x51#8, 0x04#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_224 : FnMachBlock :=
  { startOff := 5516,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 21#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 27#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 9#5) 0x8#64) },
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .b 0x10#64 } }

-- Block 224 (%0=x0, %1=x24, %2=x25, %3=x8, %4=x15, %5=x28, %6=x20, %7=x14, %8=x19, %9=x23, %10=x17, %11=x5, %12=x4, %13=x6, %14=x1, %15=x22, %16=x30, %17=x3, %18=x26)
@[expose] def decompress_ir_224 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .X64 false true 18,  -- %19
      .pure (.const32 0x0#32) [],  -- %20
      .pure .trunc64to32 [19],  -- %21
      .pure .or32 [1, 0],  -- %22
      .pure (.const32 0x0#32) [],  -- %23
      .pure .trunc64to32 [21],  -- %24
      .pure .or32 [1, 0],  -- %25
      .pure (.const64 0x8#64) [],  -- %26
      .pure .add64 [7, 0],  -- %27
      .load .W32 false false 0,  -- %28
      .pure (.const32 0x1#32) [],  -- %29
      .pure .sub32 [1, 0],  -- %30
      .pure .zext32to64 [0],  -- %31
      .pure .zext32to64 [9],  -- %32
      .pure .zext32to64 [7]  -- %33
    ],
    term := .jump 226 [2, 14, 33, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 1, 0, 15, 32, 31] }

theorem decompress_blk224_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_224 decompress_blk_224 = true := by
  decide +kernel

theorem decompress_blk224_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 224 decompress_blk_224 == some decompress_ir_224) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_225 : List (BitVec 8) :=
  [0x08#8, 0x21#8, 0x00#8, 0x31#8, 0x4a#8, 0x05#8, 0x00#8, 0x51#8, 0xc5#8, 0xf9#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_225 : FnMachBlock :=
  { startOff := 5540,
    insts := [
      { inst := .addSubImm .W32 .ADDS (.gpr 8#5) (.gpr 8#5) 8#12 false },
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .bCond .PL 0xffffffffffffff38#64 } }

-- Block 225 (%0=x8, %1=x10, %2=x17, %3=x11, %4=x0, %5=x9, %6=x24, %7=x25, %8=x3, %9=x15, %10=x28, %11=x20, %12=x14, %13=x19, %14=x23, %15=x26, %16=x5, %17=x4, %18=x6, %19=x1, %20=x22, %21=x30, %22=x21, %23=x27)
@[expose] def decompress_ir_225 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [23],  -- %24
      .pure (.const32 0x8#32) [],  -- %25
      .pure .add32 [1, 0],  -- %26
      .pure .addFlags32 [2, 1],  -- %27
      .pure .trunc64to32 [26],  -- %28
      .pure (.const32 0x1#32) [],  -- %29
      .pure .sub32 [1, 0],  -- %30
      .pure .zext32to64 [4],  -- %31
      .pure .zext32to64 [1],  -- %32
      .pure .zext32to64 [6]  -- %33
    ],
    term := .condBr (.flags .PL 6) 215 [31, 30, 2, 29, 27, 26, 25, 18, 24, 20, 23, 22, 21, 19, 17, 16, 15, 14, 13, 12] 226 [1, 28, 29, 0, 24, 23, 22, 21, 20, 19, 31, 17, 16, 15, 14, 13, 12, 25, 11, 10, 18, 27, 26] }

theorem decompress_blk225_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_225 decompress_blk_225 = true := by
  decide +kernel

theorem decompress_blk225_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 225 decompress_blk_225 == some decompress_ir_225) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_226 : List (BitVec 8) :=
  [0x5f#8, 0x05#8, 0x00#8, 0x31#8, 0x60#8, 0x68#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_226 : FnMachBlock :=
  { startOff := 5552,
    insts := [
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0xd0c#64 } }

-- Block 226 (%0=x10, %1=x9, %2=x0, %3=x8, %4=x15, %5=x28, %6=x20, %7=x14, %8=x19, %9=x23, %10=x17, %11=x5, %12=x4, %13=x6, %14=x1, %15=x22, %16=x30, %17=x3, %18=x21, %19=x27, %20=x26, %21=x24, %22=x25)
@[expose] def decompress_ir_226 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [22],  -- %23
      .pure (.const32 0x1#32) [],  -- %24
      .pure .add32 [1, 0],  -- %25
      .pure .addFlags32 [2, 1]  -- %26
    ],
    term := .condBr (.flags .EQ 0) 366 [22, 21, 20, 19, 18, 17, 15, 14, 13, 12, 11, 10, 9, 8, 16, 7, 6] 227 [25, 24, 23, 26, 16, 5, 4, 9, 22, 21, 20, 19, 18, 17, 6, 15, 14, 13, 12, 11, 10, 8, 7] }

theorem decompress_blk226_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_226 decompress_blk_226 = true := by
  decide +kernel

theorem decompress_blk226_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 226 decompress_blk_226 == some decompress_ir_226) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_227 : List (BitVec 8) :=
  [0x2c#8, 0x01#8, 0x40#8, 0xf9#8, 0x0b#8, 0x20#8, 0x40#8, 0xb9#8, 0x8d#8, 0x15#8, 0x40#8, 0x38#8, 0x2c#8, 0x01#8, 0x00#8, 0xf9#8, 0x0c#8, 0x41#8, 0x00#8, 0x11#8, 0xab#8, 0x21#8, 0x0b#8, 0x2a#8, 0x2d#8, 0x0d#8, 0x40#8, 0xb9#8, 0x0b#8, 0x30#8, 0x04#8, 0x29#8, 0xac#8, 0x05#8, 0x00#8, 0x31#8, 0x2a#8, 0x31#8, 0x01#8, 0x29#8, 0x23#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_227 : FnMachBlock :=
  { startOff := 5560,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 12#5) (.Offset (.gpr 9#5) 0x0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.gpr 0#5) 0x20#64) },
      { inst := .ldr .W32 .B8 false (.gpr 13#5) (.PostIndex (.gpr 12#5) 0x1#64) },
      { inst := .str .X64 (.gpr 12#5) (.Offset (.gpr 9#5) 0x0#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 12#5) (.gpr 8#5) 16#12 false },
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.gpr 13#5) (.gpr 11#5) .LSL 8 },
      { inst := .ldr .W32 .W32 false (.gpr 13#5) (.Offset (.gpr 9#5) 0xc#64) },
      { inst := .stp .W32 (.gpr 11#5) (.gpr 12#5) (.Offset (.gpr 0#5) 0x20#64) },
      { inst := .addSubImm .W32 .ADDS (.gpr 12#5) (.gpr 13#5) 1#12 false },
      { inst := .stp .W32 (.gpr 10#5) (.gpr 12#5) (.Offset (.gpr 9#5) 0x8#64) }
    ],
    term := some { inst := .bCond .CC 0xffffffffffffffc4#64 } }

-- Block 227 (%0=x9, %1=x0, %2=x8, %3=x10, %4=x17, %5=x24, %6=x25, %7=x3, %8=x15, %9=x28, %10=x20, %11=x14, %12=x19, %13=x23, %14=x26, %15=x5, %16=x4, %17=x6, %18=x1, %19=x22, %20=x30, %21=x21, %22=x27)
@[expose] def decompress_ir_227 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .X64 false true 22,  -- %23
      .pure (.const64 0x20#64) [],  -- %24
      .pure .add64 [23, 0],  -- %25
      .load .W32 false false 0,  -- %26
      .pure (.const64 0x1#64) [],  -- %27
      .pure .add64 [4, 0],  -- %28
      .load .B8 false false 5,  -- %29
      .store .X64 29 1,  -- effect
      .pure .trunc64to32 [27],  -- %30
      .pure (.const32 0x10#32) [],  -- %31
      .pure .add32 [1, 0],  -- %32
      .pure (.shl32Imm 8) [6],  -- %33
      .pure .or32 [4, 0],  -- %34
      .pure (.const64 0xc#64) [],  -- %35
      .pure .add64 [35, 0],  -- %36
      .load .W32 false false 0,  -- %37
      .pure .zext32to64 [3],  -- %38
      .pure .zext32to64 [6],  -- %39
      .pure (.shl64Imm 32) [0],  -- %40
      .pure .or64 [2, 0],  -- %41
      .pure (.const64 0x20#64) [],  -- %42
      .pure .add64 [41, 0],  -- %43
      .store .X64 0 2,  -- effect
      .pure (.const32 0x1#32) [],  -- %44
      .pure .add32 [7, 0],  -- %45
      .pure .addFlags32 [8, 1],  -- %46
      .pure .trunc64to32 [43],  -- %47
      .pure .zext32to64 [0],  -- %48
      .pure .zext32to64 [3],  -- %49
      .pure (.shl64Imm 32) [0],  -- %50
      .pure .or64 [2, 0],  -- %51
      .pure (.const64 0x8#64) [],  -- %52
      .pure .add64 [52, 0],  -- %53
      .store .X64 0 2,  -- effect
      .pure .zext32to64 [19],  -- %54
      .pure .zext32to64 [20]  -- %55
    ],
    term := .condBr (.flags .CC 9) 225 [53, 52, 51, 1, 54, 55, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33] 228 [55, 53, 52, 51, 0, 54, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33] }

theorem decompress_blk227_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_227 decompress_blk_227 = true := by
  decide +kernel

theorem decompress_blk227_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 227 decompress_blk_227 == some decompress_ir_227) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_228 : List (BitVec 8) :=
  [0x2c#8, 0x11#8, 0x40#8, 0xb9#8, 0x8c#8, 0x05#8, 0x00#8, 0x11#8, 0x2c#8, 0x11#8, 0x00#8, 0xb9#8, 0xed#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_228 : FnMachBlock :=
  { startOff := 5604,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 12#5) (.gpr 12#5) 1#12 false },
      { inst := .str .W32 (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) }
    ],
    term := some { inst := .b 0xffffffffffffffb4#64 } }

-- Block 228 (%0=x9, %1=x8, %2=x10, %3=x17, %4=x11, %5=x0, %6=x24, %7=x25, %8=x3, %9=x15, %10=x28, %11=x20, %12=x14, %13=x19, %14=x23, %15=x26, %16=x5, %17=x4, %18=x6, %19=x1, %20=x22, %21=x30, %22=x21, %23=x27)
@[expose] def decompress_ir_228 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x10#64) [],  -- %24
      .pure .add64 [24, 0],  -- %25
      .load .W32 false false 0,  -- %26
      .pure (.const32 0x1#32) [],  -- %27
      .pure .add32 [1, 0],  -- %28
      .pure (.const64 0x10#64) [],  -- %29
      .pure .add64 [29, 0],  -- %30
      .store .W32 0 2  -- effect
    ],
    term := .jump 225 [29, 28, 27, 26, 25, 30, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7] }

theorem decompress_blk228_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_228 decompress_blk_228 = true := by
  decide +kernel

theorem decompress_blk228_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 228 decompress_blk_228 == some decompress_ir_228) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_229 : List (BitVec 8) :=
  [0x09#8, 0x00#8, 0x40#8, 0xf9#8, 0xf1#8, 0x03#8, 0x1b#8, 0x2a#8, 0xf5#8, 0x03#8, 0x18#8, 0x2a#8, 0xfb#8, 0x03#8, 0x19#8, 0x2a#8, 0x2a#8, 0x09#8, 0x40#8, 0xb9#8, 0x4a#8, 0x05#8, 0x00#8, 0x51#8, 0x04#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_229 : FnMachBlock :=
  { startOff := 5620,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 17#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 21#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 27#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 9#5) 0x8#64) },
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .b 0x10#64 } }

-- Block 229 (%0=x0, %1=x27, %2=x24, %3=x25, %4=x8, %5=x15, %6=x28, %7=x20, %8=x14, %9=x19, %10=x23, %11=x5, %12=x4, %13=x6, %14=x1, %15=x22, %16=x30, %17=x3, %18=x26)
@[expose] def decompress_ir_229 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .X64 false true 18,  -- %19
      .pure (.const32 0x0#32) [],  -- %20
      .pure .trunc64to32 [19],  -- %21
      .pure .or32 [1, 0],  -- %22
      .pure (.const32 0x0#32) [],  -- %23
      .pure .trunc64to32 [21],  -- %24
      .pure .or32 [1, 0],  -- %25
      .pure (.const32 0x0#32) [],  -- %26
      .pure .trunc64to32 [23],  -- %27
      .pure .or32 [1, 0],  -- %28
      .pure (.const64 0x8#64) [],  -- %29
      .pure .add64 [10, 0],  -- %30
      .load .W32 false false 0,  -- %31
      .pure (.const32 0x1#32) [],  -- %32
      .pure .sub32 [1, 0],  -- %33
      .pure .zext32to64 [0],  -- %34
      .pure .zext32to64 [9],  -- %35
      .pure .zext32to64 [13],  -- %36
      .pure .zext32to64 [8]  -- %37
    ],
    term := .jump 231 [3, 18, 37, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 2, 1, 0, 19, 35, 34] }

theorem decompress_blk229_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_229 decompress_blk_229 = true := by
  decide +kernel

theorem decompress_blk229_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 229 decompress_blk_229 == some decompress_ir_229) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_230 : List (BitVec 8) :=
  [0x08#8, 0x21#8, 0x00#8, 0x31#8, 0x4a#8, 0x05#8, 0x00#8, 0x51#8, 0x25#8, 0xf5#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_230 : FnMachBlock :=
  { startOff := 5648,
    insts := [
      { inst := .addSubImm .W32 .ADDS (.gpr 8#5) (.gpr 8#5) 8#12 false },
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .bCond .PL 0xfffffffffffffea4#64 } }

-- Block 230 (%0=x8, %1=x10, %2=x11, %3=x0, %4=x9, %5=x24, %6=x25, %7=x15, %8=x17, %9=x28, %10=x20, %11=x14, %12=x19, %13=x23, %14=x5, %15=x4, %16=x6, %17=x1, %18=x3, %19=x22, %20=x30, %21=x21, %22=x27, %23=x26)
@[expose] def decompress_ir_230 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [23],  -- %24
      .pure (.const32 0x8#32) [],  -- %25
      .pure .add32 [1, 0],  -- %26
      .pure .addFlags32 [2, 1],  -- %27
      .pure .trunc64to32 [26],  -- %28
      .pure (.const32 0x1#32) [],  -- %29
      .pure .sub32 [1, 0],  -- %30
      .pure .zext32to64 [4],  -- %31
      .pure .zext32to64 [1],  -- %32
      .pure .zext32to64 [6]  -- %33
    ],
    term := .condBr (.flags .PL 6) 212 [31, 2, 30, 28, 27, 25, 26, 15, 24, 23, 22, 21, 20, 19, 18, 17, 16, 10, 14, 13] 231 [1, 29, 30, 0, 26, 24, 23, 22, 21, 20, 19, 18, 17, 16, 14, 13, 15, 12, 25, 11, 10, 28, 27] }

theorem decompress_blk230_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_230 decompress_blk_230 = true := by
  decide +kernel

theorem decompress_blk230_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 230 decompress_blk_230 == some decompress_ir_230) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_231 : List (BitVec 8) :=
  [0x5f#8, 0x05#8, 0x00#8, 0x31#8, 0x00#8, 0x65#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_231 : FnMachBlock :=
  { startOff := 5660,
    insts := [
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0xca0#64 } }

-- Block 231 (%0=x10, %1=x9, %2=x0, %3=x8, %4=x15, %5=x28, %6=x20, %7=x14, %8=x19, %9=x23, %10=x5, %11=x4, %12=x6, %13=x1, %14=x22, %15=x30, %16=x3, %17=x21, %18=x17, %19=x27, %20=x26, %21=x24, %22=x25)
@[expose] def decompress_ir_231 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [22],  -- %23
      .pure (.const32 0x1#32) [],  -- %24
      .pure .add32 [1, 0],  -- %25
      .pure .addFlags32 [2, 1]  -- %26
    ],
    term := .condBr (.flags .EQ 0) 366 [22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6] 232 [25, 24, 23, 26, 5, 4, 22, 8, 21, 20, 19, 18, 17, 16, 15, 14, 13, 10, 12, 11, 9, 7, 6] }

theorem decompress_blk231_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_231 decompress_blk_231 = true := by
  decide +kernel

theorem decompress_blk231_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 231 decompress_blk_231 == some decompress_ir_231) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_232 : List (BitVec 8) :=
  [0x2c#8, 0x01#8, 0x40#8, 0xf9#8, 0x0b#8, 0x20#8, 0x40#8, 0xb9#8, 0x8d#8, 0x15#8, 0x40#8, 0x38#8, 0x2c#8, 0x01#8, 0x00#8, 0xf9#8, 0x0c#8, 0x41#8, 0x00#8, 0x11#8, 0xab#8, 0x21#8, 0x0b#8, 0x2a#8, 0x2d#8, 0x0d#8, 0x40#8, 0xb9#8, 0x0b#8, 0x30#8, 0x04#8, 0x29#8, 0xac#8, 0x05#8, 0x00#8, 0x31#8, 0x2a#8, 0x31#8, 0x01#8, 0x29#8, 0x23#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_232 : FnMachBlock :=
  { startOff := 5668,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 12#5) (.Offset (.gpr 9#5) 0x0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.gpr 0#5) 0x20#64) },
      { inst := .ldr .W32 .B8 false (.gpr 13#5) (.PostIndex (.gpr 12#5) 0x1#64) },
      { inst := .str .X64 (.gpr 12#5) (.Offset (.gpr 9#5) 0x0#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 12#5) (.gpr 8#5) 16#12 false },
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.gpr 13#5) (.gpr 11#5) .LSL 8 },
      { inst := .ldr .W32 .W32 false (.gpr 13#5) (.Offset (.gpr 9#5) 0xc#64) },
      { inst := .stp .W32 (.gpr 11#5) (.gpr 12#5) (.Offset (.gpr 0#5) 0x20#64) },
      { inst := .addSubImm .W32 .ADDS (.gpr 12#5) (.gpr 13#5) 1#12 false },
      { inst := .stp .W32 (.gpr 10#5) (.gpr 12#5) (.Offset (.gpr 9#5) 0x8#64) }
    ],
    term := some { inst := .bCond .CC 0xffffffffffffffc4#64 } }

-- Block 232 (%0=x9, %1=x0, %2=x8, %3=x10, %4=x24, %5=x25, %6=x15, %7=x17, %8=x28, %9=x20, %10=x14, %11=x19, %12=x23, %13=x5, %14=x4, %15=x6, %16=x1, %17=x3, %18=x22, %19=x30, %20=x21, %21=x27, %22=x26)
@[expose] def decompress_ir_232 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .X64 false true 22,  -- %23
      .pure (.const64 0x20#64) [],  -- %24
      .pure .add64 [23, 0],  -- %25
      .load .W32 false false 0,  -- %26
      .pure (.const64 0x1#64) [],  -- %27
      .pure .add64 [4, 0],  -- %28
      .load .B8 false false 5,  -- %29
      .store .X64 29 1,  -- effect
      .pure .trunc64to32 [27],  -- %30
      .pure (.const32 0x10#32) [],  -- %31
      .pure .add32 [1, 0],  -- %32
      .pure (.shl32Imm 8) [6],  -- %33
      .pure .or32 [4, 0],  -- %34
      .pure (.const64 0xc#64) [],  -- %35
      .pure .add64 [35, 0],  -- %36
      .load .W32 false false 0,  -- %37
      .pure .zext32to64 [3],  -- %38
      .pure .zext32to64 [6],  -- %39
      .pure (.shl64Imm 32) [0],  -- %40
      .pure .or64 [2, 0],  -- %41
      .pure (.const64 0x20#64) [],  -- %42
      .pure .add64 [41, 0],  -- %43
      .store .X64 0 2,  -- effect
      .pure (.const32 0x1#32) [],  -- %44
      .pure .add32 [7, 0],  -- %45
      .pure .addFlags32 [8, 1],  -- %46
      .pure .trunc64to32 [43],  -- %47
      .pure .zext32to64 [0],  -- %48
      .pure .zext32to64 [3],  -- %49
      .pure (.shl64Imm 32) [0],  -- %50
      .pure .or64 [2, 0],  -- %51
      .pure (.const64 0x8#64) [],  -- %52
      .pure .add64 [52, 0],  -- %53
      .store .X64 0 2,  -- effect
      .pure .zext32to64 [19],  -- %54
      .pure .zext32to64 [20]  -- %55
    ],
    term := .condBr (.flags .CC 9) 230 [53, 52, 1, 54, 55, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33] 233 [55, 53, 52, 0, 54, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33] }

theorem decompress_blk232_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_232 decompress_blk_232 = true := by
  decide +kernel

theorem decompress_blk232_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 232 decompress_blk_232 == some decompress_ir_232) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_233 : List (BitVec 8) :=
  [0x2c#8, 0x11#8, 0x40#8, 0xb9#8, 0x8c#8, 0x05#8, 0x00#8, 0x11#8, 0x2c#8, 0x11#8, 0x00#8, 0xb9#8, 0xed#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_233 : FnMachBlock :=
  { startOff := 5712,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 12#5) (.gpr 12#5) 1#12 false },
      { inst := .str .W32 (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) }
    ],
    term := some { inst := .b 0xffffffffffffffb4#64 } }

-- Block 233 (%0=x9, %1=x8, %2=x10, %3=x11, %4=x0, %5=x24, %6=x25, %7=x15, %8=x17, %9=x28, %10=x20, %11=x14, %12=x19, %13=x23, %14=x5, %15=x4, %16=x6, %17=x1, %18=x3, %19=x22, %20=x30, %21=x21, %22=x27, %23=x26)
@[expose] def decompress_ir_233 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x10#64) [],  -- %24
      .pure .add64 [24, 0],  -- %25
      .load .W32 false false 0,  -- %26
      .pure (.const32 0x1#32) [],  -- %27
      .pure .add32 [1, 0],  -- %28
      .pure (.const64 0x10#64) [],  -- %29
      .pure .add64 [29, 0],  -- %30
      .store .W32 0 2  -- effect
    ],
    term := .jump 230 [29, 28, 27, 26, 30, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7] }

theorem decompress_blk233_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_233 decompress_blk_233 = true := by
  decide +kernel

theorem decompress_blk233_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 233 decompress_blk_233 == some decompress_ir_233) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_234 : List (BitVec 8) :=
  [0x09#8, 0x00#8, 0x40#8, 0xf9#8, 0x2a#8, 0x09#8, 0x40#8, 0xb9#8, 0x4a#8, 0x05#8, 0x00#8, 0x51#8, 0x04#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_234 : FnMachBlock :=
  { startOff := 5728,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 9#5) 0x8#64) },
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .b 0x10#64 } }

-- Block 234 (%0=x0, %1=x8, %2=x7, %3=x26, %4=x3, %5=x19, %6=x6, %7=x24, %8=x4, %9=x15, %10=x20, %11=x5, %12=x23, %13=x25, %14=x28, %15=x2, %16=x16, %17=x27, %18=x18, %19=x21, %20=x17, %21=x22, %22=x30, %23=x14, %24=x1)
@[expose] def decompress_ir_234 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .X64 false true 24,  -- %25
      .pure (.const64 0x8#64) [],  -- %26
      .pure .add64 [1, 0],  -- %27
      .load .W32 false false 0,  -- %28
      .pure (.const32 0x1#32) [],  -- %29
      .pure .sub32 [1, 0],  -- %30
      .pure .zext32to64 [0]  -- %31
    ],
    term := .jump 236 [0, 6, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7] }

theorem decompress_blk234_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_234 decompress_blk_234 = true := by
  decide +kernel

theorem decompress_blk234_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 234 decompress_blk_234 == some decompress_ir_234) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_235 : List (BitVec 8) :=
  [0x08#8, 0x21#8, 0x00#8, 0x31#8, 0x4a#8, 0x05#8, 0x00#8, 0x51#8, 0x65#8, 0xee#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_235 : FnMachBlock :=
  { startOff := 5744,
    insts := [
      { inst := .addSubImm .W32 .ADDS (.gpr 8#5) (.gpr 8#5) 8#12 false },
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .bCond .PL 0xfffffffffffffdcc#64 } }

-- Block 235 (%0=x8, %1=x10, %2=x11, %3=x0, %4=x26, %5=x3, %6=x19, %7=x6, %8=x24, %9=x4, %10=x15, %11=x20, %12=x5, %13=x23, %14=x25, %15=x28, %16=x7, %17=x2, %18=x16, %19=x27, %20=x18, %21=x21, %22=x17, %23=x9, %24=x22, %25=x30, %26=x14, %27=x1)
@[expose] def decompress_ir_235 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [27],  -- %28
      .pure (.const32 0x8#32) [],  -- %29
      .pure .add32 [1, 0],  -- %30
      .pure .addFlags32 [2, 1],  -- %31
      .pure .trunc64to32 [30],  -- %32
      .pure (.const32 0x1#32) [],  -- %33
      .pure .sub32 [1, 0],  -- %34
      .pure .zext32to64 [4],  -- %35
      .pure .zext32to64 [1],  -- %36
      .pure .zext32to64 [6]  -- %37
    ],
    term := .condBr (.flags .PL 6) 208 [35, 2, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 13, 12, 11, 10] 236 [1, 14, 34, 0, 21, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 20, 19, 18, 17, 16, 15, 13, 12, 11, 10] }

theorem decompress_blk235_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_235 decompress_blk_235 = true := by
  decide +kernel

theorem decompress_blk235_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 235 decompress_blk_235 == some decompress_ir_235) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_236 : List (BitVec 8) :=
  [0x5f#8, 0x05#8, 0x00#8, 0x31#8, 0x00#8, 0xc1#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_236 : FnMachBlock :=
  { startOff := 5756,
    insts := [
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0x1820#64 } }

-- Block 236 (%0=x10, %1=x9, %2=x0, %3=x8, %4=x7, %5=x26, %6=x3, %7=x19, %8=x6, %9=x24, %10=x4, %11=x15, %12=x20, %13=x5, %14=x23, %15=x25, %16=x28, %17=x2, %18=x16, %19=x27, %20=x18, %21=x21, %22=x17, %23=x22, %24=x30, %25=x14, %26=x1)
@[expose] def decompress_ir_236 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [26],  -- %27
      .pure (.const32 0x1#32) [],  -- %28
      .pure .add32 [1, 0],  -- %29
      .pure .addFlags32 [2, 1]  -- %30
    ],
    term := .condBr (.flags .EQ 0) 471 [26, 25, 24, 7, 22, 6, 18, 19, 23, 10, 13, 9, 14, 17, 8, 16, 12, 11, 21, 5, 20, 15, 4] 237 [29, 28, 27, 30, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 26, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk236_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_236 decompress_blk_236 = true := by
  decide +kernel

theorem decompress_blk236_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 236 decompress_blk_236 == some decompress_ir_236) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_237 : List (BitVec 8) :=
  [0x2c#8, 0x01#8, 0x40#8, 0xf9#8, 0x0b#8, 0x20#8, 0x40#8, 0xb9#8, 0x8d#8, 0x15#8, 0x40#8, 0x38#8, 0x2c#8, 0x01#8, 0x00#8, 0xf9#8, 0x0c#8, 0x41#8, 0x00#8, 0x11#8, 0xab#8, 0x21#8, 0x0b#8, 0x2a#8, 0x2d#8, 0x0d#8, 0x40#8, 0xb9#8, 0x0b#8, 0x30#8, 0x04#8, 0x29#8, 0xac#8, 0x05#8, 0x00#8, 0x31#8, 0x2a#8, 0x31#8, 0x01#8, 0x29#8, 0x23#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_237 : FnMachBlock :=
  { startOff := 5764,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 12#5) (.Offset (.gpr 9#5) 0x0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.gpr 0#5) 0x20#64) },
      { inst := .ldr .W32 .B8 false (.gpr 13#5) (.PostIndex (.gpr 12#5) 0x1#64) },
      { inst := .str .X64 (.gpr 12#5) (.Offset (.gpr 9#5) 0x0#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 12#5) (.gpr 8#5) 16#12 false },
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.gpr 13#5) (.gpr 11#5) .LSL 8 },
      { inst := .ldr .W32 .W32 false (.gpr 13#5) (.Offset (.gpr 9#5) 0xc#64) },
      { inst := .stp .W32 (.gpr 11#5) (.gpr 12#5) (.Offset (.gpr 0#5) 0x20#64) },
      { inst := .addSubImm .W32 .ADDS (.gpr 12#5) (.gpr 13#5) 1#12 false },
      { inst := .stp .W32 (.gpr 10#5) (.gpr 12#5) (.Offset (.gpr 9#5) 0x8#64) }
    ],
    term := some { inst := .bCond .CC 0xffffffffffffffc4#64 } }

-- Block 237 (%0=x9, %1=x0, %2=x8, %3=x10, %4=x26, %5=x3, %6=x19, %7=x6, %8=x24, %9=x4, %10=x15, %11=x20, %12=x5, %13=x23, %14=x25, %15=x28, %16=x7, %17=x2, %18=x16, %19=x27, %20=x18, %21=x21, %22=x17, %23=x22, %24=x30, %25=x14, %26=x1)
@[expose] def decompress_ir_237 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .X64 false true 26,  -- %27
      .pure (.const64 0x20#64) [],  -- %28
      .pure .add64 [27, 0],  -- %29
      .load .W32 false false 0,  -- %30
      .pure (.const64 0x1#64) [],  -- %31
      .pure .add64 [4, 0],  -- %32
      .load .B8 false false 5,  -- %33
      .store .X64 33 1,  -- effect
      .pure .trunc64to32 [31],  -- %34
      .pure (.const32 0x10#32) [],  -- %35
      .pure .add32 [1, 0],  -- %36
      .pure (.shl32Imm 8) [6],  -- %37
      .pure .or32 [4, 0],  -- %38
      .pure (.const64 0xc#64) [],  -- %39
      .pure .add64 [39, 0],  -- %40
      .load .W32 false false 0,  -- %41
      .pure .zext32to64 [3],  -- %42
      .pure .zext32to64 [6],  -- %43
      .pure (.shl64Imm 32) [0],  -- %44
      .pure .or64 [2, 0],  -- %45
      .pure (.const64 0x20#64) [],  -- %46
      .pure .add64 [45, 0],  -- %47
      .store .X64 0 2,  -- effect
      .pure (.const32 0x1#32) [],  -- %48
      .pure .add32 [7, 0],  -- %49
      .pure .addFlags32 [8, 1],  -- %50
      .pure .trunc64to32 [47],  -- %51
      .pure .zext32to64 [0],  -- %52
      .pure .zext32to64 [3],  -- %53
      .pure (.shl64Imm 32) [0],  -- %54
      .pure .or64 [2, 0],  -- %55
      .pure (.const64 0x8#64) [],  -- %56
      .pure .add64 [56, 0],  -- %57
      .store .X64 0 2,  -- effect
      .pure .zext32to64 [19],  -- %58
      .pure .zext32to64 [20]  -- %59
    ],
    term := .condBr (.flags .CC 9) 235 [57, 56, 1, 58, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 59, 36, 35, 34, 33] 238 [59, 57, 56, 0, 58, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33] }

theorem decompress_blk237_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_237 decompress_blk_237 = true := by
  decide +kernel

theorem decompress_blk237_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 237 decompress_blk_237 == some decompress_ir_237) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_238 : List (BitVec 8) :=
  [0x2c#8, 0x11#8, 0x40#8, 0xb9#8, 0x8c#8, 0x05#8, 0x00#8, 0x11#8, 0x2c#8, 0x11#8, 0x00#8, 0xb9#8, 0xed#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_238 : FnMachBlock :=
  { startOff := 5808,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 12#5) (.gpr 12#5) 1#12 false },
      { inst := .str .W32 (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) }
    ],
    term := some { inst := .b 0xffffffffffffffb4#64 } }

-- Block 238 (%0=x9, %1=x8, %2=x10, %3=x11, %4=x0, %5=x26, %6=x3, %7=x19, %8=x6, %9=x24, %10=x4, %11=x15, %12=x20, %13=x5, %14=x23, %15=x25, %16=x28, %17=x7, %18=x2, %19=x16, %20=x27, %21=x18, %22=x21, %23=x17, %24=x22, %25=x30, %26=x14, %27=x1)
@[expose] def decompress_ir_238 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x10#64) [],  -- %28
      .pure .add64 [28, 0],  -- %29
      .load .W32 false false 0,  -- %30
      .pure (.const32 0x1#32) [],  -- %31
      .pure .add32 [1, 0],  -- %32
      .pure (.const64 0x10#64) [],  -- %33
      .pure .add64 [33, 0],  -- %34
      .store .W32 0 2  -- effect
    ],
    term := .jump 235 [33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 34, 10, 9, 8, 7] }

theorem decompress_blk238_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_238 decompress_blk_238 = true := by
  decide +kernel

theorem decompress_blk238_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 238 decompress_blk_238 == some decompress_ir_238) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_239 : List (BitVec 8) :=
  [0x09#8, 0x00#8, 0x40#8, 0xf9#8, 0x2a#8, 0x09#8, 0x40#8, 0xb9#8, 0x4a#8, 0x05#8, 0x00#8, 0x51#8, 0x04#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_239 : FnMachBlock :=
  { startOff := 5824,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 9#5) 0x8#64) },
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .b 0x10#64 } }

-- Block 239 (%0=x0, %1=x8, %2=x7, %3=x26, %4=x3, %5=x22, %6=x6, %7=x30, %8=x20, %9=x15, %10=x19, %11=x18, %12=x2, %13=x21, %14=x28, %15=x5, %16=x17, %17=x23, %18=x16, %19=x27, %20=x24, %21=x14, %22=x4, %23=x25, %24=x1)
@[expose] def decompress_ir_239 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .X64 false true 24,  -- %25
      .pure (.const64 0x8#64) [],  -- %26
      .pure .add64 [1, 0],  -- %27
      .load .W32 false false 0,  -- %28
      .pure (.const32 0x1#32) [],  -- %29
      .pure .sub32 [1, 0],  -- %30
      .pure .zext32to64 [0]  -- %31
    ],
    term := .jump 241 [0, 6, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7] }

theorem decompress_blk239_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_239 decompress_blk_239 = true := by
  decide +kernel

theorem decompress_blk239_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 239 decompress_blk_239 == some decompress_ir_239) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_240 : List (BitVec 8) :=
  [0x08#8, 0x21#8, 0x00#8, 0x31#8, 0x4a#8, 0x05#8, 0x00#8, 0x51#8, 0xe5#8, 0xe9#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_240 : FnMachBlock :=
  { startOff := 5840,
    insts := [
      { inst := .addSubImm .W32 .ADDS (.gpr 8#5) (.gpr 8#5) 8#12 false },
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .bCond .PL 0xfffffffffffffd3c#64 } }

-- Block 240 (%0=x8, %1=x10, %2=x11, %3=x7, %4=x0, %5=x9, %6=x26, %7=x3, %8=x22, %9=x6, %10=x30, %11=x20, %12=x15, %13=x19, %14=x18, %15=x2, %16=x21, %17=x28, %18=x5, %19=x17, %20=x23, %21=x16, %22=x27, %23=x24, %24=x14, %25=x4, %26=x25, %27=x1)
@[expose] def decompress_ir_240 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [27],  -- %28
      .pure (.const32 0x8#32) [],  -- %29
      .pure .add32 [1, 0],  -- %30
      .pure .addFlags32 [2, 1],  -- %31
      .pure .trunc64to32 [30],  -- %32
      .pure (.const32 0x1#32) [],  -- %33
      .pure .sub32 [1, 0],  -- %34
      .pure .zext32to64 [4],  -- %35
      .pure .zext32to64 [1],  -- %36
      .pure .zext32to64 [6]  -- %37
    ],
    term := .condBr (.flags .PL 6) 205 [35, 2, 34, 33, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10] 241 [1, 32, 33, 0, 34, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10] }

theorem decompress_blk240_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_240 decompress_blk_240 = true := by
  decide +kernel

theorem decompress_blk240_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 240 decompress_blk_240 == some decompress_ir_240) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_241 : List (BitVec 8) :=
  [0x5f#8, 0x05#8, 0x00#8, 0x31#8, 0x00#8, 0xbe#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_241 : FnMachBlock :=
  { startOff := 5852,
    insts := [
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0x17c0#64 } }

-- Block 241 (%0=x10, %1=x9, %2=x0, %3=x8, %4=x7, %5=x26, %6=x3, %7=x22, %8=x6, %9=x30, %10=x20, %11=x15, %12=x19, %13=x18, %14=x2, %15=x21, %16=x28, %17=x5, %18=x17, %19=x23, %20=x16, %21=x27, %22=x24, %23=x14, %24=x4, %25=x25, %26=x1)
@[expose] def decompress_ir_241 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [26],  -- %27
      .pure (.const32 0x1#32) [],  -- %28
      .pure .add32 [1, 0],  -- %29
      .pure .addFlags32 [2, 1]  -- %30
    ],
    term := .condBr (.flags .EQ 0) 471 [26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] 242 [29, 28, 27, 30, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk241_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_241 decompress_blk_241 = true := by
  decide +kernel

theorem decompress_blk241_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 241 decompress_blk_241 == some decompress_ir_241) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_242 : List (BitVec 8) :=
  [0x2c#8, 0x01#8, 0x40#8, 0xf9#8, 0x0b#8, 0x20#8, 0x40#8, 0xb9#8, 0x8d#8, 0x15#8, 0x40#8, 0x38#8, 0x2c#8, 0x01#8, 0x00#8, 0xf9#8, 0x0c#8, 0x41#8, 0x00#8, 0x11#8, 0xab#8, 0x21#8, 0x0b#8, 0x2a#8, 0x2d#8, 0x0d#8, 0x40#8, 0xb9#8, 0x0b#8, 0x30#8, 0x04#8, 0x29#8, 0xac#8, 0x05#8, 0x00#8, 0x31#8, 0x2a#8, 0x31#8, 0x01#8, 0x29#8, 0x23#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_242 : FnMachBlock :=
  { startOff := 5860,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 12#5) (.Offset (.gpr 9#5) 0x0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.gpr 0#5) 0x20#64) },
      { inst := .ldr .W32 .B8 false (.gpr 13#5) (.PostIndex (.gpr 12#5) 0x1#64) },
      { inst := .str .X64 (.gpr 12#5) (.Offset (.gpr 9#5) 0x0#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 12#5) (.gpr 8#5) 16#12 false },
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.gpr 13#5) (.gpr 11#5) .LSL 8 },
      { inst := .ldr .W32 .W32 false (.gpr 13#5) (.Offset (.gpr 9#5) 0xc#64) },
      { inst := .stp .W32 (.gpr 11#5) (.gpr 12#5) (.Offset (.gpr 0#5) 0x20#64) },
      { inst := .addSubImm .W32 .ADDS (.gpr 12#5) (.gpr 13#5) 1#12 false },
      { inst := .stp .W32 (.gpr 10#5) (.gpr 12#5) (.Offset (.gpr 9#5) 0x8#64) }
    ],
    term := some { inst := .bCond .CC 0xffffffffffffffc4#64 } }

-- Block 242 (%0=x9, %1=x0, %2=x8, %3=x10, %4=x7, %5=x26, %6=x3, %7=x22, %8=x6, %9=x30, %10=x20, %11=x15, %12=x19, %13=x18, %14=x2, %15=x21, %16=x28, %17=x5, %18=x17, %19=x23, %20=x16, %21=x27, %22=x24, %23=x14, %24=x4, %25=x25, %26=x1)
@[expose] def decompress_ir_242 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .X64 false true 26,  -- %27
      .pure (.const64 0x20#64) [],  -- %28
      .pure .add64 [27, 0],  -- %29
      .load .W32 false false 0,  -- %30
      .pure (.const64 0x1#64) [],  -- %31
      .pure .add64 [4, 0],  -- %32
      .load .B8 false false 5,  -- %33
      .store .X64 33 1,  -- effect
      .pure .trunc64to32 [31],  -- %34
      .pure (.const32 0x10#32) [],  -- %35
      .pure .add32 [1, 0],  -- %36
      .pure (.shl32Imm 8) [6],  -- %37
      .pure .or32 [4, 0],  -- %38
      .pure (.const64 0xc#64) [],  -- %39
      .pure .add64 [39, 0],  -- %40
      .load .W32 false false 0,  -- %41
      .pure .zext32to64 [3],  -- %42
      .pure .zext32to64 [6],  -- %43
      .pure (.shl64Imm 32) [0],  -- %44
      .pure .or64 [2, 0],  -- %45
      .pure (.const64 0x20#64) [],  -- %46
      .pure .add64 [45, 0],  -- %47
      .store .X64 0 2,  -- effect
      .pure (.const32 0x1#32) [],  -- %48
      .pure .add32 [7, 0],  -- %49
      .pure .addFlags32 [8, 1],  -- %50
      .pure .trunc64to32 [47],  -- %51
      .pure .zext32to64 [0],  -- %52
      .pure .zext32to64 [3],  -- %53
      .pure (.shl64Imm 32) [0],  -- %54
      .pure .or64 [2, 0],  -- %55
      .pure (.const64 0x8#64) [],  -- %56
      .pure .add64 [56, 0],  -- %57
      .store .X64 0 2,  -- effect
      .pure .zext32to64 [19],  -- %58
      .pure .zext32to64 [20]  -- %59
    ],
    term := .condBr (.flags .CC 9) 240 [57, 56, 1, 55, 58, 59, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33] 243 [59, 57, 56, 0, 55, 58, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33] }

theorem decompress_blk242_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_242 decompress_blk_242 = true := by
  decide +kernel

theorem decompress_blk242_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 242 decompress_blk_242 == some decompress_ir_242) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_243 : List (BitVec 8) :=
  [0x2c#8, 0x11#8, 0x40#8, 0xb9#8, 0x8c#8, 0x05#8, 0x00#8, 0x11#8, 0x2c#8, 0x11#8, 0x00#8, 0xb9#8, 0xed#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_243 : FnMachBlock :=
  { startOff := 5904,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 12#5) (.gpr 12#5) 1#12 false },
      { inst := .str .W32 (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) }
    ],
    term := some { inst := .b 0xffffffffffffffb4#64 } }

-- Block 243 (%0=x9, %1=x8, %2=x10, %3=x11, %4=x7, %5=x0, %6=x26, %7=x3, %8=x22, %9=x6, %10=x30, %11=x20, %12=x15, %13=x19, %14=x18, %15=x2, %16=x21, %17=x28, %18=x5, %19=x17, %20=x23, %21=x16, %22=x27, %23=x24, %24=x14, %25=x4, %26=x25, %27=x1)
@[expose] def decompress_ir_243 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x10#64) [],  -- %28
      .pure .add64 [28, 0],  -- %29
      .load .W32 false false 0,  -- %30
      .pure (.const32 0x1#32) [],  -- %31
      .pure .add32 [1, 0],  -- %32
      .pure (.const64 0x10#64) [],  -- %33
      .pure .add64 [33, 0],  -- %34
      .store .W32 0 2  -- effect
    ],
    term := .jump 240 [33, 32, 31, 30, 29, 34, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7] }

theorem decompress_blk243_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_243 decompress_blk_243 = true := by
  decide +kernel

theorem decompress_blk243_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 243 decompress_blk_243 == some decompress_ir_243) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_244 : List (BitVec 8) :=
  [0x09#8, 0x00#8, 0x40#8, 0xf9#8, 0xf1#8, 0x03#8, 0x1b#8, 0x2a#8, 0xf5#8, 0x03#8, 0x18#8, 0x2a#8, 0xf2#8, 0x03#8, 0x0f#8, 0x2a#8, 0xfb#8, 0x03#8, 0x19#8, 0x2a#8, 0xf0#8, 0x03#8, 0x13#8, 0x2a#8, 0x2a#8, 0x09#8, 0x40#8, 0xb9#8, 0xe2#8, 0x03#8, 0x1c#8, 0xaa#8, 0xe7#8, 0x03#8, 0x14#8, 0x2a#8, 0xfc#8, 0x03#8, 0x0e#8, 0x2a#8, 0xf9#8, 0x03#8, 0x17#8, 0xaa#8, 0xf7#8, 0x03#8, 0x05#8, 0x2a#8, 0xaf#8, 0xd3#8, 0x7a#8, 0x29#8, 0xe5#8, 0x03#8, 0x04#8, 0xaa#8, 0xe4#8, 0x03#8, 0x06#8, 0xaa#8, 0xf8#8, 0x03#8, 0x01#8, 0x2a#8, 0xb3#8, 0x1b#8, 0x7c#8, 0xa9#8, 0xba#8, 0x03#8, 0x5f#8, 0xb8#8, 0xae#8, 0x07#8, 0x7e#8, 0xa9#8, 0x4a#8, 0x05#8, 0x00#8, 0x51#8, 0x04#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_244 : FnMachBlock :=
  { startOff := 5920,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 17#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 21#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 18#5) (.xzr) (.gpr 15#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 27#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 16#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 9#5) 0x8#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 7#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 28#5) (.xzr) (.gpr 14#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 25#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 23#5) (.xzr) (.gpr 5#5) .LSL 0 },
      { inst := .ldp .W32 false (.gpr 15#5) (.gpr 20#5) (.Offset (.gpr 29#5) 0xffffffffffffffd4#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 5#5) (.xzr) (.gpr 4#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 4#5) (.xzr) (.gpr 6#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 24#5) (.xzr) (.gpr 1#5) .LSL 0 },
      { inst := .ldp .W64 false (.gpr 19#5) (.gpr 6#5) (.Offset (.gpr 29#5) 0xffffffffffffffc0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 26#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff0#64) },
      { inst := .ldp .W64 false (.gpr 14#5) (.gpr 1#5) (.Offset (.gpr 29#5) 0xffffffffffffffe0#64) },
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .b 0x10#64 } }

-- Block 244 (%0=x0, %1=x27, %2=x24, %3=x15, %4=x25, %5=x19, %6=x28, %7=x20, %8=x14, %9=x23, %10=x5, %11=x4, %12=x6, %13=x1, %14=x8, %15=x3, %16=x22, %17=x30)
@[expose] def decompress_ir_244 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .X64 false true 17,  -- %18
      .pure (.const32 0x0#32) [],  -- %19
      .pure .trunc64to32 [18],  -- %20
      .pure .or32 [1, 0],  -- %21
      .pure (.const32 0x0#32) [],  -- %22
      .pure .trunc64to32 [20],  -- %23
      .pure .or32 [1, 0],  -- %24
      .pure (.const32 0x0#32) [],  -- %25
      .pure .trunc64to32 [22],  -- %26
      .pure .or32 [1, 0],  -- %27
      .pure (.const32 0x0#32) [],  -- %28
      .pure .trunc64to32 [24],  -- %29
      .pure .or32 [1, 0],  -- %30
      .pure (.const32 0x0#32) [],  -- %31
      .pure .trunc64to32 [26],  -- %32
      .pure .or32 [1, 0],  -- %33
      .pure (.const64 0x8#64) [],  -- %34
      .pure .add64 [16, 0],  -- %35
      .load .W32 false false 0,  -- %36
      .pure (.const64 0x0#64) [],  -- %37
      .pure .or64 [0, 31],  -- %38
      .pure (.const32 0x0#32) [],  -- %39
      .pure .trunc64to32 [32],  -- %40
      .pure .or32 [1, 0],  -- %41
      .pure (.const32 0x0#32) [],  -- %42
      .pure .trunc64to32 [34],  -- %43
      .pure .or32 [1, 0],  -- %44
      .pure (.const64 0x0#64) [],  -- %45
      .pure .or64 [0, 36],  -- %46
      .pure (.const32 0x0#32) [],  -- %47
      .pure .trunc64to32 [37],  -- %48
      .pure .or32 [1, 0],  -- %49
      .pure (.allocaAddr 0 136) [],  -- %50
      .pure (.const64 0xffffffffffffffd4#64) [],  -- %51
      .pure .add64 [1, 0],  -- %52
      .load .X64 false true 0,  -- %53
      .pure .trunc64to32 [0],  -- %54
      .pure (.lsr64Imm 32) [1],  -- %55
      .pure .trunc64to32 [0],  -- %56
      .pure (.const64 0x0#64) [],  -- %57
      .pure .or64 [0, 46],  -- %58
      .pure (.const64 0x0#64) [],  -- %59
      .pure .or64 [0, 47],  -- %60
      .pure (.const32 0x0#32) [],  -- %61
      .pure .trunc64to32 [48],  -- %62
      .pure .or32 [1, 0],  -- %63
      .pure (.allocaAddr 0 136) [],  -- %64
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %65
      .pure .add64 [1, 0],  -- %66
      .loadPair64 0,  -- %67..%68
      .pure (.allocaAddr 0 136) [],  -- %69
      .pure (.const64 0xfffffffffffffff0#64) [],  -- %70
      .pure .add64 [1, 0],  -- %71
      .load .W32 false false 0,  -- %72
      .pure (.allocaAddr 0 136) [],  -- %73
      .pure (.const64 0xffffffffffffffe0#64) [],  -- %74
      .pure .add64 [1, 0],  -- %75
      .loadPair64 0,  -- %76..%77
      .pure (.const32 0x1#32) [],  -- %78
      .pure .sub32 [42, 0],  -- %79
      .pure .zext32to64 [0],  -- %80
      .pure .zext32to64 [39],  -- %81
      .pure .zext32to64 [9],  -- %82
      .pure .zext32to64 [26],  -- %83
      .pure .zext32to64 [29],  -- %84
      .pure .zext32to64 [57],  -- %85
      .pure .zext32to64 [61],  -- %86
      .pure .zext32to64 [42],  -- %87
      .pure .zext32to64 [66],  -- %88
      .pure .zext32to64 [39],  -- %89
      .pure .zext32to64 [56],  -- %90
      .pure .zext32to64 [60],  -- %91
      .pure .zext32to64 [28]  -- %92
    ],
    term := .jump 246 [12, 74, 92, 78, 11, 10, 77, 76, 24, 75, 9, 8, 25, 7, 54, 6, 5, 34, 4, 3, 2, 1, 0, 16, 32, 46, 15] }

theorem decompress_blk244_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_244 decompress_blk_244 = true := by
  decide +kernel

theorem decompress_blk244_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 244 decompress_blk_244 == some decompress_ir_244) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_245 : List (BitVec 8) :=
  [0x08#8, 0x21#8, 0x00#8, 0x31#8, 0x4a#8, 0x05#8, 0x00#8, 0x51#8, 0x45#8, 0xe3#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_245 : FnMachBlock :=
  { startOff := 6004,
    insts := [
      { inst := .addSubImm .W32 .ADDS (.gpr 8#5) (.gpr 8#5) 8#12 false },
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .bCond .PL 0xfffffffffffffc68#64 } }

-- Block 245 (%0=x8, %1=x10, %2=x11, %3=x7, %4=x0, %5=x9, %6=x26, %7=x3, %8=x22, %9=x6, %10=x30, %11=x20, %12=x15, %13=x19, %14=x18, %15=x2, %16=x21, %17=x28, %18=x5, %19=x17, %20=x23, %21=x16, %22=x27, %23=x24, %24=x14, %25=x4, %26=x25, %27=x1)
@[expose] def decompress_ir_245 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [27],  -- %28
      .pure (.const32 0x8#32) [],  -- %29
      .pure .add32 [1, 0],  -- %30
      .pure .addFlags32 [2, 1],  -- %31
      .pure .trunc64to32 [30],  -- %32
      .pure (.const32 0x1#32) [],  -- %33
      .pure .sub32 [1, 0],  -- %34
      .pure .zext32to64 [4],  -- %35
      .pure .zext32to64 [1],  -- %36
      .pure .zext32to64 [6]  -- %37
    ],
    term := .condBr (.flags .PL 6) 202 [35, 2, 34, 33, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10] 246 [1, 32, 33, 0, 34, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10] }

theorem decompress_blk245_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_245 decompress_blk_245 = true := by
  decide +kernel

theorem decompress_blk245_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 245 decompress_blk_245 == some decompress_ir_245) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_246 : List (BitVec 8) :=
  [0x5f#8, 0x05#8, 0x00#8, 0x31#8, 0xe0#8, 0xb8#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_246 : FnMachBlock :=
  { startOff := 6016,
    insts := [
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0x171c#64 } }

-- Block 246 (%0=x10, %1=x9, %2=x0, %3=x8, %4=x7, %5=x26, %6=x3, %7=x22, %8=x6, %9=x30, %10=x20, %11=x15, %12=x19, %13=x18, %14=x2, %15=x21, %16=x28, %17=x5, %18=x17, %19=x23, %20=x16, %21=x27, %22=x24, %23=x14, %24=x4, %25=x25, %26=x1)
@[expose] def decompress_ir_246 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [26],  -- %27
      .pure (.const32 0x1#32) [],  -- %28
      .pure .add32 [1, 0],  -- %29
      .pure .addFlags32 [2, 1]  -- %30
    ],
    term := .condBr (.flags .EQ 0) 471 [26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] 247 [29, 28, 27, 30, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk246_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_246 decompress_blk_246 = true := by
  decide +kernel

theorem decompress_blk246_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 246 decompress_blk_246 == some decompress_ir_246) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_247 : List (BitVec 8) :=
  [0x2c#8, 0x01#8, 0x40#8, 0xf9#8, 0x0b#8, 0x20#8, 0x40#8, 0xb9#8, 0x8d#8, 0x15#8, 0x40#8, 0x38#8, 0x2c#8, 0x01#8, 0x00#8, 0xf9#8, 0x0c#8, 0x41#8, 0x00#8, 0x11#8, 0xab#8, 0x21#8, 0x0b#8, 0x2a#8, 0x2d#8, 0x0d#8, 0x40#8, 0xb9#8, 0x0b#8, 0x30#8, 0x04#8, 0x29#8, 0xac#8, 0x05#8, 0x00#8, 0x31#8, 0x2a#8, 0x31#8, 0x01#8, 0x29#8, 0x23#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_247 : FnMachBlock :=
  { startOff := 6024,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 12#5) (.Offset (.gpr 9#5) 0x0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.gpr 0#5) 0x20#64) },
      { inst := .ldr .W32 .B8 false (.gpr 13#5) (.PostIndex (.gpr 12#5) 0x1#64) },
      { inst := .str .X64 (.gpr 12#5) (.Offset (.gpr 9#5) 0x0#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 12#5) (.gpr 8#5) 16#12 false },
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.gpr 13#5) (.gpr 11#5) .LSL 8 },
      { inst := .ldr .W32 .W32 false (.gpr 13#5) (.Offset (.gpr 9#5) 0xc#64) },
      { inst := .stp .W32 (.gpr 11#5) (.gpr 12#5) (.Offset (.gpr 0#5) 0x20#64) },
      { inst := .addSubImm .W32 .ADDS (.gpr 12#5) (.gpr 13#5) 1#12 false },
      { inst := .stp .W32 (.gpr 10#5) (.gpr 12#5) (.Offset (.gpr 9#5) 0x8#64) }
    ],
    term := some { inst := .bCond .CC 0xffffffffffffffc4#64 } }

-- Block 247 (%0=x9, %1=x0, %2=x8, %3=x10, %4=x7, %5=x26, %6=x3, %7=x22, %8=x6, %9=x30, %10=x20, %11=x15, %12=x19, %13=x18, %14=x2, %15=x21, %16=x28, %17=x5, %18=x17, %19=x23, %20=x16, %21=x27, %22=x24, %23=x14, %24=x4, %25=x25, %26=x1)
@[expose] def decompress_ir_247 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .X64 false true 26,  -- %27
      .pure (.const64 0x20#64) [],  -- %28
      .pure .add64 [27, 0],  -- %29
      .load .W32 false false 0,  -- %30
      .pure (.const64 0x1#64) [],  -- %31
      .pure .add64 [4, 0],  -- %32
      .load .B8 false false 5,  -- %33
      .store .X64 33 1,  -- effect
      .pure .trunc64to32 [31],  -- %34
      .pure (.const32 0x10#32) [],  -- %35
      .pure .add32 [1, 0],  -- %36
      .pure (.shl32Imm 8) [6],  -- %37
      .pure .or32 [4, 0],  -- %38
      .pure (.const64 0xc#64) [],  -- %39
      .pure .add64 [39, 0],  -- %40
      .load .W32 false false 0,  -- %41
      .pure .zext32to64 [3],  -- %42
      .pure .zext32to64 [6],  -- %43
      .pure (.shl64Imm 32) [0],  -- %44
      .pure .or64 [2, 0],  -- %45
      .pure (.const64 0x20#64) [],  -- %46
      .pure .add64 [45, 0],  -- %47
      .store .X64 0 2,  -- effect
      .pure (.const32 0x1#32) [],  -- %48
      .pure .add32 [7, 0],  -- %49
      .pure .addFlags32 [8, 1],  -- %50
      .pure .trunc64to32 [47],  -- %51
      .pure .zext32to64 [0],  -- %52
      .pure .zext32to64 [3],  -- %53
      .pure (.shl64Imm 32) [0],  -- %54
      .pure .or64 [2, 0],  -- %55
      .pure (.const64 0x8#64) [],  -- %56
      .pure .add64 [56, 0],  -- %57
      .store .X64 0 2,  -- effect
      .pure .zext32to64 [19],  -- %58
      .pure .zext32to64 [20]  -- %59
    ],
    term := .condBr (.flags .CC 9) 245 [57, 56, 1, 55, 58, 59, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33] 248 [59, 57, 56, 0, 55, 58, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33] }

theorem decompress_blk247_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_247 decompress_blk_247 = true := by
  decide +kernel

theorem decompress_blk247_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 247 decompress_blk_247 == some decompress_ir_247) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_248 : List (BitVec 8) :=
  [0x2c#8, 0x11#8, 0x40#8, 0xb9#8, 0x8c#8, 0x05#8, 0x00#8, 0x11#8, 0x2c#8, 0x11#8, 0x00#8, 0xb9#8, 0xed#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_248 : FnMachBlock :=
  { startOff := 6068,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 12#5) (.gpr 12#5) 1#12 false },
      { inst := .str .W32 (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) }
    ],
    term := some { inst := .b 0xffffffffffffffb4#64 } }

-- Block 248 (%0=x9, %1=x8, %2=x10, %3=x11, %4=x7, %5=x0, %6=x26, %7=x3, %8=x22, %9=x6, %10=x30, %11=x20, %12=x15, %13=x19, %14=x18, %15=x2, %16=x21, %17=x28, %18=x5, %19=x17, %20=x23, %21=x16, %22=x27, %23=x24, %24=x14, %25=x4, %26=x25, %27=x1)
@[expose] def decompress_ir_248 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x10#64) [],  -- %28
      .pure .add64 [28, 0],  -- %29
      .load .W32 false false 0,  -- %30
      .pure (.const32 0x1#32) [],  -- %31
      .pure .add32 [1, 0],  -- %32
      .pure (.const64 0x10#64) [],  -- %33
      .pure .add64 [33, 0],  -- %34
      .store .W32 0 2  -- effect
    ],
    term := .jump 245 [33, 32, 31, 30, 29, 34, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7] }

theorem decompress_blk248_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_248 decompress_blk_248 = true := by
  decide +kernel

theorem decompress_blk248_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 248 decompress_blk_248 == some decompress_ir_248) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_249 : List (BitVec 8) :=
  [0xa3#8, 0x83#8, 0x1b#8, 0xb8#8, 0xfb#8, 0x03#8, 0x11#8, 0x2a#8]

@[expose] def decompress_blk_249 : FnMachBlock :=
  { startOff := 6084,
    insts := [
      { inst := .str .W32 (.gpr 3#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffb8#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 27#5) (.xzr) (.gpr 17#5) .LSL 0 }
    ],
    term := none }

-- Block 249 (%0=x3, %1=x17, %2=x11, %3=x8, %4=x0, %5=x26, %6=x24, %7=x15, %8=x25, %9=x19, %10=x28, %11=x20, %12=x14, %13=x23, %14=x5, %15=x4, %16=x6, %17=x1, %18=x22, %19=x30)
@[expose] def decompress_ir_249 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 136) [],  -- %20
      .pure (.const64 0xffffffffffffffb8#64) [],  -- %21
      .pure .add64 [1, 0],  -- %22
      .pure .trunc64to32 [22],  -- %23
      .store .W32 1 0,  -- effect
      .pure (.const32 0x0#32) [],  -- %24
      .pure .trunc64to32 [23],  -- %25
      .pure .or32 [1, 0],  -- %26
      .pure .zext32to64 [0]  -- %27
    ],
    term := .jump 250 [25, 24, 23, 22, 0, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8] }

theorem decompress_blk249_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_249 decompress_blk_249 = true := by
  decide +kernel

theorem decompress_blk249_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 249 decompress_blk_249 == some decompress_ir_249) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_250 : List (BitVec 8) :=
  [0x69#8, 0x25#8, 0xc8#8, 0x1a#8, 0x0a#8, 0x6c#8, 0x4c#8, 0xb9#8, 0x08#8, 0x24#8, 0x00#8, 0xb9#8, 0x49#8, 0x5d#8, 0x18#8, 0x33#8, 0x09#8, 0x6c#8, 0x0c#8, 0xb9#8]

@[expose] def decompress_blk_250 : FnMachBlock :=
  { startOff := 6092,
    insts := [
      { inst := .dataProc2 .W32 .LSRV (.gpr 9#5) (.gpr 11#5) (.gpr 8#5) },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 0#5) 0xc6c#64) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) },
      { inst := .bitfield .W32 .BFM (.gpr 9#5) (.gpr 10#5) 24 23 },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 0#5) 0xc6c#64) }
    ],
    term := none }

-- Block 250 (%0=x11, %1=x8, %2=x0, %3=x26, %4=x27, %5=x24, %6=x15, %7=x25, %8=x19, %9=x28, %10=x20, %11=x14, %12=x23, %13=x5, %14=x4, %15=x6, %16=x1, %17=x22, %18=x30)
@[expose] def decompress_ir_250 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [18],  -- %19
      .pure .trunc64to32 [18],  -- %20
      .pure .lsr32 [1, 0],  -- %21
      .pure (.const64 0xc6c#64) [],  -- %22
      .pure .add64 [20, 0],  -- %23
      .load .W32 false false 0,  -- %24
      .pure (.const64 0x24#64) [],  -- %25
      .pure .add64 [23, 0],  -- %26
      .pure .trunc64to32 [25],  -- %27
      .store .W32 1 0,  -- effect
      .pure (.bfm32 24 23) [6, 3],  -- %28
      .pure (.const64 0xc6c#64) [],  -- %29
      .pure .add64 [27, 0],  -- %30
      .store .W32 0 2  -- effect
    ],
    term := .jump 251 [27, 29, 28, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12] }

theorem decompress_blk250_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_250 decompress_blk_250 = true := by
  decide +kernel

theorem decompress_blk250_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 250 decompress_blk_250 == some decompress_ir_250) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_251 : List (BitVec 8) :=
  [0xe3#8, 0x03#8, 0x1a#8, 0x2a#8, 0x49#8, 0x06#8, 0x80#8, 0x52#8, 0x08#8, 0x21#8, 0x00#8, 0x71#8, 0x09#8, 0x08#8, 0x00#8, 0xb9#8, 0x8b#8, 0x03#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_251 : FnMachBlock :=
  { startOff := 6112,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 3#5) (.xzr) (.gpr 26#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x32#16 0 },
      { inst := .addSubImm .W32 .SUBS (.gpr 8#5) (.gpr 8#5) 8#12 false },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 0#5) 0x8#64) }
    ],
    term := some { inst := .bCond .LT 0x70#64 } }

-- Block 251 (%0=x26, %1=x8, %2=x0, %3=x27, %4=x24, %5=x15, %6=x25, %7=x19, %8=x28, %9=x20, %10=x14, %11=x23, %12=x5, %13=x4, %14=x6, %15=x1, %16=x22, %17=x30)
@[expose] def decompress_ir_251 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %18
      .pure .trunc64to32 [18],  -- %19
      .pure .or32 [1, 0],  -- %20
      .pure (.const32 0x32#32) [],  -- %21
      .pure .trunc64to32 [20],  -- %22
      .pure (.const32 0x8#32) [],  -- %23
      .pure .sub32 [1, 0],  -- %24
      .pure .subFlags32 [2, 1],  -- %25
      .pure (.const64 0x8#64) [],  -- %26
      .pure .add64 [24, 0],  -- %27
      .store .W32 0 6,  -- effect
      .pure .zext32to64 [3],  -- %28
      .pure .zext32to64 [8],  -- %29
      .pure .zext32to64 [5],  -- %30
      .pure .zext32to64 [10]  -- %31
    ],
    term := .condBr (.flags .LT 6) 254 [29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 3, 2, 15, 14] 252 [28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 29, 1, 0, 15, 14] }

theorem decompress_blk251_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_251 decompress_blk_251 = true := by
  decide +kernel

theorem decompress_blk251_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 251 decompress_blk_251 == some decompress_ir_251) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_252 : List (BitVec 8) :=
  [0xf1#8, 0x03#8, 0x1b#8, 0x2a#8, 0xf5#8, 0x03#8, 0x18#8, 0x2a#8, 0xf2#8, 0x03#8, 0x0f#8, 0x2a#8, 0xfb#8, 0x03#8, 0x19#8, 0x2a#8, 0xf0#8, 0x03#8, 0x13#8, 0x2a#8, 0xe2#8, 0x03#8, 0x1c#8, 0xaa#8, 0xe7#8, 0x03#8, 0x14#8, 0x2a#8, 0xfc#8, 0x03#8, 0x0e#8, 0x2a#8, 0xf9#8, 0x03#8, 0x17#8, 0xaa#8, 0xaf#8, 0xd3#8, 0x7a#8, 0x29#8, 0xf7#8, 0x03#8, 0x05#8, 0x2a#8, 0xe5#8, 0x03#8, 0x04#8, 0xaa#8, 0xe4#8, 0x03#8, 0x06#8, 0xaa#8, 0xb3#8, 0x1b#8, 0x7c#8, 0xa9#8, 0xf8#8, 0x03#8, 0x01#8, 0x2a#8, 0xae#8, 0x07#8, 0x7e#8, 0xa9#8, 0x0b#8, 0x20#8, 0x40#8, 0xb9#8, 0xba#8, 0x03#8, 0x5f#8, 0xb8#8]

@[expose] def decompress_blk_252 : FnMachBlock :=
  { startOff := 6132,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 17#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 21#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 18#5) (.xzr) (.gpr 15#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 27#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 16#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 7#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 28#5) (.xzr) (.gpr 14#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 25#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .ldp .W32 false (.gpr 15#5) (.gpr 20#5) (.Offset (.gpr 29#5) 0xffffffffffffffd4#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 23#5) (.xzr) (.gpr 5#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 5#5) (.xzr) (.gpr 4#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 4#5) (.xzr) (.gpr 6#5) .LSL 0 },
      { inst := .ldp .W64 false (.gpr 19#5) (.gpr 6#5) (.Offset (.gpr 29#5) 0xffffffffffffffc0#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 24#5) (.xzr) (.gpr 1#5) .LSL 0 },
      { inst := .ldp .W64 false (.gpr 14#5) (.gpr 1#5) (.Offset (.gpr 29#5) 0xffffffffffffffe0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.gpr 0#5) 0x20#64) },
      { inst := .ldr .W32 .W32 false (.gpr 26#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff0#64) }
    ],
    term := none }

-- Block 252 (%0=x27, %1=x24, %2=x15, %3=x25, %4=x19, %5=x28, %6=x20, %7=x14, %8=x23, %9=x5, %10=x4, %11=x6, %12=x1, %13=x0, %14=x8, %15=x3, %16=x22, %17=x30)
@[expose] def decompress_ir_252 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %18
      .pure .trunc64to32 [18],  -- %19
      .pure .or32 [1, 0],  -- %20
      .pure (.const32 0x0#32) [],  -- %21
      .pure .trunc64to32 [20],  -- %22
      .pure .or32 [1, 0],  -- %23
      .pure (.const32 0x0#32) [],  -- %24
      .pure .trunc64to32 [22],  -- %25
      .pure .or32 [1, 0],  -- %26
      .pure (.const32 0x0#32) [],  -- %27
      .pure .trunc64to32 [24],  -- %28
      .pure .or32 [1, 0],  -- %29
      .pure (.const32 0x0#32) [],  -- %30
      .pure .trunc64to32 [26],  -- %31
      .pure .or32 [1, 0],  -- %32
      .pure (.const64 0x0#64) [],  -- %33
      .pure .or64 [0, 28],  -- %34
      .pure (.const32 0x0#32) [],  -- %35
      .pure .trunc64to32 [29],  -- %36
      .pure .or32 [1, 0],  -- %37
      .pure (.const32 0x0#32) [],  -- %38
      .pure .trunc64to32 [31],  -- %39
      .pure .or32 [1, 0],  -- %40
      .pure (.const64 0x0#64) [],  -- %41
      .pure .or64 [0, 33],  -- %42
      .pure (.allocaAddr 0 136) [],  -- %43
      .pure (.const64 0xffffffffffffffd4#64) [],  -- %44
      .pure .add64 [1, 0],  -- %45
      .load .X64 false true 0,  -- %46
      .pure .trunc64to32 [0],  -- %47
      .pure (.lsr64Imm 32) [1],  -- %48
      .pure .trunc64to32 [0],  -- %49
      .pure (.const32 0x0#32) [],  -- %50
      .pure .trunc64to32 [41],  -- %51
      .pure .or32 [1, 0],  -- %52
      .pure (.const64 0x0#64) [],  -- %53
      .pure .or64 [0, 43],  -- %54
      .pure (.const64 0x0#64) [],  -- %55
      .pure .or64 [0, 44],  -- %56
      .pure (.allocaAddr 0 136) [],  -- %57
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %58
      .pure .add64 [1, 0],  -- %59
      .loadPair64 0,  -- %60..%61
      .pure (.const32 0x0#32) [],  -- %62
      .pure .trunc64to32 [50],  -- %63
      .pure .or32 [1, 0],  -- %64
      .pure (.allocaAddr 0 136) [],  -- %65
      .pure (.const64 0xffffffffffffffe0#64) [],  -- %66
      .pure .add64 [1, 0],  -- %67
      .loadPair64 0,  -- %68..%69
      .pure (.const64 0x20#64) [],  -- %70
      .pure .add64 [57, 0],  -- %71
      .load .W32 false false 0,  -- %72
      .pure (.allocaAddr 0 136) [],  -- %73
      .pure (.const64 0xfffffffffffffff0#64) [],  -- %74
      .pure .add64 [1, 0],  -- %75
      .load .W32 false false 0,  -- %76
      .pure .zext32to64 [4],  -- %77
      .pure .zext32to64 [40],  -- %78
      .pure .zext32to64 [2],  -- %79
      .pure .zext32to64 [30],  -- %80
      .pure .zext32to64 [33],  -- %81
      .pure .zext32to64 [55],  -- %82
      .pure .zext32to64 [59],  -- %83
      .pure .zext32to64 [43],  -- %84
      .pure .zext32to64 [64],  -- %85
      .pure .zext32to64 [33],  -- %86
      .pure .zext32to64 [54],  -- %87
      .pure .zext32to64 [58],  -- %88
      .pure .zext32to64 [24]  -- %89
    ],
    term := .jump 253 [12, 75, 76, 11, 10, 74, 73, 28, 72, 9, 8, 29, 7, 55, 6, 5, 35, 4, 3, 2, 1, 0, 21, 33, 47, 20] }

theorem decompress_blk252_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_252 decompress_blk_252 = true := by
  decide +kernel

theorem decompress_blk252_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 252 decompress_blk_252 == some decompress_ir_252) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_253 : List (BitVec 8) :=
  [0x69#8, 0x25#8, 0xc8#8, 0x1a#8, 0x0a#8, 0x6c#8, 0x4c#8, 0xb9#8, 0x08#8, 0x24#8, 0x00#8, 0xb9#8, 0x28#8, 0x00#8, 0x80#8, 0x52#8, 0x49#8, 0x5d#8, 0x18#8, 0x33#8, 0x08#8, 0x08#8, 0x00#8, 0xb9#8, 0x09#8, 0x6c#8, 0x0c#8, 0xb9#8, 0x80#8, 0x00#8, 0x80#8, 0x52#8, 0x92#8, 0x05#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_253 : FnMachBlock :=
  { startOff := 6204,
    insts := [
      { inst := .dataProc2 .W32 .LSRV (.gpr 9#5) (.gpr 11#5) (.gpr 8#5) },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 0#5) 0xc6c#64) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x1#16 0 },
      { inst := .bitfield .W32 .BFM (.gpr 9#5) (.gpr 10#5) 24 23 },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 0#5) 0x8#64) },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 0#5) 0xc6c#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 0#5) 0x4#16 0 }
    ],
    term := some { inst := .b 0x1648#64 } }

-- Block 253 (%0=x11, %1=x8, %2=x0, %3=x7, %4=x26, %5=x3, %6=x22, %7=x6, %8=x30, %9=x20, %10=x15, %11=x19, %12=x18, %13=x2, %14=x21, %15=x28, %16=x5, %17=x17, %18=x23, %19=x16, %20=x27, %21=x24, %22=x14, %23=x4, %24=x25, %25=x1)
@[expose] def decompress_ir_253 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [25],  -- %26
      .pure .trunc64to32 [25],  -- %27
      .pure .lsr32 [1, 0],  -- %28
      .pure (.const64 0xc6c#64) [],  -- %29
      .pure .add64 [27, 0],  -- %30
      .load .W32 false false 0,  -- %31
      .pure (.const64 0x24#64) [],  -- %32
      .pure .add64 [30, 0],  -- %33
      .pure .trunc64to32 [32],  -- %34
      .store .W32 1 0,  -- effect
      .pure (.const32 0x1#32) [],  -- %35
      .pure (.bfm32 24 23) [7, 4],  -- %36
      .pure (.const64 0x8#64) [],  -- %37
      .pure .add64 [35, 0],  -- %38
      .store .W32 0 3,  -- effect
      .pure (.const64 0xc6c#64) [],  -- %39
      .pure .add64 [37, 0],  -- %40
      .store .W32 0 4,  -- effect
      .pure (.const32 0x4#32) [],  -- %41
      .pure .zext32to64 [0]  -- %42
    ],
    term := .jump 472 [39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 0] }

theorem decompress_blk253_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_253 decompress_blk_253 = true := by
  decide +kernel

theorem decompress_blk253_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 253 decompress_blk_253 == some decompress_ir_253) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_254 : List (BitVec 8) :=
  [0x09#8, 0x00#8, 0x40#8, 0xf9#8, 0xf1#8, 0x03#8, 0x1b#8, 0x2a#8, 0xf5#8, 0x03#8, 0x18#8, 0x2a#8, 0xf2#8, 0x03#8, 0x0f#8, 0x2a#8, 0xfb#8, 0x03#8, 0x19#8, 0x2a#8, 0xf0#8, 0x03#8, 0x13#8, 0x2a#8, 0x2a#8, 0x09#8, 0x40#8, 0xb9#8, 0xe2#8, 0x03#8, 0x1c#8, 0xaa#8, 0xe7#8, 0x03#8, 0x14#8, 0x2a#8, 0xfc#8, 0x03#8, 0x0e#8, 0x2a#8, 0xf9#8, 0x03#8, 0x17#8, 0xaa#8, 0xf7#8, 0x03#8, 0x05#8, 0x2a#8, 0xaf#8, 0xd3#8, 0x7a#8, 0x29#8, 0xe5#8, 0x03#8, 0x04#8, 0xaa#8, 0xe4#8, 0x03#8, 0x06#8, 0xaa#8, 0xf8#8, 0x03#8, 0x01#8, 0x2a#8, 0xb3#8, 0x1b#8, 0x7c#8, 0xa9#8, 0xba#8, 0x03#8, 0x5f#8, 0xb8#8, 0xae#8, 0x07#8, 0x7e#8, 0xa9#8, 0x4a#8, 0x05#8, 0x00#8, 0x51#8, 0x04#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_254 : FnMachBlock :=
  { startOff := 6240,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 17#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 21#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 18#5) (.xzr) (.gpr 15#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 27#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 16#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 9#5) 0x8#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 7#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 28#5) (.xzr) (.gpr 14#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 25#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 23#5) (.xzr) (.gpr 5#5) .LSL 0 },
      { inst := .ldp .W32 false (.gpr 15#5) (.gpr 20#5) (.Offset (.gpr 29#5) 0xffffffffffffffd4#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 5#5) (.xzr) (.gpr 4#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 4#5) (.xzr) (.gpr 6#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 24#5) (.xzr) (.gpr 1#5) .LSL 0 },
      { inst := .ldp .W64 false (.gpr 19#5) (.gpr 6#5) (.Offset (.gpr 29#5) 0xffffffffffffffc0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 26#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff0#64) },
      { inst := .ldp .W64 false (.gpr 14#5) (.gpr 1#5) (.Offset (.gpr 29#5) 0xffffffffffffffe0#64) },
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .b 0x10#64 } }

-- Block 254 (%0=x0, %1=x27, %2=x24, %3=x15, %4=x25, %5=x19, %6=x28, %7=x20, %8=x14, %9=x23, %10=x5, %11=x4, %12=x6, %13=x1, %14=x8, %15=x3, %16=x22, %17=x30)
@[expose] def decompress_ir_254 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .X64 false true 17,  -- %18
      .pure (.const32 0x0#32) [],  -- %19
      .pure .trunc64to32 [18],  -- %20
      .pure .or32 [1, 0],  -- %21
      .pure (.const32 0x0#32) [],  -- %22
      .pure .trunc64to32 [20],  -- %23
      .pure .or32 [1, 0],  -- %24
      .pure (.const32 0x0#32) [],  -- %25
      .pure .trunc64to32 [22],  -- %26
      .pure .or32 [1, 0],  -- %27
      .pure (.const32 0x0#32) [],  -- %28
      .pure .trunc64to32 [24],  -- %29
      .pure .or32 [1, 0],  -- %30
      .pure (.const32 0x0#32) [],  -- %31
      .pure .trunc64to32 [26],  -- %32
      .pure .or32 [1, 0],  -- %33
      .pure (.const64 0x8#64) [],  -- %34
      .pure .add64 [16, 0],  -- %35
      .load .W32 false false 0,  -- %36
      .pure (.const64 0x0#64) [],  -- %37
      .pure .or64 [0, 31],  -- %38
      .pure (.const32 0x0#32) [],  -- %39
      .pure .trunc64to32 [32],  -- %40
      .pure .or32 [1, 0],  -- %41
      .pure (.const32 0x0#32) [],  -- %42
      .pure .trunc64to32 [34],  -- %43
      .pure .or32 [1, 0],  -- %44
      .pure (.const64 0x0#64) [],  -- %45
      .pure .or64 [0, 36],  -- %46
      .pure (.const32 0x0#32) [],  -- %47
      .pure .trunc64to32 [37],  -- %48
      .pure .or32 [1, 0],  -- %49
      .pure (.allocaAddr 0 136) [],  -- %50
      .pure (.const64 0xffffffffffffffd4#64) [],  -- %51
      .pure .add64 [1, 0],  -- %52
      .load .X64 false true 0,  -- %53
      .pure .trunc64to32 [0],  -- %54
      .pure (.lsr64Imm 32) [1],  -- %55
      .pure .trunc64to32 [0],  -- %56
      .pure (.const64 0x0#64) [],  -- %57
      .pure .or64 [0, 46],  -- %58
      .pure (.const64 0x0#64) [],  -- %59
      .pure .or64 [0, 47],  -- %60
      .pure (.const32 0x0#32) [],  -- %61
      .pure .trunc64to32 [48],  -- %62
      .pure .or32 [1, 0],  -- %63
      .pure (.allocaAddr 0 136) [],  -- %64
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %65
      .pure .add64 [1, 0],  -- %66
      .loadPair64 0,  -- %67..%68
      .pure (.allocaAddr 0 136) [],  -- %69
      .pure (.const64 0xfffffffffffffff0#64) [],  -- %70
      .pure .add64 [1, 0],  -- %71
      .load .W32 false false 0,  -- %72
      .pure (.allocaAddr 0 136) [],  -- %73
      .pure (.const64 0xffffffffffffffe0#64) [],  -- %74
      .pure .add64 [1, 0],  -- %75
      .loadPair64 0,  -- %76..%77
      .pure (.const32 0x1#32) [],  -- %78
      .pure .sub32 [42, 0],  -- %79
      .pure .zext32to64 [0],  -- %80
      .pure .zext32to64 [39],  -- %81
      .pure .zext32to64 [9],  -- %82
      .pure .zext32to64 [26],  -- %83
      .pure .zext32to64 [29],  -- %84
      .pure .zext32to64 [57],  -- %85
      .pure .zext32to64 [61],  -- %86
      .pure .zext32to64 [42],  -- %87
      .pure .zext32to64 [66],  -- %88
      .pure .zext32to64 [39],  -- %89
      .pure .zext32to64 [56],  -- %90
      .pure .zext32to64 [60],  -- %91
      .pure .zext32to64 [28]  -- %92
    ],
    term := .jump 256 [12, 74, 92, 78, 11, 10, 77, 76, 24, 75, 9, 8, 25, 7, 54, 6, 5, 34, 4, 3, 2, 1, 0, 16, 32, 46, 15] }

theorem decompress_blk254_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_254 decompress_blk_254 = true := by
  decide +kernel

theorem decompress_blk254_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 254 decompress_blk_254 == some decompress_ir_254) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_255 : List (BitVec 8) :=
  [0x08#8, 0x21#8, 0x00#8, 0x31#8, 0x4a#8, 0x05#8, 0x00#8, 0x51#8, 0x05#8, 0xfc#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_255 : FnMachBlock :=
  { startOff := 6324,
    insts := [
      { inst := .addSubImm .W32 .ADDS (.gpr 8#5) (.gpr 8#5) 8#12 false },
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .bCond .PL 0xffffffffffffff80#64 } }

-- Block 255 (%0=x8, %1=x10, %2=x11, %3=x0, %4=x7, %5=x9, %6=x26, %7=x3, %8=x22, %9=x6, %10=x30, %11=x20, %12=x15, %13=x19, %14=x18, %15=x2, %16=x21, %17=x28, %18=x5, %19=x17, %20=x23, %21=x16, %22=x27, %23=x24, %24=x14, %25=x4, %26=x25, %27=x1)
@[expose] def decompress_ir_255 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [27],  -- %28
      .pure (.const32 0x8#32) [],  -- %29
      .pure .add32 [1, 0],  -- %30
      .pure .addFlags32 [2, 1],  -- %31
      .pure .trunc64to32 [30],  -- %32
      .pure (.const32 0x1#32) [],  -- %33
      .pure .sub32 [1, 0],  -- %34
      .pure .zext32to64 [4],  -- %35
      .pure .zext32to64 [1],  -- %36
      .pure .zext32to64 [6]  -- %37
    ],
    term := .condBr (.flags .PL 6) 253 [35, 2, 34, 33, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10] 256 [1, 32, 34, 0, 33, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10] }

theorem decompress_blk255_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_255 decompress_blk_255 = true := by
  decide +kernel

theorem decompress_blk255_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 255 decompress_blk_255 == some decompress_ir_255) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_256 : List (BitVec 8) :=
  [0x5f#8, 0x05#8, 0x00#8, 0x31#8, 0xe0#8, 0xae#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_256 : FnMachBlock :=
  { startOff := 6336,
    insts := [
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0x15dc#64 } }

-- Block 256 (%0=x10, %1=x9, %2=x0, %3=x8, %4=x7, %5=x26, %6=x3, %7=x22, %8=x6, %9=x30, %10=x20, %11=x15, %12=x19, %13=x18, %14=x2, %15=x21, %16=x28, %17=x5, %18=x17, %19=x23, %20=x16, %21=x27, %22=x24, %23=x14, %24=x4, %25=x25, %26=x1)
@[expose] def decompress_ir_256 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [26],  -- %27
      .pure (.const32 0x1#32) [],  -- %28
      .pure .add32 [1, 0],  -- %29
      .pure .addFlags32 [2, 1]  -- %30
    ],
    term := .condBr (.flags .EQ 0) 471 [26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] 257 [29, 28, 27, 30, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk256_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_256 decompress_blk_256 = true := by
  decide +kernel

theorem decompress_blk256_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 256 decompress_blk_256 == some decompress_ir_256) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_257 : List (BitVec 8) :=
  [0x2c#8, 0x01#8, 0x40#8, 0xf9#8, 0x0b#8, 0x20#8, 0x40#8, 0xb9#8, 0x8d#8, 0x15#8, 0x40#8, 0x38#8, 0x2c#8, 0x01#8, 0x00#8, 0xf9#8, 0x0c#8, 0x41#8, 0x00#8, 0x11#8, 0xab#8, 0x21#8, 0x0b#8, 0x2a#8, 0x2d#8, 0x0d#8, 0x40#8, 0xb9#8, 0x0b#8, 0x30#8, 0x04#8, 0x29#8, 0xac#8, 0x05#8, 0x00#8, 0x31#8, 0x2a#8, 0x31#8, 0x01#8, 0x29#8, 0x23#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_257 : FnMachBlock :=
  { startOff := 6344,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 12#5) (.Offset (.gpr 9#5) 0x0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.gpr 0#5) 0x20#64) },
      { inst := .ldr .W32 .B8 false (.gpr 13#5) (.PostIndex (.gpr 12#5) 0x1#64) },
      { inst := .str .X64 (.gpr 12#5) (.Offset (.gpr 9#5) 0x0#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 12#5) (.gpr 8#5) 16#12 false },
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.gpr 13#5) (.gpr 11#5) .LSL 8 },
      { inst := .ldr .W32 .W32 false (.gpr 13#5) (.Offset (.gpr 9#5) 0xc#64) },
      { inst := .stp .W32 (.gpr 11#5) (.gpr 12#5) (.Offset (.gpr 0#5) 0x20#64) },
      { inst := .addSubImm .W32 .ADDS (.gpr 12#5) (.gpr 13#5) 1#12 false },
      { inst := .stp .W32 (.gpr 10#5) (.gpr 12#5) (.Offset (.gpr 9#5) 0x8#64) }
    ],
    term := some { inst := .bCond .CC 0xffffffffffffffc4#64 } }

-- Block 257 (%0=x9, %1=x0, %2=x8, %3=x10, %4=x7, %5=x26, %6=x3, %7=x22, %8=x6, %9=x30, %10=x20, %11=x15, %12=x19, %13=x18, %14=x2, %15=x21, %16=x28, %17=x5, %18=x17, %19=x23, %20=x16, %21=x27, %22=x24, %23=x14, %24=x4, %25=x25, %26=x1)
@[expose] def decompress_ir_257 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .X64 false true 26,  -- %27
      .pure (.const64 0x20#64) [],  -- %28
      .pure .add64 [27, 0],  -- %29
      .load .W32 false false 0,  -- %30
      .pure (.const64 0x1#64) [],  -- %31
      .pure .add64 [4, 0],  -- %32
      .load .B8 false false 5,  -- %33
      .store .X64 33 1,  -- effect
      .pure .trunc64to32 [31],  -- %34
      .pure (.const32 0x10#32) [],  -- %35
      .pure .add32 [1, 0],  -- %36
      .pure (.shl32Imm 8) [6],  -- %37
      .pure .or32 [4, 0],  -- %38
      .pure (.const64 0xc#64) [],  -- %39
      .pure .add64 [39, 0],  -- %40
      .load .W32 false false 0,  -- %41
      .pure .zext32to64 [3],  -- %42
      .pure .zext32to64 [6],  -- %43
      .pure (.shl64Imm 32) [0],  -- %44
      .pure .or64 [2, 0],  -- %45
      .pure (.const64 0x20#64) [],  -- %46
      .pure .add64 [45, 0],  -- %47
      .store .X64 0 2,  -- effect
      .pure (.const32 0x1#32) [],  -- %48
      .pure .add32 [7, 0],  -- %49
      .pure .addFlags32 [8, 1],  -- %50
      .pure .trunc64to32 [47],  -- %51
      .pure .zext32to64 [0],  -- %52
      .pure .zext32to64 [3],  -- %53
      .pure (.shl64Imm 32) [0],  -- %54
      .pure .or64 [2, 0],  -- %55
      .pure (.const64 0x8#64) [],  -- %56
      .pure .add64 [56, 0],  -- %57
      .store .X64 0 2,  -- effect
      .pure .zext32to64 [19],  -- %58
      .pure .zext32to64 [20]  -- %59
    ],
    term := .condBr (.flags .CC 9) 255 [57, 56, 1, 58, 55, 59, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33] 258 [59, 57, 56, 0, 58, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33] }

theorem decompress_blk257_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_257 decompress_blk_257 = true := by
  decide +kernel

theorem decompress_blk257_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 257 decompress_blk_257 == some decompress_ir_257) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_258 : List (BitVec 8) :=
  [0x2c#8, 0x11#8, 0x40#8, 0xb9#8, 0x8c#8, 0x05#8, 0x00#8, 0x11#8, 0x2c#8, 0x11#8, 0x00#8, 0xb9#8, 0xed#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_258 : FnMachBlock :=
  { startOff := 6388,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 12#5) (.gpr 12#5) 1#12 false },
      { inst := .str .W32 (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) }
    ],
    term := some { inst := .b 0xffffffffffffffb4#64 } }

-- Block 258 (%0=x9, %1=x8, %2=x10, %3=x11, %4=x0, %5=x7, %6=x26, %7=x3, %8=x22, %9=x6, %10=x30, %11=x20, %12=x15, %13=x19, %14=x18, %15=x2, %16=x21, %17=x28, %18=x5, %19=x17, %20=x23, %21=x16, %22=x27, %23=x24, %24=x14, %25=x4, %26=x25, %27=x1)
@[expose] def decompress_ir_258 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x10#64) [],  -- %28
      .pure .add64 [28, 0],  -- %29
      .load .W32 false false 0,  -- %30
      .pure (.const32 0x1#32) [],  -- %31
      .pure .add32 [1, 0],  -- %32
      .pure (.const64 0x10#64) [],  -- %33
      .pure .add64 [33, 0],  -- %34
      .store .W32 0 2  -- effect
    ],
    term := .jump 255 [33, 32, 31, 30, 29, 34, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7] }

theorem decompress_blk258_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_258 decompress_blk_258 = true := by
  decide +kernel

theorem decompress_blk258_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 258 decompress_blk_258 == some decompress_ir_258) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_259 : List (BitVec 8) :=
  [0xef#8, 0x4b#8, 0x40#8, 0xb9#8, 0xe1#8, 0x03#8, 0x1e#8, 0x2a#8, 0xfe#8, 0x03#8, 0x03#8, 0x2a#8, 0xe6#8, 0x03#8, 0x04#8, 0xaa#8, 0xe4#8, 0x03#8, 0x05#8, 0xaa#8, 0xe5#8, 0x03#8, 0x17#8, 0x2a#8, 0xf7#8, 0x03#8, 0x12#8, 0xaa#8, 0xee#8, 0x03#8, 0x1c#8, 0x2a#8, 0xf4#8, 0x03#8, 0x07#8, 0x2a#8, 0xfc#8, 0x03#8, 0x19#8, 0xaa#8, 0xf3#8, 0x03#8, 0x18#8, 0x2a#8, 0xf9#8, 0x03#8, 0x1b#8, 0x2a#8, 0xf8#8, 0x03#8, 0x02#8, 0x2a#8, 0xfb#8, 0x03#8, 0x10#8, 0x2a#8, 0xfa#8, 0x03#8, 0x11#8, 0x2a#8, 0xe3#8, 0x03#8, 0x15#8, 0x2a#8]

@[expose] def decompress_blk_259 : FnMachBlock :=
  { startOff := 6404,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 15#5) (.Offset (.sp) 0x48#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 1#5) (.xzr) (.gpr 30#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 30#5) (.xzr) (.gpr 3#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 6#5) (.xzr) (.gpr 4#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 4#5) (.xzr) (.gpr 5#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 5#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 23#5) (.xzr) (.gpr 18#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 14#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 20#5) (.xzr) (.gpr 7#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 28#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 19#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 25#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 24#5) (.xzr) (.gpr 2#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 27#5) (.xzr) (.gpr 16#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 26#5) (.xzr) (.gpr 17#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 3#5) (.xzr) (.gpr 21#5) .LSL 0 }
    ],
    term := none }

-- Block 259 (%0=x30, %1=x3, %2=x4, %3=x5, %4=x23, %5=x18, %6=x28, %7=x7, %8=x25, %9=x24, %10=x27, %11=x2, %12=x16, %13=x17, %14=x21, %15=x11, %16=x8, %17=x0, %18=x22)
@[expose] def decompress_ir_259 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 48) [],  -- %19
      .load .W32 false false 0,  -- %20
      .pure (.const32 0x0#32) [],  -- %21
      .pure .trunc64to32 [21],  -- %22
      .pure .or32 [1, 0],  -- %23
      .pure (.const32 0x0#32) [],  -- %24
      .pure .trunc64to32 [23],  -- %25
      .pure .or32 [1, 0],  -- %26
      .pure (.const64 0x0#64) [],  -- %27
      .pure .or64 [0, 25],  -- %28
      .pure (.const64 0x0#64) [],  -- %29
      .pure .or64 [0, 26],  -- %30
      .pure (.const32 0x0#32) [],  -- %31
      .pure .trunc64to32 [27],  -- %32
      .pure .or32 [1, 0],  -- %33
      .pure (.const64 0x0#64) [],  -- %34
      .pure .or64 [0, 29],  -- %35
      .pure (.const32 0x0#32) [],  -- %36
      .pure .trunc64to32 [30],  -- %37
      .pure .or32 [1, 0],  -- %38
      .pure (.const32 0x0#32) [],  -- %39
      .pure .trunc64to32 [32],  -- %40
      .pure .or32 [1, 0],  -- %41
      .pure (.const64 0x0#64) [],  -- %42
      .pure .or64 [0, 34],  -- %43
      .pure (.const32 0x0#32) [],  -- %44
      .pure .trunc64to32 [35],  -- %45
      .pure .or32 [1, 0],  -- %46
      .pure (.const32 0x0#32) [],  -- %47
      .pure .trunc64to32 [37],  -- %48
      .pure .or32 [1, 0],  -- %49
      .pure (.const32 0x0#32) [],  -- %50
      .pure .trunc64to32 [39],  -- %51
      .pure .or32 [1, 0],  -- %52
      .pure (.const32 0x0#32) [],  -- %53
      .pure .trunc64to32 [41],  -- %54
      .pure .or32 [1, 0],  -- %55
      .pure (.const32 0x0#32) [],  -- %56
      .pure .trunc64to32 [43],  -- %57
      .pure .or32 [1, 0],  -- %58
      .pure (.const32 0x0#32) [],  -- %59
      .pure .trunc64to32 [45],  -- %60
      .pure .or32 [1, 0],  -- %61
      .pure .zext32to64 [3],  -- %62
      .pure .zext32to64 [7],  -- %63
      .pure .zext32to64 [11],  -- %64
      .pure .zext32to64 [44],  -- %65
      .pure .zext32to64 [16],  -- %66
      .pure .zext32to64 [20],  -- %67
      .pure .zext32to64 [26],  -- %68
      .pure .zext32to64 [30],  -- %69
      .pure .zext32to64 [36],  -- %70
      .pure .zext32to64 [47],  -- %71
      .pure .zext32to64 [45],  -- %72
      .pure .zext32to64 [11]  -- %73
    ],
    term := .jump 260 [58, 57, 56, 11, 10, 9, 8, 7, 6, 30, 5, 4, 38, 3, 43, 45, 2, 55, 1, 0] }

theorem decompress_blk259_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_259 decompress_blk_259 = true := by
  decide +kernel

theorem decompress_blk259_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 259 decompress_blk_259 == some decompress_ir_259) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_260 : List (BitVec 8) :=
  [0x69#8, 0x25#8, 0xc8#8, 0x1a#8, 0x08#8, 0x24#8, 0x00#8, 0xb9#8, 0x29#8, 0x1d#8, 0x00#8, 0x12#8, 0x3f#8, 0x05#8, 0x01#8, 0x71#8, 0xe1#8, 0x90#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_260 : FnMachBlock :=
  { startOff := 6468,
    insts := [
      { inst := .dataProc2 .W32 .LSRV (.gpr 9#5) (.gpr 11#5) (.gpr 8#5) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) },
      { inst := .logicalImm .W32 .AND (.gpr 9#5) (.gpr 9#5) 0xff000000ff#64 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 9#5) 65#12 false }
    ],
    term := some { inst := .bCond .NE 0x121c#64 } }

-- Block 260 (%0=x11, %1=x8, %2=x0, %3=x26, %4=x27, %5=x24, %6=x15, %7=x25, %8=x19, %9=x28, %10=x20, %11=x14, %12=x23, %13=x5, %14=x4, %15=x6, %16=x1, %17=x22, %18=x30, %19=x3)
@[expose] def decompress_ir_260 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [19],  -- %20
      .pure .trunc64to32 [19],  -- %21
      .pure .lsr32 [1, 0],  -- %22
      .pure (.const64 0x24#64) [],  -- %23
      .pure .add64 [21, 0],  -- %24
      .pure .trunc64to32 [23],  -- %25
      .store .W32 1 0,  -- effect
      .pure (.const32 0xff#32) [],  -- %26
      .pure .and32 [4, 0],  -- %27
      .pure (.const32 0x41#32) [],  -- %28
      .pure .sub32 [1, 0],  -- %29
      .pure .subFlags32 [2, 1]  -- %30
    ],
    term := .condBr (.flags .NE 0) 445 [26, 25, 24, 23, 21, 20, 19, 22, 18, 17, 16, 15, 14, 13, 12, 11, 27] 261 [29, 27, 28, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11] }

theorem decompress_blk260_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_260 decompress_blk_260 = true := by
  decide +kernel

theorem decompress_blk260_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 260 decompress_blk_260 == some decompress_ir_260) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_261 : List (BitVec 8) :=
  [0x09#8, 0x02#8, 0x80#8, 0x52#8, 0x08#8, 0x21#8, 0x00#8, 0x71#8, 0xba#8, 0x43#8, 0x1b#8, 0xb8#8, 0x09#8, 0x08#8, 0x00#8, 0xb9#8, 0xcb#8, 0x10#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_261 : FnMachBlock :=
  { startOff := 6488,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x10#16 0 },
      { inst := .addSubImm .W32 .SUBS (.gpr 8#5) (.gpr 8#5) 8#12 false },
      { inst := .str .W32 (.gpr 26#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffb4#64) },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 0#5) 0x8#64) }
    ],
    term := some { inst := .bCond .LT 0x218#64 } }

-- Block 261 (%0=x8, %1=x26, %2=x0, %3=x27, %4=x24, %5=x15, %6=x25, %7=x19, %8=x28, %9=x20, %10=x14, %11=x23, %12=x5, %13=x4, %14=x6, %15=x1, %16=x22, %17=x30, %18=x3)
@[expose] def decompress_ir_261 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x10#32) [],  -- %19
      .pure .trunc64to32 [19],  -- %20
      .pure (.const32 0x8#32) [],  -- %21
      .pure .sub32 [1, 0],  -- %22
      .pure .subFlags32 [2, 1],  -- %23
      .pure (.allocaAddr 0 136) [],  -- %24
      .pure (.const64 0xffffffffffffffb4#64) [],  -- %25
      .pure .add64 [1, 0],  -- %26
      .pure .trunc64to32 [25],  -- %27
      .store .W32 1 0,  -- effect
      .pure (.const64 0x8#64) [],  -- %28
      .pure .add64 [26, 0],  -- %29
      .store .W32 0 10,  -- effect
      .pure .zext32to64 [7],  -- %30
      .pure .zext32to64 [8]  -- %31
    ],
    term := .condBr (.flags .LT 8) 280 [29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 1, 15, 14, 13] 262 [28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 29, 0, 15, 14, 13] }

theorem decompress_blk261_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_261 decompress_blk_261 = true := by
  decide +kernel

theorem decompress_blk261_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 261 decompress_blk_261 == some decompress_ir_261) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_262 : List (BitVec 8) :=
  [0xf1#8, 0x03#8, 0x1b#8, 0x2a#8, 0xf5#8, 0x03#8, 0x18#8, 0x2a#8, 0xf2#8, 0x03#8, 0x0f#8, 0x2a#8, 0xfb#8, 0x03#8, 0x19#8, 0x2a#8, 0xf0#8, 0x03#8, 0x13#8, 0x2a#8, 0xe2#8, 0x03#8, 0x1c#8, 0xaa#8, 0xe7#8, 0x03#8, 0x14#8, 0x2a#8, 0xfc#8, 0x03#8, 0x0e#8, 0x2a#8, 0xf9#8, 0x03#8, 0x17#8, 0xaa#8, 0xaf#8, 0xd3#8, 0x7a#8, 0x29#8, 0xf7#8, 0x03#8, 0x05#8, 0x2a#8, 0xe5#8, 0x03#8, 0x04#8, 0xaa#8, 0xe4#8, 0x03#8, 0x06#8, 0xaa#8, 0xb3#8, 0x1b#8, 0x7c#8, 0xa9#8, 0xf8#8, 0x03#8, 0x01#8, 0x2a#8, 0xae#8, 0x07#8, 0x7e#8, 0xa9#8, 0x0b#8, 0x20#8, 0x40#8, 0xb9#8, 0xba#8, 0x03#8, 0x5f#8, 0xb8#8]

@[expose] def decompress_blk_262 : FnMachBlock :=
  { startOff := 6508,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 17#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 21#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 18#5) (.xzr) (.gpr 15#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 27#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 16#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 7#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 28#5) (.xzr) (.gpr 14#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 25#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .ldp .W32 false (.gpr 15#5) (.gpr 20#5) (.Offset (.gpr 29#5) 0xffffffffffffffd4#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 23#5) (.xzr) (.gpr 5#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 5#5) (.xzr) (.gpr 4#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 4#5) (.xzr) (.gpr 6#5) .LSL 0 },
      { inst := .ldp .W64 false (.gpr 19#5) (.gpr 6#5) (.Offset (.gpr 29#5) 0xffffffffffffffc0#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 24#5) (.xzr) (.gpr 1#5) .LSL 0 },
      { inst := .ldp .W64 false (.gpr 14#5) (.gpr 1#5) (.Offset (.gpr 29#5) 0xffffffffffffffe0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.gpr 0#5) 0x20#64) },
      { inst := .ldr .W32 .W32 false (.gpr 26#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff0#64) }
    ],
    term := none }

-- Block 262 (%0=x27, %1=x24, %2=x15, %3=x25, %4=x19, %5=x28, %6=x20, %7=x14, %8=x23, %9=x5, %10=x4, %11=x6, %12=x1, %13=x0, %14=x8, %15=x22, %16=x30, %17=x3)
@[expose] def decompress_ir_262 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %18
      .pure .trunc64to32 [18],  -- %19
      .pure .or32 [1, 0],  -- %20
      .pure (.const32 0x0#32) [],  -- %21
      .pure .trunc64to32 [20],  -- %22
      .pure .or32 [1, 0],  -- %23
      .pure (.const32 0x0#32) [],  -- %24
      .pure .trunc64to32 [22],  -- %25
      .pure .or32 [1, 0],  -- %26
      .pure (.const32 0x0#32) [],  -- %27
      .pure .trunc64to32 [24],  -- %28
      .pure .or32 [1, 0],  -- %29
      .pure (.const32 0x0#32) [],  -- %30
      .pure .trunc64to32 [26],  -- %31
      .pure .or32 [1, 0],  -- %32
      .pure (.const64 0x0#64) [],  -- %33
      .pure .or64 [0, 28],  -- %34
      .pure (.const32 0x0#32) [],  -- %35
      .pure .trunc64to32 [29],  -- %36
      .pure .or32 [1, 0],  -- %37
      .pure (.const32 0x0#32) [],  -- %38
      .pure .trunc64to32 [31],  -- %39
      .pure .or32 [1, 0],  -- %40
      .pure (.const64 0x0#64) [],  -- %41
      .pure .or64 [0, 33],  -- %42
      .pure (.allocaAddr 0 136) [],  -- %43
      .pure (.const64 0xffffffffffffffd4#64) [],  -- %44
      .pure .add64 [1, 0],  -- %45
      .load .X64 false true 0,  -- %46
      .pure .trunc64to32 [0],  -- %47
      .pure (.lsr64Imm 32) [1],  -- %48
      .pure .trunc64to32 [0],  -- %49
      .pure (.const32 0x0#32) [],  -- %50
      .pure .trunc64to32 [41],  -- %51
      .pure .or32 [1, 0],  -- %52
      .pure (.const64 0x0#64) [],  -- %53
      .pure .or64 [0, 43],  -- %54
      .pure (.const64 0x0#64) [],  -- %55
      .pure .or64 [0, 44],  -- %56
      .pure (.allocaAddr 0 136) [],  -- %57
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %58
      .pure .add64 [1, 0],  -- %59
      .loadPair64 0,  -- %60..%61
      .pure (.const32 0x0#32) [],  -- %62
      .pure .trunc64to32 [50],  -- %63
      .pure .or32 [1, 0],  -- %64
      .pure (.allocaAddr 0 136) [],  -- %65
      .pure (.const64 0xffffffffffffffe0#64) [],  -- %66
      .pure .add64 [1, 0],  -- %67
      .loadPair64 0,  -- %68..%69
      .pure (.const64 0x20#64) [],  -- %70
      .pure .add64 [57, 0],  -- %71
      .load .W32 false false 0,  -- %72
      .pure (.allocaAddr 0 136) [],  -- %73
      .pure (.const64 0xfffffffffffffff0#64) [],  -- %74
      .pure .add64 [1, 0],  -- %75
      .load .W32 false false 0,  -- %76
      .pure .zext32to64 [4],  -- %77
      .pure .zext32to64 [40],  -- %78
      .pure .zext32to64 [2],  -- %79
      .pure .zext32to64 [30],  -- %80
      .pure .zext32to64 [33],  -- %81
      .pure .zext32to64 [55],  -- %82
      .pure .zext32to64 [59],  -- %83
      .pure .zext32to64 [43],  -- %84
      .pure .zext32to64 [64],  -- %85
      .pure .zext32to64 [33],  -- %86
      .pure .zext32to64 [54],  -- %87
      .pure .zext32to64 [58],  -- %88
      .pure .zext32to64 [24]  -- %89
    ],
    term := .jump 263 [12, 75, 11, 76, 10, 74, 28, 73, 9, 8, 29, 7, 55, 72, 6, 5, 35, 4, 3, 2, 1, 0, 21, 33, 47, 20] }

theorem decompress_blk262_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_262 decompress_blk_262 = true := by
  decide +kernel

theorem decompress_blk262_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 262 decompress_blk_262 == some decompress_ir_262) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_263 : List (BitVec 8) :=
  [0x69#8, 0x25#8, 0xc8#8, 0x1a#8, 0xeb#8, 0x03#8, 0x07#8, 0x2a#8, 0x08#8, 0x24#8, 0x00#8, 0xb9#8, 0x29#8, 0x1d#8, 0x00#8, 0x12#8, 0x3f#8, 0x65#8, 0x01#8, 0x71#8, 0xe1#8, 0x12#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_263 : FnMachBlock :=
  { startOff := 6580,
    insts := [
      { inst := .dataProc2 .W32 .LSRV (.gpr 9#5) (.gpr 11#5) (.gpr 8#5) },
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.xzr) (.gpr 7#5) .LSL 0 },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) },
      { inst := .logicalImm .W32 .AND (.gpr 9#5) (.gpr 9#5) 0xff000000ff#64 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 9#5) 89#12 false }
    ],
    term := some { inst := .bCond .NE 0x25c#64 } }

-- Block 263 (%0=x11, %1=x8, %2=x7, %3=x0, %4=x26, %5=x22, %6=x6, %7=x30, %8=x20, %9=x15, %10=x19, %11=x18, %12=x2, %13=x3, %14=x21, %15=x28, %16=x5, %17=x17, %18=x23, %19=x16, %20=x27, %21=x24, %22=x14, %23=x4, %24=x25, %25=x1)
@[expose] def decompress_ir_263 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [25],  -- %26
      .pure .trunc64to32 [25],  -- %27
      .pure .lsr32 [1, 0],  -- %28
      .pure (.const32 0x0#32) [],  -- %29
      .pure .trunc64to32 [27],  -- %30
      .pure .or32 [1, 0],  -- %31
      .pure (.const64 0x24#64) [],  -- %32
      .pure .add64 [29, 0],  -- %33
      .pure .trunc64to32 [32],  -- %34
      .store .W32 1 0,  -- effect
      .pure (.const32 0xff#32) [],  -- %35
      .pure .and32 [7, 0],  -- %36
      .pure (.const32 0x59#32) [],  -- %37
      .pure .sub32 [1, 0],  -- %38
      .pure .subFlags32 [2, 1],  -- %39
      .pure .zext32to64 [8],  -- %40
      .pure .zext32to64 [9]  -- %41
    ],
    term := .condBr (.flags .NE 2) 285 [37, 36, 35, 34, 33, 1, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16] 264 [0, 40, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16] }

theorem decompress_blk263_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_263 decompress_blk_263 = true := by
  decide +kernel

theorem decompress_blk263_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 263 decompress_blk_263 == some decompress_ir_263) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_264 : List (BitVec 8) :=
  [0xe7#8, 0x03#8, 0x0b#8, 0x2a#8, 0x29#8, 0x02#8, 0x80#8, 0x52#8, 0x08#8, 0x21#8, 0x00#8, 0x71#8, 0x09#8, 0x08#8, 0x00#8, 0xb9#8, 0x2b#8, 0x0a#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_264 : FnMachBlock :=
  { startOff := 6604,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 7#5) (.xzr) (.gpr 11#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x11#16 0 },
      { inst := .addSubImm .W32 .SUBS (.gpr 8#5) (.gpr 8#5) 8#12 false },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 0#5) 0x8#64) }
    ],
    term := some { inst := .bCond .LT 0x144#64 } }

-- Block 264 (%0=x11, %1=x8, %2=x0, %3=x26, %4=x22, %5=x6, %6=x30, %7=x20, %8=x15, %9=x19, %10=x18, %11=x2, %12=x3, %13=x21, %14=x28, %15=x5, %16=x17, %17=x23, %18=x16, %19=x27, %20=x24, %21=x14, %22=x4, %23=x25, %24=x1)
@[expose] def decompress_ir_264 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %25
      .pure .trunc64to32 [25],  -- %26
      .pure .or32 [1, 0],  -- %27
      .pure (.const32 0x11#32) [],  -- %28
      .pure .trunc64to32 [27],  -- %29
      .pure (.const32 0x8#32) [],  -- %30
      .pure .sub32 [1, 0],  -- %31
      .pure .subFlags32 [2, 1],  -- %32
      .pure (.const64 0x8#64) [],  -- %33
      .pure .add64 [31, 0],  -- %34
      .store .W32 0 6,  -- effect
      .pure .zext32to64 [3],  -- %35
      .pure .zext32to64 [8],  -- %36
      .pure .zext32to64 [5],  -- %37
      .pure .zext32to64 [10]  -- %38
    ],
    term := .condBr (.flags .LT 6) 275 [36, 3, 2, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14] 265 [36, 1, 0, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14] }

theorem decompress_blk264_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_264 decompress_blk_264 = true := by
  decide +kernel

theorem decompress_blk264_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 264 decompress_blk_264 == some decompress_ir_264) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_265 : List (BitVec 8) :=
  [0x0b#8, 0x20#8, 0x40#8, 0xb9#8]

@[expose] def decompress_blk_265 : FnMachBlock :=
  { startOff := 6624,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.gpr 0#5) 0x20#64) }
    ],
    term := none }

-- Block 265 (%0=x0, %1=x8, %2=x7, %3=x26, %4=x22, %5=x6, %6=x30, %7=x20, %8=x15, %9=x19, %10=x18, %11=x2, %12=x3, %13=x21, %14=x28, %15=x5, %16=x17, %17=x23, %18=x16, %19=x27, %20=x24, %21=x14, %22=x4, %23=x25, %24=x1)
@[expose] def decompress_ir_265 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x20#64) [],  -- %25
      .pure .add64 [25, 0],  -- %26
      .load .W32 false false 0,  -- %27
      .pure .zext32to64 [0]  -- %28
    ],
    term := .jump 266 [0, 27, 26, 25, 28, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk265_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_265 decompress_blk_265 = true := by
  decide +kernel

theorem decompress_blk265_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 265 decompress_blk_265 == some decompress_ir_265) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_266 : List (BitVec 8) :=
  [0x69#8, 0x25#8, 0xc8#8, 0x1a#8, 0xeb#8, 0x03#8, 0x07#8, 0x2a#8, 0xe7#8, 0x03#8, 0x1a#8, 0x2a#8, 0xba#8, 0x43#8, 0x5b#8, 0xb8#8, 0x08#8, 0x24#8, 0x00#8, 0xb9#8, 0x29#8, 0x1d#8, 0x00#8, 0x12#8, 0x3f#8, 0x99#8, 0x00#8, 0x71#8, 0xa1#8, 0x1c#8, 0x01#8, 0x54#8]

@[expose] def decompress_blk_266 : FnMachBlock :=
  { startOff := 6628,
    insts := [
      { inst := .dataProc2 .W32 .LSRV (.gpr 9#5) (.gpr 11#5) (.gpr 8#5) },
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.xzr) (.gpr 7#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 7#5) (.xzr) (.gpr 26#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 26#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffb4#64) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) },
      { inst := .logicalImm .W32 .AND (.gpr 9#5) (.gpr 9#5) 0xff000000ff#64 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 9#5) 38#12 false }
    ],
    term := some { inst := .bCond .NE 0x2394#64 } }

-- Block 266 (%0=x11, %1=x8, %2=x7, %3=x26, %4=x0, %5=x22, %6=x6, %7=x30, %8=x20, %9=x15, %10=x19, %11=x18, %12=x2, %13=x3, %14=x21, %15=x28, %16=x5, %17=x17, %18=x23, %19=x16, %20=x27, %21=x24, %22=x14, %23=x4, %24=x25, %25=x1)
@[expose] def decompress_ir_266 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [25],  -- %26
      .pure .trunc64to32 [25],  -- %27
      .pure .lsr32 [1, 0],  -- %28
      .pure (.const32 0x0#32) [],  -- %29
      .pure .trunc64to32 [27],  -- %30
      .pure .or32 [1, 0],  -- %31
      .pure (.const32 0x0#32) [],  -- %32
      .pure .trunc64to32 [29],  -- %33
      .pure .or32 [1, 0],  -- %34
      .pure (.allocaAddr 0 136) [],  -- %35
      .pure (.const64 0xffffffffffffffb4#64) [],  -- %36
      .pure .add64 [1, 0],  -- %37
      .load .W32 false false 0,  -- %38
      .pure (.const64 0x24#64) [],  -- %39
      .pure .add64 [35, 0],  -- %40
      .pure .trunc64to32 [39],  -- %41
      .store .W32 1 0,  -- effect
      .pure (.const32 0xff#32) [],  -- %42
      .pure .and32 [14, 0],  -- %43
      .pure (.const32 0x26#32) [],  -- %44
      .pure .sub32 [1, 0],  -- %45
      .pure .subFlags32 [2, 1],  -- %46
      .pure .zext32to64 [15],  -- %47
      .pure .zext32to64 [13],  -- %48
      .pure .zext32to64 [10],  -- %49
      .pure .zext32to64 [11],  -- %50
      .pure .zext32to64 [16],  -- %51
      .pure .zext32to64 [20]  -- %52
    ],
    term := .condBr (.flags .NE 6) 602 [47, 46, 45, 44, 5, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 4, 33, 32, 31, 3, 30, 29, 28, 27] 267 [51, 48, 39, 41, 28, 40, 38, 45, 31, 33, 35, 2, 1, 0, 29, 36, 34, 37, 32, 47, 46, 44, 43, 42, 30, 27] }

theorem decompress_blk266_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_266 decompress_blk_266 = true := by
  decide +kernel

theorem decompress_blk266_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 266 decompress_blk_266 == some decompress_ir_266) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_267 : List (BitVec 8) :=
  [0x49#8, 0x02#8, 0x80#8, 0x52#8, 0x08#8, 0x21#8, 0x00#8, 0x71#8, 0x09#8, 0x08#8, 0x00#8, 0xb9#8, 0x0b#8, 0x02#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_267 : FnMachBlock :=
  { startOff := 6660,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x12#16 0 },
      { inst := .addSubImm .W32 .SUBS (.gpr 8#5) (.gpr 8#5) 8#12 false },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 0#5) 0x8#64) }
    ],
    term := some { inst := .bCond .LT 0x40#64 } }

-- Block 267 (%0=x8, %1=x0, %2=x3, %3=x18, %4=x25, %5=x2, %6=x21, %7=x30, %8=x24, %9=x16, %10=x17, %11=x26, %12=x7, %13=x11, %14=x4, %15=x5, %16=x23, %17=x28, %18=x27, %19=x22, %20=x6, %21=x20, %22=x15, %23=x19, %24=x14, %25=x1)
@[expose] def decompress_ir_267 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x12#32) [],  -- %26
      .pure .trunc64to32 [26],  -- %27
      .pure (.const32 0x8#32) [],  -- %28
      .pure .sub32 [1, 0],  -- %29
      .pure .subFlags32 [2, 1],  -- %30
      .pure (.const64 0x8#64) [],  -- %31
      .pure .add64 [30, 0],  -- %32
      .store .W32 0 6,  -- effect
      .pure .zext32to64 [3],  -- %33
      .pure .zext32to64 [4]  -- %34
    ],
    term := .condBr (.flags .LT 4) 269 [32, 31, 30, 29, 28, 33, 27, 26, 25, 24, 23, 22, 21, 1, 15, 14, 13, 12, 11, 17, 19, 18, 16, 10, 20, 9] 268 [21, 33, 26, 20, 19, 18, 30, 17, 29, 25, 16, 31, 28, 24, 0, 32, 27, 22, 15, 23] }

theorem decompress_blk267_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_267 decompress_blk_267 = true := by
  decide +kernel

theorem decompress_blk267_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 267 decompress_blk_267 == some decompress_ir_267) = true := by
  decide +kernel

@[expose] def decompress_shard2_chunks : List (List (BitVec 8) × List (BitVec 8)) :=
  (List.append (List.append (List.append [([], decompress_blkBytes_183), ([], decompress_blkBytes_184), ([], decompress_blkBytes_185), ([], decompress_blkBytes_186), ([], decompress_blkBytes_187), ([], decompress_blkBytes_188), ([], decompress_blkBytes_189), ([], decompress_blkBytes_190), ([], decompress_blkBytes_191), ([], decompress_blkBytes_192)] [([], decompress_blkBytes_193), ([], decompress_blkBytes_194), ([], decompress_blkBytes_195), ([], decompress_blkBytes_196), ([], decompress_blkBytes_197), ([], decompress_blkBytes_198), ([], decompress_blkBytes_199), ([], decompress_blkBytes_200), ([], decompress_blkBytes_201), ([], decompress_blkBytes_202), ([], decompress_blkBytes_203)]) (List.append [([], decompress_blkBytes_204), ([], decompress_blkBytes_205), ([], decompress_blkBytes_206), ([], decompress_blkBytes_207), ([], decompress_blkBytes_208), ([], decompress_blkBytes_209), ([], decompress_blkBytes_210), ([], decompress_blkBytes_211), ([], decompress_blkBytes_212), ([], decompress_blkBytes_213)] [([], decompress_blkBytes_214), ([], decompress_blkBytes_215), ([], decompress_blkBytes_216), ([], decompress_blkBytes_217), ([], decompress_blkBytes_218), ([], decompress_blkBytes_219), ([], decompress_blkBytes_220), ([], decompress_blkBytes_221), ([], decompress_blkBytes_222), ([], decompress_blkBytes_223), ([], decompress_blkBytes_224)])) (List.append (List.append [([], decompress_blkBytes_225), ([], decompress_blkBytes_226), ([], decompress_blkBytes_227), ([], decompress_blkBytes_228), ([], decompress_blkBytes_229), ([], decompress_blkBytes_230), ([], decompress_blkBytes_231), ([], decompress_blkBytes_232), ([], decompress_blkBytes_233), ([], decompress_blkBytes_234)] [([], decompress_blkBytes_235), ([], decompress_blkBytes_236), ([], decompress_blkBytes_237), ([], decompress_blkBytes_238), ([], decompress_blkBytes_239), ([], decompress_blkBytes_240), ([], decompress_blkBytes_241), ([], decompress_blkBytes_242), ([], decompress_blkBytes_243), ([], decompress_blkBytes_244), ([], decompress_blkBytes_245)]) (List.append [([], decompress_blkBytes_246), ([], decompress_blkBytes_247), ([], decompress_blkBytes_248), ([], decompress_blkBytes_249), ([], decompress_blkBytes_250), ([], decompress_blkBytes_251), ([], decompress_blkBytes_252), ([], decompress_blkBytes_253), ([], decompress_blkBytes_254), ([], decompress_blkBytes_255), ([], decompress_blkBytes_256)] [([], decompress_blkBytes_257), ([], decompress_blkBytes_258), ([], decompress_blkBytes_259), ([], decompress_blkBytes_260), ([], decompress_blkBytes_261), ([], decompress_blkBytes_262), ([], decompress_blkBytes_263), ([], decompress_blkBytes_264), ([], decompress_blkBytes_265), ([], decompress_blkBytes_266), ([], decompress_blkBytes_267)])))

@[expose] def decompress_shard2_blks : List FnMachBlock :=
  (List.append (List.append (List.append [decompress_blk_183, decompress_blk_184, decompress_blk_185, decompress_blk_186, decompress_blk_187, decompress_blk_188, decompress_blk_189, decompress_blk_190, decompress_blk_191, decompress_blk_192] [decompress_blk_193, decompress_blk_194, decompress_blk_195, decompress_blk_196, decompress_blk_197, decompress_blk_198, decompress_blk_199, decompress_blk_200, decompress_blk_201, decompress_blk_202, decompress_blk_203]) (List.append [decompress_blk_204, decompress_blk_205, decompress_blk_206, decompress_blk_207, decompress_blk_208, decompress_blk_209, decompress_blk_210, decompress_blk_211, decompress_blk_212, decompress_blk_213] [decompress_blk_214, decompress_blk_215, decompress_blk_216, decompress_blk_217, decompress_blk_218, decompress_blk_219, decompress_blk_220, decompress_blk_221, decompress_blk_222, decompress_blk_223, decompress_blk_224])) (List.append (List.append [decompress_blk_225, decompress_blk_226, decompress_blk_227, decompress_blk_228, decompress_blk_229, decompress_blk_230, decompress_blk_231, decompress_blk_232, decompress_blk_233, decompress_blk_234] [decompress_blk_235, decompress_blk_236, decompress_blk_237, decompress_blk_238, decompress_blk_239, decompress_blk_240, decompress_blk_241, decompress_blk_242, decompress_blk_243, decompress_blk_244, decompress_blk_245]) (List.append [decompress_blk_246, decompress_blk_247, decompress_blk_248, decompress_blk_249, decompress_blk_250, decompress_blk_251, decompress_blk_252, decompress_blk_253, decompress_blk_254, decompress_blk_255, decompress_blk_256] [decompress_blk_257, decompress_blk_258, decompress_blk_259, decompress_blk_260, decompress_blk_261, decompress_blk_262, decompress_blk_263, decompress_blk_264, decompress_blk_265, decompress_blk_266, decompress_blk_267])))

@[expose] def decompress_shard2_irs : List BasicBlock :=
  (List.append (List.append (List.append [decompress_ir_183, decompress_ir_184, decompress_ir_185, decompress_ir_186, decompress_ir_187, decompress_ir_188, decompress_ir_189, decompress_ir_190, decompress_ir_191, decompress_ir_192] [decompress_ir_193, decompress_ir_194, decompress_ir_195, decompress_ir_196, decompress_ir_197, decompress_ir_198, decompress_ir_199, decompress_ir_200, decompress_ir_201, decompress_ir_202, decompress_ir_203]) (List.append [decompress_ir_204, decompress_ir_205, decompress_ir_206, decompress_ir_207, decompress_ir_208, decompress_ir_209, decompress_ir_210, decompress_ir_211, decompress_ir_212, decompress_ir_213] [decompress_ir_214, decompress_ir_215, decompress_ir_216, decompress_ir_217, decompress_ir_218, decompress_ir_219, decompress_ir_220, decompress_ir_221, decompress_ir_222, decompress_ir_223, decompress_ir_224])) (List.append (List.append [decompress_ir_225, decompress_ir_226, decompress_ir_227, decompress_ir_228, decompress_ir_229, decompress_ir_230, decompress_ir_231, decompress_ir_232, decompress_ir_233, decompress_ir_234] [decompress_ir_235, decompress_ir_236, decompress_ir_237, decompress_ir_238, decompress_ir_239, decompress_ir_240, decompress_ir_241, decompress_ir_242, decompress_ir_243, decompress_ir_244, decompress_ir_245]) (List.append [decompress_ir_246, decompress_ir_247, decompress_ir_248, decompress_ir_249, decompress_ir_250, decompress_ir_251, decompress_ir_252, decompress_ir_253, decompress_ir_254, decompress_ir_255, decompress_ir_256] [decompress_ir_257, decompress_ir_258, decompress_ir_259, decompress_ir_260, decompress_ir_261, decompress_ir_262, decompress_ir_263, decompress_ir_264, decompress_ir_265, decompress_ir_266, decompress_ir_267])))

theorem decompress_shard2_mach :
    ListForall2 (fun (p : List (BitVec 8) × List (BitVec 8)) (b : FnMachBlock) => checkFnMachBlockBytes bZ2_decompressAtom.relocs p.2 b = true)
      decompress_shard2_chunks decompress_shard2_blks :=
  (ListForall2.append (ListForall2.append (ListForall2.append (.cons decompress_blk183_mach (.cons decompress_blk184_mach (.cons decompress_blk185_mach (.cons decompress_blk186_mach (.cons decompress_blk187_mach (.cons decompress_blk188_mach (.cons decompress_blk189_mach (.cons decompress_blk190_mach (.cons decompress_blk191_mach (.cons decompress_blk192_mach .nil)))))))))) (.cons decompress_blk193_mach (.cons decompress_blk194_mach (.cons decompress_blk195_mach (.cons decompress_blk196_mach (.cons decompress_blk197_mach (.cons decompress_blk198_mach (.cons decompress_blk199_mach (.cons decompress_blk200_mach (.cons decompress_blk201_mach (.cons decompress_blk202_mach (.cons decompress_blk203_mach .nil)))))))))))) (ListForall2.append (.cons decompress_blk204_mach (.cons decompress_blk205_mach (.cons decompress_blk206_mach (.cons decompress_blk207_mach (.cons decompress_blk208_mach (.cons decompress_blk209_mach (.cons decompress_blk210_mach (.cons decompress_blk211_mach (.cons decompress_blk212_mach (.cons decompress_blk213_mach .nil)))))))))) (.cons decompress_blk214_mach (.cons decompress_blk215_mach (.cons decompress_blk216_mach (.cons decompress_blk217_mach (.cons decompress_blk218_mach (.cons decompress_blk219_mach (.cons decompress_blk220_mach (.cons decompress_blk221_mach (.cons decompress_blk222_mach (.cons decompress_blk223_mach (.cons decompress_blk224_mach .nil))))))))))))) (ListForall2.append (ListForall2.append (.cons decompress_blk225_mach (.cons decompress_blk226_mach (.cons decompress_blk227_mach (.cons decompress_blk228_mach (.cons decompress_blk229_mach (.cons decompress_blk230_mach (.cons decompress_blk231_mach (.cons decompress_blk232_mach (.cons decompress_blk233_mach (.cons decompress_blk234_mach .nil)))))))))) (.cons decompress_blk235_mach (.cons decompress_blk236_mach (.cons decompress_blk237_mach (.cons decompress_blk238_mach (.cons decompress_blk239_mach (.cons decompress_blk240_mach (.cons decompress_blk241_mach (.cons decompress_blk242_mach (.cons decompress_blk243_mach (.cons decompress_blk244_mach (.cons decompress_blk245_mach .nil)))))))))))) (ListForall2.append (.cons decompress_blk246_mach (.cons decompress_blk247_mach (.cons decompress_blk248_mach (.cons decompress_blk249_mach (.cons decompress_blk250_mach (.cons decompress_blk251_mach (.cons decompress_blk252_mach (.cons decompress_blk253_mach (.cons decompress_blk254_mach (.cons decompress_blk255_mach (.cons decompress_blk256_mach .nil))))))))))) (.cons decompress_blk257_mach (.cons decompress_blk258_mach (.cons decompress_blk259_mach (.cons decompress_blk260_mach (.cons decompress_blk261_mach (.cons decompress_blk262_mach (.cons decompress_blk263_mach (.cons decompress_blk264_mach (.cons decompress_blk265_mach (.cons decompress_blk266_mach (.cons decompress_blk267_mach .nil))))))))))))))

theorem decompress_shard2_lift :
    ListForall2 (fun (p : FnMachBlock × Nat) (ir : BasicBlock) => (liftFnBlockFast decompressBlockOffs decompressHints p.2 p.1 .sysv == some ir) = true)
      (decompress_shard2_blks.zipIdx 183) decompress_shard2_irs :=
  (ListForall2.append_zipIdx 225 (ListForall2.append_zipIdx 204 (ListForall2.append_zipIdx 193 (.cons decompress_blk183_lift (.cons decompress_blk184_lift (.cons decompress_blk185_lift (.cons decompress_blk186_lift (.cons decompress_blk187_lift (.cons decompress_blk188_lift (.cons decompress_blk189_lift (.cons decompress_blk190_lift (.cons decompress_blk191_lift (.cons decompress_blk192_lift .nil)))))))))) (.cons decompress_blk193_lift (.cons decompress_blk194_lift (.cons decompress_blk195_lift (.cons decompress_blk196_lift (.cons decompress_blk197_lift (.cons decompress_blk198_lift (.cons decompress_blk199_lift (.cons decompress_blk200_lift (.cons decompress_blk201_lift (.cons decompress_blk202_lift (.cons decompress_blk203_lift .nil)))))))))))) (ListForall2.append_zipIdx 214 (.cons decompress_blk204_lift (.cons decompress_blk205_lift (.cons decompress_blk206_lift (.cons decompress_blk207_lift (.cons decompress_blk208_lift (.cons decompress_blk209_lift (.cons decompress_blk210_lift (.cons decompress_blk211_lift (.cons decompress_blk212_lift (.cons decompress_blk213_lift .nil)))))))))) (.cons decompress_blk214_lift (.cons decompress_blk215_lift (.cons decompress_blk216_lift (.cons decompress_blk217_lift (.cons decompress_blk218_lift (.cons decompress_blk219_lift (.cons decompress_blk220_lift (.cons decompress_blk221_lift (.cons decompress_blk222_lift (.cons decompress_blk223_lift (.cons decompress_blk224_lift .nil))))))))))))) (ListForall2.append_zipIdx 246 (ListForall2.append_zipIdx 235 (.cons decompress_blk225_lift (.cons decompress_blk226_lift (.cons decompress_blk227_lift (.cons decompress_blk228_lift (.cons decompress_blk229_lift (.cons decompress_blk230_lift (.cons decompress_blk231_lift (.cons decompress_blk232_lift (.cons decompress_blk233_lift (.cons decompress_blk234_lift .nil)))))))))) (.cons decompress_blk235_lift (.cons decompress_blk236_lift (.cons decompress_blk237_lift (.cons decompress_blk238_lift (.cons decompress_blk239_lift (.cons decompress_blk240_lift (.cons decompress_blk241_lift (.cons decompress_blk242_lift (.cons decompress_blk243_lift (.cons decompress_blk244_lift (.cons decompress_blk245_lift .nil)))))))))))) (ListForall2.append_zipIdx 257 (.cons decompress_blk246_lift (.cons decompress_blk247_lift (.cons decompress_blk248_lift (.cons decompress_blk249_lift (.cons decompress_blk250_lift (.cons decompress_blk251_lift (.cons decompress_blk252_lift (.cons decompress_blk253_lift (.cons decompress_blk254_lift (.cons decompress_blk255_lift (.cons decompress_blk256_lift .nil))))))))))) (.cons decompress_blk257_lift (.cons decompress_blk258_lift (.cons decompress_blk259_lift (.cons decompress_blk260_lift (.cons decompress_blk261_lift (.cons decompress_blk262_lift (.cons decompress_blk263_lift (.cons decompress_blk264_lift (.cons decompress_blk265_lift (.cons decompress_blk266_lift (.cons decompress_blk267_lift .nil))))))))))))))

end Bzip2ProofLib.Decomp.BZ2_decompress
