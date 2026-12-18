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

@[expose] def decompress_blkBytes_447 : List (BitVec 8) :=
  [0xf5#8, 0x03#8, 0x18#8, 0x2a#8, 0xf2#8, 0x03#8, 0x0f#8, 0x2a#8, 0xfb#8, 0x03#8, 0x19#8, 0x2a#8, 0x65#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_447 : FnMachBlock :=
  { startOff := 11128,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 21#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 18#5) (.xzr) (.gpr 15#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 27#5) (.xzr) (.gpr 25#5) .LSL 0 }
    ],
    term := some { inst := .b 0xfffffffffffffd94#64 } }

-- Block 447 (%0=x24, %1=x15, %2=x25, %3=x28, %4=x20, %5=x14, %6=x19, %7=x23, %8=x5, %9=x4, %10=x6, %11=x1, %12=x22, %13=x30, %14=x3, %15=x17, %16=x26, %17=x0)
@[expose] def decompress_ir_447 : BasicBlock :=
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
      .pure .zext32to64 [3],  -- %27
      .pure .zext32to64 [7],  -- %28
      .pure .zext32to64 [2]  -- %29
    ],
    term := .jump 426 [26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 2, 15, 1, 14, 0, 13, 12] }

theorem decompress_blk447_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_447 decompress_blk_447 = true := by
  decide +kernel

theorem decompress_blk447_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 447 decompress_blk_447 == some decompress_ir_447) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_448 : List (BitVec 8) :=
  [0x09#8, 0x00#8, 0x40#8, 0xf9#8, 0xf5#8, 0x03#8, 0x18#8, 0x2a#8, 0xf8#8, 0x03#8, 0x01#8, 0x2a#8, 0xa1#8, 0x83#8, 0x5e#8, 0xf8#8, 0xf1#8, 0x03#8, 0x1b#8, 0x2a#8, 0xf2#8, 0x03#8, 0x0f#8, 0x2a#8, 0x2a#8, 0x09#8, 0x40#8, 0xb9#8, 0xfb#8, 0x03#8, 0x19#8, 0x2a#8, 0xf0#8, 0x03#8, 0x13#8, 0x2a#8, 0xf9#8, 0x03#8, 0x17#8, 0xaa#8, 0xf7#8, 0x03#8, 0x05#8, 0x2a#8, 0x4b#8, 0x05#8, 0x00#8, 0x51#8, 0x05#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_448 : FnMachBlock :=
  { startOff := 11144,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 21#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 24#5) (.xzr) (.gpr 1#5) .LSL 0 },
      { inst := .ldr .W64 .X64 false (.gpr 1#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffe8#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 17#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 18#5) (.xzr) (.gpr 15#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 9#5) 0x8#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 27#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 16#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 25#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 23#5) (.xzr) (.gpr 5#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUB (.gpr 11#5) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .b 0x14#64 } }

-- Block 448 (%0=x0, %1=x24, %2=x1, %3=x27, %4=x15, %5=x25, %6=x19, %7=x23, %8=x5, %9=x20, %10=x4, %11=x6, %12=x28, %13=x14, %14=x8, %15=x22, %16=x30, %17=x3, %18=x26)
@[expose] def decompress_ir_448 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .X64 false true 18,  -- %19
      .pure (.const32 0x0#32) [],  -- %20
      .pure .trunc64to32 [19],  -- %21
      .pure .or32 [1, 0],  -- %22
      .pure (.const32 0x0#32) [],  -- %23
      .pure .trunc64to32 [21],  -- %24
      .pure .or32 [1, 0],  -- %25
      .pure (.allocaAddr 0 136) [],  -- %26
      .pure (.const64 0xffffffffffffffe8#64) [],  -- %27
      .pure .add64 [1, 0],  -- %28
      .load .X64 false true 0,  -- %29
      .pure (.const32 0x0#32) [],  -- %30
      .pure .trunc64to32 [27],  -- %31
      .pure .or32 [1, 0],  -- %32
      .pure (.const32 0x0#32) [],  -- %33
      .pure .trunc64to32 [29],  -- %34
      .pure .or32 [1, 0],  -- %35
      .pure (.const64 0x8#64) [],  -- %36
      .pure .add64 [17, 0],  -- %37
      .load .W32 false false 0,  -- %38
      .pure (.const32 0x0#32) [],  -- %39
      .pure .trunc64to32 [34],  -- %40
      .pure .or32 [1, 0],  -- %41
      .pure (.const32 0x0#32) [],  -- %42
      .pure .trunc64to32 [36],  -- %43
      .pure .or32 [1, 0],  -- %44
      .pure (.const64 0x0#64) [],  -- %45
      .pure .or64 [0, 38],  -- %46
      .pure (.const32 0x0#32) [],  -- %47
      .pure .trunc64to32 [39],  -- %48
      .pure .or32 [1, 0],  -- %49
      .pure (.const32 0x1#32) [],  -- %50
      .pure .sub32 [12, 0],  -- %51
      .pure .zext32to64 [0],  -- %52
      .pure .zext32to64 [17],  -- %53
      .pure .zext32to64 [31],  -- %54
      .pure .zext32to64 [22],  -- %55
      .pure .zext32to64 [6],  -- %56
      .pure .zext32to64 [12],  -- %57
      .pure .zext32to64 [16],  -- %58
      .pure .zext32to64 [33]  -- %59
    ],
    term := .jump 450 [7, 50, 49, 48, 47, 46, 40, 59, 45, 44, 43, 6, 42, 5, 4, 3, 2, 1, 0, 41, 13, 30, 53, 51] }

theorem decompress_blk448_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_448 decompress_blk_448 = true := by
  decide +kernel

theorem decompress_blk448_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 448 decompress_blk_448 == some decompress_ir_448) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_449 : List (BitVec 8) :=
  [0x0c#8, 0x21#8, 0x00#8, 0x51#8, 0x6b#8, 0x05#8, 0x00#8, 0x51#8, 0x9f#8, 0x21#8, 0x00#8, 0x31#8, 0x8c#8, 0xf2#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_449 : FnMachBlock :=
  { startOff := 11196,
    insts := [
      { inst := .addSubImm .W32 .SUB (.gpr 12#5) (.gpr 8#5) 8#12 false },
      { inst := .addSubImm .W32 .SUB (.gpr 11#5) (.gpr 11#5) 1#12 false },
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 12#5) 8#12 false }
    ],
    term := some { inst := .bCond .GT 0xfffffffffffffe50#64 } }

-- Block 449 (%0=x8, %1=x11, %2=x10, %3=x0, %4=x24, %5=x25, %6=x27, %7=x18, %8=x21, %9=x17, %10=x19, %11=x28, %12=x14, %13=x20, %14=x5, %15=x4, %16=x6, %17=x9, %18=x26, %19=x30, %20=x22, %21=x3, %22=x23, %23=x16, %24=x1)
@[expose] def decompress_ir_449 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [24],  -- %25
      .pure (.const32 0x8#32) [],  -- %26
      .pure .sub32 [1, 0],  -- %27
      .pure .trunc64to32 [26],  -- %28
      .pure (.const32 0x1#32) [],  -- %29
      .pure .sub32 [1, 0],  -- %30
      .pure (.const32 0x8#32) [],  -- %31
      .pure .add32 [4, 0],  -- %32
      .pure .addFlags32 [5, 1],  -- %33
      .pure .zext32to64 [3]  -- %34
    ],
    term := .condBr (.flags .GT 1) 435 [34, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 16, 15, 14, 13, 10] 450 [0, 21, 19, 18, 23, 22, 17, 31, 34, 14, 15, 27, 13, 26, 25, 12, 11, 28, 30, 16, 29, 10, 24, 20] }

theorem decompress_blk449_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_449 decompress_blk_449 = true := by
  decide +kernel

theorem decompress_blk449_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 449 decompress_blk_449 == some decompress_ir_449) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_450 : List (BitVec 8) :=
  [0x7f#8, 0x05#8, 0x00#8, 0x31#8, 0xe0#8, 0x06#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_450 : FnMachBlock :=
  { startOff := 11212,
    insts := [
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 11#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0xdc#64 } }

-- Block 450 (%0=x11, %1=x20, %2=x4, %3=x6, %4=x28, %5=x14, %6=x9, %7=x0, %8=x8, %9=x22, %10=x30, %11=x18, %12=x3, %13=x21, %14=x17, %15=x23, %16=x16, %17=x27, %18=x24, %19=x26, %20=x25, %21=x1, %22=x19, %23=x5)
@[expose] def decompress_ir_450 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [23],  -- %24
      .pure (.const32 0x1#32) [],  -- %25
      .pure .add32 [1, 0],  -- %26
      .pure .addFlags32 [2, 1]  -- %27
    ],
    term := .condBr (.flags .EQ 0) 460 [26, 25, 24, 23, 22, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6] 451 [21, 20, 19, 27, 9, 7, 10, 16, 14, 13, 5, 23, 22, 26, 4, 25, 24, 8, 17, 18, 15, 12, 11, 6] }

theorem decompress_blk450_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_450 decompress_blk_450 = true := by
  decide +kernel

theorem decompress_blk450_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 450 decompress_blk_450 == some decompress_ir_450) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_451 : List (BitVec 8) :=
  [0x2c#8, 0x01#8, 0x40#8, 0xf9#8, 0x0a#8, 0x20#8, 0x40#8, 0xb9#8, 0x08#8, 0x21#8, 0x00#8, 0x11#8, 0x8d#8, 0x15#8, 0x40#8, 0x38#8, 0x2c#8, 0x01#8, 0x00#8, 0xf9#8, 0x2c#8, 0x0d#8, 0x40#8, 0xb9#8, 0xaa#8, 0x21#8, 0x0a#8, 0x2a#8, 0x8c#8, 0x05#8, 0x00#8, 0x31#8, 0x0a#8, 0x20#8, 0x04#8, 0x29#8, 0x2b#8, 0x31#8, 0x01#8, 0x29#8, 0x03#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_451 : FnMachBlock :=
  { startOff := 11220,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 12#5) (.Offset (.gpr 9#5) 0x0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 0#5) 0x20#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 8#5) 8#12 false },
      { inst := .ldr .W32 .B8 false (.gpr 13#5) (.PostIndex (.gpr 12#5) 0x1#64) },
      { inst := .str .X64 (.gpr 12#5) (.Offset (.gpr 9#5) 0x0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 12#5) (.Offset (.gpr 9#5) 0xc#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 10#5) (.gpr 13#5) (.gpr 10#5) .LSL 8 },
      { inst := .addSubImm .W32 .ADDS (.gpr 12#5) (.gpr 12#5) 1#12 false },
      { inst := .stp .W32 (.gpr 10#5) (.gpr 8#5) (.Offset (.gpr 0#5) 0x20#64) },
      { inst := .stp .W32 (.gpr 11#5) (.gpr 12#5) (.Offset (.gpr 9#5) 0x8#64) }
    ],
    term := some { inst := .bCond .CC 0xffffffffffffffc0#64 } }

-- Block 451 (%0=x9, %1=x0, %2=x8, %3=x11, %4=x24, %5=x25, %6=x27, %7=x18, %8=x21, %9=x17, %10=x19, %11=x28, %12=x14, %13=x20, %14=x5, %15=x4, %16=x6, %17=x26, %18=x30, %19=x22, %20=x3, %21=x23, %22=x16, %23=x1)
@[expose] def decompress_ir_451 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .X64 false true 23,  -- %24
      .pure (.const64 0x20#64) [],  -- %25
      .pure .add64 [24, 0],  -- %26
      .load .W32 false false 0,  -- %27
      .pure .trunc64to32 [25],  -- %28
      .pure (.const32 0x8#32) [],  -- %29
      .pure .add32 [1, 0],  -- %30
      .pure (.const64 0x1#64) [],  -- %31
      .pure .add64 [7, 0],  -- %32
      .load .B8 false false 8,  -- %33
      .store .X64 33 1,  -- effect
      .pure (.const64 0xc#64) [],  -- %34
      .pure .add64 [34, 0],  -- %35
      .load .W32 false false 0,  -- %36
      .pure (.shl32Imm 8) [9],  -- %37
      .pure .or32 [4, 0],  -- %38
      .pure (.const32 0x1#32) [],  -- %39
      .pure .add32 [3, 0],  -- %40
      .pure .addFlags32 [4, 1],  -- %41
      .pure .zext32to64 [3],  -- %42
      .pure .zext32to64 [12],  -- %43
      .pure (.shl64Imm 32) [0],  -- %44
      .pure .or64 [2, 0],  -- %45
      .pure (.const64 0x20#64) [],  -- %46
      .pure .add64 [45, 0],  -- %47
      .store .X64 0 2,  -- effect
      .pure .trunc64to32 [44],  -- %48
      .pure .zext32to64 [0],  -- %49
      .pure .zext32to64 [9],  -- %50
      .pure (.shl64Imm 32) [0],  -- %51
      .pure .or64 [2, 0],  -- %52
      .pure (.const64 0x8#64) [],  -- %53
      .pure .add64 [53, 0],  -- %54
      .store .X64 0 2,  -- effect
      .pure .zext32to64 [24],  -- %55
      .pure .zext32to64 [17],  -- %56
      .pure .zext32to64 [26],  -- %57
      .pure .zext32to64 [19]  -- %58
    ],
    term := .condBr (.flags .CC 17) 449 [3, 55, 2, 57, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 58, 41, 40, 39, 38, 37, 36, 35] 452 [58, 1, 55, 0, 57, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35] }

theorem decompress_blk451_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_451 decompress_blk_451 = true := by
  decide +kernel

theorem decompress_blk451_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 451 decompress_blk_451 == some decompress_ir_451) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_452 : List (BitVec 8) :=
  [0x2c#8, 0x11#8, 0x40#8, 0xb9#8, 0x8c#8, 0x05#8, 0x00#8, 0x11#8, 0x2c#8, 0x11#8, 0x00#8, 0xb9#8, 0xec#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_452 : FnMachBlock :=
  { startOff := 11264,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 12#5) (.gpr 12#5) 1#12 false },
      { inst := .str .W32 (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) }
    ],
    term := some { inst := .b 0xffffffffffffffb0#64 } }

-- Block 452 (%0=x9, %1=x8, %2=x11, %3=x10, %4=x0, %5=x24, %6=x25, %7=x27, %8=x18, %9=x21, %10=x17, %11=x19, %12=x28, %13=x14, %14=x20, %15=x5, %16=x4, %17=x6, %18=x26, %19=x30, %20=x22, %21=x3, %22=x23, %23=x16, %24=x1)
@[expose] def decompress_ir_452 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x10#64) [],  -- %25
      .pure .add64 [25, 0],  -- %26
      .load .W32 false false 0,  -- %27
      .pure (.const32 0x1#32) [],  -- %28
      .pure .add32 [1, 0],  -- %29
      .pure (.const64 0x10#64) [],  -- %30
      .pure .add64 [30, 0],  -- %31
      .store .W32 0 2  -- effect
    ],
    term := .jump 449 [30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 31, 13, 12, 11, 10, 9, 8, 7] }

theorem decompress_blk452_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_452 decompress_blk_452 = true := by
  decide +kernel

theorem decompress_blk452_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 452 decompress_blk_452 == some decompress_ir_452) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_453 : List (BitVec 8) :=
  [0xeb#8, 0x03#8, 0x07#8, 0x2a#8, 0x2e#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_453 : FnMachBlock :=
  { startOff := 11280,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.xzr) (.gpr 7#5) .LSL 0 }
    ],
    term := some { inst := .b 0xb8#64 } }

-- Block 453 (%0=x7, %1=x22, %2=x6, %3=x30, %4=x20, %5=x15, %6=x19, %7=x18, %8=x2, %9=x3, %10=x21, %11=x28, %12=x5, %13=x17, %14=x23, %15=x16, %16=x27, %17=x24, %18=x26, %19=x14, %20=x4, %21=x25, %22=x1)
@[expose] def decompress_ir_453 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %23
      .pure .trunc64to32 [23],  -- %24
      .pure .or32 [1, 0],  -- %25
      .pure .zext32to64 [0]  -- %26
    ],
    term := .jump 461 [25, 24, 23, 22, 0, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk453_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_453 decompress_blk_453 = true := by
  decide +kernel

theorem decompress_blk453_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 453 decompress_blk_453 == some decompress_ir_453) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_454 : List (BitVec 8) :=
  [0xe5#8, 0x03#8, 0x1f#8, 0x2a#8, 0x14#8, 0x04#8, 0x80#8, 0x52#8]

@[expose] def decompress_blk_454 : FnMachBlock :=
  { startOff := 11288,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 5#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 20#5) 0x20#16 0 }
    ],
    term := none }

-- Block 454 (%0=x21, %1=x26, %2=x23, %3=x25, %4=x27, %5=x28, %6=x19, %7=x24, %8=x22)
@[expose] def decompress_ir_454 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %9
      .pure (.const32 0x0#32) [],  -- %10
      .pure .or32 [1, 0],  -- %11
      .pure (.const32 0x20#32) [],  -- %12
      .pure .zext32to64 [0],  -- %13
      .pure .zext32to64 [2]  -- %14
    ],
    term := .jump 455 [1, 14, 13, 12, 11, 0, 10, 9, 8, 7, 6] }

theorem decompress_blk454_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_454 decompress_blk_454 = true := by
  decide +kernel

theorem decompress_blk454_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 454 decompress_blk_454 == some decompress_ir_454) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_455 : List (BitVec 8) :=
  [0x48#8, 0x20#8, 0x80#8, 0x52#8, 0xa9#8, 0x83#8, 0x5d#8, 0xf8#8, 0xe4#8, 0x03#8, 0x14#8, 0x2a#8, 0xa3#8, 0x6a#8, 0x08#8, 0x9b#8, 0xa8#8, 0x1e#8, 0x15#8, 0x8b#8, 0xe6#8, 0x03#8, 0x17#8, 0x2a#8, 0x08#8, 0xf1#8, 0x7d#8, 0xd3#8, 0x20#8, 0x01#8, 0x08#8, 0x8b#8, 0xa9#8, 0x83#8, 0x5c#8, 0xf8#8, 0x22#8, 0x03#8, 0x08#8, 0x8b#8, 0x21#8, 0x01#8, 0x08#8, 0x8b#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x74#8, 0x7b#8, 0x35#8, 0xb8#8, 0xb5#8, 0x06#8, 0x00#8, 0x91#8, 0x9c#8, 0x0b#8, 0x04#8, 0x91#8, 0xbf#8, 0x02#8, 0x13#8, 0xeb#8, 0xe0#8, 0x03#8, 0x18#8, 0xaa#8, 0xe8#8, 0x03#8, 0x17#8, 0x2a#8, 0x80#8, 0x03#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_455 : FnMachBlock :=
  { startOff := 11296,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x102#16 0 },
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffd8#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 4#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .dataProc3 .W64 .MADD (.gpr 3#5) (.gpr 21#5) (.gpr 8#5) (.gpr 26#5) },
      { inst := .addSubShift .W64 .ADD (.gpr 8#5) (.gpr 21#5) (.gpr 21#5) .LSL 7 },
      { inst := .logicalShift .W32 .ORR (.gpr 6#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .bitfield .W64 .UBFM (.gpr 8#5) (.gpr 8#5) 61 60 },
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 9#5) (.gpr 8#5) .LSL 0 },
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffc8#64) },
      { inst := .addSubShift .W64 .ADD (.gpr 2#5) (.gpr 25#5) (.gpr 8#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 1#5) (.gpr 9#5) (.gpr 8#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym "BZ2_hbCreateDecodeTables" false) 7 0 },
      { inst := .str .W32 (.gpr 20#5) (.RegOffset (.gpr 27#5) (.gpr 21#5) .UXTX 2) },
      { inst := .addSubImm .W64 .ADD (.gpr 21#5) (.gpr 21#5) 1#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 28#5) (.gpr 28#5) 258#12 false },
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 21#5) (.gpr 19#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 8#5) (.xzr) (.gpr 23#5) .LSL 0 }
    ],
    term := some { inst := .bCond .EQ 0x70#64 } }

-- Block 455 (%0=x20, %1=x21, %2=x26, %3=x23, %4=x25, %5=x5, %6=x27, %7=x28, %8=x19, %9=x24, %10=x22)
@[expose] def decompress_ir_455 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x102#32) [],  -- %11
      .pure (.allocaAddr 0 136) [],  -- %12
      .pure (.const64 0xffffffffffffffd8#64) [],  -- %13
      .pure .add64 [1, 0],  -- %14
      .load .X64 false true 0,  -- %15
      .pure (.const32 0x0#32) [],  -- %16
      .pure .trunc64to32 [16],  -- %17
      .pure .or32 [1, 0],  -- %18
      .pure .zext32to64 [7],  -- %19
      .pure .madd64 [18, 0, 17],  -- %20
      .pure (.shl64Imm 7) [19],  -- %21
      .pure .add64 [20, 0],  -- %22
      .pure (.const32 0x0#32) [],  -- %23
      .pure .trunc64to32 [20],  -- %24
      .pure .or32 [1, 0],  -- %25
      .pure (.shl64Imm 3) [3],  -- %26
      .pure .add64 [11, 0],  -- %27
      .pure (.allocaAddr 0 136) [],  -- %28
      .pure (.const64 0xffffffffffffffc8#64) [],  -- %29
      .pure .add64 [1, 0],  -- %30
      .load .X64 false true 0,  -- %31
      .pure .add64 [27, 5],  -- %32
      .pure .add64 [1, 6],  -- %33
      .pure .zext32to64 [15],  -- %34
      .pure .zext32to64 [9],  -- %35
      .call 1 [8, 2, 3, 15, 1, 30, 0] 0,  -- call (void)
      .pure (.shl64Imm 2) [34],  -- %36
      .pure .add64 [30, 0],  -- %37
      .pure .trunc64to32 [37],  -- %38
      .store .W32 1 0,  -- effect
      .pure (.const64 0x1#64) [],  -- %39
      .pure .add64 [38, 0],  -- %40
      .pure (.const64 0x102#64) [],  -- %41
      .pure .add64 [34, 0],  -- %42
      .pure .sub64 [2, 34],  -- %43
      .pure .subFlags64 [3, 35],  -- %44
      .pure (.const64 0x0#64) [],  -- %45
      .pure .or64 [0, 36],  -- %46
      .pure (.const32 0x0#32) [],  -- %47
      .pure .trunc64to32 [44],  -- %48
      .pure .or32 [1, 0],  -- %49
      .pure .zext32to64 [0]  -- %50
    ],
    term := .condBr (.flags .EQ 6) 462 [4, 40] 456 [0, 4, 8, 10, 48, 46, 44, 42, 40] }

theorem decompress_blk455_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_455 decompress_blk_455 = true := by
  decide +kernel

theorem decompress_blk455_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 455 decompress_blk_455 == some decompress_ir_455) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_456 : List (BitVec 8) :=
  [0xf7#8, 0x03#8, 0x08#8, 0x2a#8, 0xf8#8, 0x03#8, 0x00#8, 0xaa#8, 0x1f#8, 0x05#8, 0x00#8, 0x71#8, 0x0b#8, 0xfd#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_456 : FnMachBlock :=
  { startOff := 11372,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 23#5) (.xzr) (.gpr 8#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 24#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 1#12 false }
    ],
    term := some { inst := .bCond .LT 0xffffffffffffffa0#64 } }

-- Block 456 (%0=x8, %1=x0, %2=x28, %3=x21, %4=x26, %5=x25, %6=x27, %7=x19, %8=x22)
@[expose] def decompress_ir_456 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %9
      .pure .trunc64to32 [9],  -- %10
      .pure .or32 [1, 0],  -- %11
      .pure (.const64 0x0#64) [],  -- %12
      .pure .or64 [0, 11],  -- %13
      .pure .trunc64to32 [13],  -- %14
      .pure (.const32 0x1#32) [],  -- %15
      .pure .sub32 [1, 0],  -- %16
      .pure .subFlags32 [2, 1],  -- %17
      .pure .zext32to64 [6],  -- %18
      .pure .zext32to64 [7]  -- %19
    ],
    term := .condBr (.flags .LT 2) 454 [16, 15, 1, 14, 13, 17, 12, 6, 11] 457 [17, 16, 15, 0, 14, 13, 12, 6, 11] }

theorem decompress_blk456_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_456 decompress_blk_456 = true := by
  decide +kernel

theorem decompress_blk456_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 456 decompress_blk_456 == some decompress_ir_456) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_457 : List (BitVec 8) :=
  [0xa8#8, 0x83#8, 0x5b#8, 0xf8#8, 0xe5#8, 0x03#8, 0x1f#8, 0x2a#8, 0x14#8, 0x04#8, 0x80#8, 0x52#8, 0xe9#8, 0x03#8, 0x1c#8, 0xaa#8]

@[expose] def decompress_blk_457 : FnMachBlock :=
  { startOff := 11388,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffb8#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 5#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 20#5) 0x20#16 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 9#5) (.xzr) (.gpr 28#5) .LSL 0 }
    ],
    term := none }

-- Block 457 (%0=x28, %1=x21, %2=x26, %3=x23, %4=x25, %5=x27, %6=x19, %7=x24, %8=x22)
@[expose] def decompress_ir_457 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 136) [],  -- %9
      .pure (.const64 0xffffffffffffffb8#64) [],  -- %10
      .pure .add64 [1, 0],  -- %11
      .load .X64 false true 0,  -- %12
      .pure (.const32 0x0#32) [],  -- %13
      .pure (.const32 0x0#32) [],  -- %14
      .pure .or32 [1, 0],  -- %15
      .pure (.const32 0x20#32) [],  -- %16
      .pure (.const64 0x0#64) [],  -- %17
      .pure .or64 [0, 17],  -- %18
      .pure .zext32to64 [3],  -- %19
      .pure .zext32to64 [3]  -- %20
    ],
    term := .jump 458 [2, 1, 0, 8, 19, 18, 17, 16, 15, 20, 14, 13, 12] }

theorem decompress_blk457_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_457 decompress_blk_457 = true := by
  decide +kernel

theorem decompress_blk457_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 457 decompress_blk_457 == some decompress_ir_457) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_458 : List (BitVec 8) :=
  [0x2a#8, 0x15#8, 0x40#8, 0x38#8, 0xbf#8, 0x00#8, 0x0a#8, 0x6b#8, 0xa5#8, 0x80#8, 0x8a#8, 0x1a#8, 0x9f#8, 0x02#8, 0x0a#8, 0x6b#8, 0x94#8, 0x32#8, 0x8a#8, 0x1a#8, 0x08#8, 0x05#8, 0x00#8, 0xf1#8, 0x41#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_458 : FnMachBlock :=
  { startOff := 11404,
    insts := [
      { inst := .ldr .W32 .B8 false (.gpr 10#5) (.PostIndex (.gpr 9#5) 0x1#64) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 5#5) (.gpr 10#5) .LSL 0 },
      { inst := .condSelect .W32 .CSEL (.gpr 5#5) (.gpr 5#5) (.gpr 10#5) .HI },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 20#5) (.gpr 10#5) .LSL 0 },
      { inst := .condSelect .W32 .CSEL (.gpr 20#5) (.gpr 20#5) (.gpr 10#5) .CC },
      { inst := .addSubImm .W64 .SUBS (.gpr 8#5) (.gpr 8#5) 1#12 false }
    ],
    term := some { inst := .bCond .NE 0xffffffffffffffe8#64 } }

-- Block 458 (%0=x9, %1=x5, %2=x20, %3=x8, %4=x21, %5=x26, %6=x23, %7=x25, %8=x27, %9=x28, %10=x19, %11=x24, %12=x22)
@[expose] def decompress_ir_458 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x1#64) [],  -- %13
      .pure .add64 [13, 0],  -- %14
      .load .B8 false false 14,  -- %15
      .pure .trunc64to32 [14],  -- %16
      .pure .sub32 [0, 1],  -- %17
      .pure .subFlags32 [1, 2],  -- %18
      .pure .trunc64to32 [17],  -- %19
      .pure (.csel32 .HI) [0, 4, 1],  -- %20
      .pure .trunc64to32 [18],  -- %21
      .pure .sub32 [0, 6],  -- %22
      .pure .subFlags32 [1, 7],  -- %23
      .pure .trunc64to32 [21],  -- %24
      .pure (.csel32 .CC) [0, 9, 1],  -- %25
      .pure (.const64 0x1#64) [],  -- %26
      .pure .sub64 [23, 0],  -- %27
      .pure .subFlags64 [24, 1],  -- %28
      .pure .zext32to64 [8],  -- %29
      .pure .zext32to64 [4],  -- %30
      .pure .zext32to64 [5],  -- %31
      .pure .zext32to64 [11]  -- %32
    ],
    term := .condBr (.flags .NE 4) 458 [18, 3, 2, 5, 28, 27, 26, 25, 24, 23, 22, 21, 20] 459 [1, 28, 27, 26, 25, 0, 24, 23, 22, 21, 20] }

theorem decompress_blk458_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_458 decompress_blk_458 = true := by
  decide +kernel

theorem decompress_blk458_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 458 decompress_blk_458 == some decompress_ir_458) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_459 : List (BitVec 8) :=
  [0xde#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_459 : FnMachBlock :=
  { startOff := 11432,
    insts := [
    ],
    term := some { inst := .b 0xffffffffffffff78#64 } }

-- Block 459 (%0=x20, %1=x21, %2=x26, %3=x23, %4=x25, %5=x5, %6=x27, %7=x28, %8=x19, %9=x24, %10=x22)
@[expose] def decompress_ir_459 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .jump 455 [10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] }

theorem decompress_blk459_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_459 decompress_blk_459 = true := by
  decide +kernel

theorem decompress_blk459_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 459 decompress_blk_459 == some decompress_ir_459) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_460 : List (BitVec 8) :=
  [0xeb#8, 0x03#8, 0x14#8, 0x2a#8, 0xe5#8, 0x03#8, 0x04#8, 0xaa#8, 0xe4#8, 0x03#8, 0x06#8, 0xaa#8, 0xaf#8, 0xd3#8, 0x7a#8, 0x29#8, 0xb3#8, 0x1b#8, 0x7c#8, 0xa9#8, 0xe2#8, 0x03#8, 0x1c#8, 0xaa#8, 0xfc#8, 0x03#8, 0x0e#8, 0x2a#8, 0xae#8, 0x03#8, 0x5e#8, 0xf8#8]

@[expose] def decompress_blk_460 : FnMachBlock :=
  { startOff := 11436,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 5#5) (.xzr) (.gpr 4#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 4#5) (.xzr) (.gpr 6#5) .LSL 0 },
      { inst := .ldp .W32 false (.gpr 15#5) (.gpr 20#5) (.Offset (.gpr 29#5) 0xffffffffffffffd4#64) },
      { inst := .ldp .W64 false (.gpr 19#5) (.gpr 6#5) (.Offset (.gpr 29#5) 0xffffffffffffffc0#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 28#5) (.xzr) (.gpr 14#5) .LSL 0 },
      { inst := .ldr .W64 .X64 false (.gpr 14#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffe0#64) }
    ],
    term := none }

-- Block 460 (%0=x20, %1=x4, %2=x6, %3=x28, %4=x14, %5=x22, %6=x30, %7=x18, %8=x3, %9=x21, %10=x17, %11=x23, %12=x16, %13=x27, %14=x24, %15=x26, %16=x25, %17=x1)
@[expose] def decompress_ir_460 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %18
      .pure .trunc64to32 [18],  -- %19
      .pure .or32 [1, 0],  -- %20
      .pure (.const64 0x0#64) [],  -- %21
      .pure .or64 [0, 20],  -- %22
      .pure (.const64 0x0#64) [],  -- %23
      .pure .or64 [0, 21],  -- %24
      .pure (.allocaAddr 0 136) [],  -- %25
      .pure (.const64 0xffffffffffffffd4#64) [],  -- %26
      .pure .add64 [1, 0],  -- %27
      .load .X64 false true 0,  -- %28
      .pure .trunc64to32 [0],  -- %29
      .pure (.lsr64Imm 32) [1],  -- %30
      .pure .trunc64to32 [0],  -- %31
      .pure (.allocaAddr 0 136) [],  -- %32
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %33
      .pure .add64 [1, 0],  -- %34
      .loadPair64 0,  -- %35..%36
      .pure (.const64 0x0#64) [],  -- %37
      .pure .or64 [0, 34],  -- %38
      .pure (.const32 0x0#32) [],  -- %39
      .pure .trunc64to32 [35],  -- %40
      .pure .or32 [1, 0],  -- %41
      .pure (.allocaAddr 0 136) [],  -- %42
      .pure (.const64 0xffffffffffffffe0#64) [],  -- %43
      .pure .add64 [1, 0],  -- %44
      .load .X64 false true 0,  -- %45
      .pure .zext32to64 [14],  -- %46
      .pure .zext32to64 [26],  -- %47
      .pure .zext32to64 [18],  -- %48
      .pure .zext32to64 [7]  -- %49
    ],
    term := .jump 461 [44, 13, 43, 3, 2, 1, 14, 42, 11, 41, 40, 0, 27, 39, 38, 37, 36, 35, 34, 4, 25, 33, 32] }

theorem decompress_blk460_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_460 decompress_blk_460 = true := by
  decide +kernel

theorem decompress_blk460_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 460 decompress_blk_460 == some decompress_ir_460) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_461 : List (BitVec 8) :=
  [0xa7#8, 0x03#8, 0x5f#8, 0xb8#8, 0xe0#8, 0x03#8, 0x1f#8, 0x2a#8, 0x78#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_461 : FnMachBlock :=
  { startOff := 11468,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 7#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff0#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 0#5) (.xzr) (.xzr) .LSL 0 }
    ],
    term := some { inst := .b 0x1e0#64 } }

-- Block 461 (%0=x22, %1=x6, %2=x30, %3=x20, %4=x11, %5=x15, %6=x19, %7=x18, %8=x2, %9=x3, %10=x21, %11=x28, %12=x5, %13=x17, %14=x23, %15=x16, %16=x27, %17=x24, %18=x26, %19=x14, %20=x4, %21=x25, %22=x1)
@[expose] def decompress_ir_461 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 136) [],  -- %23
      .pure (.const64 0xfffffffffffffff0#64) [],  -- %24
      .pure .add64 [1, 0],  -- %25
      .load .W32 false false 0,  -- %26
      .pure (.const32 0x0#32) [],  -- %27
      .pure (.const32 0x0#32) [],  -- %28
      .pure .or32 [1, 0],  -- %29
      .pure .zext32to64 [3],  -- %30
      .pure .zext32to64 [1]  -- %31
    ],
    term := .jump 475 [31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 1, 16, 15, 14, 13, 12, 11, 10, 9, 0] }

theorem decompress_blk461_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_461 decompress_blk_461 = true := by
  decide +kernel

theorem decompress_blk461_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 461 decompress_blk_461 == some decompress_ir_461) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_462 : List (BitVec 8) :=
  [0xfb#8, 0x5f#8, 0x46#8, 0x29#8, 0xa8#8, 0x43#8, 0x5d#8, 0xb8#8, 0xf9#8, 0x2f#8, 0x40#8, 0xb9#8, 0xa8#8, 0x83#8, 0x1d#8, 0xb8#8, 0x04#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_462 : FnMachBlock :=
  { startOff := 11480,
    insts := [
      { inst := .ldp .W32 false (.gpr 27#5) (.gpr 23#5) (.Offset (.sp) 0x30#64) },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffd4#64) },
      { inst := .ldr .W32 .W32 false (.gpr 25#5) (.Offset (.sp) 0x2c#64) },
      { inst := .str .W32 (.gpr 8#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffd8#64) }
    ],
    term := some { inst := .b 0x10#64 } }

-- Block 462 (%0=x0, %1=x22)
@[expose] def decompress_ir_462 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.allocaAddr 0 24) [],  -- %2
      .load .X64 false true 0,  -- %3
      .pure .trunc64to32 [0],  -- %4
      .pure (.lsr64Imm 32) [1],  -- %5
      .pure .trunc64to32 [0],  -- %6
      .pure (.allocaAddr 0 136) [],  -- %7
      .pure (.const64 0xffffffffffffffd4#64) [],  -- %8
      .pure .add64 [1, 0],  -- %9
      .load .W32 false false 0,  -- %10
      .pure (.allocaAddr 0 20) [],  -- %11
      .load .W32 false false 0,  -- %12
      .pure (.allocaAddr 0 136) [],  -- %13
      .pure (.const64 0xffffffffffffffd8#64) [],  -- %14
      .pure .add64 [1, 0],  -- %15
      .store .W32 0 5,  -- effect
      .pure .zext32to64 [11],  -- %16
      .pure .zext32to64 [10],  -- %17
      .pure .zext32to64 [5]  -- %18
    ],
    term := .jump 464 [18, 2, 1, 0, 17] }

theorem decompress_blk462_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_462 decompress_blk_462 = true := by
  decide +kernel

theorem decompress_blk462_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 462 decompress_blk_462 == some decompress_ir_462) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_463 : List (BitVec 8) :=
  [0xf9#8, 0x03#8, 0x1b#8, 0x2a#8, 0xfb#8, 0x03#8, 0x10#8, 0x2a#8, 0xbf#8, 0x83#8, 0x1d#8, 0xb8#8]

@[expose] def decompress_blk_463 : FnMachBlock :=
  { startOff := 11500,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 25#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 27#5) (.xzr) (.gpr 16#5) .LSL 0 },
      { inst := .str .W32 (.xzr) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffd8#64) }
    ],
    term := none }

-- Block 463 (%0=x27, %1=x16, %2=x0, %3=x23, %4=x22)
@[expose] def decompress_ir_463 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %5
      .pure .trunc64to32 [5],  -- %6
      .pure .or32 [1, 0],  -- %7
      .pure (.const32 0x0#32) [],  -- %8
      .pure .trunc64to32 [7],  -- %9
      .pure .or32 [1, 0],  -- %10
      .pure (.allocaAddr 0 136) [],  -- %11
      .pure (.const64 0xffffffffffffffd8#64) [],  -- %12
      .pure .add64 [1, 0],  -- %13
      .pure (.const32 0x0#32) [],  -- %14
      .store .W32 1 0,  -- effect
      .pure .zext32to64 [4],  -- %15
      .pure .zext32to64 [8]  -- %16
    ],
    term := .jump 464 [14, 1, 13, 0, 12] }

theorem decompress_blk463_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_463 decompress_blk_463 = true := by
  decide +kernel

theorem decompress_blk463_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 463 decompress_blk_463 == some decompress_ir_463) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_464 : List (BitVec 8) :=
  [0x13#8, 0x78#8, 0x4c#8, 0xb9#8, 0x14#8, 0x28#8, 0x40#8, 0xb9#8, 0xf5#8, 0x03#8, 0x00#8, 0xaa#8, 0x00#8, 0x10#8, 0x01#8, 0x91#8, 0xe1#8, 0x03#8, 0x1f#8, 0x2a#8, 0x02#8, 0x80#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x09#8, 0xd9#8, 0x83#8, 0x52#8, 0x6a#8, 0xd1#8, 0x83#8, 0x52#8, 0xe0#8, 0x03#8, 0x15#8, 0xaa#8, 0xe8#8, 0x03#8, 0x1f#8, 0xaa#8, 0xa9#8, 0x02#8, 0x09#8, 0x8b#8, 0xaa#8, 0x02#8, 0x0a#8, 0x8b#8]

@[expose] def decompress_blk_464 : FnMachBlock :=
  { startOff := 11512,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 19#5) (.Offset (.gpr 0#5) 0xc78#64) },
      { inst := .ldr .W32 .W32 false (.gpr 20#5) (.Offset (.gpr 0#5) 0x28#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 21#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 68#12 false },
      { inst := .logicalShift .W32 .ORR (.gpr 1#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x400#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 6 (.sym "memset" false) 3 1 },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x1ec8#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 10#5) 0x1e8b#16 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 8#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 9#5) (.gpr 21#5) (.gpr 9#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 10#5) (.gpr 21#5) (.gpr 10#5) .LSL 0 }
    ],
    term := none }

-- Block 464 (%0=x0, %1=x27, %2=x23, %3=x25, %4=x22)
@[expose] def decompress_ir_464 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0xc78#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .load .W32 false false 0,  -- %7
      .pure (.const64 0x28#64) [],  -- %8
      .pure .add64 [8, 0],  -- %9
      .load .W32 false false 0,  -- %10
      .pure (.const64 0x0#64) [],  -- %11
      .pure .or64 [0, 11],  -- %12
      .pure (.const64 0x44#64) [],  -- %13
      .pure .add64 [13, 0],  -- %14
      .pure (.const32 0x0#32) [],  -- %15
      .pure (.const32 0x0#32) [],  -- %16
      .pure .or32 [1, 0],  -- %17
      .pure (.const32 0x400#32) [],  -- %18
      .pure .zext32to64 [1],  -- %19
      .pure .zext32to64 [1],  -- %20
      .call 6 [6, 1, 0] 1,  -- %21
      .pure (.const32 0x1ec8#32) [],  -- %22
      .pure (.const32 0x1e8b#32) [],  -- %23
      .pure (.const64 0x0#64) [],  -- %24
      .pure .or64 [0, 12],  -- %25
      .pure (.const64 0x0#64) [],  -- %26
      .pure (.const64 0x0#64) [],  -- %27
      .pure .or64 [1, 0],  -- %28
      .pure .zext32to64 [6],  -- %29
      .pure .add64 [17, 0],  -- %30
      .pure .zext32to64 [7],  -- %31
      .pure .add64 [19, 0],  -- %32
      .pure .zext32to64 [25],  -- %33
      .pure .zext32to64 [23]  -- %34
    ],
    term := .jump 465 [6, 2, 4, 1, 0, 33, 9, 32, 31, 30] }

theorem decompress_blk464_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_464 decompress_blk_464 = true := by
  decide +kernel

theorem decompress_blk464_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 464 decompress_blk_464 == some decompress_ir_464) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_465 : List (BitVec 8) :=
  [0x0b#8, 0x05#8, 0x00#8, 0x51#8, 0x4c#8, 0x01#8, 0x08#8, 0x8b#8, 0x0d#8, 0x09#8, 0x00#8, 0x51#8, 0x8b#8, 0x01#8, 0x00#8, 0x39#8, 0x0b#8, 0x0d#8, 0x00#8, 0x51#8, 0x8b#8, 0xe1#8, 0x1f#8, 0x38#8, 0x0b#8, 0x11#8, 0x00#8, 0x51#8, 0x8b#8, 0xd1#8, 0x1f#8, 0x38#8, 0x0b#8, 0x15#8, 0x00#8, 0x51#8, 0x8b#8, 0xc1#8, 0x1f#8, 0x38#8, 0x0b#8, 0x19#8, 0x00#8, 0x51#8, 0x8b#8, 0xb1#8, 0x1f#8, 0x38#8, 0x0b#8, 0x1d#8, 0x00#8, 0x51#8, 0x8b#8, 0xa1#8, 0x1f#8, 0x38#8, 0x0b#8, 0x21#8, 0x00#8, 0x51#8, 0x8b#8, 0x91#8, 0x1f#8, 0x38#8, 0x0b#8, 0x25#8, 0x00#8, 0x51#8, 0x8b#8, 0x81#8, 0x1f#8, 0x38#8, 0x0b#8, 0x29#8, 0x00#8, 0x51#8, 0x8b#8, 0x71#8, 0x1f#8, 0x38#8, 0x0b#8, 0x2d#8, 0x00#8, 0x51#8, 0x8b#8, 0x61#8, 0x1f#8, 0x38#8, 0x0b#8, 0x31#8, 0x00#8, 0x51#8, 0x8b#8, 0x51#8, 0x1f#8, 0x38#8, 0x0b#8, 0x35#8, 0x00#8, 0x51#8, 0x8d#8, 0xf1#8, 0x1f#8, 0x38#8]

@[expose] def decompress_blk_465 : FnMachBlock :=
  { startOff := 11564,
    insts := [
      { inst := .addSubImm .W32 .SUB (.gpr 11#5) (.gpr 8#5) 1#12 false },
      { inst := .addSubShift .W64 .ADD (.gpr 12#5) (.gpr 10#5) (.gpr 8#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUB (.gpr 13#5) (.gpr 8#5) 2#12 false },
      { inst := .str .B8 (.gpr 11#5) (.Offset (.gpr 12#5) 0x0#64) },
      { inst := .addSubImm .W32 .SUB (.gpr 11#5) (.gpr 8#5) 3#12 false },
      { inst := .str .B8 (.gpr 11#5) (.UnscaledOffset (.gpr 12#5) 0xfffffffffffffffe#64) },
      { inst := .addSubImm .W32 .SUB (.gpr 11#5) (.gpr 8#5) 4#12 false },
      { inst := .str .B8 (.gpr 11#5) (.UnscaledOffset (.gpr 12#5) 0xfffffffffffffffd#64) },
      { inst := .addSubImm .W32 .SUB (.gpr 11#5) (.gpr 8#5) 5#12 false },
      { inst := .str .B8 (.gpr 11#5) (.UnscaledOffset (.gpr 12#5) 0xfffffffffffffffc#64) },
      { inst := .addSubImm .W32 .SUB (.gpr 11#5) (.gpr 8#5) 6#12 false },
      { inst := .str .B8 (.gpr 11#5) (.UnscaledOffset (.gpr 12#5) 0xfffffffffffffffb#64) },
      { inst := .addSubImm .W32 .SUB (.gpr 11#5) (.gpr 8#5) 7#12 false },
      { inst := .str .B8 (.gpr 11#5) (.UnscaledOffset (.gpr 12#5) 0xfffffffffffffffa#64) },
      { inst := .addSubImm .W32 .SUB (.gpr 11#5) (.gpr 8#5) 8#12 false },
      { inst := .str .B8 (.gpr 11#5) (.UnscaledOffset (.gpr 12#5) 0xfffffffffffffff9#64) },
      { inst := .addSubImm .W32 .SUB (.gpr 11#5) (.gpr 8#5) 9#12 false },
      { inst := .str .B8 (.gpr 11#5) (.UnscaledOffset (.gpr 12#5) 0xfffffffffffffff8#64) },
      { inst := .addSubImm .W32 .SUB (.gpr 11#5) (.gpr 8#5) 10#12 false },
      { inst := .str .B8 (.gpr 11#5) (.UnscaledOffset (.gpr 12#5) 0xfffffffffffffff7#64) },
      { inst := .addSubImm .W32 .SUB (.gpr 11#5) (.gpr 8#5) 11#12 false },
      { inst := .str .B8 (.gpr 11#5) (.UnscaledOffset (.gpr 12#5) 0xfffffffffffffff6#64) },
      { inst := .addSubImm .W32 .SUB (.gpr 11#5) (.gpr 8#5) 12#12 false },
      { inst := .str .B8 (.gpr 11#5) (.UnscaledOffset (.gpr 12#5) 0xfffffffffffffff5#64) },
      { inst := .addSubImm .W32 .SUB (.gpr 11#5) (.gpr 8#5) 13#12 false },
      { inst := .str .B8 (.gpr 13#5) (.UnscaledOffset (.gpr 12#5) 0xffffffffffffffff#64) }
    ],
    term := none }

-- Block 465 (%0=x8, %1=x10, %2=x9, %3=x19, %4=x20, %5=x27, %6=x0, %7=x23, %8=x25, %9=x22)
@[expose] def decompress_ir_465 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [9],  -- %10
      .pure (.const32 0x1#32) [],  -- %11
      .pure .sub32 [1, 0],  -- %12
      .pure .add64 [11, 12],  -- %13
      .pure .trunc64to32 [13],  -- %14
      .pure (.const32 0x2#32) [],  -- %15
      .pure .sub32 [1, 0],  -- %16
      .store .B8 3 4,  -- effect
      .pure .trunc64to32 [16],  -- %17
      .pure (.const32 0x3#32) [],  -- %18
      .pure .sub32 [1, 0],  -- %19
      .pure (.const64 0xfffffffffffffffe#64) [],  -- %20
      .pure .add64 [7, 0],  -- %21
      .store .B8 0 2,  -- effect
      .pure .trunc64to32 [21],  -- %22
      .pure (.const32 0x4#32) [],  -- %23
      .pure .sub32 [1, 0],  -- %24
      .pure (.const64 0xfffffffffffffffd#64) [],  -- %25
      .pure .add64 [12, 0],  -- %26
      .store .B8 0 2,  -- effect
      .pure .trunc64to32 [26],  -- %27
      .pure (.const32 0x5#32) [],  -- %28
      .pure .sub32 [1, 0],  -- %29
      .pure (.const64 0xfffffffffffffffc#64) [],  -- %30
      .pure .add64 [17, 0],  -- %31
      .store .B8 0 2,  -- effect
      .pure .trunc64to32 [31],  -- %32
      .pure (.const32 0x6#32) [],  -- %33
      .pure .sub32 [1, 0],  -- %34
      .pure (.const64 0xfffffffffffffffb#64) [],  -- %35
      .pure .add64 [22, 0],  -- %36
      .store .B8 0 2,  -- effect
      .pure .trunc64to32 [36],  -- %37
      .pure (.const32 0x7#32) [],  -- %38
      .pure .sub32 [1, 0],  -- %39
      .pure (.const64 0xfffffffffffffffa#64) [],  -- %40
      .pure .add64 [27, 0],  -- %41
      .store .B8 0 2,  -- effect
      .pure .trunc64to32 [41],  -- %42
      .pure (.const32 0x8#32) [],  -- %43
      .pure .sub32 [1, 0],  -- %44
      .pure (.const64 0xfffffffffffffff9#64) [],  -- %45
      .pure .add64 [32, 0],  -- %46
      .store .B8 0 2,  -- effect
      .pure .trunc64to32 [46],  -- %47
      .pure (.const32 0x9#32) [],  -- %48
      .pure .sub32 [1, 0],  -- %49
      .pure (.const64 0xfffffffffffffff8#64) [],  -- %50
      .pure .add64 [37, 0],  -- %51
      .store .B8 0 2,  -- effect
      .pure .trunc64to32 [51],  -- %52
      .pure (.const32 0xa#32) [],  -- %53
      .pure .sub32 [1, 0],  -- %54
      .pure (.const64 0xfffffffffffffff7#64) [],  -- %55
      .pure .add64 [42, 0],  -- %56
      .store .B8 0 2,  -- effect
      .pure .trunc64to32 [56],  -- %57
      .pure (.const32 0xb#32) [],  -- %58
      .pure .sub32 [1, 0],  -- %59
      .pure (.const64 0xfffffffffffffff6#64) [],  -- %60
      .pure .add64 [47, 0],  -- %61
      .store .B8 0 2,  -- effect
      .pure .trunc64to32 [61],  -- %62
      .pure (.const32 0xc#32) [],  -- %63
      .pure .sub32 [1, 0],  -- %64
      .pure (.const64 0xfffffffffffffff5#64) [],  -- %65
      .pure .add64 [52, 0],  -- %66
      .store .B8 0 2,  -- effect
      .pure .trunc64to32 [66],  -- %67
      .pure (.const32 0xd#32) [],  -- %68
      .pure .sub32 [1, 0],  -- %69
      .pure (.const64 0xffffffffffffffff#64) [],  -- %70
      .pure .add64 [57, 0],  -- %71
      .store .B8 0 55,  -- effect
      .pure .zext32to64 [2]  -- %72
    ],
    term := .jump 466 [72, 59, 0, 70, 71, 69, 68, 67, 66, 65, 64, 63] }

theorem decompress_blk465_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_465 decompress_blk_465 = true := by
  decide +kernel

theorem decompress_blk465_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 465 decompress_blk_465 == some decompress_ir_465) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_466 : List (BitVec 8) :=
  [0x0d#8, 0x41#8, 0x00#8, 0x51#8, 0x8b#8, 0x41#8, 0x1f#8, 0x38#8, 0x0b#8, 0x39#8, 0x00#8, 0x51#8, 0x8b#8, 0x31#8, 0x1f#8, 0x38#8, 0xab#8, 0x01#8, 0x00#8, 0x32#8, 0x8b#8, 0x21#8, 0x1f#8, 0x38#8, 0x0b#8, 0xc1#8, 0x3f#8, 0x11#8, 0x08#8, 0x41#8, 0x00#8, 0xd1#8, 0x1f#8, 0x01#8, 0x04#8, 0xb1#8, 0x8d#8, 0x11#8, 0x1f#8, 0x38#8, 0x2b#8, 0xc5#8, 0x1f#8, 0xb8#8, 0x61#8, 0xfb#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_466 : FnMachBlock :=
  { startOff := 11668,
    insts := [
      { inst := .addSubImm .W32 .SUB (.gpr 13#5) (.gpr 8#5) 16#12 false },
      { inst := .str .B8 (.gpr 11#5) (.UnscaledOffset (.gpr 12#5) 0xfffffffffffffff4#64) },
      { inst := .addSubImm .W32 .SUB (.gpr 11#5) (.gpr 8#5) 14#12 false },
      { inst := .str .B8 (.gpr 11#5) (.UnscaledOffset (.gpr 12#5) 0xfffffffffffffff3#64) },
      { inst := .logicalImm .W32 .ORR (.gpr 11#5) (.gpr 13#5) 0x100000001#64 },
      { inst := .str .B8 (.gpr 11#5) (.UnscaledOffset (.gpr 12#5) 0xfffffffffffffff2#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 11#5) (.gpr 8#5) 4080#12 false },
      { inst := .addSubImm .W64 .SUB (.gpr 8#5) (.gpr 8#5) 16#12 false },
      { inst := .addSubImm .W64 .ADDS (.xzr) (.gpr 8#5) 256#12 false },
      { inst := .str .B8 (.gpr 13#5) (.UnscaledOffset (.gpr 12#5) 0xfffffffffffffff1#64) },
      { inst := .str .W32 (.gpr 11#5) (.PostIndex (.gpr 9#5) 0xfffffffffffffffc#64) }
    ],
    term := some { inst := .bCond .NE 0xffffffffffffff6c#64 } }

-- Block 466 (%0=x8, %1=x12, %2=x11, %3=x9, %4=x10, %5=x19, %6=x20, %7=x27, %8=x0, %9=x23, %10=x25, %11=x22)
@[expose] def decompress_ir_466 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [11],  -- %12
      .pure (.const32 0x10#32) [],  -- %13
      .pure .sub32 [1, 0],  -- %14
      .pure (.const64 0xfffffffffffffff4#64) [],  -- %15
      .pure .add64 [14, 0],  -- %16
      .pure .trunc64to32 [14],  -- %17
      .store .B8 1 0,  -- effect
      .pure .trunc64to32 [17],  -- %18
      .pure (.const32 0xe#32) [],  -- %19
      .pure .sub32 [1, 0],  -- %20
      .pure (.const64 0xfffffffffffffff3#64) [],  -- %21
      .pure .add64 [20, 0],  -- %22
      .store .B8 0 2,  -- effect
      .pure (.const32 0x1#32) [],  -- %23
      .pure .or32 [9, 0],  -- %24
      .pure (.const64 0xfffffffffffffff2#64) [],  -- %25
      .pure .add64 [24, 0],  -- %26
      .store .B8 0 2,  -- effect
      .pure .trunc64to32 [26],  -- %27
      .pure (.const32 0xff0#32) [],  -- %28
      .pure .add32 [1, 0],  -- %29
      .pure (.const64 0x10#64) [],  -- %30
      .pure .sub64 [30, 0],  -- %31
      .pure (.const64 0x100#64) [],  -- %32
      .pure .add64 [1, 0],  -- %33
      .pure .addFlags64 [2, 1],  -- %34
      .pure (.const64 0xfffffffffffffff1#64) [],  -- %35
      .pure .add64 [34, 0],  -- %36
      .store .B8 0 22,  -- effect
      .pure (.const64 0xfffffffffffffffc#64) [],  -- %37
      .pure .add64 [34, 0],  -- %38
      .store .W32 35 9  -- effect
    ],
    term := .condBr (.flags .NE 4) 465 [7, 34, 0, 33, 32, 31, 30, 29, 28, 27] 467 [33, 32, 31, 30, 29, 28, 27] }

theorem decompress_blk466_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_466 decompress_blk_466 = true := by
  decide +kernel

theorem decompress_blk466_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 466 decompress_blk_466 == some decompress_ir_466) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_467 : List (BitVec 8) :=
  [0x08#8, 0xd4#8, 0x90#8, 0x52#8, 0xba#8, 0x43#8, 0x5b#8, 0xb8#8, 0xe4#8, 0x23#8, 0x40#8, 0xf9#8, 0x28#8, 0x00#8, 0xa0#8, 0x72#8, 0x72#8, 0x06#8, 0x00#8, 0x11#8, 0x9c#8, 0x7e#8, 0x08#8, 0x1b#8, 0xa8#8, 0x03#8, 0x5c#8, 0xf8#8, 0x1f#8, 0x05#8, 0x00#8, 0x71#8, 0xcb#8, 0x03#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_467 : FnMachBlock :=
  { startOff := 11716,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x86a0#16 0 },
      { inst := .ldr .W32 .W32 false (.gpr 26#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffb4#64) },
      { inst := .ldr .W64 .X64 false (.gpr 4#5) (.Offset (.sp) 0x40#64) },
      { inst := .moveWide .W32 .MOVK (.gpr 8#5) 0x1#16 16 },
      { inst := .addSubImm .W32 .ADD (.gpr 18#5) (.gpr 19#5) 1#12 false },
      { inst := .dataProc3 .W32 .MADD (.gpr 28#5) (.gpr 20#5) (.gpr 8#5) (.xzr) },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffc0#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 1#12 false }
    ],
    term := some { inst := .bCond .LT 0x78#64 } }

-- Block 467 (%0=x19, %1=x20, %2=x27, %3=x0, %4=x23, %5=x25, %6=x22)
@[expose] def decompress_ir_467 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x86a0#32) [],  -- %7
      .pure (.allocaAddr 0 136) [],  -- %8
      .pure (.const64 0xffffffffffffffb4#64) [],  -- %9
      .pure .add64 [1, 0],  -- %10
      .load .W32 false false 0,  -- %11
      .pure (.allocaAddr 0 40) [],  -- %12
      .load .X64 false true 0,  -- %13
      .pure (.const32 0xffff#32) [],  -- %14
      .pure .and32 [7, 0],  -- %15
      .pure (.const32 0x10000#32) [],  -- %16
      .pure .or32 [1, 0],  -- %17
      .pure .trunc64to32 [17],  -- %18
      .pure (.const32 0x1#32) [],  -- %19
      .pure .add32 [1, 0],  -- %20
      .pure .trunc64to32 [19],  -- %21
      .pure .mul32 [0, 4],  -- %22
      .pure (.allocaAddr 0 136) [],  -- %23
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %24
      .pure .add64 [1, 0],  -- %25
      .load .X64 false true 0,  -- %26
      .pure .trunc64to32 [0],  -- %27
      .pure (.const32 0x1#32) [],  -- %28
      .pure .sub32 [1, 0],  -- %29
      .pure .subFlags32 [2, 1],  -- %30
      .pure .zext32to64 [10],  -- %31
      .pure .zext32to64 [9],  -- %32
      .pure .zext32to64 [21],  -- %33
      .pure .zext32to64 [11],  -- %34
      .pure .zext32to64 [14],  -- %35
      .pure .zext32to64 [24]  -- %36
    ],
    term := .condBr (.flags .LT 6) 469 [34, 31, 30, 5, 4, 32, 3, 23] 468 [33, 32, 2, 1, 34, 0, 30] }

theorem decompress_blk467_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_467 decompress_blk_467 = true := by
  decide +kernel

theorem decompress_blk467_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 467 decompress_blk_467 == some decompress_ir_467) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_468 : List (BitVec 8) :=
  [0x88#8, 0xd9#8, 0x83#8, 0x52#8, 0x8b#8, 0x41#8, 0x9f#8, 0x52#8, 0x8a#8, 0x35#8, 0x99#8, 0x52#8, 0x09#8, 0x68#8, 0x68#8, 0x38#8, 0x08#8, 0x81#8, 0x80#8, 0x52#8, 0x8c#8, 0x3b#8, 0x9c#8, 0x52#8, 0xf8#8, 0x47#8, 0x43#8, 0x29#8, 0x28#8, 0x01#8, 0xa8#8, 0x9b#8, 0xa9#8, 0x03#8, 0x1e#8, 0xf8#8, 0x09#8, 0x48#8, 0x29#8, 0x8b#8, 0xf4#8, 0x7b#8, 0x49#8, 0x29#8, 0x8d#8, 0x2f#8, 0x96#8, 0x52#8, 0x39#8, 0x69#8, 0x6b#8, 0xb8#8, 0xe1#8, 0x53#8, 0x40#8, 0xb9#8, 0xe5#8, 0x03#8, 0x17#8, 0x2a#8, 0xee#8, 0x03#8, 0x1c#8, 0x2a#8, 0xef#8, 0x03#8, 0x12#8, 0x2a#8, 0xe4#8, 0x03#8, 0x1f#8, 0x2a#8, 0xfc#8, 0x03#8, 0x1f#8, 0x2a#8, 0x17#8, 0x01#8, 0x0a#8, 0x8b#8, 0x09#8, 0x01#8, 0x0c#8, 0x8b#8, 0x06#8, 0x01#8, 0x0d#8, 0x8b#8, 0x08#8, 0x20#8, 0x80#8, 0x52#8, 0x23#8, 0x06#8, 0x80#8, 0x52#8, 0xf3#8, 0x03#8, 0x1b#8, 0x2a#8, 0xa9#8, 0x83#8, 0x1e#8, 0xf8#8, 0xa8#8, 0x83#8, 0x1c#8, 0xf8#8, 0xb9#8, 0x43#8, 0x1f#8, 0xb8#8, 0xe3#8, 0xf5#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_468 : FnMachBlock :=
  { startOff := 11752,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x1ecc#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 11#5) 0xfa0c#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 10#5) 0xc9ac#16 0 },
      { inst := .ldr .W32 .B8 false (.gpr 9#5) (.RegOffset (.gpr 0#5) (.gpr 8#5) .UXTX 0) },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x408#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 12#5) 0xe1dc#16 0 },
      { inst := .ldp .W32 false (.gpr 24#5) (.gpr 17#5) (.Offset (.sp) 0x18#64) },
      { inst := .dataProc3 .W64 .UMADDL (.gpr 8#5) (.gpr 9#5) (.gpr 8#5) (.gpr 0#5) },
      { inst := .str .X64 (.gpr 9#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffe0#64) },
      { inst := .addSubExt .W64 .ADD (.gpr 9#5) (.gpr 0#5) (.gpr 9#5) .UXTW 2 },
      { inst := .ldp .W32 false (.gpr 20#5) (.gpr 30#5) (.Offset (.sp) 0x48#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 13#5) 0xb17c#16 0 },
      { inst := .ldr .W32 .W32 false (.gpr 25#5) (.RegOffset (.gpr 9#5) (.gpr 11#5) .UXTX 0) },
      { inst := .ldr .W32 .W32 false (.gpr 1#5) (.Offset (.sp) 0x50#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 5#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 14#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 15#5) (.xzr) (.gpr 18#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 4#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 28#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 23#5) (.gpr 8#5) (.gpr 10#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 9#5) (.gpr 8#5) (.gpr 12#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 6#5) (.gpr 8#5) (.gpr 13#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x100#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 3#5) 0x31#16 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 19#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .str .X64 (.gpr 9#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffe8#64) },
      { inst := .str .X64 (.gpr 8#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffc8#64) },
      { inst := .str .W32 (.gpr 25#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff4#64) }
    ],
    term := some { inst := .b 0xffffffffffffd78c#64 } }

-- Block 468 (%0=x0, %1=x23, %2=x28, %3=x18, %4=x27, %5=x26, %6=x22)
@[expose] def decompress_ir_468 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x1ecc#32) [],  -- %7
      .pure (.const32 0xfa0c#32) [],  -- %8
      .pure (.const32 0xc9ac#32) [],  -- %9
      .pure .zext32to64 [2],  -- %10
      .pure .add64 [10, 0],  -- %11
      .load .B8 false false 0,  -- %12
      .pure (.const32 0x408#32) [],  -- %13
      .pure (.const32 0xe1dc#32) [],  -- %14
      .pure (.allocaAddr 0 0) [],  -- %15
      .load .X64 false true 0,  -- %16
      .pure .trunc64to32 [0],  -- %17
      .pure (.lsr64Imm 32) [1],  -- %18
      .pure .trunc64to32 [0],  -- %19
      .pure .umaddl [7, 6, 19],  -- %20
      .pure (.allocaAddr 0 136) [],  -- %21
      .pure (.const64 0xffffffffffffffe0#64) [],  -- %22
      .pure .add64 [1, 0],  -- %23
      .pure .zext32to64 [11],  -- %24
      .store .X64 1 0,  -- effect
      .pure .zext32to64 [12],  -- %25
      .pure (.shl64Imm 2) [0],  -- %26
      .pure .add64 [26, 0],  -- %27
      .pure (.allocaAddr 0 48) [],  -- %28
      .load .X64 false true 0,  -- %29
      .pure .trunc64to32 [0],  -- %30
      .pure (.lsr64Imm 32) [1],  -- %31
      .pure .trunc64to32 [0],  -- %32
      .pure (.const32 0xb17c#32) [],  -- %33
      .pure .zext32to64 [25],  -- %34
      .pure .add64 [7, 0],  -- %35
      .load .W32 false false 0,  -- %36
      .pure (.allocaAddr 0 56) [],  -- %37
      .load .W32 false false 0,  -- %38
      .pure (.const32 0x0#32) [],  -- %39
      .pure .trunc64to32 [38],  -- %40
      .pure .or32 [1, 0],  -- %41
      .pure (.const32 0x0#32) [],  -- %42
      .pure .trunc64to32 [40],  -- %43
      .pure .or32 [1, 0],  -- %44
      .pure (.const32 0x0#32) [],  -- %45
      .pure .trunc64to32 [42],  -- %46
      .pure .or32 [1, 0],  -- %47
      .pure (.const32 0x0#32) [],  -- %48
      .pure (.const32 0x0#32) [],  -- %49
      .pure .or32 [1, 0],  -- %50
      .pure (.const32 0x0#32) [],  -- %51
      .pure (.const32 0x0#32) [],  -- %52
      .pure .or32 [1, 0],  -- %53
      .pure .zext32to64 [44],  -- %54
      .pure .add64 [34, 0],  -- %55
      .pure .zext32to64 [41],  -- %56
      .pure .add64 [36, 0],  -- %57
      .pure .zext32to64 [24],  -- %58
      .pure .add64 [38, 0],  -- %59
      .pure (.const32 0x100#32) [],  -- %60
      .pure (.const32 0x31#32) [],  -- %61
      .pure (.const32 0x0#32) [],  -- %62
      .pure .trunc64to32 [58],  -- %63
      .pure .or32 [1, 0],  -- %64
      .pure (.allocaAddr 0 136) [],  -- %65
      .pure (.const64 0xffffffffffffffe8#64) [],  -- %66
      .pure .add64 [1, 0],  -- %67
      .store .X64 0 10,  -- effect
      .pure (.allocaAddr 0 136) [],  -- %68
      .pure (.const64 0xffffffffffffffc8#64) [],  -- %69
      .pure .add64 [1, 0],  -- %70
      .pure .zext32to64 [10],  -- %71
      .store .X64 1 0,  -- effect
      .pure (.allocaAddr 0 136) [],  -- %72
      .pure (.const64 0xfffffffffffffff4#64) [],  -- %73
      .pure .add64 [1, 0],  -- %74
      .store .W32 0 38,  -- effect
      .pure .zext32to64 [38],  -- %75
      .pure .zext32to64 [58],  -- %76
      .pure .zext32to64 [29],  -- %77
      .pure .zext32to64 [13],  -- %78
      .pure .zext32to64 [25],  -- %79
      .pure .zext32to64 [49],  -- %80
      .pure .zext32to64 [36],  -- %81
      .pure .zext32to64 [40],  -- %82
      .pure .zext32to64 [32],  -- %83
      .pure .zext32to64 [45],  -- %84
      .pure .zext32to64 [23],  -- %85
      .pure .zext32to64 [53],  -- %86
      .pure .zext32to64 [67]  -- %87
    ],
    term := .jump 60 [87, 12, 11, 10, 9, 8, 7, 6, 32, 5, 4, 28, 3, 2, 82, 81, 1, 0] }

theorem decompress_blk468_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_468 decompress_blk_468 = true := by
  decide +kernel

theorem decompress_blk468_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 468 decompress_blk_468 == some decompress_ir_468) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_469 : List (BitVec 8) :=
  [0xaf#8, 0xd3#8, 0x7a#8, 0x29#8, 0xae#8, 0x07#8, 0x7e#8, 0xa9#8, 0xe5#8, 0x03#8, 0x1f#8, 0x2a#8, 0xf5#8, 0x47#8, 0x43#8, 0x29#8, 0xeb#8, 0x7b#8, 0x49#8, 0x29#8, 0xe8#8, 0x1f#8, 0x40#8, 0xf9#8, 0xf8#8, 0x53#8, 0x40#8, 0xb9#8, 0xe3#8, 0x03#8, 0x1f#8, 0x2a#8, 0xa7#8, 0x03#8, 0x5f#8, 0xb8#8, 0xb3#8, 0x03#8, 0x5c#8, 0xf8#8, 0xe2#8, 0x03#8, 0x1f#8, 0x2a#8, 0x60#8, 0x00#8, 0x80#8, 0x12#8, 0x06#8, 0x20#8, 0x80#8, 0x52#8, 0xf0#8, 0x03#8, 0x1b#8, 0x2a#8]

@[expose] def decompress_blk_469 : FnMachBlock :=
  { startOff := 11868,
    insts := [
      { inst := .ldp .W32 false (.gpr 15#5) (.gpr 20#5) (.Offset (.gpr 29#5) 0xffffffffffffffd4#64) },
      { inst := .ldp .W64 false (.gpr 14#5) (.gpr 1#5) (.Offset (.gpr 29#5) 0xffffffffffffffe0#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 5#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .ldp .W32 false (.gpr 21#5) (.gpr 17#5) (.Offset (.sp) 0x18#64) },
      { inst := .ldp .W32 false (.gpr 11#5) (.gpr 30#5) (.Offset (.sp) 0x48#64) },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x38#64) },
      { inst := .ldr .W32 .W32 false (.gpr 24#5) (.Offset (.sp) 0x50#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 3#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 7#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff0#64) },
      { inst := .ldr .W64 .X64 false (.gpr 19#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffc0#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 2#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .moveWide .W32 .MOVN (.gpr 0#5) 0x3#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 6#5) 0x100#16 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 16#5) (.xzr) (.gpr 27#5) .LSL 0 }
    ],
    term := none }

-- Block 469 (%0=x27, %1=x25, %2=x22, %3=x18, %4=x28, %5=x23, %6=x26, %7=x4)
@[expose] def decompress_ir_469 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 136) [],  -- %8
      .pure (.const64 0xffffffffffffffd4#64) [],  -- %9
      .pure .add64 [1, 0],  -- %10
      .load .X64 false true 0,  -- %11
      .pure .trunc64to32 [0],  -- %12
      .pure (.lsr64Imm 32) [1],  -- %13
      .pure .trunc64to32 [0],  -- %14
      .pure (.allocaAddr 0 136) [],  -- %15
      .pure (.const64 0xffffffffffffffe0#64) [],  -- %16
      .pure .add64 [1, 0],  -- %17
      .loadPair64 0,  -- %18..%19
      .pure (.const32 0x0#32) [],  -- %20
      .pure (.const32 0x0#32) [],  -- %21
      .pure .or32 [1, 0],  -- %22
      .pure (.allocaAddr 0 0) [],  -- %23
      .load .X64 false true 0,  -- %24
      .pure .trunc64to32 [0],  -- %25
      .pure (.lsr64Imm 32) [1],  -- %26
      .pure .trunc64to32 [0],  -- %27
      .pure (.allocaAddr 0 48) [],  -- %28
      .load .X64 false true 0,  -- %29
      .pure .trunc64to32 [0],  -- %30
      .pure (.lsr64Imm 32) [1],  -- %31
      .pure .trunc64to32 [0],  -- %32
      .pure (.allocaAddr 0 32) [],  -- %33
      .load .X64 false true 0,  -- %34
      .pure (.allocaAddr 0 56) [],  -- %35
      .load .W32 false false 0,  -- %36
      .pure (.const32 0x0#32) [],  -- %37
      .pure (.const32 0x0#32) [],  -- %38
      .pure .or32 [1, 0],  -- %39
      .pure (.allocaAddr 0 136) [],  -- %40
      .pure (.const64 0xfffffffffffffff0#64) [],  -- %41
      .pure .add64 [1, 0],  -- %42
      .load .W32 false false 0,  -- %43
      .pure (.allocaAddr 0 136) [],  -- %44
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %45
      .pure .add64 [1, 0],  -- %46
      .load .X64 false true 0,  -- %47
      .pure (.const32 0x0#32) [],  -- %48
      .pure (.const32 0x0#32) [],  -- %49
      .pure .or32 [1, 0],  -- %50
      .pure (.const32 0xfffffffc#32) [],  -- %51
      .pure (.const32 0x100#32) [],  -- %52
      .pure (.const32 0x0#32) [],  -- %53
      .pure .trunc64to32 [53],  -- %54
      .pure .or32 [1, 0],  -- %55
      .pure .zext32to64 [3],  -- %56
      .pure .zext32to64 [24],  -- %57
      .pure .zext32to64 [43],  -- %58
      .pure .zext32to64 [28],  -- %59
      .pure .zext32to64 [47],  -- %60
      .pure .zext32to64 [10],  -- %61
      .pure .zext32to64 [22],  -- %62
      .pure .zext32to64 [37],  -- %63
      .pure .zext32to64 [41],  -- %64
      .pure .zext32to64 [37],  -- %65
      .pure .zext32to64 [22],  -- %66
      .pure .zext32to64 [11],  -- %67
      .pure .zext32to64 [31],  -- %68
      .pure .zext32to64 [17]  -- %69
    ],
    term := .jump 470 [68, 35, 67, 13, 12, 11, 10, 9, 22, 66, 8, 7, 6, 65, 5, 4, 64, 3, 2, 1, 63, 51, 62, 50, 0] }

theorem decompress_blk469_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_469 decompress_blk_469 = true := by
  decide +kernel

theorem decompress_blk469_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 469 decompress_blk_469 == some decompress_ir_469) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_470 : List (BitVec 8) :=
  [0xfb#8, 0x03#8, 0x19#8, 0x2a#8, 0xf9#8, 0x03#8, 0x08#8, 0xaa#8, 0x06#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_470 : FnMachBlock :=
  { startOff := 11924,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 27#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 25#5) (.xzr) (.gpr 8#5) .LSL 0 }
    ],
    term := some { inst := .b 0x18#64 } }

-- Block 470 (%0=x25, %1=x8, %2=x22, %3=x6, %4=x30, %5=x20, %6=x11, %7=x15, %8=x19, %9=x18, %10=x2, %11=x3, %12=x21, %13=x28, %14=x5, %15=x17, %16=x23, %17=x7, %18=x16, %19=x24, %20=x26, %21=x14, %22=x4, %23=x1, %24=x0)
@[expose] def decompress_ir_470 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %25
      .pure .trunc64to32 [25],  -- %26
      .pure .or32 [1, 0],  -- %27
      .pure (.const64 0x0#64) [],  -- %28
      .pure .or64 [0, 27],  -- %29
      .pure .zext32to64 [2]  -- %30
    ],
    term := .jump 475 [28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 0, 11, 10, 9, 8, 1, 7, 6] }

theorem decompress_blk470_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_470 decompress_blk_470 = true := by
  decide +kernel

theorem decompress_blk470_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 470 decompress_blk_470 == some decompress_ir_470) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_471 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x1f#8, 0x2a#8]

@[expose] def decompress_blk_471 : FnMachBlock :=
  { startOff := 11936,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 0#5) (.xzr) (.xzr) .LSL 0 }
    ],
    term := none }

-- Block 471 (%0=x7, %1=x26, %2=x3, %3=x22, %4=x6, %5=x30, %6=x20, %7=x15, %8=x19, %9=x18, %10=x2, %11=x21, %12=x28, %13=x5, %14=x17, %15=x23, %16=x16, %17=x27, %18=x24, %19=x14, %20=x4, %21=x25, %22=x1)
@[expose] def decompress_ir_471 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %23
      .pure (.const32 0x0#32) [],  -- %24
      .pure .or32 [1, 0],  -- %25
      .pure .zext32to64 [0]  -- %26
    ],
    term := .jump 472 [26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 0] }

theorem decompress_blk471_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_471 decompress_blk_471 = true := by
  decide +kernel

theorem decompress_blk471_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 471 decompress_blk_471 == some decompress_ir_471) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_472 : List (BitVec 8) :=
  [0xeb#8, 0x03#8, 0x07#8, 0x2a#8]

@[expose] def decompress_blk_472 : FnMachBlock :=
  { startOff := 11940,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.xzr) (.gpr 7#5) .LSL 0 }
    ],
    term := none }

-- Block 472 (%0=x7, %1=x26, %2=x3, %3=x22, %4=x6, %5=x30, %6=x20, %7=x15, %8=x19, %9=x18, %10=x2, %11=x21, %12=x28, %13=x5, %14=x17, %15=x23, %16=x16, %17=x27, %18=x24, %19=x14, %20=x4, %21=x25, %22=x1, %23=x0)
@[expose] def decompress_ir_472 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %24
      .pure .trunc64to32 [24],  -- %25
      .pure .or32 [1, 0],  -- %26
      .pure .zext32to64 [0]  -- %27
    ],
    term := .jump 473 [26, 25, 24, 23, 22, 21, 0, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk472_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_472 decompress_blk_472 = true := by
  decide +kernel

theorem decompress_blk472_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 472 decompress_blk_472 == some decompress_ir_472) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_473 : List (BitVec 8) :=
  [0xe7#8, 0x03#8, 0x1a#8, 0x2a#8]

@[expose] def decompress_blk_473 : FnMachBlock :=
  { startOff := 11944,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 7#5) (.xzr) (.gpr 26#5) .LSL 0 }
    ],
    term := none }

-- Block 473 (%0=x26, %1=x3, %2=x22, %3=x6, %4=x30, %5=x20, %6=x11, %7=x15, %8=x19, %9=x18, %10=x2, %11=x21, %12=x28, %13=x5, %14=x17, %15=x23, %16=x16, %17=x27, %18=x24, %19=x14, %20=x4, %21=x25, %22=x1, %23=x0)
@[expose] def decompress_ir_473 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %24
      .pure .trunc64to32 [24],  -- %25
      .pure .or32 [1, 0],  -- %26
      .pure .zext32to64 [0]  -- %27
    ],
    term := .jump 474 [26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 0, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk473_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_473 decompress_blk_473 = true := by
  decide +kernel

theorem decompress_blk473_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 473 decompress_blk_473 == some decompress_ir_473) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_474 : List (BitVec 8) :=
  [0xfa#8, 0x03#8, 0x03#8, 0x2a#8, 0xa3#8, 0x83#8, 0x5b#8, 0xb8#8]

@[expose] def decompress_blk_474 : FnMachBlock :=
  { startOff := 11948,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 26#5) (.xzr) (.gpr 3#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 3#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffb8#64) }
    ],
    term := none }

-- Block 474 (%0=x3, %1=x22, %2=x6, %3=x30, %4=x20, %5=x11, %6=x15, %7=x19, %8=x18, %9=x2, %10=x21, %11=x28, %12=x5, %13=x17, %14=x23, %15=x7, %16=x16, %17=x27, %18=x24, %19=x14, %20=x4, %21=x25, %22=x1, %23=x0)
@[expose] def decompress_ir_474 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %24
      .pure .trunc64to32 [24],  -- %25
      .pure .or32 [1, 0],  -- %26
      .pure (.allocaAddr 0 136) [],  -- %27
      .pure (.const64 0xffffffffffffffb8#64) [],  -- %28
      .pure .add64 [1, 0],  -- %29
      .load .W32 false false 0,  -- %30
      .pure .zext32to64 [0],  -- %31
      .pure .zext32to64 [5]  -- %32
    ],
    term := .jump 475 [31, 30, 29, 28, 27, 26, 25, 24, 23, 1, 22, 21, 20, 19, 18, 17, 16, 15, 14, 0, 13, 12, 11, 10, 9] }

theorem decompress_blk474_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_474 decompress_blk_474 = true := by
  decide +kernel

theorem decompress_blk474_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 474 decompress_blk_474 == some decompress_ir_474) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_475 : List (BitVec 8) :=
  [0xa8#8, 0x43#8, 0x5f#8, 0xb8#8, 0xc6#8, 0x7a#8, 0x00#8, 0x29#8, 0xd4#8, 0x2e#8, 0x01#8, 0x29#8, 0xcf#8, 0x4e#8, 0x02#8, 0x29#8, 0xd2#8, 0x0a#8, 0x03#8, 0x29#8, 0xc3#8, 0x56#8, 0x04#8, 0x29#8, 0xdc#8, 0x16#8, 0x05#8, 0x29#8, 0xd1#8, 0x5e#8, 0x06#8, 0x29#8, 0xc7#8, 0x42#8, 0x07#8, 0x29#8, 0xdb#8, 0x62#8, 0x08#8, 0x29#8, 0xda#8, 0x3a#8, 0x09#8, 0x29#8, 0xc8#8, 0x52#8, 0x00#8, 0xb9#8, 0xc4#8, 0x42#8, 0x05#8, 0xf8#8]

@[expose] def decompress_blk_475 : FnMachBlock :=
  { startOff := 11956,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff4#64) },
      { inst := .stp .W32 (.gpr 6#5) (.gpr 30#5) (.Offset (.gpr 22#5) 0x0#64) },
      { inst := .stp .W32 (.gpr 20#5) (.gpr 11#5) (.Offset (.gpr 22#5) 0x8#64) },
      { inst := .stp .W32 (.gpr 15#5) (.gpr 19#5) (.Offset (.gpr 22#5) 0x10#64) },
      { inst := .stp .W32 (.gpr 18#5) (.gpr 2#5) (.Offset (.gpr 22#5) 0x18#64) },
      { inst := .stp .W32 (.gpr 3#5) (.gpr 21#5) (.Offset (.gpr 22#5) 0x20#64) },
      { inst := .stp .W32 (.gpr 28#5) (.gpr 5#5) (.Offset (.gpr 22#5) 0x28#64) },
      { inst := .stp .W32 (.gpr 17#5) (.gpr 23#5) (.Offset (.gpr 22#5) 0x30#64) },
      { inst := .stp .W32 (.gpr 7#5) (.gpr 16#5) (.Offset (.gpr 22#5) 0x38#64) },
      { inst := .stp .W32 (.gpr 27#5) (.gpr 24#5) (.Offset (.gpr 22#5) 0x40#64) },
      { inst := .stp .W32 (.gpr 26#5) (.gpr 14#5) (.Offset (.gpr 22#5) 0x48#64) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 22#5) 0x50#64) },
      { inst := .str .X64 (.gpr 4#5) (.UnscaledOffset (.gpr 22#5) 0x54#64) }
    ],
    term := none }

-- Block 475 (%0=x22, %1=x6, %2=x30, %3=x20, %4=x11, %5=x15, %6=x19, %7=x18, %8=x2, %9=x3, %10=x21, %11=x28, %12=x5, %13=x17, %14=x23, %15=x7, %16=x16, %17=x27, %18=x24, %19=x26, %20=x14, %21=x4, %22=x25, %23=x1, %24=x0)
@[expose] def decompress_ir_475 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 136) [],  -- %25
      .pure (.const64 0xfffffffffffffff4#64) [],  -- %26
      .pure .add64 [1, 0],  -- %27
      .load .W32 false false 0,  -- %28
      .pure .trunc64to32 [27],  -- %29
      .pure .zext32to64 [0],  -- %30
      .pure .trunc64to32 [28],  -- %31
      .pure .zext32to64 [0],  -- %32
      .pure (.shl64Imm 32) [0],  -- %33
      .pure .or64 [3, 0],  -- %34
      .store .X64 34 0,  -- effect
      .pure .trunc64to32 [31],  -- %35
      .pure .zext32to64 [0],  -- %36
      .pure .trunc64to32 [32],  -- %37
      .pure .zext32to64 [0],  -- %38
      .pure (.shl64Imm 32) [0],  -- %39
      .pure .or64 [3, 0],  -- %40
      .pure (.const64 0x8#64) [],  -- %41
      .pure .add64 [41, 0],  -- %42
      .store .X64 0 2,  -- effect
      .pure .trunc64to32 [37],  -- %43
      .pure .zext32to64 [0],  -- %44
      .pure .trunc64to32 [38],  -- %45
      .pure .zext32to64 [0],  -- %46
      .pure (.shl64Imm 32) [0],  -- %47
      .pure .or64 [3, 0],  -- %48
      .pure (.const64 0x10#64) [],  -- %49
      .pure .add64 [49, 0],  -- %50
      .store .X64 0 2,  -- effect
      .pure .trunc64to32 [43],  -- %51
      .pure .zext32to64 [0],  -- %52
      .pure .trunc64to32 [44],  -- %53
      .pure .zext32to64 [0],  -- %54
      .pure (.shl64Imm 32) [0],  -- %55
      .pure .or64 [3, 0],  -- %56
      .pure (.const64 0x18#64) [],  -- %57
      .pure .add64 [57, 0],  -- %58
      .store .X64 0 2,  -- effect
      .pure .trunc64to32 [49],  -- %59
      .pure .zext32to64 [0],  -- %60
      .pure .trunc64to32 [50],  -- %61
      .pure .zext32to64 [0],  -- %62
      .pure (.shl64Imm 32) [0],  -- %63
      .pure .or64 [3, 0],  -- %64
      .pure (.const64 0x20#64) [],  -- %65
      .pure .add64 [65, 0],  -- %66
      .store .X64 0 2,  -- effect
      .pure .trunc64to32 [55],  -- %67
      .pure .zext32to64 [0],  -- %68
      .pure .trunc64to32 [56],  -- %69
      .pure .zext32to64 [0],  -- %70
      .pure (.shl64Imm 32) [0],  -- %71
      .pure .or64 [3, 0],  -- %72
      .pure (.const64 0x28#64) [],  -- %73
      .pure .add64 [73, 0],  -- %74
      .store .X64 0 2,  -- effect
      .pure .trunc64to32 [61],  -- %75
      .pure .zext32to64 [0],  -- %76
      .pure .trunc64to32 [62],  -- %77
      .pure .zext32to64 [0],  -- %78
      .pure (.shl64Imm 32) [0],  -- %79
      .pure .or64 [3, 0],  -- %80
      .pure (.const64 0x30#64) [],  -- %81
      .pure .add64 [81, 0],  -- %82
      .store .X64 0 2,  -- effect
      .pure .trunc64to32 [67],  -- %83
      .pure .zext32to64 [0],  -- %84
      .pure .trunc64to32 [68],  -- %85
      .pure .zext32to64 [0],  -- %86
      .pure (.shl64Imm 32) [0],  -- %87
      .pure .or64 [3, 0],  -- %88
      .pure (.const64 0x38#64) [],  -- %89
      .pure .add64 [89, 0],  -- %90
      .store .X64 0 2,  -- effect
      .pure .trunc64to32 [73],  -- %91
      .pure .zext32to64 [0],  -- %92
      .pure .trunc64to32 [74],  -- %93
      .pure .zext32to64 [0],  -- %94
      .pure (.shl64Imm 32) [0],  -- %95
      .pure .or64 [3, 0],  -- %96
      .pure (.const64 0x40#64) [],  -- %97
      .pure .add64 [97, 0],  -- %98
      .store .X64 0 2,  -- effect
      .pure .trunc64to32 [79],  -- %99
      .pure .zext32to64 [0],  -- %100
      .pure .trunc64to32 [80],  -- %101
      .pure .zext32to64 [0],  -- %102
      .pure (.shl64Imm 32) [0],  -- %103
      .pure .or64 [3, 0],  -- %104
      .pure (.const64 0x48#64) [],  -- %105
      .pure .add64 [105, 0],  -- %106
      .store .X64 0 2,  -- effect
      .pure (.const64 0x50#64) [],  -- %107
      .pure .add64 [107, 0],  -- %108
      .store .W32 0 80,  -- effect
      .pure (.const64 0x54#64) [],  -- %109
      .pure .add64 [109, 0],  -- %110
      .store .X64 0 89  -- effect
    ],
    term := .jump 476 [110, 88, 87, 86] }

theorem decompress_blk475_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_475 decompress_blk_475 = true := by
  decide +kernel

theorem decompress_blk475_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 475 decompress_blk_475 == some decompress_ir_475) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_476 : List (BitVec 8) :=
  [0xd9#8, 0xc2#8, 0x05#8, 0xf8#8, 0xc1#8, 0x42#8, 0x06#8, 0xf8#8]

@[expose] def decompress_blk_476 : FnMachBlock :=
  { startOff := 12008,
    insts := [
      { inst := .str .X64 (.gpr 25#5) (.UnscaledOffset (.gpr 22#5) 0x5c#64) },
      { inst := .str .X64 (.gpr 1#5) (.UnscaledOffset (.gpr 22#5) 0x64#64) }
    ],
    term := none }

-- Block 476 (%0=x22, %1=x25, %2=x1, %3=x0)
@[expose] def decompress_ir_476 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x5c#64) [],  -- %4
      .pure .add64 [4, 0],  -- %5
      .store .X64 0 4,  -- effect
      .pure (.const64 0x64#64) [],  -- %6
      .pure .add64 [6, 0],  -- %7
      .store .X64 0 5  -- effect
    ],
    term := .jump 477 [4] }

theorem decompress_blk476_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_476 decompress_blk_476 = true := by
  decide +kernel

theorem decompress_blk476_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 476 decompress_blk_476 == some decompress_ir_476) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_477 : List (BitVec 8) :=
  [0xf4#8, 0x4f#8, 0x4f#8, 0xa9#8, 0xf6#8, 0x57#8, 0x4e#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x4d#8, 0xa9#8, 0xfa#8, 0x67#8, 0x4c#8, 0xa9#8, 0xfc#8, 0x6f#8, 0x4b#8, 0xa9#8, 0xfd#8, 0x7b#8, 0x4a#8, 0xa9#8, 0xff#8, 0x03#8, 0x04#8, 0x91#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def decompress_blk_477 : FnMachBlock :=
  { startOff := 12016,
    insts := [
      { inst := .ldp .W64 false (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0xf0#64) },
      { inst := .ldp .W64 false (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0xe0#64) },
      { inst := .ldp .W64 false (.gpr 24#5) (.gpr 23#5) (.Offset (.sp) 0xd0#64) },
      { inst := .ldp .W64 false (.gpr 26#5) (.gpr 25#5) (.Offset (.sp) 0xc0#64) },
      { inst := .ldp .W64 false (.gpr 28#5) (.gpr 27#5) (.Offset (.sp) 0xb0#64) },
      { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.Offset (.sp) 0xa0#64) },
      { inst := .addSubImm .W64 .ADD (.sp) (.sp) 256#12 false }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

-- Block 477 (%0=x0)
@[expose] def decompress_ir_477 : BasicBlock :=
  { params := [.i64],
    ops := [
    ],
    term := .ret [0] }

theorem decompress_blk477_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_477 decompress_blk_477 = true := by
  decide +kernel

theorem decompress_blk477_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 477 decompress_blk_477 == some decompress_ir_477) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_478 : List (BitVec 8) :=
  [0xdf#8, 0x40#8, 0x00#8, 0x71#8, 0x2a#8, 0x0c#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_478 : FnMachBlock :=
  { startOff := 12048,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 6#5) 16#12 false }
    ],
    term := some { inst := .bCond .GE 0x184#64 } }

-- Block 478 (%0=x6, %1=x24, %2=x21, %3=x26, %4=x18, %5=x25, %6=x27, %7=x17, %8=x20, %9=x11, %10=x28, %11=x23, %12=x0, %13=x2, %14=x16, %15=x15, %16=x4, %17=x19, %18=x1, %19=x5, %20=x14, %21=x30, %22=x3, %23=x7, %24=x22)
@[expose] def decompress_ir_478 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [24],  -- %25
      .pure (.const32 0x10#32) [],  -- %26
      .pure .sub32 [1, 0],  -- %27
      .pure .subFlags32 [2, 1]  -- %28
    ],
    term := .condBr (.flags .GE 0) 489 [27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 7, 6, 9, 12, 4, 13, 8] 479 [16, 21, 13, 12, 28, 11, 10, 20, 9, 8, 17, 18, 24, 23, 15, 26, 7, 27, 14, 6, 25, 5, 19, 22, 4] }

theorem decompress_blk478_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_478 decompress_blk_478 = true := by
  decide +kernel

theorem decompress_blk478_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 478 decompress_blk_478 == some decompress_ir_478) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_479 : List (BitVec 8) :=
  [0x08#8, 0x24#8, 0x40#8, 0xb9#8, 0x89#8, 0x03#8, 0x80#8, 0x52#8, 0x09#8, 0x08#8, 0x00#8, 0xb9#8, 0x1f#8, 0x05#8, 0x00#8, 0x71#8, 0x6b#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_479 : FnMachBlock :=
  { startOff := 12056,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x1c#16 0 },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 0#5) 0x8#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 1#12 false }
    ],
    term := some { inst := .bCond .LT 0xc#64 } }

-- Block 479 (%0=x0, %1=x17, %2=x15, %3=x4, %4=x6, %5=x19, %6=x1, %7=x20, %8=x5, %9=x14, %10=x23, %11=x28, %12=x18, %13=x25, %14=x2, %15=x21, %16=x30, %17=x24, %18=x16, %19=x3, %20=x26, %21=x7, %22=x11, %23=x27, %24=x22)
@[expose] def decompress_ir_479 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x24#64) [],  -- %25
      .pure .add64 [25, 0],  -- %26
      .load .W32 false false 0,  -- %27
      .pure (.const32 0x1c#32) [],  -- %28
      .pure (.const64 0x8#64) [],  -- %29
      .pure .add64 [29, 0],  -- %30
      .store .W32 0 2,  -- effect
      .pure (.const32 0x1#32) [],  -- %31
      .pure .sub32 [4, 0],  -- %32
      .pure .subFlags32 [5, 1],  -- %33
      .pure .zext32to64 [6],  -- %34
      .pure .zext32to64 [7]  -- %35
    ],
    term := .condBr (.flags .LT 2) 481 [34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 35, 19, 18, 17, 16, 15, 14, 13, 1, 11, 12] 480 [35, 0, 31, 18, 20, 15, 23, 22, 12, 34, 28, 13, 24, 25, 21, 17, 33, 32, 30, 29, 27, 26, 19, 16, 14, 11] }

theorem decompress_blk479_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_479 decompress_blk_479 = true := by
  decide +kernel

theorem decompress_blk479_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 479 decompress_blk_479 == some decompress_ir_479) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_480 : List (BitVec 8) :=
  [0x0a#8, 0x20#8, 0x40#8, 0xb9#8, 0x52#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_480 : FnMachBlock :=
  { startOff := 12076,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 0#5) 0x20#64) }
    ],
    term := some { inst := .b 0x148#64 } }

-- Block 480 (%0=x0, %1=x8, %2=x6, %3=x24, %4=x21, %5=x26, %6=x18, %7=x25, %8=x27, %9=x17, %10=x20, %11=x11, %12=x28, %13=x23, %14=x2, %15=x16, %16=x15, %17=x4, %18=x19, %19=x1, %20=x5, %21=x14, %22=x30, %23=x3, %24=x7, %25=x22)
@[expose] def decompress_ir_480 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x20#64) [],  -- %26
      .pure .add64 [26, 0],  -- %27
      .load .W32 false false 0,  -- %28
      .pure .zext32to64 [0]  -- %29
    ],
    term := .jump 488 [28, 0, 29, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk480_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_480 decompress_blk_480 = true := by
  decide +kernel

theorem decompress_blk480_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 480 decompress_blk_480 == some decompress_ir_480) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_481 : List (BitVec 8) :=
  [0xe9#8, 0x03#8, 0x11#8, 0x2a#8, 0xf1#8, 0x03#8, 0x0f#8, 0x2a#8, 0xef#8, 0x03#8, 0x04#8, 0xaa#8, 0xe4#8, 0x03#8, 0x06#8, 0xaa#8, 0xe6#8, 0x03#8, 0x13#8, 0xaa#8, 0xf3#8, 0x03#8, 0x01#8, 0xaa#8, 0xe1#8, 0x03#8, 0x14#8, 0x2a#8, 0xf4#8, 0x03#8, 0x05#8, 0xaa#8, 0xe5#8, 0x03#8, 0x0e#8, 0xaa#8, 0xee#8, 0x03#8, 0x17#8, 0x2a#8, 0xf7#8, 0x03#8, 0x1c#8, 0x2a#8, 0xfc#8, 0x03#8, 0x12#8, 0x2a#8, 0xf2#8, 0x03#8, 0x19#8, 0xaa#8, 0xf9#8, 0x03#8, 0x02#8, 0xaa#8, 0xe2#8, 0x03#8, 0x15#8, 0x2a#8, 0xf5#8, 0x03#8, 0x09#8, 0x2a#8, 0x09#8, 0x00#8, 0x40#8, 0xf9#8, 0xfe#8, 0x4f#8, 0x00#8, 0xb9#8, 0xfe#8, 0x03#8, 0x18#8, 0x2a#8, 0xf8#8, 0x03#8, 0x10#8, 0x2a#8, 0xf0#8, 0x03#8, 0x03#8, 0x2a#8, 0x2a#8, 0x09#8, 0x40#8, 0xb9#8, 0xe3#8, 0x03#8, 0x1a#8, 0x2a#8, 0xfa#8, 0x03#8, 0x07#8, 0x2a#8, 0xe7#8, 0x03#8, 0x0b#8, 0x2a#8, 0x4b#8, 0x05#8, 0x00#8, 0x51#8, 0x05#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_481 : FnMachBlock :=
  { startOff := 12084,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 9#5) (.xzr) (.gpr 17#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 17#5) (.xzr) (.gpr 15#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 15#5) (.xzr) (.gpr 4#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 4#5) (.xzr) (.gpr 6#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 6#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 19#5) (.xzr) (.gpr 1#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 1#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 20#5) (.xzr) (.gpr 5#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 5#5) (.xzr) (.gpr 14#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 14#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 23#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 28#5) (.xzr) (.gpr 18#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 18#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 25#5) (.xzr) (.gpr 2#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 2#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 21#5) (.xzr) (.gpr 9#5) .LSL 0 },
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .str .W32 (.gpr 30#5) (.Offset (.sp) 0x4c#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 30#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 24#5) (.xzr) (.gpr 16#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 16#5) (.xzr) (.gpr 3#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 9#5) 0x8#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 3#5) (.xzr) (.gpr 26#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 26#5) (.xzr) (.gpr 7#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 7#5) (.xzr) (.gpr 11#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUB (.gpr 11#5) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .b 0x14#64 } }

-- Block 481 (%0=x17, %1=x15, %2=x4, %3=x6, %4=x19, %5=x1, %6=x20, %7=x5, %8=x14, %9=x23, %10=x28, %11=x18, %12=x25, %13=x2, %14=x21, %15=x0, %16=x30, %17=x24, %18=x16, %19=x3, %20=x26, %21=x7, %22=x11, %23=x8, %24=x22, %25=x27)
@[expose] def decompress_ir_481 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %26
      .pure .trunc64to32 [26],  -- %27
      .pure .or32 [1, 0],  -- %28
      .pure (.const32 0x0#32) [],  -- %29
      .pure .trunc64to32 [28],  -- %30
      .pure .or32 [1, 0],  -- %31
      .pure (.const64 0x0#64) [],  -- %32
      .pure .or64 [0, 30],  -- %33
      .pure (.const64 0x0#64) [],  -- %34
      .pure .or64 [0, 31],  -- %35
      .pure (.const64 0x0#64) [],  -- %36
      .pure .or64 [0, 32],  -- %37
      .pure (.const64 0x0#64) [],  -- %38
      .pure .or64 [0, 33],  -- %39
      .pure (.const32 0x0#32) [],  -- %40
      .pure .trunc64to32 [34],  -- %41
      .pure .or32 [1, 0],  -- %42
      .pure (.const64 0x0#64) [],  -- %43
      .pure .or64 [0, 36],  -- %44
      .pure (.const64 0x0#64) [],  -- %45
      .pure .or64 [0, 37],  -- %46
      .pure (.const32 0x0#32) [],  -- %47
      .pure .trunc64to32 [38],  -- %48
      .pure .or32 [1, 0],  -- %49
      .pure (.const32 0x0#32) [],  -- %50
      .pure .trunc64to32 [40],  -- %51
      .pure .or32 [1, 0],  -- %52
      .pure (.const32 0x0#32) [],  -- %53
      .pure .trunc64to32 [42],  -- %54
      .pure .or32 [1, 0],  -- %55
      .pure (.const64 0x0#64) [],  -- %56
      .pure .or64 [0, 44],  -- %57
      .pure (.const64 0x0#64) [],  -- %58
      .pure .or64 [0, 45],  -- %59
      .pure (.const32 0x0#32) [],  -- %60
      .pure .trunc64to32 [46],  -- %61
      .pure .or32 [1, 0],  -- %62
      .pure (.const32 0x0#32) [],  -- %63
      .pure .or32 [0, 35],  -- %64
      .load .X64 false true 49,  -- %65
      .pure (.allocaAddr 0 52) [],  -- %66
      .pure .trunc64to32 [50],  -- %67
      .store .W32 1 0,  -- effect
      .pure (.const32 0x0#32) [],  -- %68
      .pure .trunc64to32 [51],  -- %69
      .pure .or32 [1, 0],  -- %70
      .pure (.const32 0x0#32) [],  -- %71
      .pure .trunc64to32 [53],  -- %72
      .pure .or32 [1, 0],  -- %73
      .pure (.const32 0x0#32) [],  -- %74
      .pure .trunc64to32 [55],  -- %75
      .pure .or32 [1, 0],  -- %76
      .pure (.const64 0x8#64) [],  -- %77
      .pure .add64 [12, 0],  -- %78
      .load .W32 false false 0,  -- %79
      .pure (.const32 0x0#32) [],  -- %80
      .pure .trunc64to32 [60],  -- %81
      .pure .or32 [1, 0],  -- %82
      .pure (.const32 0x0#32) [],  -- %83
      .pure .trunc64to32 [62],  -- %84
      .pure .or32 [1, 0],  -- %85
      .pure (.const32 0x0#32) [],  -- %86
      .pure .trunc64to32 [64],  -- %87
      .pure .or32 [1, 0],  -- %88
      .pure (.const32 0x1#32) [],  -- %89
      .pure .sub32 [10, 0],  -- %90
      .pure .zext32to64 [0],  -- %91
      .pure .zext32to64 [3],  -- %92
      .pure .zext32to64 [7],  -- %93
      .pure .zext32to64 [11],  -- %94
      .pure .zext32to64 [18],  -- %95
      .pure .zext32to64 [31],  -- %96
      .pure .zext32to64 [23],  -- %97
      .pure .zext32to64 [27],  -- %98
      .pure .zext32to64 [36],  -- %99
      .pure .zext32to64 [44],  -- %100
      .pure .zext32to64 [48],  -- %101
      .pure .zext32to64 [52],  -- %102
      .pure .zext32to64 [60],  -- %103
      .pure .zext32to64 [72]  -- %104
    ],
    term := .jump 483 [13, 12, 11, 10, 9, 8, 7, 6, 39, 89, 81, 5, 45, 47, 4, 3, 2, 58, 60, 1, 65, 67, 69, 71, 0, 80, 79] }

theorem decompress_blk481_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_481 decompress_blk_481 = true := by
  decide +kernel

theorem decompress_blk481_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 481 decompress_blk_481 == some decompress_ir_481) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_482 : List (BitVec 8) :=
  [0x0c#8, 0x21#8, 0x00#8, 0x51#8, 0x6b#8, 0x05#8, 0x00#8, 0x51#8, 0x9f#8, 0x21#8, 0x00#8, 0x31#8, 0x8c#8, 0x03#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_482 : FnMachBlock :=
  { startOff := 12192,
    insts := [
      { inst := .addSubImm .W32 .SUB (.gpr 12#5) (.gpr 8#5) 8#12 false },
      { inst := .addSubImm .W32 .SUB (.gpr 11#5) (.gpr 11#5) 1#12 false },
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 12#5) 8#12 false }
    ],
    term := some { inst := .bCond .GT 0x70#64 } }

-- Block 482 (%0=x8, %1=x11, %2=x7, %3=x26, %4=x3, %5=x16, %6=x21, %7=x24, %8=x30, %9=x2, %10=x25, %11=x18, %12=x28, %13=x23, %14=x14, %15=x5, %16=x20, %17=x1, %18=x19, %19=x6, %20=x4, %21=x15, %22=x17, %23=x10, %24=x0, %25=x9, %26=x27, %27=x22)
@[expose] def decompress_ir_482 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [27],  -- %28
      .pure (.const32 0x8#32) [],  -- %29
      .pure .sub32 [1, 0],  -- %30
      .pure .trunc64to32 [29],  -- %31
      .pure (.const32 0x1#32) [],  -- %32
      .pure .sub32 [1, 0],  -- %33
      .pure (.const32 0x8#32) [],  -- %34
      .pure .add32 [4, 0],  -- %35
      .pure .addFlags32 [5, 1],  -- %36
      .pure .zext32to64 [3]  -- %37
    ],
    term := .condBr (.flags .GT 1) 487 [35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 37, 14, 13, 11, 10] 483 [0, 35, 34, 33, 32, 31, 30, 29, 12, 13, 37, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 10, 11] }

theorem decompress_blk482_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_482 decompress_blk_482 = true := by
  decide +kernel

theorem decompress_blk482_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 482 decompress_blk_482 == some decompress_ir_482) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_483 : List (BitVec 8) :=
  [0x7f#8, 0x05#8, 0x00#8, 0x31#8, 0x00#8, 0x02#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_483 : FnMachBlock :=
  { startOff := 12208,
    insts := [
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 11#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0x40#64 } }

-- Block 483 (%0=x11, %1=x7, %2=x26, %3=x3, %4=x16, %5=x21, %6=x24, %7=x30, %8=x9, %9=x0, %10=x8, %11=x2, %12=x25, %13=x18, %14=x28, %15=x23, %16=x14, %17=x5, %18=x20, %19=x1, %20=x19, %21=x6, %22=x4, %23=x15, %24=x17, %25=x22, %26=x27)
@[expose] def decompress_ir_483 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [26],  -- %27
      .pure (.const32 0x1#32) [],  -- %28
      .pure .add32 [1, 0],  -- %29
      .pure .addFlags32 [2, 1]  -- %30
    ],
    term := .condBr (.flags .EQ 0) 486 [29, 28, 27, 26, 25, 24, 23, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] 484 [22, 21, 20, 30, 29, 28, 27, 26, 25, 24, 23, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 4, 5] }

theorem decompress_blk483_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_483 decompress_blk_483 = true := by
  decide +kernel

theorem decompress_blk483_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 483 decompress_blk_483 == some decompress_ir_483) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_484 : List (BitVec 8) :=
  [0x2c#8, 0x01#8, 0x40#8, 0xf9#8, 0x0a#8, 0x20#8, 0x40#8, 0xb9#8, 0x08#8, 0x21#8, 0x00#8, 0x11#8, 0x8d#8, 0x15#8, 0x40#8, 0x38#8, 0x2c#8, 0x01#8, 0x00#8, 0xf9#8, 0x2c#8, 0x0d#8, 0x40#8, 0xb9#8, 0xaa#8, 0x21#8, 0x0a#8, 0x2a#8, 0x8c#8, 0x05#8, 0x00#8, 0x31#8, 0x0a#8, 0x20#8, 0x04#8, 0x29#8, 0x2b#8, 0x31#8, 0x01#8, 0x29#8, 0x03#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_484 : FnMachBlock :=
  { startOff := 12216,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 12#5) (.Offset (.gpr 9#5) 0x0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 0#5) 0x20#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 8#5) 8#12 false },
      { inst := .ldr .W32 .B8 false (.gpr 13#5) (.PostIndex (.gpr 12#5) 0x1#64) },
      { inst := .str .X64 (.gpr 12#5) (.Offset (.gpr 9#5) 0x0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 12#5) (.Offset (.gpr 9#5) 0xc#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 10#5) (.gpr 13#5) (.gpr 10#5) .LSL 8 },
      { inst := .addSubImm .W32 .ADDS (.gpr 12#5) (.gpr 12#5) 1#12 false },
      { inst := .stp .W32 (.gpr 10#5) (.gpr 8#5) (.Offset (.gpr 0#5) 0x20#64) },
      { inst := .stp .W32 (.gpr 11#5) (.gpr 12#5) (.Offset (.gpr 9#5) 0x8#64) }
    ],
    term := some { inst := .bCond .CC 0xffffffffffffffc0#64 } }

-- Block 484 (%0=x9, %1=x0, %2=x8, %3=x11, %4=x7, %5=x26, %6=x3, %7=x16, %8=x21, %9=x24, %10=x30, %11=x2, %12=x25, %13=x18, %14=x28, %15=x23, %16=x14, %17=x5, %18=x20, %19=x1, %20=x19, %21=x6, %22=x4, %23=x15, %24=x17, %25=x27, %26=x22)
@[expose] def decompress_ir_484 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .X64 false true 26,  -- %27
      .pure (.const64 0x20#64) [],  -- %28
      .pure .add64 [27, 0],  -- %29
      .load .W32 false false 0,  -- %30
      .pure .trunc64to32 [28],  -- %31
      .pure (.const32 0x8#32) [],  -- %32
      .pure .add32 [1, 0],  -- %33
      .pure (.const64 0x1#64) [],  -- %34
      .pure .add64 [7, 0],  -- %35
      .load .B8 false false 8,  -- %36
      .store .X64 36 1,  -- effect
      .pure (.const64 0xc#64) [],  -- %37
      .pure .add64 [37, 0],  -- %38
      .load .W32 false false 0,  -- %39
      .pure (.shl32Imm 8) [9],  -- %40
      .pure .or32 [4, 0],  -- %41
      .pure (.const32 0x1#32) [],  -- %42
      .pure .add32 [3, 0],  -- %43
      .pure .addFlags32 [4, 1],  -- %44
      .pure .zext32to64 [3],  -- %45
      .pure .zext32to64 [12],  -- %46
      .pure (.shl64Imm 32) [0],  -- %47
      .pure .or64 [2, 0],  -- %48
      .pure (.const64 0x20#64) [],  -- %49
      .pure .add64 [48, 0],  -- %50
      .store .X64 0 2,  -- effect
      .pure .trunc64to32 [47],  -- %51
      .pure .zext32to64 [0],  -- %52
      .pure .zext32to64 [9],  -- %53
      .pure (.shl64Imm 32) [0],  -- %54
      .pure .or64 [2, 0],  -- %55
      .pure (.const64 0x8#64) [],  -- %56
      .pure .add64 [56, 0],  -- %57
      .store .X64 0 2,  -- effect
      .pure .zext32to64 [24],  -- %58
      .pure .zext32to64 [17],  -- %59
      .pure .zext32to64 [26],  -- %60
      .pure .zext32to64 [19]  -- %61
    ],
    term := .condBr (.flags .CC 17) 482 [3, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 2, 60, 61, 36, 35] 485 [61, 1, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 0, 60, 36, 35] }

theorem decompress_blk484_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_484 decompress_blk_484 = true := by
  decide +kernel

theorem decompress_blk484_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 484 decompress_blk_484 == some decompress_ir_484) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_485 : List (BitVec 8) :=
  [0x2c#8, 0x11#8, 0x40#8, 0xb9#8, 0x8c#8, 0x05#8, 0x00#8, 0x11#8, 0x2c#8, 0x11#8, 0x00#8, 0xb9#8, 0xec#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_485 : FnMachBlock :=
  { startOff := 12260,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 12#5) (.gpr 12#5) 1#12 false },
      { inst := .str .W32 (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) }
    ],
    term := some { inst := .b 0xffffffffffffffb0#64 } }

-- Block 485 (%0=x9, %1=x8, %2=x11, %3=x7, %4=x26, %5=x3, %6=x16, %7=x21, %8=x24, %9=x30, %10=x2, %11=x25, %12=x18, %13=x28, %14=x23, %15=x14, %16=x5, %17=x20, %18=x1, %19=x19, %20=x6, %21=x4, %22=x15, %23=x17, %24=x10, %25=x0, %26=x27, %27=x22)
@[expose] def decompress_ir_485 : BasicBlock :=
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
    term := .jump 482 [33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 34, 8, 7] }

theorem decompress_blk485_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_485 decompress_blk_485 = true := by
  decide +kernel

theorem decompress_blk485_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 485 decompress_blk_485 == some decompress_ir_485) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_486 : List (BitVec 8) :=
  [0xeb#8, 0x03#8, 0x07#8, 0x2a#8, 0xe7#8, 0x03#8, 0x1a#8, 0x2a#8, 0xfa#8, 0x03#8, 0x03#8, 0x2a#8, 0xe3#8, 0x03#8, 0x10#8, 0x2a#8, 0xe8#8, 0x03#8, 0x15#8, 0x2a#8, 0xf0#8, 0x03#8, 0x18#8, 0x2a#8, 0xf8#8, 0x03#8, 0x1e#8, 0x2a#8, 0xfe#8, 0x4f#8, 0x40#8, 0xb9#8, 0xe0#8, 0x03#8, 0x1f#8, 0x2a#8, 0x2d#8, 0x03#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_486 : FnMachBlock :=
  { startOff := 12276,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.xzr) (.gpr 7#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 7#5) (.xzr) (.gpr 26#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 26#5) (.xzr) (.gpr 3#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 3#5) (.xzr) (.gpr 16#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 8#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 16#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 24#5) (.xzr) (.gpr 30#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 30#5) (.Offset (.sp) 0x4c#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 0#5) (.xzr) (.xzr) .LSL 0 }
    ],
    term := some { inst := .b 0xcb4#64 } }

-- Block 486 (%0=x7, %1=x26, %2=x3, %3=x16, %4=x21, %5=x24, %6=x30, %7=x2, %8=x25, %9=x18, %10=x28, %11=x23, %12=x14, %13=x5, %14=x20, %15=x1, %16=x19, %17=x6, %18=x4, %19=x15, %20=x17, %21=x22, %22=x27)
@[expose] def decompress_ir_486 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %23
      .pure .trunc64to32 [23],  -- %24
      .pure .or32 [1, 0],  -- %25
      .pure (.const32 0x0#32) [],  -- %26
      .pure .trunc64to32 [25],  -- %27
      .pure .or32 [1, 0],  -- %28
      .pure (.const32 0x0#32) [],  -- %29
      .pure .trunc64to32 [27],  -- %30
      .pure .or32 [1, 0],  -- %31
      .pure (.const32 0x0#32) [],  -- %32
      .pure .trunc64to32 [29],  -- %33
      .pure .or32 [1, 0],  -- %34
      .pure (.const32 0x0#32) [],  -- %35
      .pure .trunc64to32 [31],  -- %36
      .pure .or32 [1, 0],  -- %37
      .pure (.const32 0x0#32) [],  -- %38
      .pure .trunc64to32 [33],  -- %39
      .pure .or32 [1, 0],  -- %40
      .pure (.const32 0x0#32) [],  -- %41
      .pure .trunc64to32 [35],  -- %42
      .pure .or32 [1, 0],  -- %43
      .pure (.allocaAddr 0 52) [],  -- %44
      .load .W32 false false 0,  -- %45
      .pure (.const32 0x0#32) [],  -- %46
      .pure (.const32 0x0#32) [],  -- %47
      .pure .or32 [1, 0],  -- %48
      .pure .zext32to64 [11],  -- %49
      .pure .zext32to64 [4],  -- %50
      .pure .zext32to64 [25],  -- %51
      .pure .zext32to64 [17],  -- %52
      .pure .zext32to64 [24],  -- %53
      .pure .zext32to64 [13],  -- %54
      .pure .zext32to64 [11],  -- %55
      .pure .zext32to64 [24],  -- %56
      .pure .zext32to64 [8]  -- %57
    ],
    term := .jump 596 [50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 8, 36, 7, 6, 5, 4, 3, 35, 2, 1, 0] }

theorem decompress_blk486_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_486 decompress_blk_486 = true := by
  decide +kernel

theorem decompress_blk486_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 486 decompress_blk_486 == some decompress_ir_486) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_487 : List (BitVec 8) :=
  [0xeb#8, 0x03#8, 0x07#8, 0x2a#8, 0xe7#8, 0x03#8, 0x1a#8, 0x2a#8, 0xfa#8, 0x03#8, 0x03#8, 0x2a#8, 0xe3#8, 0x03#8, 0x10#8, 0x2a#8, 0xe9#8, 0x03#8, 0x15#8, 0x2a#8, 0xf0#8, 0x03#8, 0x18#8, 0x2a#8, 0xf8#8, 0x03#8, 0x1e#8, 0x2a#8, 0xfe#8, 0x4f#8, 0x40#8, 0xb9#8, 0xf5#8, 0x03#8, 0x02#8, 0x2a#8, 0xe2#8, 0x03#8, 0x19#8, 0xaa#8, 0xf9#8, 0x03#8, 0x12#8, 0xaa#8, 0xf2#8, 0x03#8, 0x1c#8, 0x2a#8, 0xfc#8, 0x03#8, 0x17#8, 0x2a#8, 0xf7#8, 0x03#8, 0x0e#8, 0x2a#8, 0xee#8, 0x03#8, 0x05#8, 0xaa#8, 0xe5#8, 0x03#8, 0x14#8, 0xaa#8, 0xf4#8, 0x03#8, 0x01#8, 0x2a#8, 0xe1#8, 0x03#8, 0x13#8, 0xaa#8, 0xf3#8, 0x03#8, 0x06#8, 0xaa#8, 0xe6#8, 0x03#8, 0x04#8, 0xaa#8, 0xe4#8, 0x03#8, 0x0f#8, 0xaa#8, 0xef#8, 0x03#8, 0x11#8, 0x2a#8, 0xf1#8, 0x03#8, 0x09#8, 0x2a#8]

@[expose] def decompress_blk_487 : FnMachBlock :=
  { startOff := 12316,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.xzr) (.gpr 7#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 7#5) (.xzr) (.gpr 26#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 26#5) (.xzr) (.gpr 3#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 3#5) (.xzr) (.gpr 16#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 9#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 16#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 24#5) (.xzr) (.gpr 30#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 30#5) (.Offset (.sp) 0x4c#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 21#5) (.xzr) (.gpr 2#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 25#5) (.xzr) (.gpr 18#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 18#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 28#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 23#5) (.xzr) (.gpr 14#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 14#5) (.xzr) (.gpr 5#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 5#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 20#5) (.xzr) (.gpr 1#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 19#5) (.xzr) (.gpr 6#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 6#5) (.xzr) (.gpr 4#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 4#5) (.xzr) (.gpr 15#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 15#5) (.xzr) (.gpr 17#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 17#5) (.xzr) (.gpr 9#5) .LSL 0 }
    ],
    term := none }

-- Block 487 (%0=x7, %1=x26, %2=x3, %3=x16, %4=x21, %5=x24, %6=x30, %7=x2, %8=x25, %9=x18, %10=x28, %11=x23, %12=x14, %13=x5, %14=x20, %15=x1, %16=x19, %17=x6, %18=x4, %19=x15, %20=x17, %21=x8, %22=x10, %23=x0, %24=x27, %25=x22)
@[expose] def decompress_ir_487 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %26
      .pure .trunc64to32 [26],  -- %27
      .pure .or32 [1, 0],  -- %28
      .pure (.const32 0x0#32) [],  -- %29
      .pure .trunc64to32 [28],  -- %30
      .pure .or32 [1, 0],  -- %31
      .pure (.const32 0x0#32) [],  -- %32
      .pure .trunc64to32 [30],  -- %33
      .pure .or32 [1, 0],  -- %34
      .pure (.const32 0x0#32) [],  -- %35
      .pure .trunc64to32 [32],  -- %36
      .pure .or32 [1, 0],  -- %37
      .pure (.const32 0x0#32) [],  -- %38
      .pure .trunc64to32 [34],  -- %39
      .pure .or32 [1, 0],  -- %40
      .pure (.const32 0x0#32) [],  -- %41
      .pure .trunc64to32 [36],  -- %42
      .pure .or32 [1, 0],  -- %43
      .pure (.const32 0x0#32) [],  -- %44
      .pure .trunc64to32 [38],  -- %45
      .pure .or32 [1, 0],  -- %46
      .pure (.allocaAddr 0 52) [],  -- %47
      .load .W32 false false 0,  -- %48
      .pure (.const32 0x0#32) [],  -- %49
      .pure .trunc64to32 [42],  -- %50
      .pure .or32 [1, 0],  -- %51
      .pure (.const64 0x0#64) [],  -- %52
      .pure .or64 [0, 44],  -- %53
      .pure (.const64 0x0#64) [],  -- %54
      .pure .or64 [0, 45],  -- %55
      .pure (.const32 0x0#32) [],  -- %56
      .pure .trunc64to32 [46],  -- %57
      .pure .or32 [1, 0],  -- %58
      .pure (.const32 0x0#32) [],  -- %59
      .pure .trunc64to32 [48],  -- %60
      .pure .or32 [1, 0],  -- %61
      .pure (.const32 0x0#32) [],  -- %62
      .pure .trunc64to32 [50],  -- %63
      .pure .or32 [1, 0],  -- %64
      .pure (.const64 0x0#64) [],  -- %65
      .pure .or64 [0, 52],  -- %66
      .pure (.const64 0x0#64) [],  -- %67
      .pure .or64 [0, 53],  -- %68
      .pure (.const32 0x0#32) [],  -- %69
      .pure .trunc64to32 [54],  -- %70
      .pure .or32 [1, 0],  -- %71
      .pure (.const64 0x0#64) [],  -- %72
      .pure .or64 [0, 56],  -- %73
      .pure (.const64 0x0#64) [],  -- %74
      .pure .or64 [0, 57],  -- %75
      .pure (.const64 0x0#64) [],  -- %76
      .pure .or64 [0, 58],  -- %77
      .pure (.const64 0x0#64) [],  -- %78
      .pure .or64 [0, 59],  -- %79
      .pure (.const32 0x0#32) [],  -- %80
      .pure .trunc64to32 [60],  -- %81
      .pure .or32 [1, 0],  -- %82
      .pure (.const32 0x0#32) [],  -- %83
      .pure .or32 [0, 43],  -- %84
      .pure .zext32to64 [38],  -- %85
      .pure .zext32to64 [34],  -- %86
      .pure .zext32to64 [52],  -- %87
      .pure .zext32to64 [29],  -- %88
      .pure .zext32to64 [4],  -- %89
      .pure .zext32to64 [18],  -- %90
      .pure .zext32to64 [62],  -- %91
      .pure .zext32to64 [30],  -- %92
      .pure .zext32to64 [28],  -- %93
      .pure .zext32to64 [50],  -- %94
      .pure .zext32to64 [12],  -- %95
      .pure .zext32to64 [47],  -- %96
      .pure .zext32to64 [59],  -- %97
      .pure .zext32to64 [66]  -- %98
    ],
    term := .jump 488 [77, 76, 75, 21, 13, 12, 11, 10, 43, 74, 9, 8, 7, 6, 5, 45, 4, 3, 19, 23, 25, 30, 32, 2, 1, 0, 73] }

theorem decompress_blk487_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_487 decompress_blk_487 = true := by
  decide +kernel

theorem decompress_blk487_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 487 decompress_blk_487 == some decompress_ir_487) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_488 : List (BitVec 8) :=
  [0x08#8, 0x05#8, 0x00#8, 0x51#8, 0x49#8, 0x25#8, 0xc8#8, 0x1a#8, 0x0a#8, 0xc0#8, 0x26#8, 0x8b#8, 0x08#8, 0x24#8, 0x00#8, 0xb9#8, 0xc6#8, 0x04#8, 0x00#8, 0x11#8, 0x28#8, 0x01#8, 0x00#8, 0x12#8, 0x48#8, 0xf1#8, 0x35#8, 0x39#8, 0x9f#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_488 : FnMachBlock :=
  { startOff := 12408,
    insts := [
      { inst := .addSubImm .W32 .SUB (.gpr 8#5) (.gpr 8#5) 1#12 false },
      { inst := .dataProc2 .W32 .LSRV (.gpr 9#5) (.gpr 10#5) (.gpr 8#5) },
      { inst := .addSubExt .W64 .ADD (.gpr 10#5) (.gpr 0#5) (.gpr 6#5) .SXTW 0 },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 6#5) (.gpr 6#5) 1#12 false },
      { inst := .logicalImm .W32 .AND (.gpr 8#5) (.gpr 9#5) 0x100000001#64 },
      { inst := .str .B8 (.gpr 8#5) (.Offset (.gpr 10#5) 0xd7c#64) }
    ],
    term := some { inst := .b 0xfffffffffffffe7c#64 } }

-- Block 488 (%0=x8, %1=x10, %2=x0, %3=x6, %4=x24, %5=x21, %6=x26, %7=x18, %8=x25, %9=x27, %10=x17, %11=x20, %12=x11, %13=x28, %14=x23, %15=x2, %16=x16, %17=x15, %18=x4, %19=x19, %20=x1, %21=x5, %22=x14, %23=x30, %24=x3, %25=x7, %26=x22)
@[expose] def decompress_ir_488 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [26],  -- %27
      .pure (.const32 0x1#32) [],  -- %28
      .pure .sub32 [1, 0],  -- %29
      .pure .trunc64to32 [28],  -- %30
      .pure .lsr32 [0, 1],  -- %31
      .pure .trunc64to32 [28],  -- %32
      .pure .sext32to64 [0],  -- %33
      .pure .add64 [31, 0],  -- %34
      .pure (.const64 0x24#64) [],  -- %35
      .pure .add64 [33, 0],  -- %36
      .store .W32 0 7,  -- effect
      .pure .trunc64to32 [33],  -- %37
      .pure (.const32 0x1#32) [],  -- %38
      .pure .add32 [1, 0],  -- %39
      .pure (.const32 0x1#32) [],  -- %40
      .pure .and32 [9, 0],  -- %41
      .pure (.const64 0xd7c#64) [],  -- %42
      .pure .add64 [8, 0],  -- %43
      .store .B8 0 2,  -- effect
      .pure .zext32to64 [4]  -- %44
    ],
    term := .jump 478 [0, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 42, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18] }

theorem decompress_blk488_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_488 decompress_blk_488 = true := by
  decide +kernel

theorem decompress_blk488_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 488 decompress_blk_488 == some decompress_ir_488) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_489 : List (BitVec 8) :=
  [0x00#8, 0xe4#8, 0x00#8, 0x6f#8, 0xe8#8, 0x03#8, 0x18#8, 0x2a#8, 0xf8#8, 0x03#8, 0x15#8, 0x2a#8, 0xe8#8, 0x53#8, 0x00#8, 0xb9#8, 0xe8#8, 0x03#8, 0x1a#8, 0x2a#8, 0xf5#8, 0x03#8, 0x12#8, 0x2a#8, 0xf9#8, 0x1f#8, 0x00#8, 0xf9#8, 0xf9#8, 0x03#8, 0x1b#8, 0x2a#8, 0xfb#8, 0x03#8, 0x11#8, 0x2a#8, 0xf3#8, 0x03#8, 0x14#8, 0x2a#8, 0xf4#8, 0x03#8, 0x0b#8, 0x2a#8, 0xfa#8, 0x03#8, 0x1c#8, 0x2a#8, 0xfc#8, 0x03#8, 0x17#8, 0x2a#8, 0xf7#8, 0x03#8, 0x08#8, 0x2a#8, 0xf2#8, 0x03#8, 0x1f#8, 0x2a#8, 0x08#8, 0xf0#8, 0x31#8, 0x91#8, 0xe2#8, 0x13#8, 0x00#8, 0xf9#8, 0xf0#8, 0x33#8, 0x00#8, 0xb9#8, 0x00#8, 0x01#8, 0x00#8, 0xad#8, 0x00#8, 0x01#8, 0x01#8, 0xad#8, 0x00#8, 0x01#8, 0x02#8, 0xad#8, 0x00#8, 0x01#8, 0x03#8, 0xad#8, 0x00#8, 0x01#8, 0x04#8, 0xad#8, 0x00#8, 0x01#8, 0x05#8, 0xad#8, 0x00#8, 0x01#8, 0x06#8, 0xad#8, 0x00#8, 0x01#8, 0x07#8, 0xad#8]

@[expose] def decompress_blk_489 : FnMachBlock :=
  { startOff := 12440,
    insts := [
      { inst := .simdImmShift true true 0#4 0#3 28#5 0#5 0#5 },
      { inst := .logicalShift .W32 .ORR (.gpr 8#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 24#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.sp) 0x50#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 8#5) (.xzr) (.gpr 26#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 21#5) (.xzr) (.gpr 18#5) .LSL 0 },
      { inst := .str .X64 (.gpr 25#5) (.Offset (.sp) 0x38#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 25#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 27#5) (.xzr) (.gpr 17#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 19#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 20#5) (.xzr) (.gpr 11#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 26#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 28#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 23#5) (.xzr) (.gpr 8#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 18#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.gpr 0#5) 3196#12 false },
      { inst := .str .X64 (.gpr 2#5) (.Offset (.sp) 0x20#64) },
      { inst := .str .W32 (.gpr 16#5) (.Offset (.sp) 0x30#64) },
      { inst := .stpSimd .Q128 0#5 0#5 (.Offset (.gpr 8#5) 0x0#64) },
      { inst := .stpSimd .Q128 0#5 0#5 (.Offset (.gpr 8#5) 0x20#64) },
      { inst := .stpSimd .Q128 0#5 0#5 (.Offset (.gpr 8#5) 0x40#64) },
      { inst := .stpSimd .Q128 0#5 0#5 (.Offset (.gpr 8#5) 0x60#64) },
      { inst := .stpSimd .Q128 0#5 0#5 (.Offset (.gpr 8#5) 0x80#64) },
      { inst := .stpSimd .Q128 0#5 0#5 (.Offset (.gpr 8#5) 0xa0#64) },
      { inst := .stpSimd .Q128 0#5 0#5 (.Offset (.gpr 8#5) 0xc0#64) },
      { inst := .stpSimd .Q128 0#5 0#5 (.Offset (.gpr 8#5) 0xe0#64) }
    ],
    term := none }

-- Block 489 (%0=x24, %1=x21, %2=x26, %3=x18, %4=x25, %5=x27, %6=x17, %7=x20, %8=x11, %9=x28, %10=x23, %11=x0, %12=x2, %13=x16, %14=x30, %15=x3, %16=x5, %17=x4, %18=x22, %19=x15, %20=x14)
@[expose] def decompress_ir_489 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const128 0x0#128) [],  -- %21
      .pure (.const32 0x0#32) [],  -- %22
      .pure .trunc64to32 [22],  -- %23
      .pure .or32 [1, 0],  -- %24
      .pure (.const32 0x0#32) [],  -- %25
      .pure .trunc64to32 [24],  -- %26
      .pure .or32 [1, 0],  -- %27
      .pure (.allocaAddr 0 56) [],  -- %28
      .store .W32 0 4,  -- effect
      .pure (.const32 0x0#32) [],  -- %29
      .pure .trunc64to32 [27],  -- %30
      .pure .or32 [1, 0],  -- %31
      .pure (.const32 0x0#32) [],  -- %32
      .pure .trunc64to32 [29],  -- %33
      .pure .or32 [1, 0],  -- %34
      .pure (.allocaAddr 0 32) [],  -- %35
      .store .X64 0 31,  -- effect
      .pure (.const32 0x0#32) [],  -- %36
      .pure .trunc64to32 [31],  -- %37
      .pure .or32 [1, 0],  -- %38
      .pure (.const32 0x0#32) [],  -- %39
      .pure .trunc64to32 [33],  -- %40
      .pure .or32 [1, 0],  -- %41
      .pure (.const32 0x0#32) [],  -- %42
      .pure .trunc64to32 [35],  -- %43
      .pure .or32 [1, 0],  -- %44
      .pure (.const32 0x0#32) [],  -- %45
      .pure .trunc64to32 [37],  -- %46
      .pure .or32 [1, 0],  -- %47
      .pure (.const32 0x0#32) [],  -- %48
      .pure .trunc64to32 [39],  -- %49
      .pure .or32 [1, 0],  -- %50
      .pure (.const32 0x0#32) [],  -- %51
      .pure .trunc64to32 [41],  -- %52
      .pure .or32 [1, 0],  -- %53
      .pure (.const32 0x0#32) [],  -- %54
      .pure .or32 [0, 23],  -- %55
      .pure (.const32 0x0#32) [],  -- %56
      .pure (.const32 0x0#32) [],  -- %57
      .pure .or32 [1, 0],  -- %58
      .pure (.const64 0xc7c#64) [],  -- %59
      .pure .add64 [48, 0],  -- %60
      .pure (.allocaAddr 0 8) [],  -- %61
      .store .X64 0 49,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %62
      .pure .trunc64to32 [49],  -- %63
      .store .W32 1 0,  -- effect
      .storePairQ 3 42 42,  -- effect
      .pure (.const64 0x20#64) [],  -- %64
      .pure .add64 [4, 0],  -- %65
      .storePairQ 0 44 44,  -- effect
      .pure (.const64 0x40#64) [],  -- %66
      .pure .add64 [6, 0],  -- %67
      .storePairQ 0 46 46,  -- effect
      .pure (.const64 0x60#64) [],  -- %68
      .pure .add64 [8, 0],  -- %69
      .storePairQ 0 48 48,  -- effect
      .pure (.const64 0x80#64) [],  -- %70
      .pure .add64 [10, 0],  -- %71
      .storePairQ 0 50 50,  -- effect
      .pure (.const64 0xa0#64) [],  -- %72
      .pure .add64 [12, 0],  -- %73
      .storePairQ 0 52 52,  -- effect
      .pure (.const64 0xc0#64) [],  -- %74
      .pure .add64 [14, 0],  -- %75
      .storePairQ 0 54 54,  -- effect
      .pure (.const64 0xe0#64) [],  -- %76
      .pure .add64 [16, 0],  -- %77
      .storePairQ 0 56 56,  -- effect
      .pure .zext32to64 [19],  -- %78
      .pure .zext32to64 [23],  -- %79
      .pure .zext32to64 [26],  -- %80
      .pure .zext32to64 [30],  -- %81
      .pure .zext32to64 [34],  -- %82
      .pure .zext32to64 [38],  -- %83
      .pure .zext32to64 [49],  -- %84
      .pure .zext32to64 [43],  -- %85
      .pure .zext32to64 [47],  -- %86
      .pure .zext32to64 [59]  -- %87
    ],
    term := .jump 490 [9, 73, 72, 76, 71, 70, 8, 7, 6, 5, 4, 3, 2, 1, 0, 69, 68, 67] }

theorem decompress_blk489_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_489 decompress_blk_489 = true := by
  decide +kernel

theorem decompress_blk489_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 489 decompress_blk_489 == some decompress_ir_489) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_490 : List (BitVec 8) :=
  [0x5f#8, 0x3e#8, 0x00#8, 0x71#8, 0xac#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_490 : FnMachBlock :=
  { startOff := 12544,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 18#5) 15#12 false }
    ],
    term := some { inst := .bCond .GT 0x34#64 } }

-- Block 490 (%0=x18, %1=x30, %2=x3, %3=x0, %4=x5, %5=x4, %6=x23, %7=x28, %8=x26, %9=x20, %10=x19, %11=x21, %12=x27, %13=x25, %14=x24, %15=x22, %16=x15, %17=x14)
@[expose] def decompress_ir_490 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [17],  -- %18
      .pure (.const32 0xf#32) [],  -- %19
      .pure .sub32 [1, 0],  -- %20
      .pure .subFlags32 [2, 1]  -- %21
    ],
    term := .condBr (.flags .GT 0) 496 [21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6] 491 [18, 21, 15, 4, 16, 17, 13, 11, 14, 10, 20, 19, 12, 9, 8, 7, 6, 5] }

theorem decompress_blk490_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_490 decompress_blk_490 = true := by
  decide +kernel

theorem decompress_blk490_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 490 decompress_blk_490 == some decompress_ir_490) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_491 : List (BitVec 8) :=
  [0x08#8, 0xc0#8, 0x32#8, 0x8b#8, 0x08#8, 0xf1#8, 0x75#8, 0x39#8, 0xc8#8, 0x00#8, 0x00#8, 0x34#8]

@[expose] def decompress_blk_491 : FnMachBlock :=
  { startOff := 12552,
    insts := [
      { inst := .addSubExt .W64 .ADD (.gpr 8#5) (.gpr 0#5) (.gpr 18#5) .SXTW 0 },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.Offset (.gpr 8#5) 0xd7c#64) }
    ],
    term := some { inst := .cbz .W32 false (.gpr 8#5) 0x18#64 } }

-- Block 491 (%0=x0, %1=x18, %2=x23, %3=x14, %4=x4, %5=x5, %6=x26, %7=x19, %8=x28, %9=x21, %10=x30, %11=x3, %12=x20, %13=x27, %14=x25, %15=x24, %16=x22, %17=x15)
@[expose] def decompress_ir_491 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [16],  -- %18
      .pure .sext32to64 [0],  -- %19
      .pure .add64 [19, 0],  -- %20
      .pure (.const64 0xd7c#64) [],  -- %21
      .pure .add64 [1, 0],  -- %22
      .load .B8 false false 0  -- %23
    ],
    term := .condBr (.eqZero32 0) 494 [21, 22, 13, 12, 23, 18, 19, 15, 17, 11, 16, 14, 10, 9, 8, 7, 6, 20] 492 [21, 23, 20, 19, 18, 17, 16, 15, 14, 22, 11, 8, 10, 9, 12, 7, 6] }

theorem decompress_blk491_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_491 decompress_blk_491 = true := by
  decide +kernel

theorem decompress_blk491_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 491 decompress_blk_491 == some decompress_ir_491) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_492 : List (BitVec 8) :=
  [0xfe#8, 0x03#8, 0x1f#8, 0x2a#8, 0xea#8, 0x03#8, 0x17#8, 0x2a#8, 0xdf#8, 0x3f#8, 0x00#8, 0x71#8, 0xcd#8, 0x99#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_492 : FnMachBlock :=
  { startOff := 12564,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 30#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 10#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 30#5) 15#12 false }
    ],
    term := some { inst := .bCond .LE 0xfffffffffffff338#64 } }

-- Block 492 (%0=x23, %1=x0, %2=x14, %3=x4, %4=x5, %5=x26, %6=x19, %7=x28, %8=x21, %9=x18, %10=x20, %11=x24, %12=x27, %13=x25, %14=x3, %15=x22, %16=x15)
@[expose] def decompress_ir_492 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %17
      .pure (.const32 0x0#32) [],  -- %18
      .pure .or32 [1, 0],  -- %19
      .pure (.const32 0x0#32) [],  -- %20
      .pure .trunc64to32 [20],  -- %21
      .pure .or32 [1, 0],  -- %22
      .pure (.const32 0xf#32) [],  -- %23
      .pure .sub32 [4, 0],  -- %24
      .pure .subFlags32 [5, 1],  -- %25
      .pure .zext32to64 [3],  -- %26
      .pure .zext32to64 [7],  -- %27
      .pure .zext32to64 [5],  -- %28
      .pure .zext32to64 [9]  -- %29
    ],
    term := .condBr (.flags .LE 4) 380 [28, 27, 3, 26, 25, 24, 23, 22, 21, 19, 20, 18, 17, 16, 2, 14, 13, 15] 493 [1, 20, 0, 15, 28, 25, 26, 22, 24, 19, 23, 21, 17, 16, 18, 14, 13, 27] }

theorem decompress_blk492_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_492 decompress_blk_492 = true := by
  decide +kernel

theorem decompress_blk492_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 492 decompress_blk_492 == some decompress_ir_492) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_493 : List (BitVec 8) :=
  [0x02#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_493 : FnMachBlock :=
  { startOff := 12580,
    insts := [
    ],
    term := some { inst := .b 0x8#64 } }

-- Block 493 (%0=x10, %1=x18, %2=x30, %3=x3, %4=x0, %5=x5, %6=x4, %7=x28, %8=x26, %9=x20, %10=x19, %11=x21, %12=x27, %13=x25, %14=x24, %15=x22, %16=x15, %17=x14)
@[expose] def decompress_ir_493 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .jump 495 [17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] }

theorem decompress_blk493_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_493 decompress_blk_493 = true := by
  decide +kernel

theorem decompress_blk493_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 493 decompress_blk_493 == some decompress_ir_493) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_494 : List (BitVec 8) :=
  [0xea#8, 0x03#8, 0x17#8, 0x2a#8]

@[expose] def decompress_blk_494 : FnMachBlock :=
  { startOff := 12584,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 10#5) (.xzr) (.gpr 23#5) .LSL 0 }
    ],
    term := none }

-- Block 494 (%0=x23, %1=x18, %2=x30, %3=x3, %4=x0, %5=x5, %6=x4, %7=x28, %8=x26, %9=x20, %10=x19, %11=x21, %12=x27, %13=x25, %14=x24, %15=x22, %16=x15, %17=x14)
@[expose] def decompress_ir_494 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %18
      .pure .trunc64to32 [18],  -- %19
      .pure .or32 [1, 0],  -- %20
      .pure .zext32to64 [0]  -- %21
    ],
    term := .jump 495 [0, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk494_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_494 decompress_blk_494 = true := by
  decide +kernel

theorem decompress_blk494_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 494 decompress_blk_494 == some decompress_ir_494) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_495 : List (BitVec 8) :=
  [0xf7#8, 0x03#8, 0x0a#8, 0x2a#8, 0x52#8, 0x06#8, 0x00#8, 0x11#8, 0xf3#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_495 : FnMachBlock :=
  { startOff := 12588,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 23#5) (.xzr) (.gpr 10#5) .LSL 0 },
      { inst := .addSubImm .W32 .ADD (.gpr 18#5) (.gpr 18#5) 1#12 false }
    ],
    term := some { inst := .b 0xffffffffffffffcc#64 } }

-- Block 495 (%0=x10, %1=x18, %2=x30, %3=x3, %4=x0, %5=x5, %6=x4, %7=x28, %8=x26, %9=x20, %10=x19, %11=x21, %12=x27, %13=x25, %14=x24, %15=x22, %16=x15, %17=x14)
@[expose] def decompress_ir_495 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %18
      .pure .trunc64to32 [18],  -- %19
      .pure .or32 [1, 0],  -- %20
      .pure .trunc64to32 [19],  -- %21
      .pure (.const32 0x1#32) [],  -- %22
      .pure .add32 [1, 0],  -- %23
      .pure .zext32to64 [0],  -- %24
      .pure .zext32to64 [4]  -- %25
    ],
    term := .jump 490 [1, 23, 22, 21, 20, 19, 0, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8] }

theorem decompress_blk495_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_495 decompress_blk_495 = true := by
  decide +kernel

theorem decompress_blk495_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 495 decompress_blk_495 == some decompress_ir_495) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_496 : List (BitVec 8) :=
  [0xb2#8, 0x83#8, 0x1c#8, 0xf8#8, 0xfe#8, 0x4f#8, 0x00#8, 0xb9#8, 0xa3#8, 0x83#8, 0x1b#8, 0xb8#8, 0xe0#8, 0x97#8, 0x00#8, 0xa9#8, 0xe4#8, 0x23#8, 0x00#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x07#8, 0x40#8, 0xf9#8, 0x08#8, 0x78#8, 0x4c#8, 0xb9#8, 0xe8#8, 0x02#8, 0x00#8, 0x34#8]

@[expose] def decompress_blk_496 : FnMachBlock :=
  { startOff := 12600,
    insts := [
      { inst := .str .X64 (.gpr 18#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffc8#64) },
      { inst := .str .W32 (.gpr 30#5) (.Offset (.sp) 0x4c#64) },
      { inst := .str .W32 (.gpr 3#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffb8#64) },
      { inst := .stp .W64 (.gpr 0#5) (.gpr 5#5) (.Offset (.sp) 0x8#64) },
      { inst := .str .X64 (.gpr 4#5) (.Offset (.sp) 0x40#64) },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom makeMaps_dAtomId 0) 1 0 },
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset (.sp) 0x8#64) },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 0#5) 0xc78#64) }
    ],
    term := some { inst := .cbz .W32 false (.gpr 8#5) 0x5c#64 } }

-- Block 496 (%0=x18, %1=x30, %2=x3, %3=x0, %4=x5, %5=x4, %6=x23, %7=x28, %8=x26, %9=x20, %10=x19, %11=x21, %12=x27, %13=x25, %14=x24, %15=x22)
@[expose] def decompress_ir_496 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 136) [],  -- %16
      .pure (.const64 0xffffffffffffffc8#64) [],  -- %17
      .pure .add64 [1, 0],  -- %18
      .store .X64 0 18,  -- effect
      .pure (.allocaAddr 0 52) [],  -- %19
      .pure .trunc64to32 [18],  -- %20
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 136) [],  -- %21
      .pure (.const64 0xffffffffffffffb8#64) [],  -- %22
      .pure .add64 [1, 0],  -- %23
      .pure .trunc64to32 [21],  -- %24
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 40) [],  -- %25
      .store .X64 0 20,  -- effect
      .call 3 [22] 0,  -- call (void)
      .pure (.const64 0xc78#64) [],  -- %26
      .pure .add64 [23, 0],  -- %27
      .load .W32 false false 0,  -- %28
      .pure .zext32to64 [0]  -- %29
    ],
    term := .condBr (.eqZero32 1) 498 [23, 22, 21, 20, 19, 25, 18, 17, 16, 15, 14] 497 [0, 19, 18, 23, 22, 21, 25, 17, 16, 15, 26, 14] }

theorem decompress_blk496_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_496 decompress_blk_496 = true := by
  decide +kernel

theorem decompress_blk496_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 496 decompress_blk_496 == some decompress_ir_496) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_497 : List (BitVec 8) :=
  [0x07#8, 0x09#8, 0x00#8, 0x11#8, 0xe8#8, 0x93#8, 0x43#8, 0xa9#8, 0xfe#8, 0xa7#8, 0x49#8, 0x29#8, 0xf4#8, 0x03#8, 0x13#8, 0x2a#8, 0xb3#8, 0x1b#8, 0x7c#8, 0xa9#8, 0xae#8, 0x07#8, 0x7e#8, 0xa9#8, 0xf2#8, 0x03#8, 0x15#8, 0x2a#8, 0xb7#8, 0x43#8, 0x1b#8, 0xb8#8, 0xf7#8, 0x03#8, 0x1c#8, 0x2a#8, 0xfc#8, 0x03#8, 0x1a#8, 0x2a#8, 0xe5#8, 0x0b#8, 0x40#8, 0xf9#8, 0xe2#8, 0x13#8, 0x40#8, 0xf9#8, 0xa3#8, 0x83#8, 0x5b#8, 0xb8#8, 0xf0#8, 0x33#8, 0x40#8, 0xb9#8, 0xba#8, 0x03#8, 0x5f#8, 0xb8#8, 0xf1#8, 0x03#8, 0x1b#8, 0x2a#8, 0xaf#8, 0x43#8, 0x5d#8, 0xb8#8, 0xfb#8, 0x03#8, 0x19#8, 0x2a#8, 0xf9#8, 0x03#8, 0x08#8, 0xaa#8, 0xf5#8, 0x03#8, 0x18#8, 0x2a#8, 0xf8#8, 0x03#8, 0x09#8, 0x2a#8, 0xa5#8, 0xf5#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_497 : FnMachBlock :=
  { startOff := 12636,
    insts := [
      { inst := .addSubImm .W32 .ADD (.gpr 7#5) (.gpr 8#5) 2#12 false },
      { inst := .ldp .W64 false (.gpr 8#5) (.gpr 4#5) (.Offset (.sp) 0x38#64) },
      { inst := .ldp .W32 false (.gpr 30#5) (.gpr 9#5) (.Offset (.sp) 0x4c#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 20#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .ldp .W64 false (.gpr 19#5) (.gpr 6#5) (.Offset (.gpr 29#5) 0xffffffffffffffc0#64) },
      { inst := .ldp .W64 false (.gpr 14#5) (.gpr 1#5) (.Offset (.gpr 29#5) 0xffffffffffffffe0#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 18#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .str .W32 (.gpr 23#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffb4#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 23#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 28#5) (.xzr) (.gpr 26#5) .LSL 0 },
      { inst := .ldr .W64 .X64 false (.gpr 5#5) (.Offset (.sp) 0x10#64) },
      { inst := .ldr .W64 .X64 false (.gpr 2#5) (.Offset (.sp) 0x20#64) },
      { inst := .ldr .W32 .W32 false (.gpr 3#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffb8#64) },
      { inst := .ldr .W32 .W32 false (.gpr 16#5) (.Offset (.sp) 0x30#64) },
      { inst := .ldr .W32 .W32 false (.gpr 26#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff0#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 17#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 15#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffd4#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 27#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 25#5) (.xzr) (.gpr 8#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 21#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 24#5) (.xzr) (.gpr 9#5) .LSL 0 }
    ],
    term := some { inst := .b 0xffffffffffffd694#64 } }

-- Block 497 (%0=x8, %1=x19, %2=x21, %3=x23, %4=x28, %5=x26, %6=slot1, %7=x27, %8=x25, %9=x24, %10=x0, %11=x22)
@[expose] def decompress_ir_497 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [11],  -- %12
      .pure (.const32 0x2#32) [],  -- %13
      .pure .add32 [1, 0],  -- %14
      .pure (.allocaAddr 0 32) [],  -- %15
      .loadPair64 0,  -- %16..%17
      .pure (.allocaAddr 0 52) [],  -- %18
      .load .X64 false true 0,  -- %19
      .pure .trunc64to32 [0],  -- %20
      .pure (.lsr64Imm 32) [1],  -- %21
      .pure .trunc64to32 [0],  -- %22
      .pure (.const32 0x0#32) [],  -- %23
      .pure .trunc64to32 [22],  -- %24
      .pure .or32 [1, 0],  -- %25
      .pure (.allocaAddr 0 136) [],  -- %26
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %27
      .pure .add64 [1, 0],  -- %28
      .loadPair64 0,  -- %29..%30
      .pure (.allocaAddr 0 136) [],  -- %31
      .pure (.const64 0xffffffffffffffe0#64) [],  -- %32
      .pure .add64 [1, 0],  -- %33
      .loadPair64 0,  -- %34..%35
      .pure (.const32 0x0#32) [],  -- %36
      .pure .trunc64to32 [34],  -- %37
      .pure .or32 [1, 0],  -- %38
      .pure (.allocaAddr 0 136) [],  -- %39
      .pure (.const64 0xffffffffffffffb4#64) [],  -- %40
      .pure .add64 [1, 0],  -- %41
      .pure .trunc64to32 [38],  -- %42
      .store .W32 1 0,  -- effect
      .pure (.const32 0x0#32) [],  -- %43
      .pure .trunc64to32 [39],  -- %44
      .pure .or32 [1, 0],  -- %45
      .pure (.const32 0x0#32) [],  -- %46
      .pure .trunc64to32 [41],  -- %47
      .pure .or32 [1, 0],  -- %48
      .pure (.allocaAddr 0 8) [],  -- %49
      .load .X64 false true 0,  -- %50
      .pure (.allocaAddr 0 136) [],  -- %51
      .pure (.const64 0xffffffffffffffb8#64) [],  -- %52
      .pure .add64 [1, 0],  -- %53
      .load .W32 false false 0,  -- %54
      .pure (.allocaAddr 0 24) [],  -- %55
      .load .W32 false false 0,  -- %56
      .pure (.allocaAddr 0 136) [],  -- %57
      .pure (.const64 0xfffffffffffffff0#64) [],  -- %58
      .pure .add64 [1, 0],  -- %59
      .load .W32 false false 0,  -- %60
      .pure (.const32 0x0#32) [],  -- %61
      .pure .trunc64to32 [54],  -- %62
      .pure .or32 [1, 0],  -- %63
      .pure (.allocaAddr 0 136) [],  -- %64
      .pure (.const64 0xffffffffffffffd4#64) [],  -- %65
      .pure .add64 [1, 0],  -- %66
      .load .W32 false false 0,  -- %67
      .pure (.const32 0x0#32) [],  -- %68
      .pure .trunc64to32 [60],  -- %69
      .pure .or32 [1, 0],  -- %70
      .pure (.const64 0x0#64) [],  -- %71
      .pure .or64 [0, 55],  -- %72
      .pure (.const32 0x0#32) [],  -- %73
      .pure .trunc64to32 [64],  -- %74
      .pure .or32 [1, 0],  -- %75
      .pure (.const32 0x0#32) [],  -- %76
      .pure .or32 [0, 54],  -- %77
      .pure .zext32to64 [17],  -- %78
      .pure .zext32to64 [1],  -- %79
      .pure .zext32to64 [54],  -- %80
      .pure .zext32to64 [35],  -- %81
      .pure .zext32to64 [33],  -- %82
      .pure .zext32to64 [68],  -- %83
      .pure .zext32to64 [27],  -- %84
      .pure .zext32to64 [14],  -- %85
      .pure .zext32to64 [47],  -- %86
      .pure .zext32to64 [11],  -- %87
      .pure .zext32to64 [24],  -- %88
      .pure .zext32to64 [68],  -- %89
      .pure .zext32to64 [22],  -- %90
      .pure .zext32to64 [36]  -- %91
    ],
    term := .jump 82 [81, 13, 12, 62, 61, 74, 85, 11, 10, 19, 9, 8, 41, 7, 6, 5, 4, 3, 80, 2, 1, 0, 57, 56] }

theorem decompress_blk497_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_497 decompress_blk_497 = true := by
  decide +kernel

theorem decompress_blk497_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 497 decompress_blk_497 == some decompress_ir_497) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_498 : List (BitVec 8) :=
  [0xe8#8, 0x03#8, 0x17#8, 0x2a#8, 0xf7#8, 0x03#8, 0x1c#8, 0x2a#8, 0xfc#8, 0x03#8, 0x1a#8, 0x2a#8, 0xfa#8, 0x03#8, 0x08#8, 0x2a#8, 0xe8#8, 0x93#8, 0x43#8, 0xa9#8, 0xfe#8, 0xa7#8, 0x49#8, 0x29#8, 0xeb#8, 0x03#8, 0x14#8, 0x2a#8, 0xf4#8, 0x03#8, 0x13#8, 0x2a#8, 0xe5#8, 0x0b#8, 0x40#8, 0xf9#8, 0xb3#8, 0x1b#8, 0x7c#8, 0xa9#8, 0xe2#8, 0x13#8, 0x40#8, 0xf9#8, 0xae#8, 0x07#8, 0x7e#8, 0xa9#8, 0xa3#8, 0x83#8, 0x5b#8, 0xb8#8, 0xf0#8, 0x33#8, 0x40#8, 0xb9#8, 0xa7#8, 0x03#8, 0x5f#8, 0xb8#8, 0xaf#8, 0x43#8, 0x5d#8, 0xb8#8, 0x60#8, 0x00#8, 0x80#8, 0x12#8, 0xf2#8, 0x03#8, 0x15#8, 0x2a#8, 0xf1#8, 0x03#8, 0x1b#8, 0x2a#8, 0xfb#8, 0x03#8, 0x19#8, 0x2a#8, 0xf9#8, 0x03#8, 0x08#8, 0xaa#8, 0xf5#8, 0x03#8, 0x18#8, 0x2a#8, 0xf8#8, 0x03#8, 0x09#8, 0x2a#8, 0x29#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_498 : FnMachBlock :=
  { startOff := 12724,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 8#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 23#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 28#5) (.xzr) (.gpr 26#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 26#5) (.xzr) (.gpr 8#5) .LSL 0 },
      { inst := .ldp .W64 false (.gpr 8#5) (.gpr 4#5) (.Offset (.sp) 0x38#64) },
      { inst := .ldp .W32 false (.gpr 30#5) (.gpr 9#5) (.Offset (.sp) 0x4c#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 20#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .ldr .W64 .X64 false (.gpr 5#5) (.Offset (.sp) 0x10#64) },
      { inst := .ldp .W64 false (.gpr 19#5) (.gpr 6#5) (.Offset (.gpr 29#5) 0xffffffffffffffc0#64) },
      { inst := .ldr .W64 .X64 false (.gpr 2#5) (.Offset (.sp) 0x20#64) },
      { inst := .ldp .W64 false (.gpr 14#5) (.gpr 1#5) (.Offset (.gpr 29#5) 0xffffffffffffffe0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 3#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffb8#64) },
      { inst := .ldr .W32 .W32 false (.gpr 16#5) (.Offset (.sp) 0x30#64) },
      { inst := .ldr .W32 .W32 false (.gpr 7#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 15#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffd4#64) },
      { inst := .moveWide .W32 .MOVN (.gpr 0#5) 0x3#16 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 18#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 17#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 27#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 25#5) (.xzr) (.gpr 8#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 21#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 24#5) (.xzr) (.gpr 9#5) .LSL 0 }
    ],
    term := some { inst := .b 0xfffffffffffffca4#64 } }

-- Block 498 (%0=x23, %1=x28, %2=x26, %3=x20, %4=x19, %5=slot1, %6=x21, %7=x27, %8=x25, %9=x24, %10=x22)
@[expose] def decompress_ir_498 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %11
      .pure .trunc64to32 [11],  -- %12
      .pure .or32 [1, 0],  -- %13
      .pure (.const32 0x0#32) [],  -- %14
      .pure .trunc64to32 [13],  -- %15
      .pure .or32 [1, 0],  -- %16
      .pure (.const32 0x0#32) [],  -- %17
      .pure .trunc64to32 [15],  -- %18
      .pure .or32 [1, 0],  -- %19
      .pure (.const32 0x0#32) [],  -- %20
      .pure .or32 [0, 7],  -- %21
      .pure (.allocaAddr 0 32) [],  -- %22
      .loadPair64 0,  -- %23..%24
      .pure (.allocaAddr 0 52) [],  -- %25
      .load .X64 false true 0,  -- %26
      .pure .trunc64to32 [0],  -- %27
      .pure (.lsr64Imm 32) [1],  -- %28
      .pure .trunc64to32 [0],  -- %29
      .pure (.const32 0x0#32) [],  -- %30
      .pure .trunc64to32 [27],  -- %31
      .pure .or32 [1, 0],  -- %32
      .pure (.const32 0x0#32) [],  -- %33
      .pure .trunc64to32 [29],  -- %34
      .pure .or32 [1, 0],  -- %35
      .pure (.allocaAddr 0 136) [],  -- %36
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %37
      .pure .add64 [1, 0],  -- %38
      .loadPair64 0,  -- %39..%40
      .pure (.allocaAddr 0 8) [],  -- %41
      .load .X64 false true 0,  -- %42
      .pure (.allocaAddr 0 136) [],  -- %43
      .pure (.const64 0xffffffffffffffe0#64) [],  -- %44
      .pure .add64 [1, 0],  -- %45
      .loadPair64 0,  -- %46..%47
      .pure (.allocaAddr 0 136) [],  -- %48
      .pure (.const64 0xffffffffffffffb8#64) [],  -- %49
      .pure .add64 [1, 0],  -- %50
      .load .W32 false false 0,  -- %51
      .pure (.allocaAddr 0 24) [],  -- %52
      .load .W32 false false 0,  -- %53
      .pure (.allocaAddr 0 136) [],  -- %54
      .pure (.const64 0xfffffffffffffff0#64) [],  -- %55
      .pure .add64 [1, 0],  -- %56
      .load .W32 false false 0,  -- %57
      .pure (.allocaAddr 0 136) [],  -- %58
      .pure (.const64 0xffffffffffffffd4#64) [],  -- %59
      .pure .add64 [1, 0],  -- %60
      .load .W32 false false 0,  -- %61
      .pure (.const32 0xfffffffc#32) [],  -- %62
      .pure (.const32 0x0#32) [],  -- %63
      .pure .trunc64to32 [57],  -- %64
      .pure .or32 [1, 0],  -- %65
      .pure (.const32 0x0#32) [],  -- %66
      .pure .trunc64to32 [59],  -- %67
      .pure .or32 [1, 0],  -- %68
      .pure (.const32 0x0#32) [],  -- %69
      .pure .trunc64to32 [61],  -- %70
      .pure .or32 [1, 0],  -- %71
      .pure (.const64 0x0#64) [],  -- %72
      .pure .or64 [0, 49],  -- %73
      .pure (.const32 0x0#32) [],  -- %74
      .pure .trunc64to32 [65],  -- %75
      .pure .or32 [1, 0],  -- %76
      .pure (.const32 0x0#32) [],  -- %77
      .pure .or32 [0, 48],  -- %78
      .pure .zext32to64 [51],  -- %79
      .pure .zext32to64 [44],  -- %80
      .pure .zext32to64 [48],  -- %81
      .pure .zext32to64 [20],  -- %82
      .pure .zext32to64 [17],  -- %83
      .pure .zext32to64 [32],  -- %84
      .pure .zext32to64 [8],  -- %85
      .pure .zext32to64 [66],  -- %86
      .pure .zext32to64 [18],  -- %87
      .pure .zext32to64 [71],  -- %88
      .pure .zext32to64 [31],  -- %89
      .pure .zext32to64 [36],  -- %90
      .pure .zext32to64 [19],  -- %91
      .pure .zext32to64 [13],  -- %92
      .pure .zext32to64 [71],  -- %93
      .pure .zext32to64 [31]  -- %94
    ],
    term := .jump 475 [84, 54, 15, 14, 13, 12, 55, 11, 52, 10, 9, 8, 89, 7, 6, 5, 4, 3, 2, 1, 48, 70, 21, 47, 0] }

theorem decompress_blk498_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_498 decompress_blk_498 = true := by
  decide +kernel

theorem decompress_blk498_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 498 decompress_blk_498 == some decompress_ir_498) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_499 : List (BitVec 8) :=
  [0xec#8, 0x03#8, 0x10#8, 0x2a#8, 0xf0#8, 0x03#8, 0x13#8, 0xaa#8, 0xea#8, 0x03#8, 0x18#8, 0x2a#8, 0xf8#8, 0x03#8, 0x0f#8, 0x2a#8, 0xee#8, 0x03#8, 0x1c#8, 0x2a#8, 0xfb#8, 0x2f#8, 0x00#8, 0xb9#8, 0xfb#8, 0x03#8, 0x07#8, 0x2a#8, 0xe7#8, 0x03#8, 0x17#8, 0x2a#8, 0xf7#8, 0x03#8, 0x04#8, 0xaa#8, 0xef#8, 0x03#8, 0x12#8, 0x2a#8, 0xe6#8, 0x03#8, 0x01#8, 0xaa#8, 0xe1#8, 0x03#8, 0x05#8, 0xaa#8, 0x1f#8, 0x02#8, 0x08#8, 0x6b#8, 0xea#8, 0x53#8, 0x00#8, 0xb9#8, 0x2a#8, 0x11#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_499 : FnMachBlock :=
  { startOff := 12820,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 12#5) (.xzr) (.gpr 16#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 16#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 10#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 24#5) (.xzr) (.gpr 15#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 14#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .str .W32 (.gpr 27#5) (.Offset (.sp) 0x2c#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 27#5) (.xzr) (.gpr 7#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 7#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 23#5) (.xzr) (.gpr 4#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 15#5) (.xzr) (.gpr 18#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 6#5) (.xzr) (.gpr 1#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 5#5) .LSL 0 },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 16#5) (.gpr 8#5) .LSL 0 },
      { inst := .str .W32 (.gpr 10#5) (.Offset (.sp) 0x50#64) }
    ],
    term := some { inst := .bCond .GE 0x224#64 } }

-- Block 499 (%0=x16, %1=x19, %2=x24, %3=x15, %4=x28, %5=x27, %6=x7, %7=x23, %8=x4, %9=x18, %10=x1, %11=x5, %12=x8, %13=x17, %14=x20, %15=x26, %16=x0, %17=x30, %18=x25, %19=x21, %20=x22, %21=x2, %22=x3)
@[expose] def decompress_ir_499 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %23
      .pure .trunc64to32 [23],  -- %24
      .pure .or32 [1, 0],  -- %25
      .pure (.const64 0x0#64) [],  -- %26
      .pure .or64 [0, 25],  -- %27
      .pure (.const32 0x0#32) [],  -- %28
      .pure .trunc64to32 [26],  -- %29
      .pure .or32 [1, 0],  -- %30
      .pure (.const32 0x0#32) [],  -- %31
      .pure .trunc64to32 [28],  -- %32
      .pure .or32 [1, 0],  -- %33
      .pure (.const32 0x0#32) [],  -- %34
      .pure .trunc64to32 [30],  -- %35
      .pure .or32 [1, 0],  -- %36
      .pure (.allocaAddr 0 20) [],  -- %37
      .pure .trunc64to32 [32],  -- %38
      .store .W32 1 0,  -- effect
      .pure (.const32 0x0#32) [],  -- %39
      .pure .trunc64to32 [33],  -- %40
      .pure .or32 [1, 0],  -- %41
      .pure (.const32 0x0#32) [],  -- %42
      .pure .trunc64to32 [35],  -- %43
      .pure .or32 [1, 0],  -- %44
      .pure (.const64 0x0#64) [],  -- %45
      .pure .or64 [0, 37],  -- %46
      .pure (.const32 0x0#32) [],  -- %47
      .pure .trunc64to32 [38],  -- %48
      .pure .or32 [1, 0],  -- %49
      .pure (.const64 0x0#64) [],  -- %50
      .pure .or64 [0, 40],  -- %51
      .pure (.const64 0x0#64) [],  -- %52
      .pure .or64 [0, 41],  -- %53
      .pure .trunc64to32 [26],  -- %54
      .pure .trunc64to32 [42],  -- %55
      .pure .sub32 [1, 0],  -- %56
      .pure .subFlags32 [2, 1],  -- %57
      .pure (.allocaAddr 0 56) [],  -- %58
      .store .W32 0 28,  -- effect
      .pure .zext32to64 [25],  -- %59
      .pure .zext32to64 [10],  -- %60
      .pure .zext32to64 [24],  -- %61
      .pure .zext32to64 [20],  -- %62
      .pure .zext32to64 [18],  -- %63
      .pure .zext32to64 [38],  -- %64
      .pure .zext32to64 [39],  -- %65
      .pure .zext32to64 [29],  -- %66
      .pure .zext32to64 [17],  -- %67
      .pure .zext32to64 [34],  -- %68
      .pure .zext32to64 [24],  -- %69
      .pure .zext32to64 [28]  -- %70
    ],
    term := .condBr (.flags .GE 13) 517 [57, 58, 11, 19, 10, 24, 9, 8, 17, 7, 6, 53, 52, 54, 55, 51, 49, 50, 48] 500 [56, 55, 43, 54, 57, 5, 51, 52, 4, 3, 17, 2, 24, 1, 0, 19, 58, 50, 49, 48] }

theorem decompress_blk499_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_499 decompress_blk_499 = true := by
  decide +kernel

theorem decompress_blk499_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 499 decompress_blk_499 == some decompress_ir_499) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_500 : List (BitVec 8) :=
  [0xe5#8, 0x03#8, 0x14#8, 0x2a#8, 0xeb#8, 0x03#8, 0x1a#8, 0x2a#8, 0xfe#8, 0x03#8, 0x1f#8, 0x2a#8, 0xb0#8, 0x83#8, 0x1c#8, 0xf8#8]

@[expose] def decompress_blk_500 : FnMachBlock :=
  { startOff := 12880,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 5#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.xzr) (.gpr 26#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 30#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .str .X64 (.gpr 16#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffc8#64) }
    ],
    term := none }

-- Block 500 (%0=x20, %1=x26, %2=x16, %3=x0, %4=x17, %5=x12, %6=x21, %7=x25, %8=x14, %9=x15, %10=x1, %11=x24, %12=x23, %13=x7, %14=x27, %15=x6, %16=x8, %17=x22, %18=x2, %19=x3)
@[expose] def decompress_ir_500 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %20
      .pure .trunc64to32 [20],  -- %21
      .pure .or32 [1, 0],  -- %22
      .pure (.const32 0x0#32) [],  -- %23
      .pure .trunc64to32 [22],  -- %24
      .pure .or32 [1, 0],  -- %25
      .pure (.const32 0x0#32) [],  -- %26
      .pure (.const32 0x0#32) [],  -- %27
      .pure .or32 [1, 0],  -- %28
      .pure (.allocaAddr 0 136) [],  -- %29
      .pure (.const64 0xffffffffffffffc8#64) [],  -- %30
      .pure .add64 [1, 0],  -- %31
      .store .X64 0 29,  -- effect
      .pure .zext32to64 [6],  -- %32
      .pure .zext32to64 [4],  -- %33
      .pure .zext32to64 [11]  -- %34
    ],
    term := .jump 501 [31, 2, 1, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 0, 17, 16, 15] }

theorem decompress_blk500_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_500 decompress_blk_500 = true := by
  decide +kernel

theorem decompress_blk500_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 500 decompress_blk_500 == some decompress_ir_500) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_501 : List (BitVec 8) :=
  [0x09#8, 0x24#8, 0x40#8, 0xb9#8, 0xb4#8, 0x03#8, 0x5f#8, 0xb8#8, 0x0a#8, 0x04#8, 0x80#8, 0x52#8]

@[expose] def decompress_blk_501 : FnMachBlock :=
  { startOff := 12896,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.Offset (.gpr 0#5) 0x24#64) },
      { inst := .ldr .W32 .W32 false (.gpr 20#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff0#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 10#5) 0x20#16 0 }
    ],
    term := none }

-- Block 501 (%0=x0, %1=x11, %2=x30, %3=x17, %4=x12, %5=x21, %6=x25, %7=x14, %8=x15, %9=x1, %10=x24, %11=x23, %12=x7, %13=x27, %14=x6, %15=x8, %16=x5, %17=x22, %18=x2, %19=x3)
@[expose] def decompress_ir_501 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x24#64) [],  -- %20
      .pure .add64 [20, 0],  -- %21
      .load .W32 false false 0,  -- %22
      .pure (.allocaAddr 0 136) [],  -- %23
      .pure (.const64 0xfffffffffffffff0#64) [],  -- %24
      .pure .add64 [1, 0],  -- %25
      .load .W32 false false 0,  -- %26
      .pure (.const32 0x20#32) [],  -- %27
      .pure .zext32to64 [5],  -- %28
      .pure .zext32to64 [1],  -- %29
      .pure .zext32to64 [3]  -- %30
    ],
    term := .jump 502 [2, 30, 1, 29, 28, 27, 26, 25, 24, 23, 22, 21, 0, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11] }

theorem decompress_blk501_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_501 decompress_blk_501 = true := by
  decide +kernel

theorem decompress_blk501_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 501 decompress_blk_501 == some decompress_ir_501) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_502 : List (BitVec 8) :=
  [0xa4#8, 0x43#8, 0x5f#8, 0xb8#8, 0x3f#8, 0x05#8, 0x00#8, 0x71#8, 0x0a#8, 0x08#8, 0x00#8, 0xb9#8, 0xa4#8, 0x43#8, 0x1f#8, 0xb8#8, 0x8b#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_502 : FnMachBlock :=
  { startOff := 12908,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 4#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff4#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 9#5) 1#12 false },
      { inst := .str .W32 (.gpr 10#5) (.Offset (.gpr 0#5) 0x8#64) },
      { inst := .str .W32 (.gpr 4#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff4#64) }
    ],
    term := some { inst := .bCond .LT 0x10#64 } }

-- Block 502 (%0=x9, %1=x0, %2=x10, %3=x11, %4=x30, %5=x17, %6=x12, %7=x21, %8=x25, %9=x14, %10=x15, %11=x1, %12=x20, %13=x24, %14=x23, %15=x7, %16=x27, %17=x6, %18=x8, %19=x5, %20=x22, %21=x2, %22=x3)
@[expose] def decompress_ir_502 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 136) [],  -- %23
      .pure (.const64 0xfffffffffffffff4#64) [],  -- %24
      .pure .add64 [1, 0],  -- %25
      .load .W32 false false 0,  -- %26
      .pure .trunc64to32 [26],  -- %27
      .pure (.const32 0x1#32) [],  -- %28
      .pure .sub32 [1, 0],  -- %29
      .pure .subFlags32 [2, 1],  -- %30
      .pure (.const64 0x8#64) [],  -- %31
      .pure .add64 [30, 0],  -- %32
      .pure .trunc64to32 [30],  -- %33
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 136) [],  -- %34
      .pure (.const64 0xfffffffffffffff4#64) [],  -- %35
      .pure .add64 [1, 0],  -- %36
      .store .W32 0 10  -- effect
    ],
    term := .condBr (.flags .LT 6) 504 [33, 35, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 36, 16, 15, 14, 34] 503 [35, 33, 36, 32, 23, 25, 22, 21, 20, 19, 26, 30, 17, 27, 34, 18, 31, 29, 28, 16, 15, 14, 24] }

theorem decompress_blk502_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_502 decompress_blk_502 = true := by
  decide +kernel

theorem decompress_blk502_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 502 decompress_blk_502 == some decompress_ir_502) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_503 : List (BitVec 8) :=
  [0x0d#8, 0x20#8, 0x40#8, 0xb9#8, 0xfa#8, 0x03#8, 0x0b#8, 0x2a#8, 0x2a#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_503 : FnMachBlock :=
  { startOff := 12928,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 13#5) (.Offset (.gpr 0#5) 0x20#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 26#5) (.xzr) (.gpr 11#5) .LSL 0 }
    ],
    term := some { inst := .b 0xa8#64 } }

-- Block 503 (%0=x0, %1=x11, %2=x9, %3=x30, %4=x24, %5=x1, %6=x23, %7=x7, %8=x27, %9=x6, %10=x15, %11=x12, %12=x5, %13=x14, %14=x10, %15=x8, %16=x17, %17=x21, %18=x25, %19=x22, %20=x2, %21=x3, %22=x20)
@[expose] def decompress_ir_503 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x20#64) [],  -- %23
      .pure .add64 [23, 0],  -- %24
      .load .W32 false false 0,  -- %25
      .pure (.const32 0x0#32) [],  -- %26
      .pure .trunc64to32 [25],  -- %27
      .pure .or32 [1, 0],  -- %28
      .pure .zext32to64 [3],  -- %29
      .pure .zext32to64 [1]  -- %30
    ],
    term := .jump 510 [28, 1, 30, 27, 0, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8] }

theorem decompress_blk503_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_503 decompress_blk_503 = true := by
  decide +kernel

theorem decompress_blk503_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 503 decompress_blk_503 == some decompress_ir_503) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_504 : List (BitVec 8) :=
  [0xfa#8, 0x03#8, 0x0b#8, 0x2a#8, 0x0b#8, 0x00#8, 0x40#8, 0xf9#8, 0xf2#8, 0x03#8, 0x1e#8, 0x2a#8, 0xfe#8, 0x03#8, 0x11#8, 0x2a#8, 0xf1#8, 0x03#8, 0x0c#8, 0x2a#8, 0xfc#8, 0x03#8, 0x15#8, 0x2a#8, 0x6c#8, 0x09#8, 0x40#8, 0xb9#8, 0xb5#8, 0x03#8, 0x5e#8, 0xf8#8, 0xf0#8, 0x03#8, 0x19#8, 0xaa#8, 0xf3#8, 0x03#8, 0x0e#8, 0x2a#8, 0xf9#8, 0x03#8, 0x0f#8, 0x2a#8, 0x8c#8, 0x05#8, 0x00#8, 0x51#8, 0x05#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_504 : FnMachBlock :=
  { startOff := 12940,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 26#5) (.xzr) (.gpr 11#5) .LSL 0 },
      { inst := .ldr .W64 .X64 false (.gpr 11#5) (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 18#5) (.xzr) (.gpr 30#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 30#5) (.xzr) (.gpr 17#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 17#5) (.xzr) (.gpr 12#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 28#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 12#5) (.Offset (.gpr 11#5) 0x8#64) },
      { inst := .ldr .W64 .X64 false (.gpr 21#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffe0#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 16#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 19#5) (.xzr) (.gpr 14#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 25#5) (.xzr) (.gpr 15#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUB (.gpr 12#5) (.gpr 12#5) 1#12 false }
    ],
    term := some { inst := .b 0x14#64 } }

-- Block 504 (%0=x11, %1=x0, %2=x30, %3=x17, %4=x12, %5=x21, %6=x25, %7=x14, %8=x15, %9=x1, %10=x20, %11=x24, %12=x23, %13=x7, %14=x27, %15=x6, %16=x8, %17=x5, %18=x9, %19=x22, %20=x2, %21=x3, %22=x10)
@[expose] def decompress_ir_504 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %23
      .pure .trunc64to32 [23],  -- %24
      .pure .or32 [1, 0],  -- %25
      .load .X64 false true 24,  -- %26
      .pure (.const32 0x0#32) [],  -- %27
      .pure .trunc64to32 [25],  -- %28
      .pure .or32 [1, 0],  -- %29
      .pure (.const32 0x0#32) [],  -- %30
      .pure .trunc64to32 [27],  -- %31
      .pure .or32 [1, 0],  -- %32
      .pure (.const32 0x0#32) [],  -- %33
      .pure .trunc64to32 [29],  -- %34
      .pure .or32 [1, 0],  -- %35
      .pure (.const32 0x0#32) [],  -- %36
      .pure .trunc64to32 [31],  -- %37
      .pure .or32 [1, 0],  -- %38
      .pure (.const64 0x8#64) [],  -- %39
      .pure .add64 [13, 0],  -- %40
      .load .W32 false false 0,  -- %41
      .pure (.allocaAddr 0 136) [],  -- %42
      .pure (.const64 0xffffffffffffffe0#64) [],  -- %43
      .pure .add64 [1, 0],  -- %44
      .load .X64 false true 0,  -- %45
      .pure (.const64 0x0#64) [],  -- %46
      .pure .or64 [0, 40],  -- %47
      .pure (.const32 0x0#32) [],  -- %48
      .pure .trunc64to32 [41],  -- %49
      .pure .or32 [1, 0],  -- %50
      .pure (.const32 0x0#32) [],  -- %51
      .pure .trunc64to32 [43],  -- %52
      .pure .or32 [1, 0],  -- %53
      .pure (.const32 0x1#32) [],  -- %54
      .pure .sub32 [13, 0],  -- %55
      .pure .zext32to64 [0],  -- %56
      .pure .zext32to64 [6],  -- %57
      .pure .zext32to64 [22],  -- %58
      .pure .zext32to64 [5],  -- %59
      .pure .zext32to64 [21],  -- %60
      .pure .zext32to64 [35],  -- %61
      .pure .zext32to64 [29],  -- %62
      .pure .zext32to64 [33]  -- %63
    ],
    term := .jump 506 [7, 54, 6, 53, 18, 5, 52, 4, 3, 2, 51, 50, 49, 48, 16, 47, 1, 0, 46, 37, 62, 45, 44, 43, 42, 41] }

theorem decompress_blk504_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_504 decompress_blk_504 = true := by
  decide +kernel

theorem decompress_blk504_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 504 decompress_blk_504 == some decompress_ir_504) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_505 : List (BitVec 8) :=
  [0x2e#8, 0x21#8, 0x00#8, 0x51#8, 0x8c#8, 0x05#8, 0x00#8, 0x51#8, 0xdf#8, 0x21#8, 0x00#8, 0x31#8, 0x4c#8, 0x02#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_505 : FnMachBlock :=
  { startOff := 12992,
    insts := [
      { inst := .addSubImm .W32 .SUB (.gpr 14#5) (.gpr 9#5) 8#12 false },
      { inst := .addSubImm .W32 .SUB (.gpr 12#5) (.gpr 12#5) 1#12 false },
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 14#5) 8#12 false }
    ],
    term := some { inst := .bCond .GT 0x48#64 } }

-- Block 505 (%0=x9, %1=x12, %2=x17, %3=x25, %4=x19, %5=x16, %6=x30, %7=x18, %8=x28, %9=x13, %10=x0, %11=x1, %12=x20, %13=x21, %14=x24, %15=x26, %16=x23, %17=x7, %18=x27, %19=x6, %20=x8, %21=x5, %22=x11, %23=x22, %24=x2, %25=x3, %26=x10)
@[expose] def decompress_ir_505 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [26],  -- %27
      .pure (.const32 0x8#32) [],  -- %28
      .pure .sub32 [1, 0],  -- %29
      .pure .trunc64to32 [28],  -- %30
      .pure (.const32 0x1#32) [],  -- %31
      .pure .sub32 [1, 0],  -- %32
      .pure (.const32 0x8#32) [],  -- %33
      .pure .add32 [4, 0],  -- %34
      .pure .addFlags32 [5, 1],  -- %35
      .pure .zext32to64 [3]  -- %36
    ],
    term := .condBr (.flags .GT 1) 509 [34, 33, 32, 31, 30, 29, 28, 36, 27, 26, 21, 22, 25, 20, 19, 18, 17, 15, 10, 16, 13, 12, 11, 24] 506 [0, 25, 32, 24, 23, 34, 22, 33, 28, 21, 20, 19, 18, 17, 31, 16, 30, 29, 15, 14, 26, 36, 13, 12, 11, 10] }

theorem decompress_blk505_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_505 decompress_blk_505 = true := by
  decide +kernel

theorem decompress_blk505_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 505 decompress_blk_505 == some decompress_ir_505) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_506 : List (BitVec 8) :=
  [0x9f#8, 0x05#8, 0x00#8, 0x31#8, 0x60#8, 0x06#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_506 : FnMachBlock :=
  { startOff := 13008,
    insts := [
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 12#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0xcc#64 } }

-- Block 506 (%0=x12, %1=x1, %2=x19, %3=x20, %4=x21, %5=x17, %6=x24, %7=x25, %8=x28, %9=x26, %10=x23, %11=x7, %12=x27, %13=x6, %14=x16, %15=x8, %16=x30, %17=x18, %18=x5, %19=x11, %20=x0, %21=x9, %22=x22, %23=x2, %24=x3, %25=x10)
@[expose] def decompress_ir_506 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [25],  -- %26
      .pure (.const32 0x1#32) [],  -- %27
      .pure .add32 [1, 0],  -- %28
      .pure .addFlags32 [2, 1]  -- %29
    ],
    term := .condBr (.flags .EQ 0) 513 [28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 7, 6, 5] 507 [10, 9, 8, 29, 24, 22, 27, 15, 13, 12, 21, 28, 26, 25, 23, 20, 19, 18, 17, 16, 14, 11, 7, 6, 5, 4] }

theorem decompress_blk506_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_506 decompress_blk_506 = true := by
  decide +kernel

theorem decompress_blk506_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 506 decompress_blk_506 == some decompress_ir_506) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_507 : List (BitVec 8) :=
  [0x6e#8, 0x01#8, 0x40#8, 0xf9#8, 0x0d#8, 0x20#8, 0x40#8, 0xb9#8, 0x29#8, 0x21#8, 0x00#8, 0x11#8, 0xcf#8, 0x15#8, 0x40#8, 0x38#8, 0x6e#8, 0x01#8, 0x00#8, 0xf9#8, 0x6e#8, 0x0d#8, 0x40#8, 0xb9#8, 0xed#8, 0x21#8, 0x0d#8, 0x2a#8, 0xce#8, 0x05#8, 0x00#8, 0x31#8, 0x0d#8, 0x24#8, 0x04#8, 0x29#8, 0x6c#8, 0x39#8, 0x01#8, 0x29#8, 0x03#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_507 : FnMachBlock :=
  { startOff := 13016,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 14#5) (.Offset (.gpr 11#5) 0x0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 13#5) (.Offset (.gpr 0#5) 0x20#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 9#5) (.gpr 9#5) 8#12 false },
      { inst := .ldr .W32 .B8 false (.gpr 15#5) (.PostIndex (.gpr 14#5) 0x1#64) },
      { inst := .str .X64 (.gpr 14#5) (.Offset (.gpr 11#5) 0x0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 14#5) (.Offset (.gpr 11#5) 0xc#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 13#5) (.gpr 15#5) (.gpr 13#5) .LSL 8 },
      { inst := .addSubImm .W32 .ADDS (.gpr 14#5) (.gpr 14#5) 1#12 false },
      { inst := .stp .W32 (.gpr 13#5) (.gpr 9#5) (.Offset (.gpr 0#5) 0x20#64) },
      { inst := .stp .W32 (.gpr 12#5) (.gpr 14#5) (.Offset (.gpr 11#5) 0x8#64) }
    ],
    term := some { inst := .bCond .CC 0xffffffffffffffc0#64 } }

-- Block 507 (%0=x11, %1=x0, %2=x9, %3=x12, %4=x17, %5=x25, %6=x19, %7=x16, %8=x30, %9=x18, %10=x28, %11=x1, %12=x20, %13=x21, %14=x24, %15=x26, %16=x23, %17=x7, %18=x27, %19=x6, %20=x8, %21=x5, %22=x22, %23=x2, %24=x3, %25=x10)
@[expose] def decompress_ir_507 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .X64 false true 25,  -- %26
      .pure (.const64 0x20#64) [],  -- %27
      .pure .add64 [26, 0],  -- %28
      .load .W32 false false 0,  -- %29
      .pure .trunc64to32 [27],  -- %30
      .pure (.const32 0x8#32) [],  -- %31
      .pure .add32 [1, 0],  -- %32
      .pure (.const64 0x1#64) [],  -- %33
      .pure .add64 [7, 0],  -- %34
      .load .B8 false false 8,  -- %35
      .store .X64 35 1,  -- effect
      .pure (.const64 0xc#64) [],  -- %36
      .pure .add64 [36, 0],  -- %37
      .load .W32 false false 0,  -- %38
      .pure (.shl32Imm 8) [9],  -- %39
      .pure .or32 [4, 0],  -- %40
      .pure (.const32 0x1#32) [],  -- %41
      .pure .add32 [3, 0],  -- %42
      .pure .addFlags32 [4, 1],  -- %43
      .pure .zext32to64 [3],  -- %44
      .pure .zext32to64 [12],  -- %45
      .pure (.shl64Imm 32) [0],  -- %46
      .pure .or64 [2, 0],  -- %47
      .pure (.const64 0x20#64) [],  -- %48
      .pure .add64 [47, 0],  -- %49
      .store .X64 0 2,  -- effect
      .pure .trunc64to32 [46],  -- %50
      .pure .zext32to64 [0],  -- %51
      .pure .zext32to64 [9],  -- %52
      .pure (.shl64Imm 32) [0],  -- %53
      .pure .or64 [2, 0],  -- %54
      .pure (.const64 0x8#64) [],  -- %55
      .pure .add64 [55, 0],  -- %56
      .store .X64 0 2,  -- effect
      .pure .zext32to64 [24],  -- %57
      .pure .zext32to64 [17],  -- %58
      .pure .zext32to64 [26],  -- %59
      .pure .zext32to64 [19]  -- %60
    ],
    term := .condBr (.flags .CC 17) 505 [3, 57, 56, 55, 54, 53, 52, 51, 50, 2, 59, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 60, 38, 37, 36, 35] 508 [60, 1, 57, 56, 55, 54, 53, 52, 51, 50, 0, 59, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35] }

theorem decompress_blk507_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_507 decompress_blk_507 = true := by
  decide +kernel

theorem decompress_blk507_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 507 decompress_blk_507 == some decompress_ir_507) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_508 : List (BitVec 8) :=
  [0x6e#8, 0x11#8, 0x40#8, 0xb9#8, 0xce#8, 0x05#8, 0x00#8, 0x11#8, 0x6e#8, 0x11#8, 0x00#8, 0xb9#8, 0xec#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_508 : FnMachBlock :=
  { startOff := 13060,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 14#5) (.Offset (.gpr 11#5) 0x10#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 14#5) (.gpr 14#5) 1#12 false },
      { inst := .str .W32 (.gpr 14#5) (.Offset (.gpr 11#5) 0x10#64) }
    ],
    term := some { inst := .b 0xffffffffffffffb0#64 } }

-- Block 508 (%0=x11, %1=x9, %2=x12, %3=x17, %4=x25, %5=x19, %6=x16, %7=x30, %8=x18, %9=x28, %10=x13, %11=x0, %12=x1, %13=x20, %14=x21, %15=x24, %16=x26, %17=x23, %18=x7, %19=x27, %20=x6, %21=x8, %22=x5, %23=x22, %24=x2, %25=x3, %26=x10)
@[expose] def decompress_ir_508 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x10#64) [],  -- %27
      .pure .add64 [27, 0],  -- %28
      .load .W32 false false 0,  -- %29
      .pure (.const32 0x1#32) [],  -- %30
      .pure .add32 [1, 0],  -- %31
      .pure (.const64 0x10#64) [],  -- %32
      .pure .add64 [32, 0],  -- %33
      .store .W32 0 2  -- effect
    ],
    term := .jump 505 [32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 33, 10, 9, 8, 7] }

theorem decompress_blk508_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_508 decompress_blk_508 = true := by
  decide +kernel

theorem decompress_blk508_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 508 decompress_blk_508 == some decompress_ir_508) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_509 : List (BitVec 8) :=
  [0xec#8, 0x03#8, 0x11#8, 0x2a#8, 0xef#8, 0x03#8, 0x19#8, 0x2a#8, 0xee#8, 0x03#8, 0x13#8, 0x2a#8, 0xf9#8, 0x03#8, 0x10#8, 0xaa#8, 0xf1#8, 0x03#8, 0x1e#8, 0x2a#8, 0xfe#8, 0x03#8, 0x12#8, 0x2a#8, 0xf5#8, 0x03#8, 0x1c#8, 0x2a#8]

@[expose] def decompress_blk_509 : FnMachBlock :=
  { startOff := 13076,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 12#5) (.xzr) (.gpr 17#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 15#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 14#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 25#5) (.xzr) (.gpr 16#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 17#5) (.xzr) (.gpr 30#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 30#5) (.xzr) (.gpr 18#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 21#5) (.xzr) (.gpr 28#5) .LSL 0 }
    ],
    term := none }

-- Block 509 (%0=x17, %1=x25, %2=x19, %3=x16, %4=x30, %5=x18, %6=x28, %7=x9, %8=x13, %9=x0, %10=x26, %11=x24, %12=x1, %13=x23, %14=x7, %15=x27, %16=x6, %17=x5, %18=x10, %19=x8, %20=x22, %21=x2, %22=x3, %23=x20)
@[expose] def decompress_ir_509 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %24
      .pure .trunc64to32 [24],  -- %25
      .pure .or32 [1, 0],  -- %26
      .pure (.const32 0x0#32) [],  -- %27
      .pure .trunc64to32 [26],  -- %28
      .pure .or32 [1, 0],  -- %29
      .pure (.const32 0x0#32) [],  -- %30
      .pure .trunc64to32 [28],  -- %31
      .pure .or32 [1, 0],  -- %32
      .pure (.const64 0x0#64) [],  -- %33
      .pure .or64 [0, 30],  -- %34
      .pure (.const32 0x0#32) [],  -- %35
      .pure .trunc64to32 [31],  -- %36
      .pure .or32 [1, 0],  -- %37
      .pure (.const32 0x0#32) [],  -- %38
      .pure .trunc64to32 [33],  -- %39
      .pure .or32 [1, 0],  -- %40
      .pure (.const32 0x0#32) [],  -- %41
      .pure .trunc64to32 [35],  -- %42
      .pure .or32 [1, 0],  -- %43
      .pure .zext32to64 [3],  -- %44
      .pure .zext32to64 [15],  -- %45
      .pure .zext32to64 [19],  -- %46
      .pure .zext32to64 [14],  -- %47
      .pure .zext32to64 [10],  -- %48
      .pure .zext32to64 [5]  -- %49
    ],
    term := .jump 510 [42, 41, 40, 5, 39, 38, 37, 36, 35, 34, 33, 4, 3, 32, 2, 31, 30, 1, 0, 15, 29, 28, 27, 26] }

theorem decompress_blk509_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_509 decompress_blk_509 = true := by
  decide +kernel

theorem decompress_blk509_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 509 decompress_blk_509 == some decompress_ir_509) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_510 : List (BitVec 8) :=
  [0x29#8, 0x05#8, 0x00#8, 0x51#8, 0xab#8, 0x25#8, 0xc9#8, 0x1a#8, 0x09#8, 0x24#8, 0x00#8, 0xb9#8, 0xab#8, 0x06#8, 0x00#8, 0x36#8]

@[expose] def decompress_blk_510 : FnMachBlock :=
  { startOff := 13104,
    insts := [
      { inst := .addSubImm .W32 .SUB (.gpr 9#5) (.gpr 9#5) 1#12 false },
      { inst := .dataProc2 .W32 .LSRV (.gpr 11#5) (.gpr 13#5) (.gpr 9#5) },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 0#5) 0x24#64) }
    ],
    term := some { inst := .tbz .W32 false (.gpr 11#5) 0 0xd4#64 } }

-- Block 510 (%0=x9, %1=x13, %2=x0, %3=x30, %4=x26, %5=x24, %6=x1, %7=x23, %8=x7, %9=x27, %10=x6, %11=x15, %12=x12, %13=x5, %14=x14, %15=x10, %16=x8, %17=x17, %18=x21, %19=x25, %20=x22, %21=x2, %22=x3, %23=x20)
@[expose] def decompress_ir_510 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [23],  -- %24
      .pure (.const32 0x1#32) [],  -- %25
      .pure .sub32 [1, 0],  -- %26
      .pure .trunc64to32 [25],  -- %27
      .pure .lsr32 [0, 1],  -- %28
      .pure (.const64 0x24#64) [],  -- %29
      .pure .add64 [27, 0],  -- %30
      .store .W32 0 4,  -- effect
      .pure .zext32to64 [2],  -- %31
      .pure .zext32to64 [5]  -- %32
    ],
    term := .condBr (.bitZero64 1 0) 514 [26, 25, 24, 23, 22, 21, 20, 19, 18, 27, 30, 29, 16, 15, 28, 13, 14, 12, 11, 10] 511 [29, 28, 27, 0, 30, 17, 16, 26, 22, 25, 24, 23, 18, 21, 20, 19, 15, 14, 13, 12, 11, 10, 9] }

theorem decompress_blk510_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_510 decompress_blk_510 = true := by
  decide +kernel

theorem decompress_blk510_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 510 decompress_blk_510 == some decompress_ir_510) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_511 : List (BitVec 8) :=
  [0xde#8, 0x07#8, 0x00#8, 0x11#8, 0xeb#8, 0x03#8, 0x1a#8, 0x2a#8, 0xdf#8, 0x03#8, 0x18#8, 0x6b#8, 0x0b#8, 0xf9#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_511 : FnMachBlock :=
  { startOff := 13120,
    insts := [
      { inst := .addSubImm .W32 .ADD (.gpr 30#5) (.gpr 30#5) 1#12 false },
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.xzr) (.gpr 26#5) .LSL 0 },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 30#5) (.gpr 24#5) .LSL 0 }
    ],
    term := some { inst := .bCond .LT 0xffffffffffffff20#64 } }

-- Block 511 (%0=x30, %1=x26, %2=x24, %3=x9, %4=x0, %5=x10, %6=x8, %7=x1, %8=x6, %9=x23, %10=x7, %11=x27, %12=x14, %13=x15, %14=x12, %15=x5, %16=x17, %17=x21, %18=x25, %19=x22, %20=x2, %21=x3, %22=x20)
@[expose] def decompress_ir_511 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [22],  -- %23
      .pure (.const32 0x1#32) [],  -- %24
      .pure .add32 [1, 0],  -- %25
      .pure (.const32 0x0#32) [],  -- %26
      .pure .trunc64to32 [25],  -- %27
      .pure .or32 [1, 0],  -- %28
      .pure .trunc64to32 [26],  -- %29
      .pure .sub32 [4, 0],  -- %30
      .pure .subFlags32 [5, 1],  -- %31
      .pure .zext32to64 [3],  -- %32
      .pure .zext32to64 [7],  -- %33
      .pure .zext32to64 [8],  -- %34
      .pure .zext32to64 [6]  -- %35
    ],
    term := .condBr (.flags .LT 4) 502 [32, 31, 30, 3, 2, 19, 21, 18, 17, 23, 22, 28, 13, 33, 26, 25, 24, 27, 29, 20, 16, 15, 14] 512 [29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 33, 16, 1, 0, 15, 14, 18, 19, 17] }

theorem decompress_blk511_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_511 decompress_blk_511 = true := by
  decide +kernel

theorem decompress_blk511_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 511 decompress_blk_511 == some decompress_ir_511) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_512 : List (BitVec 8) :=
  [0xf3#8, 0x03#8, 0x08#8, 0xaa#8, 0xe9#8, 0x03#8, 0x01#8, 0xaa#8, 0xe1#8, 0x03#8, 0x06#8, 0xaa#8, 0xe8#8, 0x53#8, 0x40#8, 0xb9#8, 0xa6#8, 0x83#8, 0x5c#8, 0xf8#8, 0xe4#8, 0x03#8, 0x17#8, 0xaa#8, 0xf7#8, 0x03#8, 0x07#8, 0x2a#8, 0xfa#8, 0x03#8, 0x1b#8, 0x2a#8, 0xfb#8, 0x2f#8, 0x40#8, 0xb9#8, 0xfc#8, 0x03#8, 0x0e#8, 0x2a#8, 0xae#8, 0x03#8, 0x5e#8, 0xf8#8, 0xa7#8, 0x03#8, 0x5f#8, 0xb8#8, 0x60#8, 0x00#8, 0x80#8, 0x12#8, 0xf2#8, 0x03#8, 0x0f#8, 0x2a#8, 0xf0#8, 0x03#8, 0x0c#8, 0x2a#8, 0xf4#8, 0x03#8, 0x05#8, 0x2a#8, 0xe5#8, 0x03#8, 0x09#8, 0xaa#8, 0xef#8, 0x03#8, 0x18#8, 0x2a#8, 0xf8#8, 0x03#8, 0x08#8, 0x2a#8, 0xc6#8, 0xfe#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_512 : FnMachBlock :=
  { startOff := 13136,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 19#5) (.xzr) (.gpr 8#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 9#5) (.xzr) (.gpr 1#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 6#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.sp) 0x50#64) },
      { inst := .ldr .W64 .X64 false (.gpr 6#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffc8#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 4#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 23#5) (.xzr) (.gpr 7#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 26#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 27#5) (.Offset (.sp) 0x2c#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 28#5) (.xzr) (.gpr 14#5) .LSL 0 },
      { inst := .ldr .W64 .X64 false (.gpr 14#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffe0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 7#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff0#64) },
      { inst := .moveWide .W32 .MOVN (.gpr 0#5) 0x3#16 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 18#5) (.xzr) (.gpr 15#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 16#5) (.xzr) (.gpr 12#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 20#5) (.xzr) (.gpr 5#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 5#5) (.xzr) (.gpr 9#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 15#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 24#5) (.xzr) (.gpr 8#5) .LSL 0 }
    ],
    term := some { inst := .b 0xfffffffffffffb18#64 } }

-- Block 512 (%0=x8, %1=x1, %2=x6, %3=x23, %4=x7, %5=x27, %6=x14, %7=x15, %8=x12, %9=x5, %10=x24, %11=x22, %12=x30, %13=x11, %14=x2, %15=x3, %16=x21, %17=x17, %18=x25)
@[expose] def decompress_ir_512 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %19
      .pure .or64 [0, 19],  -- %20
      .pure (.const64 0x0#64) [],  -- %21
      .pure .or64 [0, 20],  -- %22
      .pure (.const64 0x0#64) [],  -- %23
      .pure .or64 [0, 21],  -- %24
      .pure (.allocaAddr 0 56) [],  -- %25
      .load .W32 false false 0,  -- %26
      .pure (.allocaAddr 0 136) [],  -- %27
      .pure (.const64 0xffffffffffffffc8#64) [],  -- %28
      .pure .add64 [1, 0],  -- %29
      .load .X64 false true 0,  -- %30
      .pure (.const64 0x0#64) [],  -- %31
      .pure .or64 [0, 28],  -- %32
      .pure (.const32 0x0#32) [],  -- %33
      .pure .trunc64to32 [29],  -- %34
      .pure .or32 [1, 0],  -- %35
      .pure (.const32 0x0#32) [],  -- %36
      .pure .trunc64to32 [31],  -- %37
      .pure .or32 [1, 0],  -- %38
      .pure (.allocaAddr 0 20) [],  -- %39
      .load .W32 false false 0,  -- %40
      .pure (.const32 0x0#32) [],  -- %41
      .pure .trunc64to32 [35],  -- %42
      .pure .or32 [1, 0],  -- %43
      .pure (.allocaAddr 0 136) [],  -- %44
      .pure (.const64 0xffffffffffffffe0#64) [],  -- %45
      .pure .add64 [1, 0],  -- %46
      .load .X64 false true 0,  -- %47
      .pure (.allocaAddr 0 136) [],  -- %48
      .pure (.const64 0xfffffffffffffff0#64) [],  -- %49
      .pure .add64 [1, 0],  -- %50
      .load .W32 false false 0,  -- %51
      .pure (.const32 0xfffffffc#32) [],  -- %52
      .pure (.const32 0x0#32) [],  -- %53
      .pure .trunc64to32 [46],  -- %54
      .pure .or32 [1, 0],  -- %55
      .pure (.const32 0x0#32) [],  -- %56
      .pure .trunc64to32 [48],  -- %57
      .pure .or32 [1, 0],  -- %58
      .pure (.const32 0x0#32) [],  -- %59
      .pure .trunc64to32 [50],  -- %60
      .pure .or32 [1, 0],  -- %61
      .pure (.const64 0x0#64) [],  -- %62
      .pure .or64 [0, 40],  -- %63
      .pure (.const32 0x0#32) [],  -- %64
      .pure .trunc64to32 [54],  -- %65
      .pure .or32 [1, 0],  -- %66
      .pure (.const32 0x0#32) [],  -- %67
      .pure .or32 [0, 41],  -- %68
      .pure .zext32to64 [7],  -- %69
      .pure .zext32to64 [3],  -- %70
      .pure .zext32to64 [15],  -- %71
      .pure .zext32to64 [28],  -- %72
      .pure .zext32to64 [37],  -- %73
      .pure .zext32to64 [22],  -- %74
      .pure .zext32to64 [16],  -- %75
      .pure .zext32to64 [35],  -- %76
      .pure .zext32to64 [8],  -- %77
      .pure .zext32to64 [39],  -- %78
      .pure .zext32to64 [26]  -- %79
    ],
    term := .jump 475 [68, 49, 67, 10, 66, 9, 59, 8, 65, 64, 63, 7, 16, 62, 6, 5, 4, 3, 2, 1, 32, 47, 61, 55, 0] }

theorem decompress_blk512_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_512 decompress_blk_512 = true := by
  decide +kernel

theorem decompress_blk512_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 512 decompress_blk_512 == some decompress_ir_512) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_513 : List (BitVec 8) :=
  [0xec#8, 0x03#8, 0x01#8, 0xaa#8, 0xeb#8, 0x03#8, 0x13#8, 0x2a#8, 0xe1#8, 0x03#8, 0x14#8, 0x2a#8, 0xee#8, 0x03#8, 0x15#8, 0xaa#8, 0xe9#8, 0x03#8, 0x11#8, 0x2a#8, 0xef#8, 0x03#8, 0x18#8, 0x2a#8, 0xea#8, 0x03#8, 0x19#8, 0x2a#8, 0xf8#8, 0x53#8, 0x40#8, 0xb9#8, 0xf5#8, 0x03#8, 0x1c#8, 0x2a#8, 0xfc#8, 0x03#8, 0x0b#8, 0x2a#8, 0xeb#8, 0x03#8, 0x1a#8, 0x2a#8, 0xe4#8, 0x03#8, 0x17#8, 0xaa#8, 0xf7#8, 0x03#8, 0x07#8, 0x2a#8, 0xe7#8, 0x03#8, 0x01#8, 0x2a#8, 0xfa#8, 0x03#8, 0x1b#8, 0x2a#8, 0xe1#8, 0x03#8, 0x06#8, 0xaa#8, 0xa6#8, 0x83#8, 0x5c#8, 0xf8#8, 0xfb#8, 0x2f#8, 0x40#8, 0xb9#8, 0xe0#8, 0x03#8, 0x1f#8, 0x2a#8, 0xf9#8, 0x03#8, 0x10#8, 0xaa#8, 0xf3#8, 0x03#8, 0x08#8, 0xaa#8, 0xf1#8, 0x03#8, 0x1e#8, 0x2a#8, 0xfe#8, 0x03#8, 0x12#8, 0x2a#8, 0xf2#8, 0x03#8, 0x0a#8, 0x2a#8, 0xf0#8, 0x03#8, 0x09#8, 0x2a#8, 0xf4#8, 0x03#8, 0x05#8, 0x2a#8, 0xe5#8, 0x03#8, 0x0c#8, 0xaa#8, 0xaa#8, 0xfe#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_513 : FnMachBlock :=
  { startOff := 13216,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 12#5) (.xzr) (.gpr 1#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 1#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 14#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 9#5) (.xzr) (.gpr 17#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 15#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 10#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 24#5) (.Offset (.sp) 0x50#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 21#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 28#5) (.xzr) (.gpr 11#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.xzr) (.gpr 26#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 4#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 23#5) (.xzr) (.gpr 7#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 7#5) (.xzr) (.gpr 1#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 26#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 6#5) .LSL 0 },
      { inst := .ldr .W64 .X64 false (.gpr 6#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffc8#64) },
      { inst := .ldr .W32 .W32 false (.gpr 27#5) (.Offset (.sp) 0x2c#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 0#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 25#5) (.xzr) (.gpr 16#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 19#5) (.xzr) (.gpr 8#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 17#5) (.xzr) (.gpr 30#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 30#5) (.xzr) (.gpr 18#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 18#5) (.xzr) (.gpr 10#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 16#5) (.xzr) (.gpr 9#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 20#5) (.xzr) (.gpr 5#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 5#5) (.xzr) (.gpr 12#5) .LSL 0 }
    ],
    term := some { inst := .b 0xfffffffffffffaa8#64 } }

-- Block 513 (%0=x1, %1=x19, %2=x20, %3=x21, %4=x17, %5=x24, %6=x25, %7=x28, %8=x26, %9=x23, %10=x7, %11=x27, %12=x6, %13=x16, %14=x8, %15=x30, %16=x18, %17=x5, %18=x22, %19=x2, %20=x3)
@[expose] def decompress_ir_513 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %21
      .pure .or64 [0, 21],  -- %22
      .pure (.const32 0x0#32) [],  -- %23
      .pure .trunc64to32 [22],  -- %24
      .pure .or32 [1, 0],  -- %25
      .pure (.const32 0x0#32) [],  -- %26
      .pure .trunc64to32 [24],  -- %27
      .pure .or32 [1, 0],  -- %28
      .pure (.const64 0x0#64) [],  -- %29
      .pure .or64 [0, 26],  -- %30
      .pure (.const32 0x0#32) [],  -- %31
      .pure .trunc64to32 [27],  -- %32
      .pure .or32 [1, 0],  -- %33
      .pure (.const32 0x0#32) [],  -- %34
      .pure .trunc64to32 [29],  -- %35
      .pure .or32 [1, 0],  -- %36
      .pure (.const32 0x0#32) [],  -- %37
      .pure .trunc64to32 [31],  -- %38
      .pure .or32 [1, 0],  -- %39
      .pure (.allocaAddr 0 56) [],  -- %40
      .load .W32 false false 0,  -- %41
      .pure (.const32 0x0#32) [],  -- %42
      .pure .trunc64to32 [35],  -- %43
      .pure .or32 [1, 0],  -- %44
      .pure (.const32 0x0#32) [],  -- %45
      .pure .or32 [0, 20],  -- %46
      .pure (.const32 0x0#32) [],  -- %47
      .pure .trunc64to32 [39],  -- %48
      .pure .or32 [1, 0],  -- %49
      .pure (.const64 0x0#64) [],  -- %50
      .pure .or64 [0, 41],  -- %51
      .pure (.const32 0x0#32) [],  -- %52
      .pure .trunc64to32 [42],  -- %53
      .pure .or32 [1, 0],  -- %54
      .pure (.const32 0x0#32) [],  -- %55
      .pure .or32 [0, 27],  -- %56
      .pure (.const32 0x0#32) [],  -- %57
      .pure .trunc64to32 [46],  -- %58
      .pure .or32 [1, 0],  -- %59
      .pure (.const64 0x0#64) [],  -- %60
      .pure .or64 [0, 48],  -- %61
      .pure (.allocaAddr 0 136) [],  -- %62
      .pure (.const64 0xffffffffffffffc8#64) [],  -- %63
      .pure .add64 [1, 0],  -- %64
      .load .X64 false true 0,  -- %65
      .pure (.allocaAddr 0 20) [],  -- %66
      .load .W32 false false 0,  -- %67
      .pure (.const32 0x0#32) [],  -- %68
      .pure (.const32 0x0#32) [],  -- %69
      .pure .or32 [1, 0],  -- %70
      .pure (.const64 0x0#64) [],  -- %71
      .pure .or64 [0, 58],  -- %72
      .pure (.const64 0x0#64) [],  -- %73
      .pure .or64 [0, 59],  -- %74
      .pure (.const32 0x0#32) [],  -- %75
      .pure .trunc64to32 [60],  -- %76
      .pure .or32 [1, 0],  -- %77
      .pure (.const32 0x0#32) [],  -- %78
      .pure .trunc64to32 [62],  -- %79
      .pure .or32 [1, 0],  -- %80
      .pure (.const32 0x0#32) [],  -- %81
      .pure .or32 [0, 42],  -- %82
      .pure (.const32 0x0#32) [],  -- %83
      .pure .or32 [0, 50],  -- %84
      .pure (.const32 0x0#32) [],  -- %85
      .pure .trunc64to32 [68],  -- %86
      .pure .or32 [1, 0],  -- %87
      .pure (.const64 0x0#64) [],  -- %88
      .pure .or64 [0, 66],  -- %89
      .pure .zext32to64 [9],  -- %90
      .pure .zext32to64 [3],  -- %91
      .pure .zext32to64 [42],  -- %92
      .pure .zext32to64 [56],  -- %93
      .pure .zext32to64 [11],  -- %94
      .pure .zext32to64 [50],  -- %95
      .pure .zext32to64 [49],  -- %96
      .pure .zext32to64 [19],  -- %97
      .pure .zext32to64 [43],  -- %98
      .pure .zext32to64 [42],  -- %99
      .pure .zext32to64 [15],  -- %100
      .pure .zext32to64 [33],  -- %101
      .pure .zext32to64 [60],  -- %102
      .pure .zext32to64 [43],  -- %103
      .pure .zext32to64 [33]  -- %104
    ],
    term := .jump 475 [86, 39, 14, 13, 12, 11, 30, 10, 85, 84, 9, 8, 15, 7, 6, 5, 4, 3, 2, 1, 74, 53, 32, 43, 0] }

theorem decompress_blk513_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_513 decompress_blk_513 = true := by
  decide +kernel

theorem decompress_blk513_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 513 decompress_blk_513 == some decompress_ir_513) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_514 : List (BitVec 8) :=
  [0xab#8, 0x83#8, 0x5c#8, 0xf8#8, 0x29#8, 0xca#8, 0x88#8, 0x52#8, 0x7f#8, 0x01#8, 0x09#8, 0x6b#8, 0x8c#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_514 : FnMachBlock :=
  { startOff := 13328,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 11#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffc8#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x4651#16 0 },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 11#5) (.gpr 9#5) .LSL 0 }
    ],
    term := some { inst := .bCond .GT 0x10#64 } }

-- Block 514 (%0=x1, %1=x23, %2=x7, %3=x27, %4=x6, %5=x15, %6=x12, %7=x5, %8=x14, %9=x24, %10=x0, %11=x30, %12=x8, %13=x17, %14=x26, %15=x25, %16=x21, %17=x22, %18=x2, %19=x3)
@[expose] def decompress_ir_514 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 136) [],  -- %20
      .pure (.const64 0xffffffffffffffc8#64) [],  -- %21
      .pure .add64 [1, 0],  -- %22
      .load .X64 false true 0,  -- %23
      .pure (.const32 0x4651#32) [],  -- %24
      .pure .trunc64to32 [1],  -- %25
      .pure .sub32 [0, 1],  -- %26
      .pure .subFlags32 [1, 2]  -- %27
    ],
    term := .condBr (.flags .GT 0) 516 [4, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 15, 14, 13, 17, 16, 12, 11, 10, 9, 8] 515 [17, 4, 16, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 15, 14, 13, 12, 11, 10, 9, 8] }

theorem decompress_blk514_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_514 decompress_blk_514 = true := by
  decide +kernel

theorem decompress_blk514_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 514 decompress_blk_514 == some decompress_ir_514) = true := by
  decide +kernel

@[expose] def decompress_shard5_chunks : List (List (BitVec 8) × List (BitVec 8)) :=
  (List.append (List.append (List.append [([], decompress_blkBytes_447), ([], decompress_blkBytes_448), ([], decompress_blkBytes_449), ([], decompress_blkBytes_450), ([], decompress_blkBytes_451), ([], decompress_blkBytes_452), ([], decompress_blkBytes_453), ([], decompress_blkBytes_454)] [([], decompress_blkBytes_455), ([], decompress_blkBytes_456), ([], decompress_blkBytes_457), ([], decompress_blkBytes_458), ([], decompress_blkBytes_459), ([], decompress_blkBytes_460), ([], decompress_blkBytes_461), ([], decompress_blkBytes_462), ([], decompress_blkBytes_463)]) (List.append [([], decompress_blkBytes_464), ([], decompress_blkBytes_465), ([], decompress_blkBytes_466), ([], decompress_blkBytes_467), ([], decompress_blkBytes_468), ([], decompress_blkBytes_469), ([], decompress_blkBytes_470), ([], decompress_blkBytes_471)] [([], decompress_blkBytes_472), ([], decompress_blkBytes_473), ([], decompress_blkBytes_474), ([], decompress_blkBytes_475), ([], decompress_blkBytes_476), ([], decompress_blkBytes_477), ([], decompress_blkBytes_478), ([], decompress_blkBytes_479), ([], decompress_blkBytes_480)])) (List.append (List.append [([], decompress_blkBytes_481), ([], decompress_blkBytes_482), ([], decompress_blkBytes_483), ([], decompress_blkBytes_484), ([], decompress_blkBytes_485), ([], decompress_blkBytes_486), ([], decompress_blkBytes_487), ([], decompress_blkBytes_488)] [([], decompress_blkBytes_489), ([], decompress_blkBytes_490), ([], decompress_blkBytes_491), ([], decompress_blkBytes_492), ([], decompress_blkBytes_493), ([], decompress_blkBytes_494), ([], decompress_blkBytes_495), ([], decompress_blkBytes_496), ([], decompress_blkBytes_497)]) (List.append [([], decompress_blkBytes_498), ([], decompress_blkBytes_499), ([], decompress_blkBytes_500), ([], decompress_blkBytes_501), ([], decompress_blkBytes_502), ([], decompress_blkBytes_503), ([], decompress_blkBytes_504), ([], decompress_blkBytes_505)] [([], decompress_blkBytes_506), ([], decompress_blkBytes_507), ([], decompress_blkBytes_508), ([], decompress_blkBytes_509), ([], decompress_blkBytes_510), ([], decompress_blkBytes_511), ([], decompress_blkBytes_512), ([], decompress_blkBytes_513), ([], decompress_blkBytes_514)])))

@[expose] def decompress_shard5_blks : List FnMachBlock :=
  (List.append (List.append (List.append [decompress_blk_447, decompress_blk_448, decompress_blk_449, decompress_blk_450, decompress_blk_451, decompress_blk_452, decompress_blk_453, decompress_blk_454] [decompress_blk_455, decompress_blk_456, decompress_blk_457, decompress_blk_458, decompress_blk_459, decompress_blk_460, decompress_blk_461, decompress_blk_462, decompress_blk_463]) (List.append [decompress_blk_464, decompress_blk_465, decompress_blk_466, decompress_blk_467, decompress_blk_468, decompress_blk_469, decompress_blk_470, decompress_blk_471] [decompress_blk_472, decompress_blk_473, decompress_blk_474, decompress_blk_475, decompress_blk_476, decompress_blk_477, decompress_blk_478, decompress_blk_479, decompress_blk_480])) (List.append (List.append [decompress_blk_481, decompress_blk_482, decompress_blk_483, decompress_blk_484, decompress_blk_485, decompress_blk_486, decompress_blk_487, decompress_blk_488] [decompress_blk_489, decompress_blk_490, decompress_blk_491, decompress_blk_492, decompress_blk_493, decompress_blk_494, decompress_blk_495, decompress_blk_496, decompress_blk_497]) (List.append [decompress_blk_498, decompress_blk_499, decompress_blk_500, decompress_blk_501, decompress_blk_502, decompress_blk_503, decompress_blk_504, decompress_blk_505] [decompress_blk_506, decompress_blk_507, decompress_blk_508, decompress_blk_509, decompress_blk_510, decompress_blk_511, decompress_blk_512, decompress_blk_513, decompress_blk_514])))

@[expose] def decompress_shard5_irs : List BasicBlock :=
  (List.append (List.append (List.append [decompress_ir_447, decompress_ir_448, decompress_ir_449, decompress_ir_450, decompress_ir_451, decompress_ir_452, decompress_ir_453, decompress_ir_454] [decompress_ir_455, decompress_ir_456, decompress_ir_457, decompress_ir_458, decompress_ir_459, decompress_ir_460, decompress_ir_461, decompress_ir_462, decompress_ir_463]) (List.append [decompress_ir_464, decompress_ir_465, decompress_ir_466, decompress_ir_467, decompress_ir_468, decompress_ir_469, decompress_ir_470, decompress_ir_471] [decompress_ir_472, decompress_ir_473, decompress_ir_474, decompress_ir_475, decompress_ir_476, decompress_ir_477, decompress_ir_478, decompress_ir_479, decompress_ir_480])) (List.append (List.append [decompress_ir_481, decompress_ir_482, decompress_ir_483, decompress_ir_484, decompress_ir_485, decompress_ir_486, decompress_ir_487, decompress_ir_488] [decompress_ir_489, decompress_ir_490, decompress_ir_491, decompress_ir_492, decompress_ir_493, decompress_ir_494, decompress_ir_495, decompress_ir_496, decompress_ir_497]) (List.append [decompress_ir_498, decompress_ir_499, decompress_ir_500, decompress_ir_501, decompress_ir_502, decompress_ir_503, decompress_ir_504, decompress_ir_505] [decompress_ir_506, decompress_ir_507, decompress_ir_508, decompress_ir_509, decompress_ir_510, decompress_ir_511, decompress_ir_512, decompress_ir_513, decompress_ir_514])))

theorem decompress_shard5_mach :
    ListForall2 (fun (p : List (BitVec 8) × List (BitVec 8)) (b : FnMachBlock) => checkFnMachBlockBytes bZ2_decompressAtom.relocs p.2 b = true)
      decompress_shard5_chunks decompress_shard5_blks :=
  (ListForall2.append (ListForall2.append (ListForall2.append (.cons decompress_blk447_mach (.cons decompress_blk448_mach (.cons decompress_blk449_mach (.cons decompress_blk450_mach (.cons decompress_blk451_mach (.cons decompress_blk452_mach (.cons decompress_blk453_mach (.cons decompress_blk454_mach .nil)))))))) (.cons decompress_blk455_mach (.cons decompress_blk456_mach (.cons decompress_blk457_mach (.cons decompress_blk458_mach (.cons decompress_blk459_mach (.cons decompress_blk460_mach (.cons decompress_blk461_mach (.cons decompress_blk462_mach (.cons decompress_blk463_mach .nil)))))))))) (ListForall2.append (.cons decompress_blk464_mach (.cons decompress_blk465_mach (.cons decompress_blk466_mach (.cons decompress_blk467_mach (.cons decompress_blk468_mach (.cons decompress_blk469_mach (.cons decompress_blk470_mach (.cons decompress_blk471_mach .nil)))))))) (.cons decompress_blk472_mach (.cons decompress_blk473_mach (.cons decompress_blk474_mach (.cons decompress_blk475_mach (.cons decompress_blk476_mach (.cons decompress_blk477_mach (.cons decompress_blk478_mach (.cons decompress_blk479_mach (.cons decompress_blk480_mach .nil))))))))))) (ListForall2.append (ListForall2.append (.cons decompress_blk481_mach (.cons decompress_blk482_mach (.cons decompress_blk483_mach (.cons decompress_blk484_mach (.cons decompress_blk485_mach (.cons decompress_blk486_mach (.cons decompress_blk487_mach (.cons decompress_blk488_mach .nil)))))))) (.cons decompress_blk489_mach (.cons decompress_blk490_mach (.cons decompress_blk491_mach (.cons decompress_blk492_mach (.cons decompress_blk493_mach (.cons decompress_blk494_mach (.cons decompress_blk495_mach (.cons decompress_blk496_mach (.cons decompress_blk497_mach .nil)))))))))) (ListForall2.append (.cons decompress_blk498_mach (.cons decompress_blk499_mach (.cons decompress_blk500_mach (.cons decompress_blk501_mach (.cons decompress_blk502_mach (.cons decompress_blk503_mach (.cons decompress_blk504_mach (.cons decompress_blk505_mach .nil)))))))) (.cons decompress_blk506_mach (.cons decompress_blk507_mach (.cons decompress_blk508_mach (.cons decompress_blk509_mach (.cons decompress_blk510_mach (.cons decompress_blk511_mach (.cons decompress_blk512_mach (.cons decompress_blk513_mach (.cons decompress_blk514_mach .nil))))))))))))

theorem decompress_shard5_lift :
    ListForall2 (fun (p : FnMachBlock × Nat) (ir : BasicBlock) => (liftFnBlockFast decompressBlockOffs decompressHints p.2 p.1 .sysv == some ir) = true)
      (decompress_shard5_blks.zipIdx 447) decompress_shard5_irs :=
  (ListForall2.append_zipIdx 481 (ListForall2.append_zipIdx 464 (ListForall2.append_zipIdx 455 (.cons decompress_blk447_lift (.cons decompress_blk448_lift (.cons decompress_blk449_lift (.cons decompress_blk450_lift (.cons decompress_blk451_lift (.cons decompress_blk452_lift (.cons decompress_blk453_lift (.cons decompress_blk454_lift .nil)))))))) (.cons decompress_blk455_lift (.cons decompress_blk456_lift (.cons decompress_blk457_lift (.cons decompress_blk458_lift (.cons decompress_blk459_lift (.cons decompress_blk460_lift (.cons decompress_blk461_lift (.cons decompress_blk462_lift (.cons decompress_blk463_lift .nil)))))))))) (ListForall2.append_zipIdx 472 (.cons decompress_blk464_lift (.cons decompress_blk465_lift (.cons decompress_blk466_lift (.cons decompress_blk467_lift (.cons decompress_blk468_lift (.cons decompress_blk469_lift (.cons decompress_blk470_lift (.cons decompress_blk471_lift .nil)))))))) (.cons decompress_blk472_lift (.cons decompress_blk473_lift (.cons decompress_blk474_lift (.cons decompress_blk475_lift (.cons decompress_blk476_lift (.cons decompress_blk477_lift (.cons decompress_blk478_lift (.cons decompress_blk479_lift (.cons decompress_blk480_lift .nil))))))))))) (ListForall2.append_zipIdx 498 (ListForall2.append_zipIdx 489 (.cons decompress_blk481_lift (.cons decompress_blk482_lift (.cons decompress_blk483_lift (.cons decompress_blk484_lift (.cons decompress_blk485_lift (.cons decompress_blk486_lift (.cons decompress_blk487_lift (.cons decompress_blk488_lift .nil)))))))) (.cons decompress_blk489_lift (.cons decompress_blk490_lift (.cons decompress_blk491_lift (.cons decompress_blk492_lift (.cons decompress_blk493_lift (.cons decompress_blk494_lift (.cons decompress_blk495_lift (.cons decompress_blk496_lift (.cons decompress_blk497_lift .nil)))))))))) (ListForall2.append_zipIdx 506 (.cons decompress_blk498_lift (.cons decompress_blk499_lift (.cons decompress_blk500_lift (.cons decompress_blk501_lift (.cons decompress_blk502_lift (.cons decompress_blk503_lift (.cons decompress_blk504_lift (.cons decompress_blk505_lift .nil)))))))) (.cons decompress_blk506_lift (.cons decompress_blk507_lift (.cons decompress_blk508_lift (.cons decompress_blk509_lift (.cons decompress_blk510_lift (.cons decompress_blk511_lift (.cons decompress_blk512_lift (.cons decompress_blk513_lift (.cons decompress_blk514_lift .nil))))))))))))

end Bzip2ProofLib.Decomp.BZ2_decompress
