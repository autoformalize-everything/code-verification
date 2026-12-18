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

@[expose] def decompress_blkBytes_87 : List (BitVec 8) :=
  [0xf5#8, 0x03#8, 0x18#8, 0x2a#8, 0xf2#8, 0x03#8, 0x0f#8, 0x2a#8, 0xe2#8, 0x03#8, 0x1c#8, 0xaa#8, 0xfa#8, 0x03#8, 0x14#8, 0x2a#8, 0xfc#8, 0x03#8, 0x0e#8, 0x2a#8, 0xf8#8, 0x03#8, 0x01#8, 0x2a#8, 0xaf#8, 0xd3#8, 0x7a#8, 0x29#8, 0xae#8, 0x07#8, 0x7e#8, 0xa9#8, 0x0b#8, 0x20#8, 0x40#8, 0xb9#8, 0xf1#8, 0x03#8, 0x1b#8, 0x2a#8, 0xfb#8, 0x03#8, 0x19#8, 0x2a#8, 0xf9#8, 0x03#8, 0x17#8, 0xaa#8, 0xf7#8, 0x03#8, 0x05#8, 0x2a#8, 0xe5#8, 0x03#8, 0x04#8, 0xaa#8, 0xe4#8, 0x03#8, 0x06#8, 0xaa#8, 0xa6#8, 0x83#8, 0x5c#8, 0xf8#8, 0xf0#8, 0x03#8, 0x13#8, 0x2a#8]

@[expose] def decompress_blk_87 : FnMachBlock :=
  { startOff := 2256,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 21#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 18#5) (.xzr) (.gpr 15#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 26#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 28#5) (.xzr) (.gpr 14#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 24#5) (.xzr) (.gpr 1#5) .LSL 0 },
      { inst := .ldp .W32 false (.gpr 15#5) (.gpr 20#5) (.Offset (.gpr 29#5) 0xffffffffffffffd4#64) },
      { inst := .ldp .W64 false (.gpr 14#5) (.gpr 1#5) (.Offset (.gpr 29#5) 0xffffffffffffffe0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.gpr 0#5) 0x20#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 17#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 27#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 25#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 23#5) (.xzr) (.gpr 5#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 5#5) (.xzr) (.gpr 4#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 4#5) (.xzr) (.gpr 6#5) .LSL 0 },
      { inst := .ldr .W64 .X64 false (.gpr 6#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffc8#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 16#5) (.xzr) (.gpr 19#5) .LSL 0 }
    ],
    term := none }

-- Block 87 (%0=x24, %1=x15, %2=x28, %3=x20, %4=x14, %5=x1, %6=x0, %7=x27, %8=x25, %9=x23, %10=x5, %11=x4, %12=x6, %13=x19, %14=x8, %15=x7, %16=x22, %17=x30, %18=x3)
@[expose] def decompress_ir_87 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %19
      .pure .trunc64to32 [19],  -- %20
      .pure .or32 [1, 0],  -- %21
      .pure (.const32 0x0#32) [],  -- %22
      .pure .trunc64to32 [21],  -- %23
      .pure .or32 [1, 0],  -- %24
      .pure (.const64 0x0#64) [],  -- %25
      .pure .or64 [0, 23],  -- %26
      .pure (.const32 0x0#32) [],  -- %27
      .pure .trunc64to32 [24],  -- %28
      .pure .or32 [1, 0],  -- %29
      .pure (.const32 0x0#32) [],  -- %30
      .pure .trunc64to32 [26],  -- %31
      .pure .or32 [1, 0],  -- %32
      .pure (.const32 0x0#32) [],  -- %33
      .pure .trunc64to32 [28],  -- %34
      .pure .or32 [1, 0],  -- %35
      .pure (.allocaAddr 0 136) [],  -- %36
      .pure (.const64 0xffffffffffffffd4#64) [],  -- %37
      .pure .add64 [1, 0],  -- %38
      .load .X64 false true 0,  -- %39
      .pure .trunc64to32 [0],  -- %40
      .pure (.lsr64Imm 32) [1],  -- %41
      .pure .trunc64to32 [0],  -- %42
      .pure (.allocaAddr 0 136) [],  -- %43
      .pure (.const64 0xffffffffffffffe0#64) [],  -- %44
      .pure .add64 [1, 0],  -- %45
      .loadPair64 0,  -- %46..%47
      .pure (.const64 0x20#64) [],  -- %48
      .pure .add64 [42, 0],  -- %49
      .load .W32 false false 0,  -- %50
      .pure (.const32 0x0#32) [],  -- %51
      .pure .trunc64to32 [44],  -- %52
      .pure .or32 [1, 0],  -- %53
      .pure (.const32 0x0#32) [],  -- %54
      .pure .trunc64to32 [46],  -- %55
      .pure .or32 [1, 0],  -- %56
      .pure (.const64 0x0#64) [],  -- %57
      .pure .or64 [0, 48],  -- %58
      .pure (.const32 0x0#32) [],  -- %59
      .pure .trunc64to32 [49],  -- %60
      .pure .or32 [1, 0],  -- %61
      .pure (.const64 0x0#64) [],  -- %62
      .pure .or64 [0, 51],  -- %63
      .pure (.const64 0x0#64) [],  -- %64
      .pure .or64 [0, 52],  -- %65
      .pure (.allocaAddr 0 136) [],  -- %66
      .pure (.const64 0xffffffffffffffc8#64) [],  -- %67
      .pure .add64 [1, 0],  -- %68
      .load .X64 false true 0,  -- %69
      .pure (.const32 0x0#32) [],  -- %70
      .pure .trunc64to32 [57],  -- %71
      .pure .or32 [1, 0],  -- %72
      .pure .zext32to64 [22],  -- %73
      .pure .zext32to64 [1],  -- %74
      .pure .zext32to64 [39],  -- %75
      .pure .zext32to64 [35],  -- %76
      .pure .zext32to64 [44],  -- %77
      .pure .zext32to64 [21],  -- %78
      .pure .zext32to64 [17],  -- %79
      .pure .zext32to64 [55],  -- %80
      .pure .zext32to64 [27],  -- %81
      .pure .zext32to64 [39],  -- %82
      .pure .zext32to64 [53],  -- %83
      .pure .zext32to64 [62]  -- %84
    ],
    term := .jump 88 [70, 11, 78, 10, 9, 8, 7, 6, 69, 5, 19, 4, 37, 21, 3, 2, 1, 68, 15, 67, 58, 66, 0, 38, 26] }

theorem decompress_blk87_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_87 decompress_blk_87 = true := by
  decide +kernel

theorem decompress_blk87_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 87 decompress_blk_87 == some decompress_ir_87) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_88 : List (BitVec 8) :=
  [0x09#8, 0x3d#8, 0x00#8, 0x51#8, 0xf3#8, 0x03#8, 0x1f#8, 0x2a#8, 0x68#8, 0x25#8, 0xc9#8, 0x1a#8, 0x09#8, 0x24#8, 0x00#8, 0xb9#8, 0x08#8, 0x39#8, 0x00#8, 0x72#8, 0x61#8, 0x47#8, 0x01#8, 0x54#8]

@[expose] def decompress_blk_88 : FnMachBlock :=
  { startOff := 2324,
    insts := [
      { inst := .addSubImm .W32 .SUB (.gpr 9#5) (.gpr 8#5) 15#12 false },
      { inst := .logicalShift .W32 .ORR (.gpr 19#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .dataProc2 .W32 .LSRV (.gpr 8#5) (.gpr 11#5) (.gpr 9#5) },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 0#5) 0x24#64) },
      { inst := .logicalImm .W32 .ANDS (.gpr 8#5) (.gpr 8#5) 0x7fff00007fff#64 }
    ],
    term := some { inst := .bCond .NE 0x28ec#64 } }

-- Block 88 (%0=x8, %1=x11, %2=x0, %3=x16, %4=x24, %5=x15, %6=x28, %7=x27, %8=x7, %9=x23, %10=x4, %11=x18, %12=x1, %13=x5, %14=x17, %15=x20, %16=x26, %17=x22, %18=x6, %19=x30, %20=x2, %21=x3, %22=x21, %23=x14, %24=x25)
@[expose] def decompress_ir_88 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [24],  -- %25
      .pure (.const32 0xf#32) [],  -- %26
      .pure .sub32 [1, 0],  -- %27
      .pure (.const32 0x0#32) [],  -- %28
      .pure (.const32 0x0#32) [],  -- %29
      .pure .or32 [1, 0],  -- %30
      .pure .trunc64to32 [29],  -- %31
      .pure .lsr32 [0, 4],  -- %32
      .pure (.const64 0x24#64) [],  -- %33
      .pure .add64 [31, 0],  -- %34
      .store .W32 0 7,  -- effect
      .pure (.const32 0x7fff#32) [],  -- %35
      .pure .and32 [3, 0],  -- %36
      .pure .andFlags32 [4, 1],  -- %37
      .pure .zext32to64 [7],  -- %38
      .pure .zext32to64 [2],  -- %39
      .pure .zext32to64 [9]  -- %40
    ],
    term := .condBr (.flags .NE 3) 499 [37, 2, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 1, 26, 25, 24, 38, 21, 16, 18, 23, 20, 19] 89 [24, 32, 23, 22, 21, 25, 35, 0, 29, 20, 19, 18, 34, 27, 26, 31, 37, 33, 36, 17, 30, 16, 28] }

theorem decompress_blk88_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_88 decompress_blk_88 = true := by
  decide +kernel

theorem decompress_blk88_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 88 decompress_blk_88 == some decompress_ir_88) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_89 : List (BitVec 8) :=
  [0x60#8, 0x00#8, 0x80#8, 0x12#8, 0x75#8, 0x01#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_89 : FnMachBlock :=
  { startOff := 2348,
    insts := [
      { inst := .moveWide .W32 .MOVN (.gpr 0#5) 0x3#16 0 }
    ],
    term := some { inst := .b 0x5d4#64 } }

-- Block 89 (%0=x26, %1=x7, %2=x22, %3=x6, %4=x30, %5=x20, %6=x15, %7=x19, %8=x18, %9=x2, %10=x3, %11=x21, %12=x28, %13=x5, %14=x17, %15=x23, %16=x16, %17=x27, %18=x24, %19=x14, %20=x4, %21=x25, %22=x1)
@[expose] def decompress_ir_89 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0xfffffffc#32) [],  -- %23
      .pure .zext32to64 [0]  -- %24
    ],
    term := .jump 161 [24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 0] }

theorem decompress_blk89_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_89 decompress_blk_89 = true := by
  decide +kernel

theorem decompress_blk89_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 89 decompress_blk_89 == some decompress_ir_89) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_90 : List (BitVec 8) :=
  [0x08#8, 0x24#8, 0x40#8, 0xb9#8, 0x52#8, 0x07#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_90 : FnMachBlock :=
  { startOff := 2356,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) }
    ],
    term := some { inst := .b 0x1d48#64 } }

-- Block 90 (%0=x0, %1=x24, %2=x25, %3=x27, %4=x18, %5=x21, %6=x17, %7=x28, %8=x20, %9=x14, %10=x19, %11=x5, %12=x4, %13=x6, %14=x22, %15=x30, %16=x3, %17=x26)
@[expose] def decompress_ir_90 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x24#64) [],  -- %18
      .pure .add64 [18, 0],  -- %19
      .load .W32 false false 0,  -- %20
      .pure .zext32to64 [0]  -- %21
    ],
    term := .jump 404 [20, 19, 18, 17, 16, 0, 15, 21, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk90_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_90 decompress_blk_90 = true := by
  decide +kernel

theorem decompress_blk90_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 90 decompress_blk_90 == some decompress_ir_90) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_91 : List (BitVec 8) :=
  [0xf2#8, 0x03#8, 0x0f#8, 0x2a#8, 0xf0#8, 0x03#8, 0x13#8, 0x2a#8, 0xe2#8, 0x03#8, 0x1c#8, 0xaa#8, 0xe7#8, 0x03#8, 0x14#8, 0x2a#8, 0xfc#8, 0x03#8, 0x0e#8, 0x2a#8, 0xe5#8, 0x03#8, 0x04#8, 0xaa#8, 0xaf#8, 0xd3#8, 0x7a#8, 0x29#8, 0xe4#8, 0x03#8, 0x06#8, 0xaa#8, 0xb3#8, 0x1b#8, 0x7c#8, 0xa9#8, 0xf8#8, 0x03#8, 0x01#8, 0x2a#8, 0xae#8, 0x07#8, 0x7e#8, 0xa9#8, 0xfc#8, 0x07#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_91 : FnMachBlock :=
  { startOff := 2364,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 18#5) (.xzr) (.gpr 15#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 16#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 7#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 28#5) (.xzr) (.gpr 14#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 5#5) (.xzr) (.gpr 4#5) .LSL 0 },
      { inst := .ldp .W32 false (.gpr 15#5) (.gpr 20#5) (.Offset (.gpr 29#5) 0xffffffffffffffd4#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 4#5) (.xzr) (.gpr 6#5) .LSL 0 },
      { inst := .ldp .W64 false (.gpr 19#5) (.gpr 6#5) (.Offset (.gpr 29#5) 0xffffffffffffffc0#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 24#5) (.xzr) (.gpr 1#5) .LSL 0 },
      { inst := .ldp .W64 false (.gpr 14#5) (.gpr 1#5) (.Offset (.gpr 29#5) 0xffffffffffffffe0#64) }
    ],
    term := some { inst := .b 0x1ff0#64 } }

-- Block 91 (%0=x15, %1=x19, %2=x28, %3=x20, %4=x14, %5=x4, %6=x6, %7=x1, %8=x0, %9=x23, %10=x25, %11=x27, %12=x21, %13=x17, %14=x26, %15=x30, %16=x22, %17=x3)
@[expose] def decompress_ir_91 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %18
      .pure .trunc64to32 [18],  -- %19
      .pure .or32 [1, 0],  -- %20
      .pure (.const32 0x0#32) [],  -- %21
      .pure .trunc64to32 [20],  -- %22
      .pure .or32 [1, 0],  -- %23
      .pure (.const64 0x0#64) [],  -- %24
      .pure .or64 [0, 22],  -- %25
      .pure (.const32 0x0#32) [],  -- %26
      .pure .trunc64to32 [23],  -- %27
      .pure .or32 [1, 0],  -- %28
      .pure (.const32 0x0#32) [],  -- %29
      .pure .trunc64to32 [25],  -- %30
      .pure .or32 [1, 0],  -- %31
      .pure (.const64 0x0#64) [],  -- %32
      .pure .or64 [0, 27],  -- %33
      .pure (.allocaAddr 0 136) [],  -- %34
      .pure (.const64 0xffffffffffffffd4#64) [],  -- %35
      .pure .add64 [1, 0],  -- %36
      .load .X64 false true 0,  -- %37
      .pure .trunc64to32 [0],  -- %38
      .pure (.lsr64Imm 32) [1],  -- %39
      .pure .trunc64to32 [0],  -- %40
      .pure (.const64 0x0#64) [],  -- %41
      .pure .or64 [0, 35],  -- %42
      .pure (.allocaAddr 0 136) [],  -- %43
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %44
      .pure .add64 [1, 0],  -- %45
      .loadPair64 0,  -- %46..%47
      .pure (.const32 0x0#32) [],  -- %48
      .pure .trunc64to32 [41],  -- %49
      .pure .or32 [1, 0],  -- %50
      .pure (.allocaAddr 0 136) [],  -- %51
      .pure (.const64 0xffffffffffffffe0#64) [],  -- %52
      .pure .add64 [1, 0],  -- %53
      .loadPair64 0,  -- %54..%55
      .pure .zext32to64 [15],  -- %56
      .pure .zext32to64 [28],  -- %57
      .pure .zext32to64 [19],  -- %58
      .pure .zext32to64 [8],  -- %59
      .pure .zext32to64 [28],  -- %60
      .pure .zext32to64 [37],  -- %61
      .pure .zext32to64 [41]  -- %62
    ],
    term := .jump 428 [54, 6, 5, 4, 16, 3, 20, 29, 53, 52, 2, 37, 1, 51, 0, 50, 49, 48, 47, 46, 15, 45, 8, 7] }

theorem decompress_blk91_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_91 decompress_blk_91 = true := by
  decide +kernel

theorem decompress_blk91_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 91 decompress_blk_91 == some decompress_ir_91) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_92 : List (BitVec 8) :=
  [0x08#8, 0x24#8, 0x40#8, 0xb9#8, 0xa3#8, 0x83#8, 0x1b#8, 0xb8#8, 0xe3#8, 0x03#8, 0x1a#8, 0x2a#8, 0xfa#8, 0x03#8, 0x07#8, 0x2a#8, 0xac#8, 0x02#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_92 : FnMachBlock :=
  { startOff := 2412,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) },
      { inst := .str .W32 (.gpr 3#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffb8#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 3#5) (.xzr) (.gpr 26#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 26#5) (.xzr) (.gpr 7#5) .LSL 0 }
    ],
    term := some { inst := .b 0xab0#64 } }

-- Block 92 (%0=x0, %1=x3, %2=x26, %3=x7, %4=x11, %5=x19, %6=x6, %7=x24, %8=x4, %9=x15, %10=x20, %11=x5, %12=x23, %13=x25, %14=x28, %15=x2, %16=x16, %17=x27, %18=x18, %19=x21, %20=x17, %21=x22, %22=x30, %23=x14, %24=x1)
@[expose] def decompress_ir_92 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x24#64) [],  -- %25
      .pure .add64 [25, 0],  -- %26
      .load .W32 false false 0,  -- %27
      .pure (.allocaAddr 0 136) [],  -- %28
      .pure (.const64 0xffffffffffffffb8#64) [],  -- %29
      .pure .add64 [1, 0],  -- %30
      .pure .trunc64to32 [29],  -- %31
      .store .W32 1 0,  -- effect
      .pure (.const32 0x0#32) [],  -- %32
      .pure .trunc64to32 [30],  -- %33
      .pure .or32 [1, 0],  -- %34
      .pure (.const32 0x0#32) [],  -- %35
      .pure .trunc64to32 [32],  -- %36
      .pure .or32 [1, 0],  -- %37
      .pure .zext32to64 [10],  -- %38
      .pure .zext32to64 [1],  -- %39
      .pure .zext32to64 [5]  -- %40
    ],
    term := .jump 206 [36, 2, 40, 1, 0, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16] }

theorem decompress_blk92_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_92 decompress_blk_92 = true := by
  decide +kernel

theorem decompress_blk92_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 92 decompress_blk_92 == some decompress_ir_92) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_93 : List (BitVec 8) :=
  [0x08#8, 0x24#8, 0x40#8, 0xb9#8, 0xde#8, 0x02#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_93 : FnMachBlock :=
  { startOff := 2432,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) }
    ],
    term := some { inst := .b 0xb78#64 } }

-- Block 93 (%0=x0, %1=x27, %2=x24, %3=x25, %4=x3, %5=x26, %6=x15, %7=x19, %8=x28, %9=x20, %10=x14, %11=x23, %12=x5, %13=x4, %14=x6, %15=x1, %16=x22, %17=x30)
@[expose] def decompress_ir_93 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x24#64) [],  -- %18
      .pure .add64 [18, 0],  -- %19
      .load .W32 false false 0,  -- %20
      .pure .zext32to64 [0]  -- %21
    ],
    term := .jump 216 [0, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk93_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_93 decompress_blk_93 = true := by
  decide +kernel

theorem decompress_blk93_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 93 decompress_blk_93 == some decompress_ir_93) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_94 : List (BitVec 8) :=
  [0xe7#8, 0x03#8, 0x17#8, 0x2a#8, 0xf7#8, 0x03#8, 0x06#8, 0xaa#8, 0xa5#8, 0x83#8, 0x5d#8, 0xb8#8, 0xa6#8, 0x83#8, 0x5e#8, 0xf8#8, 0xa8#8, 0x03#8, 0x5c#8, 0xf8#8, 0xb8#8, 0x43#8, 0x5d#8, 0xb8#8, 0xfb#8, 0x2f#8, 0x00#8, 0xb9#8, 0xfb#8, 0x03#8, 0x1a#8, 0x2a#8, 0xec#8, 0x03#8, 0x13#8, 0x2a#8, 0xe1#8, 0x53#8, 0x00#8, 0xb9#8, 0xe1#8, 0x03#8, 0x04#8, 0xaa#8, 0xe2#8, 0x03#8, 0x1c#8, 0xaa#8, 0xeb#8, 0x03#8, 0x14#8, 0x2a#8, 0x29#8, 0x0a#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_94 : FnMachBlock :=
  { startOff := 2440,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 7#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 23#5) (.xzr) (.gpr 6#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 5#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffd8#64) },
      { inst := .ldr .W64 .X64 false (.gpr 6#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffe8#64) },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffc0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 24#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffd4#64) },
      { inst := .str .W32 (.gpr 27#5) (.Offset (.sp) 0x2c#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 27#5) (.xzr) (.gpr 26#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 12#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .str .W32 (.gpr 1#5) (.Offset (.sp) 0x50#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 4#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.xzr) (.gpr 20#5) .LSL 0 }
    ],
    term := some { inst := .b 0x28a4#64 } }

-- Block 94 (%0=x23, %1=x6, %2=x27, %3=x26, %4=x19, %5=x1, %6=x4, %7=x28, %8=x20, %9=x0, %10=x30, %11=x17, %12=x21, %13=x25, %14=x14, %15=x15, %16=x22, %17=x3)
@[expose] def decompress_ir_94 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %18
      .pure .trunc64to32 [18],  -- %19
      .pure .or32 [1, 0],  -- %20
      .pure (.const64 0x0#64) [],  -- %21
      .pure .or64 [0, 20],  -- %22
      .pure (.allocaAddr 0 136) [],  -- %23
      .pure (.const64 0xffffffffffffffd8#64) [],  -- %24
      .pure .add64 [1, 0],  -- %25
      .load .W32 false false 0,  -- %26
      .pure (.allocaAddr 0 136) [],  -- %27
      .pure (.const64 0xffffffffffffffe8#64) [],  -- %28
      .pure .add64 [1, 0],  -- %29
      .load .X64 false true 0,  -- %30
      .pure (.allocaAddr 0 136) [],  -- %31
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %32
      .pure .add64 [1, 0],  -- %33
      .load .X64 false true 0,  -- %34
      .pure (.allocaAddr 0 136) [],  -- %35
      .pure (.const64 0xffffffffffffffd4#64) [],  -- %36
      .pure .add64 [1, 0],  -- %37
      .load .W32 false false 0,  -- %38
      .pure (.allocaAddr 0 20) [],  -- %39
      .pure .trunc64to32 [37],  -- %40
      .store .W32 1 0,  -- effect
      .pure (.const32 0x0#32) [],  -- %41
      .pure .trunc64to32 [38],  -- %42
      .pure .or32 [1, 0],  -- %43
      .pure (.const32 0x0#32) [],  -- %44
      .pure .trunc64to32 [40],  -- %45
      .pure .or32 [1, 0],  -- %46
      .pure (.allocaAddr 0 56) [],  -- %47
      .pure .trunc64to32 [42],  -- %48
      .store .W32 1 0,  -- effect
      .pure (.const64 0x0#64) [],  -- %49
      .pure .or64 [0, 43],  -- %50
      .pure (.const64 0x0#64) [],  -- %51
      .pure .or64 [0, 44],  -- %52
      .pure (.const32 0x0#32) [],  -- %53
      .pure .trunc64to32 [45],  -- %54
      .pure .or32 [1, 0],  -- %55
      .pure .zext32to64 [0],  -- %56
      .pure .zext32to64 [10],  -- %57
      .pure .zext32to64 [19],  -- %58
      .pure .zext32to64 [38],  -- %59
      .pure .zext32to64 [16],  -- %60
      .pure .zext32to64 [34]  -- %61
    ],
    term := .jump 501 [52, 5, 51, 50, 4, 49, 48, 47, 46, 11, 3, 39, 2, 1, 31, 27, 0, 45, 9, 44] }

theorem decompress_blk94_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_94 decompress_blk_94 = true := by
  decide +kernel

theorem decompress_blk94_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 94 decompress_blk_94 == some decompress_ir_94) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_95 : List (BitVec 8) :=
  [0x08#8, 0x24#8, 0x40#8, 0xb9#8, 0x5d#8, 0x07#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_95 : FnMachBlock :=
  { startOff := 2496,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) }
    ],
    term := some { inst := .b 0x1d74#64 } }

-- Block 95 (%0=x0, %1=x17, %2=x3, %3=x30, %4=x24, %5=x16, %6=x15, %7=x4, %8=x6, %9=x19, %10=x1, %11=x20, %12=x5, %13=x14, %14=x23, %15=x28, %16=x18, %17=x25, %18=x2, %19=x21, %20=x26, %21=x7, %22=x11, %23=x27, %24=x22)
@[expose] def decompress_ir_95 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x24#64) [],  -- %25
      .pure .add64 [25, 0],  -- %26
      .load .W32 false false 0,  -- %27
      .pure .zext32to64 [0]  -- %28
    ],
    term := .jump 413 [0, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk95_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_95 decompress_blk_95 = true := by
  decide +kernel

theorem decompress_blk95_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 95 decompress_blk_95 == some decompress_ir_95) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_96 : List (BitVec 8) :=
  [0x08#8, 0x24#8, 0x40#8, 0xb9#8, 0x03#8, 0x02#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_96 : FnMachBlock :=
  { startOff := 2504,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) }
    ],
    term := some { inst := .b 0x80c#64 } }

-- Block 96 (%0=x0, %1=x3, %2=x18, %3=x25, %4=x2, %5=x21, %6=x30, %7=x24, %8=x16, %9=x17, %10=x26, %11=x7, %12=x11, %13=x15, %14=x20, %15=x19, %16=x6, %17=x4, %18=x5, %19=x23, %20=x28, %21=x27, %22=x22, %23=x14, %24=x1)
@[expose] def decompress_ir_96 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x24#64) [],  -- %25
      .pure .add64 [25, 0],  -- %26
      .load .W32 false false 0,  -- %27
      .pure .zext32to64 [0]  -- %28
    ],
    term := .jump 186 [0, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk96_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_96 decompress_blk_96 = true := by
  decide +kernel

theorem decompress_blk96_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 96 decompress_blk_96 == some decompress_ir_96) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_97 : List (BitVec 8) :=
  [0x08#8, 0x24#8, 0x40#8, 0xb9#8, 0xa3#8, 0x83#8, 0x1b#8, 0xb8#8, 0xe3#8, 0x03#8, 0x1a#8, 0x2a#8, 0xfa#8, 0x03#8, 0x07#8, 0x2a#8, 0x87#8, 0x02#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_97 : FnMachBlock :=
  { startOff := 2512,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) },
      { inst := .str .W32 (.gpr 3#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffb8#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 3#5) (.xzr) (.gpr 26#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 26#5) (.xzr) (.gpr 7#5) .LSL 0 }
    ],
    term := some { inst := .b 0xa1c#64 } }

-- Block 97 (%0=x0, %1=x3, %2=x26, %3=x7, %4=x11, %5=x22, %6=x6, %7=x30, %8=x20, %9=x15, %10=x19, %11=x18, %12=x2, %13=x21, %14=x28, %15=x5, %16=x17, %17=x23, %18=x16, %19=x27, %20=x24, %21=x14, %22=x4, %23=x25, %24=x1)
@[expose] def decompress_ir_97 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x24#64) [],  -- %25
      .pure .add64 [25, 0],  -- %26
      .load .W32 false false 0,  -- %27
      .pure (.allocaAddr 0 136) [],  -- %28
      .pure (.const64 0xffffffffffffffb8#64) [],  -- %29
      .pure .add64 [1, 0],  -- %30
      .pure .trunc64to32 [29],  -- %31
      .store .W32 1 0,  -- effect
      .pure (.const32 0x0#32) [],  -- %32
      .pure .trunc64to32 [30],  -- %33
      .pure .or32 [1, 0],  -- %34
      .pure (.const32 0x0#32) [],  -- %35
      .pure .trunc64to32 [32],  -- %36
      .pure .or32 [1, 0],  -- %37
      .pure .zext32to64 [10],  -- %38
      .pure .zext32to64 [1],  -- %39
      .pure .zext32to64 [5]  -- %40
    ],
    term := .jump 203 [36, 2, 40, 1, 0, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16] }

theorem decompress_blk97_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_97 decompress_blk_97 = true := by
  decide +kernel

theorem decompress_blk97_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 97 decompress_blk_97 == some decompress_ir_97) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_98 : List (BitVec 8) :=
  [0x08#8, 0x24#8, 0x40#8, 0xb9#8, 0xba#8, 0x02#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_98 : FnMachBlock :=
  { startOff := 2532,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) }
    ],
    term := some { inst := .b 0xae8#64 } }

-- Block 98 (%0=x0, %1=x24, %2=x25, %3=x17, %4=x15, %5=x3, %6=x28, %7=x20, %8=x14, %9=x19, %10=x23, %11=x5, %12=x4, %13=x6, %14=x1, %15=x26, %16=x22, %17=x30)
@[expose] def decompress_ir_98 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x24#64) [],  -- %18
      .pure .add64 [18, 0],  -- %19
      .load .W32 false false 0,  -- %20
      .pure .zext32to64 [0]  -- %21
    ],
    term := .jump 213 [0, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk98_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_98 decompress_blk_98 = true := by
  decide +kernel

theorem decompress_blk98_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 98 decompress_blk_98 == some decompress_ir_98) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_99 : List (BitVec 8) :=
  [0x08#8, 0x24#8, 0x40#8, 0xb9#8, 0x49#8, 0x01#8, 0x80#8, 0x52#8, 0x09#8, 0x08#8, 0x00#8, 0xb9#8, 0x08#8, 0x21#8, 0x00#8, 0x71#8, 0xcb#8, 0x24#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_99 : FnMachBlock :=
  { startOff := 2540,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0xa#16 0 },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 0#5) 0x8#64) },
      { inst := .addSubImm .W32 .SUBS (.gpr 8#5) (.gpr 8#5) 8#12 false }
    ],
    term := some { inst := .bCond .LT 0x498#64 } }

-- Block 99 (%0=x0, %1=x21, %2=x27, %3=x24, %4=x15, %5=x25, %6=x28, %7=x20, %8=x14, %9=x19, %10=x23, %11=x5, %12=x4, %13=x6, %14=x1, %15=x22, %16=x30, %17=x3, %18=x26)
@[expose] def decompress_ir_99 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x24#64) [],  -- %19
      .pure .add64 [19, 0],  -- %20
      .load .W32 false false 0,  -- %21
      .pure (.const32 0xa#32) [],  -- %22
      .pure (.const64 0x8#64) [],  -- %23
      .pure .add64 [23, 0],  -- %24
      .store .W32 0 2,  -- effect
      .pure (.const32 0x8#32) [],  -- %25
      .pure .sub32 [4, 0],  -- %26
      .pure .subFlags32 [5, 1],  -- %27
      .pure .zext32to64 [1],  -- %28
      .pure .zext32to64 [2]  -- %29
    ],
    term := .condBr (.flags .LT 2) 153 [28, 29, 1, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11] 100 [29, 0, 27, 28, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11] }

theorem decompress_blk99_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_99 decompress_blk_99 = true := by
  decide +kernel

theorem decompress_blk99_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 99 decompress_blk_99 == some decompress_ir_99) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_100 : List (BitVec 8) :=
  [0x0a#8, 0x20#8, 0x40#8, 0xb9#8]

@[expose] def decompress_blk_100 : FnMachBlock :=
  { startOff := 2560,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 0#5) 0x20#64) }
    ],
    term := none }

-- Block 100 (%0=x0, %1=x8, %2=x27, %3=x21, %4=x24, %5=x15, %6=x25, %7=x28, %8=x20, %9=x14, %10=x19, %11=x23, %12=x5, %13=x4, %14=x6, %15=x1, %16=x22, %17=x30, %18=x3, %19=x26)
@[expose] def decompress_ir_100 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x20#64) [],  -- %20
      .pure .add64 [20, 0],  -- %21
      .load .W32 false false 0,  -- %22
      .pure .zext32to64 [0]  -- %23
    ],
    term := .jump 101 [0, 22, 23, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk100_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_100 decompress_blk_100 = true := by
  decide +kernel

theorem decompress_blk100_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 100 decompress_blk_100 == some decompress_ir_100) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_101 : List (BitVec 8) :=
  [0x49#8, 0x25#8, 0xc8#8, 0x1a#8, 0x08#8, 0x24#8, 0x00#8, 0xb9#8, 0x29#8, 0x1d#8, 0x00#8, 0x12#8, 0x3f#8, 0x09#8, 0x01#8, 0x71#8, 0xc1#8, 0x05#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_101 : FnMachBlock :=
  { startOff := 2564,
    insts := [
      { inst := .dataProc2 .W32 .LSRV (.gpr 9#5) (.gpr 10#5) (.gpr 8#5) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) },
      { inst := .logicalImm .W32 .AND (.gpr 9#5) (.gpr 9#5) 0xff000000ff#64 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 9#5) 66#12 false }
    ],
    term := some { inst := .bCond .NE 0xb8#64 } }

-- Block 101 (%0=x10, %1=x8, %2=x0, %3=x27, %4=x21, %5=x24, %6=x15, %7=x25, %8=x28, %9=x20, %10=x14, %11=x19, %12=x23, %13=x5, %14=x4, %15=x6, %16=x1, %17=x22, %18=x30, %19=x3, %20=x26)
@[expose] def decompress_ir_101 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [20],  -- %21
      .pure .trunc64to32 [20],  -- %22
      .pure .lsr32 [1, 0],  -- %23
      .pure (.const64 0x24#64) [],  -- %24
      .pure .add64 [22, 0],  -- %25
      .pure .trunc64to32 [24],  -- %26
      .store .W32 1 0,  -- effect
      .pure (.const32 0xff#32) [],  -- %27
      .pure .and32 [4, 0],  -- %28
      .pure (.const32 0x42#32) [],  -- %29
      .pure .sub32 [1, 0],  -- %30
      .pure .subFlags32 [2, 1]  -- %31
    ],
    term := .condBr (.flags .NE 0) 119 [28, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11] 102 [30, 29, 27, 28, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11] }

theorem decompress_blk101_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_101 decompress_blk_101 = true := by
  decide +kernel

theorem decompress_blk101_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 101 decompress_blk_101 == some decompress_ir_101) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_102 : List (BitVec 8) :=
  [0x69#8, 0x01#8, 0x80#8, 0x52#8, 0x08#8, 0x21#8, 0x00#8, 0x71#8, 0x09#8, 0x08#8, 0x00#8, 0xb9#8, 0x4b#8, 0x16#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_102 : FnMachBlock :=
  { startOff := 2584,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0xb#16 0 },
      { inst := .addSubImm .W32 .SUBS (.gpr 8#5) (.gpr 8#5) 8#12 false },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 0#5) 0x8#64) }
    ],
    term := some { inst := .bCond .LT 0x2c8#64 } }

-- Block 102 (%0=x8, %1=x0, %2=x21, %3=x27, %4=x24, %5=x15, %6=x25, %7=x28, %8=x20, %9=x14, %10=x19, %11=x23, %12=x5, %13=x4, %14=x6, %15=x1, %16=x22, %17=x30, %18=x3, %19=x26)
@[expose] def decompress_ir_102 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0xb#32) [],  -- %20
      .pure .trunc64to32 [20],  -- %21
      .pure (.const32 0x8#32) [],  -- %22
      .pure .sub32 [1, 0],  -- %23
      .pure .subFlags32 [2, 1],  -- %24
      .pure (.const64 0x8#64) [],  -- %25
      .pure .add64 [24, 0],  -- %26
      .store .W32 0 6,  -- effect
      .pure .zext32to64 [3],  -- %27
      .pure .zext32to64 [4]  -- %28
    ],
    term := .condBr (.flags .LT 4) 139 [26, 27, 1, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9] 103 [27, 0, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 9, 11, 10, 12] }

theorem decompress_blk102_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_102 decompress_blk_102 = true := by
  decide +kernel

theorem decompress_blk102_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 102 decompress_blk_102 == some decompress_ir_102) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_103 : List (BitVec 8) :=
  [0x0a#8, 0x20#8, 0x40#8, 0xb9#8]

@[expose] def decompress_blk_103 : FnMachBlock :=
  { startOff := 2600,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 0#5) 0x20#64) }
    ],
    term := none }

-- Block 103 (%0=x0, %1=x8, %2=x21, %3=x27, %4=x24, %5=x15, %6=x25, %7=x28, %8=x20, %9=x14, %10=x19, %11=x23, %12=x5, %13=x4, %14=x6, %15=x1, %16=x26, %17=x30, %18=x3, %19=x22)
@[expose] def decompress_ir_103 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x20#64) [],  -- %20
      .pure .add64 [20, 0],  -- %21
      .load .W32 false false 0,  -- %22
      .pure .zext32to64 [0]  -- %23
    ],
    term := .jump 104 [0, 22, 23, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk103_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_103 decompress_blk_103 = true := by
  decide +kernel

theorem decompress_blk103_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 103 decompress_blk_103 == some decompress_ir_103) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_104 : List (BitVec 8) :=
  [0x49#8, 0x25#8, 0xc8#8, 0x1a#8, 0x08#8, 0x24#8, 0x00#8, 0xb9#8, 0x29#8, 0x1d#8, 0x00#8, 0x12#8, 0x3f#8, 0x69#8, 0x01#8, 0x71#8, 0xe0#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_104 : FnMachBlock :=
  { startOff := 2604,
    insts := [
      { inst := .dataProc2 .W32 .LSRV (.gpr 9#5) (.gpr 10#5) (.gpr 8#5) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) },
      { inst := .logicalImm .W32 .AND (.gpr 9#5) (.gpr 9#5) 0xff000000ff#64 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 9#5) 90#12 false }
    ],
    term := some { inst := .bCond .EQ 0x3c#64 } }

-- Block 104 (%0=x10, %1=x8, %2=x0, %3=x21, %4=x27, %5=x24, %6=x15, %7=x25, %8=x28, %9=x20, %10=x14, %11=x19, %12=x23, %13=x5, %14=x4, %15=x6, %16=x1, %17=x26, %18=x30, %19=x3, %20=x22)
@[expose] def decompress_ir_104 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [20],  -- %21
      .pure .trunc64to32 [20],  -- %22
      .pure .lsr32 [1, 0],  -- %23
      .pure (.const64 0x24#64) [],  -- %24
      .pure .add64 [22, 0],  -- %25
      .pure .trunc64to32 [24],  -- %26
      .store .W32 1 0,  -- effect
      .pure (.const32 0xff#32) [],  -- %27
      .pure .and32 [4, 0],  -- %28
      .pure (.const32 0x5a#32) [],  -- %29
      .pure .sub32 [1, 0],  -- %30
      .pure .subFlags32 [2, 1]  -- %31
    ],
    term := .condBr (.flags .EQ 0) 113 [30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 14, 18, 13, 15, 12, 17, 16, 11] 105 [27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 11, 13, 12, 14] }

theorem decompress_blk104_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_104 decompress_blk_104 = true := by
  decide +kernel

theorem decompress_blk104_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 104 decompress_blk_104 == some decompress_ir_104) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_105 : List (BitVec 8) :=
  [0x23#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_105 : FnMachBlock :=
  { startOff := 2624,
    insts := [
    ],
    term := some { inst := .b 0x8c#64 } }

-- Block 105 (%0=x27, %1=x24, %2=x15, %3=x25, %4=x28, %5=x20, %6=x14, %7=x19, %8=x23, %9=x5, %10=x4, %11=x6, %12=x1, %13=x22, %14=x30, %15=x3, %16=x26)
@[expose] def decompress_ir_105 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .jump 119 [16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] }

theorem decompress_blk105_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_105 decompress_blk_105 = true := by
  decide +kernel

theorem decompress_blk105_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 105 decompress_blk_105 == some decompress_ir_105) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_106 : List (BitVec 8) :=
  [0x08#8, 0x24#8, 0x40#8, 0xb9#8, 0x70#8, 0x01#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_106 : FnMachBlock :=
  { startOff := 2628,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) }
    ],
    term := some { inst := .b 0x5c0#64 } }

-- Block 106 (%0=x0, %1=x3, %2=x18, %3=x25, %4=x2, %5=x21, %6=x30, %7=x24, %8=x16, %9=x17, %10=x26, %11=x7, %12=x11, %13=x4, %14=x5, %15=x23, %16=x28, %17=x27, %18=x22, %19=x6, %20=x20, %21=x15, %22=x19, %23=x14, %24=x1)
@[expose] def decompress_ir_106 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x24#64) [],  -- %25
      .pure .add64 [25, 0],  -- %26
      .load .W32 false false 0,  -- %27
      .pure .zext32to64 [0]  -- %28
    ],
    term := .jump 170 [0, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk106_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_106 decompress_blk_106 = true := by
  decide +kernel

theorem decompress_blk106_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 106 decompress_blk_106 == some decompress_ir_106) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_107 : List (BitVec 8) :=
  [0x08#8, 0x24#8, 0x40#8, 0xb9#8, 0xd8#8, 0x04#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_107 : FnMachBlock :=
  { startOff := 2636,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) }
    ],
    term := some { inst := .b 0x1360#64 } }

-- Block 107 (%0=x0, %1=x27, %2=x3, %3=x26, %4=x24, %5=x15, %6=x25, %7=x19, %8=x28, %9=x20, %10=x14, %11=x23, %12=x5, %13=x4, %14=x6, %15=x1, %16=x22, %17=x30)
@[expose] def decompress_ir_107 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x24#64) [],  -- %18
      .pure .add64 [18, 0],  -- %19
      .load .W32 false false 0,  -- %20
      .pure .zext32to64 [0]  -- %21
    ],
    term := .jump 308 [0, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk107_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_107 decompress_blk_107 = true := by
  decide +kernel

theorem decompress_blk107_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 107 decompress_blk_107 == some decompress_ir_107) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_108 : List (BitVec 8) :=
  [0x08#8, 0x24#8, 0x40#8, 0xb9#8, 0x12#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_108 : FnMachBlock :=
  { startOff := 2644,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) }
    ],
    term := some { inst := .b 0x48#64 } }

-- Block 108 (%0=x0, %1=x21, %2=x26, %3=x23, %4=x14, %5=x19, %6=x28, %7=x5, %8=x15, %9=x30, %10=x1, %11=x3, %12=x4, %13=x6, %14=x27, %15=x24, %16=x25, %17=x20, %18=x22)
@[expose] def decompress_ir_108 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x24#64) [],  -- %19
      .pure .add64 [19, 0],  -- %20
      .load .W32 false false 0,  -- %21
      .pure .zext32to64 [0]  -- %22
    ],
    term := .jump 116 [0, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk108_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_108 decompress_blk_108 = true := by
  decide +kernel

theorem decompress_blk108_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 108 decompress_blk_108 == some decompress_ir_108) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_109 : List (BitVec 8) :=
  [0x08#8, 0x24#8, 0x40#8, 0xb9#8, 0xbf#8, 0x04#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_109 : FnMachBlock :=
  { startOff := 2652,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) }
    ],
    term := some { inst := .b 0x12fc#64 } }

-- Block 109 (%0=x0, %1=x27, %2=x24, %3=x15, %4=x25, %5=x28, %6=x20, %7=x14, %8=x19, %9=x23, %10=x5, %11=x4, %12=x6, %13=x1, %14=x22, %15=x30, %16=x3, %17=x26)
@[expose] def decompress_ir_109 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x24#64) [],  -- %18
      .pure .add64 [18, 0],  -- %19
      .load .W32 false false 0,  -- %20
      .pure .zext32to64 [0]  -- %21
    ],
    term := .jump 302 [0, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk109_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_109 decompress_blk_109 = true := by
  decide +kernel

theorem decompress_blk109_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 109 decompress_blk_109 == some decompress_ir_109) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_110 : List (BitVec 8) :=
  [0x08#8, 0x24#8, 0x40#8, 0xb9#8, 0xe7#8, 0x03#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_110 : FnMachBlock :=
  { startOff := 2660,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) }
    ],
    term := some { inst := .b 0xf9c#64 } }

-- Block 110 (%0=x0, %1=x3, %2=x18, %3=x25, %4=x2, %5=x21, %6=x30, %7=x24, %8=x16, %9=x17, %10=x26, %11=x7, %12=x11, %13=x4, %14=x5, %15=x23, %16=x28, %17=x27, %18=x22, %19=x6, %20=x20, %21=x15, %22=x19, %23=x14, %24=x1)
@[expose] def decompress_ir_110 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x24#64) [],  -- %25
      .pure .add64 [25, 0],  -- %26
      .load .W32 false false 0,  -- %27
      .pure .zext32to64 [0]  -- %28
    ],
    term := .jump 267 [0, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk110_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_110 decompress_blk_110 = true := by
  decide +kernel

theorem decompress_blk110_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 110 decompress_blk_110 == some decompress_ir_110) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_111 : List (BitVec 8) :=
  [0x08#8, 0x24#8, 0x40#8, 0xb9#8, 0xc8#8, 0x01#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_111 : FnMachBlock :=
  { startOff := 2668,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) }
    ],
    term := some { inst := .b 0x720#64 } }

-- Block 111 (%0=x0, %1=x3, %2=x26, %3=x7, %4=x11, %5=x22, %6=x6, %7=x30, %8=x20, %9=x15, %10=x19, %11=x18, %12=x2, %13=x21, %14=x28, %15=x5, %16=x17, %17=x23, %18=x16, %19=x27, %20=x24, %21=x14, %22=x4, %23=x25, %24=x1)
@[expose] def decompress_ir_111 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x24#64) [],  -- %25
      .pure .add64 [25, 0],  -- %26
      .load .W32 false false 0,  -- %27
      .pure .zext32to64 [0]  -- %28
    ],
    term := .jump 183 [27, 26, 25, 0, 24, 28, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk111_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_111 decompress_blk_111 = true := by
  decide +kernel

theorem decompress_blk111_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 111 decompress_blk_111 == some decompress_ir_111) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_112 : List (BitVec 8) :=
  [0x08#8, 0x24#8, 0x40#8, 0xb9#8]

@[expose] def decompress_blk_112 : FnMachBlock :=
  { startOff := 2676,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) }
    ],
    term := none }

-- Block 112 (%0=x0, %1=x21, %2=x27, %3=x24, %4=x15, %5=x25, %6=x28, %7=x20, %8=x14, %9=x19, %10=x23, %11=x26, %12=x5, %13=x30, %14=x1, %15=x3, %16=x4, %17=x6, %18=x22)
@[expose] def decompress_ir_112 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x24#64) [],  -- %19
      .pure .add64 [19, 0],  -- %20
      .load .W32 false false 0,  -- %21
      .pure .zext32to64 [0]  -- %22
    ],
    term := .jump 113 [0, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk112_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_112 decompress_blk_112 = true := by
  decide +kernel

theorem decompress_blk112_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 112 decompress_blk_112 == some decompress_ir_112) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_113 : List (BitVec 8) :=
  [0x89#8, 0x01#8, 0x80#8, 0x52#8, 0x08#8, 0x21#8, 0x00#8, 0x71#8, 0x09#8, 0x08#8, 0x00#8, 0xb9#8, 0x4b#8, 0x0b#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_113 : FnMachBlock :=
  { startOff := 2680,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0xc#16 0 },
      { inst := .addSubImm .W32 .SUBS (.gpr 8#5) (.gpr 8#5) 8#12 false },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 0#5) 0x8#64) }
    ],
    term := some { inst := .bCond .LT 0x168#64 } }

-- Block 113 (%0=x8, %1=x0, %2=x21, %3=x27, %4=x24, %5=x15, %6=x25, %7=x28, %8=x20, %9=x14, %10=x19, %11=x23, %12=x26, %13=x5, %14=x30, %15=x1, %16=x3, %17=x4, %18=x6, %19=x22)
@[expose] def decompress_ir_113 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0xc#32) [],  -- %20
      .pure .trunc64to32 [20],  -- %21
      .pure (.const32 0x8#32) [],  -- %22
      .pure .sub32 [1, 0],  -- %23
      .pure .subFlags32 [2, 1],  -- %24
      .pure (.const64 0x8#64) [],  -- %25
      .pure .add64 [24, 0],  -- %26
      .store .W32 0 6,  -- effect
      .pure .zext32to64 [3],  -- %27
      .pure .zext32to64 [4]  -- %28
    ],
    term := .condBr (.flags .LT 4) 129 [26, 27, 1, 25, 24, 23, 22, 21, 20, 19, 18, 17, 15, 11, 10, 13, 9, 14, 12, 16] 114 [27, 0, 25, 26, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9] }

theorem decompress_blk113_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_113 decompress_blk_113 = true := by
  decide +kernel

theorem decompress_blk113_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 113 decompress_blk_113 == some decompress_ir_113) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_114 : List (BitVec 8) :=
  [0x0a#8, 0x20#8, 0x40#8, 0xb9#8]

@[expose] def decompress_blk_114 : FnMachBlock :=
  { startOff := 2696,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 0#5) 0x20#64) }
    ],
    term := none }

-- Block 114 (%0=x0, %1=x8, %2=x27, %3=x21, %4=x24, %5=x15, %6=x25, %7=x28, %8=x20, %9=x14, %10=x19, %11=x23, %12=x26, %13=x5, %14=x30, %15=x1, %16=x3, %17=x4, %18=x6, %19=x22)
@[expose] def decompress_ir_114 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x20#64) [],  -- %20
      .pure .add64 [20, 0],  -- %21
      .load .W32 false false 0,  -- %22
      .pure .zext32to64 [0]  -- %23
    ],
    term := .jump 115 [0, 22, 23, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk114_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_114 decompress_blk_114 = true := by
  decide +kernel

theorem decompress_blk114_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 114 decompress_blk_114 == some decompress_ir_114) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_115 : List (BitVec 8) :=
  [0x49#8, 0x25#8, 0xc8#8, 0x1a#8, 0x08#8, 0x24#8, 0x00#8, 0xb9#8, 0x29#8, 0x1d#8, 0x00#8, 0x12#8, 0x3f#8, 0xa1#8, 0x01#8, 0x71#8, 0x81#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_115 : FnMachBlock :=
  { startOff := 2700,
    insts := [
      { inst := .dataProc2 .W32 .LSRV (.gpr 9#5) (.gpr 10#5) (.gpr 8#5) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) },
      { inst := .logicalImm .W32 .AND (.gpr 9#5) (.gpr 9#5) 0xff000000ff#64 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 9#5) 104#12 false }
    ],
    term := some { inst := .bCond .NE 0x30#64 } }

-- Block 115 (%0=x10, %1=x8, %2=x0, %3=x27, %4=x21, %5=x24, %6=x15, %7=x25, %8=x28, %9=x20, %10=x14, %11=x19, %12=x23, %13=x26, %14=x5, %15=x30, %16=x1, %17=x3, %18=x4, %19=x6, %20=x22)
@[expose] def decompress_ir_115 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [20],  -- %21
      .pure .trunc64to32 [20],  -- %22
      .pure .lsr32 [1, 0],  -- %23
      .pure (.const64 0x24#64) [],  -- %24
      .pure .add64 [22, 0],  -- %25
      .pure .trunc64to32 [24],  -- %26
      .store .W32 1 0,  -- effect
      .pure (.const32 0xff#32) [],  -- %27
      .pure .and32 [4, 0],  -- %28
      .pure (.const32 0x68#32) [],  -- %29
      .pure .sub32 [1, 0],  -- %30
      .pure .subFlags32 [2, 1]  -- %31
    ],
    term := .condBr (.flags .NE 0) 119 [28, 26, 25, 24, 23, 22, 21, 20, 19, 17, 13, 12, 15, 11, 16, 14, 18] 116 [30, 29, 27, 18, 19, 21, 20, 23, 17, 25, 16, 15, 14, 13, 12, 28, 26, 24, 22, 11] }

theorem decompress_blk115_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_115 decompress_blk_115 = true := by
  decide +kernel

theorem decompress_blk115_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 115 decompress_blk_115 == some decompress_ir_115) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_116 : List (BitVec 8) :=
  [0xa9#8, 0x01#8, 0x80#8, 0x52#8, 0x08#8, 0x21#8, 0x00#8, 0x71#8, 0x09#8, 0x08#8, 0x00#8, 0xb9#8, 0x2b#8, 0x07#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_116 : FnMachBlock :=
  { startOff := 2720,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0xd#16 0 },
      { inst := .addSubImm .W32 .SUBS (.gpr 8#5) (.gpr 8#5) 8#12 false },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 0#5) 0x8#64) }
    ],
    term := some { inst := .bCond .LT 0xe4#64 } }

-- Block 116 (%0=x8, %1=x0, %2=x21, %3=x26, %4=x23, %5=x14, %6=x19, %7=x28, %8=x5, %9=x15, %10=x30, %11=x1, %12=x3, %13=x4, %14=x6, %15=x27, %16=x24, %17=x25, %18=x20, %19=x22)
@[expose] def decompress_ir_116 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0xd#32) [],  -- %20
      .pure .trunc64to32 [20],  -- %21
      .pure (.const32 0x8#32) [],  -- %22
      .pure .sub32 [1, 0],  -- %23
      .pure .subFlags32 [2, 1],  -- %24
      .pure (.const64 0x8#64) [],  -- %25
      .pure .add64 [24, 0],  -- %26
      .store .W32 0 6,  -- effect
      .pure .zext32to64 [3],  -- %27
      .pure .zext32to64 [4]  -- %28
    ],
    term := .condBr (.flags .LT 4) 124 [26, 27, 1, 13, 12, 19, 11, 21, 10, 23, 22, 24, 25, 20, 18, 17, 16, 15, 14, 9] 117 [27, 0, 25, 24, 26, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 10, 12, 11, 9] }

theorem decompress_blk116_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_116 decompress_blk_116 = true := by
  decide +kernel

theorem decompress_blk116_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 116 decompress_blk_116 == some decompress_ir_116) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_117 : List (BitVec 8) :=
  [0x0a#8, 0x20#8, 0x40#8, 0xb9#8]

@[expose] def decompress_blk_117 : FnMachBlock :=
  { startOff := 2736,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 0#5) 0x20#64) }
    ],
    term := none }

-- Block 117 (%0=x0, %1=x8, %2=x26, %3=x23, %4=x21, %5=x14, %6=x19, %7=x28, %8=x5, %9=x15, %10=x30, %11=x1, %12=x3, %13=x4, %14=x6, %15=x27, %16=x20, %17=x24, %18=x25, %19=x22)
@[expose] def decompress_ir_117 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x20#64) [],  -- %20
      .pure .add64 [20, 0],  -- %21
      .load .W32 false false 0,  -- %22
      .pure .zext32to64 [0]  -- %23
    ],
    term := .jump 118 [0, 22, 23, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk117_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_117 decompress_blk_117 = true := by
  decide +kernel

theorem decompress_blk117_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 117 decompress_blk_117 == some decompress_ir_117) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_118 : List (BitVec 8) :=
  [0x49#8, 0x25#8, 0xc8#8, 0x1a#8, 0x29#8, 0x1d#8, 0x00#8, 0x12#8, 0x08#8, 0xa4#8, 0x04#8, 0x29#8, 0x28#8, 0xe9#8, 0x00#8, 0x51#8, 0x1f#8, 0x25#8, 0x00#8, 0x31#8, 0x02#8, 0x14#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_118 : FnMachBlock :=
  { startOff := 2740,
    insts := [
      { inst := .dataProc2 .W32 .LSRV (.gpr 9#5) (.gpr 10#5) (.gpr 8#5) },
      { inst := .logicalImm .W32 .AND (.gpr 9#5) (.gpr 9#5) 0xff000000ff#64 },
      { inst := .stp .W32 (.gpr 8#5) (.gpr 9#5) (.Offset (.gpr 0#5) 0x24#64) },
      { inst := .addSubImm .W32 .SUB (.gpr 8#5) (.gpr 9#5) 58#12 false },
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 8#5) 9#12 false }
    ],
    term := some { inst := .bCond .CS 0x280#64 } }

-- Block 118 (%0=x10, %1=x8, %2=x0, %3=x26, %4=x23, %5=x21, %6=x14, %7=x19, %8=x28, %9=x5, %10=x15, %11=x30, %12=x1, %13=x3, %14=x4, %15=x6, %16=x27, %17=x20, %18=x24, %19=x25, %20=x22)
@[expose] def decompress_ir_118 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [20],  -- %21
      .pure .trunc64to32 [20],  -- %22
      .pure .lsr32 [1, 0],  -- %23
      .pure (.const32 0xff#32) [],  -- %24
      .pure .and32 [1, 0],  -- %25
      .pure .trunc64to32 [24],  -- %26
      .pure .zext32to64 [0],  -- %27
      .pure .zext32to64 [2],  -- %28
      .pure (.shl64Imm 32) [0],  -- %29
      .pure .or64 [2, 0],  -- %30
      .pure (.const64 0x24#64) [],  -- %31
      .pure .add64 [29, 0],  -- %32
      .store .X64 0 2,  -- effect
      .pure (.const32 0x3a#32) [],  -- %33
      .pure .sub32 [8, 0],  -- %34
      .pure (.const32 0x9#32) [],  -- %35
      .pure .add32 [1, 0],  -- %36
      .pure .addFlags32 [2, 1],  -- %37
      .pure .zext32to64 [12]  -- %38
    ],
    term := .condBr (.flags .CS 1) 144 [35, 34, 36, 0, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 21, 20, 22, 19, 18] 119 [22, 20, 28, 19, 30, 21, 32, 31, 34, 29, 24, 23, 26, 18, 27, 25, 35] }

theorem decompress_blk118_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_118 decompress_blk_118 = true := by
  decide +kernel

theorem decompress_blk118_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 118 decompress_blk_118 == some decompress_ir_118) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_119 : List (BitVec 8) :=
  [0x80#8, 0x00#8, 0x80#8, 0x12#8, 0x29#8, 0x08#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_119 : FnMachBlock :=
  { startOff := 2764,
    insts := [
      { inst := .moveWide .W32 .MOVN (.gpr 0#5) 0x4#16 0 }
    ],
    term := some { inst := .b 0x20a4#64 } }

-- Block 119 (%0=x27, %1=x24, %2=x15, %3=x25, %4=x28, %5=x20, %6=x14, %7=x19, %8=x23, %9=x5, %10=x4, %11=x6, %12=x1, %13=x22, %14=x30, %15=x3, %16=x26)
@[expose] def decompress_ir_119 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0xfffffffb#32) [],  -- %17
      .pure .zext32to64 [0]  -- %18
    ],
    term := .jump 446 [18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 0] }

theorem decompress_blk119_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_119 decompress_blk_119 = true := by
  decide +kernel

theorem decompress_blk119_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 119 decompress_blk_119 == some decompress_ir_119) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_120 : List (BitVec 8) :=
  [0x08#8, 0x24#8, 0x40#8, 0xb9#8, 0x95#8, 0x04#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_120 : FnMachBlock :=
  { startOff := 2772,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) }
    ],
    term := some { inst := .b 0x1254#64 } }

-- Block 120 (%0=x0, %1=x24, %2=x23, %3=x27, %4=x17, %5=x28, %6=x20, %7=x14, %8=x15, %9=x19, %10=x5, %11=x4, %12=x6, %13=x1, %14=x22, %15=x30, %16=x3, %17=x26)
@[expose] def decompress_ir_120 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x24#64) [],  -- %18
      .pure .add64 [18, 0],  -- %19
      .load .W32 false false 0,  -- %20
      .pure .zext32to64 [0]  -- %21
    ],
    term := .jump 299 [0, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk120_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_120 decompress_blk_120 = true := by
  decide +kernel

theorem decompress_blk120_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 120 decompress_blk_120 == some decompress_ir_120) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_121 : List (BitVec 8) :=
  [0x08#8, 0x24#8, 0x40#8, 0xb9#8, 0xba#8, 0x43#8, 0x1b#8, 0xb8#8, 0xfa#8, 0x03#8, 0x07#8, 0x2a#8, 0xb9#8, 0x03#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_121 : FnMachBlock :=
  { startOff := 2780,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) },
      { inst := .str .W32 (.gpr 26#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffb4#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 26#5) (.xzr) (.gpr 7#5) .LSL 0 }
    ],
    term := some { inst := .b 0xee4#64 } }

-- Block 121 (%0=x0, %1=x26, %2=x7, %3=x11, %4=x22, %5=x6, %6=x30, %7=x20, %8=x15, %9=x19, %10=x18, %11=x2, %12=x3, %13=x21, %14=x28, %15=x5, %16=x17, %17=x23, %18=x16, %19=x27, %20=x24, %21=x14, %22=x4, %23=x25, %24=x1)
@[expose] def decompress_ir_121 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x24#64) [],  -- %25
      .pure .add64 [25, 0],  -- %26
      .load .W32 false false 0,  -- %27
      .pure (.allocaAddr 0 136) [],  -- %28
      .pure (.const64 0xffffffffffffffb4#64) [],  -- %29
      .pure .add64 [1, 0],  -- %30
      .pure .trunc64to32 [29],  -- %31
      .store .W32 1 0,  -- effect
      .pure (.const32 0x0#32) [],  -- %32
      .pure .trunc64to32 [30],  -- %33
      .pure .or32 [1, 0],  -- %34
      .pure .zext32to64 [7],  -- %35
      .pure .zext32to64 [1]  -- %36
    ],
    term := .jump 264 [33, 1, 36, 0, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12] }

theorem decompress_blk121_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_121 decompress_blk_121 = true := by
  decide +kernel

theorem decompress_blk121_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 121 decompress_blk_121 == some decompress_ir_121) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_122 : List (BitVec 8) :=
  [0x08#8, 0x24#8, 0x40#8, 0xb9#8, 0xa3#8, 0x83#8, 0x1b#8, 0xb8#8, 0xe3#8, 0x03#8, 0x1a#8, 0x2a#8, 0xfa#8, 0x03#8, 0x07#8, 0x2a#8, 0xe7#8, 0x03#8, 0x0b#8, 0x2a#8, 0xd3#8, 0x04#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_122 : FnMachBlock :=
  { startOff := 2796,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) },
      { inst := .str .W32 (.gpr 3#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffb8#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 3#5) (.xzr) (.gpr 26#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 26#5) (.xzr) (.gpr 7#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 7#5) (.xzr) (.gpr 11#5) .LSL 0 }
    ],
    term := some { inst := .b 0x134c#64 } }

-- Block 122 (%0=x0, %1=x3, %2=x26, %3=x7, %4=x11, %5=x24, %6=x21, %7=x18, %8=x25, %9=x27, %10=x17, %11=x20, %12=x28, %13=x23, %14=x2, %15=x16, %16=x22, %17=x6, %18=x30, %19=x15, %20=x19, %21=x5, %22=x14, %23=x4, %24=x1)
@[expose] def decompress_ir_122 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x24#64) [],  -- %25
      .pure .add64 [25, 0],  -- %26
      .load .W32 false false 0,  -- %27
      .pure (.allocaAddr 0 136) [],  -- %28
      .pure (.const64 0xffffffffffffffb8#64) [],  -- %29
      .pure .add64 [1, 0],  -- %30
      .pure .trunc64to32 [29],  -- %31
      .store .W32 1 0,  -- effect
      .pure (.const32 0x0#32) [],  -- %32
      .pure .trunc64to32 [30],  -- %33
      .pure .or32 [1, 0],  -- %34
      .pure (.const32 0x0#32) [],  -- %35
      .pure .trunc64to32 [32],  -- %36
      .pure .or32 [1, 0],  -- %37
      .pure (.const32 0x0#32) [],  -- %38
      .pure .trunc64to32 [34],  -- %39
      .pure .or32 [1, 0],  -- %40
      .pure .zext32to64 [13],  -- %41
      .pure .zext32to64 [1],  -- %42
      .pure .zext32to64 [5],  -- %43
      .pure .zext32to64 [9]  -- %44
    ],
    term := .jump 314 [3, 44, 2, 1, 0, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20] }

theorem decompress_blk122_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_122 decompress_blk_122 = true := by
  decide +kernel

theorem decompress_blk122_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 122 decompress_blk_122 == some decompress_ir_122) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_123 : List (BitVec 8) :=
  [0x20#8, 0xf4#8, 0x81#8, 0x52#8, 0xba#8, 0x43#8, 0x1b#8, 0xb8#8, 0xf5#8, 0x03#8, 0x03#8, 0x2a#8, 0xf9#8, 0xcf#8, 0x05#8, 0x29#8, 0xf3#8, 0x03#8, 0x06#8, 0xaa#8, 0xe5#8, 0x37#8, 0x00#8, 0xb9#8, 0xf8#8, 0x6f#8, 0x03#8, 0x29#8, 0xfb#8, 0x03#8, 0x1c#8, 0xaa#8, 0xfc#8, 0x03#8, 0x0f#8, 0x2a#8, 0xfe#8, 0x87#8, 0x09#8, 0x29#8, 0xf7#8, 0x1f#8, 0x00#8, 0xf9#8, 0xee#8, 0x2b#8, 0x00#8, 0xb9#8, 0xf4#8, 0x4b#8, 0x00#8, 0xb9#8, 0xf4#8, 0x03#8, 0x04#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x40#8, 0xf4#8, 0x81#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xf2#8, 0x03#8, 0x1c#8, 0x2a#8, 0xae#8, 0x07#8, 0x7e#8, 0xa9#8, 0xe3#8, 0x03#8, 0x15#8, 0x2a#8, 0xe2#8, 0x03#8, 0x1b#8, 0xaa#8, 0xe5#8, 0x03#8, 0x14#8, 0xaa#8, 0xf5#8, 0x47#8, 0x43#8, 0x29#8, 0xe4#8, 0x03#8, 0x13#8, 0xaa#8, 0xb3#8, 0x1b#8, 0x7c#8, 0xa9#8, 0xeb#8, 0x7b#8, 0x49#8, 0x29#8, 0xfc#8, 0x6f#8, 0x45#8, 0x29#8, 0xaf#8, 0xd3#8, 0x7a#8, 0x29#8, 0xf0#8, 0x5f#8, 0x46#8, 0x29#8, 0xa7#8, 0x03#8, 0x5f#8, 0xb8#8, 0xf9#8, 0x1f#8, 0x40#8, 0xf9#8, 0xf8#8, 0x53#8, 0x40#8, 0xb9#8, 0xba#8, 0x43#8, 0x5b#8, 0xb8#8, 0xe0#8, 0x03#8, 0x1f#8, 0x2a#8, 0xca#8, 0x08#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_123 : FnMachBlock :=
  { startOff := 2820,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 0#5) 0xfa1#16 0 },
      { inst := .str .W32 (.gpr 26#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffb4#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 21#5) (.xzr) (.gpr 3#5) .LSL 0 },
      { inst := .stp .W32 (.gpr 25#5) (.gpr 19#5) (.Offset (.sp) 0x2c#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 19#5) (.xzr) (.gpr 6#5) .LSL 0 },
      { inst := .str .W32 (.gpr 5#5) (.Offset (.sp) 0x34#64) },
      { inst := .stp .W32 (.gpr 24#5) (.gpr 27#5) (.Offset (.sp) 0x18#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 27#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 28#5) (.xzr) (.gpr 15#5) .LSL 0 },
      { inst := .stp .W32 (.gpr 30#5) (.gpr 1#5) (.Offset (.sp) 0x4c#64) },
      { inst := .str .X64 (.gpr 23#5) (.Offset (.sp) 0x38#64) },
      { inst := .str .W32 (.gpr 14#5) (.Offset (.sp) 0x28#64) },
      { inst := .str .W32 (.gpr 20#5) (.Offset (.sp) 0x48#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 20#5) (.xzr) (.gpr 4#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym "BZ2_bz__AssertH__fail" false) 1 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 0#5) 0xfa2#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym "BZ2_bz__AssertH__fail" false) 1 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 18#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .ldp .W64 false (.gpr 14#5) (.gpr 1#5) (.Offset (.gpr 29#5) 0xffffffffffffffe0#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 3#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 5#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .ldp .W32 false (.gpr 21#5) (.gpr 17#5) (.Offset (.sp) 0x18#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 4#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .ldp .W64 false (.gpr 19#5) (.gpr 6#5) (.Offset (.gpr 29#5) 0xffffffffffffffc0#64) },
      { inst := .ldp .W32 false (.gpr 11#5) (.gpr 30#5) (.Offset (.sp) 0x48#64) },
      { inst := .ldp .W32 false (.gpr 28#5) (.gpr 27#5) (.Offset (.sp) 0x28#64) },
      { inst := .ldp .W32 false (.gpr 15#5) (.gpr 20#5) (.Offset (.gpr 29#5) 0xffffffffffffffd4#64) },
      { inst := .ldp .W32 false (.gpr 16#5) (.gpr 23#5) (.Offset (.sp) 0x30#64) },
      { inst := .ldr .W32 .W32 false (.gpr 7#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff0#64) },
      { inst := .ldr .W64 .X64 false (.gpr 25#5) (.Offset (.sp) 0x38#64) },
      { inst := .ldr .W32 .W32 false (.gpr 24#5) (.Offset (.sp) 0x50#64) },
      { inst := .ldr .W32 .W32 false (.gpr 26#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffb4#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 0#5) (.xzr) (.xzr) .LSL 0 }
    ],
    term := some { inst := .b 0x2328#64 } }

-- Block 123 (%0=x26, %1=x3, %2=x25, %3=x19, %4=x6, %5=x5, %6=x24, %7=x27, %8=x28, %9=x15, %10=x30, %11=x1, %12=x23, %13=x14, %14=x20, %15=x4, %16=x22)
@[expose] def decompress_ir_123 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0xfa1#32) [],  -- %17
      .pure (.allocaAddr 0 136) [],  -- %18
      .pure (.const64 0xffffffffffffffb4#64) [],  -- %19
      .pure .add64 [1, 0],  -- %20
      .pure .trunc64to32 [20],  -- %21
      .store .W32 1 0,  -- effect
      .pure (.const32 0x0#32) [],  -- %22
      .pure .trunc64to32 [21],  -- %23
      .pure .or32 [1, 0],  -- %24
      .pure .trunc64to32 [22],  -- %25
      .pure .zext32to64 [0],  -- %26
      .pure .trunc64to32 [23],  -- %27
      .pure .zext32to64 [0],  -- %28
      .pure (.shl64Imm 32) [0],  -- %29
      .pure .or64 [3, 0],  -- %30
      .pure (.allocaAddr 0 20) [],  -- %31
      .store .X64 0 1,  -- effect
      .pure (.const64 0x0#64) [],  -- %32
      .pure .or64 [0, 28],  -- %33
      .pure (.allocaAddr 0 28) [],  -- %34
      .pure .trunc64to32 [29],  -- %35
      .store .W32 1 0,  -- effect
      .pure .trunc64to32 [29],  -- %36
      .pure .zext32to64 [0],  -- %37
      .pure .trunc64to32 [30],  -- %38
      .pure .zext32to64 [0],  -- %39
      .pure (.shl64Imm 32) [0],  -- %40
      .pure .or64 [3, 0],  -- %41
      .pure (.allocaAddr 0 0) [],  -- %42
      .store .X64 0 1,  -- effect
      .pure (.const64 0x0#64) [],  -- %43
      .pure .or64 [0, 35],  -- %44
      .pure (.const32 0x0#32) [],  -- %45
      .pure .trunc64to32 [36],  -- %46
      .pure .or32 [1, 0],  -- %47
      .pure .trunc64to32 [37],  -- %48
      .pure .zext32to64 [0],  -- %49
      .pure .trunc64to32 [38],  -- %50
      .pure .zext32to64 [0],  -- %51
      .pure (.shl64Imm 32) [0],  -- %52
      .pure .or64 [3, 0],  -- %53
      .pure (.allocaAddr 0 52) [],  -- %54
      .store .X64 0 1,  -- effect
      .pure (.allocaAddr 0 32) [],  -- %55
      .store .X64 0 43,  -- effect
      .pure (.allocaAddr 0 16) [],  -- %56
      .pure .trunc64to32 [43],  -- %57
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 48) [],  -- %58
      .pure .trunc64to32 [44],  -- %59
      .store .W32 1 0,  -- effect
      .pure (.const64 0x0#64) [],  -- %60
      .pure .or64 [0, 45],  -- %61
      .pure .zext32to64 [44],  -- %62
      .call 0 [0] 0,  -- call (void)
      .pure (.const32 0xfa2#32) [],  -- %63
      .pure .zext32to64 [0],  -- %64
      .call 0 [0] 0,  -- call (void)
      .pure (.const32 0x0#32) [],  -- %65
      .pure .or32 [0, 18],  -- %66
      .pure (.allocaAddr 0 136) [],  -- %67
      .pure (.const64 0xffffffffffffffe0#64) [],  -- %68
      .pure .add64 [1, 0],  -- %69
      .loadPair64 0,  -- %70..%71
      .pure (.const32 0x0#32) [],  -- %72
      .pure .or32 [0, 48],  -- %73
      .pure (.const64 0x0#64) [],  -- %74
      .pure .or64 [0, 30],  -- %75
      .pure (.const64 0x0#64) [],  -- %76
      .pure .or64 [0, 15],  -- %77
      .pure (.allocaAddr 0 0) [],  -- %78
      .load .X64 false true 0,  -- %79
      .pure .trunc64to32 [0],  -- %80
      .pure (.lsr64Imm 32) [1],  -- %81
      .pure .trunc64to32 [0],  -- %82
      .pure (.const64 0x0#64) [],  -- %83
      .pure .or64 [0, 50],  -- %84
      .pure (.allocaAddr 0 136) [],  -- %85
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %86
      .pure .add64 [1, 0],  -- %87
      .loadPair64 0,  -- %88..%89
      .pure (.allocaAddr 0 48) [],  -- %90
      .load .X64 false true 0,  -- %91
      .pure .trunc64to32 [0],  -- %92
      .pure (.lsr64Imm 32) [1],  -- %93
      .pure .trunc64to32 [0],  -- %94
      .pure (.allocaAddr 0 16) [],  -- %95
      .load .X64 false true 0,  -- %96
      .pure .trunc64to32 [0],  -- %97
      .pure (.lsr64Imm 32) [1],  -- %98
      .pure .trunc64to32 [0],  -- %99
      .pure (.allocaAddr 0 136) [],  -- %100
      .pure (.const64 0xffffffffffffffd4#64) [],  -- %101
      .pure .add64 [1, 0],  -- %102
      .load .X64 false true 0,  -- %103
      .pure .trunc64to32 [0],  -- %104
      .pure (.lsr64Imm 32) [1],  -- %105
      .pure .trunc64to32 [0],  -- %106
      .pure (.allocaAddr 0 24) [],  -- %107
      .load .X64 false true 0,  -- %108
      .pure .trunc64to32 [0],  -- %109
      .pure (.lsr64Imm 32) [1],  -- %110
      .pure .trunc64to32 [0],  -- %111
      .pure (.allocaAddr 0 136) [],  -- %112
      .pure (.const64 0xfffffffffffffff0#64) [],  -- %113
      .pure .add64 [1, 0],  -- %114
      .load .W32 false false 0,  -- %115
      .pure (.allocaAddr 0 32) [],  -- %116
      .load .X64 false true 0,  -- %117
      .pure (.allocaAddr 0 56) [],  -- %118
      .load .W32 false false 0,  -- %119
      .pure (.allocaAddr 0 136) [],  -- %120
      .pure (.const64 0xffffffffffffffb4#64) [],  -- %121
      .pure .add64 [1, 0],  -- %122
      .load .W32 false false 0,  -- %123
      .pure (.const32 0x0#32) [],  -- %124
      .pure (.const32 0x0#32) [],  -- %125
      .pure .or32 [1, 0],  -- %126
      .pure .zext32to64 [32],  -- %127
      .pure .zext32to64 [21],  -- %128
      .pure .zext32to64 [36],  -- %129
      .pure .zext32to64 [25],  -- %130
      .pure .zext32to64 [64],  -- %131
      .pure .zext32to64 [58],  -- %132
      .pure .zext32to64 [52],  -- %133
      .pure .zext32to64 [36],  -- %134
      .pure .zext32to64 [52],  -- %135
      .pure .zext32to64 [24],  -- %136
      .pure .zext32to64 [21],  -- %137
      .pure .zext32to64 [28],  -- %138
      .pure .zext32to64 [39],  -- %139
      .pure .zext32to64 [20],  -- %140
      .pure .zext32to64 [17],  -- %141
      .pure .zext32to64 [15]  -- %142
    ],
    term := .jump 475 [126, 53, 15, 14, 13, 12, 54, 11, 67, 10, 9, 8, 65, 7, 6, 5, 4, 3, 2, 1, 72, 58, 25, 71, 0] }

theorem decompress_blk123_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_123 decompress_blk_123 = true := by
  decide +kernel

theorem decompress_blk123_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 123 decompress_blk_123 == some decompress_ir_123) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_124 : List (BitVec 8) :=
  [0xa9#8, 0x0a#8, 0x40#8, 0xb9#8, 0x29#8, 0x05#8, 0x00#8, 0x51#8, 0x04#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_124 : FnMachBlock :=
  { startOff := 2960,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.Offset (.gpr 21#5) 0x8#64) },
      { inst := .addSubImm .W32 .SUB (.gpr 9#5) (.gpr 9#5) 1#12 false }
    ],
    term := some { inst := .b 0x10#64 } }

-- Block 124 (%0=x21, %1=x0, %2=x8, %3=x27, %4=x24, %5=x15, %6=x25, %7=x28, %8=x20, %9=x14, %10=x19, %11=x23, %12=x26, %13=x5, %14=x30, %15=x1, %16=x3, %17=x4, %18=x6, %19=x22)
@[expose] def decompress_ir_124 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x8#64) [],  -- %20
      .pure .add64 [20, 0],  -- %21
      .load .W32 false false 0,  -- %22
      .pure (.const32 0x1#32) [],  -- %23
      .pure .sub32 [1, 0],  -- %24
      .pure .zext32to64 [0]  -- %25
    ],
    term := .jump 126 [0, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6] }

theorem decompress_blk124_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_124 decompress_blk_124 = true := by
  decide +kernel

theorem decompress_blk124_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 124 decompress_blk_124 == some decompress_ir_124) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_125 : List (BitVec 8) :=
  [0x08#8, 0x21#8, 0x00#8, 0x31#8, 0x29#8, 0x05#8, 0x00#8, 0x51#8, 0x85#8, 0xf8#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_125 : FnMachBlock :=
  { startOff := 2972,
    insts := [
      { inst := .addSubImm .W32 .ADDS (.gpr 8#5) (.gpr 8#5) 8#12 false },
      { inst := .addSubImm .W32 .SUB (.gpr 9#5) (.gpr 9#5) 1#12 false }
    ],
    term := some { inst := .bCond .PL 0xffffffffffffff10#64 } }

-- Block 125 (%0=x8, %1=x9, %2=x10, %3=x0, %4=x26, %5=x23, %6=x21, %7=x14, %8=x19, %9=x28, %10=x5, %11=x15, %12=x30, %13=x1, %14=x3, %15=x4, %16=x6, %17=x27, %18=x20, %19=x24, %20=x25, %21=x22)
@[expose] def decompress_ir_125 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [21],  -- %22
      .pure (.const32 0x8#32) [],  -- %23
      .pure .add32 [1, 0],  -- %24
      .pure .addFlags32 [2, 1],  -- %25
      .pure .trunc64to32 [24],  -- %26
      .pure (.const32 0x1#32) [],  -- %27
      .pure .sub32 [1, 0],  -- %28
      .pure .zext32to64 [4],  -- %29
      .pure .zext32to64 [1],  -- %30
      .pure .zext32to64 [6]  -- %31
    ],
    term := .condBr (.flags .PL 6) 118 [29, 2, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10] 126 [1, 25, 28, 0, 14, 12, 20, 11, 22, 13, 24, 23, 26, 27, 21, 19, 18, 17, 16, 15, 10] }

theorem decompress_blk125_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_125 decompress_blk_125 = true := by
  decide +kernel

theorem decompress_blk125_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 125 decompress_blk_125 == some decompress_ir_125) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_126 : List (BitVec 8) :=
  [0x3f#8, 0x05#8, 0x00#8, 0x31#8, 0x20#8, 0x1a#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_126 : FnMachBlock :=
  { startOff := 2984,
    insts := [
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 9#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0x344#64 } }

-- Block 126 (%0=x9, %1=x21, %2=x0, %3=x8, %4=x27, %5=x24, %6=x15, %7=x25, %8=x28, %9=x20, %10=x14, %11=x19, %12=x23, %13=x26, %14=x5, %15=x30, %16=x1, %17=x3, %18=x4, %19=x6, %20=x22)
@[expose] def decompress_ir_126 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [20],  -- %21
      .pure (.const32 0x1#32) [],  -- %22
      .pure .add32 [1, 0],  -- %23
      .pure .addFlags32 [2, 1]  -- %24
    ],
    term := .condBr (.flags .EQ 0) 158 [20, 19, 18, 17, 16, 15, 14, 13, 12, 10, 6, 5, 8, 4, 9, 7, 11] 127 [23, 22, 21, 24, 11, 12, 14, 13, 16, 10, 18, 9, 8, 7, 6, 5, 20, 15, 19, 17, 4] }

theorem decompress_blk126_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_126 decompress_blk_126 = true := by
  decide +kernel

theorem decompress_blk126_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 126 decompress_blk_126 == some decompress_ir_126) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_127 : List (BitVec 8) :=
  [0xab#8, 0x02#8, 0x40#8, 0xf9#8, 0x0a#8, 0x20#8, 0x40#8, 0xb9#8, 0x6c#8, 0x15#8, 0x40#8, 0x38#8, 0xab#8, 0x02#8, 0x00#8, 0xf9#8, 0x0b#8, 0x41#8, 0x00#8, 0x11#8, 0x8a#8, 0x21#8, 0x0a#8, 0x2a#8, 0xac#8, 0x0e#8, 0x40#8, 0xb9#8, 0x0a#8, 0x2c#8, 0x04#8, 0x29#8, 0x8b#8, 0x05#8, 0x00#8, 0x31#8, 0xa9#8, 0x2e#8, 0x01#8, 0x29#8, 0x23#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_127 : FnMachBlock :=
  { startOff := 2992,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 11#5) (.Offset (.gpr 21#5) 0x0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 0#5) 0x20#64) },
      { inst := .ldr .W32 .B8 false (.gpr 12#5) (.PostIndex (.gpr 11#5) 0x1#64) },
      { inst := .str .X64 (.gpr 11#5) (.Offset (.gpr 21#5) 0x0#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 11#5) (.gpr 8#5) 16#12 false },
      { inst := .logicalShift .W32 .ORR (.gpr 10#5) (.gpr 12#5) (.gpr 10#5) .LSL 8 },
      { inst := .ldr .W32 .W32 false (.gpr 12#5) (.Offset (.gpr 21#5) 0xc#64) },
      { inst := .stp .W32 (.gpr 10#5) (.gpr 11#5) (.Offset (.gpr 0#5) 0x20#64) },
      { inst := .addSubImm .W32 .ADDS (.gpr 11#5) (.gpr 12#5) 1#12 false },
      { inst := .stp .W32 (.gpr 9#5) (.gpr 11#5) (.Offset (.gpr 21#5) 0x8#64) }
    ],
    term := some { inst := .bCond .CC 0xffffffffffffffc4#64 } }

-- Block 127 (%0=x21, %1=x0, %2=x8, %3=x9, %4=x26, %5=x23, %6=x14, %7=x19, %8=x28, %9=x5, %10=x15, %11=x30, %12=x1, %13=x3, %14=x4, %15=x6, %16=x27, %17=x20, %18=x24, %19=x25, %20=x22)
@[expose] def decompress_ir_127 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .X64 false true 20,  -- %21
      .pure (.const64 0x20#64) [],  -- %22
      .pure .add64 [21, 0],  -- %23
      .load .W32 false false 0,  -- %24
      .pure (.const64 0x1#64) [],  -- %25
      .pure .add64 [4, 0],  -- %26
      .load .B8 false false 5,  -- %27
      .store .X64 27 1,  -- effect
      .pure .trunc64to32 [25],  -- %28
      .pure (.const32 0x10#32) [],  -- %29
      .pure .add32 [1, 0],  -- %30
      .pure (.shl32Imm 8) [6],  -- %31
      .pure .or32 [4, 0],  -- %32
      .pure (.const64 0xc#64) [],  -- %33
      .pure .add64 [33, 0],  -- %34
      .load .W32 false false 0,  -- %35
      .pure .zext32to64 [3],  -- %36
      .pure .zext32to64 [6],  -- %37
      .pure (.shl64Imm 32) [0],  -- %38
      .pure .or64 [2, 0],  -- %39
      .pure (.const64 0x20#64) [],  -- %40
      .pure .add64 [39, 0],  -- %41
      .store .X64 0 2,  -- effect
      .pure (.const32 0x1#32) [],  -- %42
      .pure .add32 [7, 0],  -- %43
      .pure .addFlags32 [8, 1],  -- %44
      .pure .trunc64to32 [41],  -- %45
      .pure .zext32to64 [0],  -- %46
      .pure .zext32to64 [3],  -- %47
      .pure (.shl64Imm 32) [0],  -- %48
      .pure .or64 [2, 0],  -- %49
      .pure (.const64 0x8#64) [],  -- %50
      .pure .add64 [50, 0],  -- %51
      .store .X64 0 2,  -- effect
      .pure .zext32to64 [19],  -- %52
      .pure .zext32to64 [20]  -- %53
    ],
    term := .condBr (.flags .CC 9) 125 [51, 50, 1, 52, 49, 48, 53, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33] 128 [53, 51, 50, 0, 52, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33] }

theorem decompress_blk127_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_127 decompress_blk_127 = true := by
  decide +kernel

theorem decompress_blk127_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 127 decompress_blk_127 == some decompress_ir_127) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_128 : List (BitVec 8) :=
  [0xab#8, 0x12#8, 0x40#8, 0xb9#8, 0x6b#8, 0x05#8, 0x00#8, 0x11#8, 0xab#8, 0x12#8, 0x00#8, 0xb9#8, 0xed#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_128 : FnMachBlock :=
  { startOff := 3036,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.gpr 21#5) 0x10#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 11#5) (.gpr 11#5) 1#12 false },
      { inst := .str .W32 (.gpr 11#5) (.Offset (.gpr 21#5) 0x10#64) }
    ],
    term := some { inst := .b 0xffffffffffffffb4#64 } }

-- Block 128 (%0=x21, %1=x8, %2=x9, %3=x10, %4=x0, %5=x26, %6=x23, %7=x14, %8=x19, %9=x28, %10=x5, %11=x15, %12=x30, %13=x1, %14=x3, %15=x4, %16=x6, %17=x27, %18=x20, %19=x24, %20=x25, %21=x22)
@[expose] def decompress_ir_128 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x10#64) [],  -- %22
      .pure .add64 [22, 0],  -- %23
      .load .W32 false false 0,  -- %24
      .pure (.const32 0x1#32) [],  -- %25
      .pure .add32 [1, 0],  -- %26
      .pure (.const64 0x10#64) [],  -- %27
      .pure .add64 [27, 0],  -- %28
      .store .W32 0 2  -- effect
    ],
    term := .jump 125 [27, 26, 25, 24, 23, 22, 28, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7] }

theorem decompress_blk128_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_128 decompress_blk_128 = true := by
  decide +kernel

theorem decompress_blk128_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 128 decompress_blk_128 == some decompress_ir_128) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_129 : List (BitVec 8) :=
  [0xa9#8, 0x0a#8, 0x40#8, 0xb9#8, 0x29#8, 0x05#8, 0x00#8, 0x51#8, 0x04#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_129 : FnMachBlock :=
  { startOff := 3052,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.Offset (.gpr 21#5) 0x8#64) },
      { inst := .addSubImm .W32 .SUB (.gpr 9#5) (.gpr 9#5) 1#12 false }
    ],
    term := some { inst := .b 0x10#64 } }

-- Block 129 (%0=x21, %1=x0, %2=x8, %3=x27, %4=x24, %5=x15, %6=x25, %7=x28, %8=x20, %9=x14, %10=x19, %11=x23, %12=x5, %13=x4, %14=x6, %15=x1, %16=x22, %17=x30, %18=x3, %19=x26)
@[expose] def decompress_ir_129 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x8#64) [],  -- %20
      .pure .add64 [20, 0],  -- %21
      .load .W32 false false 0,  -- %22
      .pure (.const32 0x1#32) [],  -- %23
      .pure .sub32 [1, 0],  -- %24
      .pure .zext32to64 [0]  -- %25
    ],
    term := .jump 131 [0, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6] }

theorem decompress_blk129_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_129 decompress_blk_129 = true := by
  decide +kernel

theorem decompress_blk129_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 129 decompress_blk_129 == some decompress_ir_129) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_130 : List (BitVec 8) :=
  [0x08#8, 0x21#8, 0x00#8, 0x31#8, 0x29#8, 0x05#8, 0x00#8, 0x51#8, 0x65#8, 0xf4#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_130 : FnMachBlock :=
  { startOff := 3064,
    insts := [
      { inst := .addSubImm .W32 .ADDS (.gpr 8#5) (.gpr 8#5) 8#12 false },
      { inst := .addSubImm .W32 .SUB (.gpr 9#5) (.gpr 9#5) 1#12 false }
    ],
    term := some { inst := .bCond .PL 0xfffffffffffffe8c#64 } }

-- Block 130 (%0=x8, %1=x9, %2=x10, %3=x0, %4=x21, %5=x27, %6=x24, %7=x15, %8=x25, %9=x28, %10=x20, %11=x14, %12=x19, %13=x23, %14=x26, %15=x5, %16=x30, %17=x1, %18=x3, %19=x4, %20=x6, %21=x22)
@[expose] def decompress_ir_130 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [21],  -- %22
      .pure (.const32 0x8#32) [],  -- %23
      .pure .add32 [1, 0],  -- %24
      .pure .addFlags32 [2, 1],  -- %25
      .pure .trunc64to32 [24],  -- %26
      .pure (.const32 0x1#32) [],  -- %27
      .pure .sub32 [1, 0],  -- %28
      .pure .zext32to64 [4],  -- %29
      .pure .zext32to64 [1],  -- %30
      .pure .zext32to64 [6]  -- %31
    ],
    term := .condBr (.flags .PL 6) 115 [29, 2, 28, 26, 27, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10] 131 [1, 27, 28, 0, 26, 25, 24, 23, 22, 21, 20, 19, 18, 16, 12, 11, 14, 10, 15, 13, 17] }

theorem decompress_blk130_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_130 decompress_blk_130 = true := by
  decide +kernel

theorem decompress_blk130_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 130 decompress_blk_130 == some decompress_ir_130) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_131 : List (BitVec 8) :=
  [0x3f#8, 0x05#8, 0x00#8, 0x31#8, 0x40#8, 0x17#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_131 : FnMachBlock :=
  { startOff := 3076,
    insts := [
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 9#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0x2e8#64 } }

-- Block 131 (%0=x9, %1=x21, %2=x0, %3=x8, %4=x27, %5=x24, %6=x15, %7=x25, %8=x28, %9=x20, %10=x14, %11=x19, %12=x23, %13=x5, %14=x4, %15=x6, %16=x1, %17=x22, %18=x30, %19=x3, %20=x26)
@[expose] def decompress_ir_131 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [20],  -- %21
      .pure (.const32 0x1#32) [],  -- %22
      .pure .add32 [1, 0],  -- %23
      .pure .addFlags32 [2, 1]  -- %24
    ],
    term := .condBr (.flags .EQ 0) 158 [20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] 132 [23, 22, 21, 24, 20, 19, 18, 17, 16, 15, 14, 13, 12, 4, 11, 6, 8, 5, 10, 9, 7] }

theorem decompress_blk131_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_131 decompress_blk_131 = true := by
  decide +kernel

theorem decompress_blk131_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 131 decompress_blk_131 == some decompress_ir_131) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_132 : List (BitVec 8) :=
  [0xab#8, 0x02#8, 0x40#8, 0xf9#8, 0x0a#8, 0x20#8, 0x40#8, 0xb9#8, 0x6c#8, 0x15#8, 0x40#8, 0x38#8, 0xab#8, 0x02#8, 0x00#8, 0xf9#8, 0x0b#8, 0x41#8, 0x00#8, 0x11#8, 0x8a#8, 0x21#8, 0x0a#8, 0x2a#8, 0xac#8, 0x0e#8, 0x40#8, 0xb9#8, 0x0a#8, 0x2c#8, 0x04#8, 0x29#8, 0x8b#8, 0x05#8, 0x00#8, 0x31#8, 0xa9#8, 0x2e#8, 0x01#8, 0x29#8, 0x23#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_132 : FnMachBlock :=
  { startOff := 3084,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 11#5) (.Offset (.gpr 21#5) 0x0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 0#5) 0x20#64) },
      { inst := .ldr .W32 .B8 false (.gpr 12#5) (.PostIndex (.gpr 11#5) 0x1#64) },
      { inst := .str .X64 (.gpr 11#5) (.Offset (.gpr 21#5) 0x0#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 11#5) (.gpr 8#5) 16#12 false },
      { inst := .logicalShift .W32 .ORR (.gpr 10#5) (.gpr 12#5) (.gpr 10#5) .LSL 8 },
      { inst := .ldr .W32 .W32 false (.gpr 12#5) (.Offset (.gpr 21#5) 0xc#64) },
      { inst := .stp .W32 (.gpr 10#5) (.gpr 11#5) (.Offset (.gpr 0#5) 0x20#64) },
      { inst := .addSubImm .W32 .ADDS (.gpr 11#5) (.gpr 12#5) 1#12 false },
      { inst := .stp .W32 (.gpr 9#5) (.gpr 11#5) (.Offset (.gpr 21#5) 0x8#64) }
    ],
    term := some { inst := .bCond .CC 0xffffffffffffffc4#64 } }

-- Block 132 (%0=x21, %1=x0, %2=x8, %3=x9, %4=x27, %5=x24, %6=x15, %7=x25, %8=x28, %9=x20, %10=x14, %11=x19, %12=x23, %13=x26, %14=x5, %15=x30, %16=x1, %17=x3, %18=x4, %19=x6, %20=x22)
@[expose] def decompress_ir_132 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .X64 false true 20,  -- %21
      .pure (.const64 0x20#64) [],  -- %22
      .pure .add64 [21, 0],  -- %23
      .load .W32 false false 0,  -- %24
      .pure (.const64 0x1#64) [],  -- %25
      .pure .add64 [4, 0],  -- %26
      .load .B8 false false 5,  -- %27
      .store .X64 27 1,  -- effect
      .pure .trunc64to32 [25],  -- %28
      .pure (.const32 0x10#32) [],  -- %29
      .pure .add32 [1, 0],  -- %30
      .pure (.shl32Imm 8) [6],  -- %31
      .pure .or32 [4, 0],  -- %32
      .pure (.const64 0xc#64) [],  -- %33
      .pure .add64 [33, 0],  -- %34
      .load .W32 false false 0,  -- %35
      .pure .zext32to64 [3],  -- %36
      .pure .zext32to64 [6],  -- %37
      .pure (.shl64Imm 32) [0],  -- %38
      .pure .or64 [2, 0],  -- %39
      .pure (.const64 0x20#64) [],  -- %40
      .pure .add64 [39, 0],  -- %41
      .store .X64 0 2,  -- effect
      .pure (.const32 0x1#32) [],  -- %42
      .pure .add32 [7, 0],  -- %43
      .pure .addFlags32 [8, 1],  -- %44
      .pure .trunc64to32 [41],  -- %45
      .pure .zext32to64 [0],  -- %46
      .pure .zext32to64 [3],  -- %47
      .pure (.shl64Imm 32) [0],  -- %48
      .pure .or64 [2, 0],  -- %49
      .pure (.const64 0x8#64) [],  -- %50
      .pure .add64 [50, 0],  -- %51
      .store .X64 0 2,  -- effect
      .pure .zext32to64 [19],  -- %52
      .pure .zext32to64 [20]  -- %53
    ],
    term := .condBr (.flags .CC 9) 130 [51, 50, 1, 52, 53, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33] 133 [53, 51, 50, 0, 52, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33] }

theorem decompress_blk132_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_132 decompress_blk_132 = true := by
  decide +kernel

theorem decompress_blk132_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 132 decompress_blk_132 == some decompress_ir_132) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_133 : List (BitVec 8) :=
  [0xab#8, 0x12#8, 0x40#8, 0xb9#8, 0x6b#8, 0x05#8, 0x00#8, 0x11#8, 0xab#8, 0x12#8, 0x00#8, 0xb9#8, 0xed#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_133 : FnMachBlock :=
  { startOff := 3128,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.gpr 21#5) 0x10#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 11#5) (.gpr 11#5) 1#12 false },
      { inst := .str .W32 (.gpr 11#5) (.Offset (.gpr 21#5) 0x10#64) }
    ],
    term := some { inst := .b 0xffffffffffffffb4#64 } }

-- Block 133 (%0=x21, %1=x8, %2=x9, %3=x10, %4=x0, %5=x27, %6=x24, %7=x15, %8=x25, %9=x28, %10=x20, %11=x14, %12=x19, %13=x23, %14=x26, %15=x5, %16=x30, %17=x1, %18=x3, %19=x4, %20=x6, %21=x22)
@[expose] def decompress_ir_133 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x10#64) [],  -- %22
      .pure .add64 [22, 0],  -- %23
      .load .W32 false false 0,  -- %24
      .pure (.const32 0x1#32) [],  -- %25
      .pure .add32 [1, 0],  -- %26
      .pure (.const64 0x10#64) [],  -- %27
      .pure .add64 [27, 0],  -- %28
      .store .W32 0 2  -- effect
    ],
    term := .jump 130 [27, 26, 25, 24, 28, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7] }

theorem decompress_blk133_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_133 decompress_blk_133 = true := by
  decide +kernel

theorem decompress_blk133_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 133 decompress_blk_133 == some decompress_ir_133) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_134 : List (BitVec 8) :=
  [0x09#8, 0x00#8, 0x40#8, 0xf9#8, 0xf1#8, 0x03#8, 0x1b#8, 0x2a#8, 0xf5#8, 0x03#8, 0x18#8, 0x2a#8, 0xf2#8, 0x03#8, 0x0f#8, 0x2a#8, 0xfb#8, 0x03#8, 0x19#8, 0x2a#8, 0xf0#8, 0x03#8, 0x13#8, 0x2a#8, 0x2a#8, 0x09#8, 0x40#8, 0xb9#8, 0xe2#8, 0x03#8, 0x1c#8, 0xaa#8, 0xfa#8, 0x03#8, 0x14#8, 0x2a#8, 0xfc#8, 0x03#8, 0x0e#8, 0x2a#8, 0xf9#8, 0x03#8, 0x17#8, 0xaa#8, 0xf7#8, 0x03#8, 0x05#8, 0x2a#8, 0xaf#8, 0xd3#8, 0x7a#8, 0x29#8, 0xe5#8, 0x03#8, 0x04#8, 0xaa#8, 0xe4#8, 0x03#8, 0x06#8, 0xaa#8, 0xf8#8, 0x03#8, 0x01#8, 0x2a#8, 0xb3#8, 0x1b#8, 0x7c#8, 0xa9#8, 0x4a#8, 0x05#8, 0x00#8, 0x51#8, 0xae#8, 0x07#8, 0x7e#8, 0xa9#8, 0x05#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_134 : FnMachBlock :=
  { startOff := 3144,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 17#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 21#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 18#5) (.xzr) (.gpr 15#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 27#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 16#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 9#5) 0x8#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 26#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 28#5) (.xzr) (.gpr 14#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 25#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 23#5) (.xzr) (.gpr 5#5) .LSL 0 },
      { inst := .ldp .W32 false (.gpr 15#5) (.gpr 20#5) (.Offset (.gpr 29#5) 0xffffffffffffffd4#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 5#5) (.xzr) (.gpr 4#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 4#5) (.xzr) (.gpr 6#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 24#5) (.xzr) (.gpr 1#5) .LSL 0 },
      { inst := .ldp .W64 false (.gpr 19#5) (.gpr 6#5) (.Offset (.gpr 29#5) 0xffffffffffffffc0#64) },
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 10#5) 1#12 false },
      { inst := .ldp .W64 false (.gpr 14#5) (.gpr 1#5) (.Offset (.gpr 29#5) 0xffffffffffffffe0#64) }
    ],
    term := some { inst := .b 0x14#64 } }

-- Block 134 (%0=x0, %1=x27, %2=x24, %3=x15, %4=x25, %5=x19, %6=x28, %7=x20, %8=x14, %9=x23, %10=x5, %11=x4, %12=x6, %13=x1, %14=x8, %15=x7, %16=x22, %17=x30, %18=x3)
@[expose] def decompress_ir_134 : BasicBlock :=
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
      .pure (.const32 0x0#32) [],  -- %29
      .pure .trunc64to32 [25],  -- %30
      .pure .or32 [1, 0],  -- %31
      .pure (.const32 0x0#32) [],  -- %32
      .pure .trunc64to32 [27],  -- %33
      .pure .or32 [1, 0],  -- %34
      .pure (.const64 0x8#64) [],  -- %35
      .pure .add64 [16, 0],  -- %36
      .load .W32 false false 0,  -- %37
      .pure (.const64 0x0#64) [],  -- %38
      .pure .or64 [0, 32],  -- %39
      .pure (.const32 0x0#32) [],  -- %40
      .pure .trunc64to32 [33],  -- %41
      .pure .or32 [1, 0],  -- %42
      .pure (.const32 0x0#32) [],  -- %43
      .pure .trunc64to32 [35],  -- %44
      .pure .or32 [1, 0],  -- %45
      .pure (.const64 0x0#64) [],  -- %46
      .pure .or64 [0, 37],  -- %47
      .pure (.const32 0x0#32) [],  -- %48
      .pure .trunc64to32 [38],  -- %49
      .pure .or32 [1, 0],  -- %50
      .pure (.allocaAddr 0 136) [],  -- %51
      .pure (.const64 0xffffffffffffffd4#64) [],  -- %52
      .pure .add64 [1, 0],  -- %53
      .load .X64 false true 0,  -- %54
      .pure .trunc64to32 [0],  -- %55
      .pure (.lsr64Imm 32) [1],  -- %56
      .pure .trunc64to32 [0],  -- %57
      .pure (.const64 0x0#64) [],  -- %58
      .pure .or64 [0, 47],  -- %59
      .pure (.const64 0x0#64) [],  -- %60
      .pure .or64 [0, 48],  -- %61
      .pure (.const32 0x0#32) [],  -- %62
      .pure .trunc64to32 [49],  -- %63
      .pure .or32 [1, 0],  -- %64
      .pure (.allocaAddr 0 136) [],  -- %65
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %66
      .pure .add64 [1, 0],  -- %67
      .loadPair64 0,  -- %68..%69
      .pure (.const32 0x1#32) [],  -- %70
      .pure .sub32 [33, 0],  -- %71
      .pure (.allocaAddr 0 136) [],  -- %72
      .pure (.const64 0xffffffffffffffe0#64) [],  -- %73
      .pure .add64 [1, 0],  -- %74
      .loadPair64 0,  -- %75..%76
      .pure .zext32to64 [5],  -- %77
      .pure .zext32to64 [35],  -- %78
      .pure .zext32to64 [21],  -- %79
      .pure .zext32to64 [24],  -- %80
      .pure .zext32to64 [52],  -- %81
      .pure .zext32to64 [56],  -- %82
      .pure .zext32to64 [37],  -- %83
      .pure .zext32to64 [61],  -- %84
      .pure .zext32to64 [34],  -- %85
      .pure .zext32to64 [51],  -- %86
      .pure .zext32to64 [55],  -- %87
      .pure .zext32to64 [23]  -- %88
    ],
    term := .jump 136 [11, 69, 88, 74, 10, 73, 72, 19, 71, 9, 8, 20, 7, 49, 70, 6, 5, 29, 4, 3, 2, 1, 0, 13, 27, 41, 12] }

theorem decompress_blk134_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_134 decompress_blk_134 = true := by
  decide +kernel

theorem decompress_blk134_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 134 decompress_blk_134 == some decompress_ir_134) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_135 : List (BitVec 8) :=
  [0x0c#8, 0x21#8, 0x00#8, 0x51#8, 0x4a#8, 0x05#8, 0x00#8, 0x51#8, 0x9f#8, 0x19#8, 0x00#8, 0x71#8, 0x8c#8, 0xe3#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_135 : FnMachBlock :=
  { startOff := 3224,
    insts := [
      { inst := .addSubImm .W32 .SUB (.gpr 12#5) (.gpr 8#5) 8#12 false },
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 10#5) 1#12 false },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 12#5) 6#12 false }
    ],
    term := some { inst := .bCond .GT 0xfffffffffffffc70#64 } }

-- Block 135 (%0=x8, %1=x10, %2=x11, %3=x0, %4=x16, %5=x24, %6=x15, %7=x28, %8=x27, %9=x7, %10=x23, %11=x4, %12=x18, %13=x1, %14=x5, %15=x9, %16=x17, %17=x20, %18=x26, %19=x22, %20=x6, %21=x30, %22=x19, %23=x2, %24=x3, %25=x21, %26=x14, %27=x25)
@[expose] def decompress_ir_135 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [27],  -- %28
      .pure (.const32 0x8#32) [],  -- %29
      .pure .sub32 [1, 0],  -- %30
      .pure .trunc64to32 [29],  -- %31
      .pure (.const32 0x1#32) [],  -- %32
      .pure .sub32 [1, 0],  -- %33
      .pure (.const32 0x6#32) [],  -- %34
      .pure .sub32 [4, 0],  -- %35
      .pure .subFlags32 [5, 1],  -- %36
      .pure .zext32to64 [3]  -- %37
    ],
    term := .condBr (.flags .GT 1) 88 [37, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 21, 20, 19, 18, 17, 16, 14, 13, 12, 11, 10] 136 [0, 22, 34, 37, 19, 28, 18, 17, 16, 20, 31, 15, 25, 14, 13, 12, 30, 23, 21, 27, 33, 29, 32, 11, 26, 10, 24] }

theorem decompress_blk135_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_135 decompress_blk_135 = true := by
  decide +kernel

theorem decompress_blk135_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 135 decompress_blk_135 == some decompress_ir_135) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_136 : List (BitVec 8) :=
  [0x5f#8, 0x05#8, 0x00#8, 0x31#8, 0xa0#8, 0x12#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_136 : FnMachBlock :=
  { startOff := 3240,
    insts := [
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0x254#64 } }

-- Block 136 (%0=x10, %1=x9, %2=x0, %3=x8, %4=x26, %5=x7, %6=x22, %7=x6, %8=x30, %9=x20, %10=x15, %11=x19, %12=x18, %13=x2, %14=x3, %15=x21, %16=x28, %17=x5, %18=x17, %19=x23, %20=x16, %21=x27, %22=x24, %23=x14, %24=x4, %25=x25, %26=x1)
@[expose] def decompress_ir_136 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [26],  -- %27
      .pure (.const32 0x1#32) [],  -- %28
      .pure .add32 [1, 0],  -- %29
      .pure .addFlags32 [2, 1]  -- %30
    ],
    term := .condBr (.flags .EQ 0) 160 [26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] 137 [29, 28, 27, 30, 10, 8, 20, 14, 9, 25, 11, 6, 18, 4, 13, 12, 21, 26, 24, 23, 22, 19, 17, 16, 15, 7, 5] }

theorem decompress_blk136_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_136 decompress_blk_136 = true := by
  decide +kernel

theorem decompress_blk136_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 136 decompress_blk_136 == some decompress_ir_136) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_137 : List (BitVec 8) :=
  [0x2c#8, 0x01#8, 0x40#8, 0xf9#8, 0x0b#8, 0x20#8, 0x40#8, 0xb9#8, 0x08#8, 0x21#8, 0x00#8, 0x11#8, 0x8d#8, 0x15#8, 0x40#8, 0x38#8, 0x2c#8, 0x01#8, 0x00#8, 0xf9#8, 0x2c#8, 0x0d#8, 0x40#8, 0xb9#8, 0xab#8, 0x21#8, 0x0b#8, 0x2a#8, 0x8c#8, 0x05#8, 0x00#8, 0x31#8, 0x0b#8, 0x20#8, 0x04#8, 0x29#8, 0x2a#8, 0x31#8, 0x01#8, 0x29#8, 0x03#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_137 : FnMachBlock :=
  { startOff := 3248,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 12#5) (.Offset (.gpr 9#5) 0x0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.gpr 0#5) 0x20#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 8#5) 8#12 false },
      { inst := .ldr .W32 .B8 false (.gpr 13#5) (.PostIndex (.gpr 12#5) 0x1#64) },
      { inst := .str .X64 (.gpr 12#5) (.Offset (.gpr 9#5) 0x0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 12#5) (.Offset (.gpr 9#5) 0xc#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.gpr 13#5) (.gpr 11#5) .LSL 8 },
      { inst := .addSubImm .W32 .ADDS (.gpr 12#5) (.gpr 12#5) 1#12 false },
      { inst := .stp .W32 (.gpr 11#5) (.gpr 8#5) (.Offset (.gpr 0#5) 0x20#64) },
      { inst := .stp .W32 (.gpr 10#5) (.gpr 12#5) (.Offset (.gpr 9#5) 0x8#64) }
    ],
    term := some { inst := .bCond .CC 0xffffffffffffffc0#64 } }

-- Block 137 (%0=x9, %1=x0, %2=x8, %3=x10, %4=x16, %5=x24, %6=x15, %7=x28, %8=x27, %9=x7, %10=x23, %11=x4, %12=x18, %13=x1, %14=x5, %15=x17, %16=x20, %17=x26, %18=x22, %19=x6, %20=x30, %21=x19, %22=x2, %23=x3, %24=x21, %25=x14, %26=x25)
@[expose] def decompress_ir_137 : BasicBlock :=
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
    term := .condBr (.flags .CC 17) 135 [3, 58, 2, 60, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 61, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35] 138 [61, 1, 58, 0, 60, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35] }

theorem decompress_blk137_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_137 decompress_blk_137 = true := by
  decide +kernel

theorem decompress_blk137_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 137 decompress_blk_137 == some decompress_ir_137) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_138 : List (BitVec 8) :=
  [0x2c#8, 0x11#8, 0x40#8, 0xb9#8, 0x8c#8, 0x05#8, 0x00#8, 0x11#8, 0x2c#8, 0x11#8, 0x00#8, 0xb9#8, 0xec#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_138 : FnMachBlock :=
  { startOff := 3292,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 12#5) (.gpr 12#5) 1#12 false },
      { inst := .str .W32 (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) }
    ],
    term := some { inst := .b 0xffffffffffffffb0#64 } }

-- Block 138 (%0=x9, %1=x8, %2=x10, %3=x11, %4=x0, %5=x16, %6=x24, %7=x15, %8=x28, %9=x27, %10=x7, %11=x23, %12=x4, %13=x18, %14=x1, %15=x5, %16=x17, %17=x20, %18=x26, %19=x22, %20=x6, %21=x30, %22=x19, %23=x2, %24=x3, %25=x21, %26=x14, %27=x25)
@[expose] def decompress_ir_138 : BasicBlock :=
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
    term := .jump 135 [33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 34, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7] }

theorem decompress_blk138_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_138 decompress_blk_138 = true := by
  decide +kernel

theorem decompress_blk138_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 138 decompress_blk_138 == some decompress_ir_138) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_139 : List (BitVec 8) :=
  [0xa9#8, 0x0a#8, 0x40#8, 0xb9#8, 0x29#8, 0x05#8, 0x00#8, 0x51#8, 0x04#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_139 : FnMachBlock :=
  { startOff := 3308,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.Offset (.gpr 21#5) 0x8#64) },
      { inst := .addSubImm .W32 .SUB (.gpr 9#5) (.gpr 9#5) 1#12 false }
    ],
    term := some { inst := .b 0x10#64 } }

-- Block 139 (%0=x21, %1=x0, %2=x8, %3=x27, %4=x24, %5=x15, %6=x25, %7=x28, %8=x20, %9=x14, %10=x19, %11=x23, %12=x5, %13=x4, %14=x6, %15=x1, %16=x22, %17=x30, %18=x3, %19=x26)
@[expose] def decompress_ir_139 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x8#64) [],  -- %20
      .pure .add64 [20, 0],  -- %21
      .load .W32 false false 0,  -- %22
      .pure (.const32 0x1#32) [],  -- %23
      .pure .sub32 [1, 0],  -- %24
      .pure .zext32to64 [0]  -- %25
    ],
    term := .jump 141 [0, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6] }

theorem decompress_blk139_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_139 decompress_blk_139 = true := by
  decide +kernel

theorem decompress_blk139_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 139 decompress_blk_139 == some decompress_ir_139) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_140 : List (BitVec 8) :=
  [0x08#8, 0x21#8, 0x00#8, 0x31#8, 0x29#8, 0x05#8, 0x00#8, 0x51#8, 0x65#8, 0xe9#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_140 : FnMachBlock :=
  { startOff := 3320,
    insts := [
      { inst := .addSubImm .W32 .ADDS (.gpr 8#5) (.gpr 8#5) 8#12 false },
      { inst := .addSubImm .W32 .SUB (.gpr 9#5) (.gpr 9#5) 1#12 false }
    ],
    term := some { inst := .bCond .PL 0xfffffffffffffd2c#64 } }

-- Block 140 (%0=x8, %1=x9, %2=x10, %3=x0, %4=x21, %5=x27, %6=x24, %7=x15, %8=x25, %9=x28, %10=x20, %11=x14, %12=x19, %13=x23, %14=x5, %15=x4, %16=x6, %17=x1, %18=x22, %19=x30, %20=x3, %21=x26)
@[expose] def decompress_ir_140 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [21],  -- %22
      .pure (.const32 0x8#32) [],  -- %23
      .pure .add32 [1, 0],  -- %24
      .pure .addFlags32 [2, 1],  -- %25
      .pure .trunc64to32 [24],  -- %26
      .pure (.const32 0x1#32) [],  -- %27
      .pure .sub32 [1, 0],  -- %28
      .pure .zext32to64 [4],  -- %29
      .pure .zext32to64 [1],  -- %30
      .pure .zext32to64 [6]  -- %31
    ],
    term := .condBr (.flags .PL 6) 104 [29, 2, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 10, 12, 11, 13] 141 [1, 27, 28, 0, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10] }

theorem decompress_blk140_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_140 decompress_blk_140 = true := by
  decide +kernel

theorem decompress_blk140_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 140 decompress_blk_140 == some decompress_ir_140) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_141 : List (BitVec 8) :=
  [0x3f#8, 0x05#8, 0x00#8, 0x31#8, 0x40#8, 0x0f#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_141 : FnMachBlock :=
  { startOff := 3332,
    insts := [
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 9#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0x1e8#64 } }

-- Block 141 (%0=x9, %1=x21, %2=x0, %3=x8, %4=x27, %5=x24, %6=x15, %7=x25, %8=x28, %9=x20, %10=x14, %11=x19, %12=x23, %13=x5, %14=x4, %15=x6, %16=x1, %17=x22, %18=x30, %19=x3, %20=x26)
@[expose] def decompress_ir_141 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [20],  -- %21
      .pure (.const32 0x1#32) [],  -- %22
      .pure .add32 [1, 0],  -- %23
      .pure .addFlags32 [2, 1]  -- %24
    ],
    term := .condBr (.flags .EQ 0) 158 [20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] 142 [23, 22, 21, 24, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk141_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_141 decompress_blk_141 = true := by
  decide +kernel

theorem decompress_blk141_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 141 decompress_blk_141 == some decompress_ir_141) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_142 : List (BitVec 8) :=
  [0xab#8, 0x02#8, 0x40#8, 0xf9#8, 0x0a#8, 0x20#8, 0x40#8, 0xb9#8, 0x6c#8, 0x15#8, 0x40#8, 0x38#8, 0xab#8, 0x02#8, 0x00#8, 0xf9#8, 0x0b#8, 0x41#8, 0x00#8, 0x11#8, 0x8a#8, 0x21#8, 0x0a#8, 0x2a#8, 0xac#8, 0x0e#8, 0x40#8, 0xb9#8, 0x0a#8, 0x2c#8, 0x04#8, 0x29#8, 0x8b#8, 0x05#8, 0x00#8, 0x31#8, 0xa9#8, 0x2e#8, 0x01#8, 0x29#8, 0x23#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_142 : FnMachBlock :=
  { startOff := 3340,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 11#5) (.Offset (.gpr 21#5) 0x0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 0#5) 0x20#64) },
      { inst := .ldr .W32 .B8 false (.gpr 12#5) (.PostIndex (.gpr 11#5) 0x1#64) },
      { inst := .str .X64 (.gpr 11#5) (.Offset (.gpr 21#5) 0x0#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 11#5) (.gpr 8#5) 16#12 false },
      { inst := .logicalShift .W32 .ORR (.gpr 10#5) (.gpr 12#5) (.gpr 10#5) .LSL 8 },
      { inst := .ldr .W32 .W32 false (.gpr 12#5) (.Offset (.gpr 21#5) 0xc#64) },
      { inst := .stp .W32 (.gpr 10#5) (.gpr 11#5) (.Offset (.gpr 0#5) 0x20#64) },
      { inst := .addSubImm .W32 .ADDS (.gpr 11#5) (.gpr 12#5) 1#12 false },
      { inst := .stp .W32 (.gpr 9#5) (.gpr 11#5) (.Offset (.gpr 21#5) 0x8#64) }
    ],
    term := some { inst := .bCond .CC 0xffffffffffffffc4#64 } }

-- Block 142 (%0=x21, %1=x0, %2=x8, %3=x9, %4=x27, %5=x24, %6=x15, %7=x25, %8=x28, %9=x20, %10=x14, %11=x19, %12=x23, %13=x5, %14=x4, %15=x6, %16=x1, %17=x22, %18=x30, %19=x3, %20=x26)
@[expose] def decompress_ir_142 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .X64 false true 20,  -- %21
      .pure (.const64 0x20#64) [],  -- %22
      .pure .add64 [21, 0],  -- %23
      .load .W32 false false 0,  -- %24
      .pure (.const64 0x1#64) [],  -- %25
      .pure .add64 [4, 0],  -- %26
      .load .B8 false false 5,  -- %27
      .store .X64 27 1,  -- effect
      .pure .trunc64to32 [25],  -- %28
      .pure (.const32 0x10#32) [],  -- %29
      .pure .add32 [1, 0],  -- %30
      .pure (.shl32Imm 8) [6],  -- %31
      .pure .or32 [4, 0],  -- %32
      .pure (.const64 0xc#64) [],  -- %33
      .pure .add64 [33, 0],  -- %34
      .load .W32 false false 0,  -- %35
      .pure .zext32to64 [3],  -- %36
      .pure .zext32to64 [6],  -- %37
      .pure (.shl64Imm 32) [0],  -- %38
      .pure .or64 [2, 0],  -- %39
      .pure (.const64 0x20#64) [],  -- %40
      .pure .add64 [39, 0],  -- %41
      .store .X64 0 2,  -- effect
      .pure (.const32 0x1#32) [],  -- %42
      .pure .add32 [7, 0],  -- %43
      .pure .addFlags32 [8, 1],  -- %44
      .pure .trunc64to32 [41],  -- %45
      .pure .zext32to64 [0],  -- %46
      .pure .zext32to64 [3],  -- %47
      .pure (.shl64Imm 32) [0],  -- %48
      .pure .or64 [2, 0],  -- %49
      .pure (.const64 0x8#64) [],  -- %50
      .pure .add64 [50, 0],  -- %51
      .store .X64 0 2,  -- effect
      .pure .zext32to64 [19],  -- %52
      .pure .zext32to64 [20]  -- %53
    ],
    term := .condBr (.flags .CC 9) 140 [51, 50, 1, 52, 53, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33] 143 [53, 51, 50, 0, 52, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33] }

theorem decompress_blk142_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_142 decompress_blk_142 = true := by
  decide +kernel

theorem decompress_blk142_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 142 decompress_blk_142 == some decompress_ir_142) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_143 : List (BitVec 8) :=
  [0xab#8, 0x12#8, 0x40#8, 0xb9#8, 0x6b#8, 0x05#8, 0x00#8, 0x11#8, 0xab#8, 0x12#8, 0x00#8, 0xb9#8, 0xed#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_143 : FnMachBlock :=
  { startOff := 3384,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.gpr 21#5) 0x10#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 11#5) (.gpr 11#5) 1#12 false },
      { inst := .str .W32 (.gpr 11#5) (.Offset (.gpr 21#5) 0x10#64) }
    ],
    term := some { inst := .b 0xffffffffffffffb4#64 } }

-- Block 143 (%0=x21, %1=x8, %2=x9, %3=x10, %4=x0, %5=x27, %6=x24, %7=x15, %8=x25, %9=x28, %10=x20, %11=x14, %12=x19, %13=x23, %14=x5, %15=x4, %16=x6, %17=x1, %18=x22, %19=x30, %20=x3, %21=x26)
@[expose] def decompress_ir_143 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x10#64) [],  -- %22
      .pure .add64 [22, 0],  -- %23
      .load .W32 false false 0,  -- %24
      .pure (.const32 0x1#32) [],  -- %25
      .pure .add32 [1, 0],  -- %26
      .pure (.const64 0x10#64) [],  -- %27
      .pure .add64 [27, 0],  -- %28
      .store .W32 0 2  -- effect
    ],
    term := .jump 140 [27, 26, 25, 24, 28, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7] }

theorem decompress_blk143_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_143 decompress_blk_143 = true := by
  decide +kernel

theorem decompress_blk143_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 143 decompress_blk_143 == some decompress_ir_143) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_144 : List (BitVec 8) :=
  [0xe8#8, 0x03#8, 0x1a#8, 0x2a#8, 0xf7#8, 0x1f#8, 0x00#8, 0xf9#8, 0xb7#8, 0x43#8, 0x5d#8, 0xb8#8, 0xa8#8, 0x43#8, 0x1b#8, 0xb8#8, 0x0b#8, 0xb0#8, 0x40#8, 0x39#8, 0x2a#8, 0xc1#8, 0x00#8, 0x51#8, 0xa9#8, 0x1e#8, 0x40#8, 0xf9#8, 0xa8#8, 0x26#8, 0x40#8, 0xf9#8, 0xfa#8, 0x03#8, 0x0e#8, 0x2a#8, 0xf3#8, 0x33#8, 0x00#8, 0xb9#8, 0xf3#8, 0x03#8, 0x00#8, 0xaa#8, 0xfc#8, 0x13#8, 0x00#8, 0xf9#8, 0xfc#8, 0x03#8, 0x05#8, 0x2a#8, 0xef#8, 0x7b#8, 0x09#8, 0x29#8, 0xe1#8, 0x53#8, 0x00#8, 0xb9#8, 0xa3#8, 0x83#8, 0x1b#8, 0xb8#8, 0xe4#8, 0x0b#8, 0x00#8, 0xf9#8, 0xe6#8, 0x23#8, 0x00#8, 0xf9#8, 0x0a#8, 0x28#8, 0x00#8, 0xb9#8, 0x6b#8, 0x0d#8, 0x00#8, 0x34#8]

@[expose] def decompress_blk_144 : FnMachBlock :=
  { startOff := 3400,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 8#5) (.xzr) (.gpr 26#5) .LSL 0 },
      { inst := .str .X64 (.gpr 23#5) (.Offset (.sp) 0x38#64) },
      { inst := .ldr .W32 .W32 false (.gpr 23#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffd4#64) },
      { inst := .str .W32 (.gpr 8#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffb4#64) },
      { inst := .ldr .W32 .B8 false (.gpr 11#5) (.Offset (.gpr 0#5) 0x2c#64) },
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 9#5) 48#12 false },
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 21#5) 0x38#64) },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 21#5) 0x48#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 26#5) (.xzr) (.gpr 14#5) .LSL 0 },
      { inst := .str .W32 (.gpr 19#5) (.Offset (.sp) 0x30#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 19#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .str .X64 (.gpr 28#5) (.Offset (.sp) 0x20#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 28#5) (.xzr) (.gpr 5#5) .LSL 0 },
      { inst := .stp .W32 (.gpr 15#5) (.gpr 30#5) (.Offset (.sp) 0x48#64) },
      { inst := .str .W32 (.gpr 1#5) (.Offset (.sp) 0x50#64) },
      { inst := .str .W32 (.gpr 3#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffb8#64) },
      { inst := .str .X64 (.gpr 4#5) (.Offset (.sp) 0x10#64) },
      { inst := .str .X64 (.gpr 6#5) (.Offset (.sp) 0x40#64) },
      { inst := .str .W32 (.gpr 10#5) (.Offset (.gpr 0#5) 0x28#64) }
    ],
    term := some { inst := .cbz .W32 false (.gpr 11#5) 0x1ac#64 } }

-- Block 144 (%0=x26, %1=x23, %2=x0, %3=x9, %4=x21, %5=x14, %6=x19, %7=x28, %8=x5, %9=x15, %10=x30, %11=x1, %12=x3, %13=x4, %14=x6, %15=x20, %16=x24, %17=x27, %18=x25, %19=x22)
@[expose] def decompress_ir_144 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %20
      .pure .trunc64to32 [20],  -- %21
      .pure .or32 [1, 0],  -- %22
      .pure (.allocaAddr 0 32) [],  -- %23
      .store .X64 0 22,  -- effect
      .pure (.allocaAddr 0 136) [],  -- %24
      .pure (.const64 0xffffffffffffffd4#64) [],  -- %25
      .pure .add64 [1, 0],  -- %26
      .load .W32 false false 0,  -- %27
      .pure (.allocaAddr 0 136) [],  -- %28
      .pure (.const64 0xffffffffffffffb4#64) [],  -- %29
      .pure .add64 [1, 0],  -- %30
      .store .W32 0 8,  -- effect
      .pure (.const64 0x2c#64) [],  -- %31
      .pure .add64 [29, 0],  -- %32
      .load .B8 false false 0,  -- %33
      .pure .trunc64to32 [30],  -- %34
      .pure (.const32 0x30#32) [],  -- %35
      .pure .sub32 [1, 0],  -- %36
      .pure (.const64 0x38#64) [],  -- %37
      .pure .add64 [33, 0],  -- %38
      .load .X64 false true 0,  -- %39
      .pure (.const64 0x48#64) [],  -- %40
      .pure .add64 [36, 0],  -- %41
      .load .X64 false true 0,  -- %42
      .pure (.const32 0x0#32) [],  -- %43
      .pure .trunc64to32 [38],  -- %44
      .pure .or32 [1, 0],  -- %45
      .pure (.allocaAddr 0 24) [],  -- %46
      .pure .trunc64to32 [40],  -- %47
      .store .W32 1 0,  -- effect
      .pure (.const64 0x0#64) [],  -- %48
      .pure .or64 [0, 46],  -- %49
      .pure (.allocaAddr 0 8) [],  -- %50
      .store .X64 0 43,  -- effect
      .pure (.const32 0x0#32) [],  -- %51
      .pure .trunc64to32 [43],  -- %52
      .pure .or32 [1, 0],  -- %53
      .pure .trunc64to32 [44],  -- %54
      .pure .zext32to64 [0],  -- %55
      .pure .trunc64to32 [45],  -- %56
      .pure .zext32to64 [0],  -- %57
      .pure (.shl64Imm 32) [0],  -- %58
      .pure .or64 [3, 0],  -- %59
      .pure (.allocaAddr 0 48) [],  -- %60
      .store .X64 0 1,  -- effect
      .pure (.allocaAddr 0 56) [],  -- %61
      .pure .trunc64to32 [50],  -- %62
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 136) [],  -- %63
      .pure (.const64 0xffffffffffffffb8#64) [],  -- %64
      .pure .add64 [1, 0],  -- %65
      .pure .trunc64to32 [53],  -- %66
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 40) [],  -- %67
      .store .X64 0 53,  -- effect
      .pure (.const64 0x28#64) [],  -- %68
      .pure .add64 [66, 0],  -- %69
      .store .W32 0 33,  -- effect
      .pure .zext32to64 [33],  -- %70
      .pure .zext32to64 [17],  -- %71
      .pure .zext32to64 [26],  -- %72
      .pure .zext32to64 [36],  -- %73
      .pure .zext32to64 [46],  -- %74
      .pure .zext32to64 [21],  -- %75
      .pure .zext32to64 [30]  -- %76
    ],
    term := .condBr (.eqZero32 43) 164 [34, 6, 37, 27, 5, 63, 4, 59, 60, 58, 61, 57] 145 [34, 3, 37, 27, 72, 61, 60, 63, 2, 1, 0, 59, 58, 57] }

theorem decompress_blk144_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_144 decompress_blk_144 = true := by
  decide +kernel

theorem decompress_blk144_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 144 decompress_blk_144 == some decompress_ir_144) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_145 : List (BitVec 8) :=
  [0x0b#8, 0xa8#8, 0x81#8, 0x52#8, 0xe0#8, 0x03#8, 0x08#8, 0xaa#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x6b#8, 0x00#8, 0xa0#8, 0x72#8, 0x41#8, 0x7d#8, 0x0b#8, 0x1b#8, 0x20#8, 0x01#8, 0x3f#8, 0xd6#8, 0x68#8, 0x2a#8, 0x40#8, 0xb9#8, 0x09#8, 0xd4#8, 0x90#8, 0x52#8, 0xaa#8, 0x1e#8, 0x40#8, 0xf9#8, 0x29#8, 0x00#8, 0xa0#8, 0x72#8, 0x60#8, 0x2e#8, 0x06#8, 0xf9#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x09#8, 0x7d#8, 0x09#8, 0x1b#8, 0xa8#8, 0x26#8, 0x40#8, 0xf9#8, 0xe0#8, 0x03#8, 0x08#8, 0xaa#8, 0x21#8, 0x7d#8, 0x01#8, 0x13#8, 0x40#8, 0x01#8, 0x3f#8, 0xd6#8, 0x69#8, 0x2e#8, 0x46#8, 0xf9#8, 0xe8#8, 0x03#8, 0x00#8, 0xaa#8, 0x60#8, 0x32#8, 0x06#8, 0xf9#8, 0xa9#8, 0xa7#8, 0x00#8, 0xb4#8]

@[expose] def decompress_blk_145 : FnMachBlock :=
  { startOff := 3480,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 11#5) 0xd40#16 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 8#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .moveWide .W32 .MOVK (.gpr 11#5) 0x3#16 16 },
      { inst := .dataProc3 .W32 .MADD (.gpr 1#5) (.gpr 10#5) (.gpr 11#5) (.xzr) },
      { inst := .blr (.gpr 9#5), reloc := .blr 3 1 },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x28#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x86a0#16 0 },
      { inst := .ldr .W64 .X64 false (.gpr 10#5) (.Offset (.gpr 21#5) 0x38#64) },
      { inst := .moveWide .W32 .MOVK (.gpr 9#5) 0x1#16 16 },
      { inst := .str .X64 (.gpr 0#5) (.Offset (.gpr 19#5) 0xc58#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .dataProc3 .W32 .MADD (.gpr 9#5) (.gpr 8#5) (.gpr 9#5) (.xzr) },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 21#5) 0x48#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 8#5) .LSL 0 },
      { inst := .bitfield .W32 .SBFM (.gpr 1#5) (.gpr 9#5) 1 31 },
      { inst := .blr (.gpr 10#5), reloc := .blr 3 1 },
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 19#5) 0xc58#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 8#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .str .X64 (.gpr 0#5) (.Offset (.gpr 19#5) 0xc60#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 9#5) 0x14f4#64 } }

-- Block 145 (%0=x8, %1=x10, %2=x9, %3=x19, %4=x21, %5=x20, %6=x24, %7=slot1, %8=x23, %9=x28, %10=x26, %11=x27, %12=x25, %13=x22)
@[expose] def decompress_ir_145 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0xd40#32) [],  -- %14
      .pure (.const64 0x0#64) [],  -- %15
      .pure .or64 [0, 15],  -- %16
      .pure (.const32 0x1#32) [],  -- %17
      .pure (.const32 0xffff#32) [],  -- %18
      .pure .and32 [4, 0],  -- %19
      .pure (.const32 0x30000#32) [],  -- %20
      .pure .or32 [1, 0],  -- %21
      .pure .trunc64to32 [20],  -- %22
      .pure .mul32 [0, 1],  -- %23
      .pure .zext32to64 [0],  -- %24
      .pure .zext32to64 [7],  -- %25
      .callIndirect 23 [9, 1, 0] 1,  -- %26
      .pure (.const64 0x28#64) [],  -- %27
      .pure .add64 [24, 0],  -- %28
      .load .W32 false false 0,  -- %29
      .pure (.const32 0x86a0#32) [],  -- %30
      .pure (.const64 0x38#64) [],  -- %31
      .pure .add64 [27, 0],  -- %32
      .load .X64 false true 0,  -- %33
      .pure (.const32 0xffff#32) [],  -- %34
      .pure .and32 [4, 0],  -- %35
      .pure (.const32 0x10000#32) [],  -- %36
      .pure .or32 [1, 0],  -- %37
      .pure (.const64 0xc58#64) [],  -- %38
      .pure .add64 [35, 0],  -- %39
      .store .X64 0 13,  -- effect
      .pure (.const32 0x1#32) [],  -- %40
      .pure .mul32 [11, 3],  -- %41
      .pure (.const64 0x48#64) [],  -- %42
      .pure .add64 [38, 0],  -- %43
      .load .X64 false true 0,  -- %44
      .pure (.const64 0x0#64) [],  -- %45
      .pure .or64 [0, 1],  -- %46
      .pure (.asr32Imm 1) [5],  -- %47
      .pure .zext32to64 [0],  -- %48
      .pure .zext32to64 [8],  -- %49
      .callIndirect 16 [3, 1, 0] 1,  -- %50
      .pure (.const64 0xc58#64) [],  -- %51
      .pure .add64 [48, 0],  -- %52
      .load .X64 false true 0,  -- %53
      .pure (.const64 0x0#64) [],  -- %54
      .pure .or64 [0, 4],  -- %55
      .pure (.const64 0xc60#64) [],  -- %56
      .pure .add64 [53, 0],  -- %57
      .store .X64 0 7  -- effect
    ],
    term := .condBr (.eqZero64 4) 370 [52, 51, 50, 49, 48, 47, 46, 45, 44] 146 [54, 48, 50, 47, 2, 46, 51, 45, 52, 44] }

theorem decompress_blk145_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_145 decompress_blk_145 = true := by
  decide +kernel

theorem decompress_blk145_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 145 decompress_blk_145 == some decompress_ir_145) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_146 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x5d#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_146 : FnMachBlock :=
  { startOff := 3564,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 }
    ],
    term := some { inst := .b 0x174#64 } }

-- Block 146 (%0=x19, %1=x28, %2=slot1, %3=x26, %4=x8, %5=x27, %6=x24, %7=x25, %8=x20, %9=x22)
@[expose] def decompress_ir_146 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %10
      .pure .or64 [0, 10]  -- %11
    ],
    term := .jump 165 [10, 9, 8, 7, 0, 6, 5, 4, 3, 2] }

theorem decompress_blk146_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_146 decompress_blk_146 = true := by
  decide +kernel

theorem decompress_blk146_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 146 decompress_blk_146 == some decompress_ir_146) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_147 : List (BitVec 8) :=
  [0x09#8, 0x00#8, 0x40#8, 0xf9#8, 0x2a#8, 0x09#8, 0x40#8, 0xb9#8, 0x4a#8, 0x05#8, 0x00#8, 0x51#8, 0x05#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_147 : FnMachBlock :=
  { startOff := 3572,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 9#5) 0x8#64) },
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .b 0x14#64 } }

-- Block 147 (%0=x0, %1=x8, %2=x7, %3=x26, %4=x22, %5=x6, %6=x30, %7=x20, %8=x15, %9=x19, %10=x18, %11=x2, %12=x3, %13=x21, %14=x28, %15=x5, %16=x17, %17=x23, %18=x16, %19=x27, %20=x24, %21=x14, %22=x4, %23=x25, %24=x1)
@[expose] def decompress_ir_147 : BasicBlock :=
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
    term := .jump 149 [0, 6, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7] }

theorem decompress_blk147_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_147 decompress_blk_147 = true := by
  decide +kernel

theorem decompress_blk147_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 147 decompress_blk_147 == some decompress_ir_147) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_148 : List (BitVec 8) :=
  [0x0c#8, 0x21#8, 0x00#8, 0x51#8, 0x4a#8, 0x05#8, 0x00#8, 0x51#8, 0x9f#8, 0x19#8, 0x00#8, 0x31#8, 0x6c#8, 0xd2#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_148 : FnMachBlock :=
  { startOff := 3588,
    insts := [
      { inst := .addSubImm .W32 .SUB (.gpr 12#5) (.gpr 8#5) 8#12 false },
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 10#5) 1#12 false },
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 12#5) 6#12 false }
    ],
    term := some { inst := .bCond .GT 0xfffffffffffffa4c#64 } }

-- Block 148 (%0=x8, %1=x10, %2=x11, %3=x0, %4=x26, %5=x24, %6=x19, %7=x6, %8=x4, %9=x5, %10=x20, %11=x23, %12=x25, %13=x28, %14=x7, %15=x2, %16=x16, %17=x27, %18=x18, %19=x21, %20=x17, %21=x9, %22=x22, %23=x30, %24=x15, %25=x3, %26=x14, %27=x1)
@[expose] def decompress_ir_148 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [27],  -- %28
      .pure (.const32 0x8#32) [],  -- %29
      .pure .sub32 [1, 0],  -- %30
      .pure .trunc64to32 [29],  -- %31
      .pure (.const32 0x1#32) [],  -- %32
      .pure .sub32 [1, 0],  -- %33
      .pure (.const32 0x6#32) [],  -- %34
      .pure .add32 [4, 0],  -- %35
      .pure .addFlags32 [5, 1],  -- %36
      .pure .zext32to64 [3]  -- %37
    ],
    term := .condBr (.flags .GT 1) 84 [37, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 15, 14, 12, 11, 10] 149 [0, 16, 34, 37, 23, 33, 15, 30, 14, 27, 13, 31, 19, 22, 12, 18, 24, 28, 17, 26, 21, 20, 32, 11, 29, 25, 10] }

theorem decompress_blk148_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_148 decompress_blk_148 = true := by
  decide +kernel

theorem decompress_blk148_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 148 decompress_blk_148 == some decompress_ir_148) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_149 : List (BitVec 8) :=
  [0x5f#8, 0x05#8, 0x00#8, 0x31#8, 0xa0#8, 0xc2#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_149 : FnMachBlock :=
  { startOff := 3604,
    insts := [
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0x1854#64 } }

-- Block 149 (%0=x10, %1=x9, %2=x0, %3=x8, %4=x7, %5=x26, %6=x22, %7=x6, %8=x30, %9=x20, %10=x15, %11=x19, %12=x18, %13=x2, %14=x3, %15=x21, %16=x28, %17=x5, %18=x17, %19=x23, %20=x16, %21=x27, %22=x24, %23=x14, %24=x4, %25=x25, %26=x1)
@[expose] def decompress_ir_149 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [26],  -- %27
      .pure (.const32 0x1#32) [],  -- %28
      .pure .add32 [1, 0],  -- %29
      .pure .addFlags32 [2, 1]  -- %30
    ],
    term := .condBr (.flags .EQ 0) 401 [26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] 150 [29, 28, 27, 30, 25, 8, 19, 23, 6, 13, 21, 11, 5, 14, 26, 17, 10, 9, 18, 15, 12, 24, 22, 20, 16, 7, 4] }

theorem decompress_blk149_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_149 decompress_blk_149 = true := by
  decide +kernel

theorem decompress_blk149_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 149 decompress_blk_149 == some decompress_ir_149) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_150 : List (BitVec 8) :=
  [0x2c#8, 0x01#8, 0x40#8, 0xf9#8, 0x0b#8, 0x20#8, 0x40#8, 0xb9#8, 0x08#8, 0x21#8, 0x00#8, 0x11#8, 0x8d#8, 0x15#8, 0x40#8, 0x38#8, 0x2c#8, 0x01#8, 0x00#8, 0xf9#8, 0x2c#8, 0x0d#8, 0x40#8, 0xb9#8, 0xab#8, 0x21#8, 0x0b#8, 0x2a#8, 0x8c#8, 0x05#8, 0x00#8, 0x31#8, 0x0b#8, 0x20#8, 0x04#8, 0x29#8, 0x2a#8, 0x31#8, 0x01#8, 0x29#8, 0x03#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_150 : FnMachBlock :=
  { startOff := 3612,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 12#5) (.Offset (.gpr 9#5) 0x0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.gpr 0#5) 0x20#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 8#5) 8#12 false },
      { inst := .ldr .W32 .B8 false (.gpr 13#5) (.PostIndex (.gpr 12#5) 0x1#64) },
      { inst := .str .X64 (.gpr 12#5) (.Offset (.gpr 9#5) 0x0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 12#5) (.Offset (.gpr 9#5) 0xc#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.gpr 13#5) (.gpr 11#5) .LSL 8 },
      { inst := .addSubImm .W32 .ADDS (.gpr 12#5) (.gpr 12#5) 1#12 false },
      { inst := .stp .W32 (.gpr 11#5) (.gpr 8#5) (.Offset (.gpr 0#5) 0x20#64) },
      { inst := .stp .W32 (.gpr 10#5) (.gpr 12#5) (.Offset (.gpr 9#5) 0x8#64) }
    ],
    term := some { inst := .bCond .CC 0xffffffffffffffc0#64 } }

-- Block 150 (%0=x9, %1=x0, %2=x8, %3=x10, %4=x26, %5=x24, %6=x19, %7=x6, %8=x4, %9=x5, %10=x20, %11=x23, %12=x25, %13=x28, %14=x7, %15=x2, %16=x16, %17=x27, %18=x18, %19=x21, %20=x17, %21=x22, %22=x30, %23=x15, %24=x3, %25=x14, %26=x1)
@[expose] def decompress_ir_150 : BasicBlock :=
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
    term := .condBr (.flags .CC 17) 148 [3, 58, 2, 60, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 61, 40, 39, 38, 37, 36, 35] 151 [61, 1, 58, 0, 60, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35] }

theorem decompress_blk150_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_150 decompress_blk_150 = true := by
  decide +kernel

theorem decompress_blk150_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 150 decompress_blk_150 == some decompress_ir_150) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_151 : List (BitVec 8) :=
  [0x2c#8, 0x11#8, 0x40#8, 0xb9#8, 0x8c#8, 0x05#8, 0x00#8, 0x11#8, 0x2c#8, 0x11#8, 0x00#8, 0xb9#8, 0xec#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_151 : FnMachBlock :=
  { startOff := 3656,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 12#5) (.gpr 12#5) 1#12 false },
      { inst := .str .W32 (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) }
    ],
    term := some { inst := .b 0xffffffffffffffb0#64 } }

-- Block 151 (%0=x9, %1=x8, %2=x10, %3=x11, %4=x0, %5=x26, %6=x24, %7=x19, %8=x6, %9=x4, %10=x5, %11=x20, %12=x23, %13=x25, %14=x28, %15=x7, %16=x2, %17=x16, %18=x27, %19=x18, %20=x21, %21=x17, %22=x22, %23=x30, %24=x15, %25=x3, %26=x14, %27=x1)
@[expose] def decompress_ir_151 : BasicBlock :=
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
    term := .jump 148 [33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 34, 12, 11, 10, 9, 8, 7] }

theorem decompress_blk151_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_151 decompress_blk_151 = true := by
  decide +kernel

theorem decompress_blk151_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 151 decompress_blk_151 == some decompress_ir_151) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_152 : List (BitVec 8) :=
  [0xf2#8, 0x03#8, 0x0f#8, 0x2a#8, 0xf0#8, 0x03#8, 0x13#8, 0x2a#8, 0xe2#8, 0x03#8, 0x1c#8, 0xaa#8, 0xeb#8, 0x03#8, 0x14#8, 0x2a#8, 0xfc#8, 0x03#8, 0x0e#8, 0x2a#8, 0xf9#8, 0x03#8, 0x17#8, 0xaa#8, 0xae#8, 0x07#8, 0x7e#8, 0xa9#8, 0xf7#8, 0x03#8, 0x05#8, 0x2a#8, 0xaf#8, 0xd3#8, 0x7a#8, 0x29#8, 0xe5#8, 0x03#8, 0x04#8, 0xaa#8, 0xe4#8, 0x03#8, 0x06#8, 0xaa#8, 0x0a#8, 0x20#8, 0x40#8, 0xb9#8, 0xb3#8, 0x1b#8, 0x7c#8, 0xa9#8, 0xa7#8, 0x03#8, 0x5f#8, 0xb8#8, 0x25#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_152 : FnMachBlock :=
  { startOff := 3672,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 18#5) (.xzr) (.gpr 15#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 16#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 28#5) (.xzr) (.gpr 14#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 25#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .ldp .W64 false (.gpr 14#5) (.gpr 1#5) (.Offset (.gpr 29#5) 0xffffffffffffffe0#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 23#5) (.xzr) (.gpr 5#5) .LSL 0 },
      { inst := .ldp .W32 false (.gpr 15#5) (.gpr 20#5) (.Offset (.gpr 29#5) 0xffffffffffffffd4#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 5#5) (.xzr) (.gpr 4#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 4#5) (.xzr) (.gpr 6#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 0#5) 0x20#64) },
      { inst := .ldp .W64 false (.gpr 19#5) (.gpr 6#5) (.Offset (.gpr 29#5) 0xffffffffffffffc0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 7#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff0#64) }
    ],
    term := some { inst := .b 0x94#64 } }

-- Block 152 (%0=x15, %1=x19, %2=x28, %3=x20, %4=x14, %5=x23, %6=x5, %7=x4, %8=x6, %9=x0, %10=x8, %11=x27, %12=x22, %13=x30, %14=x3, %15=x21, %16=x17, %17=x26)
@[expose] def decompress_ir_152 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %18
      .pure .trunc64to32 [18],  -- %19
      .pure .or32 [1, 0],  -- %20
      .pure (.const32 0x0#32) [],  -- %21
      .pure .trunc64to32 [20],  -- %22
      .pure .or32 [1, 0],  -- %23
      .pure (.const64 0x0#64) [],  -- %24
      .pure .or64 [0, 22],  -- %25
      .pure (.const32 0x0#32) [],  -- %26
      .pure .trunc64to32 [23],  -- %27
      .pure .or32 [1, 0],  -- %28
      .pure (.const32 0x0#32) [],  -- %29
      .pure .trunc64to32 [25],  -- %30
      .pure .or32 [1, 0],  -- %31
      .pure (.const64 0x0#64) [],  -- %32
      .pure .or64 [0, 27],  -- %33
      .pure (.allocaAddr 0 136) [],  -- %34
      .pure (.const64 0xffffffffffffffe0#64) [],  -- %35
      .pure .add64 [1, 0],  -- %36
      .loadPair64 0,  -- %37..%38
      .pure (.const32 0x0#32) [],  -- %39
      .pure .trunc64to32 [33],  -- %40
      .pure .or32 [1, 0],  -- %41
      .pure (.allocaAddr 0 136) [],  -- %42
      .pure (.const64 0xffffffffffffffd4#64) [],  -- %43
      .pure .add64 [1, 0],  -- %44
      .load .X64 false true 0,  -- %45
      .pure .trunc64to32 [0],  -- %46
      .pure (.lsr64Imm 32) [1],  -- %47
      .pure .trunc64to32 [0],  -- %48
      .pure (.const64 0x0#64) [],  -- %49
      .pure .or64 [0, 42],  -- %50
      .pure (.const64 0x0#64) [],  -- %51
      .pure .or64 [0, 43],  -- %52
      .pure (.const64 0x20#64) [],  -- %53
      .pure .add64 [44, 0],  -- %54
      .load .W32 false false 0,  -- %55
      .pure (.allocaAddr 0 136) [],  -- %56
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %57
      .pure .add64 [1, 0],  -- %58
      .loadPair64 0,  -- %59..%60
      .pure (.allocaAddr 0 136) [],  -- %61
      .pure (.const64 0xfffffffffffffff0#64) [],  -- %62
      .pure .add64 [1, 0],  -- %63
      .load .W32 false false 0,  -- %64
      .pure .zext32to64 [9],  -- %65
      .pure .zext32to64 [17],  -- %66
      .pure .zext32to64 [38],  -- %67
      .pure .zext32to64 [21],  -- %68
      .pure .zext32to64 [48],  -- %69
      .pure .zext32to64 [38],  -- %70
      .pure .zext32to64 [29],  -- %71
      .pure .zext32to64 [7],  -- %72
      .pure .zext32to64 [49]  -- %73
    ],
    term := .jump 163 [63, 62, 8, 64, 21, 61, 13, 60, 7, 6, 5, 14, 4, 48, 59, 58, 3, 23, 57, 2, 1, 0, 56, 36, 40, 35] }

theorem decompress_blk152_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_152 decompress_blk_152 = true := by
  decide +kernel

theorem decompress_blk152_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 152 decompress_blk_152 == some decompress_ir_152) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_153 : List (BitVec 8) :=
  [0xa9#8, 0x0a#8, 0x40#8, 0xb9#8, 0x29#8, 0x05#8, 0x00#8, 0x51#8, 0x04#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_153 : FnMachBlock :=
  { startOff := 3732,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.Offset (.gpr 21#5) 0x8#64) },
      { inst := .addSubImm .W32 .SUB (.gpr 9#5) (.gpr 9#5) 1#12 false }
    ],
    term := some { inst := .b 0x10#64 } }

-- Block 153 (%0=x21, %1=x0, %2=x8, %3=x27, %4=x24, %5=x15, %6=x25, %7=x28, %8=x20, %9=x14, %10=x19, %11=x23, %12=x5, %13=x4, %14=x6, %15=x1, %16=x22, %17=x30, %18=x3, %19=x26)
@[expose] def decompress_ir_153 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x8#64) [],  -- %20
      .pure .add64 [20, 0],  -- %21
      .load .W32 false false 0,  -- %22
      .pure (.const32 0x1#32) [],  -- %23
      .pure .sub32 [1, 0],  -- %24
      .pure .zext32to64 [0]  -- %25
    ],
    term := .jump 155 [0, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6] }

theorem decompress_blk153_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_153 decompress_blk_153 = true := by
  decide +kernel

theorem decompress_blk153_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 153 decompress_blk_153 == some decompress_ir_153) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_154 : List (BitVec 8) :=
  [0x08#8, 0x21#8, 0x00#8, 0x31#8, 0x29#8, 0x05#8, 0x00#8, 0x51#8, 0xe5#8, 0xda#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_154 : FnMachBlock :=
  { startOff := 3744,
    insts := [
      { inst := .addSubImm .W32 .ADDS (.gpr 8#5) (.gpr 8#5) 8#12 false },
      { inst := .addSubImm .W32 .SUB (.gpr 9#5) (.gpr 9#5) 1#12 false }
    ],
    term := some { inst := .bCond .PL 0xfffffffffffffb5c#64 } }

-- Block 154 (%0=x8, %1=x9, %2=x10, %3=x0, %4=x21, %5=x27, %6=x24, %7=x15, %8=x25, %9=x28, %10=x20, %11=x14, %12=x19, %13=x23, %14=x5, %15=x4, %16=x6, %17=x1, %18=x22, %19=x30, %20=x3, %21=x26)
@[expose] def decompress_ir_154 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [21],  -- %22
      .pure (.const32 0x8#32) [],  -- %23
      .pure .add32 [1, 0],  -- %24
      .pure .addFlags32 [2, 1],  -- %25
      .pure .trunc64to32 [24],  -- %26
      .pure (.const32 0x1#32) [],  -- %27
      .pure .sub32 [1, 0],  -- %28
      .pure .zext32to64 [4],  -- %29
      .pure .zext32to64 [1],  -- %30
      .pure .zext32to64 [6]  -- %31
    ],
    term := .condBr (.flags .PL 6) 101 [29, 2, 28, 26, 27, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10] 155 [1, 27, 28, 0, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10] }

theorem decompress_blk154_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_154 decompress_blk_154 = true := by
  decide +kernel

theorem decompress_blk154_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 154 decompress_blk_154 == some decompress_ir_154) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_155 : List (BitVec 8) :=
  [0x3f#8, 0x05#8, 0x00#8, 0x31#8, 0x00#8, 0x02#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_155 : FnMachBlock :=
  { startOff := 3756,
    insts := [
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 9#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0x40#64 } }

-- Block 155 (%0=x9, %1=x21, %2=x0, %3=x8, %4=x27, %5=x24, %6=x15, %7=x25, %8=x28, %9=x20, %10=x14, %11=x19, %12=x23, %13=x5, %14=x4, %15=x6, %16=x1, %17=x22, %18=x30, %19=x3, %20=x26)
@[expose] def decompress_ir_155 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [20],  -- %21
      .pure (.const32 0x1#32) [],  -- %22
      .pure .add32 [1, 0],  -- %23
      .pure .addFlags32 [2, 1]  -- %24
    ],
    term := .condBr (.flags .EQ 0) 158 [20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] 156 [23, 22, 21, 24, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk155_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_155 decompress_blk_155 = true := by
  decide +kernel

theorem decompress_blk155_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 155 decompress_blk_155 == some decompress_ir_155) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_156 : List (BitVec 8) :=
  [0xab#8, 0x02#8, 0x40#8, 0xf9#8, 0x0a#8, 0x20#8, 0x40#8, 0xb9#8, 0x6c#8, 0x15#8, 0x40#8, 0x38#8, 0xab#8, 0x02#8, 0x00#8, 0xf9#8, 0x0b#8, 0x41#8, 0x00#8, 0x11#8, 0x8a#8, 0x21#8, 0x0a#8, 0x2a#8, 0xac#8, 0x0e#8, 0x40#8, 0xb9#8, 0x0a#8, 0x2c#8, 0x04#8, 0x29#8, 0x8b#8, 0x05#8, 0x00#8, 0x31#8, 0xa9#8, 0x2e#8, 0x01#8, 0x29#8, 0x23#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_156 : FnMachBlock :=
  { startOff := 3764,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 11#5) (.Offset (.gpr 21#5) 0x0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 0#5) 0x20#64) },
      { inst := .ldr .W32 .B8 false (.gpr 12#5) (.PostIndex (.gpr 11#5) 0x1#64) },
      { inst := .str .X64 (.gpr 11#5) (.Offset (.gpr 21#5) 0x0#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 11#5) (.gpr 8#5) 16#12 false },
      { inst := .logicalShift .W32 .ORR (.gpr 10#5) (.gpr 12#5) (.gpr 10#5) .LSL 8 },
      { inst := .ldr .W32 .W32 false (.gpr 12#5) (.Offset (.gpr 21#5) 0xc#64) },
      { inst := .stp .W32 (.gpr 10#5) (.gpr 11#5) (.Offset (.gpr 0#5) 0x20#64) },
      { inst := .addSubImm .W32 .ADDS (.gpr 11#5) (.gpr 12#5) 1#12 false },
      { inst := .stp .W32 (.gpr 9#5) (.gpr 11#5) (.Offset (.gpr 21#5) 0x8#64) }
    ],
    term := some { inst := .bCond .CC 0xffffffffffffffc4#64 } }

-- Block 156 (%0=x21, %1=x0, %2=x8, %3=x9, %4=x27, %5=x24, %6=x15, %7=x25, %8=x28, %9=x20, %10=x14, %11=x19, %12=x23, %13=x5, %14=x4, %15=x6, %16=x1, %17=x22, %18=x30, %19=x3, %20=x26)
@[expose] def decompress_ir_156 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .X64 false true 20,  -- %21
      .pure (.const64 0x20#64) [],  -- %22
      .pure .add64 [21, 0],  -- %23
      .load .W32 false false 0,  -- %24
      .pure (.const64 0x1#64) [],  -- %25
      .pure .add64 [4, 0],  -- %26
      .load .B8 false false 5,  -- %27
      .store .X64 27 1,  -- effect
      .pure .trunc64to32 [25],  -- %28
      .pure (.const32 0x10#32) [],  -- %29
      .pure .add32 [1, 0],  -- %30
      .pure (.shl32Imm 8) [6],  -- %31
      .pure .or32 [4, 0],  -- %32
      .pure (.const64 0xc#64) [],  -- %33
      .pure .add64 [33, 0],  -- %34
      .load .W32 false false 0,  -- %35
      .pure .zext32to64 [3],  -- %36
      .pure .zext32to64 [6],  -- %37
      .pure (.shl64Imm 32) [0],  -- %38
      .pure .or64 [2, 0],  -- %39
      .pure (.const64 0x20#64) [],  -- %40
      .pure .add64 [39, 0],  -- %41
      .store .X64 0 2,  -- effect
      .pure (.const32 0x1#32) [],  -- %42
      .pure .add32 [7, 0],  -- %43
      .pure .addFlags32 [8, 1],  -- %44
      .pure .trunc64to32 [41],  -- %45
      .pure .zext32to64 [0],  -- %46
      .pure .zext32to64 [3],  -- %47
      .pure (.shl64Imm 32) [0],  -- %48
      .pure .or64 [2, 0],  -- %49
      .pure (.const64 0x8#64) [],  -- %50
      .pure .add64 [50, 0],  -- %51
      .store .X64 0 2,  -- effect
      .pure .zext32to64 [19],  -- %52
      .pure .zext32to64 [20]  -- %53
    ],
    term := .condBr (.flags .CC 9) 154 [51, 50, 1, 52, 53, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33] 157 [53, 51, 50, 0, 52, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33] }

theorem decompress_blk156_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_156 decompress_blk_156 = true := by
  decide +kernel

theorem decompress_blk156_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 156 decompress_blk_156 == some decompress_ir_156) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_157 : List (BitVec 8) :=
  [0xab#8, 0x12#8, 0x40#8, 0xb9#8, 0x6b#8, 0x05#8, 0x00#8, 0x11#8, 0xab#8, 0x12#8, 0x00#8, 0xb9#8, 0xed#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_157 : FnMachBlock :=
  { startOff := 3808,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.gpr 21#5) 0x10#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 11#5) (.gpr 11#5) 1#12 false },
      { inst := .str .W32 (.gpr 11#5) (.Offset (.gpr 21#5) 0x10#64) }
    ],
    term := some { inst := .b 0xffffffffffffffb4#64 } }

-- Block 157 (%0=x21, %1=x8, %2=x9, %3=x10, %4=x0, %5=x27, %6=x24, %7=x15, %8=x25, %9=x28, %10=x20, %11=x14, %12=x19, %13=x23, %14=x5, %15=x4, %16=x6, %17=x1, %18=x22, %19=x30, %20=x3, %21=x26)
@[expose] def decompress_ir_157 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x10#64) [],  -- %22
      .pure .add64 [22, 0],  -- %23
      .load .W32 false false 0,  -- %24
      .pure (.const32 0x1#32) [],  -- %25
      .pure .add32 [1, 0],  -- %26
      .pure (.const64 0x10#64) [],  -- %27
      .pure .add64 [27, 0],  -- %28
      .store .W32 0 2  -- effect
    ],
    term := .jump 154 [27, 26, 25, 24, 28, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7] }

theorem decompress_blk157_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_157 decompress_blk_157 = true := by
  decide +kernel

theorem decompress_blk157_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 157 decompress_blk_157 == some decompress_ir_157) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_158 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x1f#8, 0x2a#8, 0x20#8, 0x07#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_158 : FnMachBlock :=
  { startOff := 3824,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 0#5) (.xzr) (.xzr) .LSL 0 }
    ],
    term := some { inst := .b 0x1c80#64 } }

-- Block 158 (%0=x27, %1=x24, %2=x15, %3=x25, %4=x28, %5=x20, %6=x14, %7=x19, %8=x23, %9=x5, %10=x4, %11=x6, %12=x1, %13=x22, %14=x30, %15=x3, %16=x26)
@[expose] def decompress_ir_158 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %17
      .pure (.const32 0x0#32) [],  -- %18
      .pure .or32 [1, 0],  -- %19
      .pure .zext32to64 [0]  -- %20
    ],
    term := .jump 446 [20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 0] }

theorem decompress_blk158_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_158 decompress_blk_158 = true := by
  decide +kernel

theorem decompress_blk158_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 158 decompress_blk_158 == some decompress_ir_158) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_159 : List (BitVec 8) :=
  [0x60#8, 0x00#8, 0x80#8, 0x12#8, 0xdd#8, 0x05#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_159 : FnMachBlock :=
  { startOff := 3832,
    insts := [
      { inst := .moveWide .W32 .MOVN (.gpr 0#5) 0x3#16 0 }
    ],
    term := some { inst := .b 0x1774#64 } }

-- Block 159 (%0=x7, %1=x26, %2=x22, %3=x6, %4=x30, %5=x20, %6=x15, %7=x19, %8=x18, %9=x2, %10=x3, %11=x21, %12=x28, %13=x5, %14=x17, %15=x23, %16=x16, %17=x27, %18=x24, %19=x14, %20=x4, %21=x25, %22=x1)
@[expose] def decompress_ir_159 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0xfffffffc#32) [],  -- %23
      .pure .zext32to64 [0]  -- %24
    ],
    term := .jump 402 [24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 0] }

theorem decompress_blk159_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_159 decompress_blk_159 = true := by
  decide +kernel

theorem decompress_blk159_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 159 decompress_blk_159 == some decompress_ir_159) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_160 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x1f#8, 0x2a#8]

@[expose] def decompress_blk_160 : FnMachBlock :=
  { startOff := 3840,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 0#5) (.xzr) (.xzr) .LSL 0 }
    ],
    term := none }

-- Block 160 (%0=x26, %1=x7, %2=x22, %3=x6, %4=x30, %5=x20, %6=x15, %7=x19, %8=x18, %9=x2, %10=x3, %11=x21, %12=x28, %13=x5, %14=x17, %15=x23, %16=x16, %17=x27, %18=x24, %19=x14, %20=x4, %21=x25, %22=x1)
@[expose] def decompress_ir_160 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %23
      .pure (.const32 0x0#32) [],  -- %24
      .pure .or32 [1, 0],  -- %25
      .pure .zext32to64 [0]  -- %26
    ],
    term := .jump 161 [26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 0] }

theorem decompress_blk160_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_160 decompress_blk_160 = true := by
  decide +kernel

theorem decompress_blk160_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 160 decompress_blk_160 == some decompress_ir_160) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_161 : List (BitVec 8) :=
  [0xeb#8, 0x03#8, 0x1a#8, 0x2a#8, 0xfa#8, 0x03#8, 0x07#8, 0x2a#8, 0xa7#8, 0x03#8, 0x5f#8, 0xb8#8, 0xe9#8, 0x07#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_161 : FnMachBlock :=
  { startOff := 3844,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.xzr) (.gpr 26#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 26#5) (.xzr) (.gpr 7#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 7#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff0#64) }
    ],
    term := some { inst := .b 0x1fa4#64 } }

-- Block 161 (%0=x26, %1=x7, %2=x22, %3=x6, %4=x30, %5=x20, %6=x15, %7=x19, %8=x18, %9=x2, %10=x3, %11=x21, %12=x28, %13=x5, %14=x17, %15=x23, %16=x16, %17=x27, %18=x24, %19=x14, %20=x4, %21=x25, %22=x1, %23=x0)
@[expose] def decompress_ir_161 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %24
      .pure .trunc64to32 [24],  -- %25
      .pure .or32 [1, 0],  -- %26
      .pure (.const32 0x0#32) [],  -- %27
      .pure .trunc64to32 [26],  -- %28
      .pure .or32 [1, 0],  -- %29
      .pure (.allocaAddr 0 136) [],  -- %30
      .pure (.const64 0xfffffffffffffff0#64) [],  -- %31
      .pure .add64 [1, 0],  -- %32
      .load .W32 false false 0,  -- %33
      .pure .zext32to64 [7],  -- %34
      .pure .zext32to64 [1],  -- %35
      .pure .zext32to64 [6]  -- %36
    ],
    term := .jump 475 [34, 33, 32, 31, 2, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 1, 20, 19, 18, 0, 17, 16, 15, 14, 13] }

theorem decompress_blk161_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_161 decompress_blk_161 = true := by
  decide +kernel

theorem decompress_blk161_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 161 decompress_blk_161 == some decompress_ir_161) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_162 : List (BitVec 8) :=
  [0xeb#8, 0x03#8, 0x07#8, 0x2a#8, 0xe7#8, 0x03#8, 0x1a#8, 0x2a#8, 0xfa#8, 0x03#8, 0x03#8, 0x2a#8, 0xa3#8, 0x83#8, 0x5b#8, 0xb8#8]

@[expose] def decompress_blk_162 : FnMachBlock :=
  { startOff := 3860,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.xzr) (.gpr 7#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 7#5) (.xzr) (.gpr 26#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 26#5) (.xzr) (.gpr 3#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 3#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffb8#64) }
    ],
    term := none }

-- Block 162 (%0=x7, %1=x26, %2=x3, %3=x8, %4=x27, %5=x10, %6=x0, %7=x4, %8=x22, %9=x6, %10=x30, %11=x20, %12=x15, %13=x19, %14=x18, %15=x2, %16=x21, %17=x28, %18=x5, %19=x17, %20=x23, %21=x16, %22=x14, %23=x25, %24=x1)
@[expose] def decompress_ir_162 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %25
      .pure .trunc64to32 [25],  -- %26
      .pure .or32 [1, 0],  -- %27
      .pure (.const32 0x0#32) [],  -- %28
      .pure .trunc64to32 [27],  -- %29
      .pure .or32 [1, 0],  -- %30
      .pure (.const32 0x0#32) [],  -- %31
      .pure .trunc64to32 [29],  -- %32
      .pure .or32 [1, 0],  -- %33
      .pure (.allocaAddr 0 136) [],  -- %34
      .pure (.const64 0xffffffffffffffb8#64) [],  -- %35
      .pure .add64 [1, 0],  -- %36
      .load .W32 false false 0,  -- %37
      .pure .zext32to64 [10],  -- %38
      .pure .zext32to64 [1],  -- %39
      .pure .zext32to64 [9],  -- %40
      .pure .zext32to64 [7]  -- %41
    ],
    term := .jump 163 [38, 37, 36, 35, 34, 33, 32, 31, 30, 3, 29, 28, 27, 26, 2, 25, 24, 23, 22, 21, 1, 20, 0, 19, 18, 17] }

theorem decompress_blk162_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_162 decompress_blk_162 = true := by
  decide +kernel

theorem decompress_blk162_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 162 decompress_blk_162 == some decompress_ir_162) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_163 : List (BitVec 8) :=
  [0x08#8, 0x01#8, 0x1b#8, 0x4b#8, 0x09#8, 0x00#8, 0x80#8, 0x12#8, 0x4a#8, 0x25#8, 0xc8#8, 0x1a#8, 0x29#8, 0x21#8, 0xdb#8, 0x1a#8, 0x08#8, 0x24#8, 0x00#8, 0xb9#8, 0x58#8, 0x01#8, 0x29#8, 0x0a#8, 0x70#8, 0x06#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_163 : FnMachBlock :=
  { startOff := 3876,
    insts := [
      { inst := .addSubShift .W32 .SUB (.gpr 8#5) (.gpr 8#5) (.gpr 27#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVN (.gpr 9#5) 0x0#16 0 },
      { inst := .dataProc2 .W32 .LSRV (.gpr 10#5) (.gpr 10#5) (.gpr 8#5) },
      { inst := .dataProc2 .W32 .LSLV (.gpr 9#5) (.gpr 9#5) (.gpr 27#5) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) },
      { inst := .logicalShift .W32 .BIC (.gpr 24#5) (.gpr 10#5) (.gpr 9#5) .LSL 0 }
    ],
    term := some { inst := .b 0x19c0#64 } }

-- Block 163 (%0=x8, %1=x27, %2=x10, %3=x0, %4=x4, %5=x22, %6=x6, %7=x30, %8=x20, %9=x11, %10=x15, %11=x19, %12=x18, %13=x2, %14=x3, %15=x21, %16=x28, %17=x5, %18=x17, %19=x23, %20=x7, %21=x16, %22=x26, %23=x14, %24=x25, %25=x1)
@[expose] def decompress_ir_163 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [25],  -- %26
      .pure .trunc64to32 [25],  -- %27
      .pure .sub32 [1, 0],  -- %28
      .pure (.const32 0xffffffff#32) [],  -- %29
      .pure .trunc64to32 [27],  -- %30
      .pure .lsr32 [0, 2],  -- %31
      .pure .trunc64to32 [30],  -- %32
      .pure .shl32 [3, 0],  -- %33
      .pure (.const64 0x24#64) [],  -- %34
      .pure .add64 [31, 0],  -- %35
      .store .W32 0 7,  -- effect
      .pure .bic32 [4, 2],  -- %36
      .pure .zext32to64 [0],  -- %37
      .pure .zext32to64 [9]  -- %38
    ],
    term := .jump 423 [37, 34, 1, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 0, 35] }

theorem decompress_blk163_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_163 decompress_blk_163 = true := by
  decide +kernel

theorem decompress_blk163_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 163 decompress_blk_163 == some decompress_ir_163) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_164 : List (BitVec 8) :=
  [0x0b#8, 0x50#8, 0x83#8, 0x52#8, 0xe0#8, 0x03#8, 0x08#8, 0xaa#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0xcb#8, 0x00#8, 0xa0#8, 0x72#8, 0x41#8, 0x7d#8, 0x0b#8, 0x1b#8, 0x20#8, 0x01#8, 0x3f#8, 0xd6#8, 0xe8#8, 0x03#8, 0x00#8, 0xaa#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x68#8, 0x2a#8, 0x06#8, 0xf9#8]

@[expose] def decompress_blk_164 : FnMachBlock :=
  { startOff := 3904,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 11#5) 0x1a80#16 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 8#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .moveWide .W32 .MOVK (.gpr 11#5) 0x6#16 16 },
      { inst := .dataProc3 .W32 .MADD (.gpr 1#5) (.gpr 10#5) (.gpr 11#5) (.xzr) },
      { inst := .blr (.gpr 9#5), reloc := .blr 3 1 },
      { inst := .logicalShift .W64 .ORR (.gpr 8#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.gpr 19#5) 0xc50#64) }
    ],
    term := none }

-- Block 164 (%0=x8, %1=x10, %2=x9, %3=x19, %4=x28, %5=slot1, %6=x26, %7=x27, %8=x24, %9=x25, %10=x20, %11=x22)
@[expose] def decompress_ir_164 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x1a80#32) [],  -- %12
      .pure (.const64 0x0#64) [],  -- %13
      .pure .or64 [0, 13],  -- %14
      .pure (.const32 0x1#32) [],  -- %15
      .pure (.const32 0xffff#32) [],  -- %16
      .pure .and32 [4, 0],  -- %17
      .pure (.const32 0x60000#32) [],  -- %18
      .pure .or32 [1, 0],  -- %19
      .pure .trunc64to32 [18],  -- %20
      .pure .mul32 [0, 1],  -- %21
      .pure .zext32to64 [0],  -- %22
      .pure .zext32to64 [7],  -- %23
      .callIndirect 21 [9, 1, 0] 1,  -- %24
      .pure (.const64 0x0#64) [],  -- %25
      .pure .or64 [0, 1],  -- %26
      .pure (.const64 0x0#64) [],  -- %27
      .pure .or64 [0, 24],  -- %28
      .pure (.const64 0xc50#64) [],  -- %29
      .pure .add64 [26, 0],  -- %30
      .store .X64 0 4  -- effect
    ],
    term := .jump 165 [26, 25, 24, 4, 2, 23, 22, 21, 20, 19] }

theorem decompress_blk164_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_164 decompress_blk_164 = true := by
  decide +kernel

theorem decompress_blk164_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 164 decompress_blk_164 == some decompress_ir_164) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_165 : List (BitVec 8) :=
  [0xa9#8, 0x8f#8, 0x76#8, 0x29#8, 0xf7#8, 0x9b#8, 0x43#8, 0xa9#8, 0xe5#8, 0x03#8, 0x1c#8, 0x2a#8, 0xfe#8, 0x87#8, 0x49#8, 0x29#8, 0xe4#8, 0x0b#8, 0x40#8, 0xf9#8, 0xfc#8, 0x13#8, 0x40#8, 0xf9#8, 0xee#8, 0x03#8, 0x1a#8, 0x2a#8, 0xf3#8, 0x33#8, 0x40#8, 0xb9#8, 0xef#8, 0x4b#8, 0x40#8, 0xb9#8, 0xfa#8, 0x03#8, 0x09#8, 0x2a#8, 0x48#8, 0x9a#8, 0x00#8, 0xb4#8]

@[expose] def decompress_blk_165 : FnMachBlock :=
  { startOff := 3940,
    insts := [
      { inst := .ldp .W32 false (.gpr 9#5) (.gpr 3#5) (.Offset (.gpr 29#5) 0xffffffffffffffb4#64) },
      { inst := .ldp .W64 false (.gpr 23#5) (.gpr 6#5) (.Offset (.sp) 0x38#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 5#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .ldp .W32 false (.gpr 30#5) (.gpr 1#5) (.Offset (.sp) 0x4c#64) },
      { inst := .ldr .W64 .X64 false (.gpr 4#5) (.Offset (.sp) 0x10#64) },
      { inst := .ldr .W64 .X64 false (.gpr 28#5) (.Offset (.sp) 0x20#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 14#5) (.xzr) (.gpr 26#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 19#5) (.Offset (.sp) 0x30#64) },
      { inst := .ldr .W32 .W32 false (.gpr 15#5) (.Offset (.sp) 0x48#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 26#5) (.xzr) (.gpr 9#5) .LSL 0 }
    ],
    term := some { inst := .cbz .W64 false (.gpr 8#5) 0x1348#64 } }

-- Block 165 (%0=x28, %1=slot1, %2=x26, %3=x8, %4=x0, %5=x27, %6=x24, %7=x25, %8=x20, %9=x22)
@[expose] def decompress_ir_165 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 136) [],  -- %10
      .pure (.const64 0xffffffffffffffb4#64) [],  -- %11
      .pure .add64 [1, 0],  -- %12
      .load .X64 false true 0,  -- %13
      .pure .trunc64to32 [0],  -- %14
      .pure (.lsr64Imm 32) [1],  -- %15
      .pure .trunc64to32 [0],  -- %16
      .pure (.allocaAddr 0 32) [],  -- %17
      .loadPair64 0,  -- %18..%19
      .pure (.const32 0x0#32) [],  -- %20
      .pure .trunc64to32 [20],  -- %21
      .pure .or32 [1, 0],  -- %22
      .pure (.allocaAddr 0 52) [],  -- %23
      .load .X64 false true 0,  -- %24
      .pure .trunc64to32 [0],  -- %25
      .pure (.lsr64Imm 32) [1],  -- %26
      .pure .trunc64to32 [0],  -- %27
      .pure (.allocaAddr 0 8) [],  -- %28
      .load .X64 false true 0,  -- %29
      .pure (.const32 0x0#32) [],  -- %30
      .pure .trunc64to32 [28],  -- %31
      .pure .or32 [1, 0],  -- %32
      .pure (.allocaAddr 0 24) [],  -- %33
      .load .W32 false false 0,  -- %34
      .pure (.allocaAddr 0 48) [],  -- %35
      .load .W32 false false 0,  -- %36
      .pure (.const32 0x0#32) [],  -- %37
      .pure .or32 [0, 23],  -- %38
      .pure .zext32to64 [2],  -- %39
      .pure .zext32to64 [7],  -- %40
      .pure .zext32to64 [6],  -- %41
      .pure .zext32to64 [19],  -- %42
      .pure .zext32to64 [15],  -- %43
      .pure .zext32to64 [18],  -- %44
      .pure .zext32to64 [28],  -- %45
      .pure .zext32to64 [7],  -- %46
      .pure .zext32to64 [10],  -- %47
      .pure .zext32to64 [13],  -- %48
      .pure .zext32to64 [16],  -- %49
      .pure .zext32to64 [27],  -- %50
      .pure .zext32to64 [23],  -- %51
      .pure .zext32to64 [35],  -- %52
      .pure .zext32to64 [14],  -- %53
      .pure .zext32to64 [28]  -- %54
    ],
    term := .condBr (.eqZero64 51) 369 [49, 48, 15, 47, 25, 46, 14, 13, 36, 12, 53, 35, 11, 45, 10, 9, 8] 166 [50, 49, 48, 7, 47, 6, 25, 46, 5, 36, 4, 53, 35, 3, 2, 1, 45, 0] }

theorem decompress_blk165_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_165 decompress_blk_165 = true := by
  decide +kernel

theorem decompress_blk165_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 165 decompress_blk_165 == some decompress_ir_165) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_166 : List (BitVec 8) :=
  [0x08#8, 0x24#8, 0x40#8, 0xb9#8, 0xc9#8, 0x01#8, 0x80#8, 0x52#8, 0x09#8, 0x08#8, 0x00#8, 0xb9#8, 0x08#8, 0x21#8, 0x00#8, 0x71#8, 0x4b#8, 0x0a#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_166 : FnMachBlock :=
  { startOff := 3984,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0xe#16 0 },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 0#5) 0x8#64) },
      { inst := .addSubImm .W32 .SUBS (.gpr 8#5) (.gpr 8#5) 8#12 false }
    ],
    term := some { inst := .bCond .LT 0x148#64 } }

-- Block 166 (%0=x0, %1=x27, %2=x24, %3=x15, %4=x25, %5=x19, %6=x28, %7=x20, %8=x14, %9=x23, %10=x5, %11=x4, %12=x6, %13=x1, %14=x3, %15=x26, %16=x22, %17=x30)
@[expose] def decompress_ir_166 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x24#64) [],  -- %18
      .pure .add64 [18, 0],  -- %19
      .load .W32 false false 0,  -- %20
      .pure (.const32 0xe#32) [],  -- %21
      .pure (.const64 0x8#64) [],  -- %22
      .pure .add64 [22, 0],  -- %23
      .store .W32 0 2,  -- effect
      .pure (.const32 0x8#32) [],  -- %24
      .pure .sub32 [4, 0],  -- %25
      .pure .subFlags32 [5, 1],  -- %26
      .pure .zext32to64 [1],  -- %27
      .pure .zext32to64 [2]  -- %28
    ],
    term := .condBr (.flags .LT 2) 177 [28, 27, 1, 26, 25, 24, 22, 21, 20, 23, 19, 18, 17, 16, 15, 12, 11, 14, 13] 167 [28, 0, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11] }

theorem decompress_blk166_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_166 decompress_blk_166 = true := by
  decide +kernel

theorem decompress_blk166_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 166 decompress_blk_166 == some decompress_ir_166) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_167 : List (BitVec 8) :=
  [0x0b#8, 0x20#8, 0x40#8, 0xb9#8]

@[expose] def decompress_blk_167 : FnMachBlock :=
  { startOff := 4004,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.gpr 0#5) 0x20#64) }
    ],
    term := none }

-- Block 167 (%0=x0, %1=x8, %2=x27, %3=x24, %4=x15, %5=x25, %6=x19, %7=x28, %8=x20, %9=x14, %10=x23, %11=x5, %12=x4, %13=x6, %14=x1, %15=x3, %16=x26, %17=x22, %18=x30)
@[expose] def decompress_ir_167 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x20#64) [],  -- %19
      .pure .add64 [19, 0],  -- %20
      .load .W32 false false 0,  -- %21
      .pure .zext32to64 [0]  -- %22
    ],
    term := .jump 168 [0, 21, 22, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk167_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_167 decompress_blk_167 = true := by
  decide +kernel

theorem decompress_blk167_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 167 decompress_blk_167 == some decompress_ir_167) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_168 : List (BitVec 8) :=
  [0x69#8, 0x25#8, 0xc8#8, 0x1a#8, 0x08#8, 0x24#8, 0x00#8, 0xb9#8, 0x29#8, 0x1d#8, 0x00#8, 0x12#8, 0x3f#8, 0x5d#8, 0x00#8, 0x71#8, 0xa0#8, 0x0c#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_168 : FnMachBlock :=
  { startOff := 4008,
    insts := [
      { inst := .dataProc2 .W32 .LSRV (.gpr 9#5) (.gpr 11#5) (.gpr 8#5) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) },
      { inst := .logicalImm .W32 .AND (.gpr 9#5) (.gpr 9#5) 0xff000000ff#64 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 9#5) 23#12 false }
    ],
    term := some { inst := .bCond .EQ 0x194#64 } }

-- Block 168 (%0=x11, %1=x8, %2=x0, %3=x27, %4=x24, %5=x15, %6=x25, %7=x19, %8=x28, %9=x20, %10=x14, %11=x23, %12=x5, %13=x4, %14=x6, %15=x1, %16=x3, %17=x26, %18=x22, %19=x30)
@[expose] def decompress_ir_168 : BasicBlock :=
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
      .pure (.const32 0x17#32) [],  -- %28
      .pure .sub32 [1, 0],  -- %29
      .pure .subFlags32 [2, 1],  -- %30
      .pure .zext32to64 [3]  -- %31
    ],
    term := .condBr (.flags .EQ 1) 182 [28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 30, 29, 13, 12] 169 [28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 0, 30, 29, 13, 12, 15, 14] }

theorem decompress_blk168_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_168 decompress_blk_168 = true := by
  decide +kernel

theorem decompress_blk168_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 168 decompress_blk_168 == some decompress_ir_168) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_169 : List (BitVec 8) :=
  [0xf1#8, 0x03#8, 0x1b#8, 0x2a#8, 0xf5#8, 0x03#8, 0x18#8, 0x2a#8, 0xf2#8, 0x03#8, 0x0f#8, 0x2a#8, 0xfb#8, 0x03#8, 0x19#8, 0x2a#8, 0xf0#8, 0x03#8, 0x13#8, 0x2a#8, 0xe2#8, 0x03#8, 0x1c#8, 0xaa#8, 0xeb#8, 0x03#8, 0x14#8, 0x2a#8, 0xfc#8, 0x03#8, 0x0e#8, 0x2a#8, 0xf9#8, 0x03#8, 0x17#8, 0xaa#8, 0xaf#8, 0xd3#8, 0x7a#8, 0x29#8, 0xf7#8, 0x03#8, 0x05#8, 0x2a#8, 0xe5#8, 0x03#8, 0x04#8, 0xaa#8, 0xe4#8, 0x03#8, 0x06#8, 0xaa#8, 0xb3#8, 0x1b#8, 0x7c#8, 0xa9#8, 0xf8#8, 0x03#8, 0x01#8, 0x2a#8, 0xae#8, 0x07#8, 0x7e#8, 0xa9#8, 0xa7#8, 0x03#8, 0x5f#8, 0xb8#8, 0x3f#8, 0xc5#8, 0x00#8, 0x71#8, 0x81#8, 0x6c#8, 0x01#8, 0x54#8]

@[expose] def decompress_blk_169 : FnMachBlock :=
  { startOff := 4028,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 17#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 21#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 18#5) (.xzr) (.gpr 15#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 27#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 16#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 28#5) (.xzr) (.gpr 14#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 25#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .ldp .W32 false (.gpr 15#5) (.gpr 20#5) (.Offset (.gpr 29#5) 0xffffffffffffffd4#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 23#5) (.xzr) (.gpr 5#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 5#5) (.xzr) (.gpr 4#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 4#5) (.xzr) (.gpr 6#5) .LSL 0 },
      { inst := .ldp .W64 false (.gpr 19#5) (.gpr 6#5) (.Offset (.gpr 29#5) 0xffffffffffffffc0#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 24#5) (.xzr) (.gpr 1#5) .LSL 0 },
      { inst := .ldp .W64 false (.gpr 14#5) (.gpr 1#5) (.Offset (.gpr 29#5) 0xffffffffffffffe0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 7#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff0#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 9#5) 49#12 false }
    ],
    term := some { inst := .bCond .NE 0x2d90#64 } }

-- Block 169 (%0=x27, %1=x24, %2=x15, %3=x25, %4=x19, %5=x28, %6=x20, %7=x14, %8=x23, %9=x5, %10=x4, %11=x6, %12=x1, %13=x9, %14=x8, %15=x0, %16=x22, %17=x30, %18=x3, %19=x26)
@[expose] def decompress_ir_169 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %20
      .pure .trunc64to32 [20],  -- %21
      .pure .or32 [1, 0],  -- %22
      .pure (.const32 0x0#32) [],  -- %23
      .pure .trunc64to32 [22],  -- %24
      .pure .or32 [1, 0],  -- %25
      .pure (.const32 0x0#32) [],  -- %26
      .pure .trunc64to32 [24],  -- %27
      .pure .or32 [1, 0],  -- %28
      .pure (.const32 0x0#32) [],  -- %29
      .pure .trunc64to32 [26],  -- %30
      .pure .or32 [1, 0],  -- %31
      .pure (.const32 0x0#32) [],  -- %32
      .pure .trunc64to32 [28],  -- %33
      .pure .or32 [1, 0],  -- %34
      .pure (.const64 0x0#64) [],  -- %35
      .pure .or64 [0, 30],  -- %36
      .pure (.const32 0x0#32) [],  -- %37
      .pure .trunc64to32 [31],  -- %38
      .pure .or32 [1, 0],  -- %39
      .pure (.const32 0x0#32) [],  -- %40
      .pure .trunc64to32 [33],  -- %41
      .pure .or32 [1, 0],  -- %42
      .pure (.const64 0x0#64) [],  -- %43
      .pure .or64 [0, 35],  -- %44
      .pure (.allocaAddr 0 136) [],  -- %45
      .pure (.const64 0xffffffffffffffd4#64) [],  -- %46
      .pure .add64 [1, 0],  -- %47
      .load .X64 false true 0,  -- %48
      .pure .trunc64to32 [0],  -- %49
      .pure (.lsr64Imm 32) [1],  -- %50
      .pure .trunc64to32 [0],  -- %51
      .pure (.const32 0x0#32) [],  -- %52
      .pure .trunc64to32 [43],  -- %53
      .pure .or32 [1, 0],  -- %54
      .pure (.const64 0x0#64) [],  -- %55
      .pure .or64 [0, 45],  -- %56
      .pure (.const64 0x0#64) [],  -- %57
      .pure .or64 [0, 46],  -- %58
      .pure (.allocaAddr 0 136) [],  -- %59
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %60
      .pure .add64 [1, 0],  -- %61
      .loadPair64 0,  -- %62..%63
      .pure (.const32 0x0#32) [],  -- %64
      .pure .trunc64to32 [52],  -- %65
      .pure .or32 [1, 0],  -- %66
      .pure (.allocaAddr 0 136) [],  -- %67
      .pure (.const64 0xffffffffffffffe0#64) [],  -- %68
      .pure .add64 [1, 0],  -- %69
      .loadPair64 0,  -- %70..%71
      .pure (.allocaAddr 0 136) [],  -- %72
      .pure (.const64 0xfffffffffffffff0#64) [],  -- %73
      .pure .add64 [1, 0],  -- %74
      .load .W32 false false 0,  -- %75
      .pure .trunc64to32 [62],  -- %76
      .pure (.const32 0x31#32) [],  -- %77
      .pure .sub32 [1, 0],  -- %78
      .pure .subFlags32 [2, 1],  -- %79
      .pure .zext32to64 [28],  -- %80
      .pure .zext32to64 [41],  -- %81
      .pure .zext32to64 [32],  -- %82
      .pure .zext32to64 [54],  -- %83
      .pure .zext32to64 [58],  -- %84
      .pure .zext32to64 [42],  -- %85
      .pure .zext32to64 [63],  -- %86
      .pure .zext32to64 [32],  -- %87
      .pure .zext32to64 [12],  -- %88
      .pure .zext32to64 [54],  -- %89
      .pure .zext32to64 [58],  -- %90
      .pure .zext32to64 [24],  -- %91
      .pure .zext32to64 [63],  -- %92
      .pure .zext32to64 [67],  -- %93
      .pure .zext32to64 [27],  -- %94
      .pure .zext32to64 [60],  -- %95
      .pure .zext32to64 [73],  -- %96
      .pure .zext32to64 [21],  -- %97
      .pure .zext32to64 [58],  -- %98
      .pure .zext32to64 [44],  -- %99
      .pure .zext32to64 [57],  -- %100
      .pure .zext32to64 [69],  -- %101
      .pure .zext32to64 [50],  -- %102
      .pure .zext32to64 [53]  -- %103
    ],
    term := .condBr (.flags .NE 24) 602 [87, 40, 86, 23, 22, 21, 41, 20, 67, 85, 19, 18, 47, 17, 16, 15, 14, 13, 12, 84, 33, 45, 59, 32] 170 [89, 88, 85, 11, 59, 67, 10, 86, 9, 8, 7, 84, 6, 5, 45, 47, 4, 3, 2, 87, 40, 1, 0, 41, 33, 32] }

theorem decompress_blk169_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_169 decompress_blk_169 = true := by
  decide +kernel

theorem decompress_blk169_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 169 decompress_blk_169 == some decompress_ir_169) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_170 : List (BitVec 8) :=
  [0xe9#8, 0x01#8, 0x80#8, 0x52#8, 0x08#8, 0x21#8, 0x00#8, 0x71#8, 0x09#8, 0x08#8, 0x00#8, 0xb9#8, 0x0b#8, 0x02#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_170 : FnMachBlock :=
  { startOff := 4104,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0xf#16 0 },
      { inst := .addSubImm .W32 .SUBS (.gpr 8#5) (.gpr 8#5) 8#12 false },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 0#5) 0x8#64) }
    ],
    term := some { inst := .bCond .LT 0x40#64 } }

-- Block 170 (%0=x8, %1=x0, %2=x3, %3=x18, %4=x25, %5=x2, %6=x21, %7=x30, %8=x24, %9=x16, %10=x17, %11=x26, %12=x7, %13=x11, %14=x4, %15=x5, %16=x23, %17=x28, %18=x27, %19=x22, %20=x6, %21=x20, %22=x15, %23=x19, %24=x14, %25=x1)
@[expose] def decompress_ir_170 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0xf#32) [],  -- %26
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
    term := .condBr (.flags .LT 4) 172 [32, 31, 30, 29, 28, 33, 27, 26, 25, 24, 23, 22, 21, 1, 15, 14, 13, 12, 11, 17, 19, 18, 16, 10, 20, 9] 171 [21, 33, 26, 20, 19, 18, 30, 17, 29, 25, 16, 31, 28, 24, 0, 23, 15, 27, 32] }

theorem decompress_blk170_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_170 decompress_blk_170 = true := by
  decide +kernel

theorem decompress_blk170_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 170 decompress_blk_170 == some decompress_ir_170) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_171 : List (BitVec 8) :=
  [0xf4#8, 0x03#8, 0x0b#8, 0x2a#8, 0x0b#8, 0x20#8, 0x40#8, 0xb9#8, 0xe1#8, 0x03#8, 0x18#8, 0x2a#8, 0xe6#8, 0x03#8, 0x04#8, 0xaa#8, 0xe4#8, 0x03#8, 0x05#8, 0xaa#8, 0xe5#8, 0x03#8, 0x17#8, 0x2a#8, 0xf7#8, 0x03#8, 0x19#8, 0xaa#8, 0xee#8, 0x03#8, 0x1c#8, 0x2a#8, 0xfc#8, 0x03#8, 0x02#8, 0xaa#8, 0xf3#8, 0x03#8, 0x10#8, 0x2a#8, 0xf9#8, 0x03#8, 0x1b#8, 0x2a#8, 0xef#8, 0x03#8, 0x12#8, 0x2a#8, 0xf8#8, 0x03#8, 0x15#8, 0x2a#8, 0xfb#8, 0x03#8, 0x11#8, 0x2a#8, 0x3d#8, 0x02#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_171 : FnMachBlock :=
  { startOff := 4120,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 20#5) (.xzr) (.gpr 11#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.gpr 0#5) 0x20#64) },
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
      { inst := .logicalShift .W32 .ORR (.gpr 27#5) (.xzr) (.gpr 17#5) .LSL 0 }
    ],
    term := some { inst := .b 0x8f4#64 } }

-- Block 171 (%0=x11, %1=x0, %2=x24, %3=x4, %4=x5, %5=x23, %6=x25, %7=x28, %8=x2, %9=x16, %10=x27, %11=x18, %12=x21, %13=x17, %14=x8, %15=x26, %16=x22, %17=x30, %18=x3)
@[expose] def decompress_ir_171 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %19
      .pure .trunc64to32 [19],  -- %20
      .pure .or32 [1, 0],  -- %21
      .pure (.const64 0x20#64) [],  -- %22
      .pure .add64 [21, 0],  -- %23
      .load .W32 false false 0,  -- %24
      .pure (.const32 0x0#32) [],  -- %25
      .pure .trunc64to32 [23],  -- %26
      .pure .or32 [1, 0],  -- %27
      .pure (.const64 0x0#64) [],  -- %28
      .pure .or64 [0, 25],  -- %29
      .pure (.const64 0x0#64) [],  -- %30
      .pure .or64 [0, 26],  -- %31
      .pure (.const32 0x0#32) [],  -- %32
      .pure .trunc64to32 [27],  -- %33
      .pure .or32 [1, 0],  -- %34
      .pure (.const64 0x0#64) [],  -- %35
      .pure .or64 [0, 29],  -- %36
      .pure (.const32 0x0#32) [],  -- %37
      .pure .trunc64to32 [30],  -- %38
      .pure .or32 [1, 0],  -- %39
      .pure (.const64 0x0#64) [],  -- %40
      .pure .or64 [0, 32],  -- %41
      .pure (.const32 0x0#32) [],  -- %42
      .pure .trunc64to32 [33],  -- %43
      .pure .or32 [1, 0],  -- %44
      .pure (.const32 0x0#32) [],  -- %45
      .pure .trunc64to32 [35],  -- %46
      .pure .or32 [1, 0],  -- %47
      .pure (.const32 0x0#32) [],  -- %48
      .pure .trunc64to32 [37],  -- %49
      .pure .or32 [1, 0],  -- %50
      .pure (.const32 0x0#32) [],  -- %51
      .pure .trunc64to32 [39],  -- %52
      .pure .or32 [1, 0],  -- %53
      .pure (.const32 0x0#32) [],  -- %54
      .pure .trunc64to32 [41],  -- %55
      .pure .or32 [1, 0],  -- %56
      .pure .zext32to64 [32],  -- %57
      .pure .zext32to64 [1],  -- %58
      .pure .zext32to64 [5],  -- %59
      .pure .zext32to64 [9],  -- %60
      .pure .zext32to64 [13],  -- %61
      .pure .zext32to64 [17],  -- %62
      .pure .zext32to64 [41],  -- %63
      .pure .zext32to64 [24],  -- %64
      .pure .zext32to64 [30],  -- %65
      .pure .zext32to64 [38]  -- %66
    ],
    term := .jump 260 [9, 52, 65, 51, 8, 7, 6, 5, 4, 25, 3, 2, 30, 1, 35, 37, 0, 50, 49, 48] }

theorem decompress_blk171_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_171 decompress_blk_171 = true := by
  decide +kernel

theorem decompress_blk171_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 171 decompress_blk_171 == some decompress_ir_171) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_172 : List (BitVec 8) :=
  [0xe9#8, 0x03#8, 0x03#8, 0x2a#8, 0xf2#8, 0x4b#8, 0x00#8, 0xb9#8, 0xf2#8, 0x03#8, 0x19#8, 0xaa#8, 0xf9#8, 0x03#8, 0x02#8, 0xaa#8, 0xe2#8, 0x03#8, 0x15#8, 0x2a#8, 0xf5#8, 0x03#8, 0x09#8, 0x2a#8, 0x09#8, 0x00#8, 0x40#8, 0xf9#8, 0xe3#8, 0x03#8, 0x1e#8, 0x2a#8, 0xfe#8, 0x03#8, 0x18#8, 0x2a#8, 0xf8#8, 0x03#8, 0x10#8, 0x2a#8, 0xf0#8, 0x03#8, 0x11#8, 0x2a#8, 0xf1#8, 0x03#8, 0x1a#8, 0x2a#8, 0x2a#8, 0x09#8, 0x40#8, 0xb9#8, 0xfa#8, 0x03#8, 0x07#8, 0x2a#8, 0xe7#8, 0x03#8, 0x0b#8, 0x2a#8, 0x4a#8, 0x05#8, 0x00#8, 0x51#8, 0x04#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_172 : FnMachBlock :=
  { startOff := 4180,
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

-- Block 172 (%0=x3, %1=x18, %2=x25, %3=x2, %4=x21, %5=x0, %6=x30, %7=x24, %8=x16, %9=x17, %10=x26, %11=x7, %12=x11, %13=x8, %14=x22, %15=x6, %16=x20, %17=x15, %18=x19, %19=x28, %20=x5, %21=x23, %22=x27, %23=x14, %24=x4, %25=x1)
@[expose] def decompress_ir_172 : BasicBlock :=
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
    term := .jump 174 [9, 8, 7, 42, 44, 6, 5, 4, 3, 2, 1, 0, 36, 71, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51] }

theorem decompress_blk172_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_172 decompress_blk_172 = true := by
  decide +kernel

theorem decompress_blk172_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 172 decompress_blk_172 == some decompress_ir_172) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_173 : List (BitVec 8) :=
  [0x08#8, 0x21#8, 0x00#8, 0x31#8, 0x4a#8, 0x05#8, 0x00#8, 0x51#8, 0x25#8, 0x43#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_173 : FnMachBlock :=
  { startOff := 4248,
    insts := [
      { inst := .addSubImm .W32 .ADDS (.gpr 8#5) (.gpr 8#5) 8#12 false },
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .bCond .PL 0x864#64 } }

-- Block 173 (%0=x8, %1=x10, %2=x30, %3=x3, %4=x4, %5=x5, %6=x23, %7=x18, %8=x28, %9=x7, %10=x25, %11=x24, %12=x27, %13=x2, %14=x16, %15=x17, %16=x21, %17=x11, %18=x0, %19=x26, %20=x9, %21=x22, %22=x6, %23=x20, %24=x15, %25=x19, %26=x14, %27=x1)
@[expose] def decompress_ir_173 : BasicBlock :=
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
    term := .condBr (.flags .PL 6) 259 [35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 2, 19, 16] 174 [1, 21, 24, 27, 30, 28, 18, 22, 23, 26, 35, 34, 17, 19, 0, 16, 15, 14, 13, 12, 29, 32, 31, 25, 11, 33, 10] }

theorem decompress_blk173_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_173 decompress_blk_173 = true := by
  decide +kernel

theorem decompress_blk173_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 173 decompress_blk_173 == some decompress_ir_173) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_174 : List (BitVec 8) :=
  [0x5f#8, 0x05#8, 0x00#8, 0x31#8, 0xe0#8, 0x51#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_174 : FnMachBlock :=
  { startOff := 4260,
    insts := [
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0xa3c#64 } }

-- Block 174 (%0=x10, %1=x21, %2=x2, %3=x25, %4=x18, %5=x7, %6=x26, %7=x17, %8=x16, %9=x24, %10=x30, %11=x3, %12=x9, %13=x0, %14=x8, %15=x22, %16=x6, %17=x20, %18=x15, %19=x19, %20=x28, %21=x5, %22=x23, %23=x27, %24=x14, %25=x4, %26=x1)
@[expose] def decompress_ir_174 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [26],  -- %27
      .pure (.const32 0x1#32) [],  -- %28
      .pure .add32 [1, 0],  -- %29
      .pure .addFlags32 [2, 1]  -- %30
    ],
    term := .condBr (.flags .EQ 0) 274 [29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] 175 [18, 17, 16, 30, 20, 19, 5, 9, 8, 26, 10, 25, 27, 21, 7, 28, 22, 23, 29, 24, 15, 14, 13, 12, 11, 6, 4] }

theorem decompress_blk174_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_174 decompress_blk_174 = true := by
  decide +kernel

theorem decompress_blk174_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 174 decompress_blk_174 == some decompress_ir_174) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_175 : List (BitVec 8) :=
  [0x2c#8, 0x01#8, 0x40#8, 0xf9#8, 0x0b#8, 0x20#8, 0x40#8, 0xb9#8, 0x8d#8, 0x15#8, 0x40#8, 0x38#8, 0x2c#8, 0x01#8, 0x00#8, 0xf9#8, 0x0c#8, 0x41#8, 0x00#8, 0x11#8, 0xab#8, 0x21#8, 0x0b#8, 0x2a#8, 0x2d#8, 0x0d#8, 0x40#8, 0xb9#8, 0x0b#8, 0x30#8, 0x04#8, 0x29#8, 0xac#8, 0x05#8, 0x00#8, 0x31#8, 0x2a#8, 0x31#8, 0x01#8, 0x29#8, 0x23#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_175 : FnMachBlock :=
  { startOff := 4268,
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

-- Block 175 (%0=x9, %1=x0, %2=x8, %3=x10, %4=x30, %5=x3, %6=x4, %7=x5, %8=x23, %9=x18, %10=x28, %11=x7, %12=x25, %13=x24, %14=x27, %15=x2, %16=x16, %17=x17, %18=x21, %19=x26, %20=x22, %21=x6, %22=x20, %23=x15, %24=x19, %25=x14, %26=x1)
@[expose] def decompress_ir_175 : BasicBlock :=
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
    term := .condBr (.flags .CC 9) 173 [57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 1, 58, 40, 59, 39, 38, 37, 36, 35, 34, 33] 176 [59, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 0, 58, 40, 39, 38, 37, 36, 35, 34, 33] }

theorem decompress_blk175_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_175 decompress_blk_175 = true := by
  decide +kernel

theorem decompress_blk175_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 175 decompress_blk_175 == some decompress_ir_175) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_176 : List (BitVec 8) :=
  [0x2c#8, 0x11#8, 0x40#8, 0xb9#8, 0x8c#8, 0x05#8, 0x00#8, 0x11#8, 0x2c#8, 0x11#8, 0x00#8, 0xb9#8, 0xed#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_176 : FnMachBlock :=
  { startOff := 4312,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 12#5) (.gpr 12#5) 1#12 false },
      { inst := .str .W32 (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) }
    ],
    term := some { inst := .b 0xffffffffffffffb4#64 } }

-- Block 176 (%0=x9, %1=x8, %2=x10, %3=x30, %4=x3, %5=x4, %6=x5, %7=x23, %8=x18, %9=x28, %10=x7, %11=x25, %12=x24, %13=x27, %14=x2, %15=x16, %16=x17, %17=x21, %18=x11, %19=x0, %20=x26, %21=x22, %22=x6, %23=x20, %24=x15, %25=x19, %26=x14, %27=x1)
@[expose] def decompress_ir_176 : BasicBlock :=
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
    term := .jump 173 [33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 34, 13, 12, 11, 10, 9, 8, 7] }

theorem decompress_blk176_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_176 decompress_blk_176 = true := by
  decide +kernel

theorem decompress_blk176_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 176 decompress_blk_176 == some decompress_ir_176) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_177 : List (BitVec 8) :=
  [0x09#8, 0x00#8, 0x40#8, 0xf9#8, 0xf1#8, 0x03#8, 0x1b#8, 0x2a#8, 0x2a#8, 0x09#8, 0x40#8, 0xb9#8, 0x4a#8, 0x05#8, 0x00#8, 0x51#8, 0x04#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_177 : FnMachBlock :=
  { startOff := 4328,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 17#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 9#5) 0x8#64) },
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .b 0x10#64 } }

-- Block 177 (%0=x0, %1=x27, %2=x8, %3=x24, %4=x15, %5=x25, %6=x28, %7=x20, %8=x14, %9=x19, %10=x23, %11=x5, %12=x4, %13=x6, %14=x1, %15=x22, %16=x30, %17=x3, %18=x26)
@[expose] def decompress_ir_177 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .X64 false true 18,  -- %19
      .pure (.const32 0x0#32) [],  -- %20
      .pure .trunc64to32 [19],  -- %21
      .pure .or32 [1, 0],  -- %22
      .pure (.const64 0x8#64) [],  -- %23
      .pure .add64 [4, 0],  -- %24
      .load .W32 false false 0,  -- %25
      .pure (.const32 0x1#32) [],  -- %26
      .pure .sub32 [1, 0],  -- %27
      .pure .zext32to64 [0],  -- %28
      .pure .zext32to64 [6]  -- %29
    ],
    term := .jump 179 [1, 10, 29, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 28, 14, 13, 12, 0, 11] }

theorem decompress_blk177_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_177 decompress_blk_177 = true := by
  decide +kernel

theorem decompress_blk177_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 177 decompress_blk_177 == some decompress_ir_177) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_178 : List (BitVec 8) :=
  [0x08#8, 0x21#8, 0x00#8, 0x31#8, 0x4a#8, 0x05#8, 0x00#8, 0x51#8, 0x25#8, 0xf5#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_178 : FnMachBlock :=
  { startOff := 4348,
    insts := [
      { inst := .addSubImm .W32 .ADDS (.gpr 8#5) (.gpr 8#5) 8#12 false },
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .bCond .PL 0xfffffffffffffea4#64 } }

-- Block 178 (%0=x8, %1=x10, %2=x11, %3=x0, %4=x27, %5=x24, %6=x15, %7=x25, %8=x19, %9=x28, %10=x20, %11=x14, %12=x23, %13=x5, %14=x4, %15=x6, %16=x1, %17=x9, %18=x3, %19=x26, %20=x22, %21=x30, %22=x17)
@[expose] def decompress_ir_178 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [22],  -- %23
      .pure (.const32 0x8#32) [],  -- %24
      .pure .add32 [1, 0],  -- %25
      .pure .addFlags32 [2, 1],  -- %26
      .pure .trunc64to32 [25],  -- %27
      .pure (.const32 0x1#32) [],  -- %28
      .pure .sub32 [1, 0],  -- %29
      .pure .zext32to64 [4],  -- %30
      .pure .zext32to64 [1],  -- %31
      .pure .zext32to64 [6]  -- %32
    ],
    term := .condBr (.flags .PL 6) 168 [30, 2, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 14, 13, 12, 11] 179 [1, 15, 29, 0, 27, 26, 25, 23, 22, 21, 24, 20, 19, 18, 17, 16, 28, 12, 11, 14, 10, 13] }

theorem decompress_blk178_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_178 decompress_blk_178 = true := by
  decide +kernel

theorem decompress_blk178_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 178 decompress_blk_178 == some decompress_ir_178) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_179 : List (BitVec 8) :=
  [0x5f#8, 0x05#8, 0x00#8, 0x31#8, 0x20#8, 0xb1#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_179 : FnMachBlock :=
  { startOff := 4360,
    insts := [
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0x1624#64 } }

-- Block 179 (%0=x10, %1=x9, %2=x0, %3=x8, %4=x24, %5=x15, %6=x25, %7=x28, %8=x20, %9=x14, %10=x19, %11=x23, %12=x5, %13=x4, %14=x6, %15=x1, %16=x27, %17=x22, %18=x30, %19=x3, %20=x17, %21=x26)
@[expose] def decompress_ir_179 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [21],  -- %22
      .pure (.const32 0x1#32) [],  -- %23
      .pure .add32 [1, 0],  -- %24
      .pure .addFlags32 [2, 1]  -- %25
    ],
    term := .condBr (.flags .EQ 0) 412 [21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 8, 7, 6, 5, 4] 180 [24, 23, 22, 25, 9, 21, 20, 19, 15, 18, 17, 16, 14, 13, 12, 11, 10, 6, 4, 8, 7, 5] }

theorem decompress_blk179_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_179 decompress_blk_179 = true := by
  decide +kernel

theorem decompress_blk179_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 179 decompress_blk_179 == some decompress_ir_179) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_180 : List (BitVec 8) :=
  [0x2c#8, 0x01#8, 0x40#8, 0xf9#8, 0x0b#8, 0x20#8, 0x40#8, 0xb9#8, 0x8d#8, 0x15#8, 0x40#8, 0x38#8, 0x2c#8, 0x01#8, 0x00#8, 0xf9#8, 0x0c#8, 0x41#8, 0x00#8, 0x11#8, 0xab#8, 0x21#8, 0x0b#8, 0x2a#8, 0x2d#8, 0x0d#8, 0x40#8, 0xb9#8, 0x0b#8, 0x30#8, 0x04#8, 0x29#8, 0xac#8, 0x05#8, 0x00#8, 0x31#8, 0x2a#8, 0x31#8, 0x01#8, 0x29#8, 0x23#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_180 : FnMachBlock :=
  { startOff := 4368,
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

-- Block 180 (%0=x9, %1=x0, %2=x8, %3=x10, %4=x27, %5=x24, %6=x15, %7=x25, %8=x19, %9=x28, %10=x20, %11=x14, %12=x23, %13=x5, %14=x4, %15=x6, %16=x1, %17=x3, %18=x26, %19=x22, %20=x30, %21=x17)
@[expose] def decompress_ir_180 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .X64 false true 21,  -- %22
      .pure (.const64 0x20#64) [],  -- %23
      .pure .add64 [22, 0],  -- %24
      .load .W32 false false 0,  -- %25
      .pure (.const64 0x1#64) [],  -- %26
      .pure .add64 [4, 0],  -- %27
      .load .B8 false false 5,  -- %28
      .store .X64 28 1,  -- effect
      .pure .trunc64to32 [26],  -- %29
      .pure (.const32 0x10#32) [],  -- %30
      .pure .add32 [1, 0],  -- %31
      .pure (.shl32Imm 8) [6],  -- %32
      .pure .or32 [4, 0],  -- %33
      .pure (.const64 0xc#64) [],  -- %34
      .pure .add64 [34, 0],  -- %35
      .load .W32 false false 0,  -- %36
      .pure .zext32to64 [3],  -- %37
      .pure .zext32to64 [6],  -- %38
      .pure (.shl64Imm 32) [0],  -- %39
      .pure .or64 [2, 0],  -- %40
      .pure (.const64 0x20#64) [],  -- %41
      .pure .add64 [40, 0],  -- %42
      .store .X64 0 2,  -- effect
      .pure (.const32 0x1#32) [],  -- %43
      .pure .add32 [7, 0],  -- %44
      .pure .addFlags32 [8, 1],  -- %45
      .pure .trunc64to32 [42],  -- %46
      .pure .zext32to64 [0],  -- %47
      .pure .zext32to64 [3],  -- %48
      .pure (.shl64Imm 32) [0],  -- %49
      .pure .or64 [2, 0],  -- %50
      .pure (.const64 0x8#64) [],  -- %51
      .pure .add64 [51, 0],  -- %52
      .store .X64 0 2,  -- effect
      .pure .zext32to64 [19],  -- %53
      .pure .zext32to64 [20]  -- %54
    ],
    term := .condBr (.flags .CC 9) 178 [52, 51, 1, 53, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 54, 37, 36, 35, 34, 33] 181 [54, 52, 51, 0, 53, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33] }

theorem decompress_blk180_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_180 decompress_blk_180 = true := by
  decide +kernel

theorem decompress_blk180_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 180 decompress_blk_180 == some decompress_ir_180) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_181 : List (BitVec 8) :=
  [0x2c#8, 0x11#8, 0x40#8, 0xb9#8, 0x8c#8, 0x05#8, 0x00#8, 0x11#8, 0x2c#8, 0x11#8, 0x00#8, 0xb9#8, 0xed#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_181 : FnMachBlock :=
  { startOff := 4412,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 12#5) (.gpr 12#5) 1#12 false },
      { inst := .str .W32 (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) }
    ],
    term := some { inst := .b 0xffffffffffffffb4#64 } }

-- Block 181 (%0=x9, %1=x8, %2=x10, %3=x11, %4=x0, %5=x27, %6=x24, %7=x15, %8=x25, %9=x19, %10=x28, %11=x20, %12=x14, %13=x23, %14=x5, %15=x4, %16=x6, %17=x1, %18=x3, %19=x26, %20=x22, %21=x30, %22=x17)
@[expose] def decompress_ir_181 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x10#64) [],  -- %23
      .pure .add64 [23, 0],  -- %24
      .load .W32 false false 0,  -- %25
      .pure (.const32 0x1#32) [],  -- %26
      .pure .add32 [1, 0],  -- %27
      .pure (.const64 0x10#64) [],  -- %28
      .pure .add64 [28, 0],  -- %29
      .store .W32 0 2  -- effect
    ],
    term := .jump 178 [28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 29, 11, 10, 9, 8, 7] }

theorem decompress_blk181_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_181 decompress_blk_181 = true := by
  decide +kernel

theorem decompress_blk181_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 181 decompress_blk_181 == some decompress_ir_181) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_182 : List (BitVec 8) :=
  [0xf1#8, 0x03#8, 0x1b#8, 0x2a#8, 0xf5#8, 0x03#8, 0x18#8, 0x2a#8, 0xf2#8, 0x03#8, 0x0f#8, 0x2a#8, 0xfb#8, 0x03#8, 0x19#8, 0x2a#8, 0xf0#8, 0x03#8, 0x13#8, 0x2a#8, 0xe2#8, 0x03#8, 0x1c#8, 0xaa#8, 0xeb#8, 0x03#8, 0x14#8, 0x2a#8, 0xfc#8, 0x03#8, 0x0e#8, 0x2a#8, 0xf9#8, 0x03#8, 0x17#8, 0xaa#8, 0xaf#8, 0xd3#8, 0x7a#8, 0x29#8, 0xf7#8, 0x03#8, 0x05#8, 0x2a#8, 0xe5#8, 0x03#8, 0x04#8, 0xaa#8, 0xe4#8, 0x03#8, 0x06#8, 0xaa#8, 0xb3#8, 0x1b#8, 0x7c#8, 0xa9#8, 0xf8#8, 0x03#8, 0x01#8, 0x2a#8, 0xae#8, 0x07#8, 0x7e#8, 0xa9#8, 0xa7#8, 0x03#8, 0x5f#8, 0xb8#8]

@[expose] def decompress_blk_182 : FnMachBlock :=
  { startOff := 4428,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 17#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 21#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 18#5) (.xzr) (.gpr 15#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 27#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 16#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 28#5) (.xzr) (.gpr 14#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 25#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .ldp .W32 false (.gpr 15#5) (.gpr 20#5) (.Offset (.gpr 29#5) 0xffffffffffffffd4#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 23#5) (.xzr) (.gpr 5#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 5#5) (.xzr) (.gpr 4#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 4#5) (.xzr) (.gpr 6#5) .LSL 0 },
      { inst := .ldp .W64 false (.gpr 19#5) (.gpr 6#5) (.Offset (.gpr 29#5) 0xffffffffffffffc0#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 24#5) (.xzr) (.gpr 1#5) .LSL 0 },
      { inst := .ldp .W64 false (.gpr 14#5) (.gpr 1#5) (.Offset (.gpr 29#5) 0xffffffffffffffe0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 7#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff0#64) }
    ],
    term := none }

-- Block 182 (%0=x27, %1=x24, %2=x15, %3=x25, %4=x19, %5=x28, %6=x20, %7=x14, %8=x23, %9=x5, %10=x4, %11=x6, %12=x1, %13=x3, %14=x26, %15=x8, %16=x0, %17=x22, %18=x30)
@[expose] def decompress_ir_182 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %19
      .pure .trunc64to32 [19],  -- %20
      .pure .or32 [1, 0],  -- %21
      .pure (.const32 0x0#32) [],  -- %22
      .pure .trunc64to32 [21],  -- %23
      .pure .or32 [1, 0],  -- %24
      .pure (.const32 0x0#32) [],  -- %25
      .pure .trunc64to32 [23],  -- %26
      .pure .or32 [1, 0],  -- %27
      .pure (.const32 0x0#32) [],  -- %28
      .pure .trunc64to32 [25],  -- %29
      .pure .or32 [1, 0],  -- %30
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
      .pure (.allocaAddr 0 136) [],  -- %44
      .pure (.const64 0xffffffffffffffd4#64) [],  -- %45
      .pure .add64 [1, 0],  -- %46
      .load .X64 false true 0,  -- %47
      .pure .trunc64to32 [0],  -- %48
      .pure (.lsr64Imm 32) [1],  -- %49
      .pure .trunc64to32 [0],  -- %50
      .pure (.const32 0x0#32) [],  -- %51
      .pure .trunc64to32 [42],  -- %52
      .pure .or32 [1, 0],  -- %53
      .pure (.const64 0x0#64) [],  -- %54
      .pure .or64 [0, 44],  -- %55
      .pure (.const64 0x0#64) [],  -- %56
      .pure .or64 [0, 45],  -- %57
      .pure (.allocaAddr 0 136) [],  -- %58
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %59
      .pure .add64 [1, 0],  -- %60
      .loadPair64 0,  -- %61..%62
      .pure (.const32 0x0#32) [],  -- %63
      .pure .trunc64to32 [51],  -- %64
      .pure .or32 [1, 0],  -- %65
      .pure (.allocaAddr 0 136) [],  -- %66
      .pure (.const64 0xffffffffffffffe0#64) [],  -- %67
      .pure .add64 [1, 0],  -- %68
      .loadPair64 0,  -- %69..%70
      .pure (.allocaAddr 0 136) [],  -- %71
      .pure (.const64 0xfffffffffffffff0#64) [],  -- %72
      .pure .add64 [1, 0],  -- %73
      .load .W32 false false 0,  -- %74
      .pure .zext32to64 [0],  -- %75
      .pure .zext32to64 [37],  -- %76
      .pure .zext32to64 [26],  -- %77
      .pure .zext32to64 [29],  -- %78
      .pure .zext32to64 [51],  -- %79
      .pure .zext32to64 [55],  -- %80
      .pure .zext32to64 [39],  -- %81
      .pure .zext32to64 [60],  -- %82
      .pure .zext32to64 [29],  -- %83
      .pure .zext32to64 [50],  -- %84
      .pure .zext32to64 [54],  -- %85
      .pure .zext32to64 [20]  -- %86
    ],
    term := .jump 183 [73, 72, 11, 71, 10, 70, 69, 24, 68, 9, 8, 25, 7, 51, 6, 5, 31, 4, 3, 2, 1, 0, 17, 29, 43, 16] }

theorem decompress_blk182_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_182 decompress_blk_182 = true := by
  decide +kernel

theorem decompress_blk182_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 182 decompress_blk_182 == some decompress_ir_182) = true := by
  decide +kernel

@[expose] def decompress_shard1_chunks : List (List (BitVec 8) × List (BitVec 8)) :=
  (List.append (List.append (List.append [([], decompress_blkBytes_87), ([], decompress_blkBytes_88), ([], decompress_blkBytes_89), ([], decompress_blkBytes_90), ([], decompress_blkBytes_91), ([], decompress_blkBytes_92), ([], decompress_blkBytes_93), ([], decompress_blkBytes_94), ([], decompress_blkBytes_95), ([], decompress_blkBytes_96), ([], decompress_blkBytes_97), ([], decompress_blkBytes_98)] [([], decompress_blkBytes_99), ([], decompress_blkBytes_100), ([], decompress_blkBytes_101), ([], decompress_blkBytes_102), ([], decompress_blkBytes_103), ([], decompress_blkBytes_104), ([], decompress_blkBytes_105), ([], decompress_blkBytes_106), ([], decompress_blkBytes_107), ([], decompress_blkBytes_108), ([], decompress_blkBytes_109), ([], decompress_blkBytes_110)]) (List.append [([], decompress_blkBytes_111), ([], decompress_blkBytes_112), ([], decompress_blkBytes_113), ([], decompress_blkBytes_114), ([], decompress_blkBytes_115), ([], decompress_blkBytes_116), ([], decompress_blkBytes_117), ([], decompress_blkBytes_118), ([], decompress_blkBytes_119), ([], decompress_blkBytes_120), ([], decompress_blkBytes_121), ([], decompress_blkBytes_122)] [([], decompress_blkBytes_123), ([], decompress_blkBytes_124), ([], decompress_blkBytes_125), ([], decompress_blkBytes_126), ([], decompress_blkBytes_127), ([], decompress_blkBytes_128), ([], decompress_blkBytes_129), ([], decompress_blkBytes_130), ([], decompress_blkBytes_131), ([], decompress_blkBytes_132), ([], decompress_blkBytes_133), ([], decompress_blkBytes_134)])) (List.append (List.append [([], decompress_blkBytes_135), ([], decompress_blkBytes_136), ([], decompress_blkBytes_137), ([], decompress_blkBytes_138), ([], decompress_blkBytes_139), ([], decompress_blkBytes_140), ([], decompress_blkBytes_141), ([], decompress_blkBytes_142), ([], decompress_blkBytes_143), ([], decompress_blkBytes_144), ([], decompress_blkBytes_145), ([], decompress_blkBytes_146)] [([], decompress_blkBytes_147), ([], decompress_blkBytes_148), ([], decompress_blkBytes_149), ([], decompress_blkBytes_150), ([], decompress_blkBytes_151), ([], decompress_blkBytes_152), ([], decompress_blkBytes_153), ([], decompress_blkBytes_154), ([], decompress_blkBytes_155), ([], decompress_blkBytes_156), ([], decompress_blkBytes_157), ([], decompress_blkBytes_158)]) (List.append [([], decompress_blkBytes_159), ([], decompress_blkBytes_160), ([], decompress_blkBytes_161), ([], decompress_blkBytes_162), ([], decompress_blkBytes_163), ([], decompress_blkBytes_164), ([], decompress_blkBytes_165), ([], decompress_blkBytes_166), ([], decompress_blkBytes_167), ([], decompress_blkBytes_168), ([], decompress_blkBytes_169), ([], decompress_blkBytes_170)] [([], decompress_blkBytes_171), ([], decompress_blkBytes_172), ([], decompress_blkBytes_173), ([], decompress_blkBytes_174), ([], decompress_blkBytes_175), ([], decompress_blkBytes_176), ([], decompress_blkBytes_177), ([], decompress_blkBytes_178), ([], decompress_blkBytes_179), ([], decompress_blkBytes_180), ([], decompress_blkBytes_181), ([], decompress_blkBytes_182)])))

@[expose] def decompress_shard1_blks : List FnMachBlock :=
  (List.append (List.append (List.append [decompress_blk_87, decompress_blk_88, decompress_blk_89, decompress_blk_90, decompress_blk_91, decompress_blk_92, decompress_blk_93, decompress_blk_94, decompress_blk_95, decompress_blk_96, decompress_blk_97, decompress_blk_98] [decompress_blk_99, decompress_blk_100, decompress_blk_101, decompress_blk_102, decompress_blk_103, decompress_blk_104, decompress_blk_105, decompress_blk_106, decompress_blk_107, decompress_blk_108, decompress_blk_109, decompress_blk_110]) (List.append [decompress_blk_111, decompress_blk_112, decompress_blk_113, decompress_blk_114, decompress_blk_115, decompress_blk_116, decompress_blk_117, decompress_blk_118, decompress_blk_119, decompress_blk_120, decompress_blk_121, decompress_blk_122] [decompress_blk_123, decompress_blk_124, decompress_blk_125, decompress_blk_126, decompress_blk_127, decompress_blk_128, decompress_blk_129, decompress_blk_130, decompress_blk_131, decompress_blk_132, decompress_blk_133, decompress_blk_134])) (List.append (List.append [decompress_blk_135, decompress_blk_136, decompress_blk_137, decompress_blk_138, decompress_blk_139, decompress_blk_140, decompress_blk_141, decompress_blk_142, decompress_blk_143, decompress_blk_144, decompress_blk_145, decompress_blk_146] [decompress_blk_147, decompress_blk_148, decompress_blk_149, decompress_blk_150, decompress_blk_151, decompress_blk_152, decompress_blk_153, decompress_blk_154, decompress_blk_155, decompress_blk_156, decompress_blk_157, decompress_blk_158]) (List.append [decompress_blk_159, decompress_blk_160, decompress_blk_161, decompress_blk_162, decompress_blk_163, decompress_blk_164, decompress_blk_165, decompress_blk_166, decompress_blk_167, decompress_blk_168, decompress_blk_169, decompress_blk_170] [decompress_blk_171, decompress_blk_172, decompress_blk_173, decompress_blk_174, decompress_blk_175, decompress_blk_176, decompress_blk_177, decompress_blk_178, decompress_blk_179, decompress_blk_180, decompress_blk_181, decompress_blk_182])))

@[expose] def decompress_shard1_irs : List BasicBlock :=
  (List.append (List.append (List.append [decompress_ir_87, decompress_ir_88, decompress_ir_89, decompress_ir_90, decompress_ir_91, decompress_ir_92, decompress_ir_93, decompress_ir_94, decompress_ir_95, decompress_ir_96, decompress_ir_97, decompress_ir_98] [decompress_ir_99, decompress_ir_100, decompress_ir_101, decompress_ir_102, decompress_ir_103, decompress_ir_104, decompress_ir_105, decompress_ir_106, decompress_ir_107, decompress_ir_108, decompress_ir_109, decompress_ir_110]) (List.append [decompress_ir_111, decompress_ir_112, decompress_ir_113, decompress_ir_114, decompress_ir_115, decompress_ir_116, decompress_ir_117, decompress_ir_118, decompress_ir_119, decompress_ir_120, decompress_ir_121, decompress_ir_122] [decompress_ir_123, decompress_ir_124, decompress_ir_125, decompress_ir_126, decompress_ir_127, decompress_ir_128, decompress_ir_129, decompress_ir_130, decompress_ir_131, decompress_ir_132, decompress_ir_133, decompress_ir_134])) (List.append (List.append [decompress_ir_135, decompress_ir_136, decompress_ir_137, decompress_ir_138, decompress_ir_139, decompress_ir_140, decompress_ir_141, decompress_ir_142, decompress_ir_143, decompress_ir_144, decompress_ir_145, decompress_ir_146] [decompress_ir_147, decompress_ir_148, decompress_ir_149, decompress_ir_150, decompress_ir_151, decompress_ir_152, decompress_ir_153, decompress_ir_154, decompress_ir_155, decompress_ir_156, decompress_ir_157, decompress_ir_158]) (List.append [decompress_ir_159, decompress_ir_160, decompress_ir_161, decompress_ir_162, decompress_ir_163, decompress_ir_164, decompress_ir_165, decompress_ir_166, decompress_ir_167, decompress_ir_168, decompress_ir_169, decompress_ir_170] [decompress_ir_171, decompress_ir_172, decompress_ir_173, decompress_ir_174, decompress_ir_175, decompress_ir_176, decompress_ir_177, decompress_ir_178, decompress_ir_179, decompress_ir_180, decompress_ir_181, decompress_ir_182])))

theorem decompress_shard1_mach :
    ListForall2 (fun (p : List (BitVec 8) × List (BitVec 8)) (b : FnMachBlock) => checkFnMachBlockBytes bZ2_decompressAtom.relocs p.2 b = true)
      decompress_shard1_chunks decompress_shard1_blks :=
  (ListForall2.append (ListForall2.append (ListForall2.append (.cons decompress_blk87_mach (.cons decompress_blk88_mach (.cons decompress_blk89_mach (.cons decompress_blk90_mach (.cons decompress_blk91_mach (.cons decompress_blk92_mach (.cons decompress_blk93_mach (.cons decompress_blk94_mach (.cons decompress_blk95_mach (.cons decompress_blk96_mach (.cons decompress_blk97_mach (.cons decompress_blk98_mach .nil)))))))))))) (.cons decompress_blk99_mach (.cons decompress_blk100_mach (.cons decompress_blk101_mach (.cons decompress_blk102_mach (.cons decompress_blk103_mach (.cons decompress_blk104_mach (.cons decompress_blk105_mach (.cons decompress_blk106_mach (.cons decompress_blk107_mach (.cons decompress_blk108_mach (.cons decompress_blk109_mach (.cons decompress_blk110_mach .nil))))))))))))) (ListForall2.append (.cons decompress_blk111_mach (.cons decompress_blk112_mach (.cons decompress_blk113_mach (.cons decompress_blk114_mach (.cons decompress_blk115_mach (.cons decompress_blk116_mach (.cons decompress_blk117_mach (.cons decompress_blk118_mach (.cons decompress_blk119_mach (.cons decompress_blk120_mach (.cons decompress_blk121_mach (.cons decompress_blk122_mach .nil)))))))))))) (.cons decompress_blk123_mach (.cons decompress_blk124_mach (.cons decompress_blk125_mach (.cons decompress_blk126_mach (.cons decompress_blk127_mach (.cons decompress_blk128_mach (.cons decompress_blk129_mach (.cons decompress_blk130_mach (.cons decompress_blk131_mach (.cons decompress_blk132_mach (.cons decompress_blk133_mach (.cons decompress_blk134_mach .nil)))))))))))))) (ListForall2.append (ListForall2.append (.cons decompress_blk135_mach (.cons decompress_blk136_mach (.cons decompress_blk137_mach (.cons decompress_blk138_mach (.cons decompress_blk139_mach (.cons decompress_blk140_mach (.cons decompress_blk141_mach (.cons decompress_blk142_mach (.cons decompress_blk143_mach (.cons decompress_blk144_mach (.cons decompress_blk145_mach (.cons decompress_blk146_mach .nil)))))))))))) (.cons decompress_blk147_mach (.cons decompress_blk148_mach (.cons decompress_blk149_mach (.cons decompress_blk150_mach (.cons decompress_blk151_mach (.cons decompress_blk152_mach (.cons decompress_blk153_mach (.cons decompress_blk154_mach (.cons decompress_blk155_mach (.cons decompress_blk156_mach (.cons decompress_blk157_mach (.cons decompress_blk158_mach .nil))))))))))))) (ListForall2.append (.cons decompress_blk159_mach (.cons decompress_blk160_mach (.cons decompress_blk161_mach (.cons decompress_blk162_mach (.cons decompress_blk163_mach (.cons decompress_blk164_mach (.cons decompress_blk165_mach (.cons decompress_blk166_mach (.cons decompress_blk167_mach (.cons decompress_blk168_mach (.cons decompress_blk169_mach (.cons decompress_blk170_mach .nil)))))))))))) (.cons decompress_blk171_mach (.cons decompress_blk172_mach (.cons decompress_blk173_mach (.cons decompress_blk174_mach (.cons decompress_blk175_mach (.cons decompress_blk176_mach (.cons decompress_blk177_mach (.cons decompress_blk178_mach (.cons decompress_blk179_mach (.cons decompress_blk180_mach (.cons decompress_blk181_mach (.cons decompress_blk182_mach .nil)))))))))))))))

theorem decompress_shard1_lift :
    ListForall2 (fun (p : FnMachBlock × Nat) (ir : BasicBlock) => (liftFnBlockFast decompressBlockOffs decompressHints p.2 p.1 .sysv == some ir) = true)
      (decompress_shard1_blks.zipIdx 87) decompress_shard1_irs :=
  (ListForall2.append_zipIdx 135 (ListForall2.append_zipIdx 111 (ListForall2.append_zipIdx 99 (.cons decompress_blk87_lift (.cons decompress_blk88_lift (.cons decompress_blk89_lift (.cons decompress_blk90_lift (.cons decompress_blk91_lift (.cons decompress_blk92_lift (.cons decompress_blk93_lift (.cons decompress_blk94_lift (.cons decompress_blk95_lift (.cons decompress_blk96_lift (.cons decompress_blk97_lift (.cons decompress_blk98_lift .nil)))))))))))) (.cons decompress_blk99_lift (.cons decompress_blk100_lift (.cons decompress_blk101_lift (.cons decompress_blk102_lift (.cons decompress_blk103_lift (.cons decompress_blk104_lift (.cons decompress_blk105_lift (.cons decompress_blk106_lift (.cons decompress_blk107_lift (.cons decompress_blk108_lift (.cons decompress_blk109_lift (.cons decompress_blk110_lift .nil))))))))))))) (ListForall2.append_zipIdx 123 (.cons decompress_blk111_lift (.cons decompress_blk112_lift (.cons decompress_blk113_lift (.cons decompress_blk114_lift (.cons decompress_blk115_lift (.cons decompress_blk116_lift (.cons decompress_blk117_lift (.cons decompress_blk118_lift (.cons decompress_blk119_lift (.cons decompress_blk120_lift (.cons decompress_blk121_lift (.cons decompress_blk122_lift .nil)))))))))))) (.cons decompress_blk123_lift (.cons decompress_blk124_lift (.cons decompress_blk125_lift (.cons decompress_blk126_lift (.cons decompress_blk127_lift (.cons decompress_blk128_lift (.cons decompress_blk129_lift (.cons decompress_blk130_lift (.cons decompress_blk131_lift (.cons decompress_blk132_lift (.cons decompress_blk133_lift (.cons decompress_blk134_lift .nil)))))))))))))) (ListForall2.append_zipIdx 159 (ListForall2.append_zipIdx 147 (.cons decompress_blk135_lift (.cons decompress_blk136_lift (.cons decompress_blk137_lift (.cons decompress_blk138_lift (.cons decompress_blk139_lift (.cons decompress_blk140_lift (.cons decompress_blk141_lift (.cons decompress_blk142_lift (.cons decompress_blk143_lift (.cons decompress_blk144_lift (.cons decompress_blk145_lift (.cons decompress_blk146_lift .nil)))))))))))) (.cons decompress_blk147_lift (.cons decompress_blk148_lift (.cons decompress_blk149_lift (.cons decompress_blk150_lift (.cons decompress_blk151_lift (.cons decompress_blk152_lift (.cons decompress_blk153_lift (.cons decompress_blk154_lift (.cons decompress_blk155_lift (.cons decompress_blk156_lift (.cons decompress_blk157_lift (.cons decompress_blk158_lift .nil))))))))))))) (ListForall2.append_zipIdx 171 (.cons decompress_blk159_lift (.cons decompress_blk160_lift (.cons decompress_blk161_lift (.cons decompress_blk162_lift (.cons decompress_blk163_lift (.cons decompress_blk164_lift (.cons decompress_blk165_lift (.cons decompress_blk166_lift (.cons decompress_blk167_lift (.cons decompress_blk168_lift (.cons decompress_blk169_lift (.cons decompress_blk170_lift .nil)))))))))))) (.cons decompress_blk171_lift (.cons decompress_blk172_lift (.cons decompress_blk173_lift (.cons decompress_blk174_lift (.cons decompress_blk175_lift (.cons decompress_blk176_lift (.cons decompress_blk177_lift (.cons decompress_blk178_lift (.cons decompress_blk179_lift (.cons decompress_blk180_lift (.cons decompress_blk181_lift (.cons decompress_blk182_lift .nil)))))))))))))))

end Bzip2ProofLib.Decomp.BZ2_decompress
