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

@[expose] def decompress_blkBytes_595 : List (BitVec 8) :=
  [0xe8#8, 0x03#8, 0x10#8, 0x2a#8, 0xf0#8, 0x03#8, 0x18#8, 0x2a#8, 0xf8#8, 0x53#8, 0x40#8, 0xb9#8, 0xe0#8, 0x03#8, 0x1f#8, 0x2a#8, 0xeb#8, 0x03#8, 0x07#8, 0x2a#8, 0xe7#8, 0x03#8, 0x1a#8, 0x2a#8, 0xfa#8, 0x03#8, 0x03#8, 0x2a#8, 0xe3#8, 0x03#8, 0x15#8, 0x2a#8]

@[expose] def decompress_blk_595 : FnMachBlock :=
  { startOff := 15532,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 8#5) (.xzr) (.gpr 16#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 16#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 24#5) (.Offset (.sp) 0x50#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 0#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.xzr) (.gpr 7#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 7#5) (.xzr) (.gpr 26#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 26#5) (.xzr) (.gpr 3#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 3#5) (.xzr) (.gpr 21#5) .LSL 0 }
    ],
    term := none }

-- Block 595 (%0=x16, %1=x24, %2=x7, %3=x26, %4=x3, %5=x21, %6=x2, %7=x25, %8=x18, %9=x28, %10=x23, %11=x14, %12=x5, %13=x20, %14=x1, %15=x19, %16=x6, %17=x4, %18=x15, %19=x17, %20=x22, %21=x30, %22=x27)
@[expose] def decompress_ir_595 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %23
      .pure .trunc64to32 [23],  -- %24
      .pure .or32 [1, 0],  -- %25
      .pure (.const32 0x0#32) [],  -- %26
      .pure .trunc64to32 [25],  -- %27
      .pure .or32 [1, 0],  -- %28
      .pure (.allocaAddr 0 56) [],  -- %29
      .load .W32 false false 0,  -- %30
      .pure (.const32 0x0#32) [],  -- %31
      .pure (.const32 0x0#32) [],  -- %32
      .pure .or32 [1, 0],  -- %33
      .pure (.const32 0x0#32) [],  -- %34
      .pure .trunc64to32 [32],  -- %35
      .pure .or32 [1, 0],  -- %36
      .pure (.const32 0x0#32) [],  -- %37
      .pure .trunc64to32 [34],  -- %38
      .pure .or32 [1, 0],  -- %39
      .pure (.const32 0x0#32) [],  -- %40
      .pure .trunc64to32 [36],  -- %41
      .pure .or32 [1, 0],  -- %42
      .pure (.const32 0x0#32) [],  -- %43
      .pure .trunc64to32 [38],  -- %44
      .pure .or32 [1, 0],  -- %45
      .pure .zext32to64 [20],  -- %46
      .pure .zext32to64 [10],  -- %47
      .pure .zext32to64 [2],  -- %48
      .pure .zext32to64 [9],  -- %49
      .pure .zext32to64 [21],  -- %50
      .pure .zext32to64 [20],  -- %51
      .pure .zext32to64 [9],  -- %52
      .pure .zext32to64 [19]  -- %53
    ],
    term := .jump 596 [47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 7, 33, 32, 6, 5, 4, 3, 31, 2, 1, 0] }

theorem decompress_blk595_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_595 decompress_blk_595 = true := by
  decide +kernel

theorem decompress_blk595_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 595 decompress_blk_595 == some decompress_ir_595) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_596 : List (BitVec 8) :=
  [0xf5#8, 0x03#8, 0x02#8, 0x2a#8, 0xe2#8, 0x03#8, 0x19#8, 0xaa#8, 0xf9#8, 0x03#8, 0x12#8, 0xaa#8, 0xf2#8, 0x03#8, 0x1c#8, 0x2a#8, 0xfc#8, 0x03#8, 0x17#8, 0x2a#8, 0xf7#8, 0x03#8, 0x0e#8, 0x2a#8, 0xee#8, 0x03#8, 0x05#8, 0xaa#8, 0xe5#8, 0x03#8, 0x14#8, 0xaa#8, 0xf4#8, 0x03#8, 0x01#8, 0x2a#8, 0xe1#8, 0x03#8, 0x13#8, 0xaa#8, 0xf3#8, 0x03#8, 0x06#8, 0xaa#8, 0xe6#8, 0x03#8, 0x04#8, 0xaa#8, 0xe4#8, 0x03#8, 0x0f#8, 0xaa#8, 0xef#8, 0x03#8, 0x11#8, 0x2a#8, 0xf1#8, 0x03#8, 0x08#8, 0x2a#8, 0x6b#8, 0xfc#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_596 : FnMachBlock :=
  { startOff := 15564,
    insts := [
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
      { inst := .logicalShift .W32 .ORR (.gpr 17#5) (.xzr) (.gpr 8#5) .LSL 0 }
    ],
    term := some { inst := .b 0xfffffffffffff1ac#64 } }

-- Block 596 (%0=x2, %1=x25, %2=x18, %3=x28, %4=x23, %5=x14, %6=x5, %7=x20, %8=x1, %9=x19, %10=x6, %11=x4, %12=x15, %13=x17, %14=x8, %15=x22, %16=x30, %17=x11, %18=x3, %19=x7, %20=x16, %21=x27, %22=x24, %23=x26, %24=x0)
@[expose] def decompress_ir_596 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %25
      .pure .trunc64to32 [25],  -- %26
      .pure .or32 [1, 0],  -- %27
      .pure (.const64 0x0#64) [],  -- %28
      .pure .or64 [0, 27],  -- %29
      .pure (.const64 0x0#64) [],  -- %30
      .pure .or64 [0, 28],  -- %31
      .pure (.const32 0x0#32) [],  -- %32
      .pure .trunc64to32 [29],  -- %33
      .pure .or32 [1, 0],  -- %34
      .pure (.const32 0x0#32) [],  -- %35
      .pure .trunc64to32 [31],  -- %36
      .pure .or32 [1, 0],  -- %37
      .pure (.const32 0x0#32) [],  -- %38
      .pure .trunc64to32 [33],  -- %39
      .pure .or32 [1, 0],  -- %40
      .pure (.const64 0x0#64) [],  -- %41
      .pure .or64 [0, 35],  -- %42
      .pure (.const64 0x0#64) [],  -- %43
      .pure .or64 [0, 36],  -- %44
      .pure (.const32 0x0#32) [],  -- %45
      .pure .trunc64to32 [37],  -- %46
      .pure .or32 [1, 0],  -- %47
      .pure (.const64 0x0#64) [],  -- %48
      .pure .or64 [0, 39],  -- %49
      .pure (.const64 0x0#64) [],  -- %50
      .pure .or64 [0, 40],  -- %51
      .pure (.const64 0x0#64) [],  -- %52
      .pure .or64 [0, 41],  -- %53
      .pure (.const64 0x0#64) [],  -- %54
      .pure .or64 [0, 42],  -- %55
      .pure (.const32 0x0#32) [],  -- %56
      .pure .trunc64to32 [43],  -- %57
      .pure .or32 [1, 0],  -- %58
      .pure (.const32 0x0#32) [],  -- %59
      .pure .trunc64to32 [45],  -- %60
      .pure .or32 [1, 0],  -- %61
      .pure .zext32to64 [14],  -- %62
      .pure .zext32to64 [4],  -- %63
      .pure .zext32to64 [29],  -- %64
      .pure .zext32to64 [37],  -- %65
      .pure .zext32to64 [28],  -- %66
      .pure .zext32to64 [5],  -- %67
      .pure .zext32to64 [27]  -- %68
    ],
    term := .jump 475 [53, 15, 52, 6, 51, 5, 17, 4, 39, 50, 3, 2, 24, 1, 0, 49, 48, 47, 46, 45, 26, 13, 37, 19, 44] }

theorem decompress_blk596_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_596 decompress_blk_596 = true := by
  decide +kernel

theorem decompress_blk596_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 596 decompress_blk_596 == some decompress_ir_596) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_597 : List (BitVec 8) :=
  [0xe9#8, 0x03#8, 0x10#8, 0x2a#8, 0xeb#8, 0x03#8, 0x07#8, 0x2a#8, 0xe7#8, 0x03#8, 0x1a#8, 0x2a#8, 0xfa#8, 0x03#8, 0x03#8, 0x2a#8, 0xe3#8, 0x03#8, 0x15#8, 0x2a#8, 0xf0#8, 0x03#8, 0x18#8, 0x2a#8, 0xf5#8, 0x03#8, 0x02#8, 0x2a#8, 0xe2#8, 0x03#8, 0x19#8, 0xaa#8, 0xf9#8, 0x03#8, 0x12#8, 0xaa#8, 0xf2#8, 0x03#8, 0x1c#8, 0x2a#8, 0xfc#8, 0x03#8, 0x17#8, 0x2a#8, 0xf7#8, 0x03#8, 0x0e#8, 0x2a#8, 0xee#8, 0x03#8, 0x05#8, 0xaa#8, 0xe5#8, 0x03#8, 0x14#8, 0xaa#8, 0xf4#8, 0x03#8, 0x01#8, 0x2a#8, 0xe1#8, 0x03#8, 0x13#8, 0xaa#8, 0xf3#8, 0x03#8, 0x06#8, 0xaa#8, 0xe6#8, 0x03#8, 0x04#8, 0xaa#8, 0xe4#8, 0x03#8, 0x0f#8, 0xaa#8, 0xef#8, 0x03#8, 0x11#8, 0x2a#8, 0xf1#8, 0x03#8, 0x09#8, 0x2a#8]

@[expose] def decompress_blk_597 : FnMachBlock :=
  { startOff := 15628,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 9#5) (.xzr) (.gpr 16#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.xzr) (.gpr 7#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 7#5) (.xzr) (.gpr 26#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 26#5) (.xzr) (.gpr 3#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 3#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 16#5) (.xzr) (.gpr 24#5) .LSL 0 },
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

-- Block 597 (%0=x16, %1=x7, %2=x26, %3=x3, %4=x21, %5=x24, %6=x2, %7=x25, %8=x18, %9=x28, %10=x23, %11=x14, %12=x5, %13=x20, %14=x1, %15=x19, %16=x6, %17=x4, %18=x15, %19=x17, %20=x8, %21=x27, %22=x10, %23=x0, %24=x22, %25=x30)
@[expose] def decompress_ir_597 : BasicBlock :=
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
      .pure (.const64 0x0#64) [],  -- %47
      .pure .or64 [0, 40],  -- %48
      .pure (.const64 0x0#64) [],  -- %49
      .pure .or64 [0, 41],  -- %50
      .pure (.const32 0x0#32) [],  -- %51
      .pure .trunc64to32 [42],  -- %52
      .pure .or32 [1, 0],  -- %53
      .pure (.const32 0x0#32) [],  -- %54
      .pure .trunc64to32 [44],  -- %55
      .pure .or32 [1, 0],  -- %56
      .pure (.const32 0x0#32) [],  -- %57
      .pure .trunc64to32 [46],  -- %58
      .pure .or32 [1, 0],  -- %59
      .pure (.const64 0x0#64) [],  -- %60
      .pure .or64 [0, 48],  -- %61
      .pure (.const64 0x0#64) [],  -- %62
      .pure .or64 [0, 49],  -- %63
      .pure (.const32 0x0#32) [],  -- %64
      .pure .trunc64to32 [50],  -- %65
      .pure .or32 [1, 0],  -- %66
      .pure (.const64 0x0#64) [],  -- %67
      .pure .or64 [0, 52],  -- %68
      .pure (.const64 0x0#64) [],  -- %69
      .pure .or64 [0, 53],  -- %70
      .pure (.const64 0x0#64) [],  -- %71
      .pure .or64 [0, 54],  -- %72
      .pure (.const64 0x0#64) [],  -- %73
      .pure .or64 [0, 55],  -- %74
      .pure (.const32 0x0#32) [],  -- %75
      .pure .trunc64to32 [56],  -- %76
      .pure .or32 [1, 0],  -- %77
      .pure (.const32 0x0#32) [],  -- %78
      .pure .or32 [0, 50],  -- %79
      .pure .zext32to64 [13],  -- %80
      .pure .zext32to64 [49],  -- %81
      .pure .zext32to64 [4],  -- %82
      .pure .zext32to64 [29],  -- %83
      .pure .zext32to64 [43],  -- %84
      .pure .zext32to64 [38],  -- %85
      .pure .zext32to64 [29],  -- %86
      .pure .zext32to64 [7],  -- %87
      .pure .zext32to64 [28],  -- %88
      .pure .zext32to64 [54],  -- %89
      .pure .zext32to64 [46],  -- %90
      .pure .zext32to64 [53]  -- %91
    ],
    term := .jump 598 [71, 70, 69, 68, 17, 67, 19, 66, 11, 10, 9, 21, 8, 43, 7, 6, 5, 28, 4, 3, 2, 1, 0, 30, 41, 23] }

theorem decompress_blk597_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_597 decompress_blk_597 = true := by
  decide +kernel

theorem decompress_blk597_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 597 decompress_blk_597 == some decompress_ir_597) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_598 : List (BitVec 8) :=
  [0x08#8, 0x01#8, 0x1b#8, 0x4b#8, 0x09#8, 0x00#8, 0x80#8, 0x12#8, 0x4a#8, 0x25#8, 0xc8#8, 0x1a#8, 0x29#8, 0x21#8, 0xdb#8, 0x1a#8, 0x08#8, 0x24#8, 0x00#8, 0xb9#8, 0x58#8, 0x01#8, 0x29#8, 0x0a#8]

@[expose] def decompress_blk_598 : FnMachBlock :=
  { startOff := 15712,
    insts := [
      { inst := .addSubShift .W32 .SUB (.gpr 8#5) (.gpr 8#5) (.gpr 27#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVN (.gpr 9#5) 0x0#16 0 },
      { inst := .dataProc2 .W32 .LSRV (.gpr 10#5) (.gpr 10#5) (.gpr 8#5) },
      { inst := .dataProc2 .W32 .LSLV (.gpr 9#5) (.gpr 9#5) (.gpr 27#5) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) },
      { inst := .logicalShift .W32 .BIC (.gpr 24#5) (.gpr 10#5) (.gpr 9#5) .LSL 0 }
    ],
    term := none }

-- Block 598 (%0=x8, %1=x27, %2=x10, %3=x0, %4=x4, %5=x22, %6=x6, %7=x30, %8=x20, %9=x11, %10=x15, %11=x19, %12=x18, %13=x2, %14=x3, %15=x21, %16=x28, %17=x5, %18=x17, %19=x23, %20=x7, %21=x16, %22=x26, %23=x14, %24=x25, %25=x1)
@[expose] def decompress_ir_598 : BasicBlock :=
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
    term := .jump 599 [37, 34, 1, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 0, 35] }

theorem decompress_blk598_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_598 decompress_blk_598 = true := by
  decide +kernel

theorem decompress_blk598_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 598 decompress_blk_598 == some decompress_ir_598) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_599 : List (BitVec 8) :=
  [0x7f#8, 0x53#8, 0x00#8, 0x71#8, 0xcc#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_599 : FnMachBlock :=
  { startOff := 15736,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 27#5) 20#12 false }
    ],
    term := some { inst := .bCond .GT 0x18#64 } }

-- Block 599 (%0=x27, %1=x4, %2=x24, %3=x22, %4=x6, %5=x30, %6=x20, %7=x11, %8=x15, %9=x19, %10=x18, %11=x2, %12=x3, %13=x21, %14=x28, %15=x5, %16=x17, %17=x23, %18=x7, %19=x16, %20=x26, %21=x14, %22=x25, %23=x1, %24=x8, %25=x0)
@[expose] def decompress_ir_599 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [25],  -- %26
      .pure (.const32 0x14#32) [],  -- %27
      .pure .sub32 [1, 0],  -- %28
      .pure .subFlags32 [2, 1]  -- %29
    ],
    term := .condBr (.flags .GT 0) 602 [26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 29, 27, 9, 8, 28, 7, 6] 600 [28, 29, 27, 7, 6, 11, 22, 14, 12, 20, 9, 19, 5, 4, 26, 25, 24, 23, 21, 18, 17, 16, 15, 13, 10, 8] }

theorem decompress_blk599_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_599 decompress_blk_599 = true := by
  decide +kernel

theorem decompress_blk599_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 599 decompress_blk_599 == some decompress_ir_599) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_600 : List (BitVec 8) :=
  [0x89#8, 0xd8#8, 0x7b#8, 0xb8#8, 0x1f#8, 0x03#8, 0x09#8, 0x6b#8, 0x4d#8, 0xc2#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_600 : FnMachBlock :=
  { startOff := 15744,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.RegOffset (.gpr 4#5) (.gpr 27#5) .SXTW 2) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 24#5) (.gpr 9#5) .LSL 0 }
    ],
    term := some { inst := .bCond .LE 0xfffffffffffff848#64 } }

-- Block 600 (%0=x4, %1=x27, %2=x24, %3=x25, %4=x1, %5=x7, %6=x11, %7=x5, %8=x23, %9=x19, %10=x26, %11=x18, %12=x8, %13=x0, %14=x22, %15=x6, %16=x30, %17=x20, %18=x15, %19=x2, %20=x3, %21=x21, %22=x28, %23=x17, %24=x16, %25=x14)
@[expose] def decompress_ir_600 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [24],  -- %26
      .pure .sext32to64 [0],  -- %27
      .pure (.shl64Imm 2) [0],  -- %28
      .pure .add64 [28, 0],  -- %29
      .load .W32 false false 0,  -- %30
      .pure .trunc64to32 [28],  -- %31
      .pure .sub32 [0, 1],  -- %32
      .pure .subFlags32 [1, 2]  -- %33
    ],
    term := .condBr (.flags .LE 0) 531 [30, 32, 31, 29, 28, 27, 33, 26, 25, 24, 23, 22, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 20] 601 [32, 23, 28, 27, 21, 20, 31, 33, 19, 18, 17, 16, 15, 24, 22, 14, 13, 12, 11, 26, 10, 25, 9, 8, 30, 29] }

theorem decompress_blk600_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_600 decompress_blk_600 = true := by
  decide +kernel

theorem decompress_blk600_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 600 decompress_blk_600 == some decompress_ir_600) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_601 : List (BitVec 8) :=
  [0x7b#8, 0x07#8, 0x00#8, 0x11#8, 0x0c#8, 0xfa#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_601 : FnMachBlock :=
  { startOff := 15756,
    insts := [
      { inst := .addSubImm .W32 .ADD (.gpr 27#5) (.gpr 27#5) 1#12 false }
    ],
    term := some { inst := .b 0xffffffffffffe830#64 } }

-- Block 601 (%0=x27, %1=x26, %2=x7, %3=x11, %4=x8, %5=x0, %6=x24, %7=x4, %8=x22, %9=x6, %10=x30, %11=x20, %12=x15, %13=x19, %14=x18, %15=x2, %16=x3, %17=x21, %18=x28, %19=x5, %20=x17, %21=x23, %22=x16, %23=x14, %24=x25, %25=x1)
@[expose] def decompress_ir_601 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [25],  -- %26
      .pure (.const32 0x1#32) [],  -- %27
      .pure .add32 [1, 0],  -- %28
      .pure .zext32to64 [0]  -- %29
    ],
    term := .jump 393 [28, 27, 26, 25, 24, 23, 0, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk601_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_601 decompress_blk_601 = true := by
  decide +kernel

theorem decompress_blk601_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 601 decompress_blk_601 == some decompress_ir_601) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_602 : List (BitVec 8) :=
  [0x60#8, 0x00#8, 0x80#8, 0x12#8, 0x47#8, 0xfc#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_602 : FnMachBlock :=
  { startOff := 15764,
    insts := [
      { inst := .moveWide .W32 .MOVN (.gpr 0#5) 0x3#16 0 }
    ],
    term := some { inst := .b 0xfffffffffffff11c#64 } }

-- Block 602 (%0=x22, %1=x6, %2=x30, %3=x20, %4=x11, %5=x15, %6=x19, %7=x18, %8=x2, %9=x3, %10=x21, %11=x28, %12=x5, %13=x17, %14=x23, %15=x7, %16=x16, %17=x27, %18=x24, %19=x26, %20=x14, %21=x4, %22=x25, %23=x1)
@[expose] def decompress_ir_602 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0xfffffffc#32) [],  -- %24
      .pure .zext32to64 [0]  -- %25
    ],
    term := .jump 475 [25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 0] }

theorem decompress_blk602_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_602 decompress_blk_602 = true := by
  decide +kernel

theorem decompress_blk602_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 602 decompress_blk_602 == some decompress_ir_602) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_603 : List (BitVec 8) :=
  [0x71#8, 0x02#8, 0xf8#8, 0x37#8]

@[expose] def decompress_blk_603 : FnMachBlock :=
  { startOff := 15772,
    insts := [
    ],
    term := some { inst := .tbz .W32 true (.gpr 17#5) 31 0x4c#64 } }

-- Block 603 (%0=x17, %1=x26, %2=x8, %3=x4, %4=x5, %5=x28, %6=x23, %7=x19, %8=x13, %9=x21, %10=x18, %11=x0, %12=x7, %13=x9, %14=x3, %15=x22, %16=x6, %17=x30, %18=x20, %19=x15, %20=x2, %21=x16, %22=x27, %23=x24, %24=x14, %25=x1, %26=x25)
@[expose] def decompress_ir_603 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.bitOne64 26 31) 608 [25, 24, 23, 22, 20, 19, 18, 17, 16, 15, 21, 14, 12, 1, 0, 8, 4, 7, 2, 11, 10, 9, 6, 5, 3] 604 [22, 21, 24, 14, 18, 15, 13, 11, 10, 9, 8, 7, 19, 16, 6, 12, 17, 20, 5, 4, 3, 25, 2, 23, 0, 1] }

theorem decompress_blk603_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_603 decompress_blk_603 = true := by
  decide +kernel

theorem decompress_blk603_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 603 decompress_blk_603 == some decompress_ir_603) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_604 : List (BitVec 8) :=
  [0xbf#8, 0x00#8, 0x1c#8, 0x6b#8, 0xea#8, 0x03#8, 0x05#8, 0x2a#8, 0xac#8, 0xc0#8, 0x9c#8, 0x1a#8, 0x4a#8, 0x7d#8, 0x40#8, 0x93#8, 0x8b#8, 0x7d#8, 0x40#8, 0x93#8, 0xe5#8, 0x03#8, 0x0c#8, 0x2a#8]

@[expose] def decompress_blk_604 : FnMachBlock :=
  { startOff := 15776,
    insts := [
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 5#5) (.gpr 28#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 10#5) (.xzr) (.gpr 5#5) .LSL 0 },
      { inst := .condSelect .W32 .CSEL (.gpr 12#5) (.gpr 5#5) (.gpr 28#5) .GT },
      { inst := .bitfield .W64 .SBFM (.gpr 10#5) (.gpr 10#5) 0 31 },
      { inst := .bitfield .W64 .SBFM (.gpr 11#5) (.gpr 12#5) 0 31 },
      { inst := .logicalShift .W32 .ORR (.gpr 5#5) (.xzr) (.gpr 12#5) .LSL 0 }
    ],
    term := none }

-- Block 604 (%0=x5, %1=x28, %2=x8, %3=x7, %4=x13, %5=x0, %6=x9, %7=x22, %8=x6, %9=x30, %10=x20, %11=x15, %12=x19, %13=x18, %14=x2, %15=x3, %16=x21, %17=x23, %18=x16, %19=x27, %20=x24, %21=x26, %22=x14, %23=x4, %24=x25, %25=x1)
@[expose] def decompress_ir_604 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [25],  -- %26
      .pure .trunc64to32 [25],  -- %27
      .pure .sub32 [1, 0],  -- %28
      .pure .subFlags32 [2, 1],  -- %29
      .pure (.const32 0x0#32) [],  -- %30
      .pure .trunc64to32 [30],  -- %31
      .pure .or32 [1, 0],  -- %32
      .pure .trunc64to32 [32],  -- %33
      .pure .trunc64to32 [32],  -- %34
      .pure (.csel32 .GT) [1, 0, 5],  -- %35
      .pure .zext32to64 [3],  -- %36
      .pure (.sbfm64 0 31) [0],  -- %37
      .pure .zext32to64 [2],  -- %38
      .pure (.sbfm64 0 31) [0],  -- %39
      .pure (.const32 0x0#32) [],  -- %40
      .pure .or32 [0, 5],  -- %41
      .pure .zext32to64 [0]  -- %42
    ],
    term := .jump 605 [3, 5, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 41, 0, 25, 24, 23, 22, 21, 20, 19, 18, 17] }

theorem decompress_blk604_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_604 decompress_blk_604 = true := by
  decide +kernel

theorem decompress_blk604_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 604 decompress_blk_604 == some decompress_ir_604) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_605 : List (BitVec 8) :=
  [0x7f#8, 0x01#8, 0x0a#8, 0xeb#8, 0xa0#8, 0x1d#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_605 : FnMachBlock :=
  { startOff := 15800,
    insts := [
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 11#5) (.gpr 10#5) .LSL 0 }
    ],
    term := some { inst := .bCond .EQ 0x3b4#64 } }

-- Block 605 (%0=x11, %1=x10, %2=x8, %3=x7, %4=x13, %5=x0, %6=x9, %7=x22, %8=x6, %9=x30, %10=x20, %11=x15, %12=x19, %13=x18, %14=x2, %15=x3, %16=x21, %17=x28, %18=x5, %19=x23, %20=x16, %21=x27, %22=x24, %23=x26, %24=x14, %25=x4, %26=x25, %27=x1)
@[expose] def decompress_ir_605 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .sub64 [27, 26],  -- %28
      .pure .subFlags64 [28, 27]  -- %29
    ],
    term := .condBr (.flags .EQ 0) 641 [27, 26, 25, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2] 606 [24, 27, 28, 23, 29, 6, 4, 26, 25, 10, 17, 13, 16, 22, 21, 20, 19, 18, 15, 14, 12, 11, 9, 8, 7, 5, 3, 2] }

theorem decompress_blk605_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_605 decompress_blk_605 = true := by
  decide +kernel

theorem decompress_blk605_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 605 decompress_blk_605 == some decompress_ir_605) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_606 : List (BitVec 8) :=
  [0x0c#8, 0x28#8, 0x46#8, 0xf9#8, 0x08#8, 0x05#8, 0x00#8, 0x71#8, 0x89#8, 0x79#8, 0x2a#8, 0xb8#8, 0x4a#8, 0x05#8, 0x00#8, 0x91#8, 0x4c#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_606 : FnMachBlock :=
  { startOff := 15808,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 12#5) (.Offset (.gpr 0#5) 0xc50#64) },
      { inst := .addSubImm .W32 .SUBS (.gpr 8#5) (.gpr 8#5) 1#12 false },
      { inst := .str .W32 (.gpr 9#5) (.RegOffset (.gpr 12#5) (.gpr 10#5) .UXTX 2) },
      { inst := .addSubImm .W64 .ADD (.gpr 10#5) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .bCond .GT 0xffffffffffffffe8#64 } }

-- Block 606 (%0=x0, %1=x8, %2=x10, %3=x9, %4=x11, %5=x26, %6=x4, %7=x7, %8=x13, %9=x23, %10=x19, %11=x21, %12=x18, %13=x22, %14=x6, %15=x30, %16=x20, %17=x15, %18=x2, %19=x3, %20=x28, %21=x5, %22=x16, %23=x27, %24=x24, %25=x14, %26=x25, %27=x1)
@[expose] def decompress_ir_606 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0xc50#64) [],  -- %28
      .pure .add64 [28, 0],  -- %29
      .load .X64 false true 0,  -- %30
      .pure .trunc64to32 [29],  -- %31
      .pure (.const32 0x1#32) [],  -- %32
      .pure .sub32 [1, 0],  -- %33
      .pure .subFlags32 [2, 1],  -- %34
      .pure (.shl64Imm 2) [32],  -- %35
      .pure .add64 [5, 0],  -- %36
      .pure .trunc64to32 [33],  -- %37
      .store .W32 1 0,  -- effect
      .pure (.const64 0x1#64) [],  -- %38
      .pure .add64 [36, 0],  -- %39
      .pure .zext32to64 [6],  -- %40
      .pure .zext32to64 [7]  -- %41
    ],
    term := .condBr (.flags .GT 7) 605 [37, 2, 1, 34, 33, 41, 38, 28, 27, 26, 25, 24, 31, 29, 23, 22, 30, 21, 20, 32, 19, 18, 17, 36, 16, 35, 15, 14] 607 [36, 0, 35, 2, 32, 31, 33, 30, 29, 41, 21, 34, 22, 14, 15, 25, 18, 24, 16, 28, 27, 26, 23, 19, 17] }

theorem decompress_blk606_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_606 decompress_blk_606 = true := by
  decide +kernel

theorem decompress_blk606_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 606 decompress_blk_606 == some decompress_ir_606) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_607 : List (BitVec 8) :=
  [0xba#8, 0x43#8, 0x1b#8, 0xb8#8, 0xf1#8, 0x03#8, 0x08#8, 0x2a#8, 0xe4#8, 0x23#8, 0x00#8, 0xf9#8, 0xe4#8, 0x03#8, 0x0a#8, 0x2a#8, 0x05#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_607 : FnMachBlock :=
  { startOff := 15828,
    insts := [
      { inst := .str .W32 (.gpr 26#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffb4#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 17#5) (.xzr) (.gpr 8#5) .LSL 0 },
      { inst := .str .X64 (.gpr 4#5) (.Offset (.sp) 0x40#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 4#5) (.xzr) (.gpr 10#5) .LSL 0 }
    ],
    term := some { inst := .b 0x14#64 } }

-- Block 607 (%0=x26, %1=x8, %2=x4, %3=x10, %4=x23, %5=x19, %6=x13, %7=x21, %8=x18, %9=x0, %10=x28, %11=x7, %12=x3, %13=x1, %14=x25, %15=x20, %16=x27, %17=x15, %18=x14, %19=x22, %20=x6, %21=x30, %22=x2, %23=x16, %24=x24)
@[expose] def decompress_ir_607 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 136) [],  -- %25
      .pure (.const64 0xffffffffffffffb4#64) [],  -- %26
      .pure .add64 [1, 0],  -- %27
      .pure .trunc64to32 [27],  -- %28
      .store .W32 1 0,  -- effect
      .pure (.const32 0x0#32) [],  -- %29
      .pure .trunc64to32 [28],  -- %30
      .pure .or32 [1, 0],  -- %31
      .pure (.allocaAddr 0 40) [],  -- %32
      .store .X64 0 30,  -- effect
      .pure (.const32 0x0#32) [],  -- %33
      .pure .trunc64to32 [30],  -- %34
      .pure .or32 [1, 0],  -- %35
      .pure .zext32to64 [0],  -- %36
      .pure .zext32to64 [5]  -- %37
    ],
    term := .jump 609 [33, 32, 31, 30, 29, 28, 1, 27, 26, 25, 24, 23, 22, 21, 20, 19, 0, 18, 17, 16, 15, 14, 13] }

theorem decompress_blk607_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_607 decompress_blk_607 = true := by
  decide +kernel

theorem decompress_blk607_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 607 decompress_blk_607 == some decompress_ir_607) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_608 : List (BitVec 8) :=
  [0xba#8, 0x43#8, 0x1b#8, 0xb8#8, 0xf1#8, 0x03#8, 0x08#8, 0x2a#8, 0xe4#8, 0x23#8, 0x00#8, 0xf9#8, 0xe4#8, 0x03#8, 0x05#8, 0xaa#8]

@[expose] def decompress_blk_608 : FnMachBlock :=
  { startOff := 15848,
    insts := [
      { inst := .str .W32 (.gpr 26#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffb4#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 17#5) (.xzr) (.gpr 8#5) .LSL 0 },
      { inst := .str .X64 (.gpr 4#5) (.Offset (.sp) 0x40#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 4#5) (.xzr) (.gpr 5#5) .LSL 0 }
    ],
    term := none }

-- Block 608 (%0=x26, %1=x8, %2=x4, %3=x5, %4=x23, %5=x19, %6=x13, %7=x21, %8=x18, %9=x0, %10=x28, %11=x7, %12=x3, %13=x1, %14=x25, %15=x20, %16=x27, %17=x15, %18=x14, %19=x22, %20=x6, %21=x30, %22=x2, %23=x16, %24=x24)
@[expose] def decompress_ir_608 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 136) [],  -- %25
      .pure (.const64 0xffffffffffffffb4#64) [],  -- %26
      .pure .add64 [1, 0],  -- %27
      .pure .trunc64to32 [27],  -- %28
      .store .W32 1 0,  -- effect
      .pure (.const32 0x0#32) [],  -- %29
      .pure .trunc64to32 [28],  -- %30
      .pure .or32 [1, 0],  -- %31
      .pure (.allocaAddr 0 40) [],  -- %32
      .store .X64 0 30,  -- effect
      .pure (.const64 0x0#64) [],  -- %33
      .pure .or64 [0, 30],  -- %34
      .pure .zext32to64 [3]  -- %35
    ],
    term := .jump 609 [31, 30, 29, 28, 27, 26, 1, 25, 24, 23, 22, 21, 20, 19, 18, 17, 0, 16, 15, 14, 13, 12, 11] }

theorem decompress_blk608_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_608 decompress_blk_608 = true := by
  decide +kernel

theorem decompress_blk608_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 608 decompress_blk_608 == some decompress_ir_608) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_609 : List (BitVec 8) :=
  [0xf7#8, 0x37#8, 0x00#8, 0xb9#8, 0xf7#8, 0x03#8, 0x13#8, 0xaa#8, 0xad#8, 0x03#8, 0x1f#8, 0xb8#8, 0xbf#8, 0x02#8, 0x12#8, 0x6b#8, 0x21#8, 0xc0#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_609 : FnMachBlock :=
  { startOff := 15864,
    insts := [
      { inst := .str .W32 (.gpr 23#5) (.Offset (.sp) 0x34#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 23#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .str .W32 (.gpr 13#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff0#64) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 21#5) (.gpr 18#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0xfffffffffffff804#64 } }

-- Block 609 (%0=x23, %1=x19, %2=x13, %3=x21, %4=x18, %5=x0, %6=x4, %7=x28, %8=x7, %9=x3, %10=x1, %11=x25, %12=x20, %13=x27, %14=x15, %15=x14, %16=x17, %17=x22, %18=x6, %19=x30, %20=x2, %21=x16, %22=x24)
@[expose] def decompress_ir_609 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 28) [],  -- %23
      .pure .trunc64to32 [23],  -- %24
      .store .W32 1 0,  -- effect
      .pure (.const64 0x0#64) [],  -- %25
      .pure .or64 [0, 24],  -- %26
      .pure (.allocaAddr 0 136) [],  -- %27
      .pure (.const64 0xfffffffffffffff0#64) [],  -- %28
      .pure .add64 [1, 0],  -- %29
      .pure .trunc64to32 [27],  -- %30
      .store .W32 1 0,  -- effect
      .pure .trunc64to32 [27],  -- %31
      .pure .trunc64to32 [27],  -- %32
      .pure .sub32 [1, 0],  -- %33
      .pure .subFlags32 [2, 1]  -- %34
    ],
    term := .condBr (.flags .NE 0) 533 [31, 28, 27, 8, 26, 24, 23, 22, 21, 30, 20, 25, 17, 16, 15, 14, 18, 13, 12, 19, 29] 610 [29, 31, 25, 28, 8, 26, 23, 19, 27, 22, 18, 21, 17, 16, 15, 20, 14, 13, 12, 24] }

theorem decompress_blk609_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_609 decompress_blk_609 = true := by
  decide +kernel

theorem decompress_blk609_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 609 decompress_blk_609 == some decompress_ir_609) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_610 : List (BitVec 8) :=
  [0x08#8, 0x38#8, 0x40#8, 0xb9#8, 0x88#8, 0x1d#8, 0xf8#8, 0x37#8]

@[expose] def decompress_blk_610 : FnMachBlock :=
  { startOff := 15884,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x38#64) }
    ],
    term := some { inst := .tbz .W32 true (.gpr 8#5) 31 0x3b0#64 } }

-- Block 610 (%0=x0, %1=x21, %2=x3, %3=x4, %4=x23, %5=x7, %6=x25, %7=x14, %8=x28, %9=x20, %10=x17, %11=x27, %12=x22, %13=x6, %14=x30, %15=x15, %16=x2, %17=x16, %18=x24, %19=x1)
@[expose] def decompress_ir_610 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x38#64) [],  -- %20
      .pure .add64 [20, 0],  -- %21
      .load .W32 false false 0,  -- %22
      .pure .zext32to64 [0],  -- %23
      .pure .zext32to64 [1]  -- %24
    ],
    term := .condBr (.bitOne64 1 31) 646 [23, 20, 21, 19, 12, 11, 10, 15, 9, 8, 22, 16, 14, 7, 13, 6, 17, 18, 5] 611 [22, 0, 21, 20, 19, 23, 18, 17, 16, 15, 24, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5] }

theorem decompress_blk610_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_610 decompress_blk_610 = true := by
  decide +kernel

theorem decompress_blk610_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 610 decompress_blk_610 == some decompress_ir_610) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_611 : List (BitVec 8) :=
  [0xed#8, 0x03#8, 0x03#8, 0x2a#8, 0xba#8, 0x03#8, 0x5f#8, 0xb8#8, 0xa3#8, 0x43#8, 0x5b#8, 0xb8#8, 0x1f#8, 0x01#8, 0x04#8, 0x6b#8, 0xf3#8, 0x03#8, 0x17#8, 0xaa#8, 0xeb#8, 0x03#8, 0x07#8, 0x2a#8, 0xea#8, 0x1b#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_611 : FnMachBlock :=
  { startOff := 15892,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 13#5) (.xzr) (.gpr 3#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 26#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 3#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffb4#64) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 8#5) (.gpr 4#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 19#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.xzr) (.gpr 7#5) .LSL 0 }
    ],
    term := some { inst := .bCond .GE 0x37c#64 } }

-- Block 611 (%0=x3, %1=x8, %2=x4, %3=x23, %4=x7, %5=x21, %6=x25, %7=x14, %8=x28, %9=x20, %10=x0, %11=x17, %12=x27, %13=x22, %14=x6, %15=x30, %16=x15, %17=x2, %18=x16, %19=x24, %20=x1)
@[expose] def decompress_ir_611 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %21
      .pure .trunc64to32 [21],  -- %22
      .pure .or32 [1, 0],  -- %23
      .pure (.allocaAddr 0 136) [],  -- %24
      .pure (.const64 0xfffffffffffffff0#64) [],  -- %25
      .pure .add64 [1, 0],  -- %26
      .load .W32 false false 0,  -- %27
      .pure (.allocaAddr 0 136) [],  -- %28
      .pure (.const64 0xffffffffffffffb4#64) [],  -- %29
      .pure .add64 [1, 0],  -- %30
      .load .W32 false false 0,  -- %31
      .pure .trunc64to32 [30],  -- %32
      .pure .trunc64to32 [30],  -- %33
      .pure .sub32 [1, 0],  -- %34
      .pure .subFlags32 [2, 1],  -- %35
      .pure (.const64 0x0#64) [],  -- %36
      .pure .or64 [0, 33],  -- %37
      .pure (.const32 0x0#32) [],  -- %38
      .pure .trunc64to32 [34],  -- %39
      .pure .or32 [1, 0],  -- %40
      .pure .zext32to64 [13],  -- %41
      .pure .zext32to64 [10],  -- %42
      .pure .zext32to64 [19],  -- %43
      .pure .zext32to64 [3],  -- %44
      .pure .zext32to64 [17],  -- %45
      .pure .zext32to64 [14],  -- %46
      .pure .zext32to64 [23],  -- %47
      .pure .zext32to64 [7]  -- %48
    ],
    term := .condBr (.flags .GE 13) 645 [46, 43, 7, 6, 5, 35, 34, 33, 39, 4, 32, 11, 31, 40, 37, 30, 36, 29, 41, 42, 28] 612 [46, 42, 41, 40, 39, 38, 37, 36, 43, 3, 2, 1, 35, 33, 0, 32, 11, 31, 30, 29, 28, 44] }

theorem decompress_blk611_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_611 decompress_blk_611 = true := by
  decide +kernel

theorem decompress_blk611_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 611 decompress_blk_611 == some decompress_ir_611) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_612 : List (BitVec 8) :=
  [0xf7#8, 0x37#8, 0x40#8, 0xb9#8, 0xe5#8, 0x03#8, 0x04#8, 0xaa#8, 0xe4#8, 0x23#8, 0x40#8, 0xf9#8, 0xec#8, 0x03#8, 0x19#8, 0xaa#8, 0xf9#8, 0x03#8, 0x0e#8, 0xaa#8, 0xee#8, 0x03#8, 0x1c#8, 0x2a#8, 0xfc#8, 0x03#8, 0x14#8, 0x2a#8, 0xf4#8, 0x03#8, 0x1f#8, 0xaa#8, 0x08#8, 0x10#8, 0x01#8, 0x91#8, 0xf1#8, 0x1f#8, 0x00#8, 0xb9#8, 0xfb#8, 0x2f#8, 0x00#8, 0xb9#8]

@[expose] def decompress_blk_612 : FnMachBlock :=
  { startOff := 15920,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 23#5) (.Offset (.sp) 0x34#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 5#5) (.xzr) (.gpr 4#5) .LSL 0 },
      { inst := .ldr .W64 .X64 false (.gpr 4#5) (.Offset (.sp) 0x40#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 12#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 25#5) (.xzr) (.gpr 14#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 14#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 28#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 20#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.gpr 0#5) 68#12 false },
      { inst := .str .W32 (.gpr 17#5) (.Offset (.sp) 0x1c#64) },
      { inst := .str .W32 (.gpr 27#5) (.Offset (.sp) 0x2c#64) }
    ],
    term := none }

-- Block 612 (%0=x4, %1=x25, %2=x14, %3=x28, %4=x20, %5=x0, %6=x17, %7=x27, %8=x21, %9=x26, %10=x3, %11=x13, %12=x22, %13=x30, %14=x11, %15=x15, %16=x19, %17=x2, %18=x16, %19=x24, %20=x1, %21=x7)
@[expose] def decompress_ir_612 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 28) [],  -- %22
      .load .W32 false false 0,  -- %23
      .pure (.const64 0x0#64) [],  -- %24
      .pure .or64 [0, 24],  -- %25
      .pure (.allocaAddr 0 40) [],  -- %26
      .load .X64 false true 0,  -- %27
      .pure (.const64 0x0#64) [],  -- %28
      .pure .or64 [0, 27],  -- %29
      .pure (.const64 0x0#64) [],  -- %30
      .pure .or64 [0, 28],  -- %31
      .pure (.const32 0x0#32) [],  -- %32
      .pure .trunc64to32 [29],  -- %33
      .pure .or32 [1, 0],  -- %34
      .pure (.const32 0x0#32) [],  -- %35
      .pure .trunc64to32 [31],  -- %36
      .pure .or32 [1, 0],  -- %37
      .pure (.const64 0x0#64) [],  -- %38
      .pure (.const64 0x0#64) [],  -- %39
      .pure .or64 [1, 0],  -- %40
      .pure (.const64 0x44#64) [],  -- %41
      .pure .add64 [36, 0],  -- %42
      .pure (.allocaAddr 0 4) [],  -- %43
      .pure .trunc64to32 [37],  -- %44
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 20) [],  -- %45
      .pure .trunc64to32 [38],  -- %46
      .store .W32 1 0,  -- effect
      .pure .zext32to64 [9],  -- %47
      .pure .zext32to64 [13],  -- %48
      .pure .zext32to64 [25]  -- %49
    ],
    term := .jump 613 [7, 9, 41, 24, 2, 1, 18, 20, 40, 39, 38, 44, 37, 36, 35, 34, 33, 32, 0, 31, 30, 22, 29, 28] }

theorem decompress_blk612_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_612 decompress_blk_612 = true := by
  decide +kernel

theorem decompress_blk612_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 612 decompress_blk_612 == some decompress_ir_612) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_613 : List (BitVec 8) :=
  [0x09#8, 0x79#8, 0x74#8, 0xb8#8, 0xc9#8, 0x19#8, 0xf8#8, 0x37#8]

@[expose] def decompress_blk_613 : FnMachBlock :=
  { startOff := 15964,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.RegOffset (.gpr 8#5) (.gpr 20#5) .UXTX 2) }
    ],
    term := some { inst := .tbz .W32 true (.gpr 9#5) 31 0x338#64 } }

-- Block 613 (%0=x8, %1=x20, %2=x21, %3=x5, %4=x28, %5=x14, %6=x25, %7=x12, %8=x26, %9=x3, %10=x13, %11=x0, %12=x22, %13=x30, %14=x11, %15=x15, %16=x19, %17=x2, %18=x23, %19=x16, %20=x24, %21=x4, %22=x1, %23=x7)
@[expose] def decompress_ir_613 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.shl64Imm 2) [22],  -- %24
      .pure .add64 [24, 0],  -- %25
      .load .W32 false false 0,  -- %26
      .pure .zext32to64 [0],  -- %27
      .pure .zext32to64 [1]  -- %28
    ],
    term := .condBr (.bitOne64 1 31) 644 [26, 27, 24, 23, 22, 21, 20, 19, 18, 16, 15, 14, 13, 12, 11, 25, 10, 9, 8, 7, 6] 614 [0, 25, 26, 27, 24, 23, 22, 21, 28, 17, 20, 19, 18, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5] }

theorem decompress_blk613_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_613 decompress_blk_613 = true := by
  decide +kernel

theorem decompress_blk613_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 613 decompress_blk_613 == some decompress_ir_613) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_614 : List (BitVec 8) :=
  [0x3f#8, 0x01#8, 0x05#8, 0x6b#8, 0x8c#8, 0x19#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_614 : FnMachBlock :=
  { startOff := 15972,
    insts := [
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 9#5) (.gpr 5#5) .LSL 0 }
    ],
    term := some { inst := .bCond .GT 0x330#64 } }

-- Block 614 (%0=x9, %1=x5, %2=x21, %3=x20, %4=x28, %5=x14, %6=x25, %7=x12, %8=x8, %9=x0, %10=x26, %11=x3, %12=x13, %13=x22, %14=x30, %15=x11, %16=x15, %17=x19, %18=x2, %19=x23, %20=x16, %21=x24, %22=x4, %23=x1, %24=x7)
@[expose] def decompress_ir_614 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [24],  -- %25
      .pure .trunc64to32 [24],  -- %26
      .pure .sub32 [1, 0],  -- %27
      .pure .subFlags32 [2, 1]  -- %28
    ],
    term := .condBr (.flags .GT 0) 644 [26, 25, 24, 23, 22, 21, 18, 17, 16, 15, 14, 13, 12, 11, 10, 27, 9, 8, 7, 6, 5] 615 [25, 20, 19, 26, 27, 24, 23, 22, 21, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 4, 5] }

theorem decompress_blk614_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_614 decompress_blk_614 = true := by
  decide +kernel

theorem decompress_blk614_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 614 decompress_blk_614 == some decompress_ir_614) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_615 : List (BitVec 8) :=
  [0x94#8, 0x06#8, 0x00#8, 0x91#8, 0x9f#8, 0x02#8, 0x04#8, 0xf1#8, 0x41#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_615 : FnMachBlock :=
  { startOff := 15980,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 20#5) (.gpr 20#5) 1#12 false },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 20#5) 256#12 false }
    ],
    term := some { inst := .bCond .NE 0xffffffffffffffe8#64 } }

-- Block 615 (%0=x20, %1=x8, %2=x0, %3=x21, %4=x5, %5=x28, %6=x14, %7=x25, %8=x12, %9=x26, %10=x3, %11=x13, %12=x22, %13=x30, %14=x11, %15=x15, %16=x19, %17=x2, %18=x23, %19=x16, %20=x24, %21=x4, %22=x7, %23=x1)
@[expose] def decompress_ir_615 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x1#64) [],  -- %24
      .pure .add64 [24, 0],  -- %25
      .pure (.const64 0x100#64) [],  -- %26
      .pure .sub64 [1, 0],  -- %27
      .pure .subFlags64 [2, 1]  -- %28
    ],
    term := .condBr (.flags .NE 0) 613 [27, 3, 25, 24, 23, 22, 21, 20, 19, 18, 17, 26, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 5, 6] 616 [26, 6, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 13, 12, 11, 10, 9, 8, 7, 5] }

theorem decompress_blk615_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_615 decompress_blk_615 = true := by
  decide +kernel

theorem decompress_blk615_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 615 decompress_blk_615 == some decompress_ir_615) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_616 : List (BitVec 8) :=
  [0x14#8, 0x20#8, 0x11#8, 0x91#8, 0x08#8, 0x20#8, 0x80#8, 0x52#8, 0xe9#8, 0x03#8, 0x00#8, 0xaa#8, 0x1f#8, 0x48#8, 0x04#8, 0xb9#8]

@[expose] def decompress_blk_616 : FnMachBlock :=
  { startOff := 15992,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 20#5) (.gpr 0#5) 1096#12 false },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x100#16 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 9#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .str .W32 (.xzr) (.Offset (.gpr 0#5) 0x448#64) }
    ],
    term := none }

-- Block 616 (%0=x0, %1=x7, %2=x21, %3=x5, %4=x28, %5=x14, %6=x25, %7=x12, %8=x26, %9=x3, %10=x13, %11=x22, %12=x30, %13=x15, %14=x19, %15=x2, %16=x23, %17=x16, %18=x24, %19=x4, %20=x1)
@[expose] def decompress_ir_616 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x448#64) [],  -- %21
      .pure .add64 [21, 0],  -- %22
      .pure (.const32 0x100#32) [],  -- %23
      .pure (.const64 0x0#64) [],  -- %24
      .pure .or64 [0, 24],  -- %25
      .pure (.const64 0x448#64) [],  -- %26
      .pure .add64 [26, 0],  -- %27
      .pure (.const32 0x0#32) [],  -- %28
      .store .W32 1 0,  -- effect
      .pure .zext32to64 [5]  -- %29
    ],
    term := .jump 617 [4, 0, 29, 28, 7, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9] }

theorem decompress_blk616_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_616 decompress_blk_616 = true := by
  decide +kernel

theorem decompress_blk616_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 616 decompress_blk_616 == some decompress_ir_616) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_617 : List (BitVec 8) :=
  [0x2a#8, 0x45#8, 0x40#8, 0xb9#8, 0x08#8, 0x05#8, 0x00#8, 0xf1#8, 0x2a#8, 0x4d#8, 0x04#8, 0xb9#8, 0x29#8, 0x11#8, 0x00#8, 0x91#8, 0x81#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_617 : FnMachBlock :=
  { startOff := 16008,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 9#5) 0x44#64) },
      { inst := .addSubImm .W64 .SUBS (.gpr 8#5) (.gpr 8#5) 1#12 false },
      { inst := .str .W32 (.gpr 10#5) (.Offset (.gpr 9#5) 0x44c#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 9#5) (.gpr 9#5) 4#12 false }
    ],
    term := some { inst := .bCond .NE 0xfffffffffffffff0#64 } }

-- Block 617 (%0=x9, %1=x8, %2=x0, %3=x7, %4=x20, %5=x21, %6=x5, %7=x28, %8=x14, %9=x25, %10=x12, %11=x26, %12=x3, %13=x13, %14=x22, %15=x30, %16=x15, %17=x19, %18=x2, %19=x23, %20=x16, %21=x24, %22=x4, %23=x1)
@[expose] def decompress_ir_617 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x44#64) [],  -- %24
      .pure .add64 [24, 0],  -- %25
      .load .W32 false false 0,  -- %26
      .pure (.const64 0x1#64) [],  -- %27
      .pure .sub64 [26, 0],  -- %28
      .pure .subFlags64 [27, 1],  -- %29
      .pure (.const64 0x44c#64) [],  -- %30
      .pure .add64 [30, 0],  -- %31
      .store .W32 0 5,  -- effect
      .pure (.const64 0x4#64) [],  -- %32
      .pure .add64 [32, 0]  -- %33
    ],
    term := .condBr (.flags .NE 4) 617 [0, 5, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10] 618 [31, 5, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10] }

theorem decompress_blk617_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_617 decompress_blk_617 = true := by
  decide +kernel

theorem decompress_blk617_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 617 decompress_blk_617 == some decompress_ir_617) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_618 : List (BitVec 8) :=
  [0x09#8, 0x48#8, 0x44#8, 0xb9#8, 0x0a#8, 0x30#8, 0x11#8, 0x91#8]

@[expose] def decompress_blk_618 : FnMachBlock :=
  { startOff := 16028,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.Offset (.gpr 0#5) 0x448#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 10#5) (.gpr 0#5) 1100#12 false }
    ],
    term := none }

-- Block 618 (%0=x0, %1=x8, %2=x7, %3=x20, %4=x21, %5=x5, %6=x28, %7=x14, %8=x25, %9=x12, %10=x26, %11=x3, %12=x13, %13=x22, %14=x30, %15=x15, %16=x19, %17=x2, %18=x23, %19=x16, %20=x24, %21=x4, %22=x1)
@[expose] def decompress_ir_618 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x448#64) [],  -- %23
      .pure .add64 [23, 0],  -- %24
      .load .W32 false false 0,  -- %25
      .pure (.const64 0x44c#64) [],  -- %26
      .pure .add64 [26, 0],  -- %27
      .pure .zext32to64 [2]  -- %28
    ],
    term := .jump 619 [1, 27, 0, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 28, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6] }

theorem decompress_blk618_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_618 decompress_blk_618 = true := by
  decide +kernel

theorem decompress_blk618_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 618 decompress_blk_618 == some decompress_ir_618) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_619 : List (BitVec 8) :=
  [0x4b#8, 0x69#8, 0x68#8, 0xb8#8, 0x69#8, 0x01#8, 0x09#8, 0x0b#8, 0x49#8, 0x69#8, 0x28#8, 0xb8#8, 0x08#8, 0x11#8, 0x00#8, 0x91#8, 0x1f#8, 0x01#8, 0x10#8, 0xf1#8, 0x61#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_619 : FnMachBlock :=
  { startOff := 16036,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.RegOffset (.gpr 10#5) (.gpr 8#5) .UXTX 0) },
      { inst := .addSubShift .W32 .ADD (.gpr 9#5) (.gpr 11#5) (.gpr 9#5) .LSL 0 },
      { inst := .str .W32 (.gpr 9#5) (.RegOffset (.gpr 10#5) (.gpr 8#5) .UXTX 0) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.gpr 8#5) 4#12 false },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 8#5) 1024#12 false }
    ],
    term := some { inst := .bCond .NE 0xffffffffffffffec#64 } }

-- Block 619 (%0=x10, %1=x8, %2=x9, %3=x7, %4=x20, %5=x21, %6=x5, %7=x28, %8=x14, %9=x25, %10=x12, %11=x26, %12=x3, %13=x13, %14=x0, %15=x22, %16=x30, %17=x15, %18=x19, %19=x2, %20=x23, %21=x16, %22=x24, %23=x4, %24=x1)
@[expose] def decompress_ir_619 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .add64 [24, 23],  -- %25
      .load .W32 false false 0,  -- %26
      .pure .trunc64to32 [24],  -- %27
      .pure .add32 [1, 0],  -- %28
      .pure .add64 [28, 27],  -- %29
      .store .W32 0 1,  -- effect
      .pure (.const64 0x4#64) [],  -- %30
      .pure .add64 [29, 0],  -- %31
      .pure (.const64 0x400#64) [],  -- %32
      .pure .sub64 [1, 0],  -- %33
      .pure .subFlags64 [2, 1],  -- %34
      .pure .zext32to64 [6]  -- %35
    ],
    term := .condBr (.flags .NE 1) 619 [35, 4, 0, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11] 620 [32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11] }

theorem decompress_blk619_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_619 decompress_blk_619 = true := by
  decide +kernel

theorem decompress_blk619_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 619 decompress_blk_619 == some decompress_ir_619) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_620 : List (BitVec 8) :=
  [0xe8#8, 0x03#8, 0x1f#8, 0xaa#8, 0xeb#8, 0x03#8, 0x07#8, 0x2a#8]

@[expose] def decompress_blk_620 : FnMachBlock :=
  { startOff := 16060,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 8#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.xzr) (.gpr 7#5) .LSL 0 }
    ],
    term := none }

-- Block 620 (%0=x7, %1=x20, %2=x21, %3=x5, %4=x28, %5=x14, %6=x25, %7=x12, %8=x26, %9=x3, %10=x13, %11=x0, %12=x22, %13=x30, %14=x15, %15=x19, %16=x2, %17=x23, %18=x16, %19=x24, %20=x4, %21=x1)
@[expose] def decompress_ir_620 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %22
      .pure (.const64 0x0#64) [],  -- %23
      .pure .or64 [1, 0],  -- %24
      .pure (.const32 0x0#32) [],  -- %25
      .pure .trunc64to32 [25],  -- %26
      .pure .or32 [1, 0],  -- %27
      .pure .zext32to64 [0]  -- %28
    ],
    term := .jump 621 [27, 4, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 0, 14, 13, 12, 11, 10, 9, 8, 7, 28] }

theorem decompress_blk620_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_620 decompress_blk_620 = true := by
  decide +kernel

theorem decompress_blk620_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 620 decompress_blk_620 == some decompress_ir_620) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_621 : List (BitVec 8) :=
  [0x89#8, 0x7a#8, 0x68#8, 0xb8#8, 0x89#8, 0x1a#8, 0xf8#8, 0x37#8]

@[expose] def decompress_blk_621 : FnMachBlock :=
  { startOff := 16068,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.RegOffset (.gpr 20#5) (.gpr 8#5) .UXTX 2) }
    ],
    term := some { inst := .tbz .W32 true (.gpr 9#5) 31 0x350#64 } }

-- Block 621 (%0=x20, %1=x8, %2=x21, %3=x5, %4=x28, %5=x14, %6=x25, %7=x12, %8=x26, %9=x3, %10=x13, %11=x0, %12=x22, %13=x30, %14=x11, %15=x15, %16=x19, %17=x2, %18=x23, %19=x16, %20=x24, %21=x4, %22=x1, %23=x7)
@[expose] def decompress_ir_621 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.shl64Imm 2) [22],  -- %24
      .pure .add64 [24, 0],  -- %25
      .load .W32 false false 0,  -- %26
      .pure .zext32to64 [0],  -- %27
      .pure .zext32to64 [1]  -- %28
    ],
    term := .condBr (.bitOne64 1 31) 649 [26, 27, 24, 23, 22, 21, 20, 19, 18, 16, 15, 14, 13, 12, 11, 25, 10, 9, 8, 7, 6] 622 [0, 25, 26, 27, 24, 23, 22, 21, 28, 17, 20, 19, 18, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 5, 6] }

theorem decompress_blk621_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_621 decompress_blk_621 = true := by
  decide +kernel

theorem decompress_blk621_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 621 decompress_blk_621 == some decompress_ir_621) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_622 : List (BitVec 8) :=
  [0x3f#8, 0x01#8, 0x05#8, 0x6b#8, 0x4c#8, 0x1a#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_622 : FnMachBlock :=
  { startOff := 16076,
    insts := [
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 9#5) (.gpr 5#5) .LSL 0 }
    ],
    term := some { inst := .bCond .GT 0x348#64 } }

-- Block 622 (%0=x9, %1=x5, %2=x21, %3=x8, %4=x28, %5=x14, %6=x25, %7=x12, %8=x20, %9=x0, %10=x26, %11=x3, %12=x13, %13=x22, %14=x30, %15=x11, %16=x15, %17=x19, %18=x2, %19=x23, %20=x16, %21=x24, %22=x4, %23=x7, %24=x1)
@[expose] def decompress_ir_622 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [24],  -- %25
      .pure .trunc64to32 [24],  -- %26
      .pure .sub32 [1, 0],  -- %27
      .pure .subFlags32 [2, 1]  -- %28
    ],
    term := .condBr (.flags .GT 0) 649 [26, 25, 24, 23, 22, 21, 18, 17, 16, 15, 14, 13, 12, 11, 10, 27, 9, 8, 7, 6, 4] 623 [25, 20, 19, 26, 27, 24, 23, 22, 21, 5, 18, 17, 16, 8, 12, 4, 10, 7, 15, 14, 13, 11, 9, 6] }

theorem decompress_blk622_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_622 decompress_blk_622 = true := by
  decide +kernel

theorem decompress_blk622_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 622 decompress_blk_622 == some decompress_ir_622) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_623 : List (BitVec 8) :=
  [0x08#8, 0x05#8, 0x00#8, 0x91#8, 0x1f#8, 0x05#8, 0x04#8, 0xf1#8, 0x41#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_623 : FnMachBlock :=
  { startOff := 16084,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.gpr 8#5) 1#12 false },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 8#5) 257#12 false }
    ],
    term := some { inst := .bCond .NE 0xffffffffffffffe8#64 } }

-- Block 623 (%0=x8, %1=x20, %2=x0, %3=x21, %4=x5, %5=x28, %6=x14, %7=x25, %8=x12, %9=x7, %10=x26, %11=x3, %12=x13, %13=x16, %14=x15, %15=x1, %16=x2, %17=x24, %18=x22, %19=x30, %20=x11, %21=x19, %22=x23, %23=x4)
@[expose] def decompress_ir_623 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x1#64) [],  -- %24
      .pure .add64 [24, 0],  -- %25
      .pure (.const64 0x101#64) [],  -- %26
      .pure .sub64 [1, 0],  -- %27
      .pure .subFlags64 [2, 1]  -- %28
    ],
    term := .condBr (.flags .NE 0) 621 [27, 3, 25, 24, 23, 22, 21, 20, 18, 17, 16, 26, 10, 9, 8, 14, 7, 12, 6, 15, 11, 5, 13, 19] 624 [26, 25, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 7, 24, 6, 5, 27] }

theorem decompress_blk623_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_623 decompress_blk_623 = true := by
  decide +kernel

theorem decompress_blk623_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 623 decompress_blk_623 == some decompress_ir_623) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_624 : List (BitVec 8) :=
  [0x09#8, 0x30#8, 0x11#8, 0x91#8, 0xe8#8, 0x1f#8, 0x80#8, 0x92#8]

@[expose] def decompress_blk_624 : FnMachBlock :=
  { startOff := 16096,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 9#5) (.gpr 0#5) 1100#12 false },
      { inst := .moveWide .W64 .MOVN (.gpr 8#5) 0xff#16 0 }
    ],
    term := none }

-- Block 624 (%0=x0, %1=x21, %2=x28, %3=x14, %4=x25, %5=x12, %6=x7, %7=x26, %8=x3, %9=x13, %10=x16, %11=x15, %12=x1, %13=x2, %14=x24, %15=x22, %16=x30, %17=x19, %18=x5, %19=x23, %20=x4, %21=x20)
@[expose] def decompress_ir_624 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x44c#64) [],  -- %22
      .pure .add64 [22, 0],  -- %23
      .pure (.const64 0xffffffffffffff00#64) []  -- %24
    ],
    term := .jump 625 [1, 0, 23, 22, 21, 20, 19, 18, 17, 16, 15, 24, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3] }

theorem decompress_blk624_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_624 decompress_blk_624 = true := by
  decide +kernel

theorem decompress_blk624_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 624 decompress_blk_624 == some decompress_ir_624) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_625 : List (BitVec 8) :=
  [0x2a#8, 0xad#8, 0x7f#8, 0x29#8, 0x5f#8, 0x01#8, 0x0b#8, 0x6b#8, 0xec#8, 0x1a#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_625 : FnMachBlock :=
  { startOff := 16104,
    insts := [
      { inst := .ldp .W32 false (.gpr 10#5) (.gpr 11#5) (.Offset (.gpr 9#5) 0xfffffffffffffffc#64) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 10#5) (.gpr 11#5) .LSL 0 }
    ],
    term := some { inst := .bCond .GT 0x35c#64 } }

-- Block 625 (%0=x9, %1=x8, %2=x21, %3=x28, %4=x14, %5=x25, %6=x12, %7=x7, %8=x26, %9=x3, %10=x13, %11=x0, %12=x16, %13=x15, %14=x1, %15=x2, %16=x24, %17=x22, %18=x30, %19=x19, %20=x5, %21=x23, %22=x4, %23=x20)
@[expose] def decompress_ir_625 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0xfffffffffffffffc#64) [],  -- %24
      .pure .add64 [24, 0],  -- %25
      .load .X64 false true 0,  -- %26
      .pure .trunc64to32 [0],  -- %27
      .pure (.lsr64Imm 32) [1],  -- %28
      .pure .trunc64to32 [0],  -- %29
      .pure .sub32 [2, 0],  -- %30
      .pure .subFlags32 [3, 1]  -- %31
    ],
    term := .condBr (.flags .GT 0) 652 [30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 14, 13, 18, 12, 16, 11, 10, 19, 15, 9, 17] 626 [30, 31, 20, 19, 18, 17, 16, 21, 15, 25, 29, 28, 27, 26, 24, 12, 11, 13, 23, 22, 14, 10, 9, 8] }

theorem decompress_blk625_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_625 decompress_blk_625 = true := by
  decide +kernel

theorem decompress_blk625_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 625 decompress_blk_625 == some decompress_ir_625) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_626 : List (BitVec 8) :=
  [0x08#8, 0x05#8, 0x00#8, 0xb1#8, 0x29#8, 0x11#8, 0x00#8, 0x91#8, 0x63#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_626 : FnMachBlock :=
  { startOff := 16116,
    insts := [
      { inst := .addSubImm .W64 .ADDS (.gpr 8#5) (.gpr 8#5) 1#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 9#5) (.gpr 9#5) 4#12 false }
    ],
    term := some { inst := .bCond .CC 0xffffffffffffffec#64 } }

-- Block 626 (%0=x8, %1=x9, %2=x0, %3=x16, %4=x15, %5=x1, %6=x2, %7=x13, %8=x24, %9=x12, %10=x21, %11=x28, %12=x14, %13=x25, %14=x7, %15=x19, %16=x5, %17=x30, %18=x26, %19=x3, %20=x22, %21=x23, %22=x4, %23=x20)
@[expose] def decompress_ir_626 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x1#64) [],  -- %24
      .pure .add64 [24, 0],  -- %25
      .pure .addFlags64 [25, 1],  -- %26
      .pure (.const64 0x4#64) [],  -- %27
      .pure .add64 [26, 0]  -- %28
    ],
    term := .condBr (.flags .CC 2) 625 [0, 3, 18, 17, 16, 15, 19, 14, 10, 9, 21, 26, 25, 24, 23, 22, 20, 8, 11, 13, 12, 7, 6, 5] 627 [26, 25, 24, 23, 22, 21, 20, 19, 14, 16, 13, 12, 11, 15, 17, 10, 18, 5, 8] }

theorem decompress_blk626_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_626 decompress_blk_626 = true := by
  decide +kernel

theorem decompress_blk626_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 626 decompress_blk_626 == some decompress_ir_626) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_627 : List (BitVec 8) :=
  [0x08#8, 0x34#8, 0x40#8, 0xb9#8, 0x09#8, 0x00#8, 0x80#8, 0x12#8, 0xfb#8, 0x03#8, 0x10#8, 0x2a#8, 0x09#8, 0x70#8, 0x0c#8, 0xb9#8, 0x49#8, 0x00#8, 0x80#8, 0x52#8, 0x1f#8, 0x09#8, 0x00#8, 0x71#8, 0x1f#8, 0x10#8, 0x00#8, 0xb9#8, 0x1f#8, 0x30#8, 0x00#8, 0x39#8, 0x09#8, 0x08#8, 0x00#8, 0xb9#8, 0xaf#8, 0x43#8, 0x1d#8, 0xb8#8, 0xa1#8, 0x83#8, 0x1e#8, 0xf8#8, 0xe2#8, 0x13#8, 0x00#8, 0xf9#8, 0xad#8, 0x83#8, 0x1b#8, 0xb8#8, 0xf8#8, 0x53#8, 0x00#8, 0xb9#8, 0xec#8, 0x1f#8, 0x00#8, 0xf9#8, 0xea#8, 0x2a#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_627 : FnMachBlock :=
  { startOff := 16128,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x34#64) },
      { inst := .moveWide .W32 .MOVN (.gpr 9#5) 0x0#16 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 27#5) (.xzr) (.gpr 16#5) .LSL 0 },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 0#5) 0xc70#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x2#16 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 2#12 false },
      { inst := .str .W32 (.xzr) (.Offset (.gpr 0#5) 0x10#64) },
      { inst := .str .B8 (.xzr) (.Offset (.gpr 0#5) 0xc#64) },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 0#5) 0x8#64) },
      { inst := .str .W32 (.gpr 15#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffd4#64) },
      { inst := .str .X64 (.gpr 1#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffe8#64) },
      { inst := .str .X64 (.gpr 2#5) (.Offset (.sp) 0x20#64) },
      { inst := .str .W32 (.gpr 13#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffb8#64) },
      { inst := .str .W32 (.gpr 24#5) (.Offset (.sp) 0x50#64) },
      { inst := .str .X64 (.gpr 12#5) (.Offset (.sp) 0x38#64) }
    ],
    term := some { inst := .bCond .GE 0x55c#64 } }

-- Block 627 (%0=x0, %1=x16, %2=x15, %3=x1, %4=x2, %5=x13, %6=x24, %7=x12, %8=x7, %9=x14, %10=x19, %11=x5, %12=x30, %13=x25, %14=x28, %15=x26, %16=x21, %17=x20, %18=x22)
@[expose] def decompress_ir_627 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x34#64) [],  -- %19
      .pure .add64 [19, 0],  -- %20
      .load .W32 false false 0,  -- %21
      .pure (.const32 0xffffffff#32) [],  -- %22
      .pure (.const32 0x0#32) [],  -- %23
      .pure .trunc64to32 [22],  -- %24
      .pure .or32 [1, 0],  -- %25
      .pure (.const64 0xc70#64) [],  -- %26
      .pure .add64 [26, 0],  -- %27
      .store .W32 0 5,  -- effect
      .pure (.const32 0x2#32) [],  -- %28
      .pure (.const32 0x2#32) [],  -- %29
      .pure .sub32 [8, 0],  -- %30
      .pure .subFlags32 [9, 1],  -- %31
      .pure (.const64 0x10#64) [],  -- %32
      .pure .add64 [32, 0],  -- %33
      .pure (.const32 0x0#32) [],  -- %34
      .store .W32 1 0,  -- effect
      .pure (.const64 0xc#64) [],  -- %35
      .pure .add64 [35, 0],  -- %36
      .pure (.const32 0x0#32) [],  -- %37
      .store .B8 1 0,  -- effect
      .pure (.const64 0x8#64) [],  -- %38
      .pure .add64 [38, 0],  -- %39
      .store .W32 0 11,  -- effect
      .pure (.allocaAddr 0 136) [],  -- %40
      .pure (.const64 0xffffffffffffffd4#64) [],  -- %41
      .pure .add64 [1, 0],  -- %42
      .pure .trunc64to32 [40],  -- %43
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 136) [],  -- %44
      .pure (.const64 0xffffffffffffffe8#64) [],  -- %45
      .pure .add64 [1, 0],  -- %46
      .store .X64 0 43,  -- effect
      .pure (.allocaAddr 0 8) [],  -- %47
      .store .X64 0 43,  -- effect
      .pure (.allocaAddr 0 136) [],  -- %48
      .pure (.const64 0xffffffffffffffb8#64) [],  -- %49
      .pure .add64 [1, 0],  -- %50
      .pure .trunc64to32 [45],  -- %51
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 56) [],  -- %52
      .pure .trunc64to32 [46],  -- %53
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 32) [],  -- %54
      .store .X64 0 47,  -- effect
      .pure .zext32to64 [29],  -- %55
      .pure .zext32to64 [30]  -- %56
    ],
    term := .condBr (.flags .GE 25) 668 [56, 48, 47, 46, 45, 44, 43, 42, 41, 40, 1, 39, 38] 628 [56, 43, 42, 47, 46, 41, 45, 40, 48, 0, 39, 38, 44] }

theorem decompress_blk627_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_627 decompress_blk_627 = true := by
  decide +kernel

theorem decompress_blk627_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 627 decompress_blk_627 == some decompress_ir_627) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_628 : List (BitVec 8) :=
  [0x08#8, 0xb0#8, 0x40#8, 0x39#8, 0xf7#8, 0x03#8, 0x19#8, 0xaa#8, 0xbc#8, 0x83#8, 0x1d#8, 0xb8#8, 0xee#8, 0x2b#8, 0x00#8, 0xb9#8, 0x48#8, 0x19#8, 0x00#8, 0x34#8]

@[expose] def decompress_blk_628 : FnMachBlock :=
  { startOff := 16192,
    insts := [
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x2c#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 23#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .str .W32 (.gpr 28#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffd8#64) },
      { inst := .str .W32 (.gpr 14#5) (.Offset (.sp) 0x28#64) }
    ],
    term := some { inst := .cbz .W32 false (.gpr 8#5) 0x328#64 } }

-- Block 628 (%0=x0, %1=x25, %2=x28, %3=x14, %4=x19, %5=x26, %6=x5, %7=x21, %8=x7, %9=x27, %10=x20, %11=x22, %12=x30)
@[expose] def decompress_ir_628 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x2c#64) [],  -- %13
      .pure .add64 [13, 0],  -- %14
      .load .B8 false false 0,  -- %15
      .pure (.const64 0x0#64) [],  -- %16
      .pure .or64 [0, 15],  -- %17
      .pure (.allocaAddr 0 136) [],  -- %18
      .pure (.const64 0xffffffffffffffd8#64) [],  -- %19
      .pure .add64 [1, 0],  -- %20
      .pure .trunc64to32 [18],  -- %21
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 16) [],  -- %22
      .pure .trunc64to32 [19],  -- %23
      .store .W32 1 0  -- effect
    ],
    term := .condBr (.eqZero32 8) 653 [23, 19, 18, 17, 13, 15, 14, 6, 16, 12, 11] 629 [16, 23, 19, 15, 14, 17, 6, 12] }

theorem decompress_blk628_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_628 decompress_blk_628 = true := by
  decide +kernel

theorem decompress_blk628_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 628 decompress_blk_628 == some decompress_ir_628) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_629 : List (BitVec 8) :=
  [0xf9#8, 0x03#8, 0x15#8, 0x2a#8, 0x08#8, 0x30#8, 0x21#8, 0x91#8, 0x29#8, 0x20#8, 0x80#8, 0x52#8, 0x0a#8, 0x20#8, 0x11#8, 0x91#8, 0xb3#8, 0x03#8, 0x1c#8, 0xf8#8, 0xe7#8, 0x4b#8, 0x00#8, 0xb9#8, 0xfb#8, 0x33#8, 0x00#8, 0xb9#8]

@[expose] def decompress_blk_629 : FnMachBlock :=
  { startOff := 16212,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 25#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.gpr 0#5) 2124#12 false },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x101#16 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 10#5) (.gpr 0#5) 1096#12 false },
      { inst := .str .X64 (.gpr 19#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffc0#64) },
      { inst := .str .W32 (.gpr 7#5) (.Offset (.sp) 0x48#64) },
      { inst := .str .W32 (.gpr 27#5) (.Offset (.sp) 0x30#64) }
    ],
    term := none }

-- Block 629 (%0=x21, %1=x0, %2=x19, %3=x7, %4=x27, %5=x5, %6=x23, %7=x22)
@[expose] def decompress_ir_629 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %8
      .pure .trunc64to32 [8],  -- %9
      .pure .or32 [1, 0],  -- %10
      .pure (.const64 0x84c#64) [],  -- %11
      .pure .add64 [10, 0],  -- %12
      .pure (.const32 0x101#32) [],  -- %13
      .pure (.const64 0x448#64) [],  -- %14
      .pure .add64 [13, 0],  -- %15
      .pure (.allocaAddr 0 136) [],  -- %16
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %17
      .pure .add64 [1, 0],  -- %18
      .store .X64 0 16,  -- effect
      .pure (.allocaAddr 0 48) [],  -- %19
      .pure .trunc64to32 [16],  -- %20
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %21
      .pure .trunc64to32 [17],  -- %22
      .store .W32 1 0,  -- effect
      .pure .zext32to64 [9],  -- %23
      .pure .zext32to64 [13]  -- %24
    ],
    term := .jump 630 [9, 1, 19, 23, 12, 0, 18, 17] }

theorem decompress_blk629_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_629 decompress_blk_629 = true := by
  decide +kernel

theorem decompress_blk629_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 629 decompress_blk_629 == some decompress_ir_629) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_630 : List (BitVec 8) :=
  [0x4b#8, 0x01#8, 0x40#8, 0xb9#8, 0x29#8, 0x05#8, 0x00#8, 0xf1#8, 0x4b#8, 0x05#8, 0x04#8, 0xb9#8, 0x4a#8, 0x11#8, 0x00#8, 0x91#8, 0x81#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_630 : FnMachBlock :=
  { startOff := 16240,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.gpr 10#5) 0x0#64) },
      { inst := .addSubImm .W64 .SUBS (.gpr 9#5) (.gpr 9#5) 1#12 false },
      { inst := .str .W32 (.gpr 11#5) (.Offset (.gpr 10#5) 0x404#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 10#5) (.gpr 10#5) 4#12 false }
    ],
    term := some { inst := .bCond .NE 0xfffffffffffffff0#64 } }

-- Block 630 (%0=x10, %1=x9, %2=x5, %3=x0, %4=x8, %5=x25, %6=x23, %7=x22)
@[expose] def decompress_ir_630 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .W32 false false 7,  -- %8
      .pure (.const64 0x1#64) [],  -- %9
      .pure .sub64 [8, 0],  -- %10
      .pure .subFlags64 [9, 1],  -- %11
      .pure (.const64 0x404#64) [],  -- %12
      .pure .add64 [12, 0],  -- %13
      .store .W32 0 5,  -- effect
      .pure (.const64 0x4#64) [],  -- %14
      .pure .add64 [14, 0]  -- %15
    ],
    term := .condBr (.flags .NE 4) 630 [0, 5, 13, 12, 11, 10, 9, 8] 631 [13, 12, 11, 10, 9, 8] }

theorem decompress_blk630_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_630 decompress_blk_630 = true := by
  decide +kernel

theorem decompress_blk630_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 630 decompress_blk_630 == some decompress_ir_630) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_631 : List (BitVec 8) :=
  [0xbf#8, 0x04#8, 0x00#8, 0x71#8, 0x2b#8, 0x03#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_631 : FnMachBlock :=
  { startOff := 16260,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 5#5) 1#12 false }
    ],
    term := some { inst := .bCond .LT 0x64#64 } }

-- Block 631 (%0=x5, %1=x0, %2=x8, %3=x25, %4=x23, %5=x22)
@[expose] def decompress_ir_631 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [5],  -- %6
      .pure (.const32 0x1#32) [],  -- %7
      .pure .sub32 [1, 0],  -- %8
      .pure .subFlags32 [2, 1]  -- %9
    ],
    term := .condBr (.flags .LT 0) 634 [8, 9, 6, 5, 4] 632 [9, 8, 7, 6, 5, 4] }

theorem decompress_blk631_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_631 decompress_blk_631 = true := by
  decide +kernel

theorem decompress_blk631_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 631 decompress_blk_631 == some decompress_ir_631) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_632 : List (BitVec 8) :=
  [0xe9#8, 0x03#8, 0x1f#8, 0xaa#8, 0xea#8, 0x03#8, 0x05#8, 0x2a#8]

@[expose] def decompress_blk_632 : FnMachBlock :=
  { startOff := 16268,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 9#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 10#5) (.xzr) (.gpr 5#5) .LSL 0 }
    ],
    term := none }

-- Block 632 (%0=x5, %1=x0, %2=x8, %3=x25, %4=x23, %5=x22)
@[expose] def decompress_ir_632 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %6
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [1, 0],  -- %8
      .pure (.const32 0x0#32) [],  -- %9
      .pure .trunc64to32 [9],  -- %10
      .pure .or32 [1, 0],  -- %11
      .pure .zext32to64 [0]  -- %12
    ],
    term := .jump 633 [11, 4, 10, 0, 12, 9, 8, 7] }

theorem decompress_blk632_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_632 decompress_blk_632 = true := by
  decide +kernel

theorem decompress_blk632_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 632 decompress_blk_632 == some decompress_ir_632) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_633 : List (BitVec 8) :=
  [0x0b#8, 0x2c#8, 0x46#8, 0xf9#8, 0x2c#8, 0xf9#8, 0x7f#8, 0xd3#8, 0x0e#8, 0x30#8, 0x46#8, 0xf9#8, 0x2f#8, 0x7d#8, 0x01#8, 0x53#8, 0x3f#8, 0x01#8, 0x00#8, 0x72#8, 0x6c#8, 0x69#8, 0x6c#8, 0x38#8, 0x0d#8, 0x79#8, 0x6c#8, 0xb8#8, 0x6d#8, 0x79#8, 0x29#8, 0x78#8, 0x29#8, 0x05#8, 0x00#8, 0x91#8, 0xcb#8, 0x69#8, 0x6f#8, 0x38#8, 0xb0#8, 0x7d#8, 0x10#8, 0x53#8, 0x71#8, 0x0d#8, 0x00#8, 0x12#8, 0x6b#8, 0x0d#8, 0x1c#8, 0x12#8, 0x30#8, 0x12#8, 0x10#8, 0x2a#8, 0x6b#8, 0x41#8, 0x4d#8, 0x2a#8, 0x0b#8, 0x12#8, 0x8b#8, 0x1a#8, 0xcb#8, 0x69#8, 0x2f#8, 0x38#8, 0x5f#8, 0x01#8, 0x09#8, 0xeb#8, 0x0b#8, 0x79#8, 0x6c#8, 0xb8#8, 0x6b#8, 0x05#8, 0x00#8, 0x11#8, 0x0b#8, 0x79#8, 0x2c#8, 0xb8#8, 0x61#8, 0xfd#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_633 : FnMachBlock :=
  { startOff := 16276,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 11#5) (.Offset (.gpr 0#5) 0xc58#64) },
      { inst := .bitfield .W64 .UBFM (.gpr 12#5) (.gpr 9#5) 63 62 },
      { inst := .ldr .W64 .X64 false (.gpr 14#5) (.Offset (.gpr 0#5) 0xc60#64) },
      { inst := .bitfield .W32 .UBFM (.gpr 15#5) (.gpr 9#5) 1 31 },
      { inst := .logicalImm .W32 .ANDS (.xzr) (.gpr 9#5) 0x100000001#64 },
      { inst := .ldr .W32 .B8 false (.gpr 12#5) (.RegOffset (.gpr 11#5) (.gpr 12#5) .UXTX 0) },
      { inst := .ldr .W32 .W32 false (.gpr 13#5) (.RegOffset (.gpr 8#5) (.gpr 12#5) .UXTX 2) },
      { inst := .str .H16 (.gpr 13#5) (.RegOffset (.gpr 11#5) (.gpr 9#5) .UXTX 1) },
      { inst := .addSubImm .W64 .ADD (.gpr 9#5) (.gpr 9#5) 1#12 false },
      { inst := .ldr .W32 .B8 false (.gpr 11#5) (.RegOffset (.gpr 14#5) (.gpr 15#5) .UXTX 0) },
      { inst := .bitfield .W32 .UBFM (.gpr 16#5) (.gpr 13#5) 16 31 },
      { inst := .logicalImm .W32 .AND (.gpr 17#5) (.gpr 11#5) 0xf0000000f#64 },
      { inst := .logicalImm .W32 .AND (.gpr 11#5) (.gpr 11#5) 0xf0000000f0#64 },
      { inst := .logicalShift .W32 .ORR (.gpr 16#5) (.gpr 17#5) (.gpr 16#5) .LSL 4 },
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.gpr 11#5) (.gpr 13#5) .LSR 16 },
      { inst := .condSelect .W32 .CSEL (.gpr 11#5) (.gpr 16#5) (.gpr 11#5) .NE },
      { inst := .str .B8 (.gpr 11#5) (.RegOffset (.gpr 14#5) (.gpr 15#5) .UXTX 0) },
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 10#5) (.gpr 9#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.RegOffset (.gpr 8#5) (.gpr 12#5) .UXTX 2) },
      { inst := .addSubImm .W32 .ADD (.gpr 11#5) (.gpr 11#5) 1#12 false },
      { inst := .str .W32 (.gpr 11#5) (.RegOffset (.gpr 8#5) (.gpr 12#5) .UXTX 2) }
    ],
    term := some { inst := .bCond .NE 0xffffffffffffffac#64 } }

-- Block 633 (%0=x0, %1=x9, %2=x8, %3=x10, %4=x5, %5=x25, %6=x23, %7=x22)
@[expose] def decompress_ir_633 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0xc58#64) [],  -- %8
      .pure .add64 [8, 0],  -- %9
      .load .X64 false true 0,  -- %10
      .pure (.shl64Imm 1) [9],  -- %11
      .pure (.const64 0xc60#64) [],  -- %12
      .pure .add64 [12, 0],  -- %13
      .load .X64 false true 0,  -- %14
      .pure .trunc64to32 [13],  -- %15
      .pure (.lsr32Imm 1) [0],  -- %16
      .pure .trunc64to32 [15],  -- %17
      .pure (.const32 0x1#32) [],  -- %18
      .pure .and32 [1, 0],  -- %19
      .pure .andFlags32 [2, 1],  -- %20
      .pure .add64 [10, 9],  -- %21
      .load .B8 false false 0,  -- %22
      .pure .zext32to64 [0],  -- %23
      .pure (.shl64Imm 2) [0],  -- %24
      .pure .add64 [22, 0],  -- %25
      .load .W32 false false 0,  -- %26
      .pure (.shl64Imm 1) [25],  -- %27
      .pure .add64 [17, 0],  -- %28
      .store .H16 0 2,  -- effect
      .pure (.const64 0x1#64) [],  -- %29
      .pure .add64 [28, 0],  -- %30
      .pure .zext32to64 [14],  -- %31
      .pure .add64 [17, 0],  -- %32
      .load .B8 false false 0,  -- %33
      .pure (.lsr32Imm 16) [7],  -- %34
      .pure (.const32 0xf#32) [],  -- %35
      .pure .and32 [2, 0],  -- %36
      .pure (.const32 0xf0#32) [],  -- %37
      .pure .and32 [4, 0],  -- %38
      .pure (.shl32Imm 4) [4],  -- %39
      .pure .or32 [3, 0],  -- %40
      .pure (.lsr32Imm 16) [14],  -- %41
      .pure .or32 [3, 0],  -- %42
      .pure (.csel32 .NE) [2, 0, 22],  -- %43
      .pure .zext32to64 [27],  -- %44
      .pure .add64 [30, 0],  -- %45
      .store .B8 0 2,  -- effect
      .pure .sub64 [42, 15],  -- %46
      .pure .subFlags64 [43, 16],  -- %47
      .pure .zext32to64 [25],  -- %48
      .pure (.shl64Imm 2) [0],  -- %49
      .pure .add64 [47, 0],  -- %50
      .load .W32 false false 0,  -- %51
      .pure (.const32 0x1#32) [],  -- %52
      .pure .add32 [1, 0],  -- %53
      .pure .zext32to64 [31],  -- %54
      .pure (.shl64Imm 2) [0],  -- %55
      .pure .add64 [53, 0],  -- %56
      .store .W32 0 3  -- effect
    ],
    term := .condBr (.flags .NE 9) 633 [56, 26, 54, 53, 52, 51, 50, 49] 634 [56, 52, 51, 50, 49] }

theorem decompress_blk633_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_633 decompress_blk_633 = true := by
  decide +kernel

theorem decompress_blk633_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 633 decompress_blk_633 == some decompress_ir_633) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_634 : List (BitVec 8) :=
  [0x0f#8, 0x38#8, 0x80#8, 0xb9#8, 0x08#8, 0x30#8, 0x46#8, 0xf9#8, 0x0a#8, 0x2c#8, 0x46#8, 0xf9#8, 0xe5#8, 0x0b#8, 0x00#8, 0xf9#8, 0xe9#8, 0x7d#8, 0x01#8, 0x13#8, 0x5b#8, 0x79#8, 0x6f#8, 0x78#8, 0x08#8, 0xc9#8, 0x69#8, 0x38#8, 0xe9#8, 0x01#8, 0x1e#8, 0x53#8, 0x08#8, 0x25#8, 0xc9#8, 0x1a#8, 0x1b#8, 0x0d#8, 0x10#8, 0x33#8]

@[expose] def decompress_blk_634 : FnMachBlock :=
  { startOff := 16364,
    insts := [
      { inst := .ldr .W64 .W32 true (.gpr 15#5) (.Offset (.gpr 0#5) 0x38#64) },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 0#5) 0xc60#64) },
      { inst := .ldr .W64 .X64 false (.gpr 10#5) (.Offset (.gpr 0#5) 0xc58#64) },
      { inst := .str .X64 (.gpr 5#5) (.Offset (.sp) 0x10#64) },
      { inst := .bitfield .W32 .SBFM (.gpr 9#5) (.gpr 15#5) 1 31 },
      { inst := .ldr .W32 .H16 false (.gpr 27#5) (.RegOffset (.gpr 10#5) (.gpr 15#5) .UXTX 1) },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.RegOffset (.gpr 8#5) (.gpr 9#5) .SXTW 0) },
      { inst := .bitfield .W32 .UBFM (.gpr 9#5) (.gpr 15#5) 30 0 },
      { inst := .dataProc2 .W32 .LSRV (.gpr 8#5) (.gpr 8#5) (.gpr 9#5) },
      { inst := .bitfield .W32 .BFM (.gpr 27#5) (.gpr 8#5) 16 3 }
    ],
    term := none }

-- Block 634 (%0=x0, %1=x5, %2=x25, %3=x23, %4=x22)
@[expose] def decompress_ir_634 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x38#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .load .W32 true true 0,  -- %7
      .pure (.const64 0xc60#64) [],  -- %8
      .pure .add64 [8, 0],  -- %9
      .load .X64 false true 0,  -- %10
      .pure (.const64 0xc58#64) [],  -- %11
      .pure .add64 [11, 0],  -- %12
      .load .X64 false true 0,  -- %13
      .pure .trunc64to32 [6],  -- %14
      .pure (.asr32Imm 1) [0],  -- %15
      .pure (.shl64Imm 1) [8],  -- %16
      .pure .add64 [3, 0],  -- %17
      .load .H16 false false 0,  -- %18
      .pure .sext32to64 [3],  -- %19
      .pure .add64 [9, 0],  -- %20
      .load .B8 false false 0,  -- %21
      .pure .trunc64to32 [14],  -- %22
      .pure (.ubfm32 30 0) [0],  -- %23
      .pure .lsr32 [2, 0],  -- %24
      .pure (.bfm32 16 3) [6, 0],  -- %25
      .pure .zext32to64 [0]  -- %26
    ],
    term := .jump 635 [0, 26, 19, 24, 23, 25, 22] }

theorem decompress_blk634_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_634 decompress_blk_634 = true := by
  decide +kernel

theorem decompress_blk634_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 634 decompress_blk_634 == some decompress_ir_634) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_635 : List (BitVec 8) :=
  [0xe9#8, 0x03#8, 0x1b#8, 0x2a#8, 0x0a#8, 0x2c#8, 0x46#8, 0xf9#8, 0x0b#8, 0x30#8, 0x46#8, 0xf9#8, 0x29#8, 0xfd#8, 0x41#8, 0xd3#8, 0xe8#8, 0x03#8, 0x0f#8, 0x2a#8, 0xef#8, 0x03#8, 0x1b#8, 0x2a#8, 0x5b#8, 0x59#8, 0x7b#8, 0x78#8, 0x0d#8, 0x7d#8, 0x10#8, 0x53#8, 0xff#8, 0x01#8, 0x00#8, 0x72#8, 0x6c#8, 0x69#8, 0x69#8, 0x38#8, 0x48#8, 0x59#8, 0x2f#8, 0x78#8, 0x6a#8, 0x69#8, 0x69#8, 0x38#8, 0x4e#8, 0x0d#8, 0x00#8, 0x12#8, 0x4a#8, 0x0d#8, 0x1c#8, 0x12#8, 0xcd#8, 0x11#8, 0x0d#8, 0x2a#8, 0x48#8, 0x41#8, 0x48#8, 0x2a#8, 0xea#8, 0x01#8, 0x1e#8, 0x53#8, 0xa8#8, 0x11#8, 0x88#8, 0x1a#8, 0x68#8, 0x69#8, 0x29#8, 0x38#8, 0x88#8, 0x25#8, 0xca#8, 0x1a#8, 0x09#8, 0x38#8, 0x40#8, 0xb9#8, 0x1b#8, 0x0d#8, 0x10#8, 0x33#8, 0xff#8, 0x01#8, 0x09#8, 0x6b#8, 0x21#8, 0xfd#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_635 : FnMachBlock :=
  { startOff := 16404,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 9#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .ldr .W64 .X64 false (.gpr 10#5) (.Offset (.gpr 0#5) 0xc58#64) },
      { inst := .ldr .W64 .X64 false (.gpr 11#5) (.Offset (.gpr 0#5) 0xc60#64) },
      { inst := .bitfield .W64 .UBFM (.gpr 9#5) (.gpr 9#5) 1 63 },
      { inst := .logicalShift .W32 .ORR (.gpr 8#5) (.xzr) (.gpr 15#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 15#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .ldr .W32 .H16 false (.gpr 27#5) (.RegOffset (.gpr 10#5) (.gpr 27#5) .UXTW 1) },
      { inst := .bitfield .W32 .UBFM (.gpr 13#5) (.gpr 8#5) 16 31 },
      { inst := .logicalImm .W32 .ANDS (.xzr) (.gpr 15#5) 0x100000001#64 },
      { inst := .ldr .W32 .B8 false (.gpr 12#5) (.RegOffset (.gpr 11#5) (.gpr 9#5) .UXTX 0) },
      { inst := .str .H16 (.gpr 8#5) (.RegOffset (.gpr 10#5) (.gpr 15#5) .UXTW 1) },
      { inst := .ldr .W32 .B8 false (.gpr 10#5) (.RegOffset (.gpr 11#5) (.gpr 9#5) .UXTX 0) },
      { inst := .logicalImm .W32 .AND (.gpr 14#5) (.gpr 10#5) 0xf0000000f#64 },
      { inst := .logicalImm .W32 .AND (.gpr 10#5) (.gpr 10#5) 0xf0000000f0#64 },
      { inst := .logicalShift .W32 .ORR (.gpr 13#5) (.gpr 14#5) (.gpr 13#5) .LSL 4 },
      { inst := .logicalShift .W32 .ORR (.gpr 8#5) (.gpr 10#5) (.gpr 8#5) .LSR 16 },
      { inst := .bitfield .W32 .UBFM (.gpr 10#5) (.gpr 15#5) 30 0 },
      { inst := .condSelect .W32 .CSEL (.gpr 8#5) (.gpr 13#5) (.gpr 8#5) .NE },
      { inst := .str .B8 (.gpr 8#5) (.RegOffset (.gpr 11#5) (.gpr 9#5) .UXTX 0) },
      { inst := .dataProc2 .W32 .LSRV (.gpr 8#5) (.gpr 12#5) (.gpr 10#5) },
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.Offset (.gpr 0#5) 0x38#64) },
      { inst := .bitfield .W32 .BFM (.gpr 27#5) (.gpr 8#5) 16 3 },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 15#5) (.gpr 9#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0xffffffffffffffa4#64 } }

-- Block 635 (%0=x27, %1=x0, %2=x15, %3=x25, %4=x23, %5=slot1, %6=x22)
@[expose] def decompress_ir_635 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %7
      .pure .trunc64to32 [7],  -- %8
      .pure .or32 [1, 0],  -- %9
      .pure (.const64 0xc58#64) [],  -- %10
      .pure .add64 [9, 0],  -- %11
      .load .X64 false true 0,  -- %12
      .pure (.const64 0xc60#64) [],  -- %13
      .pure .add64 [12, 0],  -- %14
      .load .X64 false true 0,  -- %15
      .pure .zext32to64 [6],  -- %16
      .pure (.lsr64Imm 1) [0],  -- %17
      .pure (.const32 0x0#32) [],  -- %18
      .pure .trunc64to32 [16],  -- %19
      .pure .or32 [1, 0],  -- %20
      .pure (.const32 0x0#32) [],  -- %21
      .pure .trunc64to32 [21],  -- %22
      .pure .or32 [1, 0],  -- %23
      .pure .trunc64to32 [23],  -- %24
      .pure .zext32to64 [0],  -- %25
      .pure (.shl64Imm 1) [0],  -- %26
      .pure .add64 [14, 0],  -- %27
      .load .H16 false false 0,  -- %28
      .pure (.lsr32Imm 16) [8],  -- %29
      .pure (.const32 0x1#32) [],  -- %30
      .pure .and32 [7, 0],  -- %31
      .pure .andFlags32 [8, 1],  -- %32
      .pure .add64 [17, 15],  -- %33
      .load .B8 false false 0,  -- %34
      .pure .zext32to64 [11],  -- %35
      .pure (.shl64Imm 1) [0],  -- %36
      .pure .add64 [24, 0],  -- %37
      .store .H16 0 17,  -- effect
      .pure .add64 [22, 20],  -- %38
      .load .B8 false false 0,  -- %39
      .pure (.const32 0xf#32) [],  -- %40
      .pure .and32 [1, 0],  -- %41
      .pure (.const32 0xf0#32) [],  -- %42
      .pure .and32 [3, 0],  -- %43
      .pure (.shl32Imm 4) [14],  -- %44
      .pure .or32 [3, 0],  -- %45
      .pure (.lsr32Imm 16) [25],  -- %46
      .pure .or32 [3, 0],  -- %47
      .pure (.ubfm32 30 0) [24],  -- %48
      .pure (.csel32 .NE) [3, 1, 16],  -- %49
      .pure .add64 [34, 32],  -- %50
      .store .B8 0 1,  -- effect
      .pure .lsr32 [16, 2],  -- %51
      .pure (.const64 0x38#64) [],  -- %52
      .pure .add64 [51, 0],  -- %53
      .load .W32 false false 0,  -- %54
      .pure (.bfm32 16 3) [26, 3],  -- %55
      .pure .sub32 [32, 1],  -- %56
      .pure .subFlags32 [33, 2],  -- %57
      .pure .zext32to64 [2],  -- %58
      .pure .zext32to64 [35],  -- %59
      .pure .zext32to64 [36],  -- %60
      .pure .zext32to64 [5]  -- %61
    ],
    term := .condBr (.flags .NE 4) 635 [3, 60, 2, 58, 57, 56, 55] 636 [60, 1, 58, 57, 0, 56, 55] }

theorem decompress_blk635_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_635 decompress_blk_635 = true := by
  decide +kernel

theorem decompress_blk635_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 635 decompress_blk_635 == some decompress_ir_635) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_636 : List (BitVec 8) :=
  [0x08#8, 0x50#8, 0x40#8, 0x39#8, 0x0f#8, 0x3c#8, 0x00#8, 0xb9#8, 0x1f#8, 0x44#8, 0x04#8, 0xb9#8, 0xc8#8, 0x12#8, 0x00#8, 0x34#8]

@[expose] def decompress_blk_636 : FnMachBlock :=
  { startOff := 16500,
    insts := [
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x14#64) },
      { inst := .str .W32 (.gpr 15#5) (.Offset (.gpr 0#5) 0x3c#64) },
      { inst := .str .W32 (.xzr) (.Offset (.gpr 0#5) 0x444#64) }
    ],
    term := some { inst := .cbz .W32 false (.gpr 8#5) 0x258#64 } }

-- Block 636 (%0=x0, %1=x15, %2=x25, %3=x23, %4=x27, %5=slot1, %6=x22)
@[expose] def decompress_ir_636 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x14#64) [],  -- %7
      .pure .add64 [7, 0],  -- %8
      .load .B8 false false 0,  -- %9
      .pure (.const64 0x3c#64) [],  -- %10
      .pure .add64 [10, 0],  -- %11
      .pure .trunc64to32 [10],  -- %12
      .store .W32 1 0,  -- effect
      .pure (.const64 0x444#64) [],  -- %13
      .pure .add64 [13, 0],  -- %14
      .pure (.const32 0x0#32) [],  -- %15
      .store .W32 1 0  -- effect
    ],
    term := .condBr (.eqZero32 6) 657 [15, 14, 13, 12, 11, 10, 9] 637 [15, 14, 13, 12, 11, 10, 9] }

theorem decompress_blk636_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_636 decompress_blk_636 = true := by
  decide +kernel

theorem decompress_blk636_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 636 decompress_blk_636 == some decompress_ir_636) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_637 : List (BitVec 8) :=
  [0x08#8, 0x28#8, 0x40#8, 0xb9#8, 0x09#8, 0xd4#8, 0x90#8, 0x52#8, 0xaf#8, 0x83#8, 0x1c#8, 0xf8#8, 0x29#8, 0x00#8, 0xa0#8, 0x72#8, 0x1f#8, 0x0c#8, 0x00#8, 0xf9#8, 0x08#8, 0x7d#8, 0x09#8, 0x1b#8, 0xff#8, 0x01#8, 0x08#8, 0x6b#8, 0xa2#8, 0x17#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_637 : FnMachBlock :=
  { startOff := 16516,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x28#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x86a0#16 0 },
      { inst := .str .X64 (.gpr 15#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffc8#64) },
      { inst := .moveWide .W32 .MOVK (.gpr 9#5) 0x1#16 16 },
      { inst := .str .X64 (.xzr) (.Offset (.gpr 0#5) 0x18#64) },
      { inst := .dataProc3 .W32 .MADD (.gpr 8#5) (.gpr 8#5) (.gpr 9#5) (.xzr) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 15#5) (.gpr 8#5) .LSL 0 }
    ],
    term := some { inst := .bCond .CS 0x2f4#64 } }

-- Block 637 (%0=x0, %1=x15, %2=x25, %3=x23, %4=x27, %5=slot1, %6=x22)
@[expose] def decompress_ir_637 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x28#64) [],  -- %7
      .pure .add64 [7, 0],  -- %8
      .load .W32 false false 0,  -- %9
      .pure (.const32 0x86a0#32) [],  -- %10
      .pure (.allocaAddr 0 136) [],  -- %11
      .pure (.const64 0xffffffffffffffc8#64) [],  -- %12
      .pure .add64 [1, 0],  -- %13
      .store .X64 0 12,  -- effect
      .pure (.const32 0xffff#32) [],  -- %14
      .pure .and32 [4, 0],  -- %15
      .pure (.const32 0x10000#32) [],  -- %16
      .pure .or32 [1, 0],  -- %17
      .pure (.const64 0x18#64) [],  -- %18
      .pure .add64 [18, 0],  -- %19
      .pure (.const64 0x0#64) [],  -- %20
      .store .X64 1 0,  -- effect
      .pure .mul32 [11, 3],  -- %21
      .pure .trunc64to32 [20],  -- %22
      .pure .sub32 [0, 1],  -- %23
      .pure .subFlags32 [1, 2]  -- %24
    ],
    term := .condBr (.flags .CS 0) 660 [] 638 [24, 22, 21, 20, 19, 18] }

theorem decompress_blk637_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_637 decompress_blk_637 = true := by
  decide +kernel

theorem decompress_blk637_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 637 decompress_blk_637 == some decompress_ir_637) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_638 : List (BitVec 8) :=
  [0xf3#8, 0x03#8, 0x00#8, 0xaa#8, 0xa0#8, 0x83#8, 0x5c#8, 0xf8#8, 0x61#8, 0x22#8, 0x11#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x69#8, 0x3e#8, 0x40#8, 0xb9#8, 0x6a#8, 0x32#8, 0x46#8, 0xf9#8, 0xe8#8, 0x03#8, 0x00#8, 0x2a#8, 0x60#8, 0x42#8, 0x00#8, 0xb9#8, 0x6c#8, 0x2e#8, 0x46#8, 0xf9#8, 0x2b#8, 0xfd#8, 0x41#8, 0xd3#8, 0x8c#8, 0x79#8, 0x69#8, 0x78#8, 0x4a#8, 0x69#8, 0x6b#8, 0x38#8, 0x2b#8, 0x01#8, 0x1e#8, 0x53#8, 0x49#8, 0x25#8, 0xcb#8, 0x1a#8, 0x6a#8, 0x46#8, 0x44#8, 0xb9#8, 0x2c#8, 0x0d#8, 0x10#8, 0x33#8, 0x69#8, 0x1a#8, 0x40#8, 0xb9#8, 0x4a#8, 0x05#8, 0x00#8, 0x11#8, 0x6a#8, 0x46#8, 0x04#8, 0xb9#8, 0x6c#8, 0x3e#8, 0x00#8, 0xb9#8, 0x29#8, 0x01#8, 0x00#8, 0x35#8]

@[expose] def decompress_blk_638 : FnMachBlock :=
  { startOff := 16548,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 19#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffc8#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 1#5) (.gpr 19#5) 1096#12 false },
      { inst := .bl 0x0#64, reloc := .call26 2 (.sym "BZ2_indexIntoF" false) 2 1 },
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.Offset (.gpr 19#5) 0x3c#64) },
      { inst := .ldr .W64 .X64 false (.gpr 10#5) (.Offset (.gpr 19#5) 0xc60#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 8#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .str .W32 (.gpr 0#5) (.Offset (.gpr 19#5) 0x40#64) },
      { inst := .ldr .W64 .X64 false (.gpr 12#5) (.Offset (.gpr 19#5) 0xc58#64) },
      { inst := .bitfield .W64 .UBFM (.gpr 11#5) (.gpr 9#5) 1 63 },
      { inst := .ldr .W32 .H16 false (.gpr 12#5) (.RegOffset (.gpr 12#5) (.gpr 9#5) .UXTX 1) },
      { inst := .ldr .W32 .B8 false (.gpr 10#5) (.RegOffset (.gpr 10#5) (.gpr 11#5) .UXTX 0) },
      { inst := .bitfield .W32 .UBFM (.gpr 11#5) (.gpr 9#5) 30 0 },
      { inst := .dataProc2 .W32 .LSRV (.gpr 9#5) (.gpr 10#5) (.gpr 11#5) },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 19#5) 0x444#64) },
      { inst := .bitfield .W32 .BFM (.gpr 12#5) (.gpr 9#5) 16 3 },
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.Offset (.gpr 19#5) 0x18#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 10#5) (.gpr 10#5) 1#12 false },
      { inst := .str .W32 (.gpr 10#5) (.Offset (.gpr 19#5) 0x444#64) },
      { inst := .str .W32 (.gpr 12#5) (.Offset (.gpr 19#5) 0x3c#64) }
    ],
    term := some { inst := .cbz .W32 true (.gpr 9#5) 0x24#64 } }

-- Block 638 (%0=x0, %1=x25, %2=x23, %3=x27, %4=slot1, %5=x22)
@[expose] def decompress_ir_638 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %6
      .pure .or64 [0, 6],  -- %7
      .pure (.allocaAddr 0 136) [],  -- %8
      .pure (.const64 0xffffffffffffffc8#64) [],  -- %9
      .pure .add64 [1, 0],  -- %10
      .load .X64 false true 0,  -- %11
      .pure (.const64 0x448#64) [],  -- %12
      .pure .add64 [5, 0],  -- %13
      .call 2 [2, 0] 1,  -- %14
      .pure (.const64 0x3c#64) [],  -- %15
      .pure .add64 [8, 0],  -- %16
      .load .W32 false false 0,  -- %17
      .pure (.const64 0xc60#64) [],  -- %18
      .pure .add64 [11, 0],  -- %19
      .load .X64 false true 0,  -- %20
      .pure (.const32 0x0#32) [],  -- %21
      .pure .trunc64to32 [7],  -- %22
      .pure .or32 [1, 0],  -- %23
      .pure (.const64 0x40#64) [],  -- %24
      .pure .add64 [17, 0],  -- %25
      .pure .trunc64to32 [11],  -- %26
      .store .W32 1 0,  -- effect
      .pure (.const64 0xc58#64) [],  -- %27
      .pure .add64 [20, 0],  -- %28
      .load .X64 false true 0,  -- %29
      .pure .zext32to64 [12],  -- %30
      .pure (.lsr64Imm 1) [0],  -- %31
      .pure .zext32to64 [14],  -- %32
      .pure (.shl64Imm 1) [0],  -- %33
      .pure .add64 [4, 0],  -- %34
      .load .H16 false false 0,  -- %35
      .pure .add64 [15, 4],  -- %36
      .load .B8 false false 0,  -- %37
      .pure (.ubfm32 30 0) [20],  -- %38
      .pure .lsr32 [1, 0],  -- %39
      .pure (.const64 0x444#64) [],  -- %40
      .pure .add64 [33, 0],  -- %41
      .load .W32 false false 0,  -- %42
      .pure (.bfm32 16 3) [7, 3],  -- %43
      .pure (.const64 0x18#64) [],  -- %44
      .pure .add64 [37, 0],  -- %45
      .load .W32 false false 0,  -- %46
      .pure (.const32 0x1#32) [],  -- %47
      .pure .add32 [5, 0],  -- %48
      .pure (.const64 0x444#64) [],  -- %49
      .pure .add64 [42, 0],  -- %50
      .store .W32 0 2,  -- effect
      .pure (.const64 0x3c#64) [],  -- %51
      .pure .add64 [44, 0],  -- %52
      .store .W32 0 9,  -- effect
      .pure .zext32to64 [6],  -- %53
      .pure .zext32to64 [30],  -- %54
      .pure .zext32to64 [31]  -- %55
    ],
    term := .condBr (.neZero32 9) 640 [2, 54, 48, 53, 1, 52, 51, 50] 639 [48, 54, 53, 0, 52, 51, 50] }

theorem decompress_blk638_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_638 decompress_blk_638 = true := by
  decide +kernel

theorem decompress_blk638_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 638 decompress_blk_638 == some decompress_ir_638) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_639 : List (BitVec 8) :=
  [0x6b#8, 0x1e#8, 0x80#8, 0xb9#8, 0x0c#8, 0x00#8, 0x00#8, 0x90#8, 0x8c#8, 0x01#8, 0x00#8, 0x91#8, 0x69#8, 0x05#8, 0x00#8, 0x11#8, 0x3f#8, 0x01#8, 0x08#8, 0x71#8, 0x89#8, 0x79#8, 0x6b#8, 0xb8#8, 0xeb#8, 0x07#8, 0x8b#8, 0x1a#8, 0x6b#8, 0x1e#8, 0x00#8, 0xb9#8]

@[expose] def decompress_blk_639 : FnMachBlock :=
  { startOff := 16632,
    insts := [
      { inst := .ldr .W64 .W32 true (.gpr 11#5) (.Offset (.gpr 19#5) 0x1c#64) },
      { inst := .nop, reloc := .adrpAdd 9 (.sym "BZ2_rNums" false) 0 (.gpr 12#5) },
      { inst := .addSubImm .W32 .ADD (.gpr 9#5) (.gpr 11#5) 1#12 false },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 9#5) 512#12 false },
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.RegOffset (.gpr 12#5) (.gpr 11#5) .UXTX 2) },
      { inst := .condSelect .W32 .CSINC (.gpr 11#5) (.xzr) (.gpr 11#5) .EQ },
      { inst := .str .W32 (.gpr 11#5) (.Offset (.gpr 19#5) 0x1c#64) }
    ],
    term := none }

-- Block 639 (%0=x19, %1=x25, %2=x23, %3=x8, %4=x27, %5=slot1, %6=x22)
@[expose] def decompress_ir_639 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x1c#64) [],  -- %7
      .pure .add64 [7, 0],  -- %8
      .load .W32 true true 0,  -- %9
      .pure (.symAddr 9 0) [],  -- %10
      .pure .trunc64to32 [1],  -- %11
      .pure (.const32 0x1#32) [],  -- %12
      .pure .add32 [1, 0],  -- %13
      .pure (.const32 0x200#32) [],  -- %14
      .pure .sub32 [1, 0],  -- %15
      .pure .subFlags32 [2, 1],  -- %16
      .pure (.shl64Imm 2) [7],  -- %17
      .pure .add64 [7, 0],  -- %18
      .load .W32 false false 0,  -- %19
      .pure (.const32 0x0#32) [],  -- %20
      .pure .trunc64to32 [11],  -- %21
      .pure (.csinc32 .EQ) [1, 0, 5],  -- %22
      .pure (.const64 0x1c#64) [],  -- %23
      .pure .add64 [23, 0],  -- %24
      .store .W32 0 2,  -- effect
      .pure .zext32to64 [5]  -- %25
    ],
    term := .jump 640 [0, 24, 25, 23, 22, 21, 20, 19] }

theorem decompress_blk639_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_639 decompress_blk_639 = true := by
  decide +kernel

theorem decompress_blk639_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 639 decompress_blk_639 == some decompress_ir_639) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_640 : List (BitVec 8) :=
  [0x29#8, 0x05#8, 0x00#8, 0x51#8, 0xf5#8, 0x03#8, 0x19#8, 0x2a#8, 0xf2#8, 0x03#8, 0x19#8, 0x2a#8, 0x3f#8, 0x05#8, 0x00#8, 0x71#8, 0x69#8, 0x1a#8, 0x00#8, 0xb9#8, 0xee#8, 0x03#8, 0x17#8, 0xaa#8, 0xea#8, 0x17#8, 0x9f#8, 0x1a#8, 0xf9#8, 0x93#8, 0x43#8, 0xa9#8, 0x08#8, 0x01#8, 0x0a#8, 0x4a#8, 0xfe#8, 0x03#8, 0x1b#8, 0x2a#8, 0xeb#8, 0x4b#8, 0x40#8, 0xb9#8, 0x68#8, 0x42#8, 0x00#8, 0xb9#8, 0xb3#8, 0x1b#8, 0x7c#8, 0xa9#8, 0xaf#8, 0xd3#8, 0x7a#8, 0x29#8, 0xba#8, 0x8f#8, 0x76#8, 0x29#8, 0xf0#8, 0x5f#8, 0x46#8, 0x29#8, 0xfc#8, 0x6f#8, 0x45#8, 0x29#8, 0xa7#8, 0x03#8, 0x5f#8, 0xb8#8, 0xa1#8, 0x83#8, 0x5e#8, 0xf8#8, 0xf8#8, 0x53#8, 0x40#8, 0xb9#8, 0xf1#8, 0x1f#8, 0x40#8, 0xb9#8, 0x86#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_640 : FnMachBlock :=
  { startOff := 16664,
    insts := [
      { inst := .addSubImm .W32 .SUB (.gpr 9#5) (.gpr 9#5) 1#12 false },
      { inst := .logicalShift .W32 .ORR (.gpr 21#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 18#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 9#5) 1#12 false },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 19#5) 0x18#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 14#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .condSelect .W32 .CSINC (.gpr 10#5) (.xzr) (.xzr) .NE },
      { inst := .ldp .W64 false (.gpr 25#5) (.gpr 4#5) (.Offset (.sp) 0x38#64) },
      { inst := .logicalShift .W32 .EOR (.gpr 8#5) (.gpr 8#5) (.gpr 10#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 30#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.sp) 0x48#64) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 19#5) 0x40#64) },
      { inst := .ldp .W64 false (.gpr 19#5) (.gpr 6#5) (.Offset (.gpr 29#5) 0xffffffffffffffc0#64) },
      { inst := .ldp .W32 false (.gpr 15#5) (.gpr 20#5) (.Offset (.gpr 29#5) 0xffffffffffffffd4#64) },
      { inst := .ldp .W32 false (.gpr 26#5) (.gpr 3#5) (.Offset (.gpr 29#5) 0xffffffffffffffb4#64) },
      { inst := .ldp .W32 false (.gpr 16#5) (.gpr 23#5) (.Offset (.sp) 0x30#64) },
      { inst := .ldp .W32 false (.gpr 28#5) (.gpr 27#5) (.Offset (.sp) 0x28#64) },
      { inst := .ldr .W32 .W32 false (.gpr 7#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff0#64) },
      { inst := .ldr .W64 .X64 false (.gpr 1#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffe8#64) },
      { inst := .ldr .W32 .W32 false (.gpr 24#5) (.Offset (.sp) 0x50#64) },
      { inst := .ldr .W32 .W32 false (.gpr 17#5) (.Offset (.sp) 0x1c#64) }
    ],
    term := some { inst := .b 0x218#64 } }

-- Block 640 (%0=x9, %1=x25, %2=x19, %3=x23, %4=x8, %5=x27, %6=slot1, %7=x22)
@[expose] def decompress_ir_640 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [7],  -- %8
      .pure (.const32 0x1#32) [],  -- %9
      .pure .sub32 [1, 0],  -- %10
      .pure (.const32 0x0#32) [],  -- %11
      .pure .trunc64to32 [10],  -- %12
      .pure .or32 [1, 0],  -- %13
      .pure (.const32 0x0#32) [],  -- %14
      .pure .trunc64to32 [13],  -- %15
      .pure .or32 [1, 0],  -- %16
      .pure (.const32 0x1#32) [],  -- %17
      .pure .sub32 [7, 0],  -- %18
      .pure .subFlags32 [8, 1],  -- %19
      .pure (.const64 0x18#64) [],  -- %20
      .pure .add64 [18, 0],  -- %21
      .store .W32 0 11,  -- effect
      .pure (.const64 0x0#64) [],  -- %22
      .pure .or64 [0, 19],  -- %23
      .pure (.const32 0x0#32) [],  -- %24
      .pure (.const32 0x0#32) [],  -- %25
      .pure (.csinc32 .NE) [1, 0, 6],  -- %26
      .pure (.allocaAddr 0 32) [],  -- %27
      .loadPair64 0,  -- %28..%29
      .pure .trunc64to32 [25],  -- %30
      .pure .xor32 [0, 4],  -- %31
      .pure (.const32 0x0#32) [],  -- %32
      .pure .trunc64to32 [27],  -- %33
      .pure .or32 [1, 0],  -- %34
      .pure (.allocaAddr 0 48) [],  -- %35
      .load .W32 false false 0,  -- %36
      .pure (.const64 0x40#64) [],  -- %37
      .pure .add64 [35, 0],  -- %38
      .store .W32 0 7,  -- effect
      .pure (.allocaAddr 0 136) [],  -- %39
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %40
      .pure .add64 [1, 0],  -- %41
      .loadPair64 0,  -- %42..%43
      .pure (.allocaAddr 0 136) [],  -- %44
      .pure (.const64 0xffffffffffffffd4#64) [],  -- %45
      .pure .add64 [1, 0],  -- %46
      .load .X64 false true 0,  -- %47
      .pure .trunc64to32 [0],  -- %48
      .pure (.lsr64Imm 32) [1],  -- %49
      .pure .trunc64to32 [0],  -- %50
      .pure (.allocaAddr 0 136) [],  -- %51
      .pure (.const64 0xffffffffffffffb4#64) [],  -- %52
      .pure .add64 [1, 0],  -- %53
      .load .X64 false true 0,  -- %54
      .pure .trunc64to32 [0],  -- %55
      .pure (.lsr64Imm 32) [1],  -- %56
      .pure .trunc64to32 [0],  -- %57
      .pure (.allocaAddr 0 24) [],  -- %58
      .load .X64 false true 0,  -- %59
      .pure .trunc64to32 [0],  -- %60
      .pure (.lsr64Imm 32) [1],  -- %61
      .pure .trunc64to32 [0],  -- %62
      .pure (.allocaAddr 0 16) [],  -- %63
      .load .X64 false true 0,  -- %64
      .pure .trunc64to32 [0],  -- %65
      .pure (.lsr64Imm 32) [1],  -- %66
      .pure .trunc64to32 [0],  -- %67
      .pure (.allocaAddr 0 136) [],  -- %68
      .pure (.const64 0xfffffffffffffff0#64) [],  -- %69
      .pure .add64 [1, 0],  -- %70
      .load .W32 false false 0,  -- %71
      .pure (.allocaAddr 0 136) [],  -- %72
      .pure (.const64 0xffffffffffffffe8#64) [],  -- %73
      .pure .add64 [1, 0],  -- %74
      .load .X64 false true 0,  -- %75
      .pure (.allocaAddr 0 56) [],  -- %76
      .load .W32 false false 0,  -- %77
      .pure (.allocaAddr 0 4) [],  -- %78
      .load .W32 false false 0,  -- %79
      .pure .zext32to64 [45],  -- %80
      .pure .zext32to64 [30],  -- %81
      .pure .zext32to64 [45],  -- %82
      .pure .zext32to64 [34],  -- %83
      .pure .zext32to64 [67],  -- %84
      .pure .zext32to64 [27],  -- %85
      .pure .zext32to64 [72],  -- %86
      .pure .zext32to64 [21],  -- %87
      .pure .zext32to64 [8],  -- %88
      .pure .zext32to64 [26],  -- %89
      .pure .zext32to64 [18],  -- %90
      .pure .zext32to64 [30],  -- %91
      .pure .zext32to64 [24],  -- %92
      .pure .zext32to64 [15],  -- %93
      .pure .zext32to64 [38]  -- %94
    ],
    term := .jump 659 [88, 87, 51, 14, 13, 12, 11, 52, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 71, 65, 66, 19] }

theorem decompress_blk640_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_640 decompress_blk_640 = true := by
  decide +kernel

theorem decompress_blk640_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 640 decompress_blk_640 == some decompress_ir_640) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_641 : List (BitVec 8) :=
  [0x60#8, 0x00#8, 0x80#8, 0x12#8, 0xf1#8, 0x03#8, 0x08#8, 0x2a#8, 0xeb#8, 0x03#8, 0x07#8, 0x2a#8, 0xe7#8, 0x03#8, 0x0d#8, 0x2a#8, 0x4d#8, 0xfb#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_641 : FnMachBlock :=
  { startOff := 16752,
    insts := [
      { inst := .moveWide .W32 .MOVN (.gpr 0#5) 0x3#16 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 17#5) (.xzr) (.gpr 8#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.xzr) (.gpr 7#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 7#5) (.xzr) (.gpr 13#5) .LSL 0 }
    ],
    term := some { inst := .b 0xffffffffffffed34#64 } }

-- Block 641 (%0=x8, %1=x7, %2=x13, %3=x22, %4=x6, %5=x30, %6=x20, %7=x15, %8=x19, %9=x18, %10=x2, %11=x3, %12=x21, %13=x28, %14=x5, %15=x23, %16=x16, %17=x27, %18=x24, %19=x26, %20=x14, %21=x4, %22=x25, %23=x1)
@[expose] def decompress_ir_641 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0xfffffffc#32) [],  -- %24
      .pure (.const32 0x0#32) [],  -- %25
      .pure .trunc64to32 [25],  -- %26
      .pure .or32 [1, 0],  -- %27
      .pure (.const32 0x0#32) [],  -- %28
      .pure .trunc64to32 [27],  -- %29
      .pure .or32 [1, 0],  -- %30
      .pure (.const32 0x0#32) [],  -- %31
      .pure .trunc64to32 [29],  -- %32
      .pure .or32 [1, 0],  -- %33
      .pure .zext32to64 [3],  -- %34
      .pure .zext32to64 [7],  -- %35
      .pure .zext32to64 [2],  -- %36
      .pure .zext32to64 [12]  -- %37
    ],
    term := .jump 475 [34, 33, 32, 31, 3, 30, 29, 28, 27, 26, 25, 24, 23, 2, 22, 1, 21, 20, 19, 18, 17, 16, 15, 14, 0] }

theorem decompress_blk641_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_641 decompress_blk_641 = true := by
  decide +kernel

theorem decompress_blk641_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 641 decompress_blk_641 == some decompress_ir_641) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_642 : List (BitVec 8) :=
  [0x60#8, 0x00#8, 0x80#8, 0x12#8, 0x49#8, 0xfb#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_642 : FnMachBlock :=
  { startOff := 16772,
    insts := [
      { inst := .moveWide .W32 .MOVN (.gpr 0#5) 0x3#16 0 }
    ],
    term := some { inst := .b 0xffffffffffffed24#64 } }

-- Block 642 (%0=x3, %1=x22, %2=x6, %3=x30, %4=x20, %5=x11, %6=x15, %7=x19, %8=x18, %9=x2, %10=x21, %11=x28, %12=x5, %13=x17, %14=x23, %15=x7, %16=x16, %17=x27, %18=x24, %19=x14, %20=x4, %21=x25, %22=x1)
@[expose] def decompress_ir_642 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0xfffffffc#32) [],  -- %23
      .pure .zext32to64 [0]  -- %24
    ],
    term := .jump 474 [24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 0] }

theorem decompress_blk642_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_642 decompress_blk_642 = true := by
  decide +kernel

theorem decompress_blk642_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 642 decompress_blk_642 == some decompress_ir_642) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_643 : List (BitVec 8) :=
  [0xe3#8, 0x03#8, 0x1f#8, 0x2a#8, 0x60#8, 0x00#8, 0x80#8, 0x12#8, 0x48#8, 0xfb#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_643 : FnMachBlock :=
  { startOff := 16780,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 3#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .moveWide .W32 .MOVN (.gpr 0#5) 0x3#16 0 }
    ],
    term := some { inst := .b 0xffffffffffffed20#64 } }

-- Block 643 (%0=x22, %1=x6, %2=x30, %3=x20, %4=x11, %5=x15, %6=x19, %7=x18, %8=x2, %9=x21, %10=x28, %11=x5, %12=x17, %13=x23, %14=x7, %15=x16, %16=x27, %17=x24, %18=x26, %19=x14, %20=x4, %21=x25, %22=x1)
@[expose] def decompress_ir_643 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %23
      .pure (.const32 0x0#32) [],  -- %24
      .pure .or32 [1, 0],  -- %25
      .pure (.const32 0xfffffffc#32) [],  -- %26
      .pure .zext32to64 [1],  -- %27
      .pure .zext32to64 [1]  -- %28
    ],
    term := .jump 475 [28, 27, 26, 25, 24, 23, 22, 21, 20, 1, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 0] }

theorem decompress_blk643_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_643 decompress_blk_643 = true := by
  decide +kernel

theorem decompress_blk643_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 643 decompress_blk_643 == some decompress_ir_643) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_644 : List (BitVec 8) :=
  [0x60#8, 0x00#8, 0x80#8, 0x12#8, 0xf2#8, 0x03#8, 0x15#8, 0x2a#8, 0xe6#8, 0x03#8, 0x14#8, 0x2a#8, 0x20#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_644 : FnMachBlock :=
  { startOff := 16792,
    insts := [
      { inst := .moveWide .W32 .MOVN (.gpr 0#5) 0x3#16 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 18#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 6#5) (.xzr) (.gpr 20#5) .LSL 0 }
    ],
    term := some { inst := .b 0x80#64 } }

-- Block 644 (%0=x21, %1=x20, %2=x28, %3=x14, %4=x25, %5=x12, %6=x26, %7=x3, %8=x13, %9=x22, %10=x30, %11=x11, %12=x15, %13=x19, %14=x2, %15=x5, %16=x23, %17=x16, %18=x24, %19=x4, %20=x1)
@[expose] def decompress_ir_644 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0xfffffffc#32) [],  -- %21
      .pure (.const32 0x0#32) [],  -- %22
      .pure .trunc64to32 [22],  -- %23
      .pure .or32 [1, 0],  -- %24
      .pure (.const32 0x0#32) [],  -- %25
      .pure .trunc64to32 [24],  -- %26
      .pure .or32 [1, 0],  -- %27
      .pure .zext32to64 [0],  -- %28
      .pure .zext32to64 [4],  -- %29
      .pure .zext32to64 [8]  -- %30
    ],
    term := .jump 650 [28, 27, 26, 25, 24, 23, 22, 21, 2, 20, 19, 18, 17, 1, 16, 30, 15, 14, 13, 12, 11, 10, 0] }

theorem decompress_blk644_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_644 decompress_blk_644 = true := by
  decide +kernel

theorem decompress_blk644_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 644 decompress_blk_644 == some decompress_ir_644) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_645 : List (BitVec 8) :=
  [0xf7#8, 0x37#8, 0x40#8, 0xb9#8, 0xe5#8, 0x03#8, 0x04#8, 0xaa#8, 0xe4#8, 0x23#8, 0x40#8, 0xf9#8, 0xf2#8, 0x03#8, 0x15#8, 0x2a#8, 0x60#8, 0x00#8, 0x80#8, 0x12#8, 0x20#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_645 : FnMachBlock :=
  { startOff := 16808,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 23#5) (.Offset (.sp) 0x34#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 5#5) (.xzr) (.gpr 4#5) .LSL 0 },
      { inst := .ldr .W64 .X64 false (.gpr 4#5) (.Offset (.sp) 0x40#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 18#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVN (.gpr 0#5) 0x3#16 0 }
    ],
    term := some { inst := .b 0x80#64 } }

-- Block 645 (%0=x4, %1=x21, %2=x26, %3=x3, %4=x13, %5=x22, %6=x6, %7=x30, %8=x20, %9=x11, %10=x15, %11=x19, %12=x2, %13=x28, %14=x17, %15=x16, %16=x27, %17=x24, %18=x14, %19=x25, %20=x1)
@[expose] def decompress_ir_645 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 28) [],  -- %21
      .load .W32 false false 0,  -- %22
      .pure (.const64 0x0#64) [],  -- %23
      .pure .or64 [0, 23],  -- %24
      .pure (.allocaAddr 0 40) [],  -- %25
      .load .X64 false true 0,  -- %26
      .pure (.const32 0x0#32) [],  -- %27
      .pure .trunc64to32 [26],  -- %28
      .pure .or32 [1, 0],  -- %29
      .pure (.const32 0xfffffffc#32) [],  -- %30
      .pure .zext32to64 [1],  -- %31
      .pure .zext32to64 [9],  -- %32
      .pure .zext32to64 [2]  -- %33
    ],
    term := .jump 651 [31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 2, 21, 32, 20, 9, 19, 1, 18, 17, 16, 15, 7, 14, 13, 0] }

theorem decompress_blk645_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_645 decompress_blk_645 = true := by
  decide +kernel

theorem decompress_blk645_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 645 decompress_blk_645 == some decompress_ir_645) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_646 : List (BitVec 8) :=
  [0xf2#8, 0x03#8, 0x15#8, 0x2a#8]

@[expose] def decompress_blk_646 : FnMachBlock :=
  { startOff := 16832,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 18#5) (.xzr) (.gpr 21#5) .LSL 0 }
    ],
    term := none }

-- Block 646 (%0=x21, %1=x23, %2=x4, %3=x7, %4=x22, %5=x6, %6=x30, %7=x20, %8=x15, %9=x2, %10=x3, %11=x28, %12=x17, %13=x16, %14=x27, %15=x24, %16=x14, %17=x25, %18=x1)
@[expose] def decompress_ir_646 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %19
      .pure .trunc64to32 [19],  -- %20
      .pure .or32 [1, 0],  -- %21
      .pure .zext32to64 [0]  -- %22
    ],
    term := .jump 647 [21, 20, 19, 18, 17, 16, 15, 14, 0, 13, 12, 22, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk646_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_646 decompress_blk_646 = true := by
  decide +kernel

theorem decompress_blk646_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 646 decompress_blk_646 == some decompress_ir_646) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_647 : List (BitVec 8) :=
  [0xa8#8, 0x03#8, 0x5f#8, 0xb8#8, 0xf3#8, 0x03#8, 0x17#8, 0xaa#8, 0xf7#8, 0x37#8, 0x40#8, 0xb9#8, 0xe5#8, 0x03#8, 0x04#8, 0xaa#8, 0xe4#8, 0x23#8, 0x40#8, 0xf9#8, 0xba#8, 0x43#8, 0x5b#8, 0xb8#8, 0x60#8, 0x00#8, 0x80#8, 0x12#8, 0xeb#8, 0x03#8, 0x07#8, 0x2a#8, 0xe7#8, 0x03#8, 0x08#8, 0x2a#8, 0x33#8, 0xfb#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_647 : FnMachBlock :=
  { startOff := 16836,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff0#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 19#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 23#5) (.Offset (.sp) 0x34#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 5#5) (.xzr) (.gpr 4#5) .LSL 0 },
      { inst := .ldr .W64 .X64 false (.gpr 4#5) (.Offset (.sp) 0x40#64) },
      { inst := .ldr .W32 .W32 false (.gpr 26#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffb4#64) },
      { inst := .moveWide .W32 .MOVN (.gpr 0#5) 0x3#16 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.xzr) (.gpr 7#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 7#5) (.xzr) (.gpr 8#5) .LSL 0 }
    ],
    term := some { inst := .b 0xffffffffffffeccc#64 } }

-- Block 647 (%0=x23, %1=x4, %2=x7, %3=x22, %4=x6, %5=x30, %6=x20, %7=x15, %8=x18, %9=x2, %10=x3, %11=x21, %12=x28, %13=x17, %14=x16, %15=x27, %16=x24, %17=x14, %18=x25, %19=x1)
@[expose] def decompress_ir_647 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 136) [],  -- %20
      .pure (.const64 0xfffffffffffffff0#64) [],  -- %21
      .pure .add64 [1, 0],  -- %22
      .load .W32 false false 0,  -- %23
      .pure (.const64 0x0#64) [],  -- %24
      .pure .or64 [0, 24],  -- %25
      .pure (.allocaAddr 0 28) [],  -- %26
      .load .W32 false false 0,  -- %27
      .pure (.const64 0x0#64) [],  -- %28
      .pure .or64 [0, 27],  -- %29
      .pure (.allocaAddr 0 40) [],  -- %30
      .load .X64 false true 0,  -- %31
      .pure (.allocaAddr 0 136) [],  -- %32
      .pure (.const64 0xffffffffffffffb4#64) [],  -- %33
      .pure .add64 [1, 0],  -- %34
      .load .W32 false false 0,  -- %35
      .pure (.const32 0xfffffffc#32) [],  -- %36
      .pure (.const32 0x0#32) [],  -- %37
      .pure .trunc64to32 [35],  -- %38
      .pure .or32 [1, 0],  -- %39
      .pure (.const32 0x0#32) [],  -- %40
      .pure .or32 [0, 17],  -- %41
      .pure .zext32to64 [2],  -- %42
      .pure .zext32to64 [15],  -- %43
      .pure .zext32to64 [2],  -- %44
      .pure .zext32to64 [9],  -- %45
      .pure .zext32to64 [9]  -- %46
    ],
    term := .jump 475 [43, 42, 41, 40, 4, 39, 21, 38, 37, 36, 35, 34, 17, 33, 3, 2, 32, 31, 30, 1, 29, 15, 28, 27, 0] }

theorem decompress_blk647_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_647 decompress_blk_647 = true := by
  decide +kernel

theorem decompress_blk647_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 647 decompress_blk_647 == some decompress_ir_647) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_648 : List (BitVec 8) :=
  [0xe1#8, 0x03#8, 0x05#8, 0xaa#8, 0xaf#8, 0x43#8, 0x5d#8, 0xb8#8, 0xf7#8, 0x37#8, 0x40#8, 0xb9#8, 0xe5#8, 0x03#8, 0x04#8, 0xaa#8, 0xe4#8, 0x23#8, 0x40#8, 0xf9#8, 0x60#8, 0x00#8, 0x80#8, 0x12#8, 0xeb#8, 0x03#8, 0x07#8, 0x2a#8, 0xe7#8, 0x03#8, 0x1a#8, 0x2a#8, 0xfa#8, 0x03#8, 0x03#8, 0x2a#8, 0xe3#8, 0x03#8, 0x1f#8, 0x2a#8, 0x28#8, 0xfb#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_648 : FnMachBlock :=
  { startOff := 16876,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 5#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 15#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffd4#64) },
      { inst := .ldr .W32 .W32 false (.gpr 23#5) (.Offset (.sp) 0x34#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 5#5) (.xzr) (.gpr 4#5) .LSL 0 },
      { inst := .ldr .W64 .X64 false (.gpr 4#5) (.Offset (.sp) 0x40#64) },
      { inst := .moveWide .W32 .MOVN (.gpr 0#5) 0x3#16 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.xzr) (.gpr 7#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 7#5) (.xzr) (.gpr 26#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 26#5) (.xzr) (.gpr 3#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 3#5) (.xzr) (.xzr) .LSL 0 }
    ],
    term := some { inst := .b 0xffffffffffffeca0#64 } }

-- Block 648 (%0=x5, %1=x4, %2=x7, %3=x26, %4=x3, %5=x22, %6=x6, %7=x30, %8=x20, %9=x19, %10=x18, %11=x2, %12=x21, %13=x28, %14=x17, %15=x16, %16=x27, %17=x24, %18=x14, %19=x25)
@[expose] def decompress_ir_648 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %20
      .pure .or64 [0, 20],  -- %21
      .pure (.allocaAddr 0 136) [],  -- %22
      .pure (.const64 0xffffffffffffffd4#64) [],  -- %23
      .pure .add64 [1, 0],  -- %24
      .load .W32 false false 0,  -- %25
      .pure (.allocaAddr 0 28) [],  -- %26
      .load .W32 false false 0,  -- %27
      .pure (.const64 0x0#64) [],  -- %28
      .pure .or64 [0, 27],  -- %29
      .pure (.allocaAddr 0 40) [],  -- %30
      .load .X64 false true 0,  -- %31
      .pure (.const32 0xfffffffc#32) [],  -- %32
      .pure (.const32 0x0#32) [],  -- %33
      .pure .trunc64to32 [31],  -- %34
      .pure .or32 [1, 0],  -- %35
      .pure (.const32 0x0#32) [],  -- %36
      .pure .trunc64to32 [33],  -- %37
      .pure .or32 [1, 0],  -- %38
      .pure (.const32 0x0#32) [],  -- %39
      .pure .trunc64to32 [35],  -- %40
      .pure .or32 [1, 0],  -- %41
      .pure (.const32 0x0#32) [],  -- %42
      .pure (.const32 0x0#32) [],  -- %43
      .pure .or32 [1, 0],  -- %44
      .pure .zext32to64 [9],  -- %45
      .pure .zext32to64 [20],  -- %46
      .pure .zext32to64 [2],  -- %47
      .pure .zext32to64 [20],  -- %48
      .pure .zext32to64 [10],  -- %49
      .pure .zext32to64 [8],  -- %50
      .pure .zext32to64 [18]  -- %51
    ],
    term := .jump 475 [46, 45, 44, 43, 6, 5, 42, 41, 40, 4, 39, 38, 22, 37, 3, 2, 36, 35, 34, 1, 33, 20, 32, 30, 0] }

theorem decompress_blk648_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_648 decompress_blk_648 = true := by
  decide +kernel

theorem decompress_blk648_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 648 decompress_blk_648 == some decompress_ir_648) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_649 : List (BitVec 8) :=
  [0x60#8, 0x00#8, 0x80#8, 0x12#8, 0xf2#8, 0x03#8, 0x15#8, 0x2a#8, 0xe6#8, 0x03#8, 0x08#8, 0x2a#8]

@[expose] def decompress_blk_649 : FnMachBlock :=
  { startOff := 16920,
    insts := [
      { inst := .moveWide .W32 .MOVN (.gpr 0#5) 0x3#16 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 18#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 6#5) (.xzr) (.gpr 8#5) .LSL 0 }
    ],
    term := none }

-- Block 649 (%0=x21, %1=x8, %2=x28, %3=x14, %4=x25, %5=x12, %6=x26, %7=x3, %8=x13, %9=x22, %10=x30, %11=x11, %12=x15, %13=x19, %14=x2, %15=x5, %16=x23, %17=x16, %18=x24, %19=x4, %20=x1)
@[expose] def decompress_ir_649 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0xfffffffc#32) [],  -- %21
      .pure (.const32 0x0#32) [],  -- %22
      .pure .trunc64to32 [22],  -- %23
      .pure .or32 [1, 0],  -- %24
      .pure (.const32 0x0#32) [],  -- %25
      .pure .trunc64to32 [24],  -- %26
      .pure .or32 [1, 0],  -- %27
      .pure .zext32to64 [0],  -- %28
      .pure .zext32to64 [4],  -- %29
      .pure .zext32to64 [8]  -- %30
    ],
    term := .jump 650 [28, 27, 26, 25, 24, 23, 22, 21, 2, 20, 19, 18, 17, 1, 16, 30, 15, 14, 13, 12, 11, 10, 0] }

theorem decompress_blk649_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_649 decompress_blk_649 = true := by
  decide +kernel

theorem decompress_blk649_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 649 decompress_blk_649 == some decompress_ir_649) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_650 : List (BitVec 8) :=
  [0xf1#8, 0x1f#8, 0x40#8, 0xb9#8, 0xfb#8, 0x2f#8, 0x40#8, 0xb9#8, 0xf4#8, 0x03#8, 0x1c#8, 0x2a#8, 0xfc#8, 0x03#8, 0x0e#8, 0x2a#8, 0xee#8, 0x03#8, 0x19#8, 0xaa#8, 0xf9#8, 0x03#8, 0x0c#8, 0xaa#8]

@[expose] def decompress_blk_650 : FnMachBlock :=
  { startOff := 16932,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 17#5) (.Offset (.sp) 0x1c#64) },
      { inst := .ldr .W32 .W32 false (.gpr 27#5) (.Offset (.sp) 0x2c#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 20#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 28#5) (.xzr) (.gpr 14#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 14#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 25#5) (.xzr) (.gpr 12#5) .LSL 0 }
    ],
    term := none }

-- Block 650 (%0=x28, %1=x14, %2=x25, %3=x12, %4=x26, %5=x3, %6=x13, %7=x22, %8=x6, %9=x30, %10=x11, %11=x15, %12=x19, %13=x18, %14=x2, %15=x21, %16=x5, %17=x23, %18=x16, %19=x24, %20=x4, %21=x1, %22=x0)
@[expose] def decompress_ir_650 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 4) [],  -- %23
      .load .W32 false false 0,  -- %24
      .pure (.allocaAddr 0 20) [],  -- %25
      .load .W32 false false 0,  -- %26
      .pure (.const32 0x0#32) [],  -- %27
      .pure .trunc64to32 [27],  -- %28
      .pure .or32 [1, 0],  -- %29
      .pure (.const32 0x0#32) [],  -- %30
      .pure .trunc64to32 [29],  -- %31
      .pure .or32 [1, 0],  -- %32
      .pure (.const64 0x0#64) [],  -- %33
      .pure .or64 [0, 31],  -- %34
      .pure (.const64 0x0#64) [],  -- %35
      .pure .or64 [0, 32],  -- %36
      .pure .zext32to64 [7],  -- %37
      .pure .zext32to64 [5],  -- %38
      .pure .zext32to64 [14],  -- %39
      .pure .zext32to64 [13]  -- %40
    ],
    term := .jump 651 [36, 35, 34, 33, 32, 31, 3, 30, 29, 28, 27, 26, 25, 2, 24, 1, 23, 22, 0, 21, 6, 20, 4, 19, 18] }

theorem decompress_blk650_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_650 decompress_blk_650 = true := by
  decide +kernel

theorem decompress_blk650_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 650 decompress_blk_650 == some decompress_ir_650) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_651 : List (BitVec 8) :=
  [0xe7#8, 0x03#8, 0x1a#8, 0x2a#8, 0xfa#8, 0x03#8, 0x03#8, 0x2a#8, 0xe3#8, 0x03#8, 0x0d#8, 0x2a#8, 0x1b#8, 0xfb#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_651 : FnMachBlock :=
  { startOff := 16956,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 7#5) (.xzr) (.gpr 26#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 26#5) (.xzr) (.gpr 3#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 3#5) (.xzr) (.gpr 13#5) .LSL 0 }
    ],
    term := some { inst := .b 0xffffffffffffec6c#64 } }

-- Block 651 (%0=x26, %1=x3, %2=x13, %3=x22, %4=x6, %5=x30, %6=x20, %7=x11, %8=x15, %9=x19, %10=x18, %11=x2, %12=x21, %13=x28, %14=x5, %15=x17, %16=x23, %17=x16, %18=x27, %19=x24, %20=x14, %21=x4, %22=x25, %23=x1, %24=x0)
@[expose] def decompress_ir_651 : BasicBlock :=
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
      .pure .zext32to64 [0],  -- %34
      .pure .zext32to64 [7],  -- %35
      .pure .zext32to64 [5]  -- %36
    ],
    term := .jump 475 [33, 32, 31, 30, 29, 28, 27, 26, 25, 2, 24, 23, 22, 21, 20, 1, 19, 18, 17, 0, 16, 15, 14, 13, 12] }

theorem decompress_blk651_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_651 decompress_blk_651 = true := by
  decide +kernel

theorem decompress_blk651_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 651 decompress_blk_651 == some decompress_ir_651) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_652 : List (BitVec 8) :=
  [0xf1#8, 0x1f#8, 0x40#8, 0xb9#8, 0xfb#8, 0x2f#8, 0x40#8, 0xb9#8, 0x06#8, 0x05#8, 0x04#8, 0x11#8, 0x60#8, 0x00#8, 0x80#8, 0x12#8, 0xf2#8, 0x03#8, 0x15#8, 0x2a#8, 0xf4#8, 0x03#8, 0x1c#8, 0x2a#8, 0xfc#8, 0x03#8, 0x0e#8, 0x2a#8, 0xee#8, 0x03#8, 0x19#8, 0xaa#8, 0xf9#8, 0x03#8, 0x0c#8, 0xaa#8, 0xeb#8, 0x03#8, 0x07#8, 0x2a#8, 0xf2#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_652 : FnMachBlock :=
  { startOff := 16972,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 17#5) (.Offset (.sp) 0x1c#64) },
      { inst := .ldr .W32 .W32 false (.gpr 27#5) (.Offset (.sp) 0x2c#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 6#5) (.gpr 8#5) 257#12 false },
      { inst := .moveWide .W32 .MOVN (.gpr 0#5) 0x3#16 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 18#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 20#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 28#5) (.xzr) (.gpr 14#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 14#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 25#5) (.xzr) (.gpr 12#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.xzr) (.gpr 7#5) .LSL 0 }
    ],
    term := some { inst := .b 0xffffffffffffffc8#64 } }

-- Block 652 (%0=x8, %1=x21, %2=x28, %3=x14, %4=x25, %5=x12, %6=x7, %7=x26, %8=x3, %9=x13, %10=x22, %11=x30, %12=x15, %13=x19, %14=x2, %15=x5, %16=x23, %17=x16, %18=x24, %19=x4, %20=x1)
@[expose] def decompress_ir_652 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 4) [],  -- %21
      .load .W32 false false 0,  -- %22
      .pure (.allocaAddr 0 20) [],  -- %23
      .load .W32 false false 0,  -- %24
      .pure .trunc64to32 [24],  -- %25
      .pure (.const32 0x101#32) [],  -- %26
      .pure .add32 [1, 0],  -- %27
      .pure (.const32 0xfffffffc#32) [],  -- %28
      .pure (.const32 0x0#32) [],  -- %29
      .pure .trunc64to32 [28],  -- %30
      .pure .or32 [1, 0],  -- %31
      .pure (.const32 0x0#32) [],  -- %32
      .pure .trunc64to32 [30],  -- %33
      .pure .or32 [1, 0],  -- %34
      .pure (.const32 0x0#32) [],  -- %35
      .pure .trunc64to32 [32],  -- %36
      .pure .or32 [1, 0],  -- %37
      .pure (.const64 0x0#64) [],  -- %38
      .pure .or64 [0, 34],  -- %39
      .pure (.const64 0x0#64) [],  -- %40
      .pure .or64 [0, 35],  -- %41
      .pure (.const32 0x0#32) [],  -- %42
      .pure .trunc64to32 [36],  -- %43
      .pure .or32 [1, 0],  -- %44
      .pure .zext32to64 [17],  -- %45
      .pure .zext32to64 [11],  -- %46
      .pure .zext32to64 [2],  -- %47
      .pure .zext32to64 [16],  -- %48
      .pure .zext32to64 [11],  -- %49
      .pure .zext32to64 [27],  -- %50
      .pure .zext32to64 [26],  -- %51
      .pure .zext32to64 [23]  -- %52
    ],
    term := .jump 651 [45, 44, 43, 42, 7, 41, 6, 5, 40, 39, 4, 38, 51, 3, 37, 2, 36, 35, 1, 34, 13, 33, 11, 32, 0] }

theorem decompress_blk652_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_652 decompress_blk_652 = true := by
  decide +kernel

theorem decompress_blk652_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 652 decompress_blk_652 == some decompress_ir_652) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_653 : List (BitVec 8) :=
  [0x09#8, 0x28#8, 0x46#8, 0xf9#8, 0xe1#8, 0x03#8, 0x13#8, 0xaa#8, 0xe3#8, 0x03#8, 0x1a#8, 0x2a#8, 0xe8#8, 0x03#8, 0x00#8, 0xaa#8, 0xe2#8, 0x03#8, 0x05#8, 0xaa#8, 0xbf#8, 0x04#8, 0x00#8, 0x71#8, 0x6b#8, 0x08#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_653 : FnMachBlock :=
  { startOff := 17016,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 0#5) 0xc50#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 3#5) (.xzr) (.gpr 26#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 8#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 5#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 5#5) 1#12 false }
    ],
    term := some { inst := .bCond .LT 0x10c#64 } }

-- Block 653 (%0=x0, %1=x19, %2=x26, %3=x5, %4=x20, %5=x7, %6=x27, %7=x23, %8=x21, %9=x22, %10=x30)
@[expose] def decompress_ir_653 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0xc50#64) [],  -- %11
      .pure .add64 [11, 0],  -- %12
      .load .X64 false true 0,  -- %13
      .pure (.const64 0x0#64) [],  -- %14
      .pure .or64 [0, 13],  -- %15
      .pure (.const32 0x0#32) [],  -- %16
      .pure .trunc64to32 [14],  -- %17
      .pure .or32 [1, 0],  -- %18
      .pure (.const64 0x0#64) [],  -- %19
      .pure .or64 [0, 19],  -- %20
      .pure (.const64 0x0#64) [],  -- %21
      .pure .or64 [0, 18],  -- %22
      .pure .trunc64to32 [19],  -- %23
      .pure (.const32 0x1#32) [],  -- %24
      .pure .sub32 [1, 0],  -- %25
      .pure .subFlags32 [2, 1],  -- %26
      .pure .zext32to64 [8],  -- %27
      .pure .zext32to64 [9]  -- %28
    ],
    term := .condBr (.flags .LT 2) 661 [8, 15, 23, 1, 22, 21, 6, 20, 13, 19, 18] 654 [6, 15, 24, 8, 23, 0, 22, 21, 20, 13, 19, 18] }

theorem decompress_blk653_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_653 decompress_blk_653 = true := by
  decide +kernel

theorem decompress_blk653_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 653 decompress_blk_653 == some decompress_ir_653) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_654 : List (BitVec 8) :=
  [0xeb#8, 0x03#8, 0x02#8, 0x2a#8, 0xea#8, 0x03#8, 0x1f#8, 0xaa#8, 0xec#8, 0x03#8, 0x09#8, 0xaa#8, 0x6b#8, 0x7d#8, 0x78#8, 0xd3#8]

@[expose] def decompress_blk_654 : FnMachBlock :=
  { startOff := 17044,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.xzr) (.gpr 2#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 10#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 12#5) (.xzr) (.gpr 9#5) .LSL 0 },
      { inst := .bitfield .W64 .UBFM (.gpr 11#5) (.gpr 11#5) 56 31 }
    ],
    term := none }

-- Block 654 (%0=x2, %1=x9, %2=x20, %3=x8, %4=x7, %5=x3, %6=x27, %7=x23, %8=x21, %9=x1, %10=x22, %11=x30)
@[expose] def decompress_ir_654 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %12
      .pure .trunc64to32 [12],  -- %13
      .pure .or32 [1, 0],  -- %14
      .pure (.const64 0x0#64) [],  -- %15
      .pure (.const64 0x0#64) [],  -- %16
      .pure .or64 [1, 0],  -- %17
      .pure (.const64 0x0#64) [],  -- %18
      .pure .or64 [0, 17],  -- %19
      .pure .zext32to64 [5],  -- %20
      .pure (.ubfm64 56 31) [0]  -- %21
    ],
    term := .jump 655 [2, 19, 20, 4, 0, 21, 18, 17, 16, 15, 14, 13, 12, 11, 10] }

theorem decompress_blk654_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_654 decompress_blk_654 = true := by
  decide +kernel

theorem decompress_blk654_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 654 decompress_blk_654 == some decompress_ir_654) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_655 : List (BitVec 8) :=
  [0x8d#8, 0x45#8, 0x40#8, 0x38#8, 0x8e#8, 0x7a#8, 0xad#8, 0xb8#8, 0x2f#8, 0x79#8, 0x6e#8, 0xb8#8, 0xef#8, 0x01#8, 0x0a#8, 0x2a#8, 0x2f#8, 0x79#8, 0x2e#8, 0xb8#8, 0x4a#8, 0x01#8, 0x04#8, 0x91#8, 0x8e#8, 0x7a#8, 0x6d#8, 0xb8#8, 0x7f#8, 0x01#8, 0x0a#8, 0xeb#8, 0xce#8, 0x05#8, 0x00#8, 0x11#8, 0x8e#8, 0x7a#8, 0x2d#8, 0xb8#8, 0xc1#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_655 : FnMachBlock :=
  { startOff := 17060,
    insts := [
      { inst := .ldr .W32 .B8 false (.gpr 13#5) (.PostIndex (.gpr 12#5) 0x4#64) },
      { inst := .ldr .W64 .W32 true (.gpr 14#5) (.RegOffset (.gpr 20#5) (.gpr 13#5) .UXTX 2) },
      { inst := .ldr .W32 .W32 false (.gpr 15#5) (.RegOffset (.gpr 9#5) (.gpr 14#5) .UXTX 2) },
      { inst := .logicalShift .W32 .ORR (.gpr 15#5) (.gpr 15#5) (.gpr 10#5) .LSL 0 },
      { inst := .str .W32 (.gpr 15#5) (.RegOffset (.gpr 9#5) (.gpr 14#5) .UXTX 2) },
      { inst := .addSubImm .W64 .ADD (.gpr 10#5) (.gpr 10#5) 256#12 false },
      { inst := .ldr .W32 .W32 false (.gpr 14#5) (.RegOffset (.gpr 20#5) (.gpr 13#5) .UXTX 2) },
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 11#5) (.gpr 10#5) .LSL 0 },
      { inst := .addSubImm .W32 .ADD (.gpr 14#5) (.gpr 14#5) 1#12 false },
      { inst := .str .W32 (.gpr 14#5) (.RegOffset (.gpr 20#5) (.gpr 13#5) .UXTX 2) }
    ],
    term := some { inst := .bCond .NE 0xffffffffffffffd8#64 } }

-- Block 655 (%0=x12, %1=x20, %2=x9, %3=x10, %4=x11, %5=x2, %6=x8, %7=x7, %8=x3, %9=x27, %10=x23, %11=x21, %12=x1, %13=x22, %14=x30)
@[expose] def decompress_ir_655 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x4#64) [],  -- %15
      .pure .add64 [15, 0],  -- %16
      .load .B8 false false 16,  -- %17
      .pure .zext32to64 [0],  -- %18
      .pure (.shl64Imm 2) [0],  -- %19
      .pure .add64 [18, 0],  -- %20
      .load .W32 true true 0,  -- %21
      .pure (.shl64Imm 2) [0],  -- %22
      .pure .add64 [20, 0],  -- %23
      .load .W32 false false 0,  -- %24
      .pure .trunc64to32 [21],  -- %25
      .pure .or32 [1, 0],  -- %26
      .pure (.shl64Imm 2) [5],  -- %27
      .pure .add64 [25, 0],  -- %28
      .store .W32 0 2,  -- effect
      .pure (.const64 0x100#64) [],  -- %29
      .pure .add64 [26, 0],  -- %30
      .pure .zext32to64 [13],  -- %31
      .pure (.shl64Imm 2) [0],  -- %32
      .pure .add64 [31, 0],  -- %33
      .load .W32 false false 0,  -- %34
      .pure .sub64 [30, 4],  -- %35
      .pure .subFlags64 [31, 5],  -- %36
      .pure (.const32 0x1#32) [],  -- %37
      .pure .add32 [3, 0],  -- %38
      .pure .zext32to64 [21],  -- %39
      .pure (.shl64Imm 2) [0],  -- %40
      .pure .add64 [39, 0],  -- %41
      .store .W32 0 3  -- effect
    ],
    term := .condBr (.flags .NE 5) 655 [25, 40, 39, 11, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27] 656 [36, 35, 39, 34, 33, 32, 31, 30, 29, 28, 27] }

theorem decompress_blk655_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_655 decompress_blk_655 = true := by
  decide +kernel

theorem decompress_blk655_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 655 decompress_blk_655 == some decompress_ir_655) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_656 : List (BitVec 8) :=
  [0xee#8, 0x03#8, 0x02#8, 0x2a#8, 0x33#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_656 : FnMachBlock :=
  { startOff := 17104,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 14#5) (.xzr) (.gpr 2#5) .LSL 0 }
    ],
    term := some { inst := .b 0xcc#64 } }

-- Block 656 (%0=x2, %1=x8, %2=x9, %3=x7, %4=x3, %5=x27, %6=x23, %7=x21, %8=x1, %9=x22, %10=x30)
@[expose] def decompress_ir_656 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %11
      .pure .trunc64to32 [11],  -- %12
      .pure .or32 [1, 0],  -- %13
      .pure .zext32to64 [0]  -- %14
    ],
    term := .jump 662 [13, 12, 11, 10, 9, 8, 14, 7, 6, 0, 5, 4] }

theorem decompress_blk656_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_656 decompress_blk_656 = true := by
  decide +kernel

theorem decompress_blk656_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 656 decompress_blk_656 == some decompress_ir_656) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_657 : List (BitVec 8) :=
  [0x09#8, 0x28#8, 0x40#8, 0xb9#8, 0x0a#8, 0xd4#8, 0x90#8, 0x52#8, 0x2a#8, 0x00#8, 0xa0#8, 0x72#8, 0x29#8, 0x7d#8, 0x0a#8, 0x1b#8, 0xff#8, 0x01#8, 0x09#8, 0x6b#8, 0x42#8, 0x05#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_657 : FnMachBlock :=
  { startOff := 17112,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.Offset (.gpr 0#5) 0x28#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 10#5) 0x86a0#16 0 },
      { inst := .moveWide .W32 .MOVK (.gpr 10#5) 0x1#16 16 },
      { inst := .dataProc3 .W32 .MADD (.gpr 9#5) (.gpr 9#5) (.gpr 10#5) (.xzr) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 15#5) (.gpr 9#5) .LSL 0 }
    ],
    term := some { inst := .bCond .CS 0xa8#64 } }

-- Block 657 (%0=x0, %1=x15, %2=x25, %3=x23, %4=x27, %5=slot1, %6=x22)
@[expose] def decompress_ir_657 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x28#64) [],  -- %7
      .pure .add64 [7, 0],  -- %8
      .load .W32 false false 0,  -- %9
      .pure (.const32 0x86a0#32) [],  -- %10
      .pure (.const32 0xffff#32) [],  -- %11
      .pure .and32 [1, 0],  -- %12
      .pure (.const32 0x10000#32) [],  -- %13
      .pure .or32 [1, 0],  -- %14
      .pure .mul32 [5, 0],  -- %15
      .pure .trunc64to32 [14],  -- %16
      .pure .sub32 [0, 1],  -- %17
      .pure .subFlags32 [1, 2]  -- %18
    ],
    term := .condBr (.flags .CS 0) 660 [] 658 [18, 17, 16, 15, 14, 13, 12] }

theorem decompress_blk657_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_657 decompress_blk_657 = true := by
  decide +kernel

theorem decompress_blk657_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 657 decompress_blk_657 == some decompress_ir_657) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_658 : List (BitVec 8) :=
  [0xe8#8, 0x03#8, 0x00#8, 0xaa#8, 0xf4#8, 0x03#8, 0x0f#8, 0xaa#8, 0xf3#8, 0x03#8, 0x00#8, 0xaa#8, 0x01#8, 0x21#8, 0x11#8, 0x91#8, 0xe0#8, 0x03#8, 0x14#8, 0x2a#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x69#8, 0x3e#8, 0x40#8, 0xb9#8, 0xe8#8, 0x03#8, 0x00#8, 0x2a#8, 0x6a#8, 0x32#8, 0x46#8, 0xf9#8, 0x68#8, 0x42#8, 0x00#8, 0xb9#8, 0x68#8, 0x2e#8, 0x46#8, 0xf9#8, 0xe6#8, 0x03#8, 0x14#8, 0xaa#8, 0x2b#8, 0xfd#8, 0x41#8, 0xd3#8, 0xf5#8, 0x03#8, 0x19#8, 0x2a#8, 0xf2#8, 0x03#8, 0x19#8, 0x2a#8, 0x08#8, 0x79#8, 0x69#8, 0x78#8, 0xee#8, 0x03#8, 0x17#8, 0xaa#8, 0xfe#8, 0x03#8, 0x1b#8, 0x2a#8, 0x4a#8, 0x69#8, 0x6b#8, 0x38#8, 0x2b#8, 0x01#8, 0x1e#8, 0x53#8, 0xa7#8, 0x03#8, 0x5f#8, 0xb8#8, 0xaf#8, 0xd3#8, 0x7a#8, 0x29#8, 0x49#8, 0x25#8, 0xcb#8, 0x1a#8, 0x6a#8, 0x46#8, 0x44#8, 0xb9#8, 0xeb#8, 0x4b#8, 0x40#8, 0xb9#8, 0xba#8, 0x8f#8, 0x76#8, 0x29#8, 0x28#8, 0x0d#8, 0x10#8, 0x33#8, 0x49#8, 0x05#8, 0x00#8, 0x11#8, 0xa1#8, 0x83#8, 0x5e#8, 0xf8#8, 0xf0#8, 0x5f#8, 0x46#8, 0x29#8, 0xf9#8, 0x93#8, 0x43#8, 0xa9#8, 0x68#8, 0x3e#8, 0x00#8, 0xb9#8, 0xfc#8, 0x6f#8, 0x45#8, 0x29#8, 0x69#8, 0x46#8, 0x04#8, 0xb9#8, 0xf8#8, 0x53#8, 0x40#8, 0xb9#8, 0xf1#8, 0x1f#8, 0x40#8, 0xb9#8, 0xb3#8, 0x03#8, 0x5c#8, 0xf8#8]

@[expose] def decompress_blk_658 : FnMachBlock :=
  { startOff := 17136,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 8#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 20#5) (.xzr) (.gpr 15#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 19#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 1#5) (.gpr 8#5) 1096#12 false },
      { inst := .logicalShift .W32 .ORR (.gpr 0#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 2 (.sym "BZ2_indexIntoF" false) 2 1 },
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.Offset (.gpr 19#5) 0x3c#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 8#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .ldr .W64 .X64 false (.gpr 10#5) (.Offset (.gpr 19#5) 0xc60#64) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 19#5) 0x40#64) },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 19#5) 0xc58#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 6#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .bitfield .W64 .UBFM (.gpr 11#5) (.gpr 9#5) 1 63 },
      { inst := .logicalShift .W32 .ORR (.gpr 21#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 18#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .ldr .W32 .H16 false (.gpr 8#5) (.RegOffset (.gpr 8#5) (.gpr 9#5) .UXTX 1) },
      { inst := .logicalShift .W64 .ORR (.gpr 14#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 30#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 10#5) (.RegOffset (.gpr 10#5) (.gpr 11#5) .UXTX 0) },
      { inst := .bitfield .W32 .UBFM (.gpr 11#5) (.gpr 9#5) 30 0 },
      { inst := .ldr .W32 .W32 false (.gpr 7#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff0#64) },
      { inst := .ldp .W32 false (.gpr 15#5) (.gpr 20#5) (.Offset (.gpr 29#5) 0xffffffffffffffd4#64) },
      { inst := .dataProc2 .W32 .LSRV (.gpr 9#5) (.gpr 10#5) (.gpr 11#5) },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 19#5) 0x444#64) },
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.sp) 0x48#64) },
      { inst := .ldp .W32 false (.gpr 26#5) (.gpr 3#5) (.Offset (.gpr 29#5) 0xffffffffffffffb4#64) },
      { inst := .bitfield .W32 .BFM (.gpr 8#5) (.gpr 9#5) 16 3 },
      { inst := .addSubImm .W32 .ADD (.gpr 9#5) (.gpr 10#5) 1#12 false },
      { inst := .ldr .W64 .X64 false (.gpr 1#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffe8#64) },
      { inst := .ldp .W32 false (.gpr 16#5) (.gpr 23#5) (.Offset (.sp) 0x30#64) },
      { inst := .ldp .W64 false (.gpr 25#5) (.gpr 4#5) (.Offset (.sp) 0x38#64) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 19#5) 0x3c#64) },
      { inst := .ldp .W32 false (.gpr 28#5) (.gpr 27#5) (.Offset (.sp) 0x28#64) },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 19#5) 0x444#64) },
      { inst := .ldr .W32 .W32 false (.gpr 24#5) (.Offset (.sp) 0x50#64) },
      { inst := .ldr .W32 .W32 false (.gpr 17#5) (.Offset (.sp) 0x1c#64) },
      { inst := .ldr .W64 .X64 false (.gpr 19#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffc0#64) }
    ],
    term := none }

-- Block 658 (%0=x0, %1=x15, %2=x25, %3=x23, %4=x27, %5=slot1, %6=x22)
@[expose] def decompress_ir_658 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [0, 7],  -- %8
      .pure (.const64 0x0#64) [],  -- %9
      .pure .or64 [0, 8],  -- %10
      .pure (.const64 0x0#64) [],  -- %11
      .pure .or64 [0, 11],  -- %12
      .pure (.const64 0x448#64) [],  -- %13
      .pure .add64 [5, 0],  -- %14
      .pure (.const32 0x0#32) [],  -- %15
      .pure .trunc64to32 [5],  -- %16
      .pure .or32 [1, 0],  -- %17
      .pure .zext32to64 [0],  -- %18
      .call 2 [0, 4] 1,  -- %19
      .pure (.const64 0x3c#64) [],  -- %20
      .pure .add64 [8, 0],  -- %21
      .load .W32 false false 0,  -- %22
      .pure (.const32 0x0#32) [],  -- %23
      .pure .trunc64to32 [4],  -- %24
      .pure .or32 [1, 0],  -- %25
      .pure (.const64 0xc60#64) [],  -- %26
      .pure .add64 [14, 0],  -- %27
      .load .X64 false true 0,  -- %28
      .pure (.const64 0x40#64) [],  -- %29
      .pure .add64 [17, 0],  -- %30
      .store .W32 0 5,  -- effect
      .pure (.const64 0xc58#64) [],  -- %31
      .pure .add64 [19, 0],  -- %32
      .load .X64 false true 0,  -- %33
      .pure (.const64 0x0#64) [],  -- %34
      .pure .or64 [0, 24],  -- %35
      .pure .zext32to64 [13],  -- %36
      .pure (.lsr64Imm 1) [0],  -- %37
      .pure (.const32 0x0#32) [],  -- %38
      .pure .trunc64to32 [36],  -- %39
      .pure .or32 [1, 0],  -- %40
      .pure (.const32 0x0#32) [],  -- %41
      .pure .trunc64to32 [39],  -- %42
      .pure .or32 [1, 0],  -- %43
      .pure .zext32to64 [21],  -- %44
      .pure (.shl64Imm 1) [0],  -- %45
      .pure .add64 [12, 0],  -- %46
      .load .H16 false false 0,  -- %47
      .pure (.const64 0x0#64) [],  -- %48
      .pure .or64 [0, 45],  -- %49
      .pure (.const32 0x0#32) [],  -- %50
      .pure .trunc64to32 [46],  -- %51
      .pure .or32 [1, 0],  -- %52
      .pure .add64 [24, 15],  -- %53
      .load .B8 false false 0,  -- %54
      .pure (.ubfm32 30 0) [32],  -- %55
      .pure (.allocaAddr 0 136) [],  -- %56
      .pure (.const64 0xfffffffffffffff0#64) [],  -- %57
      .pure .add64 [1, 0],  -- %58
      .load .W32 false false 0,  -- %59
      .pure (.allocaAddr 0 136) [],  -- %60
      .pure (.const64 0xffffffffffffffd4#64) [],  -- %61
      .pure .add64 [1, 0],  -- %62
      .load .X64 false true 0,  -- %63
      .pure .trunc64to32 [0],  -- %64
      .pure (.lsr64Imm 32) [1],  -- %65
      .pure .trunc64to32 [0],  -- %66
      .pure .lsr32 [12, 11],  -- %67
      .pure (.const64 0x444#64) [],  -- %68
      .pure .add64 [56, 0],  -- %69
      .load .W32 false false 0,  -- %70
      .pure (.allocaAddr 0 48) [],  -- %71
      .load .W32 false false 0,  -- %72
      .pure (.allocaAddr 0 136) [],  -- %73
      .pure (.const64 0xffffffffffffffb4#64) [],  -- %74
      .pure .add64 [1, 0],  -- %75
      .load .X64 false true 0,  -- %76
      .pure .trunc64to32 [0],  -- %77
      .pure (.lsr64Imm 32) [1],  -- %78
      .pure .trunc64to32 [0],  -- %79
      .pure (.bfm32 16 3) [32, 12],  -- %80
      .pure (.const32 0x1#32) [],  -- %81
      .pure .add32 [11, 0],  -- %82
      .pure (.allocaAddr 0 136) [],  -- %83
      .pure (.const64 0xffffffffffffffe8#64) [],  -- %84
      .pure .add64 [1, 0],  -- %85
      .load .X64 false true 0,  -- %86
      .pure (.allocaAddr 0 24) [],  -- %87
      .load .X64 false true 0,  -- %88
      .pure .trunc64to32 [0],  -- %89
      .pure (.lsr64Imm 32) [1],  -- %90
      .pure .trunc64to32 [0],  -- %91
      .pure (.allocaAddr 0 32) [],  -- %92
      .loadPair64 0,  -- %93..%94
      .pure (.const64 0x3c#64) [],  -- %95
      .pure .add64 [83, 0],  -- %96
      .store .W32 0 16,  -- effect
      .pure (.allocaAddr 0 16) [],  -- %97
      .load .X64 false true 0,  -- %98
      .pure .trunc64to32 [0],  -- %99
      .pure (.lsr64Imm 32) [1],  -- %100
      .pure .trunc64to32 [0],  -- %101
      .pure (.const64 0x444#64) [],  -- %102
      .pure .add64 [90, 0],  -- %103
      .store .W32 0 21,  -- effect
      .pure (.allocaAddr 0 56) [],  -- %104
      .load .W32 false false 0,  -- %105
      .pure (.allocaAddr 0 4) [],  -- %106
      .load .W32 false false 0,  -- %107
      .pure (.allocaAddr 0 136) [],  -- %108
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %109
      .pure .add64 [1, 0],  -- %110
      .load .X64 false true 0,  -- %111
      .pure .zext32to64 [59],  -- %112
      .pure .zext32to64 [46],  -- %113
      .pure .zext32to64 [41],  -- %114
      .pure .zext32to64 [50],  -- %115
      .pure .zext32to64 [72],  -- %116
      .pure .zext32to64 [37],  -- %117
      .pure .zext32to64 [77],  -- %118
      .pure .zext32to64 [19],  -- %119
      .pure .zext32to64 [12],  -- %120
      .pure .zext32to64 [29],  -- %121
      .pure .zext32to64 [62],  -- %122
      .pure .zext32to64 [33],  -- %123
      .pure .zext32to64 [22],  -- %124
      .pure .zext32to64 [19],  -- %125
      .pure .zext32to64 [48]  -- %126
    ],
    term := .jump 659 [121, 120, 91, 14, 13, 12, 11, 15, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 77, 32, 33, 40] }

theorem decompress_blk658_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_658 decompress_blk_658 = true := by
  decide +kernel

theorem decompress_blk658_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 658 decompress_blk_658 == some decompress_ir_658) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_659 : List (BitVec 8) :=
  [0xe5#8, 0x0b#8, 0x40#8, 0xf9#8, 0xe2#8, 0x13#8, 0x40#8, 0xf9#8, 0xe0#8, 0x03#8, 0x1f#8, 0x2a#8, 0xc9#8, 0xfa#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_659 : FnMachBlock :=
  { startOff := 17284,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 5#5) (.Offset (.sp) 0x10#64) },
      { inst := .ldr .W64 .X64 false (.gpr 2#5) (.Offset (.sp) 0x20#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 0#5) (.xzr) (.xzr) .LSL 0 }
    ],
    term := some { inst := .b 0xffffffffffffeb24#64 } }

-- Block 659 (%0=slot1, %1=x22, %2=x6, %3=x30, %4=x20, %5=x11, %6=x15, %7=x19, %8=x18, %9=x3, %10=x21, %11=x28, %12=x17, %13=x23, %14=x7, %15=x16, %16=x27, %17=x24, %18=x26, %19=x14, %20=x4, %21=x25, %22=x1)
@[expose] def decompress_ir_659 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 8) [],  -- %23
      .load .X64 false true 0,  -- %24
      .pure (.const32 0x0#32) [],  -- %25
      .pure (.const32 0x0#32) [],  -- %26
      .pure .or32 [1, 0],  -- %27
      .pure .zext32to64 [0]  -- %28
    ],
    term := .jump 475 [27, 26, 25, 24, 23, 22, 21, 20, 4, 19, 18, 17, 28, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 0] }

theorem decompress_blk659_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_659 decompress_blk_659 = true := by
  decide +kernel

theorem decompress_blk659_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 659 decompress_blk_659 == some decompress_ir_659) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_660 : List (BitVec 8) :=
  [0x20#8, 0x00#8, 0x80#8, 0x52#8, 0xd6#8, 0xfa#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_660 : FnMachBlock :=
  { startOff := 17300,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 0#5) 0x1#16 0 }
    ],
    term := some { inst := .b 0xffffffffffffeb58#64 } }

-- Block 660 (no params)
@[expose] def decompress_ir_660 : BasicBlock :=
  { params := [],
    ops := [
      .pure (.const32 0x1#32) [],  -- %0
      .pure .zext32to64 [0]  -- %1
    ],
    term := .jump 477 [0] }

theorem decompress_blk660_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_660 decompress_blk_660 = true := by
  decide +kernel

theorem decompress_blk660_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 660 decompress_blk_660 == some decompress_ir_660) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_661 : List (BitVec 8) :=
  [0xee#8, 0x03#8, 0x1f#8, 0x2a#8]

@[expose] def decompress_blk_661 : FnMachBlock :=
  { startOff := 17308,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 14#5) (.xzr) (.xzr) .LSL 0 }
    ],
    term := none }

-- Block 661 (%0=x8, %1=x9, %2=x7, %3=x3, %4=x27, %5=x23, %6=x2, %7=x21, %8=x1, %9=x22, %10=x30)
@[expose] def decompress_ir_661 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %11
      .pure (.const32 0x0#32) [],  -- %12
      .pure .or32 [1, 0],  -- %13
      .pure .zext32to64 [0]  -- %14
    ],
    term := .jump 662 [14, 13, 12, 11, 10, 9, 8, 7, 6, 0, 5, 4] }

theorem decompress_blk661_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_661 decompress_blk_661 = true := by
  decide +kernel

theorem decompress_blk661_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 661 decompress_blk_661 == some decompress_ir_661) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_662 : List (BitVec 8) :=
  [0x0a#8, 0x39#8, 0x80#8, 0xb9#8, 0x0c#8, 0x51#8, 0x40#8, 0x39#8, 0x2a#8, 0x79#8, 0x6a#8, 0xb8#8, 0x1f#8, 0x45#8, 0x04#8, 0xb9#8, 0x4a#8, 0xfd#8, 0x48#8, 0xd3#8, 0x0a#8, 0x3d#8, 0x00#8, 0xb9#8, 0xcc#8, 0x02#8, 0x00#8, 0x34#8]

@[expose] def decompress_blk_662 : FnMachBlock :=
  { startOff := 17312,
    insts := [
      { inst := .ldr .W64 .W32 true (.gpr 10#5) (.Offset (.gpr 8#5) 0x38#64) },
      { inst := .ldr .W32 .B8 false (.gpr 12#5) (.Offset (.gpr 8#5) 0x14#64) },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.RegOffset (.gpr 9#5) (.gpr 10#5) .UXTX 2) },
      { inst := .str .W32 (.xzr) (.Offset (.gpr 8#5) 0x444#64) },
      { inst := .bitfield .W64 .UBFM (.gpr 10#5) (.gpr 10#5) 8 63 },
      { inst := .str .W32 (.gpr 10#5) (.Offset (.gpr 8#5) 0x3c#64) }
    ],
    term := some { inst := .cbz .W32 false (.gpr 12#5) 0x58#64 } }

-- Block 662 (%0=x8, %1=x9, %2=x7, %3=x3, %4=x27, %5=x23, %6=x2, %7=x21, %8=x1, %9=x14, %10=x22, %11=x30)
@[expose] def decompress_ir_662 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x38#64) [],  -- %12
      .pure .add64 [12, 0],  -- %13
      .load .W32 true true 0,  -- %14
      .pure (.const64 0x14#64) [],  -- %15
      .pure .add64 [15, 0],  -- %16
      .load .B8 false false 0,  -- %17
      .pure (.shl64Imm 2) [3],  -- %18
      .pure .add64 [17, 0],  -- %19
      .load .W32 false false 0,  -- %20
      .pure (.const64 0x444#64) [],  -- %21
      .pure .add64 [21, 0],  -- %22
      .pure (.const32 0x0#32) [],  -- %23
      .store .W32 1 0,  -- effect
      .pure .zext32to64 [3],  -- %24
      .pure (.lsr64Imm 8) [0],  -- %25
      .pure (.const64 0x3c#64) [],  -- %26
      .pure .add64 [26, 0],  -- %27
      .pure .trunc64to32 [2],  -- %28
      .store .W32 1 0  -- effect
    ],
    term := .condBr (.eqZero32 11) 665 [28, 3, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17] 663 [28, 3, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17] }

theorem decompress_blk662_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_662 decompress_blk_662 = true := by
  decide +kernel

theorem decompress_blk662_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 662 decompress_blk_662 == some decompress_ir_662) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_663 : List (BitVec 8) :=
  [0x0c#8, 0x29#8, 0x40#8, 0xb9#8, 0x0d#8, 0xd4#8, 0x90#8, 0x52#8, 0x20#8, 0x00#8, 0x80#8, 0x52#8, 0x2d#8, 0x00#8, 0xa0#8, 0x72#8, 0x1f#8, 0x0d#8, 0x00#8, 0xf9#8, 0x8c#8, 0x7d#8, 0x0d#8, 0x1b#8, 0x5f#8, 0x01#8, 0x0c#8, 0x6b#8, 0xc2#8, 0x58#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_663 : FnMachBlock :=
  { startOff := 17340,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 12#5) (.Offset (.gpr 8#5) 0x28#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 13#5) 0x86a0#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 0#5) 0x1#16 0 },
      { inst := .moveWide .W32 .MOVK (.gpr 13#5) 0x1#16 16 },
      { inst := .str .X64 (.xzr) (.Offset (.gpr 8#5) 0x18#64) },
      { inst := .dataProc3 .W32 .MADD (.gpr 12#5) (.gpr 12#5) (.gpr 13#5) (.xzr) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 10#5) (.gpr 12#5) .LSL 0 }
    ],
    term := some { inst := .bCond .CS 0xffffffffffffeb18#64 } }

-- Block 663 (%0=x8, %1=x10, %2=x9, %3=x7, %4=x3, %5=x27, %6=x23, %7=x2, %8=x21, %9=x1, %10=x14, %11=x22, %12=x30)
@[expose] def decompress_ir_663 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x28#64) [],  -- %13
      .pure .add64 [13, 0],  -- %14
      .load .W32 false false 0,  -- %15
      .pure (.const32 0x86a0#32) [],  -- %16
      .pure (.const32 0x1#32) [],  -- %17
      .pure (.const32 0xffff#32) [],  -- %18
      .pure .and32 [2, 0],  -- %19
      .pure (.const32 0x10000#32) [],  -- %20
      .pure .or32 [1, 0],  -- %21
      .pure (.const64 0x18#64) [],  -- %22
      .pure .add64 [22, 0],  -- %23
      .pure (.const64 0x0#64) [],  -- %24
      .store .X64 1 0,  -- effect
      .pure .mul32 [9, 3],  -- %25
      .pure .trunc64to32 [24],  -- %26
      .pure .sub32 [0, 1],  -- %27
      .pure .subFlags32 [1, 2],  -- %28
      .pure .zext32to64 [11],  -- %29
      .pure .zext32to64 [12]  -- %30
    ],
    term := .condBr (.flags .CS 2) 477 [1] 664 [28, 29, 30, 0, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18] }

theorem decompress_blk663_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_663 decompress_blk_663 = true := by
  decide +kernel

theorem decompress_blk663_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 663 decompress_blk_663 == some decompress_ir_663) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_664 : List (BitVec 8) :=
  [0x0b#8, 0x00#8, 0x00#8, 0x90#8, 0x29#8, 0x79#8, 0x6a#8, 0xb8#8, 0x00#8, 0x45#8, 0x04#8, 0xb9#8, 0x6b#8, 0x01#8, 0x40#8, 0xb9#8, 0x6a#8, 0x05#8, 0x00#8, 0x51#8, 0x2b#8, 0x7d#8, 0x08#8, 0x53#8, 0x29#8, 0x1d#8, 0x00#8, 0x12#8, 0x5f#8, 0x05#8, 0x00#8, 0x71#8, 0x0a#8, 0x01#8, 0x03#8, 0x29#8, 0xea#8, 0x17#8, 0x9f#8, 0x1a#8, 0x29#8, 0x01#8, 0x0a#8, 0x4a#8, 0x0b#8, 0xa5#8, 0x07#8, 0x29#8, 0x0d#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_664 : FnMachBlock :=
  { startOff := 17372,
    insts := [
      { inst := .adr true (.gpr 11#5) 0x0#64, reloc := .adrpPage 9 (.sym "BZ2_rNums" false) (0) (.gpr 11#5) },
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.RegOffset (.gpr 9#5) (.gpr 10#5) .UXTX 2) },
      { inst := .str .W32 (.gpr 0#5) (.Offset (.gpr 8#5) 0x444#64) },
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.gpr 11#5) 0x0#64), reloc := .ldstLo12 9 (.sym "BZ2_rNums" false) (0) .ldst32Lo12 },
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 11#5) 1#12 false },
      { inst := .bitfield .W32 .UBFM (.gpr 11#5) (.gpr 9#5) 8 31 },
      { inst := .logicalImm .W32 .AND (.gpr 9#5) (.gpr 9#5) 0xff000000ff#64 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 10#5) 1#12 false },
      { inst := .stp .W32 (.gpr 10#5) (.gpr 0#5) (.Offset (.gpr 8#5) 0x18#64) },
      { inst := .condSelect .W32 .CSINC (.gpr 10#5) (.xzr) (.xzr) .NE },
      { inst := .logicalShift .W32 .EOR (.gpr 9#5) (.gpr 9#5) (.gpr 10#5) .LSL 0 },
      { inst := .stp .W32 (.gpr 11#5) (.gpr 9#5) (.Offset (.gpr 8#5) 0x3c#64) }
    ],
    term := some { inst := .b 0x34#64 } }

-- Block 664 (%0=x9, %1=x10, %2=x8, %3=x0, %4=x7, %5=x3, %6=x27, %7=x23, %8=x2, %9=x21, %10=x1, %11=x14, %12=x22, %13=x30)
@[expose] def decompress_ir_664 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.shl64Imm 2) [12],  -- %14
      .pure .add64 [14, 0],  -- %15
      .load .W32 false false 0,  -- %16
      .pure (.const64 0x444#64) [],  -- %17
      .pure .add64 [15, 0],  -- %18
      .pure .trunc64to32 [15],  -- %19
      .store .W32 1 0,  -- effect
      .pure (.symAddr 9 0) [],  -- %20
      .load .W32 false false 0,  -- %21
      .pure (.const32 0x1#32) [],  -- %22
      .pure .sub32 [1, 0],  -- %23
      .pure (.lsr32Imm 8) [7],  -- %24
      .pure (.const32 0xff#32) [],  -- %25
      .pure .and32 [9, 0],  -- %26
      .pure (.const32 0x1#32) [],  -- %27
      .pure .sub32 [4, 0],  -- %28
      .pure .subFlags32 [5, 1],  -- %29
      .pure .zext32to64 [6],  -- %30
      .pure .trunc64to32 [27],  -- %31
      .pure .zext32to64 [0],  -- %32
      .pure (.shl64Imm 32) [0],  -- %33
      .pure .or64 [3, 0],  -- %34
      .pure (.const64 0x18#64) [],  -- %35
      .pure .add64 [33, 0],  -- %36
      .store .X64 0 2,  -- effect
      .pure (.const32 0x0#32) [],  -- %37
      .pure (.const32 0x0#32) [],  -- %38
      .pure (.csinc32 .NE) [1, 0, 9],  -- %39
      .pure .xor32 [13, 0],  -- %40
      .pure .zext32to64 [16],  -- %41
      .pure .zext32to64 [1],  -- %42
      .pure (.shl64Imm 32) [0],  -- %43
      .pure .or64 [2, 0],  -- %44
      .pure (.const64 0x3c#64) [],  -- %45
      .pure .add64 [43, 0],  -- %46
      .store .X64 0 2  -- effect
    ],
    term := .jump 667 [42, 41, 40, 39, 38, 37, 36, 35, 34, 33] }

theorem decompress_blk664_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_664 decompress_blk_664 = true := by
  decide +kernel

theorem decompress_blk664_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 664 decompress_blk_664 == some decompress_ir_664) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_665 : List (BitVec 8) :=
  [0x0b#8, 0x29#8, 0x40#8, 0xb9#8, 0x0c#8, 0xd4#8, 0x90#8, 0x52#8, 0x20#8, 0x00#8, 0x80#8, 0x52#8, 0x2c#8, 0x00#8, 0xa0#8, 0x72#8, 0x6b#8, 0x7d#8, 0x0c#8, 0x1b#8, 0x5f#8, 0x01#8, 0x0b#8, 0x6b#8, 0x42#8, 0x56#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_665 : FnMachBlock :=
  { startOff := 17424,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.gpr 8#5) 0x28#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 12#5) 0x86a0#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 0#5) 0x1#16 0 },
      { inst := .moveWide .W32 .MOVK (.gpr 12#5) 0x1#16 16 },
      { inst := .dataProc3 .W32 .MADD (.gpr 11#5) (.gpr 11#5) (.gpr 12#5) (.xzr) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 10#5) (.gpr 11#5) .LSL 0 }
    ],
    term := some { inst := .bCond .CS 0xffffffffffffeac8#64 } }

-- Block 665 (%0=x8, %1=x10, %2=x9, %3=x7, %4=x3, %5=x27, %6=x23, %7=x2, %8=x21, %9=x1, %10=x14, %11=x22, %12=x30)
@[expose] def decompress_ir_665 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x28#64) [],  -- %13
      .pure .add64 [13, 0],  -- %14
      .load .W32 false false 0,  -- %15
      .pure (.const32 0x86a0#32) [],  -- %16
      .pure (.const32 0x1#32) [],  -- %17
      .pure (.const32 0xffff#32) [],  -- %18
      .pure .and32 [2, 0],  -- %19
      .pure (.const32 0x10000#32) [],  -- %20
      .pure .or32 [1, 0],  -- %21
      .pure .mul32 [6, 0],  -- %22
      .pure .trunc64to32 [21],  -- %23
      .pure .sub32 [0, 1],  -- %24
      .pure .subFlags32 [1, 2],  -- %25
      .pure .zext32to64 [8],  -- %26
      .pure .zext32to64 [9]  -- %27
    ],
    term := .condBr (.flags .CS 2) 477 [1] 666 [25, 26, 27, 0, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15] }

theorem decompress_blk665_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_665 decompress_blk_665 = true := by
  decide +kernel

theorem decompress_blk665_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 665 decompress_blk_665 == some decompress_ir_665) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_666 : List (BitVec 8) :=
  [0x29#8, 0x59#8, 0x6a#8, 0xb8#8, 0x00#8, 0x45#8, 0x04#8, 0xb9#8, 0x2a#8, 0x1d#8, 0x00#8, 0x12#8, 0x29#8, 0x7d#8, 0x08#8, 0x53#8, 0x09#8, 0xa9#8, 0x07#8, 0x29#8]

@[expose] def decompress_blk_666 : FnMachBlock :=
  { startOff := 17452,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.RegOffset (.gpr 9#5) (.gpr 10#5) .UXTW 2) },
      { inst := .str .W32 (.gpr 0#5) (.Offset (.gpr 8#5) 0x444#64) },
      { inst := .logicalImm .W32 .AND (.gpr 10#5) (.gpr 9#5) 0xff000000ff#64 },
      { inst := .bitfield .W32 .UBFM (.gpr 9#5) (.gpr 9#5) 8 31 },
      { inst := .stp .W32 (.gpr 9#5) (.gpr 10#5) (.Offset (.gpr 8#5) 0x3c#64) }
    ],
    term := none }

-- Block 666 (%0=x9, %1=x10, %2=x8, %3=x0, %4=x7, %5=x3, %6=x27, %7=x23, %8=x2, %9=x21, %10=x1, %11=x14, %12=x22, %13=x30)
@[expose] def decompress_ir_666 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [12],  -- %14
      .pure .zext32to64 [0],  -- %15
      .pure (.shl64Imm 2) [0],  -- %16
      .pure .add64 [16, 0],  -- %17
      .load .W32 false false 0,  -- %18
      .pure (.const64 0x444#64) [],  -- %19
      .pure .add64 [17, 0],  -- %20
      .pure .trunc64to32 [17],  -- %21
      .store .W32 1 0,  -- effect
      .pure (.const32 0xff#32) [],  -- %22
      .pure .and32 [4, 0],  -- %23
      .pure (.lsr32Imm 8) [5],  -- %24
      .pure .zext32to64 [0],  -- %25
      .pure .zext32to64 [2],  -- %26
      .pure (.shl64Imm 32) [0],  -- %27
      .pure .or64 [2, 0],  -- %28
      .pure (.const64 0x3c#64) [],  -- %29
      .pure .add64 [27, 0],  -- %30
      .store .X64 0 2  -- effect
    ],
    term := .jump 667 [26, 25, 24, 23, 22, 21, 20, 19, 18, 17] }

theorem decompress_blk666_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_666 decompress_blk_666 = true := by
  decide +kernel

theorem decompress_blk666_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 666 decompress_blk_666 == some decompress_ir_666) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_667 : List (BitVec 8) :=
  [0xea#8, 0x03#8, 0x07#8, 0x2a#8, 0xe7#8, 0x03#8, 0x03#8, 0x2a#8, 0xa9#8, 0x83#8, 0x5e#8, 0xf8#8, 0xaf#8, 0xd3#8, 0x7a#8, 0x29#8, 0xba#8, 0x8f#8, 0x76#8, 0x29#8, 0xf9#8, 0x93#8, 0x43#8, 0xa9#8, 0xf0#8, 0x03#8, 0x1b#8, 0x2a#8, 0xfc#8, 0x6f#8, 0x45#8, 0x29#8, 0xed#8, 0x03#8, 0x17#8, 0xaa#8, 0xf7#8, 0x37#8, 0x40#8, 0xb9#8, 0xf8#8, 0x53#8, 0x40#8, 0xb9#8, 0xf1#8, 0x1f#8, 0x40#8, 0xb9#8, 0xe5#8, 0x03#8, 0x02#8, 0xaa#8, 0xe2#8, 0x13#8, 0x40#8, 0xf9#8, 0xe0#8, 0x03#8, 0x1f#8, 0x2a#8, 0xf2#8, 0x03#8, 0x15#8, 0x2a#8, 0xf3#8, 0x03#8, 0x01#8, 0xaa#8, 0xe1#8, 0x03#8, 0x09#8, 0xaa#8, 0xeb#8, 0x03#8, 0x0a#8, 0x2a#8, 0xe6#8, 0x03#8, 0x0e#8, 0xaa#8, 0xee#8, 0x03#8, 0x0d#8, 0xaa#8, 0x88#8, 0xfa#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_667 : FnMachBlock :=
  { startOff := 17472,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 10#5) (.xzr) (.gpr 7#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 7#5) (.xzr) (.gpr 3#5) .LSL 0 },
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffe8#64) },
      { inst := .ldp .W32 false (.gpr 15#5) (.gpr 20#5) (.Offset (.gpr 29#5) 0xffffffffffffffd4#64) },
      { inst := .ldp .W32 false (.gpr 26#5) (.gpr 3#5) (.Offset (.gpr 29#5) 0xffffffffffffffb4#64) },
      { inst := .ldp .W64 false (.gpr 25#5) (.gpr 4#5) (.Offset (.sp) 0x38#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 16#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .ldp .W32 false (.gpr 28#5) (.gpr 27#5) (.Offset (.sp) 0x28#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 13#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 23#5) (.Offset (.sp) 0x34#64) },
      { inst := .ldr .W32 .W32 false (.gpr 24#5) (.Offset (.sp) 0x50#64) },
      { inst := .ldr .W32 .W32 false (.gpr 17#5) (.Offset (.sp) 0x1c#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 5#5) (.xzr) (.gpr 2#5) .LSL 0 },
      { inst := .ldr .W64 .X64 false (.gpr 2#5) (.Offset (.sp) 0x20#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 0#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 18#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 19#5) (.xzr) (.gpr 1#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 9#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.xzr) (.gpr 10#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 6#5) (.xzr) (.gpr 14#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 14#5) (.xzr) (.gpr 13#5) .LSL 0 }
    ],
    term := some { inst := .b 0xffffffffffffea20#64 } }

-- Block 667 (%0=x7, %1=x3, %2=x27, %3=x23, %4=x2, %5=x21, %6=x1, %7=x14, %8=x22, %9=x30)
@[expose] def decompress_ir_667 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %10
      .pure .trunc64to32 [10],  -- %11
      .pure .or32 [1, 0],  -- %12
      .pure (.const32 0x0#32) [],  -- %13
      .pure .trunc64to32 [12],  -- %14
      .pure .or32 [1, 0],  -- %15
      .pure (.allocaAddr 0 136) [],  -- %16
      .pure (.const64 0xffffffffffffffe8#64) [],  -- %17
      .pure .add64 [1, 0],  -- %18
      .load .X64 false true 0,  -- %19
      .pure (.allocaAddr 0 136) [],  -- %20
      .pure (.const64 0xffffffffffffffd4#64) [],  -- %21
      .pure .add64 [1, 0],  -- %22
      .load .X64 false true 0,  -- %23
      .pure .trunc64to32 [0],  -- %24
      .pure (.lsr64Imm 32) [1],  -- %25
      .pure .trunc64to32 [0],  -- %26
      .pure (.allocaAddr 0 136) [],  -- %27
      .pure (.const64 0xffffffffffffffb4#64) [],  -- %28
      .pure .add64 [1, 0],  -- %29
      .load .X64 false true 0,  -- %30
      .pure .trunc64to32 [0],  -- %31
      .pure (.lsr64Imm 32) [1],  -- %32
      .pure .trunc64to32 [0],  -- %33
      .pure (.allocaAddr 0 32) [],  -- %34
      .loadPair64 0,  -- %35..%36
      .pure (.const32 0x0#32) [],  -- %37
      .pure .trunc64to32 [35],  -- %38
      .pure .or32 [1, 0],  -- %39
      .pure (.allocaAddr 0 16) [],  -- %40
      .load .X64 false true 0,  -- %41
      .pure .trunc64to32 [0],  -- %42
      .pure (.lsr64Imm 32) [1],  -- %43
      .pure .trunc64to32 [0],  -- %44
      .pure (.const64 0x0#64) [],  -- %45
      .pure .or64 [0, 42],  -- %46
      .pure (.allocaAddr 0 28) [],  -- %47
      .load .W32 false false 0,  -- %48
      .pure (.allocaAddr 0 56) [],  -- %49
      .load .W32 false false 0,  -- %50
      .pure (.allocaAddr 0 4) [],  -- %51
      .load .W32 false false 0,  -- %52
      .pure (.const64 0x0#64) [],  -- %53
      .pure .or64 [0, 49],  -- %54
      .pure (.allocaAddr 0 8) [],  -- %55
      .load .X64 false true 0,  -- %56
      .pure (.const32 0x0#32) [],  -- %57
      .pure (.const32 0x0#32) [],  -- %58
      .pure .or32 [1, 0],  -- %59
      .pure (.const32 0x0#32) [],  -- %60
      .pure .trunc64to32 [55],  -- %61
      .pure .or32 [1, 0],  -- %62
      .pure (.const64 0x0#64) [],  -- %63
      .pure .or64 [0, 57],  -- %64
      .pure (.const64 0x0#64) [],  -- %65
      .pure .or64 [0, 46],  -- %66
      .pure (.const32 0x0#32) [],  -- %67
      .pure .or32 [0, 55],  -- %68
      .pure (.const64 0x0#64) [],  -- %69
      .pure .or64 [0, 62],  -- %70
      .pure (.const64 0x0#64) [],  -- %71
      .pure .or64 [0, 25],  -- %72
      .pure .zext32to64 [46],  -- %73
      .pure .zext32to64 [5],  -- %74
      .pure .zext32to64 [50],  -- %75
      .pure .zext32to64 [13],  -- %76
      .pure .zext32to64 [43],  -- %77
      .pure .zext32to64 [35],  -- %78
      .pure .zext32to64 [26],  -- %79
      .pure .zext32to64 [31],  -- %80
      .pure .zext32to64 [65],  -- %81
      .pure .zext32to64 [42],  -- %82
      .pure .zext32to64 [38],  -- %83
      .pure .zext32to64 [33],  -- %84
      .pure .zext32to64 [53],  -- %85
      .pure .zext32to64 [26]  -- %86
    ],
    term := .jump 475 [78, 16, 77, 13, 12, 11, 22, 10, 30, 9, 81, 8, 32, 7, 6, 5, 4, 3, 2, 1, 14, 50, 51, 20, 0] }

theorem decompress_blk667_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_667 decompress_blk_667 = true := by
  decide +kernel

theorem decompress_blk667_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 667 decompress_blk_667 == some decompress_ir_667) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_668 : List (BitVec 8) :=
  [0x08#8, 0x00#8, 0x00#8, 0x90#8, 0xe0#8, 0x07#8, 0x00#8, 0xf9#8, 0xc1#8, 0x00#8, 0x80#8, 0x52#8, 0x03#8, 0x01#8, 0x40#8, 0xf9#8, 0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x00#8, 0x91#8, 0xe0#8, 0x03#8, 0x08#8, 0xaa#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0xe7#8, 0x4b#8, 0x00#8, 0xb9#8, 0xf8#8, 0x03#8, 0x0e#8, 0x2a#8, 0xb3#8, 0x03#8, 0x1c#8, 0xf8#8, 0xf7#8, 0x03#8, 0x05#8, 0xaa#8, 0xf3#8, 0x03#8, 0x1e#8, 0x2a#8, 0xb9#8, 0x03#8, 0x1e#8, 0xf8#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xa8#8, 0x03#8, 0x5c#8, 0xf8#8, 0xb9#8, 0x03#8, 0x5e#8, 0xf8#8, 0xee#8, 0x03#8, 0x18#8, 0x2a#8, 0xe0#8, 0x07#8, 0x40#8, 0xf9#8, 0xe7#8, 0x4b#8, 0x40#8, 0xb9#8, 0xfe#8, 0x03#8, 0x13#8, 0x2a#8, 0xf3#8, 0x03#8, 0x08#8, 0xaa#8, 0xe5#8, 0x03#8, 0x17#8, 0xaa#8, 0x93#8, 0xfe#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_668 : FnMachBlock :=
  { startOff := 17560,
    insts := [
      { inst := .adr true (.gpr 8#5) 0x0#64, reloc := .adrpPage 7 (.sym "stderr" false) (0) (.gpr 8#5) },
      { inst := .str .X64 (.gpr 0#5) (.Offset (.sp) 0x8#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x6#16 0 },
      { inst := .ldr .W64 .X64 false (.gpr 3#5) (.Offset (.gpr 8#5) 0x0#64), reloc := .ldstLo12 7 (.sym "stderr" false) (0) .ldst64Lo12 },
      { inst := .nop, reloc := .adrpAdd 10 (.atom str1_1_off14AtomId 0) 0 (.gpr 8#5) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 8#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .str .W32 (.gpr 7#5) (.Offset (.sp) 0x48#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 24#5) (.xzr) (.gpr 14#5) .LSL 0 },
      { inst := .str .X64 (.gpr 19#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffc0#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 23#5) (.xzr) (.gpr 5#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 19#5) (.xzr) (.gpr 30#5) .LSL 0 },
      { inst := .str .X64 (.gpr 25#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffe0#64) },
      { inst := .bl 0x0#64, reloc := .call26 5 (.sym "fwrite" false) 4 1 },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffc0#64) },
      { inst := .ldr .W64 .X64 false (.gpr 25#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffe0#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 14#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset (.sp) 0x8#64) },
      { inst := .ldr .W32 .W32 false (.gpr 7#5) (.Offset (.sp) 0x48#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 30#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 19#5) (.xzr) (.gpr 8#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 5#5) (.xzr) (.gpr 23#5) .LSL 0 }
    ],
    term := some { inst := .b 0xfffffffffffffa4c#64 } }

-- Block 668 (%0=x0, %1=x7, %2=x14, %3=x19, %4=x5, %5=x30, %6=x25, %7=x28, %8=x26, %9=x21, %10=x27, %11=x20, %12=x22)
@[expose] def decompress_ir_668 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x6#32) [],  -- %13
      .pure (.symAddr 7 0) [],  -- %14
      .load .X64 false true 0,  -- %15
      .pure (.symAddr 10 0) [],  -- %16
      .pure (.const64 0x0#64) [],  -- %17
      .pure .or64 [0, 1],  -- %18
      .pure (.const32 0x1#32) [],  -- %19
      .pure (.allocaAddr 0 48) [],  -- %20
      .pure .trunc64to32 [19],  -- %21
      .store .W32 1 0,  -- effect
      .pure (.const32 0x0#32) [],  -- %22
      .pure .trunc64to32 [20],  -- %23
      .pure .or32 [1, 0],  -- %24
      .pure (.allocaAddr 0 136) [],  -- %25
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %26
      .pure .add64 [1, 0],  -- %27
      .store .X64 0 24,  -- effect
      .pure (.const64 0x0#64) [],  -- %28
      .pure .or64 [0, 24],  -- %29
      .pure (.const32 0x0#32) [],  -- %30
      .pure .trunc64to32 [25],  -- %31
      .pure .or32 [1, 0],  -- %32
      .pure (.allocaAddr 0 136) [],  -- %33
      .pure (.const64 0xffffffffffffffe0#64) [],  -- %34
      .pure .add64 [1, 0],  -- %35
      .store .X64 0 29,  -- effect
      .pure .zext32to64 [22],  -- %36
      .pure .zext32to64 [17],  -- %37
      .call 5 [19, 1, 0, 22] 1,  -- %38
      .pure (.allocaAddr 0 136) [],  -- %39
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %40
      .pure .add64 [1, 0],  -- %41
      .load .X64 false true 0,  -- %42
      .pure (.allocaAddr 0 136) [],  -- %43
      .pure (.const64 0xffffffffffffffe0#64) [],  -- %44
      .pure .add64 [1, 0],  -- %45
      .load .X64 false true 0,  -- %46
      .pure (.const32 0x0#32) [],  -- %47
      .pure .or32 [0, 23],  -- %48
      .pure (.allocaAddr 0 48) [],  -- %49
      .load .W32 false false 0,  -- %50
      .pure (.const32 0x0#32) [],  -- %51
      .pure .or32 [0, 19],  -- %52
      .pure (.const64 0x0#64) [],  -- %53
      .pure .or64 [0, 11],  -- %54
      .pure (.const64 0x0#64) [],  -- %55
      .pure .or64 [0, 26],  -- %56
      .pure .zext32to64 [8],  -- %57
      .pure .zext32to64 [7],  -- %58
      .pure .zext32to64 [6]  -- %59
    ],
    term := .jump 628 [59, 13, 52, 2, 5, 51, 3, 50, 1, 49, 48, 47, 0] }

theorem decompress_blk668_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_668 decompress_blk_668 = true := by
  decide +kernel

theorem decompress_blk668_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 668 decompress_blk_668 == some decompress_ir_668) = true := by
  decide +kernel

@[expose] def decompress_shard7_chunks : List (List (BitVec 8) × List (BitVec 8)) :=
  (List.append (List.append (List.append [([], decompress_blkBytes_595), ([], decompress_blkBytes_596), ([], decompress_blkBytes_597), ([], decompress_blkBytes_598), ([], decompress_blkBytes_599), ([], decompress_blkBytes_600), ([], decompress_blkBytes_601), ([], decompress_blkBytes_602), ([], decompress_blkBytes_603)] [([], decompress_blkBytes_604), ([], decompress_blkBytes_605), ([], decompress_blkBytes_606), ([], decompress_blkBytes_607), ([], decompress_blkBytes_608), ([], decompress_blkBytes_609), ([], decompress_blkBytes_610), ([], decompress_blkBytes_611), ([], decompress_blkBytes_612)]) (List.append [([], decompress_blkBytes_613), ([], decompress_blkBytes_614), ([], decompress_blkBytes_615), ([], decompress_blkBytes_616), ([], decompress_blkBytes_617), ([], decompress_blkBytes_618), ([], decompress_blkBytes_619), ([], decompress_blkBytes_620), ([], decompress_blkBytes_621)] [([], decompress_blkBytes_622), ([], decompress_blkBytes_623), ([], decompress_blkBytes_624), ([], decompress_blkBytes_625), ([], decompress_blkBytes_626), ([], decompress_blkBytes_627), ([], decompress_blkBytes_628), ([], decompress_blkBytes_629), ([], decompress_blkBytes_630), ([], decompress_blkBytes_631)])) (List.append (List.append [([], decompress_blkBytes_632), ([], decompress_blkBytes_633), ([], decompress_blkBytes_634), ([], decompress_blkBytes_635), ([], decompress_blkBytes_636), ([], decompress_blkBytes_637), ([], decompress_blkBytes_638), ([], decompress_blkBytes_639), ([], decompress_blkBytes_640)] [([], decompress_blkBytes_641), ([], decompress_blkBytes_642), ([], decompress_blkBytes_643), ([], decompress_blkBytes_644), ([], decompress_blkBytes_645), ([], decompress_blkBytes_646), ([], decompress_blkBytes_647), ([], decompress_blkBytes_648), ([], decompress_blkBytes_649)]) (List.append [([], decompress_blkBytes_650), ([], decompress_blkBytes_651), ([], decompress_blkBytes_652), ([], decompress_blkBytes_653), ([], decompress_blkBytes_654), ([], decompress_blkBytes_655), ([], decompress_blkBytes_656), ([], decompress_blkBytes_657), ([], decompress_blkBytes_658)] [([], decompress_blkBytes_659), ([], decompress_blkBytes_660), ([], decompress_blkBytes_661), ([], decompress_blkBytes_662), ([], decompress_blkBytes_663), ([], decompress_blkBytes_664), ([], decompress_blkBytes_665), ([], decompress_blkBytes_666), ([], decompress_blkBytes_667), ([], decompress_blkBytes_668)])))

@[expose] def decompress_shard7_blks : List FnMachBlock :=
  (List.append (List.append (List.append [decompress_blk_595, decompress_blk_596, decompress_blk_597, decompress_blk_598, decompress_blk_599, decompress_blk_600, decompress_blk_601, decompress_blk_602, decompress_blk_603] [decompress_blk_604, decompress_blk_605, decompress_blk_606, decompress_blk_607, decompress_blk_608, decompress_blk_609, decompress_blk_610, decompress_blk_611, decompress_blk_612]) (List.append [decompress_blk_613, decompress_blk_614, decompress_blk_615, decompress_blk_616, decompress_blk_617, decompress_blk_618, decompress_blk_619, decompress_blk_620, decompress_blk_621] [decompress_blk_622, decompress_blk_623, decompress_blk_624, decompress_blk_625, decompress_blk_626, decompress_blk_627, decompress_blk_628, decompress_blk_629, decompress_blk_630, decompress_blk_631])) (List.append (List.append [decompress_blk_632, decompress_blk_633, decompress_blk_634, decompress_blk_635, decompress_blk_636, decompress_blk_637, decompress_blk_638, decompress_blk_639, decompress_blk_640] [decompress_blk_641, decompress_blk_642, decompress_blk_643, decompress_blk_644, decompress_blk_645, decompress_blk_646, decompress_blk_647, decompress_blk_648, decompress_blk_649]) (List.append [decompress_blk_650, decompress_blk_651, decompress_blk_652, decompress_blk_653, decompress_blk_654, decompress_blk_655, decompress_blk_656, decompress_blk_657, decompress_blk_658] [decompress_blk_659, decompress_blk_660, decompress_blk_661, decompress_blk_662, decompress_blk_663, decompress_blk_664, decompress_blk_665, decompress_blk_666, decompress_blk_667, decompress_blk_668])))

@[expose] def decompress_shard7_irs : List BasicBlock :=
  (List.append (List.append (List.append [decompress_ir_595, decompress_ir_596, decompress_ir_597, decompress_ir_598, decompress_ir_599, decompress_ir_600, decompress_ir_601, decompress_ir_602, decompress_ir_603] [decompress_ir_604, decompress_ir_605, decompress_ir_606, decompress_ir_607, decompress_ir_608, decompress_ir_609, decompress_ir_610, decompress_ir_611, decompress_ir_612]) (List.append [decompress_ir_613, decompress_ir_614, decompress_ir_615, decompress_ir_616, decompress_ir_617, decompress_ir_618, decompress_ir_619, decompress_ir_620, decompress_ir_621] [decompress_ir_622, decompress_ir_623, decompress_ir_624, decompress_ir_625, decompress_ir_626, decompress_ir_627, decompress_ir_628, decompress_ir_629, decompress_ir_630, decompress_ir_631])) (List.append (List.append [decompress_ir_632, decompress_ir_633, decompress_ir_634, decompress_ir_635, decompress_ir_636, decompress_ir_637, decompress_ir_638, decompress_ir_639, decompress_ir_640] [decompress_ir_641, decompress_ir_642, decompress_ir_643, decompress_ir_644, decompress_ir_645, decompress_ir_646, decompress_ir_647, decompress_ir_648, decompress_ir_649]) (List.append [decompress_ir_650, decompress_ir_651, decompress_ir_652, decompress_ir_653, decompress_ir_654, decompress_ir_655, decompress_ir_656, decompress_ir_657, decompress_ir_658] [decompress_ir_659, decompress_ir_660, decompress_ir_661, decompress_ir_662, decompress_ir_663, decompress_ir_664, decompress_ir_665, decompress_ir_666, decompress_ir_667, decompress_ir_668])))

theorem decompress_shard7_mach :
    ListForall2 (fun (p : List (BitVec 8) × List (BitVec 8)) (b : FnMachBlock) => checkFnMachBlockBytes bZ2_decompressAtom.relocs p.2 b = true)
      decompress_shard7_chunks decompress_shard7_blks :=
  (ListForall2.append (ListForall2.append (ListForall2.append (.cons decompress_blk595_mach (.cons decompress_blk596_mach (.cons decompress_blk597_mach (.cons decompress_blk598_mach (.cons decompress_blk599_mach (.cons decompress_blk600_mach (.cons decompress_blk601_mach (.cons decompress_blk602_mach (.cons decompress_blk603_mach .nil))))))))) (.cons decompress_blk604_mach (.cons decompress_blk605_mach (.cons decompress_blk606_mach (.cons decompress_blk607_mach (.cons decompress_blk608_mach (.cons decompress_blk609_mach (.cons decompress_blk610_mach (.cons decompress_blk611_mach (.cons decompress_blk612_mach .nil)))))))))) (ListForall2.append (.cons decompress_blk613_mach (.cons decompress_blk614_mach (.cons decompress_blk615_mach (.cons decompress_blk616_mach (.cons decompress_blk617_mach (.cons decompress_blk618_mach (.cons decompress_blk619_mach (.cons decompress_blk620_mach (.cons decompress_blk621_mach .nil))))))))) (.cons decompress_blk622_mach (.cons decompress_blk623_mach (.cons decompress_blk624_mach (.cons decompress_blk625_mach (.cons decompress_blk626_mach (.cons decompress_blk627_mach (.cons decompress_blk628_mach (.cons decompress_blk629_mach (.cons decompress_blk630_mach (.cons decompress_blk631_mach .nil)))))))))))) (ListForall2.append (ListForall2.append (.cons decompress_blk632_mach (.cons decompress_blk633_mach (.cons decompress_blk634_mach (.cons decompress_blk635_mach (.cons decompress_blk636_mach (.cons decompress_blk637_mach (.cons decompress_blk638_mach (.cons decompress_blk639_mach (.cons decompress_blk640_mach .nil))))))))) (.cons decompress_blk641_mach (.cons decompress_blk642_mach (.cons decompress_blk643_mach (.cons decompress_blk644_mach (.cons decompress_blk645_mach (.cons decompress_blk646_mach (.cons decompress_blk647_mach (.cons decompress_blk648_mach (.cons decompress_blk649_mach .nil)))))))))) (ListForall2.append (.cons decompress_blk650_mach (.cons decompress_blk651_mach (.cons decompress_blk652_mach (.cons decompress_blk653_mach (.cons decompress_blk654_mach (.cons decompress_blk655_mach (.cons decompress_blk656_mach (.cons decompress_blk657_mach (.cons decompress_blk658_mach .nil))))))))) (.cons decompress_blk659_mach (.cons decompress_blk660_mach (.cons decompress_blk661_mach (.cons decompress_blk662_mach (.cons decompress_blk663_mach (.cons decompress_blk664_mach (.cons decompress_blk665_mach (.cons decompress_blk666_mach (.cons decompress_blk667_mach (.cons decompress_blk668_mach .nil)))))))))))))

theorem decompress_shard7_lift :
    ListForall2 (fun (p : FnMachBlock × Nat) (ir : BasicBlock) => (liftFnBlockFast decompressBlockOffs decompressHints p.2 p.1 .sysv == some ir) = true)
      (decompress_shard7_blks.zipIdx 595) decompress_shard7_irs :=
  (ListForall2.append_zipIdx 632 (ListForall2.append_zipIdx 613 (ListForall2.append_zipIdx 604 (.cons decompress_blk595_lift (.cons decompress_blk596_lift (.cons decompress_blk597_lift (.cons decompress_blk598_lift (.cons decompress_blk599_lift (.cons decompress_blk600_lift (.cons decompress_blk601_lift (.cons decompress_blk602_lift (.cons decompress_blk603_lift .nil))))))))) (.cons decompress_blk604_lift (.cons decompress_blk605_lift (.cons decompress_blk606_lift (.cons decompress_blk607_lift (.cons decompress_blk608_lift (.cons decompress_blk609_lift (.cons decompress_blk610_lift (.cons decompress_blk611_lift (.cons decompress_blk612_lift .nil)))))))))) (ListForall2.append_zipIdx 622 (.cons decompress_blk613_lift (.cons decompress_blk614_lift (.cons decompress_blk615_lift (.cons decompress_blk616_lift (.cons decompress_blk617_lift (.cons decompress_blk618_lift (.cons decompress_blk619_lift (.cons decompress_blk620_lift (.cons decompress_blk621_lift .nil))))))))) (.cons decompress_blk622_lift (.cons decompress_blk623_lift (.cons decompress_blk624_lift (.cons decompress_blk625_lift (.cons decompress_blk626_lift (.cons decompress_blk627_lift (.cons decompress_blk628_lift (.cons decompress_blk629_lift (.cons decompress_blk630_lift (.cons decompress_blk631_lift .nil)))))))))))) (ListForall2.append_zipIdx 650 (ListForall2.append_zipIdx 641 (.cons decompress_blk632_lift (.cons decompress_blk633_lift (.cons decompress_blk634_lift (.cons decompress_blk635_lift (.cons decompress_blk636_lift (.cons decompress_blk637_lift (.cons decompress_blk638_lift (.cons decompress_blk639_lift (.cons decompress_blk640_lift .nil))))))))) (.cons decompress_blk641_lift (.cons decompress_blk642_lift (.cons decompress_blk643_lift (.cons decompress_blk644_lift (.cons decompress_blk645_lift (.cons decompress_blk646_lift (.cons decompress_blk647_lift (.cons decompress_blk648_lift (.cons decompress_blk649_lift .nil)))))))))) (ListForall2.append_zipIdx 659 (.cons decompress_blk650_lift (.cons decompress_blk651_lift (.cons decompress_blk652_lift (.cons decompress_blk653_lift (.cons decompress_blk654_lift (.cons decompress_blk655_lift (.cons decompress_blk656_lift (.cons decompress_blk657_lift (.cons decompress_blk658_lift .nil))))))))) (.cons decompress_blk659_lift (.cons decompress_blk660_lift (.cons decompress_blk661_lift (.cons decompress_blk662_lift (.cons decompress_blk663_lift (.cons decompress_blk664_lift (.cons decompress_blk665_lift (.cons decompress_blk666_lift (.cons decompress_blk667_lift (.cons decompress_blk668_lift .nil)))))))))))))

end Bzip2ProofLib.Decomp.BZ2_decompress
