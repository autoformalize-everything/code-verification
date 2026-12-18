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

@[expose] def decompress_blkBytes_0 : List (BitVec 8) :=
  [0xff#8, 0x03#8, 0x04#8, 0xd1#8, 0x08#8, 0x08#8, 0x40#8, 0xb9#8, 0x89#8, 0x44#8, 0x9f#8, 0x52#8, 0xf6#8, 0x57#8, 0x0e#8, 0xa9#8, 0x16#8, 0x00#8, 0x09#8, 0x8b#8, 0xfd#8, 0x7b#8, 0x0a#8, 0xa9#8, 0xfd#8, 0x83#8, 0x02#8, 0x91#8, 0x1f#8, 0x29#8, 0x00#8, 0x71#8, 0xfc#8, 0x6f#8, 0x0b#8, 0xa9#8, 0xfa#8, 0x67#8, 0x0c#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x0d#8, 0xa9#8, 0xf4#8, 0x4f#8, 0x0f#8, 0xa9#8, 0xe1#8, 0x03#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .addSubImm .W64 .SUB (.sp) (.sp) 256#12 false },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x8#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0xfa24#16 0 },
      { inst := .stp .W64 (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0xe0#64) },
      { inst := .addSubShift .W64 .ADD (.gpr 22#5) (.gpr 0#5) (.gpr 9#5) .LSL 0 },
      { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.Offset (.sp) 0xa0#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 29#5) (.sp) 160#12 false },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 10#12 false },
      { inst := .stp .W64 (.gpr 28#5) (.gpr 27#5) (.Offset (.sp) 0xb0#64) },
      { inst := .stp .W64 (.gpr 26#5) (.gpr 25#5) (.Offset (.sp) 0xc0#64) },
      { inst := .stp .W64 (.gpr 24#5) (.gpr 23#5) (.Offset (.sp) 0xd0#64) },
      { inst := .stp .W64 (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0xf0#64) }
    ],
    term := some { inst := .bCond .NE 0x7c#64 } }

-- Block 0 (%0=x0)
@[expose] def decompress_ir_0 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const64 0x8#64) [],  -- %1
      .pure .add64 [1, 0],  -- %2
      .load .W32 false false 0,  -- %3
      .pure (.const32 0xfa24#32) [],  -- %4
      .pure .zext32to64 [0],  -- %5
      .pure .add64 [5, 0],  -- %6
      .pure (.const32 0xa#32) [],  -- %7
      .pure .sub32 [4, 0],  -- %8
      .pure .subFlags32 [5, 1],  -- %9
      .pure .zext32to64 [6],  -- %10
      .pure .zext32to64 [7]  -- %11
    ],
    term := .condBr (.flags .NE 2) 2 [11, 1, 5] 1 [5, 0, 11] }

theorem decompress_blk0_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_0 decompress_blk_0 = true := by
  decide +kernel

theorem decompress_blk0_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 0 decompress_blk_0 == some decompress_ir_0) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_1 : List (BitVec 8) :=
  [0x00#8, 0xe4#8, 0x00#8, 0x6f#8, 0xe1#8, 0x03#8, 0x1f#8, 0xaa#8, 0xf9#8, 0x03#8, 0x1f#8, 0xaa#8, 0xe4#8, 0x03#8, 0x1f#8, 0xaa#8, 0xee#8, 0x03#8, 0x1f#8, 0x2a#8, 0xfa#8, 0x03#8, 0x1f#8, 0x2a#8, 0xf8#8, 0x03#8, 0x1f#8, 0x2a#8, 0xfb#8, 0x03#8, 0x1f#8, 0x2a#8, 0xf0#8, 0x03#8, 0x1f#8, 0x2a#8, 0xe7#8, 0x03#8, 0x1f#8, 0x2a#8, 0xf7#8, 0x03#8, 0x1f#8, 0x2a#8, 0xf1#8, 0x03#8, 0x1f#8, 0x2a#8, 0xe5#8, 0x03#8, 0x1f#8, 0x2a#8, 0xfc#8, 0x03#8, 0x1f#8, 0x2a#8, 0xf5#8, 0x03#8, 0x1f#8, 0x2a#8, 0xe3#8, 0x03#8, 0x1f#8, 0x2a#8, 0xe2#8, 0x03#8, 0x1f#8, 0x2a#8, 0xf2#8, 0x03#8, 0x1f#8, 0x2a#8, 0xf3#8, 0x03#8, 0x1f#8, 0x2a#8, 0xef#8, 0x03#8, 0x1f#8, 0x2a#8, 0xeb#8, 0x03#8, 0x1f#8, 0x2a#8, 0xf4#8, 0x03#8, 0x1f#8, 0x2a#8, 0xfe#8, 0x03#8, 0x1f#8, 0x2a#8, 0xe6#8, 0x03#8, 0x1f#8, 0x2a#8, 0xbf#8, 0x43#8, 0x1f#8, 0xb8#8, 0xc0#8, 0xc2#8, 0x85#8, 0x3c#8, 0xc0#8, 0x02#8, 0x00#8, 0xad#8, 0xc0#8, 0x02#8, 0x01#8, 0xad#8, 0xc0#8, 0x02#8, 0x02#8, 0xad#8, 0x1b#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_1 : FnMachBlock :=
  { startOff := 52,
    insts := [
      { inst := .simdImmShift true true 0#4 0#3 28#5 0#5 0#5 },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 25#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 4#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 14#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 26#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 24#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 27#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 16#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 7#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 23#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 17#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 5#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 28#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 21#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 3#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 2#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 18#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 19#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 15#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 20#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 30#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 6#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .str .W32 (.xzr) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff4#64) },
      { inst := .strSimd .Q128 0#5 (.UnscaledOffset (.gpr 22#5) 0x5c#64) },
      { inst := .stpSimd .Q128 0#5 0#5 (.Offset (.gpr 22#5) 0x0#64) },
      { inst := .stpSimd .Q128 0#5 0#5 (.Offset (.gpr 22#5) 0x20#64) },
      { inst := .stpSimd .Q128 0#5 0#5 (.Offset (.gpr 22#5) 0x40#64) }
    ],
    term := some { inst := .b 0x6c#64 } }

-- Block 1 (%0=x22, %1=x8, %2=x0)
@[expose] def decompress_ir_1 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const128 0x0#128) [],  -- %3
      .pure (.const64 0x0#64) [],  -- %4
      .pure (.const64 0x0#64) [],  -- %5
      .pure .or64 [1, 0],  -- %6
      .pure (.const64 0x0#64) [],  -- %7
      .pure (.const64 0x0#64) [],  -- %8
      .pure .or64 [1, 0],  -- %9
      .pure (.const64 0x0#64) [],  -- %10
      .pure (.const64 0x0#64) [],  -- %11
      .pure .or64 [1, 0],  -- %12
      .pure (.const32 0x0#32) [],  -- %13
      .pure (.const32 0x0#32) [],  -- %14
      .pure .or32 [1, 0],  -- %15
      .pure (.const32 0x0#32) [],  -- %16
      .pure (.const32 0x0#32) [],  -- %17
      .pure .or32 [1, 0],  -- %18
      .pure (.const32 0x0#32) [],  -- %19
      .pure (.const32 0x0#32) [],  -- %20
      .pure .or32 [1, 0],  -- %21
      .pure (.const32 0x0#32) [],  -- %22
      .pure (.const32 0x0#32) [],  -- %23
      .pure .or32 [1, 0],  -- %24
      .pure (.const32 0x0#32) [],  -- %25
      .pure (.const32 0x0#32) [],  -- %26
      .pure .or32 [1, 0],  -- %27
      .pure (.const32 0x0#32) [],  -- %28
      .pure (.const32 0x0#32) [],  -- %29
      .pure .or32 [1, 0],  -- %30
      .pure (.const32 0x0#32) [],  -- %31
      .pure (.const32 0x0#32) [],  -- %32
      .pure .or32 [1, 0],  -- %33
      .pure (.const32 0x0#32) [],  -- %34
      .pure (.const32 0x0#32) [],  -- %35
      .pure .or32 [1, 0],  -- %36
      .pure (.const32 0x0#32) [],  -- %37
      .pure (.const32 0x0#32) [],  -- %38
      .pure .or32 [1, 0],  -- %39
      .pure (.const32 0x0#32) [],  -- %40
      .pure (.const32 0x0#32) [],  -- %41
      .pure .or32 [1, 0],  -- %42
      .pure (.const32 0x0#32) [],  -- %43
      .pure (.const32 0x0#32) [],  -- %44
      .pure .or32 [1, 0],  -- %45
      .pure (.const32 0x0#32) [],  -- %46
      .pure (.const32 0x0#32) [],  -- %47
      .pure .or32 [1, 0],  -- %48
      .pure (.const32 0x0#32) [],  -- %49
      .pure (.const32 0x0#32) [],  -- %50
      .pure .or32 [1, 0],  -- %51
      .pure (.const32 0x0#32) [],  -- %52
      .pure (.const32 0x0#32) [],  -- %53
      .pure .or32 [1, 0],  -- %54
      .pure (.const32 0x0#32) [],  -- %55
      .pure (.const32 0x0#32) [],  -- %56
      .pure .or32 [1, 0],  -- %57
      .pure (.const32 0x0#32) [],  -- %58
      .pure (.const32 0x0#32) [],  -- %59
      .pure .or32 [1, 0],  -- %60
      .pure (.const32 0x0#32) [],  -- %61
      .pure (.const32 0x0#32) [],  -- %62
      .pure .or32 [1, 0],  -- %63
      .pure (.const32 0x0#32) [],  -- %64
      .pure (.const32 0x0#32) [],  -- %65
      .pure .or32 [1, 0],  -- %66
      .pure (.const32 0x0#32) [],  -- %67
      .pure (.const32 0x0#32) [],  -- %68
      .pure .or32 [1, 0],  -- %69
      .pure (.const32 0x0#32) [],  -- %70
      .pure (.const32 0x0#32) [],  -- %71
      .pure .or32 [1, 0],  -- %72
      .pure (.allocaAddr 0 136) [],  -- %73
      .pure (.const64 0xfffffffffffffff4#64) [],  -- %74
      .pure .add64 [1, 0],  -- %75
      .pure (.const32 0x0#32) [],  -- %76
      .store .W32 1 0,  -- effect
      .pure (.const64 0x5c#64) [],  -- %77
      .pure .add64 [77, 0],  -- %78
      .storeQ 0 75,  -- effect
      .storePairQ 78 75 75,  -- effect
      .pure (.const64 0x20#64) [],  -- %79
      .pure .add64 [79, 0],  -- %80
      .storePairQ 0 77 77,  -- effect
      .pure (.const64 0x40#64) [],  -- %81
      .pure .add64 [81, 0],  -- %82
      .storePairQ 0 79 79,  -- effect
      .pure .zext32to64 [67],  -- %83
      .pure .zext32to64 [23],  -- %84
      .pure .zext32to64 [18],  -- %85
      .pure .zext32to64 [28],  -- %86
      .pure .zext32to64 [14],  -- %87
      .pure .zext32to64 [57],  -- %88
      .pure .zext32to64 [67],  -- %89
      .pure .zext32to64 [50],  -- %90
      .pure .zext32to64 [57],  -- %91
      .pure .zext32to64 [49],  -- %92
      .pure .zext32to64 [29],  -- %93
      .pure .zext32to64 [42],  -- %94
      .pure .zext32to64 [67],  -- %95
      .pure .zext32to64 [41],  -- %96
      .pure .zext32to64 [51],  -- %97
      .pure .zext32to64 [73],  -- %98
      .pure .zext32to64 [62],  -- %99
      .pure .zext32to64 [51],  -- %100
      .pure .zext32to64 [82],  -- %101
      .pure .zext32to64 [32]  -- %102
    ],
    term := .jump 3 [101, 19, 96, 18, 17, 16, 15, 14, 13, 90, 12, 11, 10, 9, 8, 7, 6, 93, 5, 100, 4, 3, 2, 1, 0, 102] }

theorem decompress_blk1_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_1 decompress_blk_1 = true := by
  decide +kernel

theorem decompress_blk1_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 1 decompress_blk_1 == some decompress_ir_1) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_2 : List (BitVec 8) :=
  [0x09#8, 0x3c#8, 0x40#8, 0x91#8, 0x2a#8, 0x75#8, 0x4a#8, 0xb9#8, 0x26#8, 0x25#8, 0x4a#8, 0xb9#8, 0x3e#8, 0x29#8, 0x4a#8, 0xb9#8, 0x34#8, 0x2d#8, 0x4a#8, 0xb9#8, 0x2b#8, 0x31#8, 0x4a#8, 0xb9#8, 0x2f#8, 0x35#8, 0x4a#8, 0xb9#8, 0x33#8, 0x39#8, 0x4a#8, 0xb9#8, 0x32#8, 0x3d#8, 0x4a#8, 0xb9#8, 0x22#8, 0x41#8, 0x4a#8, 0xb9#8, 0x23#8, 0x45#8, 0x4a#8, 0xb9#8, 0x35#8, 0x49#8, 0x4a#8, 0xb9#8, 0x3c#8, 0x4d#8, 0x4a#8, 0xb9#8, 0x25#8, 0x51#8, 0x4a#8, 0xb9#8, 0x31#8, 0x55#8, 0x4a#8, 0xb9#8, 0x37#8, 0x59#8, 0x4a#8, 0xb9#8, 0x27#8, 0x5d#8, 0x4a#8, 0xb9#8, 0x30#8, 0x61#8, 0x4a#8, 0xb9#8, 0x3b#8, 0x65#8, 0x4a#8, 0xb9#8, 0x38#8, 0x69#8, 0x4a#8, 0xb9#8, 0x3a#8, 0x6d#8, 0x4a#8, 0xb9#8, 0x2e#8, 0x71#8, 0x4a#8, 0xb9#8, 0x24#8, 0x3d#8, 0x45#8, 0xf9#8, 0x39#8, 0x41#8, 0x45#8, 0xf9#8, 0x21#8, 0x45#8, 0x45#8, 0xf9#8, 0xaa#8, 0x43#8, 0x1f#8, 0xb8#8]

@[expose] def decompress_blk_2 : FnMachBlock :=
  { startOff := 172,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 9#5) (.gpr 0#5) 15#12 true },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 9#5) 0xa74#64) },
      { inst := .ldr .W32 .W32 false (.gpr 6#5) (.Offset (.gpr 9#5) 0xa24#64) },
      { inst := .ldr .W32 .W32 false (.gpr 30#5) (.Offset (.gpr 9#5) 0xa28#64) },
      { inst := .ldr .W32 .W32 false (.gpr 20#5) (.Offset (.gpr 9#5) 0xa2c#64) },
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.gpr 9#5) 0xa30#64) },
      { inst := .ldr .W32 .W32 false (.gpr 15#5) (.Offset (.gpr 9#5) 0xa34#64) },
      { inst := .ldr .W32 .W32 false (.gpr 19#5) (.Offset (.gpr 9#5) 0xa38#64) },
      { inst := .ldr .W32 .W32 false (.gpr 18#5) (.Offset (.gpr 9#5) 0xa3c#64) },
      { inst := .ldr .W32 .W32 false (.gpr 2#5) (.Offset (.gpr 9#5) 0xa40#64) },
      { inst := .ldr .W32 .W32 false (.gpr 3#5) (.Offset (.gpr 9#5) 0xa44#64) },
      { inst := .ldr .W32 .W32 false (.gpr 21#5) (.Offset (.gpr 9#5) 0xa48#64) },
      { inst := .ldr .W32 .W32 false (.gpr 28#5) (.Offset (.gpr 9#5) 0xa4c#64) },
      { inst := .ldr .W32 .W32 false (.gpr 5#5) (.Offset (.gpr 9#5) 0xa50#64) },
      { inst := .ldr .W32 .W32 false (.gpr 17#5) (.Offset (.gpr 9#5) 0xa54#64) },
      { inst := .ldr .W32 .W32 false (.gpr 23#5) (.Offset (.gpr 9#5) 0xa58#64) },
      { inst := .ldr .W32 .W32 false (.gpr 7#5) (.Offset (.gpr 9#5) 0xa5c#64) },
      { inst := .ldr .W32 .W32 false (.gpr 16#5) (.Offset (.gpr 9#5) 0xa60#64) },
      { inst := .ldr .W32 .W32 false (.gpr 27#5) (.Offset (.gpr 9#5) 0xa64#64) },
      { inst := .ldr .W32 .W32 false (.gpr 24#5) (.Offset (.gpr 9#5) 0xa68#64) },
      { inst := .ldr .W32 .W32 false (.gpr 26#5) (.Offset (.gpr 9#5) 0xa6c#64) },
      { inst := .ldr .W32 .W32 false (.gpr 14#5) (.Offset (.gpr 9#5) 0xa70#64) },
      { inst := .ldr .W64 .X64 false (.gpr 4#5) (.Offset (.gpr 9#5) 0xa78#64) },
      { inst := .ldr .W64 .X64 false (.gpr 25#5) (.Offset (.gpr 9#5) 0xa80#64) },
      { inst := .ldr .W64 .X64 false (.gpr 1#5) (.Offset (.gpr 9#5) 0xa88#64) },
      { inst := .str .W32 (.gpr 10#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff4#64) }
    ],
    term := none }

-- Block 2 (%0=x0, %1=x8, %2=x22)
@[expose] def decompress_ir_2 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0xf000#64) [],  -- %3
      .pure .add64 [3, 0],  -- %4
      .pure (.const64 0xa74#64) [],  -- %5
      .pure .add64 [1, 0],  -- %6
      .load .W32 false false 0,  -- %7
      .pure (.const64 0xa24#64) [],  -- %8
      .pure .add64 [4, 0],  -- %9
      .load .W32 false false 0,  -- %10
      .pure (.const64 0xa28#64) [],  -- %11
      .pure .add64 [7, 0],  -- %12
      .load .W32 false false 0,  -- %13
      .pure (.const64 0xa2c#64) [],  -- %14
      .pure .add64 [10, 0],  -- %15
      .load .W32 false false 0,  -- %16
      .pure (.const64 0xa30#64) [],  -- %17
      .pure .add64 [13, 0],  -- %18
      .load .W32 false false 0,  -- %19
      .pure (.const64 0xa34#64) [],  -- %20
      .pure .add64 [16, 0],  -- %21
      .load .W32 false false 0,  -- %22
      .pure (.const64 0xa38#64) [],  -- %23
      .pure .add64 [19, 0],  -- %24
      .load .W32 false false 0,  -- %25
      .pure (.const64 0xa3c#64) [],  -- %26
      .pure .add64 [22, 0],  -- %27
      .load .W32 false false 0,  -- %28
      .pure (.const64 0xa40#64) [],  -- %29
      .pure .add64 [25, 0],  -- %30
      .load .W32 false false 0,  -- %31
      .pure (.const64 0xa44#64) [],  -- %32
      .pure .add64 [28, 0],  -- %33
      .load .W32 false false 0,  -- %34
      .pure (.const64 0xa48#64) [],  -- %35
      .pure .add64 [31, 0],  -- %36
      .load .W32 false false 0,  -- %37
      .pure (.const64 0xa4c#64) [],  -- %38
      .pure .add64 [34, 0],  -- %39
      .load .W32 false false 0,  -- %40
      .pure (.const64 0xa50#64) [],  -- %41
      .pure .add64 [37, 0],  -- %42
      .load .W32 false false 0,  -- %43
      .pure (.const64 0xa54#64) [],  -- %44
      .pure .add64 [40, 0],  -- %45
      .load .W32 false false 0,  -- %46
      .pure (.const64 0xa58#64) [],  -- %47
      .pure .add64 [43, 0],  -- %48
      .load .W32 false false 0,  -- %49
      .pure (.const64 0xa5c#64) [],  -- %50
      .pure .add64 [46, 0],  -- %51
      .load .W32 false false 0,  -- %52
      .pure (.const64 0xa60#64) [],  -- %53
      .pure .add64 [49, 0],  -- %54
      .load .W32 false false 0,  -- %55
      .pure (.const64 0xa64#64) [],  -- %56
      .pure .add64 [52, 0],  -- %57
      .load .W32 false false 0,  -- %58
      .pure (.const64 0xa68#64) [],  -- %59
      .pure .add64 [55, 0],  -- %60
      .load .W32 false false 0,  -- %61
      .pure (.const64 0xa6c#64) [],  -- %62
      .pure .add64 [58, 0],  -- %63
      .load .W32 false false 0,  -- %64
      .pure (.const64 0xa70#64) [],  -- %65
      .pure .add64 [61, 0],  -- %66
      .load .W32 false false 0,  -- %67
      .pure (.const64 0xa78#64) [],  -- %68
      .pure .add64 [64, 0],  -- %69
      .load .X64 false true 0,  -- %70
      .pure (.const64 0xa80#64) [],  -- %71
      .pure .add64 [67, 0],  -- %72
      .load .X64 false true 0,  -- %73
      .pure (.const64 0xa88#64) [],  -- %74
      .pure .add64 [70, 0],  -- %75
      .load .X64 false true 0,  -- %76
      .pure (.allocaAddr 0 136) [],  -- %77
      .pure (.const64 0xfffffffffffffff4#64) [],  -- %78
      .pure .add64 [1, 0],  -- %79
      .store .W32 0 72,  -- effect
      .pure .zext32to64 [12],  -- %80
      .pure .zext32to64 [58],  -- %81
      .pure .zext32to64 [65],  -- %82
      .pure .zext32to64 [57],  -- %83
      .pure .zext32to64 [73],  -- %84
      .pure .zext32to64 [32],  -- %85
      .pure .zext32to64 [24],  -- %86
      .pure .zext32to64 [43],  -- %87
      .pure .zext32to64 [38],  -- %88
      .pure .zext32to64 [48],  -- %89
      .pure .zext32to64 [70],  -- %90
      .pure .zext32to64 [59],  -- %91
      .pure .zext32to64 [36],  -- %92
      .pure .zext32to64 [64],  -- %93
      .pure .zext32to64 [56],  -- %94
      .pure .zext32to64 [36],  -- %95
      .pure .zext32to64 [49],  -- %96
      .pure .zext32to64 [62],  -- %97
      .pure .zext32to64 [33],  -- %98
      .pure .zext32to64 [85]  -- %99
    ],
    term := .jump 3 [98, 19, 23, 18, 17, 16, 15, 14, 13, 29, 12, 11, 10, 9, 8, 7, 6, 26, 5, 99, 4, 3, 2, 1, 0, 97] }

theorem decompress_blk2_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_2 decompress_blk_2 = true := by
  decide +kernel

theorem decompress_blk2_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 2 decompress_blk_2 == some decompress_ir_2) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_3 : List (BitVec 8) :=
  [0x1f#8, 0x75#8, 0x00#8, 0x71#8, 0xae#8, 0x07#8, 0x3e#8, 0xa9#8, 0xed#8, 0x03#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_3 : FnMachBlock :=
  { startOff := 276,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 29#12 false },
      { inst := .stp .W64 (.gpr 14#5) (.gpr 1#5) (.Offset (.gpr 29#5) 0xffffffffffffffe0#64) }
    ],
    term := some { inst := .bCond .LE 0x7c#64 } }

-- Block 3 (%0=x8, %1=x14, %2=x1, %3=x15, %4=x20, %5=x19, %6=x6, %7=x7, %8=x24, %9=x4, %10=x5, %11=x23, %12=x28, %13=x11, %14=x2, %15=x16, %16=x18, %17=x25, %18=x21, %19=x0, %20=x27, %21=x17, %22=x3, %23=x26, %24=x30, %25=x22)
@[expose] def decompress_ir_3 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [25],  -- %26
      .pure (.const32 0x1d#32) [],  -- %27
      .pure .sub32 [1, 0],  -- %28
      .pure .subFlags32 [2, 1],  -- %29
      .pure (.allocaAddr 0 136) [],  -- %30
      .pure (.const64 0xffffffffffffffe0#64) [],  -- %31
      .pure .add64 [1, 0],  -- %32
      .storePair64 0 31 30  -- effect
    ],
    term := .condBr (.flags .LE 3) 11 [32, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 31, 30] 4 [32, 29, 27, 24, 28, 20, 19, 18, 17, 16, 25, 26, 23, 22, 21, 15, 12, 14, 13, 11, 9, 10, 8, 30, 31, 7] }

theorem decompress_blk3_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_3 decompress_blk_3 = true := by
  decide +kernel

theorem decompress_blk3_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 3 decompress_blk_3 == some decompress_ir_3) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_4 : List (BitVec 8) :=
  [0x1f#8, 0x9d#8, 0x00#8, 0x71#8, 0x6d#8, 0x07#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_4 : FnMachBlock :=
  { startOff := 288,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 39#12 false }
    ],
    term := some { inst := .bCond .LE 0xec#64 } }

-- Block 4 (%0=x8, %1=x15, %2=x19, %3=x24, %4=x20, %5=x28, %6=x11, %7=x2, %8=x16, %9=x18, %10=x7, %11=x6, %12=x4, %13=x5, %14=x23, %15=x25, %16=x27, %17=x21, %18=x0, %19=x17, %20=x26, %21=x3, %22=x30, %23=x1, %24=x14, %25=x22)
@[expose] def decompress_ir_4 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [25],  -- %26
      .pure (.const32 0x27#32) [],  -- %27
      .pure .sub32 [1, 0],  -- %28
      .pure .subFlags32 [2, 1]  -- %29
    ],
    term := .condBr (.flags .LE 0) 18 [29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 11, 14, 13, 12, 10, 9, 8, 7, 4, 5, 6] 5 [29, 27, 18, 26, 17, 28, 25, 16, 15, 14, 24, 23, 22, 21, 13, 20, 12, 19, 11, 10, 8, 9, 6, 5, 7, 4] }

theorem decompress_blk4_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_4 decompress_blk_4 = true := by
  decide +kernel

theorem decompress_blk4_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 4 decompress_blk_4 == some decompress_ir_4) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_5 : List (BitVec 8) :=
  [0x1f#8, 0xb1#8, 0x00#8, 0x71#8, 0xad#8, 0x13#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_5 : FnMachBlock :=
  { startOff := 296,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 44#12 false }
    ],
    term := some { inst := .bCond .LE 0x274#64 } }

-- Block 5 (%0=x8, %1=x19, %2=x6, %3=x24, %4=x4, %5=x15, %6=x20, %7=x5, %8=x23, %9=x25, %10=x28, %11=x11, %12=x2, %13=x16, %14=x27, %15=x18, %16=x21, %17=x7, %18=x0, %19=x17, %20=x3, %21=x26, %22=x1, %23=x14, %24=x30, %25=x22)
@[expose] def decompress_ir_5 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [25],  -- %26
      .pure (.const32 0x2c#32) [],  -- %27
      .pure .sub32 [1, 0],  -- %28
      .pure .subFlags32 [2, 1]  -- %29
    ],
    term := .condBr (.flags .LE 0) 35 [29, 11, 15, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 14, 13, 10, 12, 7, 6, 9, 8, 5, 4] 6 [29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 5, 4, 6, 7] }

theorem decompress_blk5_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_5 decompress_blk_5 = true := by
  decide +kernel

theorem decompress_blk5_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 5 decompress_blk_5 == some decompress_ir_5) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_6 : List (BitVec 8) :=
  [0x1f#8, 0xbd#8, 0x00#8, 0x71#8, 0xec#8, 0x1d#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_6 : FnMachBlock :=
  { startOff := 304,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 47#12 false }
    ],
    term := some { inst := .bCond .GT 0x3bc#64 } }

-- Block 6 (%0=x8, %1=x19, %2=x6, %3=x24, %4=x4, %5=x15, %6=x20, %7=x5, %8=x23, %9=x25, %10=x28, %11=x11, %12=x2, %13=x16, %14=x27, %15=x18, %16=x21, %17=x7, %18=x0, %19=x17, %20=x3, %21=x26, %22=x30, %23=x22, %24=x14, %25=x1)
@[expose] def decompress_ir_6 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [25],  -- %26
      .pure (.const32 0x2f#32) [],  -- %27
      .pure .sub32 [1, 0],  -- %28
      .pure .subFlags32 [2, 1]  -- %29
    ],
    term := .condBr (.flags .GT 0) 50 [28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 29, 12, 11, 10, 8, 9, 7, 6] 7 [29, 11, 9, 8, 12, 18, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 17, 16, 15, 14, 13, 10, 7, 6, 5, 4] }

theorem decompress_blk6_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_6 decompress_blk_6 = true := by
  decide +kernel

theorem decompress_blk6_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 6 decompress_blk_6 == some decompress_ir_6) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_7 : List (BitVec 8) :=
  [0x1f#8, 0xb5#8, 0x00#8, 0x71#8, 0xa0#8, 0x44#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_7 : FnMachBlock :=
  { startOff := 312,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 45#12 false }
    ],
    term := some { inst := .bCond .EQ 0x894#64 } }

-- Block 7 (%0=x8, %1=x0, %2=x3, %3=x26, %4=x7, %5=x11, %6=x19, %7=x6, %8=x24, %9=x4, %10=x15, %11=x20, %12=x5, %13=x23, %14=x25, %15=x28, %16=x2, %17=x16, %18=x27, %19=x18, %20=x21, %21=x17, %22=x30, %23=x22, %24=x14, %25=x1)
@[expose] def decompress_ir_7 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [25],  -- %26
      .pure (.const32 0x2d#32) [],  -- %27
      .pure .sub32 [1, 0],  -- %28
      .pure .subFlags32 [2, 1]  -- %29
    ],
    term := .condBr (.flags .EQ 0) 97 [28, 27, 26, 25, 24, 6, 22, 7, 18, 19, 23, 10, 13, 9, 14, 17, 8, 16, 12, 11, 21, 5, 20, 15, 4] 8 [29, 28, 27, 26, 25, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 24, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk7_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_7 decompress_blk_7 = true := by
  decide +kernel

theorem decompress_blk7_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 7 decompress_blk_7 == some decompress_ir_7) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_8 : List (BitVec 8) :=
  [0x1f#8, 0xb9#8, 0x00#8, 0x71#8, 0x40#8, 0x41#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_8 : FnMachBlock :=
  { startOff := 320,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 46#12 false }
    ],
    term := some { inst := .bCond .EQ 0x828#64 } }

-- Block 8 (%0=x8, %1=x0, %2=x3, %3=x26, %4=x7, %5=x19, %6=x6, %7=x24, %8=x4, %9=x15, %10=x20, %11=x5, %12=x23, %13=x25, %14=x28, %15=x11, %16=x2, %17=x16, %18=x27, %19=x18, %20=x21, %21=x17, %22=x30, %23=x22, %24=x14, %25=x1)
@[expose] def decompress_ir_8 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [25],  -- %26
      .pure (.const32 0x2e#32) [],  -- %27
      .pure .sub32 [1, 0],  -- %28
      .pure .subFlags32 [2, 1]  -- %29
    ],
    term := .condBr (.flags .EQ 0) 92 [28, 27, 26, 25, 14, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 13, 12, 11, 10, 9, 8, 6, 7, 5, 4] 9 [24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 29, 25, 26, 27, 7, 28, 6] }

theorem decompress_blk8_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_8 decompress_blk_8 = true := by
  decide +kernel

theorem decompress_blk8_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 8 decompress_blk_8 == some decompress_ir_8) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_9 : List (BitVec 8) :=
  [0xb3#8, 0x1b#8, 0x3c#8, 0xa9#8, 0xe1#8, 0x03#8, 0x18#8, 0x2a#8, 0xe6#8, 0x03#8, 0x04#8, 0xaa#8, 0xaf#8, 0xd3#8, 0x3a#8, 0x29#8, 0xe4#8, 0x03#8, 0x05#8, 0xaa#8, 0xe5#8, 0x03#8, 0x17#8, 0x2a#8, 0xf7#8, 0x03#8, 0x19#8, 0xaa#8, 0xee#8, 0x03#8, 0x1c#8, 0x2a#8, 0xf4#8, 0x03#8, 0x0b#8, 0x2a#8, 0xfc#8, 0x03#8, 0x02#8, 0xaa#8, 0xf3#8, 0x03#8, 0x10#8, 0x2a#8, 0xf9#8, 0x03#8, 0x1b#8, 0x2a#8, 0xef#8, 0x03#8, 0x12#8, 0x2a#8, 0xf8#8, 0x03#8, 0x15#8, 0x2a#8, 0xfb#8, 0x03#8, 0x11#8, 0x2a#8, 0x1f#8, 0xbd#8, 0x00#8, 0x71#8, 0xa7#8, 0x03#8, 0x1f#8, 0xb8#8, 0xc1#8, 0x4b#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_9 : FnMachBlock :=
  { startOff := 328,
    insts := [
      { inst := .stp .W64 (.gpr 19#5) (.gpr 6#5) (.Offset (.gpr 29#5) 0xffffffffffffffc0#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 1#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 6#5) (.xzr) (.gpr 4#5) .LSL 0 },
      { inst := .stp .W32 (.gpr 15#5) (.gpr 20#5) (.Offset (.gpr 29#5) 0xffffffffffffffd4#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 4#5) (.xzr) (.gpr 5#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 5#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 23#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 14#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 20#5) (.xzr) (.gpr 11#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 28#5) (.xzr) (.gpr 2#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 19#5) (.xzr) (.gpr 16#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 25#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 15#5) (.xzr) (.gpr 18#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 24#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 27#5) (.xzr) (.gpr 17#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 47#12 false },
      { inst := .str .W32 (.gpr 7#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff0#64) }
    ],
    term := some { inst := .bCond .NE 0x978#64 } }

-- Block 9 (%0=x19, %1=x6, %2=x24, %3=x4, %4=x15, %5=x20, %6=x5, %7=x23, %8=x25, %9=x28, %10=x11, %11=x2, %12=x16, %13=x27, %14=x18, %15=x21, %16=x17, %17=x8, %18=x7, %19=x26, %20=x3, %21=x30, %22=x0, %23=x22)
@[expose] def decompress_ir_9 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 136) [],  -- %24
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %25
      .pure .add64 [1, 0],  -- %26
      .storePair64 0 26 25,  -- effect
      .pure (.const32 0x0#32) [],  -- %27
      .pure .trunc64to32 [25],  -- %28
      .pure .or32 [1, 0],  -- %29
      .pure (.const64 0x0#64) [],  -- %30
      .pure .or64 [0, 27],  -- %31
      .pure .trunc64to32 [27],  -- %32
      .pure .zext32to64 [0],  -- %33
      .pure .trunc64to32 [28],  -- %34
      .pure .zext32to64 [0],  -- %35
      .pure (.shl64Imm 32) [0],  -- %36
      .pure .or64 [3, 0],  -- %37
      .pure (.allocaAddr 0 136) [],  -- %38
      .pure (.const64 0xffffffffffffffd4#64) [],  -- %39
      .pure .add64 [1, 0],  -- %40
      .store .X64 0 3,  -- effect
      .pure (.const64 0x0#64) [],  -- %41
      .pure .or64 [0, 35],  -- %42
      .pure (.const32 0x0#32) [],  -- %43
      .pure .trunc64to32 [36],  -- %44
      .pure .or32 [1, 0],  -- %45
      .pure (.const64 0x0#64) [],  -- %46
      .pure .or64 [0, 38],  -- %47
      .pure (.const32 0x0#32) [],  -- %48
      .pure .trunc64to32 [39],  -- %49
      .pure .or32 [1, 0],  -- %50
      .pure (.const32 0x0#32) [],  -- %51
      .pure .trunc64to32 [41],  -- %52
      .pure .or32 [1, 0],  -- %53
      .pure (.const64 0x0#64) [],  -- %54
      .pure .or64 [0, 43],  -- %55
      .pure (.const32 0x0#32) [],  -- %56
      .pure .trunc64to32 [44],  -- %57
      .pure .or32 [1, 0],  -- %58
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
      .pure .trunc64to32 [53],  -- %71
      .pure (.const32 0x2f#32) [],  -- %72
      .pure .sub32 [1, 0],  -- %73
      .pure .subFlags32 [2, 1],  -- %74
      .pure (.allocaAddr 0 136) [],  -- %75
      .pure (.const64 0xfffffffffffffff0#64) [],  -- %76
      .pure .add64 [1, 0],  -- %77
      .pure .trunc64to32 [59],  -- %78
      .store .W32 1 0,  -- effect
      .pure .zext32to64 [17],  -- %79
      .pure .zext32to64 [21],  -- %80
      .pure .zext32to64 [35],  -- %81
      .pure .zext32to64 [14],  -- %82
      .pure .zext32to64 [12],  -- %83
      .pure .zext32to64 [19],  -- %84
      .pure .zext32to64 [55],  -- %85
      .pure .zext32to64 [35],  -- %86
      .pure .zext32to64 [33],  -- %87
      .pure .zext32to64 [17],  -- %88
      .pure .zext32to64 [21],  -- %89
      .pure .zext32to64 [28],  -- %90
      .pure .zext32to64 [26],  -- %91
      .pure .zext32to64 [38],  -- %92
      .pure .zext32to64 [42],  -- %93
      .pure .zext32to64 [35],  -- %94
      .pure .zext32to64 [49],  -- %95
      .pure .zext32to64 [66]  -- %96
    ],
    term := .condBr (.flags .NE 22) 123 [77, 76, 17, 16, 65, 15, 14, 13, 41, 12, 75, 11, 49, 10, 9, 54, 73] 10 [74, 8, 7, 6, 5, 41, 4, 3, 2, 49, 1, 54, 65, 0, 73, 75, 76, 77] }

theorem decompress_blk9_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_9 decompress_blk_9 = true := by
  decide +kernel

theorem decompress_blk9_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 9 decompress_blk_9 == some decompress_ir_9) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_10 : List (BitVec 8) :=
  [0x08#8, 0x24#8, 0x40#8, 0xb9#8, 0xc4#8, 0x04#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_10 : FnMachBlock :=
  { startOff := 400,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) }
    ],
    term := some { inst := .b 0x1310#64 } }

-- Block 10 (%0=x0, %1=x27, %2=x24, %3=x25, %4=x15, %5=x28, %6=x20, %7=x14, %8=x19, %9=x23, %10=x5, %11=x4, %12=x6, %13=x1, %14=x22, %15=x30, %16=x3, %17=x26)
@[expose] def decompress_ir_10 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x24#64) [],  -- %18
      .pure .add64 [18, 0],  -- %19
      .load .W32 false false 0,  -- %20
      .pure .zext32to64 [0]  -- %21
    ],
    term := .jump 210 [0, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk10_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_10 decompress_blk_10 = true := by
  decide +kernel

theorem decompress_blk10_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 10 decompress_blk_10 == some decompress_ir_10) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_11 : List (BitVec 8) :=
  [0x1f#8, 0x4d#8, 0x00#8, 0x71#8, 0xaf#8, 0xd3#8, 0x3a#8, 0x29#8, 0xb3#8, 0x1b#8, 0x3c#8, 0xa9#8, 0xa7#8, 0x03#8, 0x1f#8, 0xb8#8, 0x0c#8, 0x07#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_11 : FnMachBlock :=
  { startOff := 408,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 19#12 false },
      { inst := .stp .W32 (.gpr 15#5) (.gpr 20#5) (.Offset (.gpr 29#5) 0xffffffffffffffd4#64) },
      { inst := .stp .W64 (.gpr 19#5) (.gpr 6#5) (.Offset (.gpr 29#5) 0xffffffffffffffc0#64) },
      { inst := .str .W32 (.gpr 7#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff0#64) }
    ],
    term := some { inst := .bCond .GT 0xe0#64 } }

-- Block 11 (%0=x8, %1=x15, %2=x20, %3=x19, %4=x6, %5=x7, %6=x24, %7=x4, %8=x5, %9=x23, %10=x28, %11=x11, %12=x2, %13=x16, %14=x18, %15=x25, %16=x21, %17=x0, %18=x27, %19=x17, %20=x3, %21=x26, %22=x30, %23=x22, %24=x14, %25=x1)
@[expose] def decompress_ir_11 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [25],  -- %26
      .pure (.const32 0x13#32) [],  -- %27
      .pure .sub32 [1, 0],  -- %28
      .pure .subFlags32 [2, 1],  -- %29
      .pure .trunc64to32 [28],  -- %30
      .pure .zext32to64 [0],  -- %31
      .pure .trunc64to32 [29],  -- %32
      .pure .zext32to64 [0],  -- %33
      .pure (.shl64Imm 32) [0],  -- %34
      .pure .or64 [3, 0],  -- %35
      .pure (.allocaAddr 0 136) [],  -- %36
      .pure (.const64 0xffffffffffffffd4#64) [],  -- %37
      .pure .add64 [1, 0],  -- %38
      .store .X64 0 3,  -- effect
      .pure (.allocaAddr 0 136) [],  -- %39
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %40
      .pure .add64 [1, 0],  -- %41
      .storePair64 0 38 37,  -- effect
      .pure (.allocaAddr 0 136) [],  -- %42
      .pure (.const64 0xfffffffffffffff0#64) [],  -- %43
      .pure .add64 [1, 0],  -- %44
      .pure .trunc64to32 [39],  -- %45
      .store .W32 1 0  -- effect
    ],
    term := .condBr (.flags .GT 16) 24 [45, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 27, 29, 26, 28, 25, 24, 40, 23, 22, 41, 43, 44, 42, 21, 20] 12 [45, 39, 29, 28, 38, 37, 36, 30, 35, 34, 33, 32, 27, 31, 26, 24, 40, 25, 23, 22, 41, 43, 44, 42, 21, 20] }

theorem decompress_blk11_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_11 decompress_blk_11 = true := by
  decide +kernel

theorem decompress_blk11_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 11 decompress_blk_11 == some decompress_ir_11) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_12 : List (BitVec 8) :=
  [0x1f#8, 0x39#8, 0x00#8, 0x71#8, 0xcc#8, 0x12#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_12 : FnMachBlock :=
  { startOff := 428,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 14#12 false }
    ],
    term := some { inst := .bCond .GT 0x258#64 } }

-- Block 12 (%0=x8, %1=x24, %2=x21, %3=x0, %4=x4, %5=x5, %6=x23, %7=x25, %8=x28, %9=x11, %10=x2, %11=x16, %12=x27, %13=x18, %14=x17, %15=x26, %16=x7, %17=x3, %18=x30, %19=x22, %20=x6, %21=x20, %22=x15, %23=x19, %24=x14, %25=x1)
@[expose] def decompress_ir_12 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [25],  -- %26
      .pure (.const32 0xe#32) [],  -- %27
      .pure .sub32 [1, 0],  -- %28
      .pure .subFlags32 [2, 1]  -- %29
    ],
    term := .condBr (.flags .GT 0) 40 [29, 26, 28, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 27, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] 13 [28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 29, 14, 12, 11, 10] }

theorem decompress_blk12_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_12 decompress_blk_12 = true := by
  decide +kernel

theorem decompress_blk12_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 12 decompress_blk_12 == some decompress_ir_12) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_13 : List (BitVec 8) :=
  [0xe1#8, 0x03#8, 0x18#8, 0x2a#8, 0xf8#8, 0x03#8, 0x15#8, 0x2a#8, 0x15#8, 0x00#8, 0x40#8, 0xf9#8, 0xe6#8, 0x03#8, 0x04#8, 0xaa#8, 0xe4#8, 0x03#8, 0x05#8, 0xaa#8, 0xe5#8, 0x03#8, 0x17#8, 0x2a#8, 0xf7#8, 0x03#8, 0x19#8, 0xaa#8, 0xee#8, 0x03#8, 0x1c#8, 0x2a#8, 0xf4#8, 0x03#8, 0x0b#8, 0x2a#8, 0xfc#8, 0x03#8, 0x02#8, 0xaa#8, 0xf3#8, 0x03#8, 0x10#8, 0x2a#8, 0xf9#8, 0x03#8, 0x1b#8, 0x2a#8, 0xef#8, 0x03#8, 0x12#8, 0x2a#8, 0xfb#8, 0x03#8, 0x11#8, 0x2a#8, 0x1f#8, 0x2d#8, 0x00#8, 0x71#8, 0x6d#8, 0x2a#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_13 : FnMachBlock :=
  { startOff := 436,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 1#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 24#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .ldr .W64 .X64 false (.gpr 21#5) (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 6#5) (.xzr) (.gpr 4#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 4#5) (.xzr) (.gpr 5#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 5#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 23#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 14#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 20#5) (.xzr) (.gpr 11#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 28#5) (.xzr) (.gpr 2#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 19#5) (.xzr) (.gpr 16#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 25#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 15#5) (.xzr) (.gpr 18#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 27#5) (.xzr) (.gpr 17#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 11#12 false }
    ],
    term := some { inst := .bCond .LE 0x54c#64 } }

-- Block 13 (%0=x24, %1=x21, %2=x0, %3=x4, %4=x5, %5=x23, %6=x25, %7=x28, %8=x11, %9=x2, %10=x16, %11=x27, %12=x18, %13=x17, %14=x8, %15=x26, %16=x3, %17=x30, %18=x22)
@[expose] def decompress_ir_13 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %19
      .pure .trunc64to32 [19],  -- %20
      .pure .or32 [1, 0],  -- %21
      .pure (.const32 0x0#32) [],  -- %22
      .pure .trunc64to32 [21],  -- %23
      .pure .or32 [1, 0],  -- %24
      .load .X64 false true 22,  -- %25
      .pure (.const64 0x0#64) [],  -- %26
      .pure .or64 [0, 23],  -- %27
      .pure (.const64 0x0#64) [],  -- %28
      .pure .or64 [0, 24],  -- %29
      .pure (.const32 0x0#32) [],  -- %30
      .pure .trunc64to32 [25],  -- %31
      .pure .or32 [1, 0],  -- %32
      .pure (.const64 0x0#64) [],  -- %33
      .pure .or64 [0, 27],  -- %34
      .pure (.const32 0x0#32) [],  -- %35
      .pure .trunc64to32 [28],  -- %36
      .pure .or32 [1, 0],  -- %37
      .pure (.const32 0x0#32) [],  -- %38
      .pure .trunc64to32 [30],  -- %39
      .pure .or32 [1, 0],  -- %40
      .pure (.const64 0x0#64) [],  -- %41
      .pure .or64 [0, 32],  -- %42
      .pure (.const32 0x0#32) [],  -- %43
      .pure .trunc64to32 [33],  -- %44
      .pure .or32 [1, 0],  -- %45
      .pure (.const32 0x0#32) [],  -- %46
      .pure .trunc64to32 [35],  -- %47
      .pure .or32 [1, 0],  -- %48
      .pure (.const32 0x0#32) [],  -- %49
      .pure .trunc64to32 [37],  -- %50
      .pure .or32 [1, 0],  -- %51
      .pure (.const32 0x0#32) [],  -- %52
      .pure .trunc64to32 [39],  -- %53
      .pure .or32 [1, 0],  -- %54
      .pure .trunc64to32 [40],  -- %55
      .pure (.const32 0xb#32) [],  -- %56
      .pure .sub32 [1, 0],  -- %57
      .pure .subFlags32 [2, 1],  -- %58
      .pure .zext32to64 [10],  -- %59
      .pure .zext32to64 [14],  -- %60
      .pure .zext32to64 [28],  -- %61
      .pure .zext32to64 [37],  -- %62
      .pure .zext32to64 [8],  -- %63
      .pure .zext32to64 [12],  -- %64
      .pure .zext32to64 [43],  -- %65
      .pure .zext32to64 [28],  -- %66
      .pure .zext32to64 [26],  -- %67
      .pure .zext32to64 [13],  -- %68
      .pure .zext32to64 [20],  -- %69
      .pure .zext32to64 [24],  -- %70
      .pure .zext32to64 [38],  -- %71
      .pure .zext32to64 [47],  -- %72
      .pure .zext32to64 [21],  -- %73
      .pure .zext32to64 [52],  -- %74
      .pure .zext32to64 [37],  -- %75
      .pure .zext32to64 [35]  -- %76
    ],
    term := .condBr (.flags .LE 18) 69 [62, 74, 51, 61, 60, 17, 16, 49, 15, 14, 13, 34, 12, 59, 11, 42, 10, 9, 47, 58] 14 [62, 74, 51, 8, 61, 60, 7, 6, 49, 5, 4, 34, 3, 59, 2, 42, 1, 0, 47, 58] }

theorem decompress_blk13_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_13 decompress_blk_13 = true := by
  decide +kernel

theorem decompress_blk13_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 13 decompress_blk_13 == some decompress_ir_13) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_14 : List (BitVec 8) :=
  [0x1f#8, 0x31#8, 0x00#8, 0x71#8, 0xe0#8, 0x43#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_14 : FnMachBlock :=
  { startOff := 500,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 12#12 false }
    ],
    term := some { inst := .bCond .EQ 0x87c#64 } }

-- Block 14 (%0=x8, %1=x0, %2=x21, %3=x27, %4=x26, %5=x3, %6=x25, %7=x19, %8=x6, %9=x5, %10=x24, %11=x28, %12=x15, %13=x30, %14=x1, %15=x23, %16=x14, %17=x20, %18=x4, %19=x22)
@[expose] def decompress_ir_14 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [19],  -- %20
      .pure (.const32 0xc#32) [],  -- %21
      .pure .sub32 [1, 0],  -- %22
      .pure .subFlags32 [2, 1]  -- %23
    ],
    term := .condBr (.flags .EQ 0) 112 [22, 21, 20, 13, 11, 17, 12, 6, 7, 16, 8, 19, 14, 10, 9, 18, 5, 15, 4] 15 [23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk14_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_14 decompress_blk_14 = true := by
  decide +kernel

theorem decompress_blk14_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 14 decompress_blk_14 == some decompress_ir_14) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_15 : List (BitVec 8) :=
  [0x1f#8, 0x35#8, 0x00#8, 0x71#8, 0xa0#8, 0x42#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_15 : FnMachBlock :=
  { startOff := 508,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 13#12 false }
    ],
    term := some { inst := .bCond .EQ 0x854#64 } }

-- Block 15 (%0=x8, %1=x0, %2=x21, %3=x27, %4=x26, %5=x3, %6=x25, %7=x19, %8=x6, %9=x5, %10=x24, %11=x28, %12=x15, %13=x30, %14=x1, %15=x23, %16=x14, %17=x20, %18=x4, %19=x22)
@[expose] def decompress_ir_15 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [19],  -- %20
      .pure (.const32 0xd#32) [],  -- %21
      .pure .sub32 [1, 0],  -- %22
      .pure .subFlags32 [2, 1]  -- %23
    ],
    term := .condBr (.flags .EQ 0) 108 [22, 21, 19, 8, 7, 16, 12, 14, 11, 10, 9, 18, 5, 15, 20, 13, 17, 6, 4] 16 [23, 22, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk15_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_15 decompress_blk_15 = true := by
  decide +kernel

theorem decompress_blk15_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 15 decompress_blk_15 == some decompress_ir_15) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_16 : List (BitVec 8) :=
  [0x1f#8, 0x39#8, 0x00#8, 0x71#8, 0x40#8, 0x6c#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_16 : FnMachBlock :=
  { startOff := 516,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 14#12 false }
    ],
    term := some { inst := .bCond .EQ 0xd88#64 } }

-- Block 16 (%0=x8, %1=x0, %2=x27, %3=x26, %4=x3, %5=x25, %6=x19, %7=x6, %8=x5, %9=x24, %10=x28, %11=x15, %12=x30, %13=x1, %14=x23, %15=x14, %16=x20, %17=x4, %18=x22)
@[expose] def decompress_ir_16 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [18],  -- %19
      .pure (.const32 0xe#32) [],  -- %20
      .pure .sub32 [1, 0],  -- %21
      .pure .subFlags32 [2, 1]  -- %22
    ],
    term := .condBr (.flags .EQ 0) 166 [21, 20, 13, 11, 17, 16, 12, 6, 7, 8, 14, 5, 15, 9, 18, 19, 4, 10] 17 [19, 18, 17, 16, 15, 14, 13, 20, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk16_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_16 decompress_blk_16 = true := by
  decide +kernel

theorem decompress_blk16_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 16 decompress_blk_16 == some decompress_ir_16) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_17 : List (BitVec 8) :=
  [0x3e#8, 0x02#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_17 : FnMachBlock :=
  { startOff := 524,
    insts := [
    ],
    term := some { inst := .b 0x8f8#64 } }

-- Block 17 (%0=x26, %1=x3, %2=x25, %3=x19, %4=x6, %5=x5, %6=x24, %7=x27, %8=x28, %9=x15, %10=x30, %11=x1, %12=x23, %13=x14, %14=x20, %15=x4, %16=x22)
@[expose] def decompress_ir_17 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .jump 123 [16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] }

theorem decompress_blk17_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_17 decompress_blk_17 = true := by
  decide +kernel

theorem decompress_blk17_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 17 decompress_blk_17 == some decompress_ir_17) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_18 : List (BitVec 8) :=
  [0x1f#8, 0x89#8, 0x00#8, 0x71#8, 0xcc#8, 0x06#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_18 : FnMachBlock :=
  { startOff := 528,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 34#12 false }
    ],
    term := some { inst := .bCond .GT 0xd8#64 } }

-- Block 18 (%0=x8, %1=x15, %2=x19, %3=x24, %4=x20, %5=x28, %6=x11, %7=x2, %8=x16, %9=x18, %10=x7, %11=x6, %12=x4, %13=x5, %14=x23, %15=x0, %16=x25, %17=x27, %18=x21, %19=x17, %20=x26, %21=x3, %22=x30, %23=x22, %24=x14, %25=x1)
@[expose] def decompress_ir_18 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [25],  -- %26
      .pure (.const32 0x22#32) [],  -- %27
      .pure .sub32 [1, 0],  -- %28
      .pure .subFlags32 [2, 1]  -- %29
    ],
    term := .condBr (.flags .GT 0) 30 [29, 27, 18, 17, 16, 28, 25, 15, 24, 23, 22, 21, 19, 14, 26, 13, 12, 20, 11, 10, 9, 8, 7, 6, 5, 4] 19 [28, 27, 26, 25, 24, 23, 22, 21, 20, 29, 19, 18, 17, 16, 9, 15, 13, 12, 11, 10, 14, 8, 7, 6] }

theorem decompress_blk18_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_18 decompress_blk_18 = true := by
  decide +kernel

theorem decompress_blk18_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 18 decompress_blk_18 == some decompress_ir_18) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_19 : List (BitVec 8) :=
  [0xe9#8, 0x03#8, 0x0f#8, 0x2a#8, 0xb3#8, 0x03#8, 0x1c#8, 0xf8#8, 0xe1#8, 0x03#8, 0x18#8, 0x2a#8, 0xb4#8, 0x83#8, 0x1d#8, 0xb8#8, 0xee#8, 0x03#8, 0x1c#8, 0x2a#8, 0xf4#8, 0x03#8, 0x0b#8, 0x2a#8, 0xfc#8, 0x03#8, 0x02#8, 0xaa#8, 0xf3#8, 0x03#8, 0x10#8, 0x2a#8, 0xef#8, 0x03#8, 0x12#8, 0x2a#8, 0x1f#8, 0x7d#8, 0x00#8, 0x71#8, 0xa7#8, 0x03#8, 0x1f#8, 0xb8#8, 0x8d#8, 0x18#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_19 : FnMachBlock :=
  { startOff := 536,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 9#5) (.xzr) (.gpr 15#5) .LSL 0 },
      { inst := .str .X64 (.gpr 19#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffc0#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 1#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .str .W32 (.gpr 20#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffd8#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 14#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 20#5) (.xzr) (.gpr 11#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 28#5) (.xzr) (.gpr 2#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 19#5) (.xzr) (.gpr 16#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 15#5) (.xzr) (.gpr 18#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 31#12 false },
      { inst := .str .W32 (.gpr 7#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff0#64) }
    ],
    term := some { inst := .bCond .LE 0x310#64 } }

-- Block 19 (%0=x15, %1=x19, %2=x24, %3=x20, %4=x28, %5=x11, %6=x2, %7=x16, %8=x18, %9=x8, %10=x7, %11=x6, %12=x4, %13=x5, %14=x26, %15=x23, %16=x25, %17=x27, %18=x21, %19=x17, %20=x0, %21=x3, %22=x30, %23=x22)
@[expose] def decompress_ir_19 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %24
      .pure .trunc64to32 [24],  -- %25
      .pure .or32 [1, 0],  -- %26
      .pure (.allocaAddr 0 136) [],  -- %27
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %28
      .pure .add64 [1, 0],  -- %29
      .store .X64 0 28,  -- effect
      .pure (.const32 0x0#32) [],  -- %30
      .pure .trunc64to32 [28],  -- %31
      .pure .or32 [1, 0],  -- %32
      .pure (.allocaAddr 0 136) [],  -- %33
      .pure (.const64 0xffffffffffffffd8#64) [],  -- %34
      .pure .add64 [1, 0],  -- %35
      .pure .trunc64to32 [32],  -- %36
      .store .W32 1 0,  -- effect
      .pure (.const32 0x0#32) [],  -- %37
      .pure .trunc64to32 [33],  -- %38
      .pure .or32 [1, 0],  -- %39
      .pure (.const32 0x0#32) [],  -- %40
      .pure .trunc64to32 [35],  -- %41
      .pure .or32 [1, 0],  -- %42
      .pure (.const64 0x0#64) [],  -- %43
      .pure .or64 [0, 37],  -- %44
      .pure (.const32 0x0#32) [],  -- %45
      .pure .trunc64to32 [38],  -- %46
      .pure .or32 [1, 0],  -- %47
      .pure (.const32 0x0#32) [],  -- %48
      .pure .trunc64to32 [40],  -- %49
      .pure .or32 [1, 0],  -- %50
      .pure .trunc64to32 [41],  -- %51
      .pure (.const32 0x1f#32) [],  -- %52
      .pure .sub32 [1, 0],  -- %53
      .pure .subFlags32 [2, 1],  -- %54
      .pure (.allocaAddr 0 136) [],  -- %55
      .pure (.const64 0xfffffffffffffff0#64) [],  -- %56
      .pure .add64 [1, 0],  -- %57
      .pure .trunc64to32 [47],  -- %58
      .store .W32 1 0,  -- effect
      .pure .zext32to64 [19],  -- %59
      .pure .zext32to64 [27],  -- %60
      .pure .zext32to64 [13],  -- %61
      .pure .zext32to64 [19],  -- %62
      .pure .zext32to64 [12],  -- %63
      .pure .zext32to64 [37],  -- %64
      .pure .zext32to64 [38],  -- %65
      .pure .zext32to64 [18],  -- %66
      .pure .zext32to64 [34],  -- %67
      .pure .zext32to64 [25],  -- %68
      .pure .zext32to64 [18],  -- %69
      .pure .zext32to64 [30]  -- %70
    ],
    term := .condBr (.flags .LE 16) 54 [61, 26, 11, 10, 56, 9, 8, 7, 6, 59, 58, 57, 55, 54, 53, 52, 51, 50, 49, 48, 47] 20 [59, 58, 57, 61, 5, 55, 53, 56, 4, 3, 26, 2, 50, 1, 0, 54, 52, 51, 48, 49, 47] }

theorem decompress_blk19_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_19 decompress_blk_19 = true := by
  decide +kernel

theorem decompress_blk19_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 19 decompress_blk_19 == some decompress_ir_19) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_20 : List (BitVec 8) :=
  [0xa6#8, 0x83#8, 0x1c#8, 0xf8#8, 0xe6#8, 0x03#8, 0x04#8, 0xaa#8, 0xe4#8, 0x03#8, 0x05#8, 0xaa#8, 0x1f#8, 0x81#8, 0x00#8, 0x71#8, 0xa9#8, 0x43#8, 0x1d#8, 0xb8#8, 0x60#8, 0x39#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_20 : FnMachBlock :=
  { startOff := 584,
    insts := [
      { inst := .str .X64 (.gpr 6#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffc8#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 6#5) (.xzr) (.gpr 4#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 4#5) (.xzr) (.gpr 5#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 32#12 false },
      { inst := .str .W32 (.gpr 9#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffd4#64) }
    ],
    term := some { inst := .bCond .EQ 0x72c#64 } }

-- Block 20 (%0=x6, %1=x4, %2=x5, %3=x8, %4=x9, %5=x23, %6=x27, %7=x26, %8=x19, %9=x1, %10=x28, %11=x20, %12=x0, %13=x15, %14=x14, %15=x25, %16=x21, %17=x17, %18=x30, %19=x3, %20=x22)
@[expose] def decompress_ir_20 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 136) [],  -- %21
      .pure (.const64 0xffffffffffffffc8#64) [],  -- %22
      .pure .add64 [1, 0],  -- %23
      .store .X64 0 23,  -- effect
      .pure (.const64 0x0#64) [],  -- %24
      .pure .or64 [0, 23],  -- %25
      .pure (.const64 0x0#64) [],  -- %26
      .pure .or64 [0, 24],  -- %27
      .pure .trunc64to32 [24],  -- %28
      .pure (.const32 0x20#32) [],  -- %29
      .pure .sub32 [1, 0],  -- %30
      .pure .subFlags32 [2, 1],  -- %31
      .pure (.allocaAddr 0 136) [],  -- %32
      .pure (.const64 0xffffffffffffffd4#64) [],  -- %33
      .pure .add64 [1, 0],  -- %34
      .pure .trunc64to32 [30],  -- %35
      .store .W32 1 0  -- effect
    ],
    term := .condBr (.flags .EQ 4) 94 [30, 10, 29, 28, 27, 26, 8, 25, 24, 23, 17, 18, 19, 20, 21, 22, 15, 16] 21 [32, 22, 27, 25, 24, 21, 8, 10, 26, 30, 20, 29, 19, 18, 23, 28, 16, 17, 15] }

theorem decompress_blk20_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_20 decompress_blk_20 = true := by
  decide +kernel

theorem decompress_blk20_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 20 decompress_blk_20 == some decompress_ir_20) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_21 : List (BitVec 8) :=
  [0x1f#8, 0x85#8, 0x00#8, 0x71#8, 0xc0#8, 0x36#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_21 : FnMachBlock :=
  { startOff := 608,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 33#12 false }
    ],
    term := some { inst := .bCond .EQ 0x6d8#64 } }

-- Block 21 (%0=x8, %1=x15, %2=x19, %3=x28, %4=x20, %5=x14, %6=x4, %7=x6, %8=x1, %9=x23, %10=x25, %11=x27, %12=x21, %13=x17, %14=x0, %15=x26, %16=x3, %17=x30, %18=x22)
@[expose] def decompress_ir_21 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [18],  -- %19
      .pure (.const32 0x21#32) [],  -- %20
      .pure .sub32 [1, 0],  -- %21
      .pure .subFlags32 [2, 1]  -- %22
    ],
    term := .condBr (.flags .EQ 0) 91 [21, 20, 19, 18, 17, 16, 15, 14, 8, 13, 12, 11, 10, 9, 7, 5, 4, 6] 22 [13, 12, 11, 10, 9, 22, 8, 14, 21, 20, 7, 6, 15, 19, 5, 17, 18, 16, 4] }

theorem decompress_blk21_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_21 decompress_blk_21 = true := by
  decide +kernel

theorem decompress_blk21_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 21 decompress_blk_21 == some decompress_ir_21) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_22 : List (BitVec 8) :=
  [0xe5#8, 0x03#8, 0x17#8, 0x2a#8, 0xf7#8, 0x03#8, 0x19#8, 0xaa#8, 0xf9#8, 0x03#8, 0x1b#8, 0x2a#8, 0xf8#8, 0x03#8, 0x15#8, 0x2a#8, 0xfb#8, 0x03#8, 0x11#8, 0x2a#8, 0x1f#8, 0x89#8, 0x00#8, 0x71#8, 0x20#8, 0x3b#8, 0x01#8, 0x54#8]

@[expose] def decompress_blk_22 : FnMachBlock :=
  { startOff := 616,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 5#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 23#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 25#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 24#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 27#5) (.xzr) (.gpr 17#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 34#12 false }
    ],
    term := some { inst := .bCond .EQ 0x2764#64 } }

-- Block 22 (%0=x23, %1=x25, %2=x27, %3=x21, %4=x17, %5=x8, %6=x0, %7=x1, %8=x15, %9=x19, %10=x26, %11=x3, %12=x6, %13=x28, %14=x30, %15=x14, %16=x20, %17=x4, %18=x22)
@[expose] def decompress_ir_22 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %19
      .pure .trunc64to32 [19],  -- %20
      .pure .or32 [1, 0],  -- %21
      .pure (.const64 0x0#64) [],  -- %22
      .pure .or64 [0, 21],  -- %23
      .pure (.const32 0x0#32) [],  -- %24
      .pure .trunc64to32 [22],  -- %25
      .pure .or32 [1, 0],  -- %26
      .pure (.const32 0x0#32) [],  -- %27
      .pure .trunc64to32 [24],  -- %28
      .pure .or32 [1, 0],  -- %29
      .pure (.const32 0x0#32) [],  -- %30
      .pure .trunc64to32 [26],  -- %31
      .pure .or32 [1, 0],  -- %32
      .pure .trunc64to32 [27],  -- %33
      .pure (.const32 0x22#32) [],  -- %34
      .pure .sub32 [1, 0],  -- %35
      .pure .subFlags32 [2, 1],  -- %36
      .pure .zext32to64 [7],  -- %37
      .pure .zext32to64 [5],  -- %38
      .pure .zext32to64 [12],  -- %39
      .pure .zext32to64 [18],  -- %40
      .pure .zext32to64 [14],  -- %41
      .pure .zext32to64 [20],  -- %42
      .pure .zext32to64 [13],  -- %43
      .pure .zext32to64 [11]  -- %44
    ],
    term := .condBr (.flags .EQ 8) 433 [38, 7, 37, 6, 36, 5, 35, 21, 4, 28, 27, 32, 31, 29, 26, 30, 33, 34] 23 [34, 33, 3, 35, 32, 2, 1, 0, 31, 36, 30, 37, 21, 29, 28, 27, 26] }

theorem decompress_blk22_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_22 decompress_blk_22 = true := by
  decide +kernel

theorem decompress_blk22_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 22 decompress_blk_22 == some decompress_ir_22) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_23 : List (BitVec 8) :=
  [0x20#8, 0x02#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_23 : FnMachBlock :=
  { startOff := 644,
    insts := [
    ],
    term := some { inst := .b 0x880#64 } }

-- Block 23 (%0=x26, %1=x3, %2=x25, %3=x19, %4=x6, %5=x5, %6=x24, %7=x27, %8=x28, %9=x15, %10=x30, %11=x1, %12=x23, %13=x14, %14=x20, %15=x4, %16=x22)
@[expose] def decompress_ir_23 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .jump 123 [16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] }

theorem decompress_blk23_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_23 decompress_blk_23 = true := by
  decide +kernel

theorem decompress_blk23_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 23 decompress_blk_23 == some decompress_ir_23) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_24 : List (BitVec 8) :=
  [0x1f#8, 0x61#8, 0x00#8, 0x71#8, 0xcc#8, 0x0e#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_24 : FnMachBlock :=
  { startOff := 648,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 24#12 false }
    ],
    term := some { inst := .bCond .GT 0x1d8#64 } }

-- Block 24 (%0=x8, %1=x24, %2=x4, %3=x5, %4=x23, %5=x28, %6=x11, %7=x2, %8=x16, %9=x18, %10=x25, %11=x27, %12=x21, %13=x17, %14=x0, %15=x3, %16=x26, %17=x7, %18=x30, %19=x22, %20=x6, %21=x20, %22=x15, %23=x19, %24=x14, %25=x1)
@[expose] def decompress_ir_24 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [25],  -- %26
      .pure (.const32 0x18#32) [],  -- %27
      .pure .sub32 [1, 0],  -- %28
      .pure .subFlags32 [2, 1]  -- %29
    ],
    term := .condBr (.flags .GT 0) 45 [29, 28, 27, 26, 25, 19, 24, 23, 22, 21, 18, 20, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] 25 [28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 29, 18, 17, 16, 15, 13, 14, 11, 10] }

theorem decompress_blk24_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_24 decompress_blk_24 = true := by
  decide +kernel

theorem decompress_blk24_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 24 decompress_blk_24 == some decompress_ir_24) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_25 : List (BitVec 8) :=
  [0xe1#8, 0x03#8, 0x18#8, 0x2a#8, 0xe6#8, 0x03#8, 0x04#8, 0xaa#8, 0xe4#8, 0x03#8, 0x05#8, 0xaa#8, 0xe5#8, 0x03#8, 0x17#8, 0x2a#8, 0xee#8, 0x03#8, 0x1c#8, 0x2a#8, 0xf4#8, 0x03#8, 0x0b#8, 0x2a#8, 0xfc#8, 0x03#8, 0x02#8, 0xaa#8, 0xf3#8, 0x03#8, 0x10#8, 0x2a#8, 0xef#8, 0x03#8, 0x12#8, 0x2a#8, 0xf7#8, 0x03#8, 0x19#8, 0xaa#8, 0x1f#8, 0x55#8, 0x00#8, 0x71#8, 0xcd#8, 0x24#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_25 : FnMachBlock :=
  { startOff := 656,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 1#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 6#5) (.xzr) (.gpr 4#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 4#5) (.xzr) (.gpr 5#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 5#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 14#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 20#5) (.xzr) (.gpr 11#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 28#5) (.xzr) (.gpr 2#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 19#5) (.xzr) (.gpr 16#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 15#5) (.xzr) (.gpr 18#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 23#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 21#12 false }
    ],
    term := some { inst := .bCond .LE 0x498#64 } }

-- Block 25 (%0=x24, %1=x4, %2=x5, %3=x23, %4=x28, %5=x11, %6=x2, %7=x16, %8=x18, %9=x25, %10=x8, %11=x27, %12=x21, %13=x17, %14=x0, %15=x26, %16=x3, %17=x30, %18=x22)
@[expose] def decompress_ir_25 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %19
      .pure .trunc64to32 [19],  -- %20
      .pure .or32 [1, 0],  -- %21
      .pure (.const64 0x0#64) [],  -- %22
      .pure .or64 [0, 21],  -- %23
      .pure (.const64 0x0#64) [],  -- %24
      .pure .or64 [0, 22],  -- %25
      .pure (.const32 0x0#32) [],  -- %26
      .pure .trunc64to32 [23],  -- %27
      .pure .or32 [1, 0],  -- %28
      .pure (.const32 0x0#32) [],  -- %29
      .pure .trunc64to32 [25],  -- %30
      .pure .or32 [1, 0],  -- %31
      .pure (.const32 0x0#32) [],  -- %32
      .pure .trunc64to32 [27],  -- %33
      .pure .or32 [1, 0],  -- %34
      .pure (.const64 0x0#64) [],  -- %35
      .pure .or64 [0, 29],  -- %36
      .pure (.const32 0x0#32) [],  -- %37
      .pure .trunc64to32 [30],  -- %38
      .pure .or32 [1, 0],  -- %39
      .pure (.const32 0x0#32) [],  -- %40
      .pure .trunc64to32 [32],  -- %41
      .pure .or32 [1, 0],  -- %42
      .pure (.const64 0x0#64) [],  -- %43
      .pure .or64 [0, 34],  -- %44
      .pure .trunc64to32 [34],  -- %45
      .pure (.const32 0x15#32) [],  -- %46
      .pure .sub32 [1, 0],  -- %47
      .pure .subFlags32 [2, 1],  -- %48
      .pure .zext32to64 [9],  -- %49
      .pure .zext32to64 [21],  -- %50
      .pure .zext32to64 [8],  -- %51
      .pure .zext32to64 [30],  -- %52
      .pure .zext32to64 [21],  -- %53
      .pure .zext32to64 [19],  -- %54
      .pure .zext32to64 [15],  -- %55
      .pure .zext32to64 [27],  -- %56
      .pure .zext32to64 [14],  -- %57
      .pure .zext32to64 [36],  -- %58
      .pure .zext32to64 [27],  -- %59
      .pure .zext32to64 [25]  -- %60
    ],
    term := .condBr (.flags .LE 12) 72 [49, 48, 47, 50, 46, 45, 44, 11, 37, 10, 24, 9, 43, 8, 16, 7, 6, 35, 42] 26 [48, 50, 46, 49, 47, 16, 45, 44, 5, 37, 4, 24, 3, 43, 2, 1, 0, 35, 42] }

theorem decompress_blk25_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_25 decompress_blk_25 = true := by
  decide +kernel

theorem decompress_blk25_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 25 decompress_blk_25 == some decompress_ir_25) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_26 : List (BitVec 8) :=
  [0xf8#8, 0x03#8, 0x15#8, 0x2a#8, 0x1f#8, 0x59#8, 0x00#8, 0x71#8, 0x60#8, 0x40#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_26 : FnMachBlock :=
  { startOff := 704,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 24#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 22#12 false }
    ],
    term := some { inst := .bCond .EQ 0x80c#64 } }

-- Block 26 (%0=x21, %1=x8, %2=x0, %3=x27, %4=x17, %5=x23, %6=x26, %7=x3, %8=x19, %9=x6, %10=x5, %11=x28, %12=x15, %13=x30, %14=x1, %15=x14, %16=x20, %17=x4, %18=x22)
@[expose] def decompress_ir_26 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %19
      .pure .trunc64to32 [19],  -- %20
      .pure .or32 [1, 0],  -- %21
      .pure .trunc64to32 [20],  -- %22
      .pure (.const32 0x16#32) [],  -- %23
      .pure .sub32 [1, 0],  -- %24
      .pure .subFlags32 [2, 1],  -- %25
      .pure .zext32to64 [4],  -- %26
      .pure .zext32to64 [5]  -- %27
    ],
    term := .condBr (.flags .EQ 2) 120 [25, 1, 22, 24, 23, 16, 11, 12, 15, 19, 17, 10, 18, 13, 9, 14, 20, 21] 27 [24, 23, 26, 25, 21, 20, 19, 18, 17, 0, 16, 15, 14, 13, 22, 12, 11, 10, 9] }

theorem decompress_blk26_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_26 decompress_blk_26 = true := by
  decide +kernel

theorem decompress_blk26_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 26 decompress_blk_26 == some decompress_ir_26) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_27 : List (BitVec 8) :=
  [0xf9#8, 0x03#8, 0x1b#8, 0x2a#8, 0xfb#8, 0x03#8, 0x11#8, 0x2a#8, 0x1f#8, 0x5d#8, 0x00#8, 0x71#8, 0x20#8, 0x3c#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_27 : FnMachBlock :=
  { startOff := 716,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 25#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 27#5) (.xzr) (.gpr 17#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 23#12 false }
    ],
    term := some { inst := .bCond .EQ 0x784#64 } }

-- Block 27 (%0=x27, %1=x17, %2=x8, %3=x0, %4=x26, %5=x3, %6=x19, %7=x6, %8=x5, %9=x24, %10=x28, %11=x15, %12=x30, %13=x1, %14=x23, %15=x14, %16=x20, %17=x4, %18=x22)
@[expose] def decompress_ir_27 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %19
      .pure .trunc64to32 [19],  -- %20
      .pure .or32 [1, 0],  -- %21
      .pure (.const32 0x0#32) [],  -- %22
      .pure .trunc64to32 [21],  -- %23
      .pure .or32 [1, 0],  -- %24
      .pure .trunc64to32 [22],  -- %25
      .pure (.const32 0x17#32) [],  -- %26
      .pure .sub32 [1, 0],  -- %27
      .pure .subFlags32 [2, 1],  -- %28
      .pure .zext32to64 [4],  -- %29
      .pure .zext32to64 [8],  -- %30
      .pure .zext32to64 [9],  -- %31
      .pure .zext32to64 [7]  -- %32
    ],
    term := .condBr (.flags .EQ 4) 109 [29, 3, 23, 21, 2, 22, 16, 17, 26, 18, 24, 15, 25, 19, 14, 20, 27, 28] 28 [30, 28, 27, 1, 26, 25, 24, 23, 0, 22, 21, 20, 19, 18, 17, 16, 15, 29, 14] }

theorem decompress_blk27_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_27 decompress_blk_27 = true := by
  decide +kernel

theorem decompress_blk27_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 27 decompress_blk_27 == some decompress_ir_27) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_28 : List (BitVec 8) :=
  [0x1f#8, 0x61#8, 0x00#8, 0x71#8, 0x21#8, 0x41#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_28 : FnMachBlock :=
  { startOff := 732,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 24#12 false }
    ],
    term := some { inst := .bCond .NE 0x824#64 } }

-- Block 28 (%0=x8, %1=x26, %2=x3, %3=x25, %4=x19, %5=x6, %6=x5, %7=x24, %8=x27, %9=x28, %10=x15, %11=x30, %12=x1, %13=x23, %14=x14, %15=x20, %16=x4, %17=x0, %18=x22)
@[expose] def decompress_ir_28 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [18],  -- %19
      .pure (.const32 0x18#32) [],  -- %20
      .pure .sub32 [1, 0],  -- %21
      .pure .subFlags32 [2, 1]  -- %22
    ],
    term := .condBr (.flags .NE 0) 123 [21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 4] 29 [5, 14, 15, 12, 19, 13, 7, 8, 18, 9, 20, 16, 6, 17, 10, 21, 4, 11] }

theorem decompress_blk28_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_28 decompress_blk_28 = true := by
  decide +kernel

theorem decompress_blk28_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 28 decompress_blk_28 == some decompress_ir_28) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_29 : List (BitVec 8) :=
  [0x08#8, 0x24#8, 0x40#8, 0xb9#8, 0xa7#8, 0x06#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_29 : FnMachBlock :=
  { startOff := 740,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) }
    ],
    term := some { inst := .b 0x1a9c#64 } }

-- Block 29 (%0=x0, %1=x27, %2=x24, %3=x15, %4=x25, %5=x28, %6=x20, %7=x14, %8=x19, %9=x23, %10=x3, %11=x5, %12=x4, %13=x6, %14=x1, %15=x26, %16=x22, %17=x30)
@[expose] def decompress_ir_29 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x24#64) [],  -- %18
      .pure .add64 [18, 0],  -- %19
      .load .W32 false false 0,  -- %20
      .pure .zext32to64 [0]  -- %21
    ],
    term := .jump 305 [0, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk29_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_29 decompress_blk_29 = true := by
  decide +kernel

theorem decompress_blk29_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 29 decompress_blk_29 == some decompress_ir_29) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_30 : List (BitVec 8) :=
  [0x1f#8, 0x91#8, 0x00#8, 0x71#8, 0x0d#8, 0x15#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_30 : FnMachBlock :=
  { startOff := 748,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 36#12 false }
    ],
    term := some { inst := .bCond .LE 0x2a0#64 } }

-- Block 30 (%0=x8, %1=x19, %2=x6, %3=x4, %4=x5, %5=x15, %6=x20, %7=x23, %8=x28, %9=x11, %10=x2, %11=x16, %12=x7, %13=x0, %14=x24, %15=x25, %16=x27, %17=x18, %18=x21, %19=x17, %20=x26, %21=x3, %22=x30, %23=x22, %24=x14, %25=x1)
@[expose] def decompress_ir_30 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [25],  -- %26
      .pure (.const32 0x24#32) [],  -- %27
      .pure .sub32 [1, 0],  -- %28
      .pure .subFlags32 [2, 1]  -- %29
    ],
    term := .condBr (.flags .LE 0) 57 [28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 29, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6] 31 [29, 16, 13, 28, 27, 15, 26, 24, 23, 25, 22, 14, 21, 20, 19, 18, 12, 11, 10, 17, 8, 7, 4, 5, 9, 6] }

theorem decompress_blk30_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_30 decompress_blk_30 = true := by
  decide +kernel

theorem decompress_blk30_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 30 decompress_blk_30 == some decompress_ir_30) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_31 : List (BitVec 8) :=
  [0x1f#8, 0x95#8, 0x00#8, 0x71#8, 0x40#8, 0x36#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_31 : FnMachBlock :=
  { startOff := 756,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 37#12 false }
    ],
    term := some { inst := .bCond .EQ 0x6c8#64 } }

-- Block 31 (%0=x8, %1=x0, %2=x27, %3=x19, %4=x6, %5=x24, %6=x4, %7=x15, %8=x20, %9=x5, %10=x23, %11=x25, %12=x28, %13=x11, %14=x2, %15=x16, %16=x18, %17=x21, %18=x17, %19=x7, %20=x3, %21=x30, %22=x1, %23=x14, %24=x26, %25=x22)
@[expose] def decompress_ir_31 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [25],  -- %26
      .pure (.const32 0x25#32) [],  -- %27
      .pure .sub32 [1, 0],  -- %28
      .pure .subFlags32 [2, 1]  -- %29
    ],
    term := .condBr (.flags .EQ 0) 95 [28, 11, 9, 8, 24, 14, 22, 23, 25, 26, 7, 21, 20, 6, 19, 17, 13, 18, 15, 12, 5, 10, 16, 27, 4] 32 [29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 5, 8, 4, 6, 7] }

theorem decompress_blk31_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_31 decompress_blk_31 = true := by
  decide +kernel

theorem decompress_blk31_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 31 decompress_blk_31 == some decompress_ir_31) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_32 : List (BitVec 8) :=
  [0x1f#8, 0x99#8, 0x00#8, 0x71#8, 0x40#8, 0xa3#8, 0x01#8, 0x54#8]

@[expose] def decompress_blk_32 : FnMachBlock :=
  { startOff := 764,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 38#12 false }
    ],
    term := some { inst := .bCond .EQ 0x3468#64 } }

-- Block 32 (%0=x8, %1=x0, %2=x27, %3=x19, %4=x6, %5=x24, %6=x4, %7=x15, %8=x20, %9=x5, %10=x23, %11=x25, %12=x28, %13=x11, %14=x2, %15=x16, %16=x18, %17=x21, %18=x17, %19=x7, %20=x3, %21=x26, %22=x30, %23=x22, %24=x14, %25=x1)
@[expose] def decompress_ir_32 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [25],  -- %26
      .pure (.const32 0x26#32) [],  -- %27
      .pure .sub32 [1, 0],  -- %28
      .pure .subFlags32 [2, 1]  -- %29
    ],
    term := .condBr (.flags .EQ 0) 549 [28, 27, 9, 8, 10, 16, 23, 18, 6, 25, 7, 21, 22, 26, 13, 15, 12, 17, 20, 11, 19, 14, 24, 5, 4] 33 [26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 27, 13, 12, 11, 29, 10, 8, 9, 7, 28, 6] }

theorem decompress_blk32_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_32 decompress_blk_32 = true := by
  decide +kernel

theorem decompress_blk32_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 32 decompress_blk_32 == some decompress_ir_32) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_33 : List (BitVec 8) :=
  [0xb3#8, 0x1b#8, 0x3c#8, 0xa9#8, 0xe1#8, 0x03#8, 0x18#8, 0x2a#8, 0xe6#8, 0x03#8, 0x04#8, 0xaa#8, 0xaf#8, 0xd3#8, 0x3a#8, 0x29#8, 0xe4#8, 0x03#8, 0x05#8, 0xaa#8, 0xe5#8, 0x03#8, 0x17#8, 0x2a#8, 0xf7#8, 0x03#8, 0x19#8, 0xaa#8, 0xee#8, 0x03#8, 0x1c#8, 0x2a#8, 0xf4#8, 0x03#8, 0x0b#8, 0x2a#8, 0xfc#8, 0x03#8, 0x02#8, 0xaa#8, 0xf3#8, 0x03#8, 0x10#8, 0x2a#8, 0xf9#8, 0x03#8, 0x1b#8, 0x2a#8, 0xef#8, 0x03#8, 0x12#8, 0x2a#8, 0xf8#8, 0x03#8, 0x15#8, 0x2a#8, 0xfb#8, 0x03#8, 0x11#8, 0x2a#8, 0x1f#8, 0x9d#8, 0x00#8, 0x71#8, 0xa7#8, 0x03#8, 0x1f#8, 0xb8#8, 0xe1#8, 0x3d#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_33 : FnMachBlock :=
  { startOff := 772,
    insts := [
      { inst := .stp .W64 (.gpr 19#5) (.gpr 6#5) (.Offset (.gpr 29#5) 0xffffffffffffffc0#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 1#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 6#5) (.xzr) (.gpr 4#5) .LSL 0 },
      { inst := .stp .W32 (.gpr 15#5) (.gpr 20#5) (.Offset (.gpr 29#5) 0xffffffffffffffd4#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 4#5) (.xzr) (.gpr 5#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 5#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 23#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 14#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 20#5) (.xzr) (.gpr 11#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 28#5) (.xzr) (.gpr 2#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 19#5) (.xzr) (.gpr 16#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 25#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 15#5) (.xzr) (.gpr 18#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 24#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 27#5) (.xzr) (.gpr 17#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 39#12 false },
      { inst := .str .W32 (.gpr 7#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff0#64) }
    ],
    term := some { inst := .bCond .NE 0x7bc#64 } }

-- Block 33 (%0=x19, %1=x6, %2=x24, %3=x4, %4=x15, %5=x20, %6=x5, %7=x23, %8=x25, %9=x28, %10=x11, %11=x2, %12=x16, %13=x27, %14=x18, %15=x21, %16=x17, %17=x8, %18=x7, %19=x26, %20=x3, %21=x30, %22=x0, %23=x22)
@[expose] def decompress_ir_33 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 136) [],  -- %24
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %25
      .pure .add64 [1, 0],  -- %26
      .storePair64 0 26 25,  -- effect
      .pure (.const32 0x0#32) [],  -- %27
      .pure .trunc64to32 [25],  -- %28
      .pure .or32 [1, 0],  -- %29
      .pure (.const64 0x0#64) [],  -- %30
      .pure .or64 [0, 27],  -- %31
      .pure .trunc64to32 [27],  -- %32
      .pure .zext32to64 [0],  -- %33
      .pure .trunc64to32 [28],  -- %34
      .pure .zext32to64 [0],  -- %35
      .pure (.shl64Imm 32) [0],  -- %36
      .pure .or64 [3, 0],  -- %37
      .pure (.allocaAddr 0 136) [],  -- %38
      .pure (.const64 0xffffffffffffffd4#64) [],  -- %39
      .pure .add64 [1, 0],  -- %40
      .store .X64 0 3,  -- effect
      .pure (.const64 0x0#64) [],  -- %41
      .pure .or64 [0, 35],  -- %42
      .pure (.const32 0x0#32) [],  -- %43
      .pure .trunc64to32 [36],  -- %44
      .pure .or32 [1, 0],  -- %45
      .pure (.const64 0x0#64) [],  -- %46
      .pure .or64 [0, 38],  -- %47
      .pure (.const32 0x0#32) [],  -- %48
      .pure .trunc64to32 [39],  -- %49
      .pure .or32 [1, 0],  -- %50
      .pure (.const32 0x0#32) [],  -- %51
      .pure .trunc64to32 [41],  -- %52
      .pure .or32 [1, 0],  -- %53
      .pure (.const64 0x0#64) [],  -- %54
      .pure .or64 [0, 43],  -- %55
      .pure (.const32 0x0#32) [],  -- %56
      .pure .trunc64to32 [44],  -- %57
      .pure .or32 [1, 0],  -- %58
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
      .pure .trunc64to32 [53],  -- %71
      .pure (.const32 0x27#32) [],  -- %72
      .pure .sub32 [1, 0],  -- %73
      .pure .subFlags32 [2, 1],  -- %74
      .pure (.allocaAddr 0 136) [],  -- %75
      .pure (.const64 0xfffffffffffffff0#64) [],  -- %76
      .pure .add64 [1, 0],  -- %77
      .pure .trunc64to32 [59],  -- %78
      .store .W32 1 0,  -- effect
      .pure .zext32to64 [17],  -- %79
      .pure .zext32to64 [21],  -- %80
      .pure .zext32to64 [35],  -- %81
      .pure .zext32to64 [14],  -- %82
      .pure .zext32to64 [12],  -- %83
      .pure .zext32to64 [19],  -- %84
      .pure .zext32to64 [55],  -- %85
      .pure .zext32to64 [35],  -- %86
      .pure .zext32to64 [33],  -- %87
      .pure .zext32to64 [17],  -- %88
      .pure .zext32to64 [21],  -- %89
      .pure .zext32to64 [25],  -- %90
      .pure .zext32to64 [29],  -- %91
      .pure .zext32to64 [33],  -- %92
      .pure .zext32to64 [39],  -- %93
      .pure .zext32to64 [43],  -- %94
      .pure .zext32to64 [49],  -- %95
      .pure .zext32to64 [66]  -- %96
    ],
    term := .condBr (.flags .NE 22) 123 [77, 76, 17, 16, 65, 15, 14, 13, 41, 12, 75, 11, 49, 10, 9, 54, 73] 34 [8, 7, 6, 5, 4, 41, 3, 2, 49, 1, 54, 65, 0, 74, 76, 77, 73, 75] }

theorem decompress_blk33_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_33 decompress_blk_33 = true := by
  decide +kernel

theorem decompress_blk33_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 33 decompress_blk_33 == some decompress_ir_33) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_34 : List (BitVec 8) :=
  [0xf1#8, 0x03#8, 0x1b#8, 0x2a#8, 0xf5#8, 0x03#8, 0x18#8, 0x2a#8, 0xf2#8, 0x03#8, 0x0f#8, 0x2a#8, 0xfb#8, 0x03#8, 0x19#8, 0x2a#8, 0xf0#8, 0x03#8, 0x13#8, 0x2a#8, 0xe2#8, 0x03#8, 0x1c#8, 0xaa#8, 0xeb#8, 0x03#8, 0x14#8, 0x2a#8, 0xfc#8, 0x03#8, 0x0e#8, 0x2a#8, 0xf9#8, 0x03#8, 0x17#8, 0xaa#8, 0xaf#8, 0xd3#8, 0x7a#8, 0x29#8, 0xf7#8, 0x03#8, 0x05#8, 0x2a#8, 0xe5#8, 0x03#8, 0x04#8, 0xaa#8, 0xe4#8, 0x03#8, 0x06#8, 0xaa#8, 0xb3#8, 0x1b#8, 0x7c#8, 0xa9#8, 0xf8#8, 0x03#8, 0x01#8, 0x2a#8, 0xae#8, 0x07#8, 0x7e#8, 0xa9#8, 0x08#8, 0x24#8, 0x40#8, 0xb9#8, 0xa7#8, 0x03#8, 0x5f#8, 0xb8#8, 0xa3#8, 0x83#8, 0x1b#8, 0xb8#8, 0xe3#8, 0x03#8, 0x1a#8, 0x2a#8, 0x06#8, 0x08#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_34 : FnMachBlock :=
  { startOff := 844,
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
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) },
      { inst := .ldr .W32 .W32 false (.gpr 7#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff0#64) },
      { inst := .str .W32 (.gpr 3#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffb8#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 3#5) (.xzr) (.gpr 26#5) .LSL 0 }
    ],
    term := some { inst := .b 0x2018#64 } }

-- Block 34 (%0=x27, %1=x24, %2=x15, %3=x25, %4=x19, %5=x28, %6=x20, %7=x14, %8=x23, %9=x5, %10=x4, %11=x6, %12=x1, %13=x0, %14=x3, %15=x26, %16=x22, %17=x30)
@[expose] def decompress_ir_34 : BasicBlock :=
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
      .pure (.const64 0x24#64) [],  -- %70
      .pure .add64 [57, 0],  -- %71
      .load .W32 false false 0,  -- %72
      .pure (.allocaAddr 0 136) [],  -- %73
      .pure (.const64 0xfffffffffffffff0#64) [],  -- %74
      .pure .add64 [1, 0],  -- %75
      .load .W32 false false 0,  -- %76
      .pure (.allocaAddr 0 136) [],  -- %77
      .pure (.const64 0xffffffffffffffb8#64) [],  -- %78
      .pure .add64 [1, 0],  -- %79
      .pure .trunc64to32 [65],  -- %80
      .store .W32 1 0,  -- effect
      .pure (.const32 0x0#32) [],  -- %81
      .pure .trunc64to32 [66],  -- %82
      .pure .or32 [1, 0],  -- %83
      .pure .zext32to64 [7],  -- %84
      .pure .zext32to64 [47],  -- %85
      .pure .zext32to64 [13],  -- %86
      .pure .zext32to64 [22],  -- %87
      .pure .zext32to64 [58],  -- %88
      .pure .zext32to64 [5],  -- %89
      .pure .zext32to64 [40],  -- %90
      .pure .zext32to64 [43],  -- %91
      .pure .zext32to64 [65],  -- %92
      .pure .zext32to64 [69],  -- %93
      .pure .zext32to64 [53],  -- %94
      .pure .zext32to64 [74],  -- %95
      .pure .zext32to64 [43],  -- %96
      .pure .zext32to64 [64]  -- %97
    ],
    term := .jump 372 [13, 12, 11, 84, 10, 9, 41, 8, 55, 81, 36, 80, 7, 6, 37, 5, 63, 4, 3, 43, 2, 1, 0, 29, 28] }

theorem decompress_blk34_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_34 decompress_blk_34 = true := by
  decide +kernel

theorem decompress_blk34_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 34 decompress_blk_34 == some decompress_ir_34) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_35 : List (BitVec 8) :=
  [0x1f#8, 0xa5#8, 0x00#8, 0x71#8, 0xed#8, 0x17#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_35 : FnMachBlock :=
  { startOff := 928,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 41#12 false }
    ],
    term := some { inst := .bCond .LE 0x2fc#64 } }

-- Block 35 (%0=x8, %1=x0, %2=x27, %3=x19, %4=x6, %5=x24, %6=x4, %7=x15, %8=x20, %9=x5, %10=x23, %11=x25, %12=x28, %13=x11, %14=x2, %15=x16, %16=x18, %17=x21, %18=x17, %19=x7, %20=x1, %21=x14, %22=x3, %23=x26, %24=x30, %25=x22)
@[expose] def decompress_ir_35 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [25],  -- %26
      .pure (.const32 0x29#32) [],  -- %27
      .pure .sub32 [1, 0],  -- %28
      .pure .subFlags32 [2, 1]  -- %29
    ],
    term := .condBr (.flags .LE 0) 66 [29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] 36 [29, 28, 7, 6, 10, 16, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 15, 14, 27, 13, 12, 11, 5, 4, 8, 9] }

theorem decompress_blk35_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_35 decompress_blk_35 = true := by
  decide +kernel

theorem decompress_blk35_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 35 decompress_blk_35 == some decompress_ir_35) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_36 : List (BitVec 8) :=
  [0x1f#8, 0xa9#8, 0x00#8, 0x71#8, 0x00#8, 0x36#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_36 : FnMachBlock :=
  { startOff := 936,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 42#12 false }
    ],
    term := some { inst := .bCond .EQ 0x6c0#64 } }

-- Block 36 (%0=x8, %1=x0, %2=x3, %3=x26, %4=x7, %5=x11, %6=x19, %7=x6, %8=x24, %9=x4, %10=x15, %11=x20, %12=x5, %13=x23, %14=x25, %15=x28, %16=x2, %17=x16, %18=x27, %19=x18, %20=x21, %21=x17, %22=x30, %23=x22, %24=x14, %25=x1)
@[expose] def decompress_ir_36 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [25],  -- %26
      .pure (.const32 0x2a#32) [],  -- %27
      .pure .sub32 [1, 0],  -- %28
      .pure .subFlags32 [2, 1]  -- %29
    ],
    term := .condBr (.flags .EQ 0) 111 [28, 27, 26, 25, 24, 6, 22, 7, 18, 19, 23, 10, 13, 9, 14, 17, 8, 16, 12, 11, 21, 5, 20, 15, 4] 37 [29, 28, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 24, 13, 12, 11, 10, 9, 8, 25, 26, 27, 7, 6, 5, 4] }

theorem decompress_blk36_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_36 decompress_blk_36 = true := by
  decide +kernel

theorem decompress_blk36_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 36 decompress_blk_36 == some decompress_ir_36) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_37 : List (BitVec 8) :=
  [0x1f#8, 0xad#8, 0x00#8, 0x71#8, 0xa0#8, 0x30#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_37 : FnMachBlock :=
  { startOff := 944,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 43#12 false }
    ],
    term := some { inst := .bCond .EQ 0x614#64 } }

-- Block 37 (%0=x8, %1=x0, %2=x19, %3=x6, %4=x24, %5=x4, %6=x15, %7=x20, %8=x5, %9=x23, %10=x25, %11=x28, %12=x11, %13=x2, %14=x16, %15=x27, %16=x18, %17=x21, %18=x17, %19=x7, %20=x26, %21=x3, %22=x30, %23=x22, %24=x14, %25=x1)
@[expose] def decompress_ir_37 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [25],  -- %26
      .pure (.const32 0x2b#32) [],  -- %27
      .pure .sub32 [1, 0],  -- %28
      .pure .subFlags32 [2, 1]  -- %29
    ],
    term := .condBr (.flags .EQ 0) 96 [28, 8, 13, 19, 16, 12, 7, 25, 15, 11, 9, 10, 17, 23, 22, 27, 26, 24, 21, 20, 18, 14, 6, 5, 4] 38 [27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 29, 10, 9, 8, 7, 28, 6] }

theorem decompress_blk37_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_37 decompress_blk_37 = true := by
  decide +kernel

theorem decompress_blk37_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 37 decompress_blk_37 == some decompress_ir_37) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_38 : List (BitVec 8) :=
  [0xb3#8, 0x1b#8, 0x3c#8, 0xa9#8, 0xe1#8, 0x03#8, 0x18#8, 0x2a#8, 0xe6#8, 0x03#8, 0x04#8, 0xaa#8, 0xaf#8, 0xd3#8, 0x3a#8, 0x29#8, 0xe4#8, 0x03#8, 0x05#8, 0xaa#8, 0xe5#8, 0x03#8, 0x17#8, 0x2a#8, 0xf7#8, 0x03#8, 0x19#8, 0xaa#8, 0xee#8, 0x03#8, 0x1c#8, 0x2a#8, 0xf4#8, 0x03#8, 0x0b#8, 0x2a#8, 0xfc#8, 0x03#8, 0x02#8, 0xaa#8, 0xf3#8, 0x03#8, 0x10#8, 0x2a#8, 0xf9#8, 0x03#8, 0x1b#8, 0x2a#8, 0xef#8, 0x03#8, 0x12#8, 0x2a#8, 0xf8#8, 0x03#8, 0x15#8, 0x2a#8, 0xfb#8, 0x03#8, 0x11#8, 0x2a#8, 0x1f#8, 0xb1#8, 0x00#8, 0x71#8, 0xa7#8, 0x03#8, 0x1f#8, 0xb8#8, 0x41#8, 0x38#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_38 : FnMachBlock :=
  { startOff := 952,
    insts := [
      { inst := .stp .W64 (.gpr 19#5) (.gpr 6#5) (.Offset (.gpr 29#5) 0xffffffffffffffc0#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 1#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 6#5) (.xzr) (.gpr 4#5) .LSL 0 },
      { inst := .stp .W32 (.gpr 15#5) (.gpr 20#5) (.Offset (.gpr 29#5) 0xffffffffffffffd4#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 4#5) (.xzr) (.gpr 5#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 5#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 23#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 14#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 20#5) (.xzr) (.gpr 11#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 28#5) (.xzr) (.gpr 2#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 19#5) (.xzr) (.gpr 16#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 25#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 15#5) (.xzr) (.gpr 18#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 24#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 27#5) (.xzr) (.gpr 17#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 44#12 false },
      { inst := .str .W32 (.gpr 7#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff0#64) }
    ],
    term := some { inst := .bCond .NE 0x708#64 } }

-- Block 38 (%0=x19, %1=x6, %2=x24, %3=x4, %4=x15, %5=x20, %6=x5, %7=x23, %8=x25, %9=x28, %10=x11, %11=x2, %12=x16, %13=x27, %14=x18, %15=x21, %16=x17, %17=x8, %18=x7, %19=x26, %20=x3, %21=x30, %22=x0, %23=x22)
@[expose] def decompress_ir_38 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 136) [],  -- %24
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %25
      .pure .add64 [1, 0],  -- %26
      .storePair64 0 26 25,  -- effect
      .pure (.const32 0x0#32) [],  -- %27
      .pure .trunc64to32 [25],  -- %28
      .pure .or32 [1, 0],  -- %29
      .pure (.const64 0x0#64) [],  -- %30
      .pure .or64 [0, 27],  -- %31
      .pure .trunc64to32 [27],  -- %32
      .pure .zext32to64 [0],  -- %33
      .pure .trunc64to32 [28],  -- %34
      .pure .zext32to64 [0],  -- %35
      .pure (.shl64Imm 32) [0],  -- %36
      .pure .or64 [3, 0],  -- %37
      .pure (.allocaAddr 0 136) [],  -- %38
      .pure (.const64 0xffffffffffffffd4#64) [],  -- %39
      .pure .add64 [1, 0],  -- %40
      .store .X64 0 3,  -- effect
      .pure (.const64 0x0#64) [],  -- %41
      .pure .or64 [0, 35],  -- %42
      .pure (.const32 0x0#32) [],  -- %43
      .pure .trunc64to32 [36],  -- %44
      .pure .or32 [1, 0],  -- %45
      .pure (.const64 0x0#64) [],  -- %46
      .pure .or64 [0, 38],  -- %47
      .pure (.const32 0x0#32) [],  -- %48
      .pure .trunc64to32 [39],  -- %49
      .pure .or32 [1, 0],  -- %50
      .pure (.const32 0x0#32) [],  -- %51
      .pure .trunc64to32 [41],  -- %52
      .pure .or32 [1, 0],  -- %53
      .pure (.const64 0x0#64) [],  -- %54
      .pure .or64 [0, 43],  -- %55
      .pure (.const32 0x0#32) [],  -- %56
      .pure .trunc64to32 [44],  -- %57
      .pure .or32 [1, 0],  -- %58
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
      .pure .trunc64to32 [53],  -- %71
      .pure (.const32 0x2c#32) [],  -- %72
      .pure .sub32 [1, 0],  -- %73
      .pure .subFlags32 [2, 1],  -- %74
      .pure (.allocaAddr 0 136) [],  -- %75
      .pure (.const64 0xfffffffffffffff0#64) [],  -- %76
      .pure .add64 [1, 0],  -- %77
      .pure .trunc64to32 [59],  -- %78
      .store .W32 1 0,  -- effect
      .pure .zext32to64 [17],  -- %79
      .pure .zext32to64 [21],  -- %80
      .pure .zext32to64 [35],  -- %81
      .pure .zext32to64 [14],  -- %82
      .pure .zext32to64 [12],  -- %83
      .pure .zext32to64 [19],  -- %84
      .pure .zext32to64 [55],  -- %85
      .pure .zext32to64 [35],  -- %86
      .pure .zext32to64 [33],  -- %87
      .pure .zext32to64 [17],  -- %88
      .pure .zext32to64 [21],  -- %89
      .pure .zext32to64 [25],  -- %90
      .pure .zext32to64 [29],  -- %91
      .pure .zext32to64 [33],  -- %92
      .pure .zext32to64 [39],  -- %93
      .pure .zext32to64 [43],  -- %94
      .pure .zext32to64 [49],  -- %95
      .pure .zext32to64 [66]  -- %96
    ],
    term := .condBr (.flags .NE 22) 123 [77, 76, 17, 16, 65, 15, 14, 13, 41, 12, 75, 11, 49, 10, 9, 54, 73] 39 [74, 76, 77, 8, 7, 6, 5, 4, 41, 3, 2, 49, 1, 54, 65, 0, 73, 75] }

theorem decompress_blk38_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_38 decompress_blk_38 = true := by
  decide +kernel

theorem decompress_blk38_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 38 decompress_blk_38 == some decompress_ir_38) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_39 : List (BitVec 8) :=
  [0x08#8, 0x24#8, 0x40#8, 0xb9#8, 0xe0#8, 0x03#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_39 : FnMachBlock :=
  { startOff := 1024,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) }
    ],
    term := some { inst := .b 0xf80#64 } }

-- Block 39 (%0=x0, %1=x3, %2=x26, %3=x27, %4=x24, %5=x15, %6=x25, %7=x19, %8=x28, %9=x20, %10=x14, %11=x23, %12=x5, %13=x4, %14=x6, %15=x1, %16=x22, %17=x30)
@[expose] def decompress_ir_39 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x24#64) [],  -- %18
      .pure .add64 [18, 0],  -- %19
      .load .W32 false false 0,  -- %20
      .pure .zext32to64 [0]  -- %21
    ],
    term := .jump 200 [20, 19, 0, 21, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk39_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_39 decompress_blk_39 = true := by
  decide +kernel

theorem decompress_blk39_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 39 decompress_blk_39 == some decompress_ir_39) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_40 : List (BitVec 8) :=
  [0x1f#8, 0x41#8, 0x00#8, 0x71#8, 0x6d#8, 0x1b#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_40 : FnMachBlock :=
  { startOff := 1032,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 16#12 false }
    ],
    term := some { inst := .bCond .LE 0x36c#64 } }

-- Block 40 (%0=x8, %1=x0, %2=x24, %3=x4, %4=x5, %5=x23, %6=x25, %7=x28, %8=x11, %9=x2, %10=x16, %11=x27, %12=x18, %13=x21, %14=x17, %15=x26, %16=x7, %17=x3, %18=x30, %19=x22, %20=x6, %21=x20, %22=x15, %23=x19, %24=x14, %25=x1)
@[expose] def decompress_ir_40 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [25],  -- %26
      .pure (.const32 0x10#32) [],  -- %27
      .pure .sub32 [1, 0],  -- %28
      .pure .subFlags32 [2, 1]  -- %29
    ],
    term := .condBr (.flags .LE 0) 75 [29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 12, 11, 13, 10, 9, 8, 7, 6, 5, 4] 41 [29, 28, 14, 13, 21, 27, 26, 25, 24, 23, 22, 20, 19, 18, 17, 16, 15, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk40_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_40 decompress_blk_40 = true := by
  decide +kernel

theorem decompress_blk40_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 40 decompress_blk_40 == some decompress_ir_40) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_41 : List (BitVec 8) :=
  [0x1f#8, 0x45#8, 0x00#8, 0x71#8, 0x40#8, 0x36#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_41 : FnMachBlock :=
  { startOff := 1040,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 17#12 false }
    ],
    term := some { inst := .bCond .EQ 0x6c8#64 } }

-- Block 41 (%0=x8, %1=x0, %2=x26, %3=x7, %4=x11, %5=x24, %6=x4, %7=x5, %8=x23, %9=x25, %10=x28, %11=x2, %12=x16, %13=x27, %14=x18, %15=x21, %16=x17, %17=x3, %18=x30, %19=x22, %20=x6, %21=x20, %22=x15, %23=x19, %24=x14, %25=x1)
@[expose] def decompress_ir_41 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [25],  -- %26
      .pure (.const32 0x11#32) [],  -- %27
      .pure .sub32 [1, 0],  -- %28
      .pure .subFlags32 [2, 1]  -- %29
    ],
    term := .condBr (.flags .EQ 0) 121 [28, 27, 26, 25, 10, 9, 11, 8, 7, 6, 15, 18, 12, 14, 19, 22, 13, 21, 17, 16, 24, 5, 23, 20, 4] 42 [29, 28, 24, 23, 22, 21, 20, 19, 25, 18, 17, 16, 15, 14, 13, 27, 12, 11, 26, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk41_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_41 decompress_blk_41 = true := by
  decide +kernel

theorem decompress_blk41_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 41 decompress_blk_41 == some decompress_ir_41) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_42 : List (BitVec 8) :=
  [0x1f#8, 0x49#8, 0x00#8, 0x71#8, 0x40#8, 0x32#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_42 : FnMachBlock :=
  { startOff := 1048,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 18#12 false }
    ],
    term := some { inst := .bCond .EQ 0x648#64 } }

-- Block 42 (%0=x8, %1=x0, %2=x24, %3=x4, %4=x5, %5=x23, %6=x25, %7=x28, %8=x11, %9=x2, %10=x16, %11=x27, %12=x18, %13=x21, %14=x17, %15=x26, %16=x3, %17=x30, %18=x7, %19=x22, %20=x6, %21=x20, %22=x15, %23=x19, %24=x14, %25=x1)
@[expose] def decompress_ir_42 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [25],  -- %26
      .pure (.const32 0x12#32) [],  -- %27
      .pure .sub32 [1, 0],  -- %28
      .pure .subFlags32 [2, 1]  -- %29
    ],
    term := .condBr (.flags .EQ 0) 110 [28, 13, 17, 23, 20, 16, 12, 27, 19, 15, 14, 11, 21, 26, 25, 24, 22, 18, 10, 9, 8, 7, 6, 5, 4] 43 [27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 29, 14, 13, 12, 28, 10, 11] }

theorem decompress_blk42_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_42 decompress_blk_42 = true := by
  decide +kernel

theorem decompress_blk42_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 42 decompress_blk_42 == some decompress_ir_42) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_43 : List (BitVec 8) :=
  [0xe1#8, 0x03#8, 0x18#8, 0x2a#8, 0xe6#8, 0x03#8, 0x04#8, 0xaa#8, 0xe4#8, 0x03#8, 0x05#8, 0xaa#8, 0xe5#8, 0x03#8, 0x17#8, 0x2a#8, 0xf7#8, 0x03#8, 0x19#8, 0xaa#8, 0xee#8, 0x03#8, 0x1c#8, 0x2a#8, 0xf4#8, 0x03#8, 0x0b#8, 0x2a#8, 0xfc#8, 0x03#8, 0x02#8, 0xaa#8, 0xf3#8, 0x03#8, 0x10#8, 0x2a#8, 0xf9#8, 0x03#8, 0x1b#8, 0x2a#8, 0xef#8, 0x03#8, 0x12#8, 0x2a#8, 0xf8#8, 0x03#8, 0x15#8, 0x2a#8, 0xfb#8, 0x03#8, 0x11#8, 0x2a#8, 0x1f#8, 0x4d#8, 0x00#8, 0x71#8, 0x61#8, 0x35#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_43 : FnMachBlock :=
  { startOff := 1056,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 1#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 6#5) (.xzr) (.gpr 4#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 4#5) (.xzr) (.gpr 5#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 5#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 23#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 14#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 20#5) (.xzr) (.gpr 11#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 28#5) (.xzr) (.gpr 2#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 19#5) (.xzr) (.gpr 16#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 25#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 15#5) (.xzr) (.gpr 18#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 24#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 27#5) (.xzr) (.gpr 17#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 19#12 false }
    ],
    term := some { inst := .bCond .NE 0x6ac#64 } }

-- Block 43 (%0=x24, %1=x4, %2=x5, %3=x23, %4=x25, %5=x28, %6=x11, %7=x2, %8=x16, %9=x27, %10=x18, %11=x21, %12=x17, %13=x8, %14=x26, %15=x3, %16=x30, %17=x0, %18=x22, %19=x7)
@[expose] def decompress_ir_43 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %20
      .pure .trunc64to32 [20],  -- %21
      .pure .or32 [1, 0],  -- %22
      .pure (.const64 0x0#64) [],  -- %23
      .pure .or64 [0, 22],  -- %24
      .pure (.const64 0x0#64) [],  -- %25
      .pure .or64 [0, 23],  -- %26
      .pure (.const32 0x0#32) [],  -- %27
      .pure .trunc64to32 [24],  -- %28
      .pure .or32 [1, 0],  -- %29
      .pure (.const64 0x0#64) [],  -- %30
      .pure .or64 [0, 26],  -- %31
      .pure (.const32 0x0#32) [],  -- %32
      .pure .trunc64to32 [27],  -- %33
      .pure .or32 [1, 0],  -- %34
      .pure (.const32 0x0#32) [],  -- %35
      .pure .trunc64to32 [29],  -- %36
      .pure .or32 [1, 0],  -- %37
      .pure (.const64 0x0#64) [],  -- %38
      .pure .or64 [0, 31],  -- %39
      .pure (.const32 0x0#32) [],  -- %40
      .pure .trunc64to32 [32],  -- %41
      .pure .or32 [1, 0],  -- %42
      .pure (.const32 0x0#32) [],  -- %43
      .pure .trunc64to32 [34],  -- %44
      .pure .or32 [1, 0],  -- %45
      .pure (.const32 0x0#32) [],  -- %46
      .pure .trunc64to32 [36],  -- %47
      .pure .or32 [1, 0],  -- %48
      .pure (.const32 0x0#32) [],  -- %49
      .pure .trunc64to32 [38],  -- %50
      .pure .or32 [1, 0],  -- %51
      .pure (.const32 0x0#32) [],  -- %52
      .pure .trunc64to32 [40],  -- %53
      .pure .or32 [1, 0],  -- %54
      .pure .trunc64to32 [41],  -- %55
      .pure (.const32 0x13#32) [],  -- %56
      .pure .sub32 [1, 0],  -- %57
      .pure .subFlags32 [2, 1],  -- %58
      .pure .zext32to64 [13],  -- %59
      .pure .zext32to64 [17],  -- %60
      .pure .zext32to64 [31],  -- %61
      .pure .zext32to64 [10],  -- %62
      .pure .zext32to64 [8],  -- %63
      .pure .zext32to64 [15],  -- %64
      .pure .zext32to64 [42],  -- %65
      .pure .zext32to64 [31],  -- %66
      .pure .zext32to64 [29],  -- %67
      .pure .zext32to64 [13],  -- %68
      .pure .zext32to64 [17],  -- %69
      .pure .zext32to64 [24],  -- %70
      .pure .zext32to64 [22],  -- %71
      .pure .zext32to64 [49],  -- %72
      .pure .zext32to64 [30],  -- %73
      .pure .zext32to64 [44],  -- %74
      .pure .zext32to64 [40],  -- %75
      .pure .zext32to64 [38]  -- %76
    ],
    term := .condBr (.flags .NE 18) 123 [62, 61, 17, 16, 52, 15, 14, 13, 37, 12, 60, 11, 45, 10, 9, 50, 58] 44 [59, 8, 7, 6, 5, 4, 37, 3, 52, 2, 61, 60, 45, 1, 0, 50, 57, 58, 62] }

theorem decompress_blk43_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_43 decompress_blk_43 = true := by
  decide +kernel

theorem decompress_blk43_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 43 decompress_blk_43 == some decompress_ir_43) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_44 : List (BitVec 8) :=
  [0x08#8, 0x24#8, 0x40#8, 0xb9#8, 0x08#8, 0x06#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_44 : FnMachBlock :=
  { startOff := 1116,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) }
    ],
    term := some { inst := .b 0x1820#64 } }

-- Block 44 (%0=x0, %1=x27, %2=x24, %3=x25, %4=x15, %5=x1, %6=x28, %7=x19, %8=x6, %9=x5, %10=x3, %11=x30, %12=x23, %13=x14, %14=x20, %15=x4, %16=x7, %17=x22, %18=x26)
@[expose] def decompress_ir_44 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x24#64) [],  -- %19
      .pure .add64 [19, 0],  -- %20
      .load .W32 false false 0,  -- %21
      .pure .zext32to64 [0]  -- %22
    ],
    term := .jump 288 [0, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk44_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_44 decompress_blk_44 = true := by
  decide +kernel

theorem decompress_blk44_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 44 decompress_blk_44 == some decompress_ir_44) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_45 : List (BitVec 8) :=
  [0x1f#8, 0x69#8, 0x00#8, 0x71#8, 0xed#8, 0x1a#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_45 : FnMachBlock :=
  { startOff := 1124,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 26#12 false }
    ],
    term := some { inst := .bCond .LE 0x35c#64 } }

-- Block 45 (%0=x8, %1=x24, %2=x4, %3=x5, %4=x23, %5=x25, %6=x28, %7=x11, %8=x2, %9=x16, %10=x27, %11=x18, %12=x21, %13=x17, %14=x0, %15=x3, %16=x26, %17=x7, %18=x30, %19=x22, %20=x6, %21=x20, %22=x15, %23=x19, %24=x14, %25=x1)
@[expose] def decompress_ir_45 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [25],  -- %26
      .pure (.const32 0x1a#32) [],  -- %27
      .pure .sub32 [1, 0],  -- %28
      .pure .subFlags32 [2, 1]  -- %29
    ],
    term := .condBr (.flags .LE 0) 78 [28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 29, 15, 13, 14, 11, 10] 46 [29, 15, 14, 13, 12, 22, 28, 27, 26, 25, 24, 23, 21, 20, 19, 18, 17, 16, 7, 9, 6, 4, 8, 5, 11, 10] }

theorem decompress_blk45_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_45 decompress_blk_45 = true := by
  decide +kernel

theorem decompress_blk45_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 45 decompress_blk_45 == some decompress_ir_45) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_46 : List (BitVec 8) :=
  [0x1f#8, 0x6d#8, 0x00#8, 0x71#8, 0xe0#8, 0x33#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_46 : FnMachBlock :=
  { startOff := 1132,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 27#12 false }
    ],
    term := some { inst := .bCond .EQ 0x67c#64 } }

-- Block 46 (%0=x8, %1=x0, %2=x3, %3=x26, %4=x7, %5=x11, %6=x24, %7=x4, %8=x5, %9=x23, %10=x25, %11=x28, %12=x2, %13=x16, %14=x27, %15=x18, %16=x21, %17=x17, %18=x15, %19=x6, %20=x19, %21=x1, %22=x20, %23=x14, %24=x30, %25=x22)
@[expose] def decompress_ir_46 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [25],  -- %26
      .pure (.const32 0x1b#32) [],  -- %27
      .pure .sub32 [1, 0],  -- %28
      .pure .subFlags32 [2, 1]  -- %29
    ],
    term := .condBr (.flags .EQ 0) 122 [28, 27, 26, 25, 24, 23, 13, 14, 19, 15, 12, 7, 18, 20, 17, 16, 4, 10, 5, 11, 9, 21, 6, 22, 8] 47 [29, 28, 23, 22, 21, 20, 19, 18, 24, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 27, 26, 25, 4] }

theorem decompress_blk46_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_46 decompress_blk_46 = true := by
  decide +kernel

theorem decompress_blk46_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 46 decompress_blk_46 == some decompress_ir_46) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_47 : List (BitVec 8) :=
  [0x1f#8, 0x71#8, 0x00#8, 0x71#8, 0x00#8, 0x55#8, 0x01#8, 0x54#8]

@[expose] def decompress_blk_47 : FnMachBlock :=
  { startOff := 1140,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 28#12 false }
    ],
    term := some { inst := .bCond .EQ 0x2aa0#64 } }

-- Block 47 (%0=x8, %1=x0, %2=x24, %3=x4, %4=x5, %5=x23, %6=x25, %7=x28, %8=x11, %9=x2, %10=x16, %11=x27, %12=x18, %13=x21, %14=x17, %15=x15, %16=x6, %17=x19, %18=x1, %19=x20, %20=x14, %21=x30, %22=x3, %23=x26, %24=x7, %25=x22)
@[expose] def decompress_ir_47 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [25],  -- %26
      .pure (.const32 0x1c#32) [],  -- %27
      .pure .sub32 [1, 0],  -- %28
      .pure .subFlags32 [2, 1]  -- %29
    ],
    term := .condBr (.flags .EQ 0) 479 [28, 15, 14, 26, 13, 12, 11, 10, 25, 9, 24, 22, 17, 23, 20, 16, 8, 27, 19, 7, 6, 5, 21, 18, 4] 48 [27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 29, 6, 7, 8, 4, 28] }

theorem decompress_blk47_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_47 decompress_blk_47 = true := by
  decide +kernel

theorem decompress_blk47_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 47 decompress_blk_47 == some decompress_ir_47) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_48 : List (BitVec 8) :=
  [0xe1#8, 0x03#8, 0x18#8, 0x2a#8, 0xe6#8, 0x03#8, 0x04#8, 0xaa#8, 0xe4#8, 0x03#8, 0x05#8, 0xaa#8, 0xe5#8, 0x03#8, 0x17#8, 0x2a#8, 0xf7#8, 0x03#8, 0x19#8, 0xaa#8, 0xee#8, 0x03#8, 0x1c#8, 0x2a#8, 0xf4#8, 0x03#8, 0x0b#8, 0x2a#8, 0xfc#8, 0x03#8, 0x02#8, 0xaa#8, 0xf3#8, 0x03#8, 0x10#8, 0x2a#8, 0xf9#8, 0x03#8, 0x1b#8, 0x2a#8, 0xef#8, 0x03#8, 0x12#8, 0x2a#8, 0xf8#8, 0x03#8, 0x15#8, 0x2a#8, 0xfb#8, 0x03#8, 0x11#8, 0x2a#8, 0x1f#8, 0x75#8, 0x00#8, 0x71#8, 0x81#8, 0x32#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_48 : FnMachBlock :=
  { startOff := 1148,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 1#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 6#5) (.xzr) (.gpr 4#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 4#5) (.xzr) (.gpr 5#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 5#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 23#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 14#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 20#5) (.xzr) (.gpr 11#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 28#5) (.xzr) (.gpr 2#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 19#5) (.xzr) (.gpr 16#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 25#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 15#5) (.xzr) (.gpr 18#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 24#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 27#5) (.xzr) (.gpr 17#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 29#12 false }
    ],
    term := some { inst := .bCond .NE 0x650#64 } }

-- Block 48 (%0=x24, %1=x4, %2=x5, %3=x23, %4=x25, %5=x28, %6=x11, %7=x2, %8=x16, %9=x27, %10=x18, %11=x21, %12=x17, %13=x8, %14=x26, %15=x3, %16=x30, %17=x22, %18=x0)
@[expose] def decompress_ir_48 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %19
      .pure .trunc64to32 [19],  -- %20
      .pure .or32 [1, 0],  -- %21
      .pure (.const64 0x0#64) [],  -- %22
      .pure .or64 [0, 21],  -- %23
      .pure (.const64 0x0#64) [],  -- %24
      .pure .or64 [0, 22],  -- %25
      .pure (.const32 0x0#32) [],  -- %26
      .pure .trunc64to32 [23],  -- %27
      .pure .or32 [1, 0],  -- %28
      .pure (.const64 0x0#64) [],  -- %29
      .pure .or64 [0, 25],  -- %30
      .pure (.const32 0x0#32) [],  -- %31
      .pure .trunc64to32 [26],  -- %32
      .pure .or32 [1, 0],  -- %33
      .pure (.const32 0x0#32) [],  -- %34
      .pure .trunc64to32 [28],  -- %35
      .pure .or32 [1, 0],  -- %36
      .pure (.const64 0x0#64) [],  -- %37
      .pure .or64 [0, 30],  -- %38
      .pure (.const32 0x0#32) [],  -- %39
      .pure .trunc64to32 [31],  -- %40
      .pure .or32 [1, 0],  -- %41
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
      .pure .trunc64to32 [40],  -- %54
      .pure (.const32 0x1d#32) [],  -- %55
      .pure .sub32 [1, 0],  -- %56
      .pure .subFlags32 [2, 1],  -- %57
      .pure .zext32to64 [13],  -- %58
      .pure .zext32to64 [17],  -- %59
      .pure .zext32to64 [31],  -- %60
      .pure .zext32to64 [10],  -- %61
      .pure .zext32to64 [8],  -- %62
      .pure .zext32to64 [15],  -- %63
      .pure .zext32to64 [42],  -- %64
      .pure .zext32to64 [31],  -- %65
      .pure .zext32to64 [29],  -- %66
      .pure .zext32to64 [25],  -- %67
      .pure .zext32to64 [20],  -- %68
      .pure .zext32to64 [35],  -- %69
      .pure .zext32to64 [48],  -- %70
      .pure .zext32to64 [42],  -- %71
      .pure .zext32to64 [35],  -- %72
      .pure .zext32to64 [22],  -- %73
      .pure .zext32to64 [20],  -- %74
      .pure .zext32to64 [30]  -- %75
    ],
    term := .condBr (.flags .NE 18) 123 [61, 60, 17, 16, 52, 15, 14, 13, 37, 12, 59, 11, 45, 10, 9, 50, 58] 49 [8, 7, 61, 6, 5, 45, 37, 4, 50, 52, 57, 3, 2, 1, 0, 59, 58, 60] }

theorem decompress_blk48_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_48 decompress_blk_48 = true := by
  decide +kernel

theorem decompress_blk48_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 48 decompress_blk_48 == some decompress_ir_48) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_49 : List (BitVec 8) :=
  [0xf3#8, 0x33#8, 0x00#8, 0xb9#8, 0xf5#8, 0x03#8, 0x0f#8, 0x2a#8, 0xea#8, 0x03#8, 0x1a#8, 0x2a#8, 0xaf#8, 0xcf#8, 0x7a#8, 0x29#8, 0xfa#8, 0x03#8, 0x0e#8, 0x2a#8, 0xae#8, 0x03#8, 0x5e#8, 0xf8#8, 0xb2#8, 0x83#8, 0x5c#8, 0xf8#8, 0xe1#8, 0x53#8, 0x00#8, 0xb9#8, 0xf7#8, 0x1f#8, 0x00#8, 0xf9#8, 0xfc#8, 0x13#8, 0x00#8, 0xf9#8, 0xfc#8, 0x03#8, 0x05#8, 0x2a#8, 0xe5#8, 0x03#8, 0x04#8, 0xaa#8, 0xe4#8, 0x03#8, 0x06#8, 0xaa#8, 0xdb#8, 0x07#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_49 : FnMachBlock :=
  { startOff := 1208,
    insts := [
      { inst := .str .W32 (.gpr 19#5) (.Offset (.sp) 0x30#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 21#5) (.xzr) (.gpr 15#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 10#5) (.xzr) (.gpr 26#5) .LSL 0 },
      { inst := .ldp .W32 false (.gpr 15#5) (.gpr 19#5) (.Offset (.gpr 29#5) 0xffffffffffffffd4#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 26#5) (.xzr) (.gpr 14#5) .LSL 0 },
      { inst := .ldr .W64 .X64 false (.gpr 14#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffe0#64) },
      { inst := .ldr .W64 .X64 false (.gpr 18#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffc8#64) },
      { inst := .str .W32 (.gpr 1#5) (.Offset (.sp) 0x50#64) },
      { inst := .str .X64 (.gpr 23#5) (.Offset (.sp) 0x38#64) },
      { inst := .str .X64 (.gpr 28#5) (.Offset (.sp) 0x20#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 28#5) (.xzr) (.gpr 5#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 5#5) (.xzr) (.gpr 4#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 4#5) (.xzr) (.gpr 6#5) .LSL 0 }
    ],
    term := some { inst := .b 0x1f6c#64 } }

-- Block 49 (%0=x19, %1=x15, %2=x26, %3=x14, %4=x1, %5=x23, %6=x28, %7=x5, %8=x4, %9=x6, %10=x0, %11=x20, %12=x24, %13=x27, %14=x25, %15=x30, %16=x22, %17=x3)
@[expose] def decompress_ir_49 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 24) [],  -- %18
      .pure .trunc64to32 [18],  -- %19
      .store .W32 1 0,  -- effect
      .pure (.const32 0x0#32) [],  -- %20
      .pure .trunc64to32 [19],  -- %21
      .pure .or32 [1, 0],  -- %22
      .pure (.const32 0x0#32) [],  -- %23
      .pure .trunc64to32 [21],  -- %24
      .pure .or32 [1, 0],  -- %25
      .pure (.allocaAddr 0 136) [],  -- %26
      .pure (.const64 0xffffffffffffffd4#64) [],  -- %27
      .pure .add64 [1, 0],  -- %28
      .load .X64 false true 0,  -- %29
      .pure .trunc64to32 [0],  -- %30
      .pure (.lsr64Imm 32) [1],  -- %31
      .pure .trunc64to32 [0],  -- %32
      .pure (.const32 0x0#32) [],  -- %33
      .pure .trunc64to32 [30],  -- %34
      .pure .or32 [1, 0],  -- %35
      .pure (.allocaAddr 0 136) [],  -- %36
      .pure (.const64 0xffffffffffffffe0#64) [],  -- %37
      .pure .add64 [1, 0],  -- %38
      .load .X64 false true 0,  -- %39
      .pure (.allocaAddr 0 136) [],  -- %40
      .pure (.const64 0xffffffffffffffc8#64) [],  -- %41
      .pure .add64 [1, 0],  -- %42
      .load .X64 false true 0,  -- %43
      .pure (.allocaAddr 0 56) [],  -- %44
      .pure .trunc64to32 [40],  -- %45
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 32) [],  -- %46
      .store .X64 0 41,  -- effect
      .pure (.allocaAddr 0 8) [],  -- %47
      .store .X64 0 41,  -- effect
      .pure (.const32 0x0#32) [],  -- %48
      .pure .trunc64to32 [41],  -- %49
      .pure .or32 [1, 0],  -- %50
      .pure (.const64 0x0#64) [],  -- %51
      .pure .or64 [0, 43],  -- %52
      .pure (.const64 0x0#64) [],  -- %53
      .pure .or64 [0, 44],  -- %54
      .pure .zext32to64 [29],  -- %55
      .pure .zext32to64 [20],  -- %56
      .pure .zext32to64 [24],  -- %57
      .pure .zext32to64 [7],  -- %58
      .pure .zext32to64 [36],  -- %59
      .pure .zext32to64 [29]  -- %60
    ],
    term := .jump 380 [50, 21, 5, 6, 8, 4, 3, 2, 1, 49, 17, 48, 47, 46, 45, 44, 0, 43] }

theorem decompress_blk49_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_49 decompress_blk_49 = true := by
  decide +kernel

theorem decompress_blk49_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 49 decompress_blk_49 == some decompress_ir_49) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_50 : List (BitVec 8) :=
  [0xb3#8, 0x1b#8, 0x3c#8, 0xa9#8, 0xe1#8, 0x03#8, 0x18#8, 0x2a#8, 0xe6#8, 0x03#8, 0x04#8, 0xaa#8, 0xaf#8, 0xd3#8, 0x3a#8, 0x29#8, 0xe4#8, 0x03#8, 0x05#8, 0xaa#8, 0xe5#8, 0x03#8, 0x17#8, 0x2a#8, 0xf7#8, 0x03#8, 0x19#8, 0xaa#8, 0xee#8, 0x03#8, 0x1c#8, 0x2a#8, 0xf4#8, 0x03#8, 0x0b#8, 0x2a#8, 0xfc#8, 0x03#8, 0x02#8, 0xaa#8, 0xf3#8, 0x03#8, 0x10#8, 0x2a#8, 0xf9#8, 0x03#8, 0x1b#8, 0x2a#8, 0xef#8, 0x03#8, 0x12#8, 0x2a#8, 0xf8#8, 0x03#8, 0x15#8, 0x2a#8, 0x1f#8, 0xc1#8, 0x00#8, 0x71#8, 0xa7#8, 0x03#8, 0x1f#8, 0xb8#8, 0xa0#8, 0x25#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_50 : FnMachBlock :=
  { startOff := 1264,
    insts := [
      { inst := .stp .W64 (.gpr 19#5) (.gpr 6#5) (.Offset (.gpr 29#5) 0xffffffffffffffc0#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 1#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 6#5) (.xzr) (.gpr 4#5) .LSL 0 },
      { inst := .stp .W32 (.gpr 15#5) (.gpr 20#5) (.Offset (.gpr 29#5) 0xffffffffffffffd4#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 4#5) (.xzr) (.gpr 5#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 5#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 23#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 14#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 20#5) (.xzr) (.gpr 11#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 28#5) (.xzr) (.gpr 2#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 19#5) (.xzr) (.gpr 16#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 25#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 15#5) (.xzr) (.gpr 18#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 24#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 48#12 false },
      { inst := .str .W32 (.gpr 7#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff0#64) }
    ],
    term := some { inst := .bCond .EQ 0x4b4#64 } }

-- Block 50 (%0=x19, %1=x6, %2=x24, %3=x4, %4=x15, %5=x20, %6=x5, %7=x23, %8=x25, %9=x28, %10=x11, %11=x2, %12=x16, %13=x27, %14=x18, %15=x21, %16=x8, %17=x7, %18=x0, %19=x17, %20=x26, %21=x3, %22=x30, %23=x22)
@[expose] def decompress_ir_50 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 136) [],  -- %24
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %25
      .pure .add64 [1, 0],  -- %26
      .storePair64 0 26 25,  -- effect
      .pure (.const32 0x0#32) [],  -- %27
      .pure .trunc64to32 [25],  -- %28
      .pure .or32 [1, 0],  -- %29
      .pure (.const64 0x0#64) [],  -- %30
      .pure .or64 [0, 27],  -- %31
      .pure .trunc64to32 [27],  -- %32
      .pure .zext32to64 [0],  -- %33
      .pure .trunc64to32 [28],  -- %34
      .pure .zext32to64 [0],  -- %35
      .pure (.shl64Imm 32) [0],  -- %36
      .pure .or64 [3, 0],  -- %37
      .pure (.allocaAddr 0 136) [],  -- %38
      .pure (.const64 0xffffffffffffffd4#64) [],  -- %39
      .pure .add64 [1, 0],  -- %40
      .store .X64 0 3,  -- effect
      .pure (.const64 0x0#64) [],  -- %41
      .pure .or64 [0, 35],  -- %42
      .pure (.const32 0x0#32) [],  -- %43
      .pure .trunc64to32 [36],  -- %44
      .pure .or32 [1, 0],  -- %45
      .pure (.const64 0x0#64) [],  -- %46
      .pure .or64 [0, 38],  -- %47
      .pure (.const32 0x0#32) [],  -- %48
      .pure .trunc64to32 [39],  -- %49
      .pure .or32 [1, 0],  -- %50
      .pure (.const32 0x0#32) [],  -- %51
      .pure .trunc64to32 [41],  -- %52
      .pure .or32 [1, 0],  -- %53
      .pure (.const64 0x0#64) [],  -- %54
      .pure .or64 [0, 43],  -- %55
      .pure (.const32 0x0#32) [],  -- %56
      .pure .trunc64to32 [44],  -- %57
      .pure .or32 [1, 0],  -- %58
      .pure (.const32 0x0#32) [],  -- %59
      .pure .trunc64to32 [46],  -- %60
      .pure .or32 [1, 0],  -- %61
      .pure (.const32 0x0#32) [],  -- %62
      .pure .trunc64to32 [48],  -- %63
      .pure .or32 [1, 0],  -- %64
      .pure (.const32 0x0#32) [],  -- %65
      .pure .trunc64to32 [50],  -- %66
      .pure .or32 [1, 0],  -- %67
      .pure .trunc64to32 [51],  -- %68
      .pure (.const32 0x30#32) [],  -- %69
      .pure .sub32 [1, 0],  -- %70
      .pure .subFlags32 [2, 1],  -- %71
      .pure (.allocaAddr 0 136) [],  -- %72
      .pure (.const64 0xfffffffffffffff0#64) [],  -- %73
      .pure .add64 [1, 0],  -- %74
      .pure .trunc64to32 [57],  -- %75
      .store .W32 1 0,  -- effect
      .pure .zext32to64 [8],  -- %76
      .pure .zext32to64 [15],  -- %77
      .pure .zext32to64 [13],  -- %78
      .pure .zext32to64 [25],  -- %79
      .pure .zext32to64 [29],  -- %80
      .pure .zext32to64 [22],  -- %81
      .pure .zext32to64 [36],  -- %82
      .pure .zext32to64 [53],  -- %83
      .pure .zext32to64 [22],  -- %84
      .pure .zext32to64 [26],  -- %85
      .pure .zext32to64 [40],  -- %86
      .pure .zext32to64 [19],  -- %87
      .pure .zext32to64 [23],  -- %88
      .pure .zext32to64 [59],  -- %89
      .pure .zext32to64 [39],  -- %90
      .pure .zext32to64 [37]  -- %91
    ],
    term := .condBr (.flags .EQ 20) 98 [73, 15, 14, 72, 13, 70, 36, 12, 11, 10, 44, 9, 49, 60, 8, 71, 68, 69] 51 [72, 75, 73, 71, 70, 7, 6, 60, 5, 4, 36, 3, 69, 2, 44, 1, 0, 49, 68] }

theorem decompress_blk50_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_50 decompress_blk_50 = true := by
  decide +kernel

theorem decompress_blk50_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 50 decompress_blk_50 == some decompress_ir_50) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_51 : List (BitVec 8) :=
  [0xfb#8, 0x03#8, 0x11#8, 0x2a#8, 0x1f#8, 0xc5#8, 0x00#8, 0x71#8, 0x20#8, 0x22#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_51 : FnMachBlock :=
  { startOff := 1332,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 27#5) (.xzr) (.gpr 17#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 49#12 false }
    ],
    term := some { inst := .bCond .EQ 0x444#64 } }

-- Block 51 (%0=x17, %1=x8, %2=x0, %3=x26, %4=x3, %5=x25, %6=x19, %7=x6, %8=x5, %9=x24, %10=x28, %11=x15, %12=x30, %13=x1, %14=x23, %15=x14, %16=x20, %17=x4, %18=x22)
@[expose] def decompress_ir_51 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %19
      .pure .trunc64to32 [19],  -- %20
      .pure .or32 [1, 0],  -- %21
      .pure .trunc64to32 [20],  -- %22
      .pure (.const32 0x31#32) [],  -- %23
      .pure .sub32 [1, 0],  -- %24
      .pure .subFlags32 [2, 1],  -- %25
      .pure .zext32to64 [4],  -- %26
      .pure .zext32to64 [5]  -- %27
    ],
    term := .condBr (.flags .EQ 2) 93 [25, 1, 18, 22, 23, 24, 16, 21, 17, 11, 12, 13, 19, 10, 20, 14, 9, 15] 52 [26, 24, 23, 22, 21, 20, 19, 18, 0, 17, 16, 15, 14, 13, 12, 11, 10, 25, 9] }

theorem decompress_blk51_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_51 decompress_blk_51 = true := by
  decide +kernel

theorem decompress_blk51_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 51 decompress_blk_51 == some decompress_ir_51) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_52 : List (BitVec 8) :=
  [0x1f#8, 0xc9#8, 0x00#8, 0x71#8, 0x01#8, 0x2e#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_52 : FnMachBlock :=
  { startOff := 1344,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 50#12 false }
    ],
    term := some { inst := .bCond .NE 0x5c0#64 } }

-- Block 52 (%0=x8, %1=x26, %2=x3, %3=x25, %4=x19, %5=x6, %6=x5, %7=x24, %8=x27, %9=x28, %10=x15, %11=x30, %12=x1, %13=x23, %14=x14, %15=x20, %16=x4, %17=x0, %18=x22)
@[expose] def decompress_ir_52 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [18],  -- %19
      .pure (.const32 0x32#32) [],  -- %20
      .pure .sub32 [1, 0],  -- %21
      .pure .subFlags32 [2, 1]  -- %22
    ],
    term := .condBr (.flags .NE 0) 123 [21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 4] 53 [5, 20, 21, 14, 15, 12, 19, 18, 13, 7, 8, 9, 16, 6, 17, 10, 4, 11] }

theorem decompress_blk52_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_52 decompress_blk_52 = true := by
  decide +kernel

theorem decompress_blk52_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 52 decompress_blk_52 == some decompress_ir_52) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_53 : List (BitVec 8) :=
  [0x08#8, 0x24#8, 0x40#8, 0xb9#8, 0xa3#8, 0x83#8, 0x1b#8, 0xb8#8, 0xa4#8, 0x04#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_53 : FnMachBlock :=
  { startOff := 1352,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) },
      { inst := .str .W32 (.gpr 3#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffb8#64) }
    ],
    term := some { inst := .b 0x1290#64 } }

-- Block 53 (%0=x0, %1=x3, %2=x26, %3=x27, %4=x24, %5=x15, %6=x25, %7=x19, %8=x28, %9=x20, %10=x14, %11=x23, %12=x5, %13=x4, %14=x6, %15=x1, %16=x22, %17=x30)
@[expose] def decompress_ir_53 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x24#64) [],  -- %18
      .pure .add64 [18, 0],  -- %19
      .load .W32 false false 0,  -- %20
      .pure (.allocaAddr 0 136) [],  -- %21
      .pure (.const64 0xffffffffffffffb8#64) [],  -- %22
      .pure .add64 [1, 0],  -- %23
      .pure .trunc64to32 [22],  -- %24
      .store .W32 1 0,  -- effect
      .pure .zext32to64 [4]  -- %25
    ],
    term := .jump 251 [23, 0, 25, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8] }

theorem decompress_blk53_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_53 decompress_blk_53 = true := by
  decide +kernel

theorem decompress_blk53_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 53 decompress_blk_53 == some decompress_ir_53) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_54 : List (BitVec 8) :=
  [0x1f#8, 0x79#8, 0x00#8, 0x71#8, 0xe0#8, 0x15#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_54 : FnMachBlock :=
  { startOff := 1364,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 30#12 false }
    ],
    term := some { inst := .bCond .EQ 0x2bc#64 } }

-- Block 54 (%0=x8, %1=x28, %2=x14, %3=x1, %4=x26, %5=x19, %6=x20, %7=x15, %8=x9, %9=x6, %10=x4, %11=x5, %12=x23, %13=x25, %14=x27, %15=x21, %16=x17, %17=x0, %18=x3, %19=x30, %20=x22)
@[expose] def decompress_ir_54 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [20],  -- %21
      .pure (.const32 0x1e#32) [],  -- %22
      .pure .sub32 [1, 0],  -- %23
      .pure .subFlags32 [2, 1]  -- %24
    ],
    term := .condBr (.flags .EQ 0) 81 [23, 22, 21, 20, 19, 18, 17, 16, 7, 15, 14, 13, 12, 11, 10, 9, 8, 4, 5, 6] 55 [15, 14, 13, 12, 11, 10, 9, 8, 24, 16, 20, 6, 19, 23, 17, 5, 21, 22, 18, 7, 4] }

theorem decompress_blk54_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_54 decompress_blk_54 = true := by
  decide +kernel

theorem decompress_blk54_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 54 decompress_blk_54 == some decompress_ir_54) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_55 : List (BitVec 8) :=
  [0xa6#8, 0x83#8, 0x1c#8, 0xf8#8, 0xe6#8, 0x03#8, 0x04#8, 0xaa#8, 0xe4#8, 0x03#8, 0x05#8, 0xaa#8, 0xe5#8, 0x03#8, 0x17#8, 0x2a#8, 0xf7#8, 0x03#8, 0x19#8, 0xaa#8, 0xf9#8, 0x03#8, 0x1b#8, 0x2a#8, 0xf8#8, 0x03#8, 0x15#8, 0x2a#8, 0xfb#8, 0x03#8, 0x11#8, 0x2a#8, 0x1f#8, 0x7d#8, 0x00#8, 0x71#8, 0xa9#8, 0x43#8, 0x1d#8, 0xb8#8, 0x01#8, 0x2c#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_55 : FnMachBlock :=
  { startOff := 1372,
    insts := [
      { inst := .str .X64 (.gpr 6#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffc8#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 6#5) (.xzr) (.gpr 4#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 4#5) (.xzr) (.gpr 5#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 5#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 23#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 25#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 24#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 27#5) (.xzr) (.gpr 17#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 31#12 false },
      { inst := .str .W32 (.gpr 9#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffd4#64) }
    ],
    term := some { inst := .bCond .NE 0x580#64 } }

-- Block 55 (%0=x6, %1=x4, %2=x5, %3=x23, %4=x25, %5=x27, %6=x21, %7=x17, %8=x8, %9=x9, %10=x26, %11=x3, %12=x19, %13=x28, %14=x15, %15=x30, %16=x1, %17=x14, %18=x20, %19=x0, %20=x22)
@[expose] def decompress_ir_55 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 136) [],  -- %21
      .pure (.const64 0xffffffffffffffc8#64) [],  -- %22
      .pure .add64 [1, 0],  -- %23
      .store .X64 0 23,  -- effect
      .pure (.const64 0x0#64) [],  -- %24
      .pure .or64 [0, 23],  -- %25
      .pure (.const64 0x0#64) [],  -- %26
      .pure .or64 [0, 24],  -- %27
      .pure (.const32 0x0#32) [],  -- %28
      .pure .trunc64to32 [25],  -- %29
      .pure .or32 [1, 0],  -- %30
      .pure (.const64 0x0#64) [],  -- %31
      .pure .or64 [0, 27],  -- %32
      .pure (.const32 0x0#32) [],  -- %33
      .pure .trunc64to32 [28],  -- %34
      .pure .or32 [1, 0],  -- %35
      .pure (.const32 0x0#32) [],  -- %36
      .pure .trunc64to32 [30],  -- %37
      .pure .or32 [1, 0],  -- %38
      .pure (.const32 0x0#32) [],  -- %39
      .pure .trunc64to32 [32],  -- %40
      .pure .or32 [1, 0],  -- %41
      .pure .trunc64to32 [33],  -- %42
      .pure (.const32 0x1f#32) [],  -- %43
      .pure .sub32 [1, 0],  -- %44
      .pure .subFlags32 [2, 1],  -- %45
      .pure (.allocaAddr 0 136) [],  -- %46
      .pure (.const64 0xffffffffffffffd4#64) [],  -- %47
      .pure .add64 [1, 0],  -- %48
      .pure .trunc64to32 [39],  -- %49
      .store .W32 1 0,  -- effect
      .pure .zext32to64 [14],  -- %50
      .pure .zext32to64 [20],  -- %51
      .pure .zext32to64 [13],  -- %52
      .pure .zext32to64 [11],  -- %53
      .pure .zext32to64 [12],  -- %54
      .pure .zext32to64 [16],  -- %55
      .pure .zext32to64 [20],  -- %56
      .pure .zext32to64 [26]  -- %57
    ],
    term := .condBr (.flags .NE 12) 123 [47, 46, 7, 45, 32, 6, 5, 4, 44, 43, 42, 41, 25, 40, 39, 30, 37] 56 [38, 47, 3, 2, 43, 1, 45, 44, 39, 40, 25, 0, 30, 32, 41, 37, 42, 46] }

theorem decompress_blk55_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_55 decompress_blk_55 = true := by
  decide +kernel

theorem decompress_blk55_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 55 decompress_blk_55 == some decompress_ir_55) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_56 : List (BitVec 8) :=
  [0x08#8, 0x24#8, 0x40#8, 0xb9#8, 0xcc#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_56 : FnMachBlock :=
  { startOff := 1416,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) }
    ],
    term := some { inst := .b 0x330#64 } }

-- Block 56 (%0=x0, %1=x26, %2=x27, %3=x24, %4=x15, %5=x25, %6=x19, %7=x28, %8=x20, %9=x14, %10=x23, %11=x5, %12=x4, %13=x6, %14=x1, %15=x22, %16=x30, %17=x3)
@[expose] def decompress_ir_56 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x24#64) [],  -- %18
      .pure .add64 [18, 0],  -- %19
      .load .W32 false false 0,  -- %20
      .pure .zext32to64 [0]  -- %21
    ],
    term := .jump 86 [20, 0, 21, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk56_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_56 decompress_blk_56 = true := by
  decide +kernel

theorem decompress_blk56_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 56 decompress_blk_56 == some decompress_ir_56) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_57 : List (BitVec 8) :=
  [0xb3#8, 0x1b#8, 0x3c#8, 0xa9#8, 0xe6#8, 0x03#8, 0x04#8, 0xaa#8, 0xe4#8, 0x03#8, 0x05#8, 0xaa#8, 0xaf#8, 0xd3#8, 0x3a#8, 0x29#8, 0xe5#8, 0x03#8, 0x17#8, 0x2a#8, 0xee#8, 0x03#8, 0x1c#8, 0x2a#8, 0xf4#8, 0x03#8, 0x0b#8, 0x2a#8, 0xfc#8, 0x03#8, 0x02#8, 0xaa#8, 0xf3#8, 0x03#8, 0x10#8, 0x2a#8, 0x1f#8, 0x8d#8, 0x00#8, 0x71#8, 0xa7#8, 0x03#8, 0x1f#8, 0xb8#8, 0xc0#8, 0x1b#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_57 : FnMachBlock :=
  { startOff := 1424,
    insts := [
      { inst := .stp .W64 (.gpr 19#5) (.gpr 6#5) (.Offset (.gpr 29#5) 0xffffffffffffffc0#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 6#5) (.xzr) (.gpr 4#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 4#5) (.xzr) (.gpr 5#5) .LSL 0 },
      { inst := .stp .W32 (.gpr 15#5) (.gpr 20#5) (.Offset (.gpr 29#5) 0xffffffffffffffd4#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 5#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 14#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 20#5) (.xzr) (.gpr 11#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 28#5) (.xzr) (.gpr 2#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 19#5) (.xzr) (.gpr 16#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 35#12 false },
      { inst := .str .W32 (.gpr 7#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff0#64) }
    ],
    term := some { inst := .bCond .EQ 0x378#64 } }

-- Block 57 (%0=x19, %1=x6, %2=x4, %3=x5, %4=x15, %5=x20, %6=x23, %7=x28, %8=x11, %9=x2, %10=x16, %11=x8, %12=x7, %13=x0, %14=x24, %15=x25, %16=x27, %17=x18, %18=x21, %19=x17, %20=x26, %21=x3, %22=x30, %23=x22)
@[expose] def decompress_ir_57 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 136) [],  -- %24
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %25
      .pure .add64 [1, 0],  -- %26
      .storePair64 0 26 25,  -- effect
      .pure (.const64 0x0#64) [],  -- %27
      .pure .or64 [0, 25],  -- %28
      .pure (.const64 0x0#64) [],  -- %29
      .pure .or64 [0, 26],  -- %30
      .pure .trunc64to32 [26],  -- %31
      .pure .zext32to64 [0],  -- %32
      .pure .trunc64to32 [27],  -- %33
      .pure .zext32to64 [0],  -- %34
      .pure (.shl64Imm 32) [0],  -- %35
      .pure .or64 [3, 0],  -- %36
      .pure (.allocaAddr 0 136) [],  -- %37
      .pure (.const64 0xffffffffffffffd4#64) [],  -- %38
      .pure .add64 [1, 0],  -- %39
      .store .X64 0 3,  -- effect
      .pure (.const32 0x0#32) [],  -- %40
      .pure .trunc64to32 [34],  -- %41
      .pure .or32 [1, 0],  -- %42
      .pure (.const32 0x0#32) [],  -- %43
      .pure .trunc64to32 [36],  -- %44
      .pure .or32 [1, 0],  -- %45
      .pure (.const32 0x0#32) [],  -- %46
      .pure .trunc64to32 [38],  -- %47
      .pure .or32 [1, 0],  -- %48
      .pure (.const64 0x0#64) [],  -- %49
      .pure .or64 [0, 40],  -- %50
      .pure (.const32 0x0#32) [],  -- %51
      .pure .trunc64to32 [41],  -- %52
      .pure .or32 [1, 0],  -- %53
      .pure .trunc64to32 [42],  -- %54
      .pure (.const32 0x23#32) [],  -- %55
      .pure .sub32 [1, 0],  -- %56
      .pure .subFlags32 [2, 1],  -- %57
      .pure (.allocaAddr 0 136) [],  -- %58
      .pure (.const64 0xfffffffffffffff0#64) [],  -- %59
      .pure .add64 [1, 0],  -- %60
      .pure .trunc64to32 [48],  -- %61
      .store .W32 1 0,  -- effect
      .pure .zext32to64 [13],  -- %62
      .pure .zext32to64 [17],  -- %63
      .pure .zext32to64 [10],  -- %64
      .pure .zext32to64 [22],  -- %65
      .pure .zext32to64 [12],  -- %66
      .pure .zext32to64 [24],  -- %67
      .pure .zext32to64 [22],  -- %68
      .pure .zext32to64 [20]  -- %69
    ],
    term := .condBr (.flags .EQ 12) 90 [56, 55, 54, 53, 52, 51, 50, 19, 7, 6, 5, 4, 39, 41, 46, 47, 48, 49] 58 [55, 54, 53, 52, 51, 50, 58, 49, 48, 3, 41, 2, 19, 47, 1, 0, 39, 46, 56] }

theorem decompress_blk57_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_57 decompress_blk_57 = true := by
  decide +kernel

theorem decompress_blk57_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 57 decompress_blk_57 == some decompress_ir_57) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_58 : List (BitVec 8) :=
  [0xe1#8, 0x03#8, 0x18#8, 0x2a#8, 0xf7#8, 0x03#8, 0x19#8, 0xaa#8, 0xf9#8, 0x03#8, 0x1b#8, 0x2a#8, 0xef#8, 0x03#8, 0x12#8, 0x2a#8, 0xf8#8, 0x03#8, 0x15#8, 0x2a#8, 0xfb#8, 0x03#8, 0x11#8, 0x2a#8, 0x1f#8, 0x91#8, 0x00#8, 0x71#8, 0x41#8, 0x29#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_58 : FnMachBlock :=
  { startOff := 1472,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 1#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 23#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 25#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 15#5) (.xzr) (.gpr 18#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 24#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 27#5) (.xzr) (.gpr 17#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 36#12 false }
    ],
    term := some { inst := .bCond .NE 0x528#64 } }

-- Block 58 (%0=x24, %1=x25, %2=x27, %3=x18, %4=x21, %5=x17, %6=x8, %7=x26, %8=x3, %9=x19, %10=x6, %11=x5, %12=x28, %13=x30, %14=x14, %15=x20, %16=x4, %17=x22, %18=x0)
@[expose] def decompress_ir_58 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %19
      .pure .trunc64to32 [19],  -- %20
      .pure .or32 [1, 0],  -- %21
      .pure (.const64 0x0#64) [],  -- %22
      .pure .or64 [0, 21],  -- %23
      .pure (.const32 0x0#32) [],  -- %24
      .pure .trunc64to32 [22],  -- %25
      .pure .or32 [1, 0],  -- %26
      .pure (.const32 0x0#32) [],  -- %27
      .pure .trunc64to32 [24],  -- %28
      .pure .or32 [1, 0],  -- %29
      .pure (.const32 0x0#32) [],  -- %30
      .pure .trunc64to32 [26],  -- %31
      .pure .or32 [1, 0],  -- %32
      .pure (.const32 0x0#32) [],  -- %33
      .pure .trunc64to32 [28],  -- %34
      .pure .or32 [1, 0],  -- %35
      .pure .trunc64to32 [29],  -- %36
      .pure (.const32 0x24#32) [],  -- %37
      .pure .sub32 [1, 0],  -- %38
      .pure .subFlags32 [2, 1],  -- %39
      .pure .zext32to64 [13],  -- %40
      .pure .zext32to64 [8],  -- %41
      .pure .zext32to64 [6],  -- %42
      .pure .zext32to64 [13],  -- %43
      .pure .zext32to64 [22],  -- %44
      .pure .zext32to64 [9],  -- %45
      .pure .zext32to64 [19],  -- %46
      .pure .zext32to64 [14],  -- %47
      .pure .zext32to64 [18],  -- %48
      .pure .zext32to64 [27]  -- %49
    ],
    term := .condBr (.flags .NE 10) 123 [42, 41, 9, 40, 39, 38, 8, 7, 37, 6, 36, 5, 26, 35, 34, 33, 32] 59 [4, 31, 3, 2, 1, 40, 37, 34, 35, 26, 38, 33, 39, 0, 41, 42, 32, 36] }

theorem decompress_blk58_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_58 decompress_blk_58 = true := by
  decide +kernel

theorem decompress_blk58_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 58 decompress_blk_58 == some decompress_ir_58) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_59 : List (BitVec 8) :=
  [0xf1#8, 0x03#8, 0x1b#8, 0x2a#8]

@[expose] def decompress_blk_59 : FnMachBlock :=
  { startOff := 1504,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 17#5) (.xzr) (.gpr 27#5) .LSL 0 }
    ],
    term := none }

-- Block 59 (%0=x27, %1=x0, %2=x25, %3=x24, %4=x15, %5=x19, %6=x28, %7=x20, %8=x14, %9=x23, %10=x5, %11=x4, %12=x6, %13=x1, %14=x3, %15=x26, %16=x22, %17=x30)
@[expose] def decompress_ir_59 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %18
      .pure .trunc64to32 [18],  -- %19
      .pure .or32 [1, 0],  -- %20
      .pure .zext32to64 [0]  -- %21
    ],
    term := .jump 60 [20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 0] }

theorem decompress_blk59_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_59 decompress_blk_59 = true := by
  decide +kernel

theorem decompress_blk59_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 59 decompress_blk_59 == some decompress_ir_59) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_60 : List (BitVec 8) :=
  [0x08#8, 0x24#8, 0x40#8, 0xb9#8, 0x89#8, 0x04#8, 0x80#8, 0x52#8, 0xfb#8, 0x03#8, 0x19#8, 0x2a#8, 0xf5#8, 0x03#8, 0x18#8, 0x2a#8, 0x09#8, 0x08#8, 0x00#8, 0xb9#8, 0x1f#8, 0x01#8, 0x19#8, 0x6b#8, 0xea#8, 0x42#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_60 : FnMachBlock :=
  { startOff := 1508,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x24#16 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 27#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 21#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 0#5) 0x8#64) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 8#5) (.gpr 25#5) .LSL 0 }
    ],
    term := some { inst := .bCond .GE 0x85c#64 } }

-- Block 60 (%0=x0, %1=x25, %2=x24, %3=x15, %4=x19, %5=x28, %6=x20, %7=x14, %8=x23, %9=x5, %10=x4, %11=x6, %12=x1, %13=x3, %14=x26, %15=x22, %16=x30, %17=x17)
@[expose] def decompress_ir_60 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x24#64) [],  -- %18
      .pure .add64 [18, 0],  -- %19
      .load .W32 false false 0,  -- %20
      .pure (.const32 0x24#32) [],  -- %21
      .pure (.const32 0x0#32) [],  -- %22
      .pure .trunc64to32 [21],  -- %23
      .pure .or32 [1, 0],  -- %24
      .pure (.const32 0x0#32) [],  -- %25
      .pure .trunc64to32 [23],  -- %26
      .pure .or32 [1, 0],  -- %27
      .pure (.const64 0x8#64) [],  -- %28
      .pure .add64 [28, 0],  -- %29
      .store .W32 0 8,  -- effect
      .pure .trunc64to32 [28],  -- %30
      .pure .sub32 [10, 0],  -- %31
      .pure .subFlags32 [11, 1],  -- %32
      .pure .zext32to64 [12],  -- %33
      .pure .zext32to64 [9],  -- %34
      .pure .zext32to64 [7],  -- %35
      .pure .zext32to64 [15],  -- %36
      .pure .zext32to64 [12],  -- %37
      .pure .zext32to64 [10]  -- %38
    ],
    term := .condBr (.flags .GE 6) 152 [35, 34, 33, 32, 31, 30, 29, 28, 27, 38, 5, 4, 23, 22, 25, 3, 21, 24] 61 [38, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 2, 1, 23, 22, 0, 21] }

theorem decompress_blk60_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_60 decompress_blk_60 = true := by
  decide +kernel

theorem decompress_blk60_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 60 decompress_blk_60 == some decompress_ir_60) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_61 : List (BitVec 8) :=
  [0x09#8, 0x00#8, 0x40#8, 0xf9#8, 0xf2#8, 0x03#8, 0x0f#8, 0x2a#8, 0xf0#8, 0x03#8, 0x13#8, 0x2a#8, 0xe2#8, 0x03#8, 0x1c#8, 0xaa#8, 0xe7#8, 0x03#8, 0x14#8, 0x2a#8, 0xfc#8, 0x03#8, 0x0e#8, 0x2a#8, 0x2a#8, 0x09#8, 0x40#8, 0xb9#8, 0xf9#8, 0x03#8, 0x17#8, 0xaa#8, 0xf7#8, 0x03#8, 0x05#8, 0x2a#8, 0xaf#8, 0xd3#8, 0x7a#8, 0x29#8, 0xe5#8, 0x03#8, 0x04#8, 0xaa#8, 0xe4#8, 0x03#8, 0x06#8, 0xaa#8, 0xf8#8, 0x03#8, 0x01#8, 0x2a#8, 0xb3#8, 0x1b#8, 0x7c#8, 0xa9#8, 0xa3#8, 0x83#8, 0x1b#8, 0xb8#8, 0xae#8, 0x07#8, 0x7e#8, 0xa9#8, 0xe3#8, 0x03#8, 0x1a#8, 0x2a#8, 0xba#8, 0x03#8, 0x5f#8, 0xb8#8, 0x4b#8, 0x05#8, 0x00#8, 0x51#8, 0x04#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_61 : FnMachBlock :=
  { startOff := 1536,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 18#5) (.xzr) (.gpr 15#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 16#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 7#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 28#5) (.xzr) (.gpr 14#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 9#5) 0x8#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 25#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 23#5) (.xzr) (.gpr 5#5) .LSL 0 },
      { inst := .ldp .W32 false (.gpr 15#5) (.gpr 20#5) (.Offset (.gpr 29#5) 0xffffffffffffffd4#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 5#5) (.xzr) (.gpr 4#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 4#5) (.xzr) (.gpr 6#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 24#5) (.xzr) (.gpr 1#5) .LSL 0 },
      { inst := .ldp .W64 false (.gpr 19#5) (.gpr 6#5) (.Offset (.gpr 29#5) 0xffffffffffffffc0#64) },
      { inst := .str .W32 (.gpr 3#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffb8#64) },
      { inst := .ldp .W64 false (.gpr 14#5) (.gpr 1#5) (.Offset (.gpr 29#5) 0xffffffffffffffe0#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 3#5) (.xzr) (.gpr 26#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 26#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff0#64) },
      { inst := .addSubImm .W32 .SUB (.gpr 11#5) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .b 0x10#64 } }

-- Block 61 (%0=x0, %1=x15, %2=x19, %3=x28, %4=x20, %5=x14, %6=x23, %7=x5, %8=x4, %9=x6, %10=x1, %11=x3, %12=x26, %13=x8, %14=x27, %15=x22, %16=x30, %17=x21, %18=x17)
@[expose] def decompress_ir_61 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .X64 false true 18,  -- %19
      .pure (.const32 0x0#32) [],  -- %20
      .pure .trunc64to32 [19],  -- %21
      .pure .or32 [1, 0],  -- %22
      .pure (.const32 0x0#32) [],  -- %23
      .pure .trunc64to32 [21],  -- %24
      .pure .or32 [1, 0],  -- %25
      .pure (.const64 0x0#64) [],  -- %26
      .pure .or64 [0, 23],  -- %27
      .pure (.const32 0x0#32) [],  -- %28
      .pure .trunc64to32 [24],  -- %29
      .pure .or32 [1, 0],  -- %30
      .pure (.const32 0x0#32) [],  -- %31
      .pure .trunc64to32 [26],  -- %32
      .pure .or32 [1, 0],  -- %33
      .pure (.const64 0x8#64) [],  -- %34
      .pure .add64 [15, 0],  -- %35
      .load .W32 false false 0,  -- %36
      .pure (.const64 0x0#64) [],  -- %37
      .pure .or64 [0, 31],  -- %38
      .pure (.const32 0x0#32) [],  -- %39
      .pure .trunc64to32 [32],  -- %40
      .pure .or32 [1, 0],  -- %41
      .pure (.allocaAddr 0 136) [],  -- %42
      .pure (.const64 0xffffffffffffffd4#64) [],  -- %43
      .pure .add64 [1, 0],  -- %44
      .load .X64 false true 0,  -- %45
      .pure .trunc64to32 [0],  -- %46
      .pure (.lsr64Imm 32) [1],  -- %47
      .pure .trunc64to32 [0],  -- %48
      .pure (.const64 0x0#64) [],  -- %49
      .pure .or64 [0, 41],  -- %50
      .pure (.const64 0x0#64) [],  -- %51
      .pure .or64 [0, 42],  -- %52
      .pure (.const32 0x0#32) [],  -- %53
      .pure .trunc64to32 [43],  -- %54
      .pure .or32 [1, 0],  -- %55
      .pure (.allocaAddr 0 136) [],  -- %56
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %57
      .pure .add64 [1, 0],  -- %58
      .loadPair64 0,  -- %59..%60
      .pure (.allocaAddr 0 136) [],  -- %61
      .pure (.const64 0xffffffffffffffb8#64) [],  -- %62
      .pure .add64 [1, 0],  -- %63
      .pure .trunc64to32 [52],  -- %64
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 136) [],  -- %65
      .pure (.const64 0xffffffffffffffe0#64) [],  -- %66
      .pure .add64 [1, 0],  -- %67
      .loadPair64 0,  -- %68..%69
      .pure (.const32 0x0#32) [],  -- %70
      .pure .trunc64to32 [58],  -- %71
      .pure .or32 [1, 0],  -- %72
      .pure (.allocaAddr 0 136) [],  -- %73
      .pure (.const64 0xfffffffffffffff0#64) [],  -- %74
      .pure .add64 [1, 0],  -- %75
      .load .W32 false false 0,  -- %76
      .pure (.const32 0x1#32) [],  -- %77
      .pure .sub32 [41, 0],  -- %78
      .pure .zext32to64 [0],  -- %79
      .pure .zext32to64 [49],  -- %80
      .pure .zext32to64 [4],  -- %81
      .pure .zext32to64 [9],  -- %82
      .pure .zext32to64 [34],  -- %83
      .pure .zext32to64 [37],  -- %84
      .pure .zext32to64 [62],  -- %85
      .pure .zext32to64 [52],  -- %86
      .pure .zext32to64 [45],  -- %87
      .pure .zext32to64 [62],  -- %88
      .pure .zext32to64 [33]  -- %89
    ],
    term := .jump 63 [10, 70, 89, 76, 9, 75, 8, 7, 74, 29, 73, 6, 5, 30, 4, 62, 72, 3, 39, 71, 2, 1, 0, 21, 37, 51, 20] }

theorem decompress_blk61_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_61 decompress_blk_61 = true := by
  decide +kernel

theorem decompress_blk61_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 61 decompress_blk_61 == some decompress_ir_61) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_62 : List (BitVec 8) :=
  [0x1f#8, 0x01#8, 0x1b#8, 0x6b#8, 0x6b#8, 0x05#8, 0x00#8, 0x51#8, 0xea#8, 0x45#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_62 : FnMachBlock :=
  { startOff := 1616,
    insts := [
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 8#5) (.gpr 27#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUB (.gpr 11#5) (.gpr 11#5) 1#12 false }
    ],
    term := some { inst := .bCond .GE 0x8bc#64 } }

-- Block 62 (%0=x8, %1=x27, %2=x11, %3=x7, %4=x26, %5=x3, %6=x10, %7=x0, %8=x9, %9=x4, %10=x22, %11=x6, %12=x30, %13=x20, %14=x15, %15=x19, %16=x18, %17=x2, %18=x21, %19=x28, %20=x5, %21=x17, %22=x23, %23=x16, %24=x24, %25=x14, %26=x25, %27=x1)
@[expose] def decompress_ir_62 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [27],  -- %28
      .pure .trunc64to32 [27],  -- %29
      .pure .sub32 [1, 0],  -- %30
      .pure .subFlags32 [2, 1],  -- %31
      .pure .trunc64to32 [29],  -- %32
      .pure (.const32 0x1#32) [],  -- %33
      .pure .sub32 [1, 0],  -- %34
      .pure .zext32to64 [0]  -- %35
    ],
    term := .condBr (.flags .GE 4) 162 [32, 31, 30, 35, 34, 29, 28, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 10, 9, 8] 63 [0, 27, 28, 35, 32, 34, 31, 30, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 26, 9, 8] }

theorem decompress_blk62_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_62 decompress_blk_62 = true := by
  decide +kernel

theorem decompress_blk62_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 62 decompress_blk_62 == some decompress_ir_62) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_63 : List (BitVec 8) :=
  [0x7f#8, 0x05#8, 0x00#8, 0x31#8, 0x00#8, 0x42#8, 0x01#8, 0x54#8]

@[expose] def decompress_blk_63 : FnMachBlock :=
  { startOff := 1628,
    insts := [
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 11#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0x2840#64 } }

-- Block 63 (%0=x11, %1=x9, %2=x0, %3=x8, %4=x7, %5=x27, %6=x26, %7=x3, %8=x22, %9=x6, %10=x30, %11=x20, %12=x15, %13=x19, %14=x18, %15=x2, %16=x21, %17=x28, %18=x5, %19=x17, %20=x23, %21=x16, %22=x24, %23=x14, %24=x4, %25=x25, %26=x1)
@[expose] def decompress_ir_63 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [26],  -- %27
      .pure (.const32 0x1#32) [],  -- %28
      .pure .add32 [1, 0],  -- %29
      .pure .addFlags32 [2, 1]  -- %30
    ],
    term := .condBr (.flags .EQ 0) 471 [26, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 25, 8, 7, 6, 5, 4] 64 [29, 28, 27, 30, 25, 26, 24, 23, 6, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 5, 4] }

theorem decompress_blk63_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_63 decompress_blk_63 = true := by
  decide +kernel

theorem decompress_blk63_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 63 decompress_blk_63 == some decompress_ir_63) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_64 : List (BitVec 8) :=
  [0x2c#8, 0x01#8, 0x40#8, 0xf9#8, 0x0a#8, 0x20#8, 0x40#8, 0xb9#8, 0x08#8, 0x21#8, 0x00#8, 0x11#8, 0x8d#8, 0x15#8, 0x40#8, 0x38#8, 0x2c#8, 0x01#8, 0x00#8, 0xf9#8, 0x2c#8, 0x0d#8, 0x40#8, 0xb9#8, 0xaa#8, 0x21#8, 0x0a#8, 0x2a#8, 0x8c#8, 0x05#8, 0x00#8, 0x31#8, 0x0a#8, 0x20#8, 0x04#8, 0x29#8, 0x2b#8, 0x31#8, 0x01#8, 0x29#8, 0x23#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_64 : FnMachBlock :=
  { startOff := 1636,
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
    term := some { inst := .bCond .CC 0xffffffffffffffc4#64 } }

-- Block 64 (%0=x9, %1=x0, %2=x8, %3=x11, %4=x27, %5=x7, %6=x26, %7=x3, %8=x4, %9=x22, %10=x6, %11=x30, %12=x20, %13=x15, %14=x19, %15=x18, %16=x2, %17=x21, %18=x28, %19=x5, %20=x17, %21=x23, %22=x16, %23=x24, %24=x14, %25=x25, %26=x1)
@[expose] def decompress_ir_64 : BasicBlock :=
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
    term := .condBr (.flags .CC 17) 62 [3, 57, 58, 56, 55, 54, 2, 60, 61, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35] 65 [61, 1, 57, 58, 56, 55, 54, 0, 60, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35] }

theorem decompress_blk64_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_64 decompress_blk_64 = true := by
  decide +kernel

theorem decompress_blk64_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 64 decompress_blk_64 == some decompress_ir_64) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_65 : List (BitVec 8) :=
  [0x2c#8, 0x11#8, 0x40#8, 0xb9#8, 0x8c#8, 0x05#8, 0x00#8, 0x11#8, 0x2c#8, 0x11#8, 0x00#8, 0xb9#8, 0xed#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_65 : FnMachBlock :=
  { startOff := 1680,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 12#5) (.gpr 12#5) 1#12 false },
      { inst := .str .W32 (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) }
    ],
    term := some { inst := .b 0xffffffffffffffb4#64 } }

-- Block 65 (%0=x9, %1=x8, %2=x27, %3=x11, %4=x7, %5=x26, %6=x3, %7=x10, %8=x0, %9=x4, %10=x22, %11=x6, %12=x30, %13=x20, %14=x15, %15=x19, %16=x18, %17=x2, %18=x21, %19=x28, %20=x5, %21=x17, %22=x23, %23=x16, %24=x24, %25=x14, %26=x25, %27=x1)
@[expose] def decompress_ir_65 : BasicBlock :=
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
    term := .jump 62 [33, 32, 31, 30, 29, 28, 27, 26, 34, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7] }

theorem decompress_blk65_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_65 decompress_blk_65 = true := by
  decide +kernel

theorem decompress_blk65_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 65 decompress_blk_65 == some decompress_ir_65) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_66 : List (BitVec 8) :=
  [0x1f#8, 0xa1#8, 0x00#8, 0x71#8, 0xa0#8, 0xa9#8, 0x01#8, 0x54#8]

@[expose] def decompress_blk_66 : FnMachBlock :=
  { startOff := 1696,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 40#12 false }
    ],
    term := some { inst := .bCond .EQ 0x3534#64 } }

-- Block 66 (%0=x8, %1=x0, %2=x27, %3=x19, %4=x6, %5=x24, %6=x4, %7=x15, %8=x20, %9=x5, %10=x23, %11=x25, %12=x28, %13=x11, %14=x2, %15=x16, %16=x18, %17=x21, %18=x17, %19=x7, %20=x1, %21=x14, %22=x3, %23=x26, %24=x30, %25=x22)
@[expose] def decompress_ir_66 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [25],  -- %26
      .pure (.const32 0x28#32) [],  -- %27
      .pure .sub32 [1, 0],  -- %28
      .pure .subFlags32 [2, 1]  -- %29
    ],
    term := .condBr (.flags .EQ 0) 588 [28, 27, 11, 24, 14, 22, 23, 25, 26, 9, 21, 20, 8, 19, 17, 13, 18, 15, 12, 7, 6, 10, 16, 4, 5] 67 [26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 27, 13, 12, 11, 29, 10, 6, 7, 5, 28, 4] }

theorem decompress_blk66_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_66 decompress_blk_66 = true := by
  decide +kernel

theorem decompress_blk66_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 66 decompress_blk_66 == some decompress_ir_66) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_67 : List (BitVec 8) :=
  [0xb3#8, 0x1b#8, 0x3c#8, 0xa9#8, 0xe1#8, 0x03#8, 0x18#8, 0x2a#8, 0xe6#8, 0x03#8, 0x04#8, 0xaa#8, 0xaf#8, 0xd3#8, 0x3a#8, 0x29#8, 0xe4#8, 0x03#8, 0x05#8, 0xaa#8, 0xe5#8, 0x03#8, 0x17#8, 0x2a#8, 0xf7#8, 0x03#8, 0x19#8, 0xaa#8, 0xee#8, 0x03#8, 0x1c#8, 0x2a#8, 0xf4#8, 0x03#8, 0x0b#8, 0x2a#8, 0xfc#8, 0x03#8, 0x02#8, 0xaa#8, 0xf3#8, 0x03#8, 0x10#8, 0x2a#8, 0xf9#8, 0x03#8, 0x1b#8, 0x2a#8, 0xef#8, 0x03#8, 0x12#8, 0x2a#8, 0xf8#8, 0x03#8, 0x15#8, 0x2a#8, 0xfb#8, 0x03#8, 0x11#8, 0x2a#8, 0x1f#8, 0xa5#8, 0x00#8, 0x71#8, 0xa7#8, 0x03#8, 0x1f#8, 0xb8#8, 0xc1#8, 0x20#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_67 : FnMachBlock :=
  { startOff := 1704,
    insts := [
      { inst := .stp .W64 (.gpr 19#5) (.gpr 6#5) (.Offset (.gpr 29#5) 0xffffffffffffffc0#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 1#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 6#5) (.xzr) (.gpr 4#5) .LSL 0 },
      { inst := .stp .W32 (.gpr 15#5) (.gpr 20#5) (.Offset (.gpr 29#5) 0xffffffffffffffd4#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 4#5) (.xzr) (.gpr 5#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 5#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 23#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 14#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 20#5) (.xzr) (.gpr 11#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 28#5) (.xzr) (.gpr 2#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 19#5) (.xzr) (.gpr 16#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 25#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 15#5) (.xzr) (.gpr 18#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 24#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 27#5) (.xzr) (.gpr 17#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 41#12 false },
      { inst := .str .W32 (.gpr 7#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff0#64) }
    ],
    term := some { inst := .bCond .NE 0x418#64 } }

-- Block 67 (%0=x19, %1=x6, %2=x24, %3=x4, %4=x15, %5=x20, %6=x5, %7=x23, %8=x25, %9=x28, %10=x11, %11=x2, %12=x16, %13=x27, %14=x18, %15=x21, %16=x17, %17=x8, %18=x7, %19=x26, %20=x3, %21=x30, %22=x0, %23=x22)
@[expose] def decompress_ir_67 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 136) [],  -- %24
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %25
      .pure .add64 [1, 0],  -- %26
      .storePair64 0 26 25,  -- effect
      .pure (.const32 0x0#32) [],  -- %27
      .pure .trunc64to32 [25],  -- %28
      .pure .or32 [1, 0],  -- %29
      .pure (.const64 0x0#64) [],  -- %30
      .pure .or64 [0, 27],  -- %31
      .pure .trunc64to32 [27],  -- %32
      .pure .zext32to64 [0],  -- %33
      .pure .trunc64to32 [28],  -- %34
      .pure .zext32to64 [0],  -- %35
      .pure (.shl64Imm 32) [0],  -- %36
      .pure .or64 [3, 0],  -- %37
      .pure (.allocaAddr 0 136) [],  -- %38
      .pure (.const64 0xffffffffffffffd4#64) [],  -- %39
      .pure .add64 [1, 0],  -- %40
      .store .X64 0 3,  -- effect
      .pure (.const64 0x0#64) [],  -- %41
      .pure .or64 [0, 35],  -- %42
      .pure (.const32 0x0#32) [],  -- %43
      .pure .trunc64to32 [36],  -- %44
      .pure .or32 [1, 0],  -- %45
      .pure (.const64 0x0#64) [],  -- %46
      .pure .or64 [0, 38],  -- %47
      .pure (.const32 0x0#32) [],  -- %48
      .pure .trunc64to32 [39],  -- %49
      .pure .or32 [1, 0],  -- %50
      .pure (.const32 0x0#32) [],  -- %51
      .pure .trunc64to32 [41],  -- %52
      .pure .or32 [1, 0],  -- %53
      .pure (.const64 0x0#64) [],  -- %54
      .pure .or64 [0, 43],  -- %55
      .pure (.const32 0x0#32) [],  -- %56
      .pure .trunc64to32 [44],  -- %57
      .pure .or32 [1, 0],  -- %58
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
      .pure .trunc64to32 [53],  -- %71
      .pure (.const32 0x29#32) [],  -- %72
      .pure .sub32 [1, 0],  -- %73
      .pure .subFlags32 [2, 1],  -- %74
      .pure (.allocaAddr 0 136) [],  -- %75
      .pure (.const64 0xfffffffffffffff0#64) [],  -- %76
      .pure .add64 [1, 0],  -- %77
      .pure .trunc64to32 [59],  -- %78
      .store .W32 1 0,  -- effect
      .pure .zext32to64 [17],  -- %79
      .pure .zext32to64 [21],  -- %80
      .pure .zext32to64 [35],  -- %81
      .pure .zext32to64 [14],  -- %82
      .pure .zext32to64 [12],  -- %83
      .pure .zext32to64 [19],  -- %84
      .pure .zext32to64 [55],  -- %85
      .pure .zext32to64 [35],  -- %86
      .pure .zext32to64 [33],  -- %87
      .pure .zext32to64 [17],  -- %88
      .pure .zext32to64 [21],  -- %89
      .pure .zext32to64 [25],  -- %90
      .pure .zext32to64 [29],  -- %91
      .pure .zext32to64 [33],  -- %92
      .pure .zext32to64 [39],  -- %93
      .pure .zext32to64 [43],  -- %94
      .pure .zext32to64 [49],  -- %95
      .pure .zext32to64 [66]  -- %96
    ],
    term := .condBr (.flags .NE 22) 123 [77, 76, 17, 16, 65, 15, 14, 13, 41, 12, 75, 11, 49, 10, 9, 54, 73] 68 [8, 7, 6, 5, 4, 41, 3, 2, 49, 1, 54, 65, 0, 74, 77, 73, 75, 76] }

theorem decompress_blk67_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_67 decompress_blk_67 = true := by
  decide +kernel

theorem decompress_blk67_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 67 decompress_blk_67 == some decompress_ir_67) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_68 : List (BitVec 8) :=
  [0xf1#8, 0x03#8, 0x1b#8, 0x2a#8, 0xf5#8, 0x03#8, 0x18#8, 0x2a#8, 0xf2#8, 0x03#8, 0x0f#8, 0x2a#8, 0xfb#8, 0x03#8, 0x19#8, 0x2a#8, 0xf0#8, 0x03#8, 0x13#8, 0x2a#8, 0xe2#8, 0x03#8, 0x1c#8, 0xaa#8, 0xeb#8, 0x03#8, 0x14#8, 0x2a#8, 0xfc#8, 0x03#8, 0x0e#8, 0x2a#8, 0xf9#8, 0x03#8, 0x17#8, 0xaa#8, 0xaf#8, 0xd3#8, 0x7a#8, 0x29#8, 0xf7#8, 0x03#8, 0x05#8, 0x2a#8, 0xe5#8, 0x03#8, 0x04#8, 0xaa#8, 0xe4#8, 0x03#8, 0x06#8, 0xaa#8, 0xb3#8, 0x1b#8, 0x7c#8, 0xa9#8, 0xf8#8, 0x03#8, 0x01#8, 0x2a#8, 0xae#8, 0x07#8, 0x7e#8, 0xa9#8, 0x08#8, 0x24#8, 0x40#8, 0xb9#8, 0xa7#8, 0x03#8, 0x5f#8, 0xb8#8, 0xa2#8, 0x07#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_68 : FnMachBlock :=
  { startOff := 1776,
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
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) },
      { inst := .ldr .W32 .W32 false (.gpr 7#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff0#64) }
    ],
    term := some { inst := .b 0x1e88#64 } }

-- Block 68 (%0=x27, %1=x24, %2=x15, %3=x25, %4=x19, %5=x28, %6=x20, %7=x14, %8=x23, %9=x5, %10=x4, %11=x6, %12=x1, %13=x0, %14=x26, %15=x22, %16=x30, %17=x3)
@[expose] def decompress_ir_68 : BasicBlock :=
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
      .pure (.const64 0x24#64) [],  -- %70
      .pure .add64 [57, 0],  -- %71
      .load .W32 false false 0,  -- %72
      .pure (.allocaAddr 0 136) [],  -- %73
      .pure (.const64 0xfffffffffffffff0#64) [],  -- %74
      .pure .add64 [1, 0],  -- %75
      .load .W32 false false 0,  -- %76
      .pure .zext32to64 [0],  -- %77
      .pure .zext32to64 [40],  -- %78
      .pure .zext32to64 [6],  -- %79
      .pure .zext32to64 [15],  -- %80
      .pure .zext32to64 [51],  -- %81
      .pure .zext32to64 [32],  -- %82
      .pure .zext32to64 [35],  -- %83
      .pure .zext32to64 [57],  -- %84
      .pure .zext32to64 [61],  -- %85
      .pure .zext32to64 [45],  -- %86
      .pure .zext32to64 [66],  -- %87
      .pure .zext32to64 [35],  -- %88
      .pure .zext32to64 [56]  -- %89
    ],
    term := .jump 393 [75, 12, 11, 10, 76, 9, 8, 33, 74, 28, 73, 7, 6, 29, 5, 55, 72, 4, 3, 35, 2, 1, 0, 21, 47, 20] }

theorem decompress_blk68_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_68 decompress_blk_68 = true := by
  decide +kernel

theorem decompress_blk68_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 68 decompress_blk_68 == some decompress_ir_68) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_69 : List (BitVec 8) :=
  [0x1f#8, 0x29#8, 0x00#8, 0x71#8, 0x60#8, 0x15#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_69 : FnMachBlock :=
  { startOff := 1852,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 10#12 false }
    ],
    term := some { inst := .bCond .EQ 0x2ac#64 } }

-- Block 69 (%0=x8, %1=x0, %2=x21, %3=x26, %4=x3, %5=x25, %6=x19, %7=x6, %8=x5, %9=x24, %10=x27, %11=x28, %12=x15, %13=x30, %14=x1, %15=x23, %16=x14, %17=x20, %18=x4, %19=x22)
@[expose] def decompress_ir_69 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [19],  -- %20
      .pure (.const32 0xa#32) [],  -- %21
      .pure .sub32 [1, 0],  -- %22
      .pure .subFlags32 [2, 1]  -- %23
    ],
    term := .condBr (.flags .EQ 0) 99 [22, 21, 13, 14, 11, 18, 12, 6, 7, 17, 8, 15, 5, 16, 9, 4, 10, 19, 20] 70 [23, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 22, 4, 21] }

theorem decompress_blk69_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_69 decompress_blk_69 = true := by
  decide +kernel

theorem decompress_blk69_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 69 decompress_blk_69 == some decompress_ir_69) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_70 : List (BitVec 8) :=
  [0x1f#8, 0x2d#8, 0x00#8, 0x71#8, 0xe1#8, 0x1d#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_70 : FnMachBlock :=
  { startOff := 1860,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 11#12 false }
    ],
    term := some { inst := .bCond .NE 0x3bc#64 } }

-- Block 70 (%0=x8, %1=x26, %2=x3, %3=x25, %4=x19, %5=x6, %6=x5, %7=x24, %8=x27, %9=x28, %10=x15, %11=x30, %12=x1, %13=x23, %14=x14, %15=x20, %16=x4, %17=x0, %18=x22, %19=x21)
@[expose] def decompress_ir_70 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [19],  -- %20
      .pure (.const32 0xb#32) [],  -- %21
      .pure .sub32 [1, 0],  -- %22
      .pure .subFlags32 [2, 1]  -- %23
    ],
    term := .condBr (.flags .NE 0) 123 [22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 5] 71 [6, 4, 15, 16, 13, 20, 14, 8, 9, 19, 10, 17, 7, 18, 11, 5, 12, 21, 22] }

theorem decompress_blk70_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_70 decompress_blk_70 = true := by
  decide +kernel

theorem decompress_blk70_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 70 decompress_blk_70 == some decompress_ir_70) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_71 : List (BitVec 8) :=
  [0x08#8, 0x24#8, 0x40#8, 0xb9#8, 0xb2#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_71 : FnMachBlock :=
  { startOff := 1868,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) }
    ],
    term := some { inst := .b 0x2c8#64 } }

-- Block 71 (%0=x0, %1=x21, %2=x27, %3=x24, %4=x15, %5=x25, %6=x28, %7=x20, %8=x14, %9=x19, %10=x23, %11=x5, %12=x4, %13=x6, %14=x1, %15=x22, %16=x30, %17=x3, %18=x26)
@[expose] def decompress_ir_71 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x24#64) [],  -- %19
      .pure .add64 [19, 0],  -- %20
      .load .W32 false false 0,  -- %21
      .pure .zext32to64 [0]  -- %22
    ],
    term := .jump 102 [0, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk71_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_71 decompress_blk_71 = true := by
  decide +kernel

theorem decompress_blk71_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 71 decompress_blk_71 == some decompress_ir_71) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_72 : List (BitVec 8) :=
  [0xf9#8, 0x03#8, 0x1b#8, 0x2a#8, 0xf8#8, 0x03#8, 0x15#8, 0x2a#8, 0xfb#8, 0x03#8, 0x11#8, 0x2a#8, 0x1f#8, 0x51#8, 0x00#8, 0x71#8, 0x60#8, 0xab#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_72 : FnMachBlock :=
  { startOff := 1876,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 25#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 24#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 27#5) (.xzr) (.gpr 17#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 20#12 false }
    ],
    term := some { inst := .bCond .EQ 0x156c#64 } }

-- Block 72 (%0=x27, %1=x21, %2=x17, %3=x8, %4=x0, %5=x26, %6=x3, %7=x19, %8=x6, %9=x5, %10=x28, %11=x15, %12=x30, %13=x1, %14=x23, %15=x14, %16=x20, %17=x4, %18=x22)
@[expose] def decompress_ir_72 : BasicBlock :=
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
      .pure .trunc64to32 [24],  -- %28
      .pure (.const32 0x14#32) [],  -- %29
      .pure .sub32 [1, 0],  -- %30
      .pure .subFlags32 [2, 1],  -- %31
      .pure .zext32to64 [4],  -- %32
      .pure .zext32to64 [8],  -- %33
      .pure .zext32to64 [12],  -- %34
      .pure .zext32to64 [13],  -- %35
      .pure .zext32to64 [11],  -- %36
      .pure .zext32to64 [9]  -- %37
    ],
    term := .condBr (.flags .EQ 6) 293 [33, 5, 4, 26, 3, 23, 27, 21, 22, 30, 28, 20, 29, 24, 19, 25, 31, 32] 73 [34, 32, 31, 2, 30, 29, 28, 1, 0, 27, 26, 25, 24, 23, 22, 21, 20, 33, 19] }

theorem decompress_blk72_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_72 decompress_blk_72 = true := by
  decide +kernel

theorem decompress_blk72_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 72 decompress_blk_72 == some decompress_ir_72) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_73 : List (BitVec 8) :=
  [0x1f#8, 0x55#8, 0x00#8, 0x71#8, 0xc1#8, 0x1c#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_73 : FnMachBlock :=
  { startOff := 1896,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 21#12 false }
    ],
    term := some { inst := .bCond .NE 0x398#64 } }

-- Block 73 (%0=x8, %1=x26, %2=x3, %3=x25, %4=x19, %5=x6, %6=x5, %7=x24, %8=x27, %9=x28, %10=x15, %11=x30, %12=x1, %13=x23, %14=x14, %15=x20, %16=x4, %17=x0, %18=x22)
@[expose] def decompress_ir_73 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [18],  -- %19
      .pure (.const32 0x15#32) [],  -- %20
      .pure .sub32 [1, 0],  -- %21
      .pure .subFlags32 [2, 1]  -- %22
    ],
    term := .condBr (.flags .NE 0) 123 [21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 4] 74 [5, 14, 15, 19, 9, 13, 7, 8, 12, 18, 16, 6, 17, 10, 4, 11, 20, 21] }

theorem decompress_blk73_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_73 decompress_blk_73 = true := by
  decide +kernel

theorem decompress_blk73_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 73 decompress_blk_73 == some decompress_ir_73) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_74 : List (BitVec 8) :=
  [0x08#8, 0x24#8, 0x40#8, 0xb9#8, 0x62#8, 0x05#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_74 : FnMachBlock :=
  { startOff := 1904,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) }
    ],
    term := some { inst := .b 0x1588#64 } }

-- Block 74 (%0=x0, %1=x27, %2=x24, %3=x25, %4=x23, %5=x28, %6=x20, %7=x14, %8=x15, %9=x19, %10=x5, %11=x4, %12=x6, %13=x1, %14=x22, %15=x30, %16=x3, %17=x26)
@[expose] def decompress_ir_74 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x24#64) [],  -- %18
      .pure .add64 [18, 0],  -- %19
      .load .W32 false false 0,  -- %20
      .pure .zext32to64 [0]  -- %21
    ],
    term := .jump 296 [0, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk74_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_74 decompress_blk_74 = true := by
  decide +kernel

theorem decompress_blk74_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 74 decompress_blk_74 == some decompress_ir_74) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_75 : List (BitVec 8) :=
  [0x1f#8, 0x3d#8, 0x00#8, 0x71#8, 0x40#8, 0x16#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_75 : FnMachBlock :=
  { startOff := 1912,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 15#12 false }
    ],
    term := some { inst := .bCond .EQ 0x2c8#64 } }

-- Block 75 (%0=x8, %1=x0, %2=x24, %3=x4, %4=x5, %5=x23, %6=x25, %7=x28, %8=x11, %9=x2, %10=x16, %11=x27, %12=x18, %13=x21, %14=x17, %15=x26, %16=x3, %17=x30, %18=x7, %19=x22, %20=x6, %21=x20, %22=x15, %23=x19, %24=x14, %25=x1)
@[expose] def decompress_ir_75 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [25],  -- %26
      .pure (.const32 0xf#32) [],  -- %27
      .pure .sub32 [1, 0],  -- %28
      .pure .subFlags32 [2, 1]  -- %29
    ],
    term := .condBr (.flags .EQ 0) 106 [28, 13, 17, 23, 20, 16, 12, 27, 19, 15, 14, 11, 21, 26, 25, 24, 22, 18, 10, 9, 8, 7, 6, 5, 4] 76 [27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 29, 14, 13, 12, 28, 10] }

theorem decompress_blk75_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_75 decompress_blk_75 = true := by
  decide +kernel

theorem decompress_blk75_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 75 decompress_blk_75 == some decompress_ir_75) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_76 : List (BitVec 8) :=
  [0xe1#8, 0x03#8, 0x18#8, 0x2a#8, 0xe6#8, 0x03#8, 0x04#8, 0xaa#8, 0xe4#8, 0x03#8, 0x05#8, 0xaa#8, 0xe5#8, 0x03#8, 0x17#8, 0x2a#8, 0xf7#8, 0x03#8, 0x19#8, 0xaa#8, 0xee#8, 0x03#8, 0x1c#8, 0x2a#8, 0xf4#8, 0x03#8, 0x0b#8, 0x2a#8, 0xfc#8, 0x03#8, 0x02#8, 0xaa#8, 0xf3#8, 0x03#8, 0x10#8, 0x2a#8, 0xf9#8, 0x03#8, 0x1b#8, 0x2a#8, 0xef#8, 0x03#8, 0x12#8, 0x2a#8, 0xf8#8, 0x03#8, 0x15#8, 0x2a#8, 0xfb#8, 0x03#8, 0x11#8, 0x2a#8, 0x1f#8, 0x41#8, 0x00#8, 0x71#8, 0x61#8, 0x1a#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_76 : FnMachBlock :=
  { startOff := 1920,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 1#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 6#5) (.xzr) (.gpr 4#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 4#5) (.xzr) (.gpr 5#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 5#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 23#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 14#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 20#5) (.xzr) (.gpr 11#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 28#5) (.xzr) (.gpr 2#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 19#5) (.xzr) (.gpr 16#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 25#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 15#5) (.xzr) (.gpr 18#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 24#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 27#5) (.xzr) (.gpr 17#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 16#12 false }
    ],
    term := some { inst := .bCond .NE 0x34c#64 } }

-- Block 76 (%0=x24, %1=x4, %2=x5, %3=x23, %4=x25, %5=x28, %6=x11, %7=x2, %8=x16, %9=x27, %10=x18, %11=x21, %12=x17, %13=x8, %14=x26, %15=x3, %16=x30, %17=x0, %18=x22)
@[expose] def decompress_ir_76 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %19
      .pure .trunc64to32 [19],  -- %20
      .pure .or32 [1, 0],  -- %21
      .pure (.const64 0x0#64) [],  -- %22
      .pure .or64 [0, 21],  -- %23
      .pure (.const64 0x0#64) [],  -- %24
      .pure .or64 [0, 22],  -- %25
      .pure (.const32 0x0#32) [],  -- %26
      .pure .trunc64to32 [23],  -- %27
      .pure .or32 [1, 0],  -- %28
      .pure (.const64 0x0#64) [],  -- %29
      .pure .or64 [0, 25],  -- %30
      .pure (.const32 0x0#32) [],  -- %31
      .pure .trunc64to32 [26],  -- %32
      .pure .or32 [1, 0],  -- %33
      .pure (.const32 0x0#32) [],  -- %34
      .pure .trunc64to32 [28],  -- %35
      .pure .or32 [1, 0],  -- %36
      .pure (.const64 0x0#64) [],  -- %37
      .pure .or64 [0, 30],  -- %38
      .pure (.const32 0x0#32) [],  -- %39
      .pure .trunc64to32 [31],  -- %40
      .pure .or32 [1, 0],  -- %41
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
      .pure .trunc64to32 [40],  -- %54
      .pure (.const32 0x10#32) [],  -- %55
      .pure .sub32 [1, 0],  -- %56
      .pure .subFlags32 [2, 1],  -- %57
      .pure .zext32to64 [13],  -- %58
      .pure .zext32to64 [17],  -- %59
      .pure .zext32to64 [31],  -- %60
      .pure .zext32to64 [10],  -- %61
      .pure .zext32to64 [8],  -- %62
      .pure .zext32to64 [15],  -- %63
      .pure .zext32to64 [42],  -- %64
      .pure .zext32to64 [31],  -- %65
      .pure .zext32to64 [29],  -- %66
      .pure .zext32to64 [13],  -- %67
      .pure .zext32to64 [17],  -- %68
      .pure .zext32to64 [21],  -- %69
      .pure .zext32to64 [25],  -- %70
      .pure .zext32to64 [29],  -- %71
      .pure .zext32to64 [35],  -- %72
      .pure .zext32to64 [39],  -- %73
      .pure .zext32to64 [45],  -- %74
      .pure .zext32to64 [53]  -- %75
    ],
    term := .condBr (.flags .NE 18) 123 [61, 60, 17, 16, 52, 15, 14, 13, 37, 12, 59, 11, 45, 10, 9, 50, 57] 77 [58, 61, 8, 7, 6, 5, 4, 37, 3, 2, 45, 1, 50, 52, 0, 57, 59, 60] }

theorem decompress_blk76_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_76 decompress_blk_76 = true := by
  decide +kernel

theorem decompress_blk76_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 76 decompress_blk_76 == some decompress_ir_76) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_77 : List (BitVec 8) :=
  [0x08#8, 0x24#8, 0x40#8, 0xb9#8, 0x66#8, 0x04#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_77 : FnMachBlock :=
  { startOff := 1980,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) }
    ],
    term := some { inst := .b 0x1198#64 } }

-- Block 77 (%0=x0, %1=x26, %2=x27, %3=x24, %4=x15, %5=x25, %6=x19, %7=x28, %8=x20, %9=x14, %10=x23, %11=x5, %12=x4, %13=x6, %14=x1, %15=x22, %16=x30, %17=x3)
@[expose] def decompress_ir_77 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x24#64) [],  -- %18
      .pure .add64 [18, 0],  -- %19
      .load .W32 false false 0,  -- %20
      .pure .zext32to64 [0]  -- %21
    ],
    term := .jump 261 [0, 20, 21, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk77_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_77 decompress_blk_77 = true := by
  decide +kernel

theorem decompress_blk77_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 77 decompress_blk_77 == some decompress_ir_77) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_78 : List (BitVec 8) :=
  [0xe1#8, 0x03#8, 0x18#8, 0x2a#8, 0xe6#8, 0x03#8, 0x04#8, 0xaa#8, 0xe4#8, 0x03#8, 0x05#8, 0xaa#8, 0xe5#8, 0x03#8, 0x17#8, 0x2a#8, 0xf7#8, 0x03#8, 0x19#8, 0xaa#8, 0xee#8, 0x03#8, 0x1c#8, 0x2a#8, 0xf4#8, 0x03#8, 0x0b#8, 0x2a#8, 0xfc#8, 0x03#8, 0x02#8, 0xaa#8, 0xf3#8, 0x03#8, 0x10#8, 0x2a#8, 0xf9#8, 0x03#8, 0x1b#8, 0x2a#8, 0xef#8, 0x03#8, 0x12#8, 0x2a#8, 0xf8#8, 0x03#8, 0x15#8, 0x2a#8, 0xfb#8, 0x03#8, 0x11#8, 0x2a#8, 0x1f#8, 0x65#8, 0x00#8, 0x71#8, 0x80#8, 0x12#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_78 : FnMachBlock :=
  { startOff := 1988,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 1#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 6#5) (.xzr) (.gpr 4#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 4#5) (.xzr) (.gpr 5#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 5#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 23#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 14#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 20#5) (.xzr) (.gpr 11#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 28#5) (.xzr) (.gpr 2#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 19#5) (.xzr) (.gpr 16#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 25#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 15#5) (.xzr) (.gpr 18#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 24#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 27#5) (.xzr) (.gpr 17#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 25#12 false }
    ],
    term := some { inst := .bCond .EQ 0x250#64 } }

-- Block 78 (%0=x24, %1=x4, %2=x5, %3=x23, %4=x25, %5=x28, %6=x11, %7=x2, %8=x16, %9=x27, %10=x18, %11=x21, %12=x17, %13=x8, %14=x0, %15=x26, %16=x3, %17=x30, %18=x22)
@[expose] def decompress_ir_78 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %19
      .pure .trunc64to32 [19],  -- %20
      .pure .or32 [1, 0],  -- %21
      .pure (.const64 0x0#64) [],  -- %22
      .pure .or64 [0, 21],  -- %23
      .pure (.const64 0x0#64) [],  -- %24
      .pure .or64 [0, 22],  -- %25
      .pure (.const32 0x0#32) [],  -- %26
      .pure .trunc64to32 [23],  -- %27
      .pure .or32 [1, 0],  -- %28
      .pure (.const64 0x0#64) [],  -- %29
      .pure .or64 [0, 25],  -- %30
      .pure (.const32 0x0#32) [],  -- %31
      .pure .trunc64to32 [26],  -- %32
      .pure .or32 [1, 0],  -- %33
      .pure (.const32 0x0#32) [],  -- %34
      .pure .trunc64to32 [28],  -- %35
      .pure .or32 [1, 0],  -- %36
      .pure (.const64 0x0#64) [],  -- %37
      .pure .or64 [0, 30],  -- %38
      .pure (.const32 0x0#32) [],  -- %39
      .pure .trunc64to32 [31],  -- %40
      .pure .or32 [1, 0],  -- %41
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
      .pure .trunc64to32 [40],  -- %54
      .pure (.const32 0x19#32) [],  -- %55
      .pure .sub32 [1, 0],  -- %56
      .pure .subFlags32 [2, 1],  -- %57
      .pure .zext32to64 [4],  -- %58
      .pure .zext32to64 [8],  -- %59
      .pure .zext32to64 [12],  -- %60
      .pure .zext32to64 [16],  -- %61
      .pure .zext32to64 [20],  -- %62
      .pure .zext32to64 [26],  -- %63
      .pure .zext32to64 [30],  -- %64
      .pure .zext32to64 [36],  -- %65
      .pure .zext32to64 [44],  -- %66
      .pure .zext32to64 [22],  -- %67
      .pure .zext32to64 [26],  -- %68
      .pure .zext32to64 [40],  -- %69
      .pure .zext32to64 [19],  -- %70
      .pure .zext32to64 [17],  -- %71
      .pure .zext32to64 [24],  -- %72
      .pure .zext32to64 [51],  -- %73
      .pure .zext32to64 [40],  -- %74
      .pure .zext32to64 [38]  -- %75
    ],
    term := .condBr (.flags .EQ 18) 107 [61, 17, 59, 60, 16, 15, 14, 13, 37, 12, 11, 45, 10, 50, 52, 9, 57, 58] 79 [62, 60, 59, 8, 7, 52, 6, 5, 4, 37, 3, 58, 2, 45, 1, 0, 50, 61, 57] }

theorem decompress_blk78_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_78 decompress_blk_78 = true := by
  decide +kernel

theorem decompress_blk78_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 78 decompress_blk_78 == some decompress_ir_78) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_79 : List (BitVec 8) :=
  [0x1f#8, 0x69#8, 0x00#8, 0x71#8, 0x01#8, 0x18#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_79 : FnMachBlock :=
  { startOff := 2048,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 26#12 false }
    ],
    term := some { inst := .bCond .NE 0x300#64 } }

-- Block 79 (%0=x8, %1=x26, %2=x3, %3=x25, %4=x19, %5=x6, %6=x5, %7=x24, %8=x27, %9=x28, %10=x15, %11=x30, %12=x1, %13=x23, %14=x14, %15=x20, %16=x4, %17=x0, %18=x22)
@[expose] def decompress_ir_79 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [18],  -- %19
      .pure (.const32 0x1a#32) [],  -- %20
      .pure .sub32 [1, 0],  -- %21
      .pure .subFlags32 [2, 1]  -- %22
    ],
    term := .condBr (.flags .NE 0) 123 [21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 4] 80 [5, 20, 21, 14, 15, 12, 19, 18, 13, 7, 8, 9, 16, 6, 17, 10, 4, 11] }

theorem decompress_blk79_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_79 decompress_blk_79 = true := by
  decide +kernel

theorem decompress_blk79_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 79 decompress_blk_79 == some decompress_ir_79) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_80 : List (BitVec 8) :=
  [0x08#8, 0x24#8, 0x40#8, 0xb9#8, 0xa3#8, 0x83#8, 0x1b#8, 0xb8#8, 0x73#8, 0x05#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_80 : FnMachBlock :=
  { startOff := 2056,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) },
      { inst := .str .W32 (.gpr 3#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffb8#64) }
    ],
    term := some { inst := .b 0x15cc#64 } }

-- Block 80 (%0=x0, %1=x3, %2=x26, %3=x27, %4=x24, %5=x15, %6=x25, %7=x19, %8=x28, %9=x20, %10=x14, %11=x23, %12=x5, %13=x4, %14=x6, %15=x1, %16=x22, %17=x30)
@[expose] def decompress_ir_80 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x24#64) [],  -- %18
      .pure .add64 [18, 0],  -- %19
      .load .W32 false false 0,  -- %20
      .pure (.allocaAddr 0 136) [],  -- %21
      .pure (.const64 0xffffffffffffffb8#64) [],  -- %22
      .pure .add64 [1, 0],  -- %23
      .pure .trunc64to32 [22],  -- %24
      .store .W32 1 0,  -- effect
      .pure .zext32to64 [4]  -- %25
    ],
    term := .jump 311 [23, 0, 25, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8] }

theorem decompress_blk80_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_80 decompress_blk_80 = true := by
  decide +kernel

theorem decompress_blk80_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 80 decompress_blk_80 == some decompress_ir_80) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_81 : List (BitVec 8) :=
  [0xe2#8, 0x03#8, 0x1c#8, 0xaa#8, 0xfc#8, 0x03#8, 0x0e#8, 0x2a#8, 0xf8#8, 0x03#8, 0x01#8, 0x2a#8, 0xae#8, 0x07#8, 0x7e#8, 0xa9#8, 0xba#8, 0x43#8, 0x1b#8, 0xb8#8, 0xf0#8, 0x03#8, 0x13#8, 0x2a#8, 0xe7#8, 0x03#8, 0x14#8, 0x2a#8, 0xb4#8, 0x83#8, 0x5d#8, 0xb8#8, 0xba#8, 0x03#8, 0x5f#8, 0xb8#8, 0xb3#8, 0x03#8, 0x5c#8, 0xf8#8, 0xf2#8, 0x03#8, 0x0f#8, 0x2a#8, 0xef#8, 0x03#8, 0x09#8, 0x2a#8]

@[expose] def decompress_blk_81 : FnMachBlock :=
  { startOff := 2068,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 28#5) (.xzr) (.gpr 14#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 24#5) (.xzr) (.gpr 1#5) .LSL 0 },
      { inst := .ldp .W64 false (.gpr 14#5) (.gpr 1#5) (.Offset (.gpr 29#5) 0xffffffffffffffe0#64) },
      { inst := .str .W32 (.gpr 26#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffb4#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 16#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 7#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 20#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffd8#64) },
      { inst := .ldr .W32 .W32 false (.gpr 26#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff0#64) },
      { inst := .ldr .W64 .X64 false (.gpr 19#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffc0#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 18#5) (.xzr) (.gpr 15#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 15#5) (.xzr) (.gpr 9#5) .LSL 0 }
    ],
    term := none }

-- Block 81 (%0=x28, %1=x14, %2=x1, %3=x26, %4=x19, %5=x20, %6=x15, %7=x9, %8=x0, %9=x6, %10=x4, %11=x5, %12=x23, %13=x25, %14=x27, %15=x21, %16=x17, %17=x22, %18=x30, %19=x3)
@[expose] def decompress_ir_81 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %20
      .pure .or64 [0, 20],  -- %21
      .pure (.const32 0x0#32) [],  -- %22
      .pure .trunc64to32 [21],  -- %23
      .pure .or32 [1, 0],  -- %24
      .pure (.const32 0x0#32) [],  -- %25
      .pure .trunc64to32 [23],  -- %26
      .pure .or32 [1, 0],  -- %27
      .pure (.allocaAddr 0 136) [],  -- %28
      .pure (.const64 0xffffffffffffffe0#64) [],  -- %29
      .pure .add64 [1, 0],  -- %30
      .loadPair64 0,  -- %31..%32
      .pure (.allocaAddr 0 136) [],  -- %33
      .pure (.const64 0xffffffffffffffb4#64) [],  -- %34
      .pure .add64 [1, 0],  -- %35
      .pure .trunc64to32 [32],  -- %36
      .store .W32 1 0,  -- effect
      .pure (.const32 0x0#32) [],  -- %37
      .pure .trunc64to32 [33],  -- %38
      .pure .or32 [1, 0],  -- %39
      .pure (.const32 0x0#32) [],  -- %40
      .pure .trunc64to32 [35],  -- %41
      .pure .or32 [1, 0],  -- %42
      .pure (.allocaAddr 0 136) [],  -- %43
      .pure (.const64 0xffffffffffffffd8#64) [],  -- %44
      .pure .add64 [1, 0],  -- %45
      .load .W32 false false 0,  -- %46
      .pure (.allocaAddr 0 136) [],  -- %47
      .pure (.const64 0xfffffffffffffff0#64) [],  -- %48
      .pure .add64 [1, 0],  -- %49
      .load .W32 false false 0,  -- %50
      .pure (.allocaAddr 0 136) [],  -- %51
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %52
      .pure .add64 [1, 0],  -- %53
      .load .X64 false true 0,  -- %54
      .pure (.const32 0x0#32) [],  -- %55
      .pure .trunc64to32 [49],  -- %56
      .pure .or32 [1, 0],  -- %57
      .pure (.const32 0x0#32) [],  -- %58
      .pure .trunc64to32 [51],  -- %59
      .pure .or32 [1, 0],  -- %60
      .pure .zext32to64 [10],  -- %61
      .pure .zext32to64 [34],  -- %62
      .pure .zext32to64 [16],  -- %63
      .pure .zext32to64 [39],  -- %64
      .pure .zext32to64 [22],  -- %65
      .pure .zext32to64 [26],  -- %66
      .pure .zext32to64 [9],  -- %67
      .pure .zext32to64 [7]  -- %68
    ],
    term := .jump 82 [60, 7, 6, 14, 59, 58, 57, 5, 56, 55, 4, 3, 47, 2, 54, 1, 53, 52, 51, 50, 0, 49, 37, 36] }

theorem decompress_blk81_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_81 decompress_blk_81 = true := by
  decide +kernel

theorem decompress_blk81_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 81 decompress_blk_81 == some decompress_ir_81) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_82 : List (BitVec 8) :=
  [0x08#8, 0x24#8, 0x40#8, 0xb9#8, 0xc9#8, 0x03#8, 0x80#8, 0x52#8, 0x09#8, 0x08#8, 0x00#8, 0xb9#8, 0x1f#8, 0x0d#8, 0x00#8, 0x71#8, 0x0b#8, 0x2d#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_82 : FnMachBlock :=
  { startOff := 2116,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x1e#16 0 },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 0#5) 0x8#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 3#12 false }
    ],
    term := some { inst := .bCond .LT 0x5a0#64 } }

-- Block 82 (%0=x0, %1=x26, %2=x24, %3=x19, %4=x6, %5=x4, %6=x5, %7=x20, %8=x23, %9=x25, %10=x28, %11=x7, %12=x2, %13=x16, %14=x27, %15=x18, %16=x21, %17=x17, %18=x22, %19=x30, %20=x15, %21=x3, %22=x14, %23=x1)
@[expose] def decompress_ir_82 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x24#64) [],  -- %24
      .pure .add64 [24, 0],  -- %25
      .load .W32 false false 0,  -- %26
      .pure (.const32 0x1e#32) [],  -- %27
      .pure (.const64 0x8#64) [],  -- %28
      .pure .add64 [28, 0],  -- %29
      .store .W32 0 2,  -- effect
      .pure (.const32 0x3#32) [],  -- %30
      .pure .sub32 [4, 0],  -- %31
      .pure .subFlags32 [5, 1],  -- %32
      .pure .zext32to64 [6],  -- %33
      .pure .zext32to64 [7]  -- %34
    ],
    term := .condBr (.flags .LT 2) 147 [34, 1, 23, 33, 16, 30, 15, 27, 14, 31, 19, 22, 13, 18, 24, 28, 17, 26, 21, 20, 32, 12, 29, 25, 11] 83 [34, 0, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 13, 12, 11] }

theorem decompress_blk82_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_82 decompress_blk_82 = true := by
  decide +kernel

theorem decompress_blk82_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 82 decompress_blk_82 == some decompress_ir_82) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_83 : List (BitVec 8) :=
  [0x0b#8, 0x20#8, 0x40#8, 0xb9#8]

@[expose] def decompress_blk_83 : FnMachBlock :=
  { startOff := 2136,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.gpr 0#5) 0x20#64) }
    ],
    term := none }

-- Block 83 (%0=x0, %1=x8, %2=x26, %3=x24, %4=x19, %5=x6, %6=x4, %7=x5, %8=x20, %9=x23, %10=x25, %11=x28, %12=x7, %13=x2, %14=x16, %15=x27, %16=x18, %17=x21, %18=x17, %19=x22, %20=x30, %21=x3, %22=x14, %23=x1)
@[expose] def decompress_ir_83 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x20#64) [],  -- %24
      .pure .add64 [24, 0],  -- %25
      .load .W32 false false 0,  -- %26
      .pure .zext32to64 [0]  -- %27
    ],
    term := .jump 84 [26, 0, 27, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk83_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_83 decompress_blk_83 = true := by
  decide +kernel

theorem decompress_blk83_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 83 decompress_blk_83 == some decompress_ir_83) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_84 : List (BitVec 8) :=
  [0x08#8, 0x0d#8, 0x00#8, 0x51#8, 0x69#8, 0x25#8, 0xc8#8, 0x1a#8, 0x08#8, 0x24#8, 0x00#8, 0xb9#8, 0x2f#8, 0x09#8, 0x00#8, 0x12#8, 0xe9#8, 0x09#8, 0x00#8, 0x51#8, 0x3f#8, 0x15#8, 0x00#8, 0x71#8, 0x22#8, 0x34#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_84 : FnMachBlock :=
  { startOff := 2140,
    insts := [
      { inst := .addSubImm .W32 .SUB (.gpr 8#5) (.gpr 8#5) 3#12 false },
      { inst := .dataProc2 .W32 .LSRV (.gpr 9#5) (.gpr 11#5) (.gpr 8#5) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) },
      { inst := .logicalImm .W32 .AND (.gpr 15#5) (.gpr 9#5) 0x700000007#64 },
      { inst := .addSubImm .W32 .SUB (.gpr 9#5) (.gpr 15#5) 2#12 false },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 9#5) 5#12 false }
    ],
    term := some { inst := .bCond .CS 0x684#64 } }

-- Block 84 (%0=x8, %1=x11, %2=x0, %3=x26, %4=x24, %5=x19, %6=x6, %7=x4, %8=x5, %9=x20, %10=x23, %11=x25, %12=x28, %13=x7, %14=x2, %15=x16, %16=x27, %17=x18, %18=x21, %19=x17, %20=x22, %21=x30, %22=x3, %23=x14, %24=x1)
@[expose] def decompress_ir_84 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [24],  -- %25
      .pure (.const32 0x3#32) [],  -- %26
      .pure .sub32 [1, 0],  -- %27
      .pure .trunc64to32 [26],  -- %28
      .pure .lsr32 [0, 1],  -- %29
      .pure (.const64 0x24#64) [],  -- %30
      .pure .add64 [28, 0],  -- %31
      .store .W32 0 4,  -- effect
      .pure (.const32 0x7#32) [],  -- %32
      .pure .and32 [3, 0],  -- %33
      .pure (.const32 0x2#32) [],  -- %34
      .pure .sub32 [1, 0],  -- %35
      .pure (.const32 0x5#32) [],  -- %36
      .pure .sub32 [1, 0],  -- %37
      .pure .subFlags32 [2, 1],  -- %38
      .pure .zext32to64 [5],  -- %39
      .pure .zext32to64 [6],  -- %40
      .pure .zext32to64 [13]  -- %41
    ],
    term := .condBr (.flags .CS 3) 159 [28, 38, 21, 35, 20, 32, 2, 36, 24, 27, 19, 23, 29, 33, 22, 31, 26, 25, 37, 18, 34, 30, 17] 85 [38, 37, 36, 35, 34, 33, 1, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 0, 39, 21, 20, 19] }

theorem decompress_blk84_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_84 decompress_blk_84 = true := by
  decide +kernel

theorem decompress_blk84_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 84 decompress_blk_84 == some decompress_ir_84) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_85 : List (BitVec 8) :=
  [0xba#8, 0x03#8, 0x1f#8, 0xb8#8, 0xba#8, 0x43#8, 0x5b#8, 0xb8#8, 0xe1#8, 0x03#8, 0x18#8, 0x2a#8, 0xb3#8, 0x1b#8, 0x3c#8, 0xa9#8, 0xe6#8, 0x03#8, 0x04#8, 0xaa#8, 0xe4#8, 0x03#8, 0x05#8, 0xaa#8, 0xaf#8, 0xd3#8, 0x3a#8, 0x29#8, 0xe5#8, 0x03#8, 0x17#8, 0x2a#8, 0xf7#8, 0x03#8, 0x19#8, 0xaa#8, 0xee#8, 0x03#8, 0x1c#8, 0x2a#8, 0xf4#8, 0x03#8, 0x07#8, 0x2a#8, 0xfc#8, 0x03#8, 0x02#8, 0xaa#8, 0xf3#8, 0x03#8, 0x10#8, 0x2a#8, 0xf9#8, 0x03#8, 0x1b#8, 0x2a#8, 0xef#8, 0x03#8, 0x12#8, 0x2a#8, 0xf8#8, 0x03#8, 0x15#8, 0x2a#8, 0xfb#8, 0x03#8, 0x11#8, 0x2a#8]

@[expose] def decompress_blk_85 : FnMachBlock :=
  { startOff := 2168,
    insts := [
      { inst := .str .W32 (.gpr 26#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 26#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffb4#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 1#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .stp .W64 (.gpr 19#5) (.gpr 6#5) (.Offset (.gpr 29#5) 0xffffffffffffffc0#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 6#5) (.xzr) (.gpr 4#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 4#5) (.xzr) (.gpr 5#5) .LSL 0 },
      { inst := .stp .W32 (.gpr 15#5) (.gpr 20#5) (.Offset (.gpr 29#5) 0xffffffffffffffd4#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 5#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 23#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 14#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 20#5) (.xzr) (.gpr 7#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 28#5) (.xzr) (.gpr 2#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 19#5) (.xzr) (.gpr 16#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 25#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 15#5) (.xzr) (.gpr 18#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 24#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 27#5) (.xzr) (.gpr 17#5) .LSL 0 }
    ],
    term := none }

-- Block 85 (%0=x26, %1=x24, %2=x19, %3=x6, %4=x4, %5=x5, %6=x15, %7=x20, %8=x23, %9=x25, %10=x28, %11=x7, %12=x2, %13=x16, %14=x27, %15=x18, %16=x21, %17=x17, %18=x8, %19=x0, %20=x22, %21=x30, %22=x3)
@[expose] def decompress_ir_85 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 136) [],  -- %23
      .pure (.const64 0xfffffffffffffff0#64) [],  -- %24
      .pure .add64 [1, 0],  -- %25
      .pure .trunc64to32 [25],  -- %26
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 136) [],  -- %27
      .pure (.const64 0xffffffffffffffb4#64) [],  -- %28
      .pure .add64 [1, 0],  -- %29
      .load .W32 false false 0,  -- %30
      .pure (.const32 0x0#32) [],  -- %31
      .pure .trunc64to32 [30],  -- %32
      .pure .or32 [1, 0],  -- %33
      .pure (.allocaAddr 0 136) [],  -- %34
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %35
      .pure .add64 [1, 0],  -- %36
      .storePair64 0 34 33,  -- effect
      .pure (.const64 0x0#64) [],  -- %37
      .pure .or64 [0, 33],  -- %38
      .pure (.const64 0x0#64) [],  -- %39
      .pure .or64 [0, 34],  -- %40
      .pure .trunc64to32 [34],  -- %41
      .pure .zext32to64 [0],  -- %42
      .pure .trunc64to32 [35],  -- %43
      .pure .zext32to64 [0],  -- %44
      .pure (.shl64Imm 32) [0],  -- %45
      .pure .or64 [3, 0],  -- %46
      .pure (.allocaAddr 0 136) [],  -- %47
      .pure (.const64 0xffffffffffffffd4#64) [],  -- %48
      .pure .add64 [1, 0],  -- %49
      .store .X64 0 3,  -- effect
      .pure (.const32 0x0#32) [],  -- %50
      .pure .trunc64to32 [42],  -- %51
      .pure .or32 [1, 0],  -- %52
      .pure (.const64 0x0#64) [],  -- %53
      .pure .or64 [0, 44],  -- %54
      .pure (.const32 0x0#32) [],  -- %55
      .pure .trunc64to32 [45],  -- %56
      .pure .or32 [1, 0],  -- %57
      .pure (.const32 0x0#32) [],  -- %58
      .pure .trunc64to32 [47],  -- %59
      .pure .or32 [1, 0],  -- %60
      .pure (.const64 0x0#64) [],  -- %61
      .pure .or64 [0, 49],  -- %62
      .pure (.const32 0x0#32) [],  -- %63
      .pure .trunc64to32 [50],  -- %64
      .pure .or32 [1, 0],  -- %65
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
      .pure .zext32to64 [47],  -- %78
      .pure .zext32to64 [1],  -- %79
      .pure .zext32to64 [5],  -- %80
      .pure .zext32to64 [9],  -- %81
      .pure .zext32to64 [13],  -- %82
      .pure .zext32to64 [17],  -- %83
      .pure .zext32to64 [23],  -- %84
      .pure .zext32to64 [27],  -- %85
      .pure .zext32to64 [33],  -- %86
      .pure .zext32to64 [53]  -- %87
    ],
    term := .jump 86 [9, 69, 68, 8, 7, 6, 5, 4, 25, 3, 2, 33, 1, 47, 49, 0, 67, 66, 65] }

theorem decompress_blk85_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_85 decompress_blk_85 = true := by
  decide +kernel

theorem decompress_blk85_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 85 decompress_blk_85 == some decompress_ir_85) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_86 : List (BitVec 8) :=
  [0xe7#8, 0x03#8, 0x1a#8, 0x2a#8, 0xe9#8, 0x03#8, 0x80#8, 0x52#8, 0x1f#8, 0x3d#8, 0x00#8, 0x71#8, 0x09#8, 0x08#8, 0x00#8, 0xb9#8, 0xeb#8, 0x1b#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_86 : FnMachBlock :=
  { startOff := 2236,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 7#5) (.xzr) (.gpr 26#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x1f#16 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 15#12 false },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 0#5) 0x8#64) }
    ],
    term := some { inst := .bCond .LT 0x37c#64 } }

-- Block 86 (%0=x26, %1=x8, %2=x0, %3=x27, %4=x24, %5=x15, %6=x25, %7=x19, %8=x28, %9=x20, %10=x14, %11=x23, %12=x5, %13=x4, %14=x6, %15=x1, %16=x22, %17=x30, %18=x3)
@[expose] def decompress_ir_86 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %19
      .pure .trunc64to32 [19],  -- %20
      .pure .or32 [1, 0],  -- %21
      .pure (.const32 0x1f#32) [],  -- %22
      .pure .trunc64to32 [21],  -- %23
      .pure (.const32 0xf#32) [],  -- %24
      .pure .sub32 [1, 0],  -- %25
      .pure .subFlags32 [2, 1],  -- %26
      .pure (.const64 0x8#64) [],  -- %27
      .pure .add64 [25, 0],  -- %28
      .store .W32 0 6,  -- effect
      .pure .zext32to64 [7],  -- %29
      .pure .zext32to64 [8]  -- %30
    ],
    term := .condBr (.flags .LT 4) 134 [28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 29, 1, 14, 13, 12] 87 [26, 25, 22, 21, 20, 15, 28, 27, 24, 19, 18, 17, 16, 23, 29, 0, 14, 13, 12] }

theorem decompress_blk86_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_86 decompress_blk_86 = true := by
  decide +kernel

theorem decompress_blk86_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 86 decompress_blk_86 == some decompress_ir_86) = true := by
  decide +kernel

@[expose] def decompress_shard0_chunks : List (List (BitVec 8) × List (BitVec 8)) :=
  (List.append (List.append (List.append [([], decompress_blkBytes_0), ([], decompress_blkBytes_1), ([], decompress_blkBytes_2), ([], decompress_blkBytes_3), ([], decompress_blkBytes_4), ([], decompress_blkBytes_5), ([], decompress_blkBytes_6), ([], decompress_blkBytes_7), ([], decompress_blkBytes_8), ([], decompress_blkBytes_9)] [([], decompress_blkBytes_10), ([], decompress_blkBytes_11), ([], decompress_blkBytes_12), ([], decompress_blkBytes_13), ([], decompress_blkBytes_14), ([], decompress_blkBytes_15), ([], decompress_blkBytes_16), ([], decompress_blkBytes_17), ([], decompress_blkBytes_18), ([], decompress_blkBytes_19), ([], decompress_blkBytes_20)]) (List.append [([], decompress_blkBytes_21), ([], decompress_blkBytes_22), ([], decompress_blkBytes_23), ([], decompress_blkBytes_24), ([], decompress_blkBytes_25), ([], decompress_blkBytes_26), ([], decompress_blkBytes_27), ([], decompress_blkBytes_28), ([], decompress_blkBytes_29), ([], decompress_blkBytes_30), ([], decompress_blkBytes_31)] [([], decompress_blkBytes_32), ([], decompress_blkBytes_33), ([], decompress_blkBytes_34), ([], decompress_blkBytes_35), ([], decompress_blkBytes_36), ([], decompress_blkBytes_37), ([], decompress_blkBytes_38), ([], decompress_blkBytes_39), ([], decompress_blkBytes_40), ([], decompress_blkBytes_41), ([], decompress_blkBytes_42)])) (List.append (List.append [([], decompress_blkBytes_43), ([], decompress_blkBytes_44), ([], decompress_blkBytes_45), ([], decompress_blkBytes_46), ([], decompress_blkBytes_47), ([], decompress_blkBytes_48), ([], decompress_blkBytes_49), ([], decompress_blkBytes_50), ([], decompress_blkBytes_51), ([], decompress_blkBytes_52), ([], decompress_blkBytes_53)] [([], decompress_blkBytes_54), ([], decompress_blkBytes_55), ([], decompress_blkBytes_56), ([], decompress_blkBytes_57), ([], decompress_blkBytes_58), ([], decompress_blkBytes_59), ([], decompress_blkBytes_60), ([], decompress_blkBytes_61), ([], decompress_blkBytes_62), ([], decompress_blkBytes_63), ([], decompress_blkBytes_64)]) (List.append [([], decompress_blkBytes_65), ([], decompress_blkBytes_66), ([], decompress_blkBytes_67), ([], decompress_blkBytes_68), ([], decompress_blkBytes_69), ([], decompress_blkBytes_70), ([], decompress_blkBytes_71), ([], decompress_blkBytes_72), ([], decompress_blkBytes_73), ([], decompress_blkBytes_74), ([], decompress_blkBytes_75)] [([], decompress_blkBytes_76), ([], decompress_blkBytes_77), ([], decompress_blkBytes_78), ([], decompress_blkBytes_79), ([], decompress_blkBytes_80), ([], decompress_blkBytes_81), ([], decompress_blkBytes_82), ([], decompress_blkBytes_83), ([], decompress_blkBytes_84), ([], decompress_blkBytes_85), ([], decompress_blkBytes_86)])))

@[expose] def decompress_shard0_blks : List FnMachBlock :=
  (List.append (List.append (List.append [decompress_blk_0, decompress_blk_1, decompress_blk_2, decompress_blk_3, decompress_blk_4, decompress_blk_5, decompress_blk_6, decompress_blk_7, decompress_blk_8, decompress_blk_9] [decompress_blk_10, decompress_blk_11, decompress_blk_12, decompress_blk_13, decompress_blk_14, decompress_blk_15, decompress_blk_16, decompress_blk_17, decompress_blk_18, decompress_blk_19, decompress_blk_20]) (List.append [decompress_blk_21, decompress_blk_22, decompress_blk_23, decompress_blk_24, decompress_blk_25, decompress_blk_26, decompress_blk_27, decompress_blk_28, decompress_blk_29, decompress_blk_30, decompress_blk_31] [decompress_blk_32, decompress_blk_33, decompress_blk_34, decompress_blk_35, decompress_blk_36, decompress_blk_37, decompress_blk_38, decompress_blk_39, decompress_blk_40, decompress_blk_41, decompress_blk_42])) (List.append (List.append [decompress_blk_43, decompress_blk_44, decompress_blk_45, decompress_blk_46, decompress_blk_47, decompress_blk_48, decompress_blk_49, decompress_blk_50, decompress_blk_51, decompress_blk_52, decompress_blk_53] [decompress_blk_54, decompress_blk_55, decompress_blk_56, decompress_blk_57, decompress_blk_58, decompress_blk_59, decompress_blk_60, decompress_blk_61, decompress_blk_62, decompress_blk_63, decompress_blk_64]) (List.append [decompress_blk_65, decompress_blk_66, decompress_blk_67, decompress_blk_68, decompress_blk_69, decompress_blk_70, decompress_blk_71, decompress_blk_72, decompress_blk_73, decompress_blk_74, decompress_blk_75] [decompress_blk_76, decompress_blk_77, decompress_blk_78, decompress_blk_79, decompress_blk_80, decompress_blk_81, decompress_blk_82, decompress_blk_83, decompress_blk_84, decompress_blk_85, decompress_blk_86])))

@[expose] def decompress_shard0_irs : List BasicBlock :=
  (List.append (List.append (List.append [decompress_ir_0, decompress_ir_1, decompress_ir_2, decompress_ir_3, decompress_ir_4, decompress_ir_5, decompress_ir_6, decompress_ir_7, decompress_ir_8, decompress_ir_9] [decompress_ir_10, decompress_ir_11, decompress_ir_12, decompress_ir_13, decompress_ir_14, decompress_ir_15, decompress_ir_16, decompress_ir_17, decompress_ir_18, decompress_ir_19, decompress_ir_20]) (List.append [decompress_ir_21, decompress_ir_22, decompress_ir_23, decompress_ir_24, decompress_ir_25, decompress_ir_26, decompress_ir_27, decompress_ir_28, decompress_ir_29, decompress_ir_30, decompress_ir_31] [decompress_ir_32, decompress_ir_33, decompress_ir_34, decompress_ir_35, decompress_ir_36, decompress_ir_37, decompress_ir_38, decompress_ir_39, decompress_ir_40, decompress_ir_41, decompress_ir_42])) (List.append (List.append [decompress_ir_43, decompress_ir_44, decompress_ir_45, decompress_ir_46, decompress_ir_47, decompress_ir_48, decompress_ir_49, decompress_ir_50, decompress_ir_51, decompress_ir_52, decompress_ir_53] [decompress_ir_54, decompress_ir_55, decompress_ir_56, decompress_ir_57, decompress_ir_58, decompress_ir_59, decompress_ir_60, decompress_ir_61, decompress_ir_62, decompress_ir_63, decompress_ir_64]) (List.append [decompress_ir_65, decompress_ir_66, decompress_ir_67, decompress_ir_68, decompress_ir_69, decompress_ir_70, decompress_ir_71, decompress_ir_72, decompress_ir_73, decompress_ir_74, decompress_ir_75] [decompress_ir_76, decompress_ir_77, decompress_ir_78, decompress_ir_79, decompress_ir_80, decompress_ir_81, decompress_ir_82, decompress_ir_83, decompress_ir_84, decompress_ir_85, decompress_ir_86])))

theorem decompress_shard0_mach :
    ListForall2 (fun (p : List (BitVec 8) × List (BitVec 8)) (b : FnMachBlock) => checkFnMachBlockBytes bZ2_decompressAtom.relocs p.2 b = true)
      decompress_shard0_chunks decompress_shard0_blks :=
  (ListForall2.append (ListForall2.append (ListForall2.append (.cons decompress_blk0_mach (.cons decompress_blk1_mach (.cons decompress_blk2_mach (.cons decompress_blk3_mach (.cons decompress_blk4_mach (.cons decompress_blk5_mach (.cons decompress_blk6_mach (.cons decompress_blk7_mach (.cons decompress_blk8_mach (.cons decompress_blk9_mach .nil)))))))))) (.cons decompress_blk10_mach (.cons decompress_blk11_mach (.cons decompress_blk12_mach (.cons decompress_blk13_mach (.cons decompress_blk14_mach (.cons decompress_blk15_mach (.cons decompress_blk16_mach (.cons decompress_blk17_mach (.cons decompress_blk18_mach (.cons decompress_blk19_mach (.cons decompress_blk20_mach .nil)))))))))))) (ListForall2.append (.cons decompress_blk21_mach (.cons decompress_blk22_mach (.cons decompress_blk23_mach (.cons decompress_blk24_mach (.cons decompress_blk25_mach (.cons decompress_blk26_mach (.cons decompress_blk27_mach (.cons decompress_blk28_mach (.cons decompress_blk29_mach (.cons decompress_blk30_mach (.cons decompress_blk31_mach .nil))))))))))) (.cons decompress_blk32_mach (.cons decompress_blk33_mach (.cons decompress_blk34_mach (.cons decompress_blk35_mach (.cons decompress_blk36_mach (.cons decompress_blk37_mach (.cons decompress_blk38_mach (.cons decompress_blk39_mach (.cons decompress_blk40_mach (.cons decompress_blk41_mach (.cons decompress_blk42_mach .nil))))))))))))) (ListForall2.append (ListForall2.append (.cons decompress_blk43_mach (.cons decompress_blk44_mach (.cons decompress_blk45_mach (.cons decompress_blk46_mach (.cons decompress_blk47_mach (.cons decompress_blk48_mach (.cons decompress_blk49_mach (.cons decompress_blk50_mach (.cons decompress_blk51_mach (.cons decompress_blk52_mach (.cons decompress_blk53_mach .nil))))))))))) (.cons decompress_blk54_mach (.cons decompress_blk55_mach (.cons decompress_blk56_mach (.cons decompress_blk57_mach (.cons decompress_blk58_mach (.cons decompress_blk59_mach (.cons decompress_blk60_mach (.cons decompress_blk61_mach (.cons decompress_blk62_mach (.cons decompress_blk63_mach (.cons decompress_blk64_mach .nil)))))))))))) (ListForall2.append (.cons decompress_blk65_mach (.cons decompress_blk66_mach (.cons decompress_blk67_mach (.cons decompress_blk68_mach (.cons decompress_blk69_mach (.cons decompress_blk70_mach (.cons decompress_blk71_mach (.cons decompress_blk72_mach (.cons decompress_blk73_mach (.cons decompress_blk74_mach (.cons decompress_blk75_mach .nil))))))))))) (.cons decompress_blk76_mach (.cons decompress_blk77_mach (.cons decompress_blk78_mach (.cons decompress_blk79_mach (.cons decompress_blk80_mach (.cons decompress_blk81_mach (.cons decompress_blk82_mach (.cons decompress_blk83_mach (.cons decompress_blk84_mach (.cons decompress_blk85_mach (.cons decompress_blk86_mach .nil))))))))))))))

theorem decompress_shard0_lift :
    ListForall2 (fun (p : FnMachBlock × Nat) (ir : BasicBlock) => (liftFnBlockFast decompressBlockOffs decompressHints p.2 p.1 .sysv == some ir) = true)
      (decompress_shard0_blks.zipIdx 0) decompress_shard0_irs :=
  (ListForall2.append_zipIdx 43 (ListForall2.append_zipIdx 21 (ListForall2.append_zipIdx 10 (.cons decompress_blk0_lift (.cons decompress_blk1_lift (.cons decompress_blk2_lift (.cons decompress_blk3_lift (.cons decompress_blk4_lift (.cons decompress_blk5_lift (.cons decompress_blk6_lift (.cons decompress_blk7_lift (.cons decompress_blk8_lift (.cons decompress_blk9_lift .nil)))))))))) (.cons decompress_blk10_lift (.cons decompress_blk11_lift (.cons decompress_blk12_lift (.cons decompress_blk13_lift (.cons decompress_blk14_lift (.cons decompress_blk15_lift (.cons decompress_blk16_lift (.cons decompress_blk17_lift (.cons decompress_blk18_lift (.cons decompress_blk19_lift (.cons decompress_blk20_lift .nil)))))))))))) (ListForall2.append_zipIdx 32 (.cons decompress_blk21_lift (.cons decompress_blk22_lift (.cons decompress_blk23_lift (.cons decompress_blk24_lift (.cons decompress_blk25_lift (.cons decompress_blk26_lift (.cons decompress_blk27_lift (.cons decompress_blk28_lift (.cons decompress_blk29_lift (.cons decompress_blk30_lift (.cons decompress_blk31_lift .nil))))))))))) (.cons decompress_blk32_lift (.cons decompress_blk33_lift (.cons decompress_blk34_lift (.cons decompress_blk35_lift (.cons decompress_blk36_lift (.cons decompress_blk37_lift (.cons decompress_blk38_lift (.cons decompress_blk39_lift (.cons decompress_blk40_lift (.cons decompress_blk41_lift (.cons decompress_blk42_lift .nil))))))))))))) (ListForall2.append_zipIdx 65 (ListForall2.append_zipIdx 54 (.cons decompress_blk43_lift (.cons decompress_blk44_lift (.cons decompress_blk45_lift (.cons decompress_blk46_lift (.cons decompress_blk47_lift (.cons decompress_blk48_lift (.cons decompress_blk49_lift (.cons decompress_blk50_lift (.cons decompress_blk51_lift (.cons decompress_blk52_lift (.cons decompress_blk53_lift .nil))))))))))) (.cons decompress_blk54_lift (.cons decompress_blk55_lift (.cons decompress_blk56_lift (.cons decompress_blk57_lift (.cons decompress_blk58_lift (.cons decompress_blk59_lift (.cons decompress_blk60_lift (.cons decompress_blk61_lift (.cons decompress_blk62_lift (.cons decompress_blk63_lift (.cons decompress_blk64_lift .nil)))))))))))) (ListForall2.append_zipIdx 76 (.cons decompress_blk65_lift (.cons decompress_blk66_lift (.cons decompress_blk67_lift (.cons decompress_blk68_lift (.cons decompress_blk69_lift (.cons decompress_blk70_lift (.cons decompress_blk71_lift (.cons decompress_blk72_lift (.cons decompress_blk73_lift (.cons decompress_blk74_lift (.cons decompress_blk75_lift .nil))))))))))) (.cons decompress_blk76_lift (.cons decompress_blk77_lift (.cons decompress_blk78_lift (.cons decompress_blk79_lift (.cons decompress_blk80_lift (.cons decompress_blk81_lift (.cons decompress_blk82_lift (.cons decompress_blk83_lift (.cons decompress_blk84_lift (.cons decompress_blk85_lift (.cons decompress_blk86_lift .nil))))))))))))))

end Bzip2ProofLib.Decomp.BZ2_decompress
