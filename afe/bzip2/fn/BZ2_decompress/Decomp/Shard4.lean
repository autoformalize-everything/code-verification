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

@[expose] def decompress_blkBytes_366 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x1f#8, 0x2a#8, 0x02#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_366 : FnMachBlock :=
  { startOff := 8896,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 0#5) (.xzr) (.xzr) .LSL 0 }
    ],
    term := some { inst := .b 0x8#64 } }

-- Block 366 (%0=x15, %1=x28, %2=x20, %3=x14, %4=x19, %5=x23, %6=x5, %7=x4, %8=x6, %9=x1, %10=x22, %11=x30, %12=x3, %13=x21, %14=x17, %15=x27, %16=x26)
@[expose] def decompress_ir_366 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %17
      .pure (.const32 0x0#32) [],  -- %18
      .pure .or32 [1, 0],  -- %19
      .pure .zext32to64 [0]  -- %20
    ],
    term := .jump 368 [20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 0] }

theorem decompress_blk366_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_366 decompress_blk_366 = true := by
  decide +kernel

theorem decompress_blk366_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 366 decompress_blk_366 == some decompress_ir_366) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_367 : List (BitVec 8) :=
  [0x60#8, 0x00#8, 0x80#8, 0x12#8]

@[expose] def decompress_blk_367 : FnMachBlock :=
  { startOff := 8904,
    insts := [
      { inst := .moveWide .W32 .MOVN (.gpr 0#5) 0x3#16 0 }
    ],
    term := none }

-- Block 367 (%0=x15, %1=x28, %2=x20, %3=x14, %4=x19, %5=x23, %6=x5, %7=x4, %8=x6, %9=x1, %10=x22, %11=x30, %12=x3, %13=x21, %14=x17, %15=x27, %16=x26)
@[expose] def decompress_ir_367 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0xfffffffc#32) [],  -- %17
      .pure .zext32to64 [0]  -- %18
    ],
    term := .jump 368 [18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 0] }

theorem decompress_blk367_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_367 decompress_blk_367 = true := by
  decide +kernel

theorem decompress_blk367_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 367 decompress_blk_367 == some decompress_ir_367) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_368 : List (BitVec 8) :=
  [0xf2#8, 0x03#8, 0x0f#8, 0x2a#8, 0x92#8, 0x01#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_368 : FnMachBlock :=
  { startOff := 8908,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 18#5) (.xzr) (.gpr 15#5) .LSL 0 }
    ],
    term := some { inst := .b 0x648#64 } }

-- Block 368 (%0=x15, %1=x28, %2=x20, %3=x14, %4=x19, %5=x23, %6=x5, %7=x4, %8=x6, %9=x1, %10=x22, %11=x30, %12=x3, %13=x21, %14=x17, %15=x27, %16=x26, %17=x0)
@[expose] def decompress_ir_368 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %18
      .pure .trunc64to32 [18],  -- %19
      .pure .or32 [1, 0],  -- %20
      .pure .zext32to64 [0]  -- %21
    ],
    term := .jump 426 [20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 0, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk368_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_368 decompress_blk_368 = true := by
  decide +kernel

theorem decompress_blk368_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 368 decompress_blk_368 == some decompress_ir_368) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_369 : List (BitVec 8) :=
  [0x40#8, 0x00#8, 0x80#8, 0x12#8, 0x27#8, 0x02#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_369 : FnMachBlock :=
  { startOff := 8916,
    insts := [
      { inst := .moveWide .W32 .MOVN (.gpr 0#5) 0x2#16 0 }
    ],
    term := some { inst := .b 0x89c#64 } }

-- Block 369 (%0=x27, %1=x24, %2=x15, %3=x25, %4=x28, %5=x20, %6=x14, %7=x19, %8=x23, %9=x5, %10=x4, %11=x6, %12=x1, %13=x22, %14=x30, %15=x3, %16=x26)
@[expose] def decompress_ir_369 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0xfffffffd#32) [],  -- %17
      .pure .zext32to64 [0]  -- %18
    ],
    term := .jump 446 [18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 0] }

theorem decompress_blk369_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_369 decompress_blk_369 = true := by
  decide +kernel

theorem decompress_blk369_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 369 decompress_blk_369 == some decompress_ir_369) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_370 : List (BitVec 8) :=
  [0xa8#8, 0x83#8, 0x5d#8, 0xb8#8, 0xeb#8, 0x03#8, 0x14#8, 0x2a#8, 0xf5#8, 0x03#8, 0x18#8, 0x2a#8, 0xa9#8, 0x8f#8, 0x76#8, 0x29#8, 0xf4#8, 0x03#8, 0x08#8, 0x2a#8, 0xe8#8, 0x93#8, 0x43#8, 0xa9#8, 0xae#8, 0x07#8, 0x7e#8, 0xa9#8, 0xe5#8, 0x0b#8, 0x40#8, 0xf9#8, 0xfe#8, 0xe3#8, 0x49#8, 0x29#8, 0xb3#8, 0x1b#8, 0x7c#8, 0xa9#8, 0x40#8, 0x00#8, 0x80#8, 0x12#8, 0xe2#8, 0x13#8, 0x40#8, 0xf9#8, 0xf0#8, 0x33#8, 0x40#8, 0xb9#8, 0xef#8, 0x03#8, 0x17#8, 0x2a#8, 0xa7#8, 0x03#8, 0x5f#8, 0xb8#8, 0xf2#8, 0x4b#8, 0x40#8, 0xb9#8, 0xf7#8, 0x03#8, 0x1c#8, 0x2a#8, 0xfc#8, 0x03#8, 0x1a#8, 0x2a#8, 0xfa#8, 0x03#8, 0x09#8, 0x2a#8, 0xf1#8, 0x03#8, 0x1b#8, 0x2a#8, 0xda#8, 0x02#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_370 : FnMachBlock :=
  { startOff := 8924,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffd8#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 21#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .ldp .W32 false (.gpr 9#5) (.gpr 3#5) (.Offset (.gpr 29#5) 0xffffffffffffffb4#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 20#5) (.xzr) (.gpr 8#5) .LSL 0 },
      { inst := .ldp .W64 false (.gpr 8#5) (.gpr 4#5) (.Offset (.sp) 0x38#64) },
      { inst := .ldp .W64 false (.gpr 14#5) (.gpr 1#5) (.Offset (.gpr 29#5) 0xffffffffffffffe0#64) },
      { inst := .ldr .W64 .X64 false (.gpr 5#5) (.Offset (.sp) 0x10#64) },
      { inst := .ldp .W32 false (.gpr 30#5) (.gpr 24#5) (.Offset (.sp) 0x4c#64) },
      { inst := .ldp .W64 false (.gpr 19#5) (.gpr 6#5) (.Offset (.gpr 29#5) 0xffffffffffffffc0#64) },
      { inst := .moveWide .W32 .MOVN (.gpr 0#5) 0x2#16 0 },
      { inst := .ldr .W64 .X64 false (.gpr 2#5) (.Offset (.sp) 0x20#64) },
      { inst := .ldr .W32 .W32 false (.gpr 16#5) (.Offset (.sp) 0x30#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 15#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 7#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 18#5) (.Offset (.sp) 0x48#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 23#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 28#5) (.xzr) (.gpr 26#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 26#5) (.xzr) (.gpr 9#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 17#5) (.xzr) (.gpr 27#5) .LSL 0 }
    ],
    term := some { inst := .b 0xb68#64 } }

-- Block 370 (%0=x20, %1=x24, %2=slot1, %3=x23, %4=x28, %5=x26, %6=x27, %7=x25, %8=x22)
@[expose] def decompress_ir_370 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 136) [],  -- %9
      .pure (.const64 0xffffffffffffffd8#64) [],  -- %10
      .pure .add64 [1, 0],  -- %11
      .load .W32 false false 0,  -- %12
      .pure (.const32 0x0#32) [],  -- %13
      .pure .trunc64to32 [13],  -- %14
      .pure .or32 [1, 0],  -- %15
      .pure (.const32 0x0#32) [],  -- %16
      .pure .trunc64to32 [15],  -- %17
      .pure .or32 [1, 0],  -- %18
      .pure (.allocaAddr 0 136) [],  -- %19
      .pure (.const64 0xffffffffffffffb4#64) [],  -- %20
      .pure .add64 [1, 0],  -- %21
      .load .X64 false true 0,  -- %22
      .pure .trunc64to32 [0],  -- %23
      .pure (.lsr64Imm 32) [1],  -- %24
      .pure .trunc64to32 [0],  -- %25
      .pure (.const32 0x0#32) [],  -- %26
      .pure .or32 [0, 14],  -- %27
      .pure (.allocaAddr 0 32) [],  -- %28
      .loadPair64 0,  -- %29..%30
      .pure (.allocaAddr 0 136) [],  -- %31
      .pure (.const64 0xffffffffffffffe0#64) [],  -- %32
      .pure .add64 [1, 0],  -- %33
      .loadPair64 0,  -- %34..%35
      .pure (.allocaAddr 0 52) [],  -- %36
      .load .X64 false true 0,  -- %37
      .pure .trunc64to32 [0],  -- %38
      .pure (.lsr64Imm 32) [1],  -- %39
      .pure .trunc64to32 [0],  -- %40
      .pure (.allocaAddr 0 136) [],  -- %41
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %42
      .pure .add64 [1, 0],  -- %43
      .loadPair64 0,  -- %44..%45
      .pure (.const32 0xfffffffd#32) [],  -- %46
      .pure (.allocaAddr 0 8) [],  -- %47
      .load .X64 false true 0,  -- %48
      .pure (.allocaAddr 0 24) [],  -- %49
      .load .W32 false false 0,  -- %50
      .pure (.const32 0x0#32) [],  -- %51
      .pure .trunc64to32 [48],  -- %52
      .pure .or32 [1, 0],  -- %53
      .pure (.allocaAddr 0 136) [],  -- %54
      .pure (.const64 0xfffffffffffffff0#64) [],  -- %55
      .pure .add64 [1, 0],  -- %56
      .load .W32 false false 0,  -- %57
      .pure (.allocaAddr 0 48) [],  -- %58
      .load .W32 false false 0,  -- %59
      .pure (.const32 0x0#32) [],  -- %60
      .pure .trunc64to32 [56],  -- %61
      .pure .or32 [1, 0],  -- %62
      .pure (.const32 0x0#32) [],  -- %63
      .pure .trunc64to32 [58],  -- %64
      .pure .or32 [1, 0],  -- %65
      .pure (.const32 0x0#32) [],  -- %66
      .pure .or32 [0, 43],  -- %67
      .pure (.const32 0x0#32) [],  -- %68
      .pure .trunc64to32 [62],  -- %69
      .pure .or32 [1, 0],  -- %70
      .pure .zext32to64 [32],  -- %71
      .pure .zext32to64 [44],  -- %72
      .pure .zext32to64 [57],  -- %73
      .pure .zext32to64 [20],  -- %74
      .pure .zext32to64 [15],  -- %75
      .pure .zext32to64 [50],  -- %76
      .pure .zext32to64 [58],  -- %77
      .pure .zext32to64 [12],  -- %78
      .pure .zext32to64 [8],  -- %79
      .pure .zext32to64 [17],  -- %80
      .pure .zext32to64 [23],  -- %81
      .pure .zext32to64 [31],  -- %82
      .pure .zext32to64 [42],  -- %83
      .pure .zext32to64 [16],  -- %84
      .pure .zext32to64 [38]  -- %85
    ],
    term := .jump 470 [78, 56, 77, 40, 14, 13, 12, 11, 41, 10, 37, 9, 8, 7, 83, 6, 5, 4, 3, 2, 1, 51, 55, 50, 0] }

theorem decompress_blk370_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_370 decompress_blk_370 = true := by
  decide +kernel

theorem decompress_blk370_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 370 decompress_blk_370 == some decompress_ir_370) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_371 : List (BitVec 8) :=
  [0x08#8, 0x00#8, 0x00#8, 0x90#8, 0xec#8, 0x03#8, 0x01#8, 0x2a#8, 0x01#8, 0x00#8, 0x00#8, 0x90#8, 0x21#8, 0x00#8, 0x00#8, 0x91#8, 0x08#8, 0x01#8, 0x40#8, 0xf9#8, 0xe0#8, 0x07#8, 0x00#8, 0xf9#8, 0xfc#8, 0x13#8, 0x00#8, 0xf9#8, 0xe0#8, 0x03#8, 0x08#8, 0xaa#8, 0xf9#8, 0xcf#8, 0x05#8, 0x29#8, 0xf3#8, 0x03#8, 0x06#8, 0xaa#8, 0xe5#8, 0x37#8, 0x00#8, 0xb9#8, 0xf8#8, 0x6f#8, 0x03#8, 0x29#8, 0xfb#8, 0x03#8, 0x03#8, 0x2a#8, 0xf8#8, 0x03#8, 0x0f#8, 0x2a#8, 0xfe#8, 0xb3#8, 0x09#8, 0x29#8, 0xf7#8, 0x1f#8, 0x00#8, 0xf9#8, 0xee#8, 0x2b#8, 0x00#8, 0xb9#8, 0xf4#8, 0x4b#8, 0x00#8, 0xb9#8, 0xf4#8, 0x03#8, 0x04#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xef#8, 0x03#8, 0x18#8, 0x2a#8, 0xe3#8, 0x03#8, 0x1b#8, 0x2a#8, 0xe4#8, 0x03#8, 0x14#8, 0xaa#8, 0xf8#8, 0x6f#8, 0x43#8, 0x29#8, 0xe6#8, 0x03#8, 0x13#8, 0xaa#8, 0xfc#8, 0x13#8, 0x40#8, 0xf9#8, 0xf7#8, 0x1f#8, 0x40#8, 0xf9#8, 0xf4#8, 0x7b#8, 0x49#8, 0x29#8, 0xee#8, 0x67#8, 0x45#8, 0x29#8, 0xf3#8, 0x17#8, 0x46#8, 0x29#8, 0xe1#8, 0x53#8, 0x40#8, 0xb9#8, 0xe0#8, 0x07#8, 0x40#8, 0xf9#8, 0x47#8, 0xfe#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_371 : FnMachBlock :=
  { startOff := 9008,
    insts := [
      { inst := .adr true (.gpr 8#5) 0x0#64, reloc := .adrpPage 7 (.sym "stderr" false) (0) (.gpr 8#5) },
      { inst := .logicalShift .W32 .ORR (.gpr 12#5) (.xzr) (.gpr 1#5) .LSL 0 },
      { inst := .nop, reloc := .adrpAdd 8 (.atom str1_1_off0AtomId 0) 0 (.gpr 1#5) },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 8#5) 0x0#64), reloc := .ldstLo12 7 (.sym "stderr" false) (0) .ldst64Lo12 },
      { inst := .str .X64 (.gpr 0#5) (.Offset (.sp) 0x8#64) },
      { inst := .str .X64 (.gpr 28#5) (.Offset (.sp) 0x20#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 8#5) .LSL 0 },
      { inst := .stp .W32 (.gpr 25#5) (.gpr 19#5) (.Offset (.sp) 0x2c#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 19#5) (.xzr) (.gpr 6#5) .LSL 0 },
      { inst := .str .W32 (.gpr 5#5) (.Offset (.sp) 0x34#64) },
      { inst := .stp .W32 (.gpr 24#5) (.gpr 27#5) (.Offset (.sp) 0x18#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 27#5) (.xzr) (.gpr 3#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 24#5) (.xzr) (.gpr 15#5) .LSL 0 },
      { inst := .stp .W32 (.gpr 30#5) (.gpr 12#5) (.Offset (.sp) 0x4c#64) },
      { inst := .str .X64 (.gpr 23#5) (.Offset (.sp) 0x38#64) },
      { inst := .str .W32 (.gpr 14#5) (.Offset (.sp) 0x28#64) },
      { inst := .str .W32 (.gpr 20#5) (.Offset (.sp) 0x48#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 20#5) (.xzr) (.gpr 4#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 4 (.sym "fprintf" false) 8 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 15#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 3#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 4#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .ldp .W32 false (.gpr 24#5) (.gpr 27#5) (.Offset (.sp) 0x18#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 6#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .ldr .W64 .X64 false (.gpr 28#5) (.Offset (.sp) 0x20#64) },
      { inst := .ldr .W64 .X64 false (.gpr 23#5) (.Offset (.sp) 0x38#64) },
      { inst := .ldp .W32 false (.gpr 20#5) (.gpr 30#5) (.Offset (.sp) 0x48#64) },
      { inst := .ldp .W32 false (.gpr 14#5) (.gpr 25#5) (.Offset (.sp) 0x28#64) },
      { inst := .ldp .W32 false (.gpr 19#5) (.gpr 5#5) (.Offset (.sp) 0x30#64) },
      { inst := .ldr .W32 .W32 false (.gpr 1#5) (.Offset (.sp) 0x50#64) },
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset (.sp) 0x8#64) }
    ],
    term := some { inst := .b 0xfffffffffffff91c#64 } }

-- Block 371 (%0=x1, %1=x0, %2=x28, %3=x25, %4=x19, %5=x6, %6=x5, %7=x24, %8=x27, %9=x3, %10=x15, %11=x30, %12=x23, %13=x14, %14=x20, %15=x4, %16=x2, %17=x7, %18=x22, %19=x26)
@[expose] def decompress_ir_371 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %20
      .pure .trunc64to32 [20],  -- %21
      .pure .or32 [1, 0],  -- %22
      .pure (.symAddr 8 0) [],  -- %23
      .pure (.symAddr 7 0) [],  -- %24
      .load .X64 false true 0,  -- %25
      .pure (.allocaAddr 0 8) [],  -- %26
      .store .X64 0 24,  -- effect
      .pure (.const64 0x0#64) [],  -- %27
      .pure .or64 [0, 2],  -- %28
      .pure .trunc64to32 [25],  -- %29
      .pure .zext32to64 [0],  -- %30
      .pure .trunc64to32 [26],  -- %31
      .pure .zext32to64 [0],  -- %32
      .pure (.shl64Imm 32) [0],  -- %33
      .pure .or64 [3, 0],  -- %34
      .pure (.allocaAddr 0 20) [],  -- %35
      .store .X64 0 1,  -- effect
      .pure (.const64 0x0#64) [],  -- %36
      .pure .or64 [0, 31],  -- %37
      .pure (.allocaAddr 0 28) [],  -- %38
      .pure .trunc64to32 [32],  -- %39
      .store .W32 1 0,  -- effect
      .pure .trunc64to32 [32],  -- %40
      .pure .zext32to64 [0],  -- %41
      .pure .trunc64to32 [33],  -- %42
      .pure .zext32to64 [0],  -- %43
      .pure (.shl64Imm 32) [0],  -- %44
      .pure .or64 [3, 0],  -- %45
      .pure (.allocaAddr 0 0) [],  -- %46
      .store .X64 0 1,  -- effect
      .pure (.const32 0x0#32) [],  -- %47
      .pure .trunc64to32 [38],  -- %48
      .pure .or32 [1, 0],  -- %49
      .pure (.const32 0x0#32) [],  -- %50
      .pure .trunc64to32 [40],  -- %51
      .pure .or32 [1, 0],  -- %52
      .pure .trunc64to32 [41],  -- %53
      .pure .zext32to64 [0],  -- %54
      .pure .zext32to64 [32],  -- %55
      .pure (.shl64Imm 32) [0],  -- %56
      .pure .or64 [2, 0],  -- %57
      .pure (.allocaAddr 0 52) [],  -- %58
      .store .X64 0 1,  -- effect
      .pure (.allocaAddr 0 32) [],  -- %59
      .store .X64 0 47,  -- effect
      .pure (.allocaAddr 0 16) [],  -- %60
      .pure .trunc64to32 [47],  -- %61
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 48) [],  -- %62
      .pure .trunc64to32 [48],  -- %63
      .store .W32 1 0,  -- effect
      .pure (.const64 0x0#64) [],  -- %64
      .pure .or64 [0, 49],  -- %65
      .call 4 [37, 42, 49, 56, 50, 59, 60, 48] 0,  -- call (void)
      .pure (.const32 0x0#32) [],  -- %66
      .pure .or32 [0, 14],  -- %67
      .pure (.const32 0x0#32) [],  -- %68
      .pure .or32 [0, 19],  -- %69
      .pure (.const64 0x0#64) [],  -- %70
      .pure .or64 [0, 5],  -- %71
      .pure (.allocaAddr 0 0) [],  -- %72
      .load .X64 false true 0,  -- %73
      .pure .trunc64to32 [0],  -- %74
      .pure (.lsr64Imm 32) [1],  -- %75
      .pure .trunc64to32 [0],  -- %76
      .pure (.const64 0x0#64) [],  -- %77
      .pure .or64 [0, 40],  -- %78
      .pure (.allocaAddr 0 8) [],  -- %79
      .load .X64 false true 0,  -- %80
      .pure (.allocaAddr 0 32) [],  -- %81
      .load .X64 false true 0,  -- %82
      .pure (.allocaAddr 0 48) [],  -- %83
      .load .X64 false true 0,  -- %84
      .pure .trunc64to32 [0],  -- %85
      .pure (.lsr64Imm 32) [1],  -- %86
      .pure .trunc64to32 [0],  -- %87
      .pure (.allocaAddr 0 16) [],  -- %88
      .load .X64 false true 0,  -- %89
      .pure .trunc64to32 [0],  -- %90
      .pure (.lsr64Imm 32) [1],  -- %91
      .pure .trunc64to32 [0],  -- %92
      .pure (.allocaAddr 0 24) [],  -- %93
      .load .X64 false true 0,  -- %94
      .pure .trunc64to32 [0],  -- %95
      .pure (.lsr64Imm 32) [1],  -- %96
      .pure .trunc64to32 [0],  -- %97
      .pure (.allocaAddr 0 56) [],  -- %98
      .load .W32 false false 0,  -- %99
      .pure .zext32to64 [23],  -- %100
      .pure .zext32to64 [26],  -- %101
      .pure .zext32to64 [34],  -- %102
      .pure .zext32to64 [10],  -- %103
      .pure .zext32to64 [18],  -- %104
      .pure .zext32to64 [14],  -- %105
      .pure .zext32to64 [10],  -- %106
      .pure .zext32to64 [9],  -- %107
      .pure .zext32to64 [8],  -- %108
      .pure .zext32to64 [21],  -- %109
      .pure .zext32to64 [40]  -- %110
    ],
    term := .jump 292 [109, 10, 9, 8, 7, 28, 30, 6, 5, 4, 3, 39, 32, 2, 92, 1, 0, 91] }

theorem decompress_blk371_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_371 decompress_blk_371 = true := by
  decide +kernel

theorem decompress_blk371_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 371 decompress_blk_371 == some decompress_ir_371) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_372 : List (BitVec 8) :=
  [0xfa#8, 0x03#8, 0x07#8, 0x2a#8, 0xe7#8, 0x03#8, 0x0b#8, 0x2a#8, 0xe9#8, 0x04#8, 0x80#8, 0x52#8, 0x1f#8, 0x05#8, 0x00#8, 0x71#8, 0x09#8, 0x08#8, 0x00#8, 0xb9#8, 0x6b#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_372 : FnMachBlock :=
  { startOff := 9140,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 26#5) (.xzr) (.gpr 7#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 7#5) (.xzr) (.gpr 11#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x27#16 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 1#12 false },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 0#5) 0x8#64) }
    ],
    term := some { inst := .bCond .LT 0x2c#64 } }

-- Block 372 (%0=x7, %1=x11, %2=x8, %3=x0, %4=x24, %5=x27, %6=x4, %7=x3, %8=x25, %9=x22, %10=x6, %11=x30, %12=x20, %13=x15, %14=x19, %15=x18, %16=x2, %17=x21, %18=x28, %19=x5, %20=x17, %21=x23, %22=x16, %23=x14, %24=x1)
@[expose] def decompress_ir_372 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %25
      .pure .trunc64to32 [25],  -- %26
      .pure .or32 [1, 0],  -- %27
      .pure (.const32 0x0#32) [],  -- %28
      .pure .trunc64to32 [27],  -- %29
      .pure .or32 [1, 0],  -- %30
      .pure (.const32 0x27#32) [],  -- %31
      .pure .trunc64to32 [29],  -- %32
      .pure (.const32 0x1#32) [],  -- %33
      .pure .sub32 [1, 0],  -- %34
      .pure .subFlags32 [2, 1],  -- %35
      .pure (.const64 0x8#64) [],  -- %36
      .pure .add64 [33, 0],  -- %37
      .store .W32 0 6,  -- effect
      .pure .zext32to64 [7],  -- %38
      .pure .zext32to64 [11],  -- %39
      .pure .zext32to64 [9],  -- %40
      .pure .zext32to64 [13]  -- %41
    ],
    term := .condBr (.flags .LT 6) 375 [38, 39, 3, 2, 37, 34, 36, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 35, 33, 17] 373 [38, 39, 1, 0, 37, 36, 35, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17] }

theorem decompress_blk372_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_372 decompress_blk_372 = true := by
  decide +kernel

theorem decompress_blk372_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 372 decompress_blk_372 == some decompress_ir_372) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_373 : List (BitVec 8) :=
  [0x0b#8, 0x20#8, 0x40#8, 0xb9#8]

@[expose] def decompress_blk_373 : FnMachBlock :=
  { startOff := 9164,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.gpr 0#5) 0x20#64) }
    ],
    term := none }

-- Block 373 (%0=x0, %1=x8, %2=x7, %3=x26, %4=x24, %5=x27, %6=x4, %7=x25, %8=x22, %9=x6, %10=x30, %11=x20, %12=x15, %13=x19, %14=x18, %15=x2, %16=x21, %17=x28, %18=x5, %19=x17, %20=x23, %21=x16, %22=x14, %23=x1)
@[expose] def decompress_ir_373 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x20#64) [],  -- %24
      .pure .add64 [24, 0],  -- %25
      .load .W32 false false 0,  -- %26
      .pure .zext32to64 [0]  -- %27
    ],
    term := .jump 374 [26, 0, 27, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk373_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_373 decompress_blk_373 = true := by
  decide +kernel

theorem decompress_blk373_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 373 decompress_blk_373 == some decompress_ir_373) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_374 : List (BitVec 8) :=
  [0x08#8, 0x05#8, 0x00#8, 0x51#8, 0x69#8, 0x25#8, 0xc8#8, 0x1a#8, 0x08#8, 0x24#8, 0x00#8, 0xb9#8, 0xeb#8, 0x03#8, 0x07#8, 0x2a#8, 0xe7#8, 0x03#8, 0x1a#8, 0x2a#8, 0x23#8, 0x01#8, 0x00#8, 0x12#8, 0x09#8, 0x7b#8, 0x1f#8, 0x33#8, 0xf8#8, 0x03#8, 0x09#8, 0x2a#8, 0x0b#8, 0x05#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_374 : FnMachBlock :=
  { startOff := 9168,
    insts := [
      { inst := .addSubImm .W32 .SUB (.gpr 8#5) (.gpr 8#5) 1#12 false },
      { inst := .dataProc2 .W32 .LSRV (.gpr 9#5) (.gpr 11#5) (.gpr 8#5) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.xzr) (.gpr 7#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 7#5) (.xzr) (.gpr 26#5) .LSL 0 },
      { inst := .logicalImm .W32 .AND (.gpr 3#5) (.gpr 9#5) 0x100000001#64 },
      { inst := .bitfield .W32 .BFM (.gpr 9#5) (.gpr 24#5) 31 30 },
      { inst := .logicalShift .W32 .ORR (.gpr 24#5) (.xzr) (.gpr 9#5) .LSL 0 }
    ],
    term := some { inst := .b 0x142c#64 } }

-- Block 374 (%0=x8, %1=x11, %2=x0, %3=x7, %4=x26, %5=x24, %6=x27, %7=x4, %8=x25, %9=x22, %10=x6, %11=x30, %12=x20, %13=x15, %14=x19, %15=x18, %16=x2, %17=x21, %18=x28, %19=x5, %20=x17, %21=x23, %22=x16, %23=x14, %24=x1)
@[expose] def decompress_ir_374 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [24],  -- %25
      .pure (.const32 0x1#32) [],  -- %26
      .pure .sub32 [1, 0],  -- %27
      .pure .trunc64to32 [26],  -- %28
      .pure .lsr32 [0, 1],  -- %29
      .pure (.const64 0x24#64) [],  -- %30
      .pure .add64 [28, 0],  -- %31
      .store .W32 0 4,  -- effect
      .pure (.const32 0x0#32) [],  -- %32
      .pure .trunc64to32 [29],  -- %33
      .pure .or32 [1, 0],  -- %34
      .pure (.const32 0x0#32) [],  -- %35
      .pure .trunc64to32 [31],  -- %36
      .pure .or32 [1, 0],  -- %37
      .pure (.const32 0x1#32) [],  -- %38
      .pure .and32 [9, 0],  -- %39
      .pure .trunc64to32 [34],  -- %40
      .pure (.bfm32 31 30) [11, 0],  -- %41
      .pure (.const32 0x0#32) [],  -- %42
      .pure .or32 [0, 1],  -- %43
      .pure .zext32to64 [0],  -- %44
      .pure .zext32to64 [5],  -- %45
      .pure .zext32to64 [11],  -- %46
      .pure .zext32to64 [9],  -- %47
      .pure .zext32to64 [20]  -- %48
    ],
    term := .jump 558 [42, 41, 4, 3, 40, 39, 38, 37, 36, 2, 35, 34, 33, 32, 31, 30, 29, 28, 27, 1, 26, 25, 24, 0, 46] }

theorem decompress_blk374_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_374 decompress_blk_374 = true := by
  decide +kernel

theorem decompress_blk374_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 374 decompress_blk_374 == some decompress_ir_374) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_375 : List (BitVec 8) :=
  [0x09#8, 0x00#8, 0x40#8, 0xf9#8, 0x2a#8, 0x09#8, 0x40#8, 0xb9#8, 0x4a#8, 0x05#8, 0x00#8, 0x51#8, 0x05#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_375 : FnMachBlock :=
  { startOff := 9204,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 9#5) 0x8#64) },
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .b 0x14#64 } }

-- Block 375 (%0=x0, %1=x8, %2=x7, %3=x26, %4=x24, %5=x3, %6=x27, %7=x22, %8=x6, %9=x30, %10=x20, %11=x15, %12=x19, %13=x18, %14=x2, %15=x21, %16=x28, %17=x5, %18=x17, %19=x23, %20=x16, %21=x14, %22=x4, %23=x25, %24=x1)
@[expose] def decompress_ir_375 : BasicBlock :=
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
    term := .jump 377 [0, 6, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7] }

theorem decompress_blk375_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_375 decompress_blk_375 = true := by
  decide +kernel

theorem decompress_blk375_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 375 decompress_blk_375 == some decompress_ir_375) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_376 : List (BitVec 8) :=
  [0x0c#8, 0x21#8, 0x00#8, 0x51#8, 0x4a#8, 0x05#8, 0x00#8, 0x51#8, 0x9f#8, 0x21#8, 0x00#8, 0x31#8, 0x0c#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_376 : FnMachBlock :=
  { startOff := 9220,
    insts := [
      { inst := .addSubImm .W32 .SUB (.gpr 12#5) (.gpr 8#5) 8#12 false },
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 10#5) 1#12 false },
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 12#5) 8#12 false }
    ],
    term := some { inst := .bCond .GT 0xffffffffffffffc0#64 } }

-- Block 376 (%0=x8, %1=x10, %2=x11, %3=x0, %4=x7, %5=x26, %6=x24, %7=x27, %8=x9, %9=x4, %10=x3, %11=x25, %12=x22, %13=x6, %14=x30, %15=x20, %16=x15, %17=x19, %18=x18, %19=x2, %20=x21, %21=x28, %22=x5, %23=x17, %24=x23, %25=x16, %26=x14, %27=x1)
@[expose] def decompress_ir_376 : BasicBlock :=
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
    term := .condBr (.flags .GT 1) 374 [37, 35, 34, 33, 32, 31, 30, 28, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10] 377 [0, 29, 34, 37, 33, 32, 31, 27, 30, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 28, 26, 10] }

theorem decompress_blk376_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_376 decompress_blk_376 = true := by
  decide +kernel

theorem decompress_blk376_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 376 decompress_blk_376 == some decompress_ir_376) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_377 : List (BitVec 8) :=
  [0x5f#8, 0x05#8, 0x00#8, 0x31#8, 0x40#8, 0x54#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_377 : FnMachBlock :=
  { startOff := 9236,
    insts := [
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0xa88#64 } }

-- Block 377 (%0=x10, %1=x9, %2=x0, %3=x8, %4=x7, %5=x26, %6=x24, %7=x3, %8=x27, %9=x22, %10=x6, %11=x30, %12=x20, %13=x15, %14=x19, %15=x18, %16=x2, %17=x21, %18=x28, %19=x5, %20=x17, %21=x23, %22=x16, %23=x14, %24=x4, %25=x25, %26=x1)
@[expose] def decompress_ir_377 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [26],  -- %27
      .pure (.const32 0x1#32) [],  -- %28
      .pure .add32 [1, 0],  -- %29
      .pure .addFlags32 [2, 1]  -- %30
    ],
    term := .condBr (.flags .EQ 0) 471 [26, 25, 23, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 22, 24, 7, 6, 5, 4] 378 [29, 28, 27, 30, 26, 25, 24, 22, 6, 23, 5, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 4] }

theorem decompress_blk377_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_377 decompress_blk_377 = true := by
  decide +kernel

theorem decompress_blk377_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 377 decompress_blk_377 == some decompress_ir_377) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_378 : List (BitVec 8) :=
  [0x2c#8, 0x01#8, 0x40#8, 0xf9#8, 0x0b#8, 0x20#8, 0x40#8, 0xb9#8, 0x08#8, 0x21#8, 0x00#8, 0x11#8, 0x8d#8, 0x15#8, 0x40#8, 0x38#8, 0x2c#8, 0x01#8, 0x00#8, 0xf9#8, 0x2c#8, 0x0d#8, 0x40#8, 0xb9#8, 0xab#8, 0x21#8, 0x0b#8, 0x2a#8, 0x8c#8, 0x05#8, 0x00#8, 0x31#8, 0x0b#8, 0x20#8, 0x04#8, 0x29#8, 0x2a#8, 0x31#8, 0x01#8, 0x29#8, 0x03#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_378 : FnMachBlock :=
  { startOff := 9244,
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

-- Block 378 (%0=x9, %1=x0, %2=x8, %3=x10, %4=x7, %5=x26, %6=x24, %7=x27, %8=x4, %9=x3, %10=x25, %11=x22, %12=x6, %13=x30, %14=x20, %15=x15, %16=x19, %17=x18, %18=x2, %19=x21, %20=x28, %21=x5, %22=x17, %23=x23, %24=x16, %25=x14, %26=x1)
@[expose] def decompress_ir_378 : BasicBlock :=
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
    term := .condBr (.flags .CC 17) 376 [3, 58, 2, 60, 57, 56, 55, 54, 61, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35] 379 [61, 1, 58, 0, 60, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35] }

theorem decompress_blk378_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_378 decompress_blk_378 = true := by
  decide +kernel

theorem decompress_blk378_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 378 decompress_blk_378 == some decompress_ir_378) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_379 : List (BitVec 8) :=
  [0x2c#8, 0x11#8, 0x40#8, 0xb9#8, 0x8c#8, 0x05#8, 0x00#8, 0x11#8, 0x2c#8, 0x11#8, 0x00#8, 0xb9#8, 0xec#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_379 : FnMachBlock :=
  { startOff := 9288,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 12#5) (.gpr 12#5) 1#12 false },
      { inst := .str .W32 (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) }
    ],
    term := some { inst := .b 0xffffffffffffffb0#64 } }

-- Block 379 (%0=x9, %1=x8, %2=x10, %3=x11, %4=x0, %5=x7, %6=x26, %7=x24, %8=x27, %9=x4, %10=x3, %11=x25, %12=x22, %13=x6, %14=x30, %15=x20, %16=x15, %17=x19, %18=x18, %19=x2, %20=x21, %21=x28, %22=x5, %23=x17, %24=x23, %25=x16, %26=x14, %27=x1)
@[expose] def decompress_ir_379 : BasicBlock :=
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
    term := .jump 376 [33, 32, 31, 30, 29, 28, 27, 26, 34, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7] }

theorem decompress_blk379_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_379 decompress_blk_379 = true := by
  decide +kernel

theorem decompress_blk379_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 379 decompress_blk_379 == some decompress_ir_379) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_380 : List (BitVec 8) :=
  [0x08#8, 0x24#8, 0x40#8, 0xb9#8, 0xa9#8, 0x03#8, 0x80#8, 0x52#8, 0x09#8, 0x08#8, 0x00#8, 0xb9#8, 0x1f#8, 0x05#8, 0x00#8, 0x71#8, 0x6b#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_380 : FnMachBlock :=
  { startOff := 9304,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x1d#16 0 },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 0#5) 0x8#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 1#12 false }
    ],
    term := some { inst := .bCond .LT 0xc#64 } }

-- Block 380 (%0=x0, %1=x14, %2=x10, %3=x4, %4=x5, %5=x26, %6=x19, %7=x28, %8=x21, %9=x20, %10=x18, %11=x24, %12=x27, %13=x25, %14=x30, %15=x22, %16=x15, %17=x3)
@[expose] def decompress_ir_380 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x24#64) [],  -- %18
      .pure .add64 [18, 0],  -- %19
      .load .W32 false false 0,  -- %20
      .pure (.const32 0x1d#32) [],  -- %21
      .pure (.const64 0x8#64) [],  -- %22
      .pure .add64 [22, 0],  -- %23
      .store .W32 0 2,  -- effect
      .pure (.const32 0x1#32) [],  -- %24
      .pure .sub32 [4, 0],  -- %25
      .pure .subFlags32 [5, 1],  -- %26
      .pure .zext32to64 [6],  -- %27
      .pure .zext32to64 [7]  -- %28
    ],
    term := .condBr (.flags .LT 2) 382 [28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 1, 13, 14, 12, 11] 381 [28, 0, 14, 18, 27, 26, 25, 24, 23, 22, 21, 20, 19, 17, 16, 15, 11, 13, 12] }

theorem decompress_blk380_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_380 decompress_blk_380 = true := by
  decide +kernel

theorem decompress_blk380_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 380 decompress_blk_380 == some decompress_ir_380) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_381 : List (BitVec 8) :=
  [0x0b#8, 0x20#8, 0x40#8, 0xb9#8, 0x48#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_381 : FnMachBlock :=
  { startOff := 9324,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.gpr 0#5) 0x20#64) }
    ],
    term := some { inst := .b 0x120#64 } }

-- Block 381 (%0=x0, %1=x8, %2=x30, %3=x18, %4=x14, %5=x10, %6=x4, %7=x5, %8=x26, %9=x19, %10=x28, %11=x21, %12=x20, %13=x24, %14=x27, %15=x25, %16=x3, %17=x22, %18=x15)
@[expose] def decompress_ir_381 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x20#64) [],  -- %19
      .pure .add64 [19, 0],  -- %20
      .load .W32 false false 0,  -- %21
      .pure .zext32to64 [0]  -- %22
    ],
    term := .jump 389 [21, 0, 22, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk381_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_381 decompress_blk_381 = true := by
  decide +kernel

theorem decompress_blk381_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 381 decompress_blk_381 == some decompress_ir_381) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_382 : List (BitVec 8) :=
  [0x09#8, 0x00#8, 0x40#8, 0xf9#8, 0xf1#8, 0x03#8, 0x0e#8, 0xaa#8, 0xee#8, 0x03#8, 0x0a#8, 0x2a#8, 0xf7#8, 0x03#8, 0x04#8, 0xaa#8, 0xe4#8, 0x03#8, 0x05#8, 0xaa#8, 0xa6#8, 0x03#8, 0x5c#8, 0xf8#8, 0x2a#8, 0x09#8, 0x40#8, 0xb9#8, 0xf0#8, 0x03#8, 0x1a#8, 0x2a#8, 0xe5#8, 0x03#8, 0x13#8, 0x2a#8, 0xba#8, 0x03#8, 0x5f#8, 0xb8#8, 0xb3#8, 0x83#8, 0x5e#8, 0xf8#8, 0xe2#8, 0x13#8, 0x40#8, 0xf9#8, 0xe1#8, 0x1f#8, 0x40#8, 0xf9#8, 0xe7#8, 0x03#8, 0x1c#8, 0x2a#8, 0xfc#8, 0x03#8, 0x15#8, 0x2a#8, 0x4a#8, 0x05#8, 0x00#8, 0x51#8, 0x05#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_382 : FnMachBlock :=
  { startOff := 9332,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 17#5) (.xzr) (.gpr 14#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 14#5) (.xzr) (.gpr 10#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 23#5) (.xzr) (.gpr 4#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 4#5) (.xzr) (.gpr 5#5) .LSL 0 },
      { inst := .ldr .W64 .X64 false (.gpr 6#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffc0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 9#5) 0x8#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 16#5) (.xzr) (.gpr 26#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 5#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 26#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff0#64) },
      { inst := .ldr .W64 .X64 false (.gpr 19#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffe8#64) },
      { inst := .ldr .W64 .X64 false (.gpr 2#5) (.Offset (.sp) 0x20#64) },
      { inst := .ldr .W64 .X64 false (.gpr 1#5) (.Offset (.sp) 0x38#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 7#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 28#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .b 0x14#64 } }

-- Block 382 (%0=x0, %1=x14, %2=x10, %3=x4, %4=x5, %5=x26, %6=x19, %7=x28, %8=x21, %9=x20, %10=x18, %11=x24, %12=x27, %13=x25, %14=x8, %15=x22, %16=x30, %17=x15, %18=x3)
@[expose] def decompress_ir_382 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .X64 false true 18,  -- %19
      .pure (.const64 0x0#64) [],  -- %20
      .pure .or64 [0, 19],  -- %21
      .pure (.const32 0x0#32) [],  -- %22
      .pure .trunc64to32 [20],  -- %23
      .pure .or32 [1, 0],  -- %24
      .pure (.const64 0x0#64) [],  -- %25
      .pure .or64 [0, 22],  -- %26
      .pure (.const64 0x0#64) [],  -- %27
      .pure .or64 [0, 23],  -- %28
      .pure (.allocaAddr 0 136) [],  -- %29
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %30
      .pure .add64 [1, 0],  -- %31
      .load .X64 false true 0,  -- %32
      .pure (.const64 0x8#64) [],  -- %33
      .pure .add64 [14, 0],  -- %34
      .load .W32 false false 0,  -- %35
      .pure (.const32 0x0#32) [],  -- %36
      .pure .trunc64to32 [31],  -- %37
      .pure .or32 [1, 0],  -- %38
      .pure (.const32 0x0#32) [],  -- %39
      .pure .trunc64to32 [33],  -- %40
      .pure .or32 [1, 0],  -- %41
      .pure (.allocaAddr 0 136) [],  -- %42
      .pure (.const64 0xfffffffffffffff0#64) [],  -- %43
      .pure .add64 [1, 0],  -- %44
      .load .W32 false false 0,  -- %45
      .pure (.allocaAddr 0 136) [],  -- %46
      .pure (.const64 0xffffffffffffffe8#64) [],  -- %47
      .pure .add64 [1, 0],  -- %48
      .load .X64 false true 0,  -- %49
      .pure (.allocaAddr 0 8) [],  -- %50
      .load .X64 false true 0,  -- %51
      .pure (.allocaAddr 0 32) [],  -- %52
      .load .X64 false true 0,  -- %53
      .pure (.const32 0x0#32) [],  -- %54
      .pure .trunc64to32 [47],  -- %55
      .pure .or32 [1, 0],  -- %56
      .pure (.const32 0x0#32) [],  -- %57
      .pure .trunc64to32 [49],  -- %58
      .pure .or32 [1, 0],  -- %59
      .pure (.const32 0x1#32) [],  -- %60
      .pure .sub32 [25, 0],  -- %61
      .pure .zext32to64 [0],  -- %62
      .pure .zext32to64 [3],  -- %63
      .pure .zext32to64 [25],  -- %64
      .pure .zext32to64 [40],  -- %65
      .pure .zext32to64 [24],  -- %66
      .pure .zext32to64 [10],  -- %67
      .pure .zext32to64 [22]  -- %68
    ],
    term := .jump 384 [6, 59, 36, 58, 5, 4, 3, 57, 2, 40, 42, 1, 47, 56, 55, 15, 19, 0, 49, 68, 54, 53, 52, 51, 17, 50] }

theorem decompress_blk382_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_382 decompress_blk_382 = true := by
  decide +kernel

theorem decompress_blk382_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 382 decompress_blk_382 == some decompress_ir_382) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_383 : List (BitVec 8) :=
  [0x0c#8, 0x21#8, 0x00#8, 0x51#8, 0x4a#8, 0x05#8, 0x00#8, 0x51#8, 0x9f#8, 0x21#8, 0x00#8, 0x31#8, 0x6c#8, 0x05#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_383 : FnMachBlock :=
  { startOff := 9400,
    insts := [
      { inst := .addSubImm .W32 .SUB (.gpr 12#5) (.gpr 8#5) 8#12 false },
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 10#5) 1#12 false },
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 12#5) 8#12 false }
    ],
    term := some { inst := .bCond .GT 0xac#64 } }

-- Block 383 (%0=x8, %1=x10, %2=x5, %3=x16, %4=x4, %5=x28, %6=x23, %7=x7, %8=x14, %9=x17, %10=x11, %11=x0, %12=x20, %13=x6, %14=x18, %15=x24, %16=x27, %17=x25, %18=x1, %19=x19, %20=x26, %21=x9, %22=x30, %23=x22, %24=x15, %25=x2, %26=x3)
@[expose] def decompress_ir_383 : BasicBlock :=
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
    term := .condBr (.flags .GT 1) 388 [34, 33, 32, 31, 30, 29, 28, 27, 36, 26, 25, 14, 22, 24, 21, 20, 19, 10, 13, 12] 384 [0, 24, 23, 22, 31, 33, 28, 21, 34, 32, 30, 29, 27, 20, 19, 18, 17, 16, 15, 25, 36, 13, 14, 12, 11, 10] }

theorem decompress_blk383_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_383 decompress_blk_383 = true := by
  decide +kernel

theorem decompress_blk383_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 383 decompress_blk_383 == some decompress_ir_383) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_384 : List (BitVec 8) :=
  [0x5f#8, 0x05#8, 0x00#8, 0x31#8, 0x00#8, 0x02#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_384 : FnMachBlock :=
  { startOff := 9416,
    insts := [
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0x40#64 } }

-- Block 384 (%0=x10, %1=x20, %2=x6, %3=x18, %4=x28, %5=x16, %6=x14, %7=x24, %8=x5, %9=x4, %10=x23, %11=x7, %12=x17, %13=x27, %14=x25, %15=x1, %16=x19, %17=x26, %18=x9, %19=x0, %20=x8, %21=x22, %22=x30, %23=x15, %24=x2, %25=x3)
@[expose] def decompress_ir_384 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [25],  -- %26
      .pure (.const32 0x1#32) [],  -- %27
      .pure .add32 [1, 0],  -- %28
      .pure .addFlags32 [2, 1]  -- %29
    ],
    term := .condBr (.flags .EQ 0) 387 [28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 8, 7, 6, 5, 4] 385 [11, 10, 9, 29, 21, 24, 20, 25, 19, 18, 23, 17, 28, 27, 26, 22, 16, 15, 14, 13, 12, 7, 8, 6, 5, 4] }

theorem decompress_blk384_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_384 decompress_blk_384 = true := by
  decide +kernel

theorem decompress_blk384_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 384 decompress_blk_384 == some decompress_ir_384) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_385 : List (BitVec 8) :=
  [0x2c#8, 0x01#8, 0x40#8, 0xf9#8, 0x0b#8, 0x20#8, 0x40#8, 0xb9#8, 0x08#8, 0x21#8, 0x00#8, 0x11#8, 0x8d#8, 0x15#8, 0x40#8, 0x38#8, 0x2c#8, 0x01#8, 0x00#8, 0xf9#8, 0x2c#8, 0x0d#8, 0x40#8, 0xb9#8, 0xab#8, 0x21#8, 0x0b#8, 0x2a#8, 0x8c#8, 0x05#8, 0x00#8, 0x31#8, 0x0b#8, 0x20#8, 0x04#8, 0x29#8, 0x2a#8, 0x31#8, 0x01#8, 0x29#8, 0x03#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_385 : FnMachBlock :=
  { startOff := 9424,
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

-- Block 385 (%0=x9, %1=x0, %2=x8, %3=x10, %4=x5, %5=x16, %6=x4, %7=x28, %8=x23, %9=x7, %10=x14, %11=x17, %12=x20, %13=x6, %14=x18, %15=x24, %16=x27, %17=x25, %18=x1, %19=x19, %20=x26, %21=x30, %22=x22, %23=x15, %24=x2, %25=x3)
@[expose] def decompress_ir_385 : BasicBlock :=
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
    term := .condBr (.flags .CC 17) 383 [3, 57, 56, 55, 54, 53, 52, 51, 50, 49, 2, 59, 48, 47, 46, 45, 44, 43, 42, 41, 40, 60, 39, 38, 37, 36, 35] 386 [60, 1, 57, 56, 55, 54, 53, 52, 51, 50, 49, 0, 59, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35] }

theorem decompress_blk385_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_385 decompress_blk_385 = true := by
  decide +kernel

theorem decompress_blk385_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 385 decompress_blk_385 == some decompress_ir_385) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_386 : List (BitVec 8) :=
  [0x2c#8, 0x11#8, 0x40#8, 0xb9#8, 0x8c#8, 0x05#8, 0x00#8, 0x11#8, 0x2c#8, 0x11#8, 0x00#8, 0xb9#8, 0xec#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_386 : FnMachBlock :=
  { startOff := 9468,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 12#5) (.gpr 12#5) 1#12 false },
      { inst := .str .W32 (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) }
    ],
    term := some { inst := .b 0xffffffffffffffb0#64 } }

-- Block 386 (%0=x9, %1=x8, %2=x10, %3=x5, %4=x16, %5=x4, %6=x28, %7=x23, %8=x7, %9=x14, %10=x17, %11=x11, %12=x0, %13=x20, %14=x6, %15=x18, %16=x24, %17=x27, %18=x25, %19=x1, %20=x19, %21=x26, %22=x30, %23=x22, %24=x15, %25=x2, %26=x3)
@[expose] def decompress_ir_386 : BasicBlock :=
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
    term := .jump 383 [32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 33, 11, 10, 9, 8, 7] }

theorem decompress_blk386_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_386 decompress_blk_386 = true := by
  decide +kernel

theorem decompress_blk386_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 386 decompress_blk_386 == some decompress_ir_386) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_387 : List (BitVec 8) :=
  [0xeb#8, 0x53#8, 0x40#8, 0xb9#8, 0xe9#8, 0x03#8, 0x14#8, 0x2a#8, 0xea#8, 0x03#8, 0x06#8, 0xaa#8, 0xe6#8, 0x03#8, 0x12#8, 0xaa#8, 0xf2#8, 0x03#8, 0x1c#8, 0x2a#8, 0xfc#8, 0x03#8, 0x10#8, 0x2a#8, 0xe8#8, 0x03#8, 0x0e#8, 0x2a#8, 0xf0#8, 0x33#8, 0x40#8, 0xb9#8, 0xe0#8, 0x03#8, 0x1f#8, 0x2a#8, 0xf5#8, 0x03#8, 0x18#8, 0x2a#8, 0xf4#8, 0x03#8, 0x05#8, 0x2a#8, 0xe5#8, 0x03#8, 0x04#8, 0xaa#8, 0xe4#8, 0x03#8, 0x17#8, 0xaa#8, 0xf7#8, 0x03#8, 0x07#8, 0x2a#8, 0xee#8, 0x03#8, 0x11#8, 0xaa#8, 0xf1#8, 0x03#8, 0x1b#8, 0x2a#8, 0xfb#8, 0x03#8, 0x19#8, 0x2a#8, 0xf9#8, 0x03#8, 0x01#8, 0xaa#8, 0xf8#8, 0x03#8, 0x0b#8, 0x2a#8, 0xeb#8, 0x03#8, 0x09#8, 0x2a#8, 0xe1#8, 0x03#8, 0x13#8, 0xaa#8, 0xf3#8, 0x03#8, 0x0a#8, 0xaa#8, 0xe7#8, 0x03#8, 0x1a#8, 0x2a#8, 0xfa#8, 0x03#8, 0x08#8, 0x2a#8, 0x52#8, 0x02#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_387 : FnMachBlock :=
  { startOff := 9484,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.sp) 0x50#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 9#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 10#5) (.xzr) (.gpr 6#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 6#5) (.xzr) (.gpr 18#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 18#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 28#5) (.xzr) (.gpr 16#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 8#5) (.xzr) (.gpr 14#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 16#5) (.Offset (.sp) 0x30#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 0#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 21#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 20#5) (.xzr) (.gpr 5#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 5#5) (.xzr) (.gpr 4#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 4#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 23#5) (.xzr) (.gpr 7#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 14#5) (.xzr) (.gpr 17#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 17#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 27#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 25#5) (.xzr) (.gpr 1#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 24#5) (.xzr) (.gpr 11#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.xzr) (.gpr 9#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 19#5) (.xzr) (.gpr 10#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 7#5) (.xzr) (.gpr 26#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 26#5) (.xzr) (.gpr 8#5) .LSL 0 }
    ],
    term := some { inst := .b 0x948#64 } }

-- Block 387 (%0=x20, %1=x6, %2=x18, %3=x28, %4=x16, %5=x14, %6=x24, %7=x5, %8=x4, %9=x23, %10=x7, %11=x17, %12=x27, %13=x25, %14=x1, %15=x19, %16=x26, %17=x22, %18=x30, %19=x15, %20=x2, %21=x3)
@[expose] def decompress_ir_387 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 56) [],  -- %22
      .load .W32 false false 0,  -- %23
      .pure (.const32 0x0#32) [],  -- %24
      .pure .trunc64to32 [24],  -- %25
      .pure .or32 [1, 0],  -- %26
      .pure (.const64 0x0#64) [],  -- %27
      .pure .or64 [0, 26],  -- %28
      .pure (.const64 0x0#64) [],  -- %29
      .pure .or64 [0, 27],  -- %30
      .pure (.const32 0x0#32) [],  -- %31
      .pure .trunc64to32 [28],  -- %32
      .pure .or32 [1, 0],  -- %33
      .pure (.const32 0x0#32) [],  -- %34
      .pure .trunc64to32 [30],  -- %35
      .pure .or32 [1, 0],  -- %36
      .pure (.const32 0x0#32) [],  -- %37
      .pure .trunc64to32 [32],  -- %38
      .pure .or32 [1, 0],  -- %39
      .pure (.allocaAddr 0 24) [],  -- %40
      .load .W32 false false 0,  -- %41
      .pure (.const32 0x0#32) [],  -- %42
      .pure (.const32 0x0#32) [],  -- %43
      .pure .or32 [1, 0],  -- %44
      .pure (.const32 0x0#32) [],  -- %45
      .pure .trunc64to32 [39],  -- %46
      .pure .or32 [1, 0],  -- %47
      .pure (.const32 0x0#32) [],  -- %48
      .pure .trunc64to32 [41],  -- %49
      .pure .or32 [1, 0],  -- %50
      .pure (.const64 0x0#64) [],  -- %51
      .pure .or64 [0, 43],  -- %52
      .pure (.const64 0x0#64) [],  -- %53
      .pure .or64 [0, 44],  -- %54
      .pure (.const32 0x0#32) [],  -- %55
      .pure .trunc64to32 [45],  -- %56
      .pure .or32 [1, 0],  -- %57
      .pure (.const64 0x0#64) [],  -- %58
      .pure .or64 [0, 47],  -- %59
      .pure (.const32 0x0#32) [],  -- %60
      .pure .trunc64to32 [48],  -- %61
      .pure .or32 [1, 0],  -- %62
      .pure (.const32 0x0#32) [],  -- %63
      .pure .trunc64to32 [50],  -- %64
      .pure .or32 [1, 0],  -- %65
      .pure (.const64 0x0#64) [],  -- %66
      .pure .or64 [0, 52],  -- %67
      .pure (.const32 0x0#32) [],  -- %68
      .pure .or32 [0, 45],  -- %69
      .pure (.const32 0x0#32) [],  -- %70
      .pure .or32 [0, 44],  -- %71
      .pure (.const64 0x0#64) [],  -- %72
      .pure .or64 [0, 57],  -- %73
      .pure (.const64 0x0#64) [],  -- %74
      .pure .or64 [0, 46],  -- %75
      .pure (.const32 0x0#32) [],  -- %76
      .pure .trunc64to32 [60],  -- %77
      .pure .or32 [1, 0],  -- %78
      .pure (.const32 0x0#32) [],  -- %79
      .pure .or32 [0, 40],  -- %80
      .pure .zext32to64 [30],  -- %81
      .pure .zext32to64 [10],  -- %82
      .pure .zext32to64 [49],  -- %83
      .pure .zext32to64 [36],  -- %84
      .pure .zext32to64 [48],  -- %85
      .pure .zext32to64 [23],  -- %86
      .pure .zext32to64 [29],  -- %87
      .pure .zext32to64 [9],  -- %88
      .pure .zext32to64 [47],  -- %89
      .pure .zext32to64 [24],  -- %90
      .pure .zext32to64 [21],  -- %91
      .pure .zext32to64 [11],  -- %92
      .pure .zext32to64 [48]  -- %93
    ],
    term := .jump 475 [76, 63, 75, 12, 11, 74, 18, 10, 73, 72, 9, 8, 41, 7, 6, 5, 4, 3, 2, 1, 34, 39, 26, 20, 0] }

theorem decompress_blk387_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_387 decompress_blk_387 = true := by
  decide +kernel

theorem decompress_blk387_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 387 decompress_blk_387 == some decompress_ir_387) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_388 : List (BitVec 8) :=
  [0xf3#8, 0x03#8, 0x05#8, 0x2a#8, 0xfa#8, 0x03#8, 0x10#8, 0x2a#8, 0xe5#8, 0x03#8, 0x04#8, 0xaa#8, 0xf5#8, 0x03#8, 0x1c#8, 0x2a#8, 0xe4#8, 0x03#8, 0x17#8, 0xaa#8, 0xfc#8, 0x03#8, 0x07#8, 0x2a#8, 0xea#8, 0x03#8, 0x0e#8, 0x2a#8, 0xee#8, 0x03#8, 0x11#8, 0xaa#8]

@[expose] def decompress_blk_388 : FnMachBlock :=
  { startOff := 9584,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 19#5) (.xzr) (.gpr 5#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 26#5) (.xzr) (.gpr 16#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 5#5) (.xzr) (.gpr 4#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 21#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 4#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 28#5) (.xzr) (.gpr 7#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 10#5) (.xzr) (.gpr 14#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 14#5) (.xzr) (.gpr 17#5) .LSL 0 }
    ],
    term := none }

-- Block 388 (%0=x5, %1=x16, %2=x4, %3=x28, %4=x23, %5=x7, %6=x14, %7=x17, %8=x8, %9=x11, %10=x0, %11=x30, %12=x18, %13=x20, %14=x24, %15=x27, %16=x25, %17=x3, %18=x22, %19=x15)
@[expose] def decompress_ir_388 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %20
      .pure .trunc64to32 [20],  -- %21
      .pure .or32 [1, 0],  -- %22
      .pure (.const32 0x0#32) [],  -- %23
      .pure .trunc64to32 [22],  -- %24
      .pure .or32 [1, 0],  -- %25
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
      .pure (.const64 0x0#64) [],  -- %39
      .pure .or64 [0, 32],  -- %40
      .pure .zext32to64 [2],  -- %41
      .pure .zext32to64 [16],  -- %42
      .pure .zext32to64 [20],  -- %43
      .pure .zext32to64 [8],  -- %44
      .pure .zext32to64 [14]  -- %45
    ],
    term := .jump 389 [37, 36, 35, 34, 33, 5, 4, 13, 18, 3, 2, 1, 0, 32, 31, 30, 29, 28, 27, 26] }

theorem decompress_blk388_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_388 decompress_blk_388 = true := by
  decide +kernel

theorem decompress_blk388_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 388 decompress_blk_388 == some decompress_ir_388) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_389 : List (BitVec 8) :=
  [0x08#8, 0x05#8, 0x00#8, 0x51#8, 0x69#8, 0x25#8, 0xc8#8, 0x1a#8, 0x08#8, 0x24#8, 0x00#8, 0xb9#8, 0xa9#8, 0x00#8, 0x00#8, 0x36#8]

@[expose] def decompress_blk_389 : FnMachBlock :=
  { startOff := 9616,
    insts := [
      { inst := .addSubImm .W32 .SUB (.gpr 8#5) (.gpr 8#5) 1#12 false },
      { inst := .dataProc2 .W32 .LSRV (.gpr 9#5) (.gpr 11#5) (.gpr 8#5) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) }
    ],
    term := some { inst := .tbz .W32 false (.gpr 9#5) 0 0x14#64 } }

-- Block 389 (%0=x8, %1=x11, %2=x0, %3=x30, %4=x18, %5=x14, %6=x10, %7=x4, %8=x5, %9=x26, %10=x19, %11=x28, %12=x21, %13=x20, %14=x24, %15=x27, %16=x25, %17=x3, %18=x22, %19=x15)
@[expose] def decompress_ir_389 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [19],  -- %20
      .pure (.const32 0x1#32) [],  -- %21
      .pure .sub32 [1, 0],  -- %22
      .pure .trunc64to32 [21],  -- %23
      .pure .lsr32 [0, 1],  -- %24
      .pure (.const64 0x24#64) [],  -- %25
      .pure .add64 [23, 0],  -- %26
      .store .W32 0 4,  -- effect
      .pure .zext32to64 [2]  -- %27
    ],
    term := .condBr (.bitZero64 0 0) 391 [24, 25, 22, 21, 20, 19, 18, 17, 16, 15, 23, 14, 13, 12, 11, 10, 9, 8] 390 [24, 23, 25, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8] }

theorem decompress_blk389_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_389 decompress_blk_389 = true := by
  decide +kernel

theorem decompress_blk389_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 389 decompress_blk_389 == some decompress_ir_389) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_390 : List (BitVec 8) :=
  [0xc8#8, 0x13#8, 0x12#8, 0x0b#8, 0x29#8, 0x00#8, 0x80#8, 0x52#8, 0x08#8, 0xc0#8, 0x28#8, 0x8b#8, 0x09#8, 0xf1#8, 0x31#8, 0x39#8]

@[expose] def decompress_blk_390 : FnMachBlock :=
  { startOff := 9632,
    insts := [
      { inst := .addSubShift .W32 .ADD (.gpr 8#5) (.gpr 30#5) (.gpr 18#5) .LSL 4 },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x1#16 0 },
      { inst := .addSubExt .W64 .ADD (.gpr 8#5) (.gpr 0#5) (.gpr 8#5) .SXTW 0 },
      { inst := .str .B8 (.gpr 9#5) (.Offset (.gpr 8#5) 0xc7c#64) }
    ],
    term := none }

-- Block 390 (%0=x30, %1=x18, %2=x0, %3=x14, %4=x10, %5=x4, %6=x5, %7=x26, %8=x19, %9=x28, %10=x21, %11=x20, %12=x24, %13=x27, %14=x25, %15=x3, %16=x22, %17=x15)
@[expose] def decompress_ir_390 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [17],  -- %18
      .pure .trunc64to32 [17],  -- %19
      .pure (.shl32Imm 4) [0],  -- %20
      .pure .add32 [2, 0],  -- %21
      .pure (.const32 0x1#32) [],  -- %22
      .pure .sext32to64 [1],  -- %23
      .pure .add64 [21, 0],  -- %24
      .pure (.const64 0xc7c#64) [],  -- %25
      .pure .add64 [1, 0],  -- %26
      .store .B8 0 4  -- effect
    ],
    term := .jump 391 [26, 24, 23, 22, 21, 20, 19, 18, 17, 16, 25, 15, 14, 13, 12, 11, 10, 9] }

theorem decompress_blk390_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_390 decompress_blk_390 = true := by
  decide +kernel

theorem decompress_blk390_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 390 decompress_blk_390 == some decompress_ir_390) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_391 : List (BitVec 8) :=
  [0xde#8, 0x07#8, 0x00#8, 0x11#8, 0xdf#8, 0x3f#8, 0x00#8, 0x71#8, 0x0d#8, 0xf5#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_391 : FnMachBlock :=
  { startOff := 9648,
    insts := [
      { inst := .addSubImm .W32 .ADD (.gpr 30#5) (.gpr 30#5) 1#12 false },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 30#5) 15#12 false }
    ],
    term := some { inst := .bCond .LE 0xfffffffffffffea0#64 } }

-- Block 391 (%0=x30, %1=x0, %2=x14, %3=x10, %4=x4, %5=x5, %6=x26, %7=x19, %8=x28, %9=x21, %10=x18, %11=x20, %12=x24, %13=x27, %14=x25, %15=x3, %16=x22, %17=x15)
@[expose] def decompress_ir_391 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [17],  -- %18
      .pure (.const32 0x1#32) [],  -- %19
      .pure .add32 [1, 0],  -- %20
      .pure (.const32 0xf#32) [],  -- %21
      .pure .sub32 [1, 0],  -- %22
      .pure .subFlags32 [2, 1],  -- %23
      .pure .zext32to64 [3],  -- %24
      .pure .zext32to64 [4]  -- %25
    ],
    term := .condBr (.flags .LE 2) 380 [24, 23, 22, 21, 20, 19, 18, 17, 16, 14, 15, 13, 12, 11, 1, 9, 8, 10] 392 [22, 15, 0, 10, 24, 20, 21, 17, 19, 14, 18, 16, 12, 11, 13, 9, 8, 23] }

theorem decompress_blk391_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_391 decompress_blk_391 = true := by
  decide +kernel

theorem decompress_blk391_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 391 decompress_blk_391 == some decompress_ir_391) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_392 : List (BitVec 8) :=
  [0xdc#8, 0x02#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_392 : FnMachBlock :=
  { startOff := 9660,
    insts := [
    ],
    term := some { inst := .b 0xb70#64 } }

-- Block 392 (%0=x10, %1=x18, %2=x30, %3=x3, %4=x0, %5=x5, %6=x4, %7=x28, %8=x26, %9=x20, %10=x19, %11=x21, %12=x27, %13=x25, %14=x24, %15=x22, %16=x15, %17=x14)
@[expose] def decompress_ir_392 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .jump 495 [17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] }

theorem decompress_blk392_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_392 decompress_blk_392 = true := by
  decide +kernel

theorem decompress_blk392_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 392 decompress_blk_392 == some decompress_ir_392) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_393 : List (BitVec 8) :=
  [0xba#8, 0x43#8, 0x1b#8, 0xb8#8, 0xfa#8, 0x03#8, 0x07#8, 0x2a#8, 0xe7#8, 0x03#8, 0x0b#8, 0x2a#8, 0x29#8, 0x05#8, 0x80#8, 0x52#8, 0x1f#8, 0x05#8, 0x00#8, 0x71#8, 0x09#8, 0x08#8, 0x00#8, 0xb9#8, 0x8b#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_393 : FnMachBlock :=
  { startOff := 9664,
    insts := [
      { inst := .str .W32 (.gpr 26#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffb4#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 26#5) (.xzr) (.gpr 7#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 7#5) (.xzr) (.gpr 11#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x29#16 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 1#12 false },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 0#5) 0x8#64) }
    ],
    term := some { inst := .bCond .LT 0x30#64 } }

-- Block 393 (%0=x26, %1=x7, %2=x11, %3=x8, %4=x0, %5=x24, %6=x27, %7=x4, %8=x22, %9=x6, %10=x30, %11=x20, %12=x15, %13=x19, %14=x18, %15=x2, %16=x3, %17=x21, %18=x28, %19=x5, %20=x17, %21=x23, %22=x16, %23=x14, %24=x25, %25=x1)
@[expose] def decompress_ir_393 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 136) [],  -- %26
      .pure (.const64 0xffffffffffffffb4#64) [],  -- %27
      .pure .add64 [1, 0],  -- %28
      .pure .trunc64to32 [28],  -- %29
      .store .W32 1 0,  -- effect
      .pure (.const32 0x0#32) [],  -- %30
      .pure .trunc64to32 [29],  -- %31
      .pure .or32 [1, 0],  -- %32
      .pure (.const32 0x0#32) [],  -- %33
      .pure .trunc64to32 [31],  -- %34
      .pure .or32 [1, 0],  -- %35
      .pure (.const32 0x29#32) [],  -- %36
      .pure .trunc64to32 [33],  -- %37
      .pure (.const32 0x1#32) [],  -- %38
      .pure .sub32 [1, 0],  -- %39
      .pure .subFlags32 [2, 1],  -- %40
      .pure (.const64 0x8#64) [],  -- %41
      .pure .add64 [37, 0],  -- %42
      .store .W32 0 6,  -- effect
      .pure .zext32to64 [7],  -- %43
      .pure .zext32to64 [11],  -- %44
      .pure .zext32to64 [9],  -- %45
      .pure .zext32to64 [13]  -- %46
    ],
    term := .condBr (.flags .LT 6) 396 [42, 43, 3, 2, 41, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 40, 23, 39, 22, 21] 394 [42, 43, 1, 0, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21] }

theorem decompress_blk393_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_393 decompress_blk_393 = true := by
  decide +kernel

theorem decompress_blk393_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 393 decompress_blk_393 == some decompress_ir_393) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_394 : List (BitVec 8) :=
  [0x0b#8, 0x20#8, 0x40#8, 0xb9#8]

@[expose] def decompress_blk_394 : FnMachBlock :=
  { startOff := 9692,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.gpr 0#5) 0x20#64) }
    ],
    term := none }

-- Block 394 (%0=x0, %1=x8, %2=x7, %3=x26, %4=x24, %5=x27, %6=x4, %7=x22, %8=x6, %9=x30, %10=x20, %11=x15, %12=x19, %13=x18, %14=x2, %15=x3, %16=x21, %17=x28, %18=x5, %19=x17, %20=x23, %21=x16, %22=x14, %23=x25, %24=x1)
@[expose] def decompress_ir_394 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x20#64) [],  -- %25
      .pure .add64 [25, 0],  -- %26
      .load .W32 false false 0,  -- %27
      .pure .zext32to64 [0]  -- %28
    ],
    term := .jump 395 [27, 0, 28, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk394_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_394 decompress_blk_394 = true := by
  decide +kernel

theorem decompress_blk394_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 394 decompress_blk_394 == some decompress_ir_394) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_395 : List (BitVec 8) :=
  [0x08#8, 0x05#8, 0x00#8, 0x51#8, 0x69#8, 0x25#8, 0xc8#8, 0x1a#8, 0x08#8, 0x24#8, 0x00#8, 0xb9#8, 0xeb#8, 0x03#8, 0x07#8, 0x2a#8, 0xe7#8, 0x03#8, 0x1a#8, 0x2a#8, 0x2a#8, 0x01#8, 0x00#8, 0x12#8, 0x09#8, 0x7b#8, 0x1f#8, 0x33#8, 0xfa#8, 0x03#8, 0x0a#8, 0x2a#8, 0xf8#8, 0x03#8, 0x09#8, 0x2a#8, 0xdd#8, 0x05#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_395 : FnMachBlock :=
  { startOff := 9696,
    insts := [
      { inst := .addSubImm .W32 .SUB (.gpr 8#5) (.gpr 8#5) 1#12 false },
      { inst := .dataProc2 .W32 .LSRV (.gpr 9#5) (.gpr 11#5) (.gpr 8#5) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.xzr) (.gpr 7#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 7#5) (.xzr) (.gpr 26#5) .LSL 0 },
      { inst := .logicalImm .W32 .AND (.gpr 10#5) (.gpr 9#5) 0x100000001#64 },
      { inst := .bitfield .W32 .BFM (.gpr 9#5) (.gpr 24#5) 31 30 },
      { inst := .logicalShift .W32 .ORR (.gpr 26#5) (.xzr) (.gpr 10#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 24#5) (.xzr) (.gpr 9#5) .LSL 0 }
    ],
    term := some { inst := .b 0x1774#64 } }

-- Block 395 (%0=x8, %1=x11, %2=x0, %3=x7, %4=x26, %5=x24, %6=x27, %7=x4, %8=x22, %9=x6, %10=x30, %11=x20, %12=x15, %13=x19, %14=x18, %15=x2, %16=x3, %17=x21, %18=x28, %19=x5, %20=x17, %21=x23, %22=x16, %23=x14, %24=x25, %25=x1)
@[expose] def decompress_ir_395 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [25],  -- %26
      .pure (.const32 0x1#32) [],  -- %27
      .pure .sub32 [1, 0],  -- %28
      .pure .trunc64to32 [27],  -- %29
      .pure .lsr32 [0, 1],  -- %30
      .pure (.const64 0x24#64) [],  -- %31
      .pure .add64 [29, 0],  -- %32
      .store .W32 0 4,  -- effect
      .pure (.const32 0x0#32) [],  -- %33
      .pure .trunc64to32 [30],  -- %34
      .pure .or32 [1, 0],  -- %35
      .pure (.const32 0x0#32) [],  -- %36
      .pure .trunc64to32 [32],  -- %37
      .pure .or32 [1, 0],  -- %38
      .pure (.const32 0x1#32) [],  -- %39
      .pure .and32 [9, 0],  -- %40
      .pure .trunc64to32 [35],  -- %41
      .pure (.bfm32 31 30) [11, 0],  -- %42
      .pure (.const32 0x0#32) [],  -- %43
      .pure .or32 [0, 3],  -- %44
      .pure (.const32 0x0#32) [],  -- %45
      .pure .or32 [0, 3],  -- %46
      .pure .zext32to64 [0],  -- %47
      .pure .zext32to64 [12],  -- %48
      .pure .zext32to64 [10],  -- %49
      .pure .zext32to64 [5],  -- %50
      .pure .zext32to64 [22]  -- %51
    ],
    term := .jump 599 [45, 44, 4, 43, 42, 41, 40, 3, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 2, 29, 1, 28, 27, 26, 0, 49] }

theorem decompress_blk395_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_395 decompress_blk_395 = true := by
  decide +kernel

theorem decompress_blk395_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 395 decompress_blk_395 == some decompress_ir_395) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_396 : List (BitVec 8) :=
  [0x09#8, 0x00#8, 0x40#8, 0xf9#8, 0x2a#8, 0x09#8, 0x40#8, 0xb9#8, 0x4a#8, 0x05#8, 0x00#8, 0x51#8, 0x05#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_396 : FnMachBlock :=
  { startOff := 9736,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 9#5) 0x8#64) },
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .b 0x14#64 } }

-- Block 396 (%0=x0, %1=x8, %2=x7, %3=x26, %4=x24, %5=x22, %6=x6, %7=x30, %8=x20, %9=x15, %10=x19, %11=x18, %12=x2, %13=x3, %14=x21, %15=x28, %16=x5, %17=x17, %18=x23, %19=x16, %20=x27, %21=x14, %22=x4, %23=x25, %24=x1)
@[expose] def decompress_ir_396 : BasicBlock :=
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
    term := .jump 398 [0, 6, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7] }

theorem decompress_blk396_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_396 decompress_blk_396 = true := by
  decide +kernel

theorem decompress_blk396_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 396 decompress_blk_396 == some decompress_ir_396) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_397 : List (BitVec 8) :=
  [0x0c#8, 0x21#8, 0x00#8, 0x51#8, 0x4a#8, 0x05#8, 0x00#8, 0x51#8, 0x9f#8, 0x21#8, 0x00#8, 0x31#8, 0xec#8, 0xfd#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_397 : FnMachBlock :=
  { startOff := 9752,
    insts := [
      { inst := .addSubImm .W32 .SUB (.gpr 12#5) (.gpr 8#5) 8#12 false },
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 10#5) 1#12 false },
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 12#5) 8#12 false }
    ],
    term := some { inst := .bCond .GT 0xffffffffffffffbc#64 } }

-- Block 397 (%0=x8, %1=x10, %2=x11, %3=x0, %4=x7, %5=x26, %6=x24, %7=x27, %8=x9, %9=x4, %10=x22, %11=x6, %12=x30, %13=x20, %14=x15, %15=x19, %16=x18, %17=x2, %18=x3, %19=x21, %20=x28, %21=x5, %22=x17, %23=x23, %24=x16, %25=x14, %26=x25, %27=x1)
@[expose] def decompress_ir_397 : BasicBlock :=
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
    term := .condBr (.flags .GT 1) 395 [37, 35, 34, 33, 32, 31, 30, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10] 398 [0, 29, 34, 37, 33, 32, 31, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 30, 12, 28, 11, 10] }

theorem decompress_blk397_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_397 decompress_blk_397 = true := by
  decide +kernel

theorem decompress_blk397_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 397 decompress_blk_397 == some decompress_ir_397) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_398 : List (BitVec 8) :=
  [0x5f#8, 0x05#8, 0x00#8, 0x31#8, 0x00#8, 0x02#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_398 : FnMachBlock :=
  { startOff := 9768,
    insts := [
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0x40#64 } }

-- Block 398 (%0=x10, %1=x9, %2=x0, %3=x8, %4=x7, %5=x26, %6=x24, %7=x22, %8=x6, %9=x30, %10=x20, %11=x15, %12=x19, %13=x18, %14=x2, %15=x3, %16=x21, %17=x28, %18=x5, %19=x17, %20=x23, %21=x16, %22=x27, %23=x14, %24=x4, %25=x25, %26=x1)
@[expose] def decompress_ir_398 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [26],  -- %27
      .pure (.const32 0x1#32) [],  -- %28
      .pure .add32 [1, 0],  -- %29
      .pure .addFlags32 [2, 1]  -- %30
    ],
    term := .condBr (.flags .EQ 0) 401 [26, 25, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 24, 7, 6, 5, 4] 399 [29, 28, 27, 30, 26, 25, 24, 8, 6, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 7, 5, 4] }

theorem decompress_blk398_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_398 decompress_blk_398 = true := by
  decide +kernel

theorem decompress_blk398_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 398 decompress_blk_398 == some decompress_ir_398) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_399 : List (BitVec 8) :=
  [0x2c#8, 0x01#8, 0x40#8, 0xf9#8, 0x0b#8, 0x20#8, 0x40#8, 0xb9#8, 0x08#8, 0x21#8, 0x00#8, 0x11#8, 0x8d#8, 0x15#8, 0x40#8, 0x38#8, 0x2c#8, 0x01#8, 0x00#8, 0xf9#8, 0x2c#8, 0x0d#8, 0x40#8, 0xb9#8, 0xab#8, 0x21#8, 0x0b#8, 0x2a#8, 0x8c#8, 0x05#8, 0x00#8, 0x31#8, 0x0b#8, 0x20#8, 0x04#8, 0x29#8, 0x2a#8, 0x31#8, 0x01#8, 0x29#8, 0x03#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_399 : FnMachBlock :=
  { startOff := 9776,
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

-- Block 399 (%0=x9, %1=x0, %2=x8, %3=x10, %4=x7, %5=x26, %6=x24, %7=x27, %8=x4, %9=x22, %10=x6, %11=x30, %12=x20, %13=x15, %14=x19, %15=x18, %16=x2, %17=x3, %18=x21, %19=x28, %20=x5, %21=x17, %22=x23, %23=x16, %24=x14, %25=x25, %26=x1)
@[expose] def decompress_ir_399 : BasicBlock :=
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
    term := .condBr (.flags .CC 17) 397 [3, 58, 2, 60, 57, 56, 55, 54, 61, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35] 400 [61, 1, 58, 0, 60, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35] }

theorem decompress_blk399_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_399 decompress_blk_399 = true := by
  decide +kernel

theorem decompress_blk399_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 399 decompress_blk_399 == some decompress_ir_399) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_400 : List (BitVec 8) :=
  [0x2c#8, 0x11#8, 0x40#8, 0xb9#8, 0x8c#8, 0x05#8, 0x00#8, 0x11#8, 0x2c#8, 0x11#8, 0x00#8, 0xb9#8, 0xec#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_400 : FnMachBlock :=
  { startOff := 9820,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 12#5) (.gpr 12#5) 1#12 false },
      { inst := .str .W32 (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) }
    ],
    term := some { inst := .b 0xffffffffffffffb0#64 } }

-- Block 400 (%0=x9, %1=x8, %2=x10, %3=x11, %4=x0, %5=x7, %6=x26, %7=x24, %8=x27, %9=x4, %10=x22, %11=x6, %12=x30, %13=x20, %14=x15, %15=x19, %16=x18, %17=x2, %18=x3, %19=x21, %20=x28, %21=x5, %22=x17, %23=x23, %24=x16, %25=x14, %26=x25, %27=x1)
@[expose] def decompress_ir_400 : BasicBlock :=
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
    term := .jump 397 [33, 32, 31, 30, 29, 28, 27, 26, 34, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7] }

theorem decompress_blk400_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_400 decompress_blk_400 = true := by
  decide +kernel

theorem decompress_blk400_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 400 decompress_blk_400 == some decompress_ir_400) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_401 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x1f#8, 0x2a#8]

@[expose] def decompress_blk_401 : FnMachBlock :=
  { startOff := 9836,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 0#5) (.xzr) (.xzr) .LSL 0 }
    ],
    term := none }

-- Block 401 (%0=x7, %1=x26, %2=x22, %3=x6, %4=x30, %5=x20, %6=x15, %7=x19, %8=x18, %9=x2, %10=x3, %11=x21, %12=x28, %13=x5, %14=x17, %15=x23, %16=x16, %17=x27, %18=x24, %19=x14, %20=x4, %21=x25, %22=x1)
@[expose] def decompress_ir_401 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %23
      .pure (.const32 0x0#32) [],  -- %24
      .pure .or32 [1, 0],  -- %25
      .pure .zext32to64 [0]  -- %26
    ],
    term := .jump 402 [26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 0] }

theorem decompress_blk401_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_401 decompress_blk_401 = true := by
  decide +kernel

theorem decompress_blk401_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 401 decompress_blk_401 == some decompress_ir_401) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_402 : List (BitVec 8) :=
  [0xeb#8, 0x03#8, 0x07#8, 0x2a#8]

@[expose] def decompress_blk_402 : FnMachBlock :=
  { startOff := 9840,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.xzr) (.gpr 7#5) .LSL 0 }
    ],
    term := none }

-- Block 402 (%0=x7, %1=x26, %2=x22, %3=x6, %4=x30, %5=x20, %6=x15, %7=x19, %8=x18, %9=x2, %10=x3, %11=x21, %12=x28, %13=x5, %14=x17, %15=x23, %16=x16, %17=x27, %18=x24, %19=x14, %20=x4, %21=x25, %22=x1, %23=x0)
@[expose] def decompress_ir_402 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %24
      .pure .trunc64to32 [24],  -- %25
      .pure .or32 [1, 0],  -- %26
      .pure .zext32to64 [0]  -- %27
    ],
    term := .jump 403 [26, 25, 24, 23, 22, 0, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk402_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_402 decompress_blk_402 = true := by
  decide +kernel

theorem decompress_blk402_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 402 decompress_blk_402 == some decompress_ir_402) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_403 : List (BitVec 8) :=
  [0xe7#8, 0x03#8, 0x1a#8, 0x2a#8, 0xba#8, 0x43#8, 0x5b#8, 0xb8#8, 0x0e#8, 0x02#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_403 : FnMachBlock :=
  { startOff := 9844,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 7#5) (.xzr) (.gpr 26#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 26#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffb4#64) }
    ],
    term := some { inst := .b 0x838#64 } }

-- Block 403 (%0=x26, %1=x22, %2=x6, %3=x30, %4=x20, %5=x11, %6=x15, %7=x19, %8=x18, %9=x2, %10=x3, %11=x21, %12=x28, %13=x5, %14=x17, %15=x23, %16=x16, %17=x27, %18=x24, %19=x14, %20=x4, %21=x25, %22=x1, %23=x0)
@[expose] def decompress_ir_403 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %24
      .pure .trunc64to32 [24],  -- %25
      .pure .or32 [1, 0],  -- %26
      .pure (.allocaAddr 0 136) [],  -- %27
      .pure (.const64 0xffffffffffffffb4#64) [],  -- %28
      .pure .add64 [1, 0],  -- %29
      .load .W32 false false 0,  -- %30
      .pure .zext32to64 [4],  -- %31
      .pure .zext32to64 [1]  -- %32
    ],
    term := .jump 475 [31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 1, 16, 15, 14, 0, 13, 12, 11, 10, 9] }

theorem decompress_blk403_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_403 decompress_blk_403 = true := by
  decide +kernel

theorem decompress_blk403_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 403 decompress_blk_403 == some decompress_ir_403) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_404 : List (BitVec 8) :=
  [0xe1#8, 0x03#8, 0x18#8, 0x2a#8, 0xf7#8, 0x03#8, 0x19#8, 0xaa#8, 0xf9#8, 0x03#8, 0x1b#8, 0x2a#8, 0xef#8, 0x03#8, 0x12#8, 0x2a#8, 0xf8#8, 0x03#8, 0x15#8, 0x2a#8, 0x69#8, 0x04#8, 0x80#8, 0x52#8, 0x1f#8, 0x05#8, 0x00#8, 0x71#8, 0xfb#8, 0x03#8, 0x11#8, 0x2a#8, 0x09#8, 0x08#8, 0x00#8, 0xb9#8, 0x4b#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_404 : FnMachBlock :=
  { startOff := 9856,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 1#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 23#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 25#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 15#5) (.xzr) (.gpr 18#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 24#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x23#16 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 1#12 false },
      { inst := .logicalShift .W32 .ORR (.gpr 27#5) (.xzr) (.gpr 17#5) .LSL 0 },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 0#5) 0x8#64) }
    ],
    term := some { inst := .bCond .LT 0x28#64 } }

-- Block 404 (%0=x24, %1=x25, %2=x27, %3=x18, %4=x21, %5=x8, %6=x17, %7=x0, %8=x28, %9=x20, %10=x14, %11=x19, %12=x5, %13=x4, %14=x6, %15=x22, %16=x30, %17=x3, %18=x26)
@[expose] def decompress_ir_404 : BasicBlock :=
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
      .pure (.const32 0x23#32) [],  -- %33
      .pure .trunc64to32 [28],  -- %34
      .pure (.const32 0x1#32) [],  -- %35
      .pure .sub32 [1, 0],  -- %36
      .pure .subFlags32 [2, 1],  -- %37
      .pure (.const32 0x0#32) [],  -- %38
      .pure .trunc64to32 [32],  -- %39
      .pure .or32 [1, 0],  -- %40
      .pure (.const64 0x8#64) [],  -- %41
      .pure .add64 [34, 0],  -- %42
      .store .W32 0 9,  -- effect
      .pure .zext32to64 [10],  -- %43
      .pure .zext32to64 [14],  -- %44
      .pure .zext32to64 [18],  -- %45
      .pure .zext32to64 [24],  -- %46
      .pure .zext32to64 [6],  -- %47
      .pure .zext32to64 [7],  -- %48
      .pure .zext32to64 [16],  -- %49
      .pure .zext32to64 [28],  -- %50
      .pure .zext32to64 [21],  -- %51
      .pure .zext32to64 [25]  -- %52
    ],
    term := .condBr (.flags .LT 15) 407 [45, 47, 9, 8, 7, 44, 43, 42, 41, 29, 40, 39, 38, 6, 37, 36, 35, 46, 34, 5] 405 [45, 47, 4, 3, 2, 1, 0, 41, 29, 40, 44, 43, 42, 39, 38, 37, 36, 35, 34] }

theorem decompress_blk404_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_404 decompress_blk_404 = true := by
  decide +kernel

theorem decompress_blk404_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 404 decompress_blk_404 == some decompress_ir_404) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_405 : List (BitVec 8) :=
  [0x0b#8, 0x20#8, 0x40#8, 0xb9#8]

@[expose] def decompress_blk_405 : FnMachBlock :=
  { startOff := 9896,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.gpr 0#5) 0x20#64) }
    ],
    term := none }

-- Block 405 (%0=x0, %1=x8, %2=x27, %3=x24, %4=x1, %5=x15, %6=x25, %7=x19, %8=x23, %9=x5, %10=x28, %11=x20, %12=x14, %13=x4, %14=x6, %15=x22, %16=x30, %17=x3, %18=x26)
@[expose] def decompress_ir_405 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x20#64) [],  -- %19
      .pure .add64 [19, 0],  -- %20
      .load .W32 false false 0,  -- %21
      .pure .zext32to64 [0]  -- %22
    ],
    term := .jump 406 [21, 0, 22, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk405_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_405 decompress_blk_405 = true := by
  decide +kernel

theorem decompress_blk405_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 405 decompress_blk_405 == some decompress_ir_405) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_406 : List (BitVec 8) :=
  [0x08#8, 0x05#8, 0x00#8, 0x51#8, 0x69#8, 0x25#8, 0xc8#8, 0x1a#8, 0xab#8, 0x03#8, 0x5f#8, 0xb8#8, 0x08#8, 0x24#8, 0x00#8, 0xb9#8, 0x6a#8, 0x05#8, 0x00#8, 0x51#8, 0x3f#8, 0x01#8, 0x00#8, 0x72#8, 0x4b#8, 0x15#8, 0x8b#8, 0x1a#8, 0xc3#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_406 : FnMachBlock :=
  { startOff := 9900,
    insts := [
      { inst := .addSubImm .W32 .SUB (.gpr 8#5) (.gpr 8#5) 1#12 false },
      { inst := .dataProc2 .W32 .LSRV (.gpr 9#5) (.gpr 11#5) (.gpr 8#5) },
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff0#64) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) },
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 11#5) 1#12 false },
      { inst := .logicalImm .W32 .ANDS (.xzr) (.gpr 9#5) 0x100000001#64 },
      { inst := .condSelect .W32 .CSINC (.gpr 11#5) (.gpr 10#5) (.gpr 11#5) .NE }
    ],
    term := some { inst := .b 0x30c#64 } }

-- Block 406 (%0=x8, %1=x11, %2=x0, %3=x27, %4=x24, %5=x1, %6=x15, %7=x25, %8=x19, %9=x23, %10=x5, %11=x28, %12=x20, %13=x14, %14=x4, %15=x6, %16=x22, %17=x30, %18=x3, %19=x26)
@[expose] def decompress_ir_406 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [19],  -- %20
      .pure (.const32 0x1#32) [],  -- %21
      .pure .sub32 [1, 0],  -- %22
      .pure .trunc64to32 [21],  -- %23
      .pure .lsr32 [0, 1],  -- %24
      .pure (.allocaAddr 0 136) [],  -- %25
      .pure (.const64 0xfffffffffffffff0#64) [],  -- %26
      .pure .add64 [1, 0],  -- %27
      .load .W32 false false 0,  -- %28
      .pure (.const64 0x24#64) [],  -- %29
      .pure .add64 [27, 0],  -- %30
      .store .W32 0 8,  -- effect
      .pure (.const32 0x1#32) [],  -- %31
      .pure .sub32 [3, 0],  -- %32
      .pure (.const32 0x1#32) [],  -- %33
      .pure .and32 [9, 0],  -- %34
      .pure .andFlags32 [10, 1],  -- %35
      .pure (.csinc32 .NE) [3, 7, 0],  -- %36
      .pure .zext32to64 [0]  -- %37
    ],
    term := .jump 432 [0, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18] }

theorem decompress_blk406_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_406 decompress_blk_406 = true := by
  decide +kernel

theorem decompress_blk406_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 406 decompress_blk_406 == some decompress_ir_406) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_407 : List (BitVec 8) :=
  [0x09#8, 0x00#8, 0x40#8, 0xf9#8, 0x2a#8, 0x09#8, 0x40#8, 0xb9#8, 0x4a#8, 0x05#8, 0x00#8, 0x51#8, 0x05#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_407 : FnMachBlock :=
  { startOff := 9932,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 9#5) 0x8#64) },
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .b 0x14#64 } }

-- Block 407 (%0=x0, %1=x8, %2=x24, %3=x15, %4=x25, %5=x28, %6=x20, %7=x14, %8=x19, %9=x23, %10=x5, %11=x4, %12=x6, %13=x1, %14=x22, %15=x30, %16=x3, %17=x17, %18=x26, %19=x27)
@[expose] def decompress_ir_407 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .X64 false true 19,  -- %20
      .pure (.const64 0x8#64) [],  -- %21
      .pure .add64 [1, 0],  -- %22
      .load .W32 false false 0,  -- %23
      .pure (.const32 0x1#32) [],  -- %24
      .pure .sub32 [1, 0],  -- %25
      .pure .zext32to64 [0]  -- %26
    ],
    term := .jump 409 [0, 6, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7] }

theorem decompress_blk407_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_407 decompress_blk_407 = true := by
  decide +kernel

theorem decompress_blk407_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 407 decompress_blk_407 == some decompress_ir_407) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_408 : List (BitVec 8) :=
  [0x0c#8, 0x21#8, 0x00#8, 0x51#8, 0x4a#8, 0x05#8, 0x00#8, 0x51#8, 0x9f#8, 0x21#8, 0x00#8, 0x31#8, 0x2c#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_408 : FnMachBlock :=
  { startOff := 9948,
    insts := [
      { inst := .addSubImm .W32 .SUB (.gpr 12#5) (.gpr 8#5) 8#12 false },
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 10#5) 1#12 false },
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 12#5) 8#12 false }
    ],
    term := some { inst := .bCond .GT 0xffffffffffffffc4#64 } }

-- Block 408 (%0=x8, %1=x10, %2=x11, %3=x0, %4=x9, %5=x24, %6=x15, %7=x25, %8=x27, %9=x1, %10=x19, %11=x23, %12=x5, %13=x28, %14=x20, %15=x14, %16=x4, %17=x6, %18=x22, %19=x30, %20=x3, %21=x17, %22=x26)
@[expose] def decompress_ir_408 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [22],  -- %23
      .pure (.const32 0x8#32) [],  -- %24
      .pure .sub32 [1, 0],  -- %25
      .pure .trunc64to32 [24],  -- %26
      .pure (.const32 0x1#32) [],  -- %27
      .pure .sub32 [1, 0],  -- %28
      .pure (.const32 0x8#32) [],  -- %29
      .pure .add32 [4, 0],  -- %30
      .pure .addFlags32 [5, 1],  -- %31
      .pure .zext32to64 [3]  -- %32
    ],
    term := .condBr (.flags .GT 1) 406 [32, 30, 29, 24, 27, 23, 26, 25, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 10] 409 [0, 28, 29, 32, 27, 26, 25, 19, 18, 17, 22, 21, 20, 16, 15, 23, 14, 13, 12, 11, 10, 24] }

theorem decompress_blk408_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_408 decompress_blk_408 = true := by
  decide +kernel

theorem decompress_blk408_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 408 decompress_blk_408 == some decompress_ir_408) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_409 : List (BitVec 8) :=
  [0x5f#8, 0x05#8, 0x00#8, 0x31#8, 0x00#8, 0x02#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_409 : FnMachBlock :=
  { startOff := 9964,
    insts := [
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0x40#64 } }

-- Block 409 (%0=x10, %1=x9, %2=x0, %3=x8, %4=x24, %5=x15, %6=x25, %7=x28, %8=x20, %9=x14, %10=x19, %11=x23, %12=x5, %13=x4, %14=x6, %15=x1, %16=x22, %17=x30, %18=x3, %19=x17, %20=x26, %21=x27)
@[expose] def decompress_ir_409 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [21],  -- %22
      .pure (.const32 0x1#32) [],  -- %23
      .pure .add32 [1, 0],  -- %24
      .pure .addFlags32 [2, 1]  -- %25
    ],
    term := .condBr (.flags .EQ 0) 412 [21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5] 410 [24, 23, 22, 25, 21, 20, 19, 4, 10, 15, 14, 13, 18, 17, 16, 12, 11, 9, 8, 7, 6, 5] }

theorem decompress_blk409_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_409 decompress_blk_409 = true := by
  decide +kernel

theorem decompress_blk409_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 409 decompress_blk_409 == some decompress_ir_409) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_410 : List (BitVec 8) :=
  [0x2c#8, 0x01#8, 0x40#8, 0xf9#8, 0x0b#8, 0x20#8, 0x40#8, 0xb9#8, 0x08#8, 0x21#8, 0x00#8, 0x11#8, 0x8d#8, 0x15#8, 0x40#8, 0x38#8, 0x2c#8, 0x01#8, 0x00#8, 0xf9#8, 0x2c#8, 0x0d#8, 0x40#8, 0xb9#8, 0xab#8, 0x21#8, 0x0b#8, 0x2a#8, 0x8c#8, 0x05#8, 0x00#8, 0x31#8, 0x0b#8, 0x20#8, 0x04#8, 0x29#8, 0x2a#8, 0x31#8, 0x01#8, 0x29#8, 0x03#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_410 : FnMachBlock :=
  { startOff := 9972,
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

-- Block 410 (%0=x9, %1=x0, %2=x8, %3=x10, %4=x24, %5=x15, %6=x25, %7=x27, %8=x1, %9=x19, %10=x23, %11=x5, %12=x28, %13=x20, %14=x14, %15=x4, %16=x6, %17=x22, %18=x30, %19=x3, %20=x17, %21=x26)
@[expose] def decompress_ir_410 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .X64 false true 21,  -- %22
      .pure (.const64 0x20#64) [],  -- %23
      .pure .add64 [22, 0],  -- %24
      .load .W32 false false 0,  -- %25
      .pure .trunc64to32 [23],  -- %26
      .pure (.const32 0x8#32) [],  -- %27
      .pure .add32 [1, 0],  -- %28
      .pure (.const64 0x1#64) [],  -- %29
      .pure .add64 [7, 0],  -- %30
      .load .B8 false false 8,  -- %31
      .store .X64 31 1,  -- effect
      .pure (.const64 0xc#64) [],  -- %32
      .pure .add64 [32, 0],  -- %33
      .load .W32 false false 0,  -- %34
      .pure (.shl32Imm 8) [9],  -- %35
      .pure .or32 [4, 0],  -- %36
      .pure (.const32 0x1#32) [],  -- %37
      .pure .add32 [3, 0],  -- %38
      .pure .addFlags32 [4, 1],  -- %39
      .pure .zext32to64 [3],  -- %40
      .pure .zext32to64 [12],  -- %41
      .pure (.shl64Imm 32) [0],  -- %42
      .pure .or64 [2, 0],  -- %43
      .pure (.const64 0x20#64) [],  -- %44
      .pure .add64 [43, 0],  -- %45
      .store .X64 0 2,  -- effect
      .pure .trunc64to32 [42],  -- %46
      .pure .zext32to64 [0],  -- %47
      .pure .zext32to64 [9],  -- %48
      .pure (.shl64Imm 32) [0],  -- %49
      .pure .or64 [2, 0],  -- %50
      .pure (.const64 0x8#64) [],  -- %51
      .pure .add64 [51, 0],  -- %52
      .store .X64 0 2,  -- effect
      .pure .zext32to64 [24],  -- %53
      .pure .zext32to64 [17],  -- %54
      .pure .zext32to64 [26],  -- %55
      .pure .zext32to64 [19]  -- %56
    ],
    term := .condBr (.flags .CC 17) 408 [3, 53, 2, 55, 56, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35] 411 [56, 1, 53, 0, 55, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35] }

theorem decompress_blk410_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_410 decompress_blk_410 = true := by
  decide +kernel

theorem decompress_blk410_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 410 decompress_blk_410 == some decompress_ir_410) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_411 : List (BitVec 8) :=
  [0x2c#8, 0x11#8, 0x40#8, 0xb9#8, 0x8c#8, 0x05#8, 0x00#8, 0x11#8, 0x2c#8, 0x11#8, 0x00#8, 0xb9#8, 0xec#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_411 : FnMachBlock :=
  { startOff := 10016,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 12#5) (.gpr 12#5) 1#12 false },
      { inst := .str .W32 (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) }
    ],
    term := some { inst := .b 0xffffffffffffffb0#64 } }

-- Block 411 (%0=x9, %1=x8, %2=x10, %3=x11, %4=x0, %5=x24, %6=x15, %7=x25, %8=x27, %9=x1, %10=x19, %11=x23, %12=x5, %13=x28, %14=x20, %15=x14, %16=x4, %17=x6, %18=x22, %19=x30, %20=x3, %21=x17, %22=x26)
@[expose] def decompress_ir_411 : BasicBlock :=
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
    term := .jump 408 [28, 27, 26, 25, 29, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7] }

theorem decompress_blk411_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_411 decompress_blk_411 = true := by
  decide +kernel

theorem decompress_blk411_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 411 decompress_blk_411 == some decompress_ir_411) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_412 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x1f#8, 0x2a#8, 0x11#8, 0x01#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_412 : FnMachBlock :=
  { startOff := 10032,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 0#5) (.xzr) (.xzr) .LSL 0 }
    ],
    term := some { inst := .b 0x444#64 } }

-- Block 412 (%0=x24, %1=x15, %2=x25, %3=x28, %4=x20, %5=x14, %6=x19, %7=x23, %8=x5, %9=x4, %10=x6, %11=x1, %12=x22, %13=x30, %14=x3, %15=x17, %16=x26)
@[expose] def decompress_ir_412 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %17
      .pure (.const32 0x0#32) [],  -- %18
      .pure .or32 [1, 0],  -- %19
      .pure .zext32to64 [0]  -- %20
    ],
    term := .jump 447 [20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 0] }

theorem decompress_blk412_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_412 decompress_blk_412 = true := by
  decide +kernel

theorem decompress_blk412_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 412 decompress_blk_412 == some decompress_ir_412) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_413 : List (BitVec 8) :=
  [0xa9#8, 0x04#8, 0x80#8, 0x52#8, 0x1f#8, 0x05#8, 0x00#8, 0x71#8, 0x09#8, 0x08#8, 0x00#8, 0xb9#8, 0xab#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_413 : FnMachBlock :=
  { startOff := 10040,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x25#16 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 1#12 false },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 0#5) 0x8#64) }
    ],
    term := some { inst := .bCond .LT 0x14#64 } }

-- Block 413 (%0=x8, %1=x0, %2=x17, %3=x3, %4=x30, %5=x24, %6=x16, %7=x15, %8=x4, %9=x6, %10=x19, %11=x1, %12=x20, %13=x5, %14=x14, %15=x23, %16=x28, %17=x18, %18=x25, %19=x2, %20=x21, %21=x26, %22=x7, %23=x11, %24=x27, %25=x22)
@[expose] def decompress_ir_413 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x25#32) [],  -- %26
      .pure .trunc64to32 [26],  -- %27
      .pure (.const32 0x1#32) [],  -- %28
      .pure .sub32 [1, 0],  -- %29
      .pure .subFlags32 [2, 1],  -- %30
      .pure (.const64 0x8#64) [],  -- %31
      .pure .add64 [30, 0],  -- %32
      .store .W32 0 6  -- effect
    ],
    term := .condBr (.flags .LT 2) 415 [30, 29, 28, 27, 26, 31, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 32, 7, 8] 414 [10, 9, 31, 32, 27, 8, 24, 7, 23, 28, 20, 25, 22, 15, 13, 29, 12, 16, 19, 30, 17, 26, 18, 14, 21] }

theorem decompress_blk413_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_413 decompress_blk_413 = true := by
  decide +kernel

theorem decompress_blk413_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 413 decompress_blk_413 == some decompress_ir_413) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_414 : List (BitVec 8) :=
  [0xfa#8, 0x03#8, 0x07#8, 0x2a#8, 0xe7#8, 0x03#8, 0x0b#8, 0x2a#8, 0x0b#8, 0x20#8, 0x40#8, 0xb9#8, 0x61#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_414 : FnMachBlock :=
  { startOff := 10056,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 26#5) (.xzr) (.gpr 7#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 7#5) (.xzr) (.gpr 11#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.gpr 0#5) 0x20#64) }
    ],
    term := some { inst := .b 0x184#64 } }

-- Block 414 (%0=x7, %1=x11, %2=x0, %3=x8, %4=x24, %5=x27, %6=x4, %7=x22, %8=x6, %9=x30, %10=x20, %11=x15, %12=x19, %13=x18, %14=x2, %15=x3, %16=x21, %17=x28, %18=x5, %19=x17, %20=x23, %21=x16, %22=x14, %23=x25, %24=x1)
@[expose] def decompress_ir_414 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %25
      .pure .trunc64to32 [25],  -- %26
      .pure .or32 [1, 0],  -- %27
      .pure (.const32 0x0#32) [],  -- %28
      .pure .trunc64to32 [27],  -- %29
      .pure .or32 [1, 0],  -- %30
      .pure (.const64 0x20#64) [],  -- %31
      .pure .add64 [29, 0],  -- %32
      .load .W32 false false 0,  -- %33
      .pure .zext32to64 [0],  -- %34
      .pure .zext32to64 [4],  -- %35
      .pure .zext32to64 [8]  -- %36
    ],
    term := .jump 422 [33, 2, 34, 1, 0, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12] }

theorem decompress_blk414_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_414 decompress_blk_414 = true := by
  decide +kernel

theorem decompress_blk414_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 414 decompress_blk_414 == some decompress_ir_414) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_415 : List (BitVec 8) :=
  [0xe9#8, 0x03#8, 0x11#8, 0x2a#8, 0xea#8, 0x03#8, 0x03#8, 0x2a#8, 0xe3#8, 0x03#8, 0x1e#8, 0x2a#8, 0xfe#8, 0x03#8, 0x18#8, 0x2a#8, 0xf8#8, 0x03#8, 0x10#8, 0x2a#8, 0xf0#8, 0x03#8, 0x09#8, 0x2a#8, 0x09#8, 0x00#8, 0x40#8, 0xf9#8, 0xf1#8, 0x03#8, 0x0f#8, 0x2a#8, 0xef#8, 0x03#8, 0x04#8, 0xaa#8, 0xe4#8, 0x03#8, 0x06#8, 0xaa#8, 0xe6#8, 0x03#8, 0x13#8, 0xaa#8, 0xf3#8, 0x03#8, 0x01#8, 0xaa#8, 0xe1#8, 0x03#8, 0x14#8, 0x2a#8, 0xf4#8, 0x03#8, 0x05#8, 0xaa#8, 0xe5#8, 0x03#8, 0x0e#8, 0xaa#8, 0xee#8, 0x03#8, 0x17#8, 0x2a#8, 0xf7#8, 0x03#8, 0x1c#8, 0x2a#8, 0xfc#8, 0x03#8, 0x12#8, 0x2a#8, 0xf2#8, 0x03#8, 0x19#8, 0xaa#8, 0xf9#8, 0x03#8, 0x02#8, 0xaa#8, 0xe2#8, 0x03#8, 0x15#8, 0x2a#8, 0xf5#8, 0x03#8, 0x0a#8, 0x2a#8, 0x2a#8, 0x09#8, 0x40#8, 0xb9#8, 0xba#8, 0x43#8, 0x1b#8, 0xb8#8, 0xfa#8, 0x03#8, 0x07#8, 0x2a#8, 0xe7#8, 0x03#8, 0x0b#8, 0x2a#8, 0x4a#8, 0x05#8, 0x00#8, 0x51#8, 0x05#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_415 : FnMachBlock :=
  { startOff := 10072,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 9#5) (.xzr) (.gpr 17#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 10#5) (.xzr) (.gpr 3#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 3#5) (.xzr) (.gpr 30#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 30#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 24#5) (.xzr) (.gpr 16#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 16#5) (.xzr) (.gpr 9#5) .LSL 0 },
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 0#5) 0x0#64) },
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
      { inst := .logicalShift .W32 .ORR (.gpr 21#5) (.xzr) (.gpr 10#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 9#5) 0x8#64) },
      { inst := .str .W32 (.gpr 26#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffb4#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 26#5) (.xzr) (.gpr 7#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 7#5) (.xzr) (.gpr 11#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .b 0x14#64 } }

-- Block 415 (%0=x17, %1=x3, %2=x30, %3=x24, %4=x16, %5=x0, %6=x15, %7=x4, %8=x6, %9=x19, %10=x1, %11=x20, %12=x5, %13=x14, %14=x23, %15=x28, %16=x18, %17=x25, %18=x2, %19=x21, %20=x26, %21=x7, %22=x11, %23=x8, %24=x22, %25=x27)
@[expose] def decompress_ir_415 : BasicBlock :=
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
      .pure .or32 [0, 13],  -- %42
      .load .X64 false true 37,  -- %43
      .pure (.const32 0x0#32) [],  -- %44
      .pure .trunc64to32 [38],  -- %45
      .pure .or32 [1, 0],  -- %46
      .pure (.const64 0x0#64) [],  -- %47
      .pure .or64 [0, 40],  -- %48
      .pure (.const64 0x0#64) [],  -- %49
      .pure .or64 [0, 41],  -- %50
      .pure (.const64 0x0#64) [],  -- %51
      .pure .or64 [0, 42],  -- %52
      .pure (.const64 0x0#64) [],  -- %53
      .pure .or64 [0, 43],  -- %54
      .pure (.const32 0x0#32) [],  -- %55
      .pure .trunc64to32 [44],  -- %56
      .pure .or32 [1, 0],  -- %57
      .pure (.const64 0x0#64) [],  -- %58
      .pure .or64 [0, 46],  -- %59
      .pure (.const64 0x0#64) [],  -- %60
      .pure .or64 [0, 47],  -- %61
      .pure (.const32 0x0#32) [],  -- %62
      .pure .trunc64to32 [48],  -- %63
      .pure .or32 [1, 0],  -- %64
      .pure (.const32 0x0#32) [],  -- %65
      .pure .trunc64to32 [50],  -- %66
      .pure .or32 [1, 0],  -- %67
      .pure (.const32 0x0#32) [],  -- %68
      .pure .trunc64to32 [52],  -- %69
      .pure .or32 [1, 0],  -- %70
      .pure (.const64 0x0#64) [],  -- %71
      .pure .or64 [0, 54],  -- %72
      .pure (.const64 0x0#64) [],  -- %73
      .pure .or64 [0, 55],  -- %74
      .pure (.const32 0x0#32) [],  -- %75
      .pure .trunc64to32 [56],  -- %76
      .pure .or32 [1, 0],  -- %77
      .pure (.const32 0x0#32) [],  -- %78
      .pure .or32 [0, 47],  -- %79
      .pure (.const64 0x8#64) [],  -- %80
      .pure .add64 [37, 0],  -- %81
      .load .W32 false false 0,  -- %82
      .pure (.allocaAddr 0 136) [],  -- %83
      .pure (.const64 0xffffffffffffffb4#64) [],  -- %84
      .pure .add64 [1, 0],  -- %85
      .pure .trunc64to32 [65],  -- %86
      .store .W32 1 0,  -- effect
      .pure (.const32 0x0#32) [],  -- %87
      .pure .trunc64to32 [66],  -- %88
      .pure .or32 [1, 0],  -- %89
      .pure (.const32 0x0#32) [],  -- %90
      .pure .trunc64to32 [68],  -- %91
      .pure .or32 [1, 0],  -- %92
      .pure (.const32 0x1#32) [],  -- %93
      .pure .sub32 [11, 0],  -- %94
      .pure .zext32to64 [0],  -- %95
      .pure .zext32to64 [3],  -- %96
      .pure .zext32to64 [7],  -- %97
      .pure .zext32to64 [18],  -- %98
      .pure .zext32to64 [56],  -- %99
      .pure .zext32to64 [59],  -- %100
      .pure .zext32to64 [23],  -- %101
      .pure .zext32to64 [31],  -- %102
      .pure .zext32to64 [35],  -- %103
      .pure .zext32to64 [39],  -- %104
      .pure .zext32to64 [47],  -- %105
      .pure .zext32to64 [59],  -- %106
      .pure .zext32to64 [69],  -- %107
      .pure .zext32to64 [73]  -- %108
    ],
    term := .jump 417 [13, 12, 11, 10, 9, 8, 7, 34, 36, 6, 5, 4, 47, 49, 3, 54, 56, 58, 60, 2, 1, 0, 65, 103, 85, 84, 83] }

theorem decompress_blk415_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_415 decompress_blk_415 = true := by
  decide +kernel

theorem decompress_blk415_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 415 decompress_blk_415 == some decompress_ir_415) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_416 : List (BitVec 8) :=
  [0x0c#8, 0x21#8, 0x00#8, 0x51#8, 0x4a#8, 0x05#8, 0x00#8, 0x51#8, 0x9f#8, 0x21#8, 0x00#8, 0x31#8, 0x8c#8, 0x05#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_416 : FnMachBlock :=
  { startOff := 10184,
    insts := [
      { inst := .addSubImm .W32 .SUB (.gpr 12#5) (.gpr 8#5) 8#12 false },
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 10#5) 1#12 false },
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 12#5) 8#12 false }
    ],
    term := some { inst := .bCond .GT 0xb0#64 } }

-- Block 416 (%0=x8, %1=x10, %2=x21, %3=x16, %4=x24, %5=x2, %6=x25, %7=x18, %8=x28, %9=x23, %10=x14, %11=x5, %12=x20, %13=x1, %14=x19, %15=x6, %16=x4, %17=x15, %18=x17, %19=x30, %20=x3, %21=x11, %22=x0, %23=x7, %24=x26, %25=x9, %26=x27, %27=x22)
@[expose] def decompress_ir_416 : BasicBlock :=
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
    term := .condBr (.flags .GT 1) 421 [35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 37, 16, 15, 14, 13, 11, 10] 417 [0, 14, 13, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 12, 15, 37, 10, 11] }

theorem decompress_blk416_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_416 decompress_blk_416 = true := by
  decide +kernel

theorem decompress_blk416_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 416 decompress_blk_416 == some decompress_ir_416) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_417 : List (BitVec 8) :=
  [0x5f#8, 0x05#8, 0x00#8, 0x31#8, 0x00#8, 0x02#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_417 : FnMachBlock :=
  { startOff := 10200,
    insts := [
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0x40#64 } }

-- Block 417 (%0=x10, %1=x7, %2=x26, %3=x21, %4=x16, %5=x24, %6=x2, %7=x25, %8=x18, %9=x28, %10=x23, %11=x14, %12=x5, %13=x20, %14=x1, %15=x19, %16=x6, %17=x4, %18=x15, %19=x17, %20=x30, %21=x3, %22=x9, %23=x0, %24=x8, %25=x22, %26=x27)
@[expose] def decompress_ir_417 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [26],  -- %27
      .pure (.const32 0x1#32) [],  -- %28
      .pure .add32 [1, 0],  -- %29
      .pure .addFlags32 [2, 1]  -- %30
    ],
    term := .condBr (.flags .EQ 0) 420 [29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 5, 4] 418 [8, 7, 6, 30, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 29, 28, 4, 5] }

theorem decompress_blk417_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_417 decompress_blk_417 = true := by
  decide +kernel

theorem decompress_blk417_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 417 decompress_blk_417 == some decompress_ir_417) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_418 : List (BitVec 8) :=
  [0x2c#8, 0x01#8, 0x40#8, 0xf9#8, 0x0b#8, 0x20#8, 0x40#8, 0xb9#8, 0x08#8, 0x21#8, 0x00#8, 0x11#8, 0x8d#8, 0x15#8, 0x40#8, 0x38#8, 0x2c#8, 0x01#8, 0x00#8, 0xf9#8, 0x2c#8, 0x0d#8, 0x40#8, 0xb9#8, 0xab#8, 0x21#8, 0x0b#8, 0x2a#8, 0x8c#8, 0x05#8, 0x00#8, 0x31#8, 0x0b#8, 0x20#8, 0x04#8, 0x29#8, 0x2a#8, 0x31#8, 0x01#8, 0x29#8, 0x03#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_418 : FnMachBlock :=
  { startOff := 10208,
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

-- Block 418 (%0=x9, %1=x0, %2=x8, %3=x10, %4=x21, %5=x16, %6=x24, %7=x2, %8=x25, %9=x18, %10=x28, %11=x23, %12=x14, %13=x5, %14=x20, %15=x1, %16=x19, %17=x6, %18=x4, %19=x15, %20=x17, %21=x30, %22=x3, %23=x7, %24=x26, %25=x27, %26=x22)
@[expose] def decompress_ir_418 : BasicBlock :=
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
    term := .condBr (.flags .CC 17) 416 [3, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 2, 60, 38, 37, 61, 36, 35] 419 [61, 1, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 0, 60, 38, 37, 36, 35] }

theorem decompress_blk418_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_418 decompress_blk_418 = true := by
  decide +kernel

theorem decompress_blk418_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 418 decompress_blk_418 == some decompress_ir_418) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_419 : List (BitVec 8) :=
  [0x2c#8, 0x11#8, 0x40#8, 0xb9#8, 0x8c#8, 0x05#8, 0x00#8, 0x11#8, 0x2c#8, 0x11#8, 0x00#8, 0xb9#8, 0xec#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_419 : FnMachBlock :=
  { startOff := 10252,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 12#5) (.gpr 12#5) 1#12 false },
      { inst := .str .W32 (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) }
    ],
    term := some { inst := .b 0xffffffffffffffb0#64 } }

-- Block 419 (%0=x9, %1=x8, %2=x10, %3=x21, %4=x16, %5=x24, %6=x2, %7=x25, %8=x18, %9=x28, %10=x23, %11=x14, %12=x5, %13=x20, %14=x1, %15=x19, %16=x6, %17=x4, %18=x15, %19=x17, %20=x30, %21=x3, %22=x11, %23=x0, %24=x7, %25=x26, %26=x27, %27=x22)
@[expose] def decompress_ir_419 : BasicBlock :=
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
    term := .jump 416 [33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 34, 8, 7] }

theorem decompress_blk419_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_419 decompress_blk_419 = true := by
  decide +kernel

theorem decompress_blk419_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 419 decompress_blk_419 == some decompress_ir_419) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_420 : List (BitVec 8) :=
  [0xeb#8, 0x03#8, 0x07#8, 0x2a#8, 0xe7#8, 0x03#8, 0x1a#8, 0x2a#8, 0xba#8, 0x43#8, 0x5b#8, 0xb8#8, 0xe9#8, 0x03#8, 0x15#8, 0x2a#8, 0xe8#8, 0x03#8, 0x10#8, 0x2a#8, 0xe0#8, 0x03#8, 0x1f#8, 0x2a#8, 0xf0#8, 0x03#8, 0x18#8, 0x2a#8, 0xf5#8, 0x03#8, 0x02#8, 0x2a#8, 0xe2#8, 0x03#8, 0x19#8, 0xaa#8, 0xf9#8, 0x03#8, 0x12#8, 0xaa#8, 0xf2#8, 0x03#8, 0x1c#8, 0x2a#8, 0xfc#8, 0x03#8, 0x17#8, 0x2a#8, 0xf7#8, 0x03#8, 0x0e#8, 0x2a#8, 0xee#8, 0x03#8, 0x05#8, 0xaa#8, 0xe5#8, 0x03#8, 0x14#8, 0xaa#8, 0xf4#8, 0x03#8, 0x01#8, 0x2a#8, 0xe1#8, 0x03#8, 0x13#8, 0xaa#8, 0xf3#8, 0x03#8, 0x06#8, 0xaa#8, 0xe6#8, 0x03#8, 0x04#8, 0xaa#8, 0xe4#8, 0x03#8, 0x0f#8, 0xaa#8, 0xef#8, 0x03#8, 0x11#8, 0x2a#8, 0xf1#8, 0x03#8, 0x08#8, 0x2a#8, 0xf8#8, 0x03#8, 0x1e#8, 0x2a#8, 0xfe#8, 0x03#8, 0x03#8, 0x2a#8, 0xe3#8, 0x03#8, 0x09#8, 0x2a#8, 0x8d#8, 0x01#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_420 : FnMachBlock :=
  { startOff := 10268,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.xzr) (.gpr 7#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 7#5) (.xzr) (.gpr 26#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 26#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffb4#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 9#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 8#5) (.xzr) (.gpr 16#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 0#5) (.xzr) (.xzr) .LSL 0 },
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
      { inst := .logicalShift .W32 .ORR (.gpr 17#5) (.xzr) (.gpr 8#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 24#5) (.xzr) (.gpr 30#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 30#5) (.xzr) (.gpr 3#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 3#5) (.xzr) (.gpr 9#5) .LSL 0 }
    ],
    term := some { inst := .b 0x634#64 } }

-- Block 420 (%0=x7, %1=x26, %2=x21, %3=x16, %4=x24, %5=x2, %6=x25, %7=x18, %8=x28, %9=x23, %10=x14, %11=x5, %12=x20, %13=x1, %14=x19, %15=x6, %16=x4, %17=x15, %18=x17, %19=x30, %20=x3, %21=x22, %22=x27)
@[expose] def decompress_ir_420 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %23
      .pure .trunc64to32 [23],  -- %24
      .pure .or32 [1, 0],  -- %25
      .pure (.const32 0x0#32) [],  -- %26
      .pure .trunc64to32 [25],  -- %27
      .pure .or32 [1, 0],  -- %28
      .pure (.allocaAddr 0 136) [],  -- %29
      .pure (.const64 0xffffffffffffffb4#64) [],  -- %30
      .pure .add64 [1, 0],  -- %31
      .load .W32 false false 0,  -- %32
      .pure (.const32 0x0#32) [],  -- %33
      .pure .trunc64to32 [31],  -- %34
      .pure .or32 [1, 0],  -- %35
      .pure (.const32 0x0#32) [],  -- %36
      .pure .trunc64to32 [33],  -- %37
      .pure .or32 [1, 0],  -- %38
      .pure (.const32 0x0#32) [],  -- %39
      .pure (.const32 0x0#32) [],  -- %40
      .pure .or32 [1, 0],  -- %41
      .pure (.const32 0x0#32) [],  -- %42
      .pure .trunc64to32 [38],  -- %43
      .pure .or32 [1, 0],  -- %44
      .pure (.const32 0x0#32) [],  -- %45
      .pure .trunc64to32 [40],  -- %46
      .pure .or32 [1, 0],  -- %47
      .pure (.const64 0x0#64) [],  -- %48
      .pure .or64 [0, 42],  -- %49
      .pure (.const64 0x0#64) [],  -- %50
      .pure .or64 [0, 43],  -- %51
      .pure (.const32 0x0#32) [],  -- %52
      .pure .trunc64to32 [44],  -- %53
      .pure .or32 [1, 0],  -- %54
      .pure (.const32 0x0#32) [],  -- %55
      .pure .trunc64to32 [46],  -- %56
      .pure .or32 [1, 0],  -- %57
      .pure (.const32 0x0#32) [],  -- %58
      .pure .trunc64to32 [48],  -- %59
      .pure .or32 [1, 0],  -- %60
      .pure (.const64 0x0#64) [],  -- %61
      .pure .or64 [0, 50],  -- %62
      .pure (.const64 0x0#64) [],  -- %63
      .pure .or64 [0, 51],  -- %64
      .pure (.const32 0x0#32) [],  -- %65
      .pure .trunc64to32 [52],  -- %66
      .pure .or32 [1, 0],  -- %67
      .pure (.const64 0x0#64) [],  -- %68
      .pure .or64 [0, 54],  -- %69
      .pure (.const64 0x0#64) [],  -- %70
      .pure .or64 [0, 55],  -- %71
      .pure (.const64 0x0#64) [],  -- %72
      .pure .or64 [0, 56],  -- %73
      .pure (.const64 0x0#64) [],  -- %74
      .pure .or64 [0, 57],  -- %75
      .pure (.const32 0x0#32) [],  -- %76
      .pure .trunc64to32 [58],  -- %77
      .pure .or32 [1, 0],  -- %78
      .pure (.const32 0x0#32) [],  -- %79
      .pure .or32 [0, 41],  -- %80
      .pure (.const32 0x0#32) [],  -- %81
      .pure .trunc64to32 [62],  -- %82
      .pure .or32 [1, 0],  -- %83
      .pure (.const32 0x0#32) [],  -- %84
      .pure .trunc64to32 [64],  -- %85
      .pure .or32 [1, 0],  -- %86
      .pure (.const32 0x0#32) [],  -- %87
      .pure .or32 [0, 52],  -- %88
      .pure .zext32to64 [2],  -- %89
      .pure .zext32to64 [22],  -- %90
      .pure .zext32to64 [65],  -- %91
      .pure .zext32to64 [13],  -- %92
      .pure .zext32to64 [38],  -- %93
      .pure .zext32to64 [5],  -- %94
      .pure .zext32to64 [47],  -- %95
      .pure .zext32to64 [38],  -- %96
      .pure .zext32to64 [16],  -- %97
      .pure .zext32to64 [37],  -- %98
      .pure .zext32to64 [70],  -- %99
      .pure .zext32to64 [55],  -- %100
      .pure .zext32to64 [17],  -- %101
      .pure .zext32to64 [69],  -- %102
      .pure .zext32to64 [61]  -- %103
    ],
    term := .jump 475 [82, 30, 14, 13, 12, 11, 32, 10, 54, 9, 8, 7, 39, 6, 5, 4, 3, 81, 2, 1, 41, 28, 52, 34, 0] }

theorem decompress_blk420_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_420 decompress_blk_420 = true := by
  decide +kernel

theorem decompress_blk420_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 420 decompress_blk_420 == some decompress_ir_420) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_421 : List (BitVec 8) :=
  [0xea#8, 0x03#8, 0x15#8, 0x2a#8, 0xe9#8, 0x03#8, 0x10#8, 0x2a#8, 0xf0#8, 0x03#8, 0x18#8, 0x2a#8, 0xf5#8, 0x03#8, 0x02#8, 0x2a#8, 0xe2#8, 0x03#8, 0x19#8, 0xaa#8, 0xf9#8, 0x03#8, 0x12#8, 0xaa#8, 0xf2#8, 0x03#8, 0x1c#8, 0x2a#8, 0xfc#8, 0x03#8, 0x17#8, 0x2a#8, 0xf7#8, 0x03#8, 0x0e#8, 0x2a#8, 0xee#8, 0x03#8, 0x05#8, 0xaa#8, 0xe5#8, 0x03#8, 0x14#8, 0xaa#8, 0xf4#8, 0x03#8, 0x01#8, 0x2a#8, 0xe1#8, 0x03#8, 0x13#8, 0xaa#8, 0xf3#8, 0x03#8, 0x06#8, 0xaa#8, 0xe6#8, 0x03#8, 0x04#8, 0xaa#8, 0xe4#8, 0x03#8, 0x0f#8, 0xaa#8, 0xef#8, 0x03#8, 0x11#8, 0x2a#8, 0xf1#8, 0x03#8, 0x09#8, 0x2a#8, 0xf8#8, 0x03#8, 0x1e#8, 0x2a#8, 0xfe#8, 0x03#8, 0x03#8, 0x2a#8, 0xe3#8, 0x03#8, 0x0a#8, 0x2a#8]

@[expose] def decompress_blk_421 : FnMachBlock :=
  { startOff := 10372,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 10#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 9#5) (.xzr) (.gpr 16#5) .LSL 0 },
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
      { inst := .logicalShift .W32 .ORR (.gpr 17#5) (.xzr) (.gpr 9#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 24#5) (.xzr) (.gpr 30#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 30#5) (.xzr) (.gpr 3#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 3#5) (.xzr) (.gpr 10#5) .LSL 0 }
    ],
    term := none }

-- Block 421 (%0=x21, %1=x16, %2=x24, %3=x2, %4=x25, %5=x18, %6=x28, %7=x23, %8=x14, %9=x5, %10=x20, %11=x1, %12=x19, %13=x6, %14=x4, %15=x15, %16=x17, %17=x30, %18=x3, %19=x8, %20=x11, %21=x0, %22=x7, %23=x26, %24=x27, %25=x22)
@[expose] def decompress_ir_421 : BasicBlock :=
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
      .pure (.const64 0x0#64) [],  -- %38
      .pure .or64 [0, 34],  -- %39
      .pure (.const64 0x0#64) [],  -- %40
      .pure .or64 [0, 35],  -- %41
      .pure (.const32 0x0#32) [],  -- %42
      .pure .trunc64to32 [36],  -- %43
      .pure .or32 [1, 0],  -- %44
      .pure (.const32 0x0#32) [],  -- %45
      .pure .trunc64to32 [38],  -- %46
      .pure .or32 [1, 0],  -- %47
      .pure (.const32 0x0#32) [],  -- %48
      .pure .trunc64to32 [40],  -- %49
      .pure .or32 [1, 0],  -- %50
      .pure (.const64 0x0#64) [],  -- %51
      .pure .or64 [0, 42],  -- %52
      .pure (.const64 0x0#64) [],  -- %53
      .pure .or64 [0, 43],  -- %54
      .pure (.const32 0x0#32) [],  -- %55
      .pure .trunc64to32 [44],  -- %56
      .pure .or32 [1, 0],  -- %57
      .pure (.const64 0x0#64) [],  -- %58
      .pure .or64 [0, 46],  -- %59
      .pure (.const64 0x0#64) [],  -- %60
      .pure .or64 [0, 47],  -- %61
      .pure (.const64 0x0#64) [],  -- %62
      .pure .or64 [0, 48],  -- %63
      .pure (.const64 0x0#64) [],  -- %64
      .pure .or64 [0, 49],  -- %65
      .pure (.const32 0x0#32) [],  -- %66
      .pure .trunc64to32 [50],  -- %67
      .pure .or32 [1, 0],  -- %68
      .pure (.const32 0x0#32) [],  -- %69
      .pure .or32 [0, 38],  -- %70
      .pure (.const32 0x0#32) [],  -- %71
      .pure .trunc64to32 [54],  -- %72
      .pure .or32 [1, 0],  -- %73
      .pure (.const32 0x0#32) [],  -- %74
      .pure .trunc64to32 [56],  -- %75
      .pure .or32 [1, 0],  -- %76
      .pure (.const32 0x0#32) [],  -- %77
      .pure .or32 [0, 49],  -- %78
      .pure .zext32to64 [5],  -- %79
      .pure .zext32to64 [3],  -- %80
      .pure .zext32to64 [23],  -- %81
      .pure .zext32to64 [13],  -- %82
      .pure .zext32to64 [38],  -- %83
      .pure .zext32to64 [5],  -- %84
      .pure .zext32to64 [47],  -- %85
      .pure .zext32to64 [38],  -- %86
      .pure .zext32to64 [16],  -- %87
      .pure .zext32to64 [37],  -- %88
      .pure .zext32to64 [54]  -- %89
    ],
    term := .jump 422 [70, 69, 68, 67, 66, 10, 65, 24, 64, 26, 9, 8, 7, 28, 6, 50, 5, 4, 3, 35, 2, 1, 0, 37, 48, 30] }

theorem decompress_blk421_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_421 decompress_blk_421 = true := by
  decide +kernel

theorem decompress_blk421_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 421 decompress_blk_421 == some decompress_ir_421) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_422 : List (BitVec 8) :=
  [0x08#8, 0x05#8, 0x00#8, 0x51#8, 0x69#8, 0x25#8, 0xc8#8, 0x1a#8, 0x08#8, 0x24#8, 0x00#8, 0xb9#8, 0xeb#8, 0x03#8, 0x07#8, 0x2a#8, 0xe7#8, 0x03#8, 0x1a#8, 0x2a#8, 0x2a#8, 0x01#8, 0x00#8, 0x12#8, 0x09#8, 0x7b#8, 0x1f#8, 0x33#8, 0xfa#8, 0x03#8, 0x0a#8, 0x2a#8, 0xf8#8, 0x03#8, 0x09#8, 0x2a#8]

@[expose] def decompress_blk_422 : FnMachBlock :=
  { startOff := 10456,
    insts := [
      { inst := .addSubImm .W32 .SUB (.gpr 8#5) (.gpr 8#5) 1#12 false },
      { inst := .dataProc2 .W32 .LSRV (.gpr 9#5) (.gpr 11#5) (.gpr 8#5) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.xzr) (.gpr 7#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 7#5) (.xzr) (.gpr 26#5) .LSL 0 },
      { inst := .logicalImm .W32 .AND (.gpr 10#5) (.gpr 9#5) 0x100000001#64 },
      { inst := .bitfield .W32 .BFM (.gpr 9#5) (.gpr 24#5) 31 30 },
      { inst := .logicalShift .W32 .ORR (.gpr 26#5) (.xzr) (.gpr 10#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 24#5) (.xzr) (.gpr 9#5) .LSL 0 }
    ],
    term := none }

-- Block 422 (%0=x8, %1=x11, %2=x0, %3=x7, %4=x26, %5=x24, %6=x27, %7=x4, %8=x22, %9=x6, %10=x30, %11=x20, %12=x15, %13=x19, %14=x18, %15=x2, %16=x3, %17=x21, %18=x28, %19=x5, %20=x17, %21=x23, %22=x16, %23=x14, %24=x25, %25=x1)
@[expose] def decompress_ir_422 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [25],  -- %26
      .pure (.const32 0x1#32) [],  -- %27
      .pure .sub32 [1, 0],  -- %28
      .pure .trunc64to32 [27],  -- %29
      .pure .lsr32 [0, 1],  -- %30
      .pure (.const64 0x24#64) [],  -- %31
      .pure .add64 [29, 0],  -- %32
      .store .W32 0 4,  -- effect
      .pure (.const32 0x0#32) [],  -- %33
      .pure .trunc64to32 [30],  -- %34
      .pure .or32 [1, 0],  -- %35
      .pure (.const32 0x0#32) [],  -- %36
      .pure .trunc64to32 [32],  -- %37
      .pure .or32 [1, 0],  -- %38
      .pure (.const32 0x1#32) [],  -- %39
      .pure .and32 [9, 0],  -- %40
      .pure .trunc64to32 [35],  -- %41
      .pure (.bfm32 31 30) [11, 0],  -- %42
      .pure (.const32 0x0#32) [],  -- %43
      .pure .or32 [0, 3],  -- %44
      .pure (.const32 0x0#32) [],  -- %45
      .pure .or32 [0, 3],  -- %46
      .pure .zext32to64 [0],  -- %47
      .pure .zext32to64 [12],  -- %48
      .pure .zext32to64 [10],  -- %49
      .pure .zext32to64 [5],  -- %50
      .pure .zext32to64 [22]  -- %51
    ],
    term := .jump 423 [45, 44, 4, 43, 42, 41, 40, 3, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 2, 29, 1, 28, 27, 26, 0, 49] }

theorem decompress_blk422_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_422 decompress_blk_422 = true := by
  decide +kernel

theorem decompress_blk422_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 422 decompress_blk_422 == some decompress_ir_422) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_423 : List (BitVec 8) :=
  [0x7f#8, 0x53#8, 0x00#8, 0x71#8, 0xac#8, 0xa4#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_423 : FnMachBlock :=
  { startOff := 10492,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 27#5) 20#12 false }
    ],
    term := some { inst := .bCond .GT 0x1494#64 } }

-- Block 423 (%0=x27, %1=x4, %2=x24, %3=x22, %4=x6, %5=x30, %6=x20, %7=x11, %8=x15, %9=x19, %10=x18, %11=x2, %12=x3, %13=x21, %14=x28, %15=x5, %16=x17, %17=x23, %18=x7, %19=x16, %20=x26, %21=x14, %22=x25, %23=x1, %24=x8, %25=x0)
@[expose] def decompress_ir_423 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [25],  -- %26
      .pure (.const32 0x14#32) [],  -- %27
      .pure .sub32 [1, 0],  -- %28
      .pure .subFlags32 [2, 1]  -- %29
    ],
    term := .condBr (.flags .GT 0) 602 [26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 29, 27, 9, 8, 28, 7, 6] 424 [28, 29, 27, 7, 6, 11, 22, 14, 12, 20, 9, 19, 5, 4, 26, 25, 24, 23, 21, 18, 17, 16, 15, 13, 10, 8] }

theorem decompress_blk423_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_423 decompress_blk_423 = true := by
  decide +kernel

theorem decompress_blk423_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 423 decompress_blk_423 == some decompress_ir_423) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_424 : List (BitVec 8) :=
  [0x89#8, 0xd8#8, 0x7b#8, 0xb8#8, 0x1f#8, 0x03#8, 0x09#8, 0x6b#8, 0x2d#8, 0x66#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_424 : FnMachBlock :=
  { startOff := 10500,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.RegOffset (.gpr 4#5) (.gpr 27#5) .SXTW 2) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 24#5) (.gpr 9#5) .LSL 0 }
    ],
    term := some { inst := .bCond .LE 0xcc4#64 } }

-- Block 424 (%0=x4, %1=x27, %2=x24, %3=x25, %4=x1, %5=x7, %6=x11, %7=x5, %8=x23, %9=x19, %10=x26, %11=x18, %12=x8, %13=x0, %14=x22, %15=x6, %16=x30, %17=x20, %18=x15, %19=x2, %20=x3, %21=x21, %22=x28, %23=x17, %24=x16, %25=x14)
@[expose] def decompress_ir_424 : BasicBlock :=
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
    term := .condBr (.flags .LE 0) 531 [30, 32, 31, 29, 28, 27, 33, 26, 25, 24, 23, 22, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 20] 425 [32, 21, 20, 10, 13, 17, 31, 9, 15, 33, 18, 24, 29, 16, 26, 8, 25, 11, 22, 30, 14, 12, 23, 28, 27, 19] }

theorem decompress_blk424_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_424 decompress_blk_424 = true := by
  decide +kernel

theorem decompress_blk424_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 424 decompress_blk_424 == some decompress_ir_424) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_425 : List (BitVec 8) :=
  [0x7b#8, 0x07#8, 0x00#8, 0x11#8, 0x89#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_425 : FnMachBlock :=
  { startOff := 10512,
    insts := [
      { inst := .addSubImm .W32 .ADD (.gpr 27#5) (.gpr 27#5) 1#12 false }
    ],
    term := some { inst := .b 0xfffffffffffffe24#64 } }

-- Block 425 (%0=x27, %1=x8, %2=x0, %3=x17, %4=x3, %5=x30, %6=x24, %7=x16, %8=x15, %9=x4, %10=x6, %11=x19, %12=x1, %13=x20, %14=x5, %15=x14, %16=x23, %17=x28, %18=x18, %19=x25, %20=x2, %21=x21, %22=x26, %23=x7, %24=x11, %25=x22)
@[expose] def decompress_ir_425 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [25],  -- %26
      .pure (.const32 0x1#32) [],  -- %27
      .pure .add32 [1, 0],  -- %28
      .pure .zext32to64 [0]  -- %29
    ],
    term := .jump 413 [28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 0, 4] }

theorem decompress_blk425_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_425 decompress_blk_425 = true := by
  decide +kernel

theorem decompress_blk425_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 425 decompress_blk_425 == some decompress_ir_425) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_426 : List (BitVec 8) :=
  [0xe2#8, 0x03#8, 0x1c#8, 0xaa#8, 0xeb#8, 0x03#8, 0x14#8, 0x2a#8, 0xfc#8, 0x03#8, 0x0e#8, 0x2a#8, 0xae#8, 0x03#8, 0x5e#8, 0xf8#8, 0xb4#8, 0x83#8, 0x5d#8, 0xb8#8, 0xa7#8, 0x03#8, 0x5f#8, 0xb8#8, 0xf0#8, 0x03#8, 0x13#8, 0x2a#8, 0xf9#8, 0x03#8, 0x17#8, 0xaa#8]

@[expose] def decompress_blk_426 : FnMachBlock :=
  { startOff := 10520,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 28#5) (.xzr) (.gpr 14#5) .LSL 0 },
      { inst := .ldr .W64 .X64 false (.gpr 14#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffe0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 20#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffd8#64) },
      { inst := .ldr .W32 .W32 false (.gpr 7#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff0#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 16#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 25#5) (.xzr) (.gpr 23#5) .LSL 0 }
    ],
    term := none }

-- Block 426 (%0=x28, %1=x20, %2=x14, %3=x19, %4=x23, %5=x5, %6=x4, %7=x6, %8=x1, %9=x22, %10=x30, %11=x18, %12=x3, %13=x21, %14=x17, %15=x27, %16=x26, %17=x0)
@[expose] def decompress_ir_426 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %18
      .pure .or64 [0, 18],  -- %19
      .pure (.const32 0x0#32) [],  -- %20
      .pure .trunc64to32 [19],  -- %21
      .pure .or32 [1, 0],  -- %22
      .pure (.const32 0x0#32) [],  -- %23
      .pure .trunc64to32 [21],  -- %24
      .pure .or32 [1, 0],  -- %25
      .pure (.allocaAddr 0 136) [],  -- %26
      .pure (.const64 0xffffffffffffffe0#64) [],  -- %27
      .pure .add64 [1, 0],  -- %28
      .load .X64 false true 0,  -- %29
      .pure (.allocaAddr 0 136) [],  -- %30
      .pure (.const64 0xffffffffffffffd8#64) [],  -- %31
      .pure .add64 [1, 0],  -- %32
      .load .W32 false false 0,  -- %33
      .pure (.allocaAddr 0 136) [],  -- %34
      .pure (.const64 0xfffffffffffffff0#64) [],  -- %35
      .pure .add64 [1, 0],  -- %36
      .load .W32 false false 0,  -- %37
      .pure (.const32 0x0#32) [],  -- %38
      .pure .trunc64to32 [35],  -- %39
      .pure .or32 [1, 0],  -- %40
      .pure (.const64 0x0#64) [],  -- %41
      .pure .or64 [0, 37],  -- %42
      .pure .zext32to64 [9],  -- %43
      .pure .zext32to64 [21],  -- %44
      .pure .zext32to64 [19],  -- %45
      .pure .zext32to64 [8],  -- %46
      .pure .zext32to64 [6]  -- %47
    ],
    term := .jump 427 [42, 41, 40, 39, 38, 37, 4, 3, 36, 28, 35, 34, 2, 33, 1, 0, 32, 31, 18, 5, 30] }

theorem decompress_blk426_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_426 decompress_blk_426 = true := by
  decide +kernel

theorem decompress_blk426_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 426 decompress_blk_426 == some decompress_ir_426) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_427 : List (BitVec 8) :=
  [0xf7#8, 0x03#8, 0x05#8, 0x2a#8, 0xe5#8, 0x03#8, 0x04#8, 0xaa#8, 0xe4#8, 0x03#8, 0x06#8, 0xaa#8, 0xb3#8, 0x1b#8, 0x7c#8, 0xa9#8, 0xaf#8, 0x43#8, 0x5d#8, 0xb8#8, 0xf8#8, 0x03#8, 0x01#8, 0x2a#8, 0xa1#8, 0x83#8, 0x5e#8, 0xf8#8, 0x58#8, 0x01#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_427 : FnMachBlock :=
  { startOff := 10552,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 23#5) (.xzr) (.gpr 5#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 5#5) (.xzr) (.gpr 4#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 4#5) (.xzr) (.gpr 6#5) .LSL 0 },
      { inst := .ldp .W64 false (.gpr 19#5) (.gpr 6#5) (.Offset (.gpr 29#5) 0xffffffffffffffc0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 15#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffd4#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 24#5) (.xzr) (.gpr 1#5) .LSL 0 },
      { inst := .ldr .W64 .X64 false (.gpr 1#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffe8#64) }
    ],
    term := some { inst := .b 0x560#64 } }

-- Block 427 (%0=x5, %1=x4, %2=x6, %3=x1, %4=x22, %5=x30, %6=x20, %7=x11, %8=x18, %9=x2, %10=x3, %11=x21, %12=x28, %13=x17, %14=x7, %15=x16, %16=x27, %17=x26, %18=x14, %19=x25, %20=x0)
@[expose] def decompress_ir_427 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %21
      .pure .trunc64to32 [21],  -- %22
      .pure .or32 [1, 0],  -- %23
      .pure (.const64 0x0#64) [],  -- %24
      .pure .or64 [0, 23],  -- %25
      .pure (.const64 0x0#64) [],  -- %26
      .pure .or64 [0, 24],  -- %27
      .pure (.allocaAddr 0 136) [],  -- %28
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %29
      .pure .add64 [1, 0],  -- %30
      .loadPair64 0,  -- %31..%32
      .pure (.allocaAddr 0 136) [],  -- %33
      .pure (.const64 0xffffffffffffffd4#64) [],  -- %34
      .pure .add64 [1, 0],  -- %35
      .load .W32 false false 0,  -- %36
      .pure (.const32 0x0#32) [],  -- %37
      .pure .trunc64to32 [34],  -- %38
      .pure .or32 [1, 0],  -- %39
      .pure (.allocaAddr 0 136) [],  -- %40
      .pure (.const64 0xffffffffffffffe8#64) [],  -- %41
      .pure .add64 [1, 0],  -- %42
      .load .X64 false true 0,  -- %43
      .pure .zext32to64 [7],  -- %44
      .pure .zext32to64 [21],  -- %45
      .pure .zext32to64 [6]  -- %46
    ],
    term := .jump 475 [42, 14, 41, 40, 39, 2, 15, 38, 37, 36, 35, 34, 21, 33, 1, 32, 31, 30, 0, 29, 28, 19, 27, 3, 26] }

theorem decompress_blk427_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_427 decompress_blk_427 = true := by
  decide +kernel

theorem decompress_blk427_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 427 decompress_blk_427 == some decompress_ir_427) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_428 : List (BitVec 8) :=
  [0x08#8, 0x24#8, 0x40#8, 0xb9#8, 0x29#8, 0x04#8, 0x80#8, 0x52#8, 0x09#8, 0x08#8, 0x00#8, 0xb9#8, 0x1f#8, 0x15#8, 0x00#8, 0x71#8, 0x2b#8, 0x0d#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_428 : FnMachBlock :=
  { startOff := 10584,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x21#16 0 },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 0#5) 0x8#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 5#12 false }
    ],
    term := some { inst := .bCond .LT 0x1a4#64 } }

-- Block 428 (%0=x0, %1=x20, %2=x7, %3=x15, %4=x19, %5=x24, %6=x4, %7=x5, %8=x23, %9=x25, %10=x28, %11=x2, %12=x16, %13=x27, %14=x18, %15=x21, %16=x17, %17=x26, %18=x30, %19=x22, %20=x6, %21=x3, %22=x14, %23=x1)
@[expose] def decompress_ir_428 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x24#64) [],  -- %24
      .pure .add64 [24, 0],  -- %25
      .load .W32 false false 0,  -- %26
      .pure (.const32 0x21#32) [],  -- %27
      .pure (.const64 0x8#64) [],  -- %28
      .pure .add64 [28, 0],  -- %29
      .store .W32 0 2,  -- effect
      .pure (.const32 0x5#32) [],  -- %30
      .pure .sub32 [4, 0],  -- %31
      .pure .subFlags32 [5, 1],  -- %32
      .pure .zext32to64 [6],  -- %33
      .pure .zext32to64 [7]  -- %34
    ],
    term := .condBr (.flags .LT 2) 440 [34, 32, 1, 15, 14, 16, 33, 31, 30, 20, 23, 13, 19, 24, 27, 18, 26, 22, 21, 29, 17, 12, 28, 25, 11] 429 [34, 33, 0, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 13, 12, 11] }

theorem decompress_blk428_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_428 decompress_blk_428 = true := by
  decide +kernel

theorem decompress_blk428_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 428 decompress_blk_428 == some decompress_ir_428) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_429 : List (BitVec 8) :=
  [0x0b#8, 0x20#8, 0x40#8, 0xb9#8]

@[expose] def decompress_blk_429 : FnMachBlock :=
  { startOff := 10604,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.gpr 0#5) 0x20#64) }
    ],
    term := none }

-- Block 429 (%0=x0, %1=x20, %2=x8, %3=x7, %4=x15, %5=x19, %6=x24, %7=x4, %8=x5, %9=x23, %10=x25, %11=x28, %12=x2, %13=x16, %14=x27, %15=x18, %16=x21, %17=x17, %18=x26, %19=x30, %20=x22, %21=x3, %22=x14, %23=x1)
@[expose] def decompress_ir_429 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x20#64) [],  -- %24
      .pure .add64 [24, 0],  -- %25
      .load .W32 false false 0,  -- %26
      .pure .zext32to64 [0]  -- %27
    ],
    term := .jump 430 [26, 25, 0, 27, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk429_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_429 decompress_blk_429 = true := by
  decide +kernel

theorem decompress_blk429_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 429 decompress_blk_429 == some decompress_ir_429) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_430 : List (BitVec 8) :=
  [0xb4#8, 0x83#8, 0x1d#8, 0xb8#8, 0x08#8, 0x15#8, 0x00#8, 0x51#8, 0xe6#8, 0x03#8, 0x1f#8, 0x2a#8, 0x69#8, 0x25#8, 0xc8#8, 0x1a#8, 0x08#8, 0x24#8, 0x00#8, 0xb9#8, 0x29#8, 0x11#8, 0x00#8, 0x12#8, 0xa9#8, 0x03#8, 0x1f#8, 0xb8#8, 0xdf#8, 0x00#8, 0x07#8, 0x6b#8, 0x6a#8, 0x07#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_430 : FnMachBlock :=
  { startOff := 10608,
    insts := [
      { inst := .str .W32 (.gpr 20#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffd8#64) },
      { inst := .addSubImm .W32 .SUB (.gpr 8#5) (.gpr 8#5) 5#12 false },
      { inst := .logicalShift .W32 .ORR (.gpr 6#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .dataProc2 .W32 .LSRV (.gpr 9#5) (.gpr 11#5) (.gpr 8#5) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) },
      { inst := .logicalImm .W32 .AND (.gpr 9#5) (.gpr 9#5) 0x1f0000001f#64 },
      { inst := .str .W32 (.gpr 9#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff0#64) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 6#5) (.gpr 7#5) .LSL 0 }
    ],
    term := some { inst := .bCond .GE 0xec#64 } }

-- Block 430 (%0=x20, %1=x8, %2=x11, %3=x0, %4=x7, %5=x15, %6=x19, %7=x24, %8=x4, %9=x5, %10=x23, %11=x25, %12=x28, %13=x2, %14=x16, %15=x27, %16=x18, %17=x21, %18=x17, %19=x26, %20=x30, %21=x22, %22=x3, %23=x14, %24=x1)
@[expose] def decompress_ir_430 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 136) [],  -- %25
      .pure (.const64 0xffffffffffffffd8#64) [],  -- %26
      .pure .add64 [1, 0],  -- %27
      .pure .trunc64to32 [27],  -- %28
      .store .W32 1 0,  -- effect
      .pure .trunc64to32 [27],  -- %29
      .pure (.const32 0x5#32) [],  -- %30
      .pure .sub32 [1, 0],  -- %31
      .pure (.const32 0x0#32) [],  -- %32
      .pure (.const32 0x0#32) [],  -- %33
      .pure .or32 [1, 0],  -- %34
      .pure .trunc64to32 [32],  -- %35
      .pure .lsr32 [0, 4],  -- %36
      .pure (.const64 0x24#64) [],  -- %37
      .pure .add64 [34, 0],  -- %38
      .store .W32 0 7,  -- effect
      .pure (.const32 0x1f#32) [],  -- %39
      .pure .and32 [3, 0],  -- %40
      .pure (.allocaAddr 0 136) [],  -- %41
      .pure (.const64 0xfffffffffffffff0#64) [],  -- %42
      .pure .add64 [1, 0],  -- %43
      .store .W32 0 3,  -- effect
      .pure .trunc64to32 [39],  -- %44
      .pure .sub32 [10, 0],  -- %45
      .pure .subFlags32 [11, 1],  -- %46
      .pure .zext32to64 [12],  -- %47
      .pure .zext32to64 [13]  -- %48
    ],
    term := .condBr (.flags .GE 2) 437 [43, 45, 44, 30, 40, 29, 42, 31, 37, 28, 41, 33, 34, 38, 39, 36, 35, 32, 27, 1, 26, 25, 24] 431 [42, 0, 41, 43, 40, 39, 38, 37, 36, 44, 35, 34, 33, 32, 31, 30, 45, 27, 28, 26, 29] }

theorem decompress_blk430_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_430 decompress_blk_430 = true := by
  decide +kernel

theorem decompress_blk430_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 430 decompress_blk_430 == some decompress_ir_430) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_431 : List (BitVec 8) :=
  [0xab#8, 0x03#8, 0x5f#8, 0xb8#8, 0xb3#8, 0x1b#8, 0x3c#8, 0xa9#8, 0xe1#8, 0x03#8, 0x18#8, 0x2a#8, 0xaf#8, 0x43#8, 0x1d#8, 0xb8#8, 0xe6#8, 0x03#8, 0x04#8, 0xaa#8, 0xe4#8, 0x03#8, 0x05#8, 0xaa#8, 0xe5#8, 0x03#8, 0x17#8, 0x2a#8, 0xf7#8, 0x03#8, 0x19#8, 0xaa#8, 0xee#8, 0x03#8, 0x1c#8, 0x2a#8, 0xf4#8, 0x03#8, 0x07#8, 0x2a#8, 0xfc#8, 0x03#8, 0x02#8, 0xaa#8, 0xf3#8, 0x03#8, 0x10#8, 0x2a#8, 0xf9#8, 0x03#8, 0x1b#8, 0x2a#8, 0xef#8, 0x03#8, 0x12#8, 0x2a#8, 0xf8#8, 0x03#8, 0x15#8, 0x2a#8, 0xfb#8, 0x03#8, 0x11#8, 0x2a#8]

@[expose] def decompress_blk_431 : FnMachBlock :=
  { startOff := 10644,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff0#64) },
      { inst := .stp .W64 (.gpr 19#5) (.gpr 6#5) (.Offset (.gpr 29#5) 0xffffffffffffffc0#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 1#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .str .W32 (.gpr 15#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffd4#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 6#5) (.xzr) (.gpr 4#5) .LSL 0 },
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
      { inst := .logicalShift .W32 .ORR (.gpr 27#5) (.xzr) (.gpr 17#5) .LSL 0 }
    ],
    term := none }

-- Block 431 (%0=x19, %1=x6, %2=x24, %3=x15, %4=x4, %5=x5, %6=x23, %7=x25, %8=x28, %9=x7, %10=x2, %11=x16, %12=x27, %13=x18, %14=x21, %15=x17, %16=x0, %17=x22, %18=x30, %19=x3, %20=x26)
@[expose] def decompress_ir_431 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 136) [],  -- %21
      .pure (.const64 0xfffffffffffffff0#64) [],  -- %22
      .pure .add64 [1, 0],  -- %23
      .load .W32 false false 0,  -- %24
      .pure (.allocaAddr 0 136) [],  -- %25
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %26
      .pure .add64 [1, 0],  -- %27
      .storePair64 0 27 26,  -- effect
      .pure (.const32 0x0#32) [],  -- %28
      .pure .trunc64to32 [26],  -- %29
      .pure .or32 [1, 0],  -- %30
      .pure (.allocaAddr 0 136) [],  -- %31
      .pure (.const64 0xffffffffffffffd4#64) [],  -- %32
      .pure .add64 [1, 0],  -- %33
      .pure .trunc64to32 [30],  -- %34
      .store .W32 1 0,  -- effect
      .pure (.const64 0x0#64) [],  -- %35
      .pure .or64 [0, 31],  -- %36
      .pure (.const64 0x0#64) [],  -- %37
      .pure .or64 [0, 32],  -- %38
      .pure (.const32 0x0#32) [],  -- %39
      .pure .trunc64to32 [33],  -- %40
      .pure .or32 [1, 0],  -- %41
      .pure (.const64 0x0#64) [],  -- %42
      .pure .or64 [0, 35],  -- %43
      .pure (.const32 0x0#32) [],  -- %44
      .pure .trunc64to32 [36],  -- %45
      .pure .or32 [1, 0],  -- %46
      .pure (.const32 0x0#32) [],  -- %47
      .pure .trunc64to32 [38],  -- %48
      .pure .or32 [1, 0],  -- %49
      .pure (.const64 0x0#64) [],  -- %50
      .pure .or64 [0, 40],  -- %51
      .pure (.const32 0x0#32) [],  -- %52
      .pure .trunc64to32 [41],  -- %53
      .pure .or32 [1, 0],  -- %54
      .pure (.const32 0x0#32) [],  -- %55
      .pure .trunc64to32 [43],  -- %56
      .pure .or32 [1, 0],  -- %57
      .pure (.const32 0x0#32) [],  -- %58
      .pure .trunc64to32 [45],  -- %59
      .pure .or32 [1, 0],  -- %60
      .pure (.const32 0x0#32) [],  -- %61
      .pure .trunc64to32 [47],  -- %62
      .pure .or32 [1, 0],  -- %63
      .pure (.const32 0x0#32) [],  -- %64
      .pure .trunc64to32 [49],  -- %65
      .pure .or32 [1, 0],  -- %66
      .pure .zext32to64 [42],  -- %67
      .pure .zext32to64 [1],  -- %68
      .pure .zext32to64 [5],  -- %69
      .pure .zext32to64 [39],  -- %70
      .pure .zext32to64 [10],  -- %71
      .pure .zext32to64 [14],  -- %72
      .pure .zext32to64 [18],  -- %73
      .pure .zext32to64 [32],  -- %74
      .pure .zext32to64 [25],  -- %75
      .pure .zext32to64 [29]  -- %76
    ],
    term := .jump 432 [9, 60, 8, 7, 6, 5, 4, 3, 33, 2, 25, 1, 0, 38, 40, 59, 58, 57, 56] }

theorem decompress_blk431_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_431 decompress_blk_431 = true := by
  decide +kernel

theorem decompress_blk431_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 431 decompress_blk_431 == some decompress_ir_431) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_432 : List (BitVec 8) :=
  [0x68#8, 0x55#8, 0x00#8, 0x51#8, 0xab#8, 0x03#8, 0x1f#8, 0xb8#8, 0x1f#8, 0x51#8, 0x00#8, 0x31#8, 0x83#8, 0x0c#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_432 : FnMachBlock :=
  { startOff := 10708,
    insts := [
      { inst := .addSubImm .W32 .SUB (.gpr 8#5) (.gpr 11#5) 21#12 false },
      { inst := .str .W32 (.gpr 11#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff0#64) },
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 8#5) 20#12 false }
    ],
    term := some { inst := .bCond .CC 0x190#64 } }

-- Block 432 (%0=x11, %1=x0, %2=x27, %3=x24, %4=x1, %5=x15, %6=x25, %7=x19, %8=x23, %9=x5, %10=x28, %11=x20, %12=x14, %13=x4, %14=x6, %15=x22, %16=x30, %17=x3, %18=x26)
@[expose] def decompress_ir_432 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [18],  -- %19
      .pure (.const32 0x15#32) [],  -- %20
      .pure .sub32 [1, 0],  -- %21
      .pure (.allocaAddr 0 136) [],  -- %22
      .pure (.const64 0xfffffffffffffff0#64) [],  -- %23
      .pure .add64 [1, 0],  -- %24
      .pure .trunc64to32 [24],  -- %25
      .store .W32 1 0,  -- effect
      .pure (.const32 0x14#32) [],  -- %26
      .pure .add32 [5, 0],  -- %27
      .pure .addFlags32 [6, 1]  -- %28
    ],
    term := .condBr (.flags .CC 0) 445 [26, 25, 23, 22, 18, 17, 16, 21, 20, 19, 15, 14, 24, 13, 12, 11, 10] 433 [27, 25, 24, 26, 23, 22, 21, 20, 19, 17, 15, 14, 18, 16, 13, 12, 11, 10] }

theorem decompress_blk432_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_432 decompress_blk_432 = true := by
  decide +kernel

theorem decompress_blk432_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 432 decompress_blk_432 == some decompress_ir_432) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_433 : List (BitVec 8) :=
  [0x08#8, 0x24#8, 0x40#8, 0xb9#8, 0x49#8, 0x04#8, 0x80#8, 0x52#8, 0x09#8, 0x08#8, 0x00#8, 0xb9#8, 0x1f#8, 0x05#8, 0x00#8, 0x71#8, 0xab#8, 0x0c#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_433 : FnMachBlock :=
  { startOff := 10724,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x22#16 0 },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 0#5) 0x8#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 1#12 false }
    ],
    term := some { inst := .bCond .LT 0x194#64 } }

-- Block 433 (%0=x0, %1=x24, %2=x1, %3=x27, %4=x15, %5=x25, %6=x19, %7=x23, %8=x5, %9=x20, %10=x4, %11=x6, %12=x28, %13=x14, %14=x22, %15=x30, %16=x3, %17=x26)
@[expose] def decompress_ir_433 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x24#64) [],  -- %18
      .pure .add64 [18, 0],  -- %19
      .load .W32 false false 0,  -- %20
      .pure (.const32 0x22#32) [],  -- %21
      .pure (.const64 0x8#64) [],  -- %22
      .pure .add64 [22, 0],  -- %23
      .store .W32 0 2,  -- effect
      .pure (.const32 0x1#32) [],  -- %24
      .pure .sub32 [4, 0],  -- %25
      .pure .subFlags32 [5, 1],  -- %26
      .pure .zext32to64 [6],  -- %27
      .pure .zext32to64 [7]  -- %28
    ],
    term := .condBr (.flags .LT 2) 448 [28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 1, 14, 13, 12, 11] 434 [28, 27, 26, 25, 24, 23, 21, 0, 22, 16, 15, 19, 20, 18, 17, 11, 13, 14, 12] }

theorem decompress_blk433_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_433 decompress_blk_433 = true := by
  decide +kernel

theorem decompress_blk433_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 433 decompress_blk_433 == some decompress_ir_433) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_434 : List (BitVec 8) :=
  [0x0a#8, 0x20#8, 0x40#8, 0xb9#8, 0xf5#8, 0x03#8, 0x18#8, 0x2a#8, 0xf8#8, 0x03#8, 0x01#8, 0x2a#8, 0xa1#8, 0x83#8, 0x5e#8, 0xf8#8, 0xf1#8, 0x03#8, 0x1b#8, 0x2a#8, 0xf2#8, 0x03#8, 0x0f#8, 0x2a#8, 0xfb#8, 0x03#8, 0x19#8, 0x2a#8, 0xf9#8, 0x03#8, 0x17#8, 0xaa#8]

@[expose] def decompress_blk_434 : FnMachBlock :=
  { startOff := 10744,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 0#5) 0x20#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 21#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 24#5) (.xzr) (.gpr 1#5) .LSL 0 },
      { inst := .ldr .W64 .X64 false (.gpr 1#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffe8#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 17#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 18#5) (.xzr) (.gpr 15#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 27#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 25#5) (.xzr) (.gpr 23#5) .LSL 0 }
    ],
    term := none }

-- Block 434 (%0=x0, %1=x24, %2=x1, %3=x27, %4=x15, %5=x25, %6=x23, %7=x8, %8=x19, %9=x28, %10=x14, %11=x20, %12=x5, %13=x4, %14=x6, %15=x26, %16=x30, %17=x22, %18=x3)
@[expose] def decompress_ir_434 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x20#64) [],  -- %19
      .pure .add64 [19, 0],  -- %20
      .load .W32 false false 0,  -- %21
      .pure (.const32 0x0#32) [],  -- %22
      .pure .trunc64to32 [21],  -- %23
      .pure .or32 [1, 0],  -- %24
      .pure (.const32 0x0#32) [],  -- %25
      .pure .trunc64to32 [23],  -- %26
      .pure .or32 [1, 0],  -- %27
      .pure (.allocaAddr 0 136) [],  -- %28
      .pure (.const64 0xffffffffffffffe8#64) [],  -- %29
      .pure .add64 [1, 0],  -- %30
      .load .X64 false true 0,  -- %31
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
      .pure .zext32to64 [21],  -- %43
      .pure .zext32to64 [16],  -- %44
      .pure .zext32to64 [4],  -- %45
      .pure .zext32to64 [8],  -- %46
      .pure .zext32to64 [22],  -- %47
      .pure .zext32to64 [13]  -- %48
    ],
    term := .jump 435 [41, 5, 48, 4, 6, 3, 2, 1, 0, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 17] }

theorem decompress_blk434_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_434 decompress_blk_434 = true := by
  decide +kernel

theorem decompress_blk434_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 434 decompress_blk_434 == some decompress_ir_434) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_435 : List (BitVec 8) :=
  [0x08#8, 0x05#8, 0x00#8, 0x51#8, 0x49#8, 0x25#8, 0xc8#8, 0x1a#8, 0x08#8, 0x24#8, 0x00#8, 0xb9#8, 0xe9#8, 0xe2#8, 0x07#8, 0x37#8]

@[expose] def decompress_blk_435 : FnMachBlock :=
  { startOff := 10776,
    insts := [
      { inst := .addSubImm .W32 .SUB (.gpr 8#5) (.gpr 8#5) 1#12 false },
      { inst := .dataProc2 .W32 .LSRV (.gpr 9#5) (.gpr 10#5) (.gpr 8#5) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) }
    ],
    term := some { inst := .tbz .W32 true (.gpr 9#5) 0 0xfffffffffffffc5c#64 } }

-- Block 435 (%0=x8, %1=x10, %2=x0, %3=x24, %4=x25, %5=x27, %6=x18, %7=x21, %8=x17, %9=x19, %10=x28, %11=x14, %12=x20, %13=x5, %14=x4, %15=x6, %16=x26, %17=x30, %18=x22, %19=x3, %20=x1)
@[expose] def decompress_ir_435 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [20],  -- %21
      .pure (.const32 0x1#32) [],  -- %22
      .pure .sub32 [1, 0],  -- %23
      .pure .trunc64to32 [22],  -- %24
      .pure .lsr32 [0, 1],  -- %25
      .pure (.const64 0x24#64) [],  -- %26
      .pure .add64 [24, 0],  -- %27
      .store .W32 0 4,  -- effect
      .pure .zext32to64 [2],  -- %28
      .pure .zext32to64 [5]  -- %29
    ],
    term := .condBr (.bitOne64 1 0) 404 [26, 25, 24, 23, 22, 0, 21, 27, 19, 17, 18, 20, 16, 15, 14, 11, 12, 10, 13] 436 [20, 19, 18, 27, 17, 16, 15, 14, 26, 25, 24, 23, 22, 21, 13, 12, 11, 10, 9] }

theorem decompress_blk435_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_435 decompress_blk_435 = true := by
  decide +kernel

theorem decompress_blk435_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 435 decompress_blk_435 == some decompress_ir_435) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_436 : List (BitVec 8) :=
  [0xaf#8, 0xa7#8, 0x7a#8, 0x29#8, 0x48#8, 0x20#8, 0x80#8, 0x52#8, 0xaa#8, 0x83#8, 0x5c#8, 0xf8#8, 0xab#8, 0x03#8, 0x5f#8, 0xb8#8, 0xf0#8, 0x03#8, 0x13#8, 0x2a#8, 0xe2#8, 0x03#8, 0x1c#8, 0xaa#8, 0xfc#8, 0x03#8, 0x0e#8, 0x2a#8, 0x28#8, 0x01#8, 0x28#8, 0x9b#8, 0x09#8, 0x6e#8, 0x95#8, 0x52#8, 0xae#8, 0x03#8, 0x5e#8, 0xf8#8, 0xb3#8, 0x03#8, 0x5c#8, 0xf8#8, 0xe7#8, 0x03#8, 0x14#8, 0x2a#8, 0xf7#8, 0x03#8, 0x05#8, 0x2a#8, 0xe5#8, 0x03#8, 0x04#8, 0xaa#8, 0xe4#8, 0x03#8, 0x06#8, 0xaa#8, 0x08#8, 0xc1#8, 0x2a#8, 0x8b#8, 0x4a#8, 0x05#8, 0x00#8, 0x11#8, 0xe6#8, 0x03#8, 0x0a#8, 0xaa#8, 0x0b#8, 0x69#8, 0x29#8, 0x38#8, 0xdf#8, 0x00#8, 0x07#8, 0x6b#8, 0xeb#8, 0xf8#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_436 : FnMachBlock :=
  { startOff := 10792,
    insts := [
      { inst := .ldp .W32 false (.gpr 15#5) (.gpr 9#5) (.Offset (.gpr 29#5) 0xffffffffffffffd4#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x102#16 0 },
      { inst := .ldr .W64 .X64 false (.gpr 10#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffc8#64) },
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff0#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 16#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 28#5) (.xzr) (.gpr 14#5) .LSL 0 },
      { inst := .dataProc3 .W64 .SMADDL (.gpr 8#5) (.gpr 9#5) (.gpr 8#5) (.gpr 0#5) },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0xab70#16 0 },
      { inst := .ldr .W64 .X64 false (.gpr 14#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffe0#64) },
      { inst := .ldr .W64 .X64 false (.gpr 19#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffc0#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 7#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 23#5) (.xzr) (.gpr 5#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 5#5) (.xzr) (.gpr 4#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 4#5) (.xzr) (.gpr 6#5) .LSL 0 },
      { inst := .addSubExt .W64 .ADD (.gpr 8#5) (.gpr 8#5) (.gpr 10#5) .SXTW 0 },
      { inst := .addSubImm .W32 .ADD (.gpr 10#5) (.gpr 10#5) 1#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 6#5) (.xzr) (.gpr 10#5) .LSL 0 },
      { inst := .str .B8 (.gpr 11#5) (.RegOffset (.gpr 8#5) (.gpr 9#5) .UXTX 0) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 6#5) (.gpr 7#5) .LSL 0 }
    ],
    term := some { inst := .bCond .LT 0xffffffffffffff1c#64 } }

-- Block 436 (%0=x19, %1=x28, %2=x14, %3=x0, %4=x20, %5=x5, %6=x4, %7=x6, %8=x24, %9=x25, %10=x27, %11=x18, %12=x21, %13=x17, %14=x26, %15=x30, %16=x22, %17=x3, %18=x1)
@[expose] def decompress_ir_436 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 136) [],  -- %19
      .pure (.const64 0xffffffffffffffd4#64) [],  -- %20
      .pure .add64 [1, 0],  -- %21
      .load .X64 false true 0,  -- %22
      .pure .trunc64to32 [0],  -- %23
      .pure (.lsr64Imm 32) [1],  -- %24
      .pure .trunc64to32 [0],  -- %25
      .pure (.const32 0x102#32) [],  -- %26
      .pure (.allocaAddr 0 136) [],  -- %27
      .pure (.const64 0xffffffffffffffc8#64) [],  -- %28
      .pure .add64 [1, 0],  -- %29
      .load .X64 false true 0,  -- %30
      .pure (.allocaAddr 0 136) [],  -- %31
      .pure (.const64 0xfffffffffffffff0#64) [],  -- %32
      .pure .add64 [1, 0],  -- %33
      .load .W32 false false 0,  -- %34
      .pure (.const32 0x0#32) [],  -- %35
      .pure .trunc64to32 [35],  -- %36
      .pure .or32 [1, 0],  -- %37
      .pure (.const64 0x0#64) [],  -- %38
      .pure .or64 [0, 37],  -- %39
      .pure (.const32 0x0#32) [],  -- %40
      .pure .trunc64to32 [38],  -- %41
      .pure .or32 [1, 0],  -- %42
      .pure .smaddl [17, 16, 39],  -- %43
      .pure (.const32 0xab70#32) [],  -- %44
      .pure (.allocaAddr 0 136) [],  -- %45
      .pure (.const64 0xffffffffffffffe0#64) [],  -- %46
      .pure .add64 [1, 0],  -- %47
      .load .X64 false true 0,  -- %48
      .pure (.allocaAddr 0 136) [],  -- %49
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %50
      .pure .add64 [1, 0],  -- %51
      .load .X64 false true 0,  -- %52
      .pure (.const32 0x0#32) [],  -- %53
      .pure .trunc64to32 [49],  -- %54
      .pure .or32 [1, 0],  -- %55
      .pure (.const32 0x0#32) [],  -- %56
      .pure .trunc64to32 [51],  -- %57
      .pure .or32 [1, 0],  -- %58
      .pure (.const64 0x0#64) [],  -- %59
      .pure .or64 [0, 53],  -- %60
      .pure (.const64 0x0#64) [],  -- %61
      .pure .or64 [0, 54],  -- %62
      .pure .trunc64to32 [32],  -- %63
      .pure .sext32to64 [0],  -- %64
      .pure .add64 [21, 0],  -- %65
      .pure .trunc64to32 [35],  -- %66
      .pure (.const32 0x1#32) [],  -- %67
      .pure .add32 [1, 0],  -- %68
      .pure (.const64 0x0#64) [],  -- %69
      .pure .zext32to64 [1],  -- %70
      .pure .or64 [1, 0],  -- %71
      .pure .zext32to64 [27],  -- %72
      .pure .add64 [7, 0],  -- %73
      .store .B8 0 39,  -- effect
      .pure .trunc64to32 [2],  -- %74
      .pure .sub32 [0, 19],  -- %75
      .pure .subFlags32 [1, 20],  -- %76
      .pure .zext32to64 [53],  -- %77
      .pure .zext32to64 [19],  -- %78
      .pure .zext32to64 [36],  -- %79
      .pure .zext32to64 [24],  -- %80
      .pure .zext32to64 [43],  -- %81
      .pure .zext32to64 [58],  -- %82
      .pure .zext32to64 [27],  -- %83
      .pure .zext32to64 [46],  -- %84
      .pure .zext32to64 [26],  -- %85
      .pure .zext32to64 [43]  -- %86
    ],
    term := .condBr (.flags .LT 10) 431 [34, 15, 78, 9, 24, 26, 8, 77, 7, 6, 47, 5, 76, 75, 74, 73, 83, 70, 71, 69, 72] 437 [4, 83, 3, 73, 24, 72, 34, 74, 77, 71, 78, 76, 2, 1, 26, 0, 47, 75, 70, 15, 69, 38, 68] }

theorem decompress_blk436_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_436 decompress_blk_436 = true := by
  decide +kernel

theorem decompress_blk436_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 436 decompress_blk_436 == some decompress_ir_436) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_437 : List (BitVec 8) :=
  [0xb4#8, 0x83#8, 0x5d#8, 0xb8#8, 0x94#8, 0x06#8, 0x00#8, 0x11#8, 0x9f#8, 0x02#8, 0x0f#8, 0x6b#8, 0x8b#8, 0xf6#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_437 : FnMachBlock :=
  { startOff := 10876,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 20#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffd8#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 20#5) (.gpr 20#5) 1#12 false },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 20#5) (.gpr 15#5) .LSL 0 }
    ],
    term := some { inst := .bCond .LT 0xfffffffffffffed0#64 } }

-- Block 437 (%0=x15, %1=x0, %2=x7, %3=x17, %4=x4, %5=x26, %6=x19, %7=x21, %8=x25, %9=x30, %10=x24, %11=x27, %12=x16, %13=x23, %14=x5, %15=x28, %16=x2, %17=x18, %18=x22, %19=x6, %20=x3, %21=x14, %22=x1)
@[expose] def decompress_ir_437 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 136) [],  -- %23
      .pure (.const64 0xffffffffffffffd8#64) [],  -- %24
      .pure .add64 [1, 0],  -- %25
      .load .W32 false false 0,  -- %26
      .pure (.const32 0x1#32) [],  -- %27
      .pure .add32 [1, 0],  -- %28
      .pure .trunc64to32 [28],  -- %29
      .pure .sub32 [1, 0],  -- %30
      .pure .subFlags32 [2, 1],  -- %31
      .pure .zext32to64 [3]  -- %32
    ],
    term := .condBr (.flags .LT 1) 428 [31, 0, 30, 32, 26, 22, 28, 18, 19, 24, 17, 16, 20, 21, 15, 25, 29, 27, 23, 14, 13, 12, 11, 10] 438 [32, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 31, 19, 14] }

theorem decompress_blk437_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_437 decompress_blk_437 = true := by
  decide +kernel

theorem decompress_blk437_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 437 decompress_blk_437 == some decompress_ir_437) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_438 : List (BitVec 8) :=
  [0xff#8, 0x05#8, 0x00#8, 0x71#8, 0xe7#8, 0x4b#8, 0x00#8, 0xb9#8, 0xf1#8, 0x1f#8, 0x00#8, 0xb9#8, 0xe4#8, 0x23#8, 0x00#8, 0xf9#8, 0xba#8, 0x43#8, 0x1b#8, 0xb8#8, 0xb3#8, 0x03#8, 0x1c#8, 0xf8#8, 0xf5#8, 0x1b#8, 0x00#8, 0xb9#8, 0xaf#8, 0x43#8, 0x1d#8, 0xb8#8, 0xf9#8, 0x1f#8, 0x00#8, 0xf9#8, 0xfe#8, 0xe3#8, 0x09#8, 0x29#8, 0xcb#8, 0x11#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_438 : FnMachBlock :=
  { startOff := 10892,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 15#5) 1#12 false },
      { inst := .str .W32 (.gpr 7#5) (.Offset (.sp) 0x48#64) },
      { inst := .str .W32 (.gpr 17#5) (.Offset (.sp) 0x1c#64) },
      { inst := .str .X64 (.gpr 4#5) (.Offset (.sp) 0x40#64) },
      { inst := .str .W32 (.gpr 26#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffb4#64) },
      { inst := .str .X64 (.gpr 19#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffc0#64) },
      { inst := .str .W32 (.gpr 21#5) (.Offset (.sp) 0x18#64) },
      { inst := .str .W32 (.gpr 15#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffd4#64) },
      { inst := .str .X64 (.gpr 25#5) (.Offset (.sp) 0x38#64) },
      { inst := .stp .W32 (.gpr 30#5) (.gpr 24#5) (.Offset (.sp) 0x4c#64) }
    ],
    term := some { inst := .bCond .LT 0x238#64 } }

-- Block 438 (%0=x15, %1=x7, %2=x17, %3=x4, %4=x26, %5=x19, %6=x21, %7=x25, %8=x30, %9=x24, %10=x27, %11=x16, %12=x0, %13=x23, %14=x22)
@[expose] def decompress_ir_438 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [14],  -- %15
      .pure (.const32 0x1#32) [],  -- %16
      .pure .sub32 [1, 0],  -- %17
      .pure .subFlags32 [2, 1],  -- %18
      .pure (.allocaAddr 0 48) [],  -- %19
      .pure .trunc64to32 [18],  -- %20
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 4) [],  -- %21
      .pure .trunc64to32 [19],  -- %22
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 40) [],  -- %23
      .store .X64 0 20,  -- effect
      .pure (.allocaAddr 0 136) [],  -- %24
      .pure (.const64 0xffffffffffffffb4#64) [],  -- %25
      .pure .add64 [1, 0],  -- %26
      .pure .trunc64to32 [22],  -- %27
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 136) [],  -- %28
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %29
      .pure .add64 [1, 0],  -- %30
      .store .X64 0 25,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %31
      .pure .trunc64to32 [25],  -- %32
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 136) [],  -- %33
      .pure (.const64 0xffffffffffffffd4#64) [],  -- %34
      .pure .add64 [1, 0],  -- %35
      .pure .trunc64to32 [35],  -- %36
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 32) [],  -- %37
      .store .X64 0 30,  -- effect
      .pure .trunc64to32 [29],  -- %38
      .pure .zext32to64 [0],  -- %39
      .pure .trunc64to32 [30],  -- %40
      .pure .zext32to64 [0],  -- %41
      .pure (.shl64Imm 32) [0],  -- %42
      .pure .or64 [3, 0],  -- %43
      .pure (.allocaAddr 0 52) [],  -- %44
      .store .X64 0 1  -- effect
    ],
    term := .condBr (.flags .LT 26) 463 [34, 33, 32, 31, 30] 439 [32, 44, 34, 33, 31, 30] }

theorem decompress_blk438_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_438 decompress_blk_438 = true := by
  decide +kernel

theorem decompress_blk438_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 438 decompress_blk_438 == some decompress_ir_438) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_439 : List (BitVec 8) :=
  [0x08#8, 0x6e#8, 0x95#8, 0x52#8, 0x89#8, 0x2f#8, 0x96#8, 0x52#8, 0x8a#8, 0x35#8, 0x99#8, 0x52#8, 0x1a#8, 0x00#8, 0x08#8, 0x8b#8, 0x08#8, 0x00#8, 0x09#8, 0x8b#8, 0x89#8, 0x41#8, 0x9f#8, 0x52#8, 0xa8#8, 0x83#8, 0x1d#8, 0xf8#8, 0x08#8, 0x00#8, 0x0a#8, 0x8b#8, 0xf5#8, 0x03#8, 0x1f#8, 0xaa#8, 0xa8#8, 0x83#8, 0x1c#8, 0xf8#8, 0x88#8, 0x3b#8, 0x9c#8, 0x52#8, 0xf3#8, 0x03#8, 0x0f#8, 0x2a#8, 0x19#8, 0x00#8, 0x08#8, 0x8b#8, 0xe8#8, 0x4b#8, 0x40#8, 0xb9#8, 0xfb#8, 0xc3#8, 0x05#8, 0x29#8, 0x1b#8, 0x00#8, 0x09#8, 0x8b#8, 0xfc#8, 0x03#8, 0x1a#8, 0xaa#8, 0xf7#8, 0x37#8, 0x00#8, 0xb9#8, 0xe9#8, 0x03#8, 0x08#8, 0x2a#8, 0xa9#8, 0x83#8, 0x1b#8, 0xf8#8, 0x59#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_439 : FnMachBlock :=
  { startOff := 10936,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0xab70#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0xb17c#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 10#5) 0xc9ac#16 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 26#5) (.gpr 0#5) (.gpr 8#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 8#5) (.gpr 0#5) (.gpr 9#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0xfa0c#16 0 },
      { inst := .str .X64 (.gpr 8#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffd8#64) },
      { inst := .addSubShift .W64 .ADD (.gpr 8#5) (.gpr 0#5) (.gpr 10#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 21#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .str .X64 (.gpr 8#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffc8#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0xe1dc#16 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 19#5) (.xzr) (.gpr 15#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 25#5) (.gpr 0#5) (.gpr 8#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.sp) 0x48#64) },
      { inst := .stp .W32 (.gpr 27#5) (.gpr 16#5) (.Offset (.sp) 0x2c#64) },
      { inst := .addSubShift .W64 .ADD (.gpr 27#5) (.gpr 0#5) (.gpr 9#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 28#5) (.xzr) (.gpr 26#5) .LSL 0 },
      { inst := .str .W32 (.gpr 23#5) (.Offset (.sp) 0x34#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 9#5) (.xzr) (.gpr 8#5) .LSL 0 },
      { inst := .str .X64 (.gpr 9#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffb8#64) }
    ],
    term := some { inst := .b 0x164#64 } }

-- Block 439 (%0=x0, %1=x15, %2=x27, %3=x16, %4=x23, %5=x22)
@[expose] def decompress_ir_439 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0xab70#32) [],  -- %6
      .pure (.const32 0xb17c#32) [],  -- %7
      .pure (.const32 0xc9ac#32) [],  -- %8
      .pure .zext32to64 [2],  -- %9
      .pure .add64 [9, 0],  -- %10
      .pure .zext32to64 [3],  -- %11
      .pure .add64 [11, 0],  -- %12
      .pure (.const32 0xfa0c#32) [],  -- %13
      .pure (.allocaAddr 0 136) [],  -- %14
      .pure (.const64 0xffffffffffffffd8#64) [],  -- %15
      .pure .add64 [1, 0],  -- %16
      .store .X64 0 4,  -- effect
      .pure .zext32to64 [8],  -- %17
      .pure .add64 [17, 0],  -- %18
      .pure (.const64 0x0#64) [],  -- %19
      .pure (.const64 0x0#64) [],  -- %20
      .pure .or64 [1, 0],  -- %21
      .pure (.allocaAddr 0 136) [],  -- %22
      .pure (.const64 0xffffffffffffffc8#64) [],  -- %23
      .pure .add64 [1, 0],  -- %24
      .store .X64 0 6,  -- effect
      .pure (.const32 0xe1dc#32) [],  -- %25
      .pure (.const32 0x0#32) [],  -- %26
      .pure .trunc64to32 [25],  -- %27
      .pure .or32 [1, 0],  -- %28
      .pure .zext32to64 [3],  -- %29
      .pure .add64 [29, 0],  -- %30
      .pure (.allocaAddr 0 48) [],  -- %31
      .load .W32 false false 0,  -- %32
      .pure .trunc64to32 [30],  -- %33
      .pure .zext32to64 [0],  -- %34
      .pure .trunc64to32 [31],  -- %35
      .pure .zext32to64 [0],  -- %36
      .pure (.shl64Imm 32) [0],  -- %37
      .pure .or64 [3, 0],  -- %38
      .pure (.allocaAddr 0 20) [],  -- %39
      .store .X64 0 1,  -- effect
      .pure .zext32to64 [26],  -- %40
      .pure .add64 [40, 0],  -- %41
      .pure (.const64 0x0#64) [],  -- %42
      .pure .or64 [0, 32],  -- %43
      .pure (.allocaAddr 0 28) [],  -- %44
      .pure .trunc64to32 [40],  -- %45
      .store .W32 1 0,  -- effect
      .pure (.const32 0x0#32) [],  -- %46
      .pure .or32 [0, 14],  -- %47
      .pure (.allocaAddr 0 136) [],  -- %48
      .pure (.const64 0xffffffffffffffb8#64) [],  -- %49
      .pure .add64 [1, 0],  -- %50
      .pure .zext32to64 [3],  -- %51
      .store .X64 1 0,  -- effect
      .pure .zext32to64 [19],  -- %52
      .pure .zext32to64 [24]  -- %53
    ],
    term := .jump 456 [1, 53, 10, 32, 43, 23, 12, 0, 48] }

theorem decompress_blk439_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_439 decompress_blk_439 = true := by
  decide +kernel

theorem decompress_blk439_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 439 decompress_blk_439 == some decompress_ir_439) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_440 : List (BitVec 8) :=
  [0x09#8, 0x00#8, 0x40#8, 0xf9#8, 0x2a#8, 0x09#8, 0x40#8, 0xb9#8, 0x4a#8, 0x05#8, 0x00#8, 0x51#8, 0x05#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_440 : FnMachBlock :=
  { startOff := 11020,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 9#5) 0x8#64) },
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .b 0x14#64 } }

-- Block 440 (%0=x0, %1=x7, %2=x8, %3=x22, %4=x6, %5=x30, %6=x20, %7=x15, %8=x19, %9=x18, %10=x2, %11=x3, %12=x21, %13=x28, %14=x5, %15=x17, %16=x23, %17=x16, %18=x27, %19=x24, %20=x26, %21=x14, %22=x4, %23=x25, %24=x1)
@[expose] def decompress_ir_440 : BasicBlock :=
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
    term := .jump 442 [0, 30, 6, 31, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7] }

theorem decompress_blk440_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_440 decompress_blk_440 = true := by
  decide +kernel

theorem decompress_blk440_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 440 decompress_blk_440 == some decompress_ir_440) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_441 : List (BitVec 8) :=
  [0x0c#8, 0x21#8, 0x00#8, 0x51#8, 0x4a#8, 0x05#8, 0x00#8, 0x51#8, 0x9f#8, 0x11#8, 0x00#8, 0x31#8, 0x4c#8, 0xf2#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_441 : FnMachBlock :=
  { startOff := 11036,
    insts := [
      { inst := .addSubImm .W32 .SUB (.gpr 12#5) (.gpr 8#5) 8#12 false },
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 10#5) 1#12 false },
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 12#5) 4#12 false }
    ],
    term := some { inst := .bCond .GT 0xfffffffffffffe48#64 } }

-- Block 441 (%0=x8, %1=x10, %2=x20, %3=x11, %4=x0, %5=x7, %6=x15, %7=x19, %8=x24, %9=x4, %10=x5, %11=x23, %12=x25, %13=x28, %14=x2, %15=x16, %16=x27, %17=x18, %18=x21, %19=x17, %20=x9, %21=x26, %22=x30, %23=x22, %24=x6, %25=x3, %26=x14, %27=x1)
@[expose] def decompress_ir_441 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [27],  -- %28
      .pure (.const32 0x8#32) [],  -- %29
      .pure .sub32 [1, 0],  -- %30
      .pure .trunc64to32 [29],  -- %31
      .pure (.const32 0x1#32) [],  -- %32
      .pure .sub32 [1, 0],  -- %33
      .pure (.const32 0x4#32) [],  -- %34
      .pure .add32 [4, 0],  -- %35
      .pure .addFlags32 [5, 1],  -- %36
      .pure .zext32to64 [3]  -- %37
    ],
    term := .condBr (.flags .GT 1) 430 [35, 37, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 16, 15, 14, 12, 11, 10] 442 [0, 32, 17, 33, 37, 14, 13, 15, 35, 31, 30, 20, 23, 12, 19, 24, 27, 18, 26, 22, 21, 29, 16, 11, 28, 25, 10] }

theorem decompress_blk441_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_441 decompress_blk_441 = true := by
  decide +kernel

theorem decompress_blk441_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 441 decompress_blk_441 == some decompress_ir_441) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_442 : List (BitVec 8) :=
  [0x5f#8, 0x05#8, 0x00#8, 0x31#8, 0x00#8, 0x07#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_442 : FnMachBlock :=
  { startOff := 11052,
    insts := [
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0xe0#64 } }

-- Block 442 (%0=x10, %1=x7, %2=x9, %3=x0, %4=x8, %5=x22, %6=x6, %7=x30, %8=x20, %9=x15, %10=x19, %11=x18, %12=x2, %13=x3, %14=x21, %15=x28, %16=x5, %17=x17, %18=x23, %19=x16, %20=x27, %21=x24, %22=x26, %23=x14, %24=x4, %25=x25, %26=x1)
@[expose] def decompress_ir_442 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [26],  -- %27
      .pure (.const32 0x1#32) [],  -- %28
      .pure .add32 [1, 0],  -- %29
      .pure .addFlags32 [2, 1]  -- %30
    ],
    term := .condBr (.flags .EQ 0) 453 [29, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] 443 [28, 27, 26, 30, 22, 29, 21, 20, 9, 6, 14, 12, 5, 15, 18, 11, 10, 19, 16, 13, 8, 23, 25, 24, 17, 7, 4] }

theorem decompress_blk442_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_442 decompress_blk_442 = true := by
  decide +kernel

theorem decompress_blk442_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 442 decompress_blk_442 == some decompress_ir_442) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_443 : List (BitVec 8) :=
  [0x2c#8, 0x01#8, 0x40#8, 0xf9#8, 0x0b#8, 0x20#8, 0x40#8, 0xb9#8, 0x08#8, 0x21#8, 0x00#8, 0x11#8, 0x8d#8, 0x15#8, 0x40#8, 0x38#8, 0x2c#8, 0x01#8, 0x00#8, 0xf9#8, 0x2c#8, 0x0d#8, 0x40#8, 0xb9#8, 0xab#8, 0x21#8, 0x0b#8, 0x2a#8, 0x8c#8, 0x05#8, 0x00#8, 0x31#8, 0x0b#8, 0x20#8, 0x04#8, 0x29#8, 0x2a#8, 0x31#8, 0x01#8, 0x29#8, 0x03#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_443 : FnMachBlock :=
  { startOff := 11060,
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

-- Block 443 (%0=x9, %1=x0, %2=x8, %3=x10, %4=x20, %5=x7, %6=x15, %7=x19, %8=x24, %9=x4, %10=x5, %11=x23, %12=x25, %13=x28, %14=x2, %15=x16, %16=x27, %17=x18, %18=x21, %19=x17, %20=x26, %21=x30, %22=x22, %23=x6, %24=x3, %25=x14, %26=x1)
@[expose] def decompress_ir_443 : BasicBlock :=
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
    term := .condBr (.flags .CC 17) 441 [3, 58, 57, 2, 60, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 61, 41, 40, 39, 38, 37, 36, 35] 444 [61, 1, 58, 57, 0, 60, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35] }

theorem decompress_blk443_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_443 decompress_blk_443 = true := by
  decide +kernel

theorem decompress_blk443_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 443 decompress_blk_443 == some decompress_ir_443) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_444 : List (BitVec 8) :=
  [0x2c#8, 0x11#8, 0x40#8, 0xb9#8, 0x8c#8, 0x05#8, 0x00#8, 0x11#8, 0x2c#8, 0x11#8, 0x00#8, 0xb9#8, 0xec#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_444 : FnMachBlock :=
  { startOff := 11104,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 12#5) (.gpr 12#5) 1#12 false },
      { inst := .str .W32 (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) }
    ],
    term := some { inst := .b 0xffffffffffffffb0#64 } }

-- Block 444 (%0=x9, %1=x8, %2=x10, %3=x20, %4=x11, %5=x0, %6=x7, %7=x15, %8=x19, %9=x24, %10=x4, %11=x5, %12=x23, %13=x25, %14=x28, %15=x2, %16=x16, %17=x27, %18=x18, %19=x21, %20=x17, %21=x26, %22=x30, %23=x22, %24=x6, %25=x3, %26=x14, %27=x1)
@[expose] def decompress_ir_444 : BasicBlock :=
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
    term := .jump 441 [33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 34, 13, 12, 11, 10, 9, 8, 7] }

theorem decompress_blk444_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_444 decompress_blk_444 = true := by
  decide +kernel

theorem decompress_blk444_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 444 decompress_blk_444 == some decompress_ir_444) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_445 : List (BitVec 8) :=
  [0x60#8, 0x00#8, 0x80#8, 0x12#8]

@[expose] def decompress_blk_445 : FnMachBlock :=
  { startOff := 11120,
    insts := [
      { inst := .moveWide .W32 .MOVN (.gpr 0#5) 0x3#16 0 }
    ],
    term := none }

-- Block 445 (%0=x27, %1=x24, %2=x15, %3=x25, %4=x28, %5=x20, %6=x14, %7=x19, %8=x23, %9=x5, %10=x4, %11=x6, %12=x1, %13=x22, %14=x30, %15=x3, %16=x26)
@[expose] def decompress_ir_445 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0xfffffffc#32) [],  -- %17
      .pure .zext32to64 [0]  -- %18
    ],
    term := .jump 446 [18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 0] }

theorem decompress_blk445_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_445 decompress_blk_445 = true := by
  decide +kernel

theorem decompress_blk445_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 445 decompress_blk_445 == some decompress_ir_445) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_446 : List (BitVec 8) :=
  [0xf1#8, 0x03#8, 0x1b#8, 0x2a#8]

@[expose] def decompress_blk_446 : FnMachBlock :=
  { startOff := 11124,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 17#5) (.xzr) (.gpr 27#5) .LSL 0 }
    ],
    term := none }

-- Block 446 (%0=x27, %1=x24, %2=x15, %3=x25, %4=x28, %5=x20, %6=x14, %7=x19, %8=x23, %9=x5, %10=x4, %11=x6, %12=x1, %13=x22, %14=x30, %15=x3, %16=x26, %17=x0)
@[expose] def decompress_ir_446 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %18
      .pure .trunc64to32 [18],  -- %19
      .pure .or32 [1, 0],  -- %20
      .pure .zext32to64 [0]  -- %21
    ],
    term := .jump 447 [20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 0, 5, 4] }

theorem decompress_blk446_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_446 decompress_blk_446 = true := by
  decide +kernel

theorem decompress_blk446_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 446 decompress_blk_446 == some decompress_ir_446) = true := by
  decide +kernel

@[expose] def decompress_shard4_chunks : List (List (BitVec 8) × List (BitVec 8)) :=
  (List.append (List.append (List.append [([], decompress_blkBytes_366), ([], decompress_blkBytes_367), ([], decompress_blkBytes_368), ([], decompress_blkBytes_369), ([], decompress_blkBytes_370), ([], decompress_blkBytes_371), ([], decompress_blkBytes_372), ([], decompress_blkBytes_373), ([], decompress_blkBytes_374), ([], decompress_blkBytes_375)] [([], decompress_blkBytes_376), ([], decompress_blkBytes_377), ([], decompress_blkBytes_378), ([], decompress_blkBytes_379), ([], decompress_blkBytes_380), ([], decompress_blkBytes_381), ([], decompress_blkBytes_382), ([], decompress_blkBytes_383), ([], decompress_blkBytes_384), ([], decompress_blkBytes_385)]) (List.append [([], decompress_blkBytes_386), ([], decompress_blkBytes_387), ([], decompress_blkBytes_388), ([], decompress_blkBytes_389), ([], decompress_blkBytes_390), ([], decompress_blkBytes_391), ([], decompress_blkBytes_392), ([], decompress_blkBytes_393), ([], decompress_blkBytes_394), ([], decompress_blkBytes_395)] [([], decompress_blkBytes_396), ([], decompress_blkBytes_397), ([], decompress_blkBytes_398), ([], decompress_blkBytes_399), ([], decompress_blkBytes_400), ([], decompress_blkBytes_401), ([], decompress_blkBytes_402), ([], decompress_blkBytes_403), ([], decompress_blkBytes_404), ([], decompress_blkBytes_405)])) (List.append (List.append [([], decompress_blkBytes_406), ([], decompress_blkBytes_407), ([], decompress_blkBytes_408), ([], decompress_blkBytes_409), ([], decompress_blkBytes_410), ([], decompress_blkBytes_411), ([], decompress_blkBytes_412), ([], decompress_blkBytes_413), ([], decompress_blkBytes_414), ([], decompress_blkBytes_415)] [([], decompress_blkBytes_416), ([], decompress_blkBytes_417), ([], decompress_blkBytes_418), ([], decompress_blkBytes_419), ([], decompress_blkBytes_420), ([], decompress_blkBytes_421), ([], decompress_blkBytes_422), ([], decompress_blkBytes_423), ([], decompress_blkBytes_424), ([], decompress_blkBytes_425)]) (List.append [([], decompress_blkBytes_426), ([], decompress_blkBytes_427), ([], decompress_blkBytes_428), ([], decompress_blkBytes_429), ([], decompress_blkBytes_430), ([], decompress_blkBytes_431), ([], decompress_blkBytes_432), ([], decompress_blkBytes_433), ([], decompress_blkBytes_434), ([], decompress_blkBytes_435)] [([], decompress_blkBytes_436), ([], decompress_blkBytes_437), ([], decompress_blkBytes_438), ([], decompress_blkBytes_439), ([], decompress_blkBytes_440), ([], decompress_blkBytes_441), ([], decompress_blkBytes_442), ([], decompress_blkBytes_443), ([], decompress_blkBytes_444), ([], decompress_blkBytes_445), ([], decompress_blkBytes_446)])))

@[expose] def decompress_shard4_blks : List FnMachBlock :=
  (List.append (List.append (List.append [decompress_blk_366, decompress_blk_367, decompress_blk_368, decompress_blk_369, decompress_blk_370, decompress_blk_371, decompress_blk_372, decompress_blk_373, decompress_blk_374, decompress_blk_375] [decompress_blk_376, decompress_blk_377, decompress_blk_378, decompress_blk_379, decompress_blk_380, decompress_blk_381, decompress_blk_382, decompress_blk_383, decompress_blk_384, decompress_blk_385]) (List.append [decompress_blk_386, decompress_blk_387, decompress_blk_388, decompress_blk_389, decompress_blk_390, decompress_blk_391, decompress_blk_392, decompress_blk_393, decompress_blk_394, decompress_blk_395] [decompress_blk_396, decompress_blk_397, decompress_blk_398, decompress_blk_399, decompress_blk_400, decompress_blk_401, decompress_blk_402, decompress_blk_403, decompress_blk_404, decompress_blk_405])) (List.append (List.append [decompress_blk_406, decompress_blk_407, decompress_blk_408, decompress_blk_409, decompress_blk_410, decompress_blk_411, decompress_blk_412, decompress_blk_413, decompress_blk_414, decompress_blk_415] [decompress_blk_416, decompress_blk_417, decompress_blk_418, decompress_blk_419, decompress_blk_420, decompress_blk_421, decompress_blk_422, decompress_blk_423, decompress_blk_424, decompress_blk_425]) (List.append [decompress_blk_426, decompress_blk_427, decompress_blk_428, decompress_blk_429, decompress_blk_430, decompress_blk_431, decompress_blk_432, decompress_blk_433, decompress_blk_434, decompress_blk_435] [decompress_blk_436, decompress_blk_437, decompress_blk_438, decompress_blk_439, decompress_blk_440, decompress_blk_441, decompress_blk_442, decompress_blk_443, decompress_blk_444, decompress_blk_445, decompress_blk_446])))

@[expose] def decompress_shard4_irs : List BasicBlock :=
  (List.append (List.append (List.append [decompress_ir_366, decompress_ir_367, decompress_ir_368, decompress_ir_369, decompress_ir_370, decompress_ir_371, decompress_ir_372, decompress_ir_373, decompress_ir_374, decompress_ir_375] [decompress_ir_376, decompress_ir_377, decompress_ir_378, decompress_ir_379, decompress_ir_380, decompress_ir_381, decompress_ir_382, decompress_ir_383, decompress_ir_384, decompress_ir_385]) (List.append [decompress_ir_386, decompress_ir_387, decompress_ir_388, decompress_ir_389, decompress_ir_390, decompress_ir_391, decompress_ir_392, decompress_ir_393, decompress_ir_394, decompress_ir_395] [decompress_ir_396, decompress_ir_397, decompress_ir_398, decompress_ir_399, decompress_ir_400, decompress_ir_401, decompress_ir_402, decompress_ir_403, decompress_ir_404, decompress_ir_405])) (List.append (List.append [decompress_ir_406, decompress_ir_407, decompress_ir_408, decompress_ir_409, decompress_ir_410, decompress_ir_411, decompress_ir_412, decompress_ir_413, decompress_ir_414, decompress_ir_415] [decompress_ir_416, decompress_ir_417, decompress_ir_418, decompress_ir_419, decompress_ir_420, decompress_ir_421, decompress_ir_422, decompress_ir_423, decompress_ir_424, decompress_ir_425]) (List.append [decompress_ir_426, decompress_ir_427, decompress_ir_428, decompress_ir_429, decompress_ir_430, decompress_ir_431, decompress_ir_432, decompress_ir_433, decompress_ir_434, decompress_ir_435] [decompress_ir_436, decompress_ir_437, decompress_ir_438, decompress_ir_439, decompress_ir_440, decompress_ir_441, decompress_ir_442, decompress_ir_443, decompress_ir_444, decompress_ir_445, decompress_ir_446])))

theorem decompress_shard4_mach :
    ListForall2 (fun (p : List (BitVec 8) × List (BitVec 8)) (b : FnMachBlock) => checkFnMachBlockBytes bZ2_decompressAtom.relocs p.2 b = true)
      decompress_shard4_chunks decompress_shard4_blks :=
  (ListForall2.append (ListForall2.append (ListForall2.append (.cons decompress_blk366_mach (.cons decompress_blk367_mach (.cons decompress_blk368_mach (.cons decompress_blk369_mach (.cons decompress_blk370_mach (.cons decompress_blk371_mach (.cons decompress_blk372_mach (.cons decompress_blk373_mach (.cons decompress_blk374_mach (.cons decompress_blk375_mach .nil)))))))))) (.cons decompress_blk376_mach (.cons decompress_blk377_mach (.cons decompress_blk378_mach (.cons decompress_blk379_mach (.cons decompress_blk380_mach (.cons decompress_blk381_mach (.cons decompress_blk382_mach (.cons decompress_blk383_mach (.cons decompress_blk384_mach (.cons decompress_blk385_mach .nil))))))))))) (ListForall2.append (.cons decompress_blk386_mach (.cons decompress_blk387_mach (.cons decompress_blk388_mach (.cons decompress_blk389_mach (.cons decompress_blk390_mach (.cons decompress_blk391_mach (.cons decompress_blk392_mach (.cons decompress_blk393_mach (.cons decompress_blk394_mach (.cons decompress_blk395_mach .nil)))))))))) (.cons decompress_blk396_mach (.cons decompress_blk397_mach (.cons decompress_blk398_mach (.cons decompress_blk399_mach (.cons decompress_blk400_mach (.cons decompress_blk401_mach (.cons decompress_blk402_mach (.cons decompress_blk403_mach (.cons decompress_blk404_mach (.cons decompress_blk405_mach .nil)))))))))))) (ListForall2.append (ListForall2.append (.cons decompress_blk406_mach (.cons decompress_blk407_mach (.cons decompress_blk408_mach (.cons decompress_blk409_mach (.cons decompress_blk410_mach (.cons decompress_blk411_mach (.cons decompress_blk412_mach (.cons decompress_blk413_mach (.cons decompress_blk414_mach (.cons decompress_blk415_mach .nil)))))))))) (.cons decompress_blk416_mach (.cons decompress_blk417_mach (.cons decompress_blk418_mach (.cons decompress_blk419_mach (.cons decompress_blk420_mach (.cons decompress_blk421_mach (.cons decompress_blk422_mach (.cons decompress_blk423_mach (.cons decompress_blk424_mach (.cons decompress_blk425_mach .nil))))))))))) (ListForall2.append (.cons decompress_blk426_mach (.cons decompress_blk427_mach (.cons decompress_blk428_mach (.cons decompress_blk429_mach (.cons decompress_blk430_mach (.cons decompress_blk431_mach (.cons decompress_blk432_mach (.cons decompress_blk433_mach (.cons decompress_blk434_mach (.cons decompress_blk435_mach .nil)))))))))) (.cons decompress_blk436_mach (.cons decompress_blk437_mach (.cons decompress_blk438_mach (.cons decompress_blk439_mach (.cons decompress_blk440_mach (.cons decompress_blk441_mach (.cons decompress_blk442_mach (.cons decompress_blk443_mach (.cons decompress_blk444_mach (.cons decompress_blk445_mach (.cons decompress_blk446_mach .nil))))))))))))))

theorem decompress_shard4_lift :
    ListForall2 (fun (p : FnMachBlock × Nat) (ir : BasicBlock) => (liftFnBlockFast decompressBlockOffs decompressHints p.2 p.1 .sysv == some ir) = true)
      (decompress_shard4_blks.zipIdx 366) decompress_shard4_irs :=
  (ListForall2.append_zipIdx 406 (ListForall2.append_zipIdx 386 (ListForall2.append_zipIdx 376 (.cons decompress_blk366_lift (.cons decompress_blk367_lift (.cons decompress_blk368_lift (.cons decompress_blk369_lift (.cons decompress_blk370_lift (.cons decompress_blk371_lift (.cons decompress_blk372_lift (.cons decompress_blk373_lift (.cons decompress_blk374_lift (.cons decompress_blk375_lift .nil)))))))))) (.cons decompress_blk376_lift (.cons decompress_blk377_lift (.cons decompress_blk378_lift (.cons decompress_blk379_lift (.cons decompress_blk380_lift (.cons decompress_blk381_lift (.cons decompress_blk382_lift (.cons decompress_blk383_lift (.cons decompress_blk384_lift (.cons decompress_blk385_lift .nil))))))))))) (ListForall2.append_zipIdx 396 (.cons decompress_blk386_lift (.cons decompress_blk387_lift (.cons decompress_blk388_lift (.cons decompress_blk389_lift (.cons decompress_blk390_lift (.cons decompress_blk391_lift (.cons decompress_blk392_lift (.cons decompress_blk393_lift (.cons decompress_blk394_lift (.cons decompress_blk395_lift .nil)))))))))) (.cons decompress_blk396_lift (.cons decompress_blk397_lift (.cons decompress_blk398_lift (.cons decompress_blk399_lift (.cons decompress_blk400_lift (.cons decompress_blk401_lift (.cons decompress_blk402_lift (.cons decompress_blk403_lift (.cons decompress_blk404_lift (.cons decompress_blk405_lift .nil)))))))))))) (ListForall2.append_zipIdx 426 (ListForall2.append_zipIdx 416 (.cons decompress_blk406_lift (.cons decompress_blk407_lift (.cons decompress_blk408_lift (.cons decompress_blk409_lift (.cons decompress_blk410_lift (.cons decompress_blk411_lift (.cons decompress_blk412_lift (.cons decompress_blk413_lift (.cons decompress_blk414_lift (.cons decompress_blk415_lift .nil)))))))))) (.cons decompress_blk416_lift (.cons decompress_blk417_lift (.cons decompress_blk418_lift (.cons decompress_blk419_lift (.cons decompress_blk420_lift (.cons decompress_blk421_lift (.cons decompress_blk422_lift (.cons decompress_blk423_lift (.cons decompress_blk424_lift (.cons decompress_blk425_lift .nil))))))))))) (ListForall2.append_zipIdx 436 (.cons decompress_blk426_lift (.cons decompress_blk427_lift (.cons decompress_blk428_lift (.cons decompress_blk429_lift (.cons decompress_blk430_lift (.cons decompress_blk431_lift (.cons decompress_blk432_lift (.cons decompress_blk433_lift (.cons decompress_blk434_lift (.cons decompress_blk435_lift .nil)))))))))) (.cons decompress_blk436_lift (.cons decompress_blk437_lift (.cons decompress_blk438_lift (.cons decompress_blk439_lift (.cons decompress_blk440_lift (.cons decompress_blk441_lift (.cons decompress_blk442_lift (.cons decompress_blk443_lift (.cons decompress_blk444_lift (.cons decompress_blk445_lift (.cons decompress_blk446_lift .nil))))))))))))))

end Bzip2ProofLib.Decomp.BZ2_decompress
