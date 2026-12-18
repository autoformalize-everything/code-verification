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

@[expose] def decompress_blkBytes_515 : List (BitVec 8) :=
  [0x09#8, 0xc0#8, 0x2b#8, 0x8b#8, 0xca#8, 0xa3#8, 0x8c#8, 0x52#8, 0x3e#8, 0x69#8, 0x2a#8, 0x38#8]

@[expose] def decompress_blk_515 : FnMachBlock :=
  { startOff := 13344,
    insts := [
      { inst := .addSubExt .W64 .ADD (.gpr 9#5) (.gpr 0#5) (.gpr 11#5) .SXTW 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 10#5) 0x651e#16 0 },
      { inst := .str .B8 (.gpr 30#5) (.RegOffset (.gpr 9#5) (.gpr 10#5) .UXTX 0) }
    ],
    term := none }

-- Block 515 (%0=x0, %1=x11, %2=x30, %3=x1, %4=x23, %5=x7, %6=x27, %7=x6, %8=x15, %9=x12, %10=x5, %11=x14, %12=x24, %13=x8, %14=x17, %15=x26, %16=x25, %17=x21, %18=x22, %19=x2, %20=x3)
@[expose] def decompress_ir_515 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [19],  -- %21
      .pure .sext32to64 [0],  -- %22
      .pure .add64 [22, 0],  -- %23
      .pure (.const32 0x651e#32) [],  -- %24
      .pure .zext32to64 [0],  -- %25
      .pure .add64 [2, 0],  -- %26
      .pure .trunc64to32 [24],  -- %27
      .store .B8 1 0  -- effect
    ],
    term := .jump 516 [26, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 27, 25, 11, 10, 9, 8, 7] }

theorem decompress_blk515_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_515 decompress_blk_515 = true := by
  decide +kernel

theorem decompress_blk515_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 515 decompress_blk_515 == some decompress_ir_515) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_516 : List (BitVec 8) :=
  [0x69#8, 0x05#8, 0x00#8, 0x11#8, 0xea#8, 0x03#8, 0x01#8, 0xaa#8, 0xe4#8, 0x03#8, 0x17#8, 0xaa#8, 0xf3#8, 0x03#8, 0x09#8, 0xaa#8, 0xe9#8, 0x53#8, 0x40#8, 0xb9#8, 0xf7#8, 0x03#8, 0x07#8, 0x2a#8, 0xe7#8, 0x03#8, 0x1b#8, 0x2a#8, 0xfb#8, 0x2f#8, 0x40#8, 0xb9#8, 0xe1#8, 0x03#8, 0x06#8, 0xaa#8, 0xf2#8, 0x03#8, 0x0f#8, 0x2a#8, 0xf0#8, 0x03#8, 0x0c#8, 0x2a#8, 0xf4#8, 0x03#8, 0x05#8, 0x2a#8, 0xe5#8, 0x03#8, 0x0a#8, 0xaa#8, 0xfc#8, 0x03#8, 0x0e#8, 0x2a#8, 0xef#8, 0x03#8, 0x18#8, 0x2a#8, 0xf8#8, 0x03#8, 0x09#8, 0x2a#8, 0x6a#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_516 : FnMachBlock :=
  { startOff := 13356,
    insts := [
      { inst := .addSubImm .W32 .ADD (.gpr 9#5) (.gpr 11#5) 1#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 10#5) (.xzr) (.gpr 1#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 4#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 19#5) (.xzr) (.gpr 9#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.Offset (.sp) 0x50#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 23#5) (.xzr) (.gpr 7#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 7#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 27#5) (.Offset (.sp) 0x2c#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 6#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 18#5) (.xzr) (.gpr 15#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 16#5) (.xzr) (.gpr 12#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 20#5) (.xzr) (.gpr 5#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 5#5) (.xzr) (.gpr 10#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 28#5) (.xzr) (.gpr 14#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 15#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 24#5) (.xzr) (.gpr 9#5) .LSL 0 }
    ],
    term := some { inst := .b 0xfffffffffffffda8#64 } }

-- Block 516 (%0=x11, %1=x1, %2=x23, %3=x7, %4=x27, %5=x6, %6=x15, %7=x12, %8=x5, %9=x14, %10=x24, %11=x8, %12=x17, %13=x26, %14=x0, %15=x30, %16=x25, %17=x21, %18=x22, %19=x2, %20=x3)
@[expose] def decompress_ir_516 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [20],  -- %21
      .pure (.const32 0x1#32) [],  -- %22
      .pure .add32 [1, 0],  -- %23
      .pure (.const64 0x0#64) [],  -- %24
      .pure .or64 [0, 23],  -- %25
      .pure (.const64 0x0#64) [],  -- %26
      .pure .or64 [0, 24],  -- %27
      .pure (.const64 0x0#64) [],  -- %28
      .pure .zext32to64 [5],  -- %29
      .pure .or64 [1, 0],  -- %30
      .pure (.allocaAddr 0 56) [],  -- %31
      .load .W32 false false 0,  -- %32
      .pure (.const32 0x0#32) [],  -- %33
      .pure .trunc64to32 [30],  -- %34
      .pure .or32 [1, 0],  -- %35
      .pure (.const32 0x0#32) [],  -- %36
      .pure .trunc64to32 [32],  -- %37
      .pure .or32 [1, 0],  -- %38
      .pure (.allocaAddr 0 20) [],  -- %39
      .load .W32 false false 0,  -- %40
      .pure (.const64 0x0#64) [],  -- %41
      .pure .or64 [0, 36],  -- %42
      .pure (.const32 0x0#32) [],  -- %43
      .pure .trunc64to32 [37],  -- %44
      .pure .or32 [1, 0],  -- %45
      .pure (.const32 0x0#32) [],  -- %46
      .pure .trunc64to32 [39],  -- %47
      .pure .or32 [1, 0],  -- %48
      .pure (.const32 0x0#32) [],  -- %49
      .pure .trunc64to32 [41],  -- %50
      .pure .or32 [1, 0],  -- %51
      .pure (.const64 0x0#64) [],  -- %52
      .pure .or64 [0, 27],  -- %53
      .pure (.const32 0x0#32) [],  -- %54
      .pure .trunc64to32 [45],  -- %55
      .pure .or32 [1, 0],  -- %56
      .pure (.const32 0x0#32) [],  -- %57
      .pure .trunc64to32 [47],  -- %58
      .pure .or32 [1, 0],  -- %59
      .pure (.const32 0x0#32) [],  -- %60
      .pure .or32 [0, 28],  -- %61
      .pure .zext32to64 [13],  -- %62
      .pure .zext32to64 [1],  -- %63
      .pure .zext32to64 [4],  -- %64
      .pure .zext32to64 [8],  -- %65
      .pure .zext32to64 [25],  -- %66
      .pure .zext32to64 [28],  -- %67
      .pure .zext32to64 [32],  -- %68
      .pure .zext32to64 [23],  -- %69
      .pure .zext32to64 [18]  -- %70
    ],
    term := .jump 499 [8, 40, 7, 6, 5, 4, 3, 2, 43, 1, 28, 17, 59, 58, 0, 57, 56, 55, 54, 53, 52, 51, 50] }

theorem decompress_blk516_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_516 decompress_blk_516 = true := by
  decide +kernel

theorem decompress_blk516_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 516 decompress_blk_516 == some decompress_ir_516) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_517 : List (BitVec 8) :=
  [0x49#8, 0xca#8, 0x88#8, 0x52#8, 0xf1#8, 0x1f#8, 0x00#8, 0xb9#8, 0x1f#8, 0x01#8, 0x09#8, 0x6b#8, 0x0d#8, 0xb1#8, 0x89#8, 0x1a#8, 0x1f#8, 0x07#8, 0x00#8, 0x71#8, 0x2b#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_517 : FnMachBlock :=
  { startOff := 13424,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x4652#16 0 },
      { inst := .str .W32 (.gpr 17#5) (.Offset (.sp) 0x1c#64) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 8#5) (.gpr 9#5) .LSL 0 },
      { inst := .condSelect .W32 .CSEL (.gpr 13#5) (.gpr 8#5) (.gpr 9#5) .LT },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 24#5) 1#12 false }
    ],
    term := some { inst := .bCond .LT 0x24#64 } }

-- Block 517 (%0=x17, %1=x8, %2=x24, %3=x6, %4=x15, %5=x23, %6=x14, %7=x27, %8=x1, %9=x7, %10=x12, %11=x30, %12=x25, %13=x0, %14=x26, %15=x21, %16=x2, %17=x22, %18=x3)
@[expose] def decompress_ir_517 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x4652#32) [],  -- %19
      .pure (.allocaAddr 0 4) [],  -- %20
      .pure .trunc64to32 [20],  -- %21
      .store .W32 1 0,  -- effect
      .pure .trunc64to32 [20],  -- %22
      .pure .sub32 [0, 3],  -- %23
      .pure .subFlags32 [1, 4],  -- %24
      .pure .trunc64to32 [23],  -- %25
      .pure (.csel32 .LT) [0, 6, 1],  -- %26
      .pure .trunc64to32 [24],  -- %27
      .pure (.const32 0x1#32) [],  -- %28
      .pure .sub32 [1, 0],  -- %29
      .pure .subFlags32 [2, 1],  -- %30
      .pure .zext32to64 [4],  -- %31
      .pure .zext32to64 [5]  -- %32
    ],
    term := .condBr (.flags .LT 2) 520 [31, 29, 28, 27, 26, 25, 24, 23, 22, 1, 30, 21, 20, 19, 18, 17, 16, 15, 14] 518 [30, 31, 29, 28, 27, 26, 25, 24, 23, 22, 0, 21, 20, 19, 18, 17, 16, 15, 14] }

theorem decompress_blk517_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_517 decompress_blk_517 = true := by
  decide +kernel

theorem decompress_blk517_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 517 decompress_blk_517 == some decompress_ir_517) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_518 : List (BitVec 8) :=
  [0xf0#8, 0x03#8, 0x18#8, 0x2a#8, 0xe9#8, 0x03#8, 0x1f#8, 0x2a#8, 0xaa#8, 0x23#8, 0x00#8, 0xd1#8]

@[expose] def decompress_blk_518 : FnMachBlock :=
  { startOff := 13448,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 16#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 9#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .addSubImm .W64 .SUB (.gpr 10#5) (.gpr 29#5) 8#12 false }
    ],
    term := none }

-- Block 518 (%0=x24, %1=x8, %2=x6, %3=x15, %4=x23, %5=x14, %6=x27, %7=x1, %8=x7, %9=x12, %10=x13, %11=x30, %12=x25, %13=x0, %14=x26, %15=x21, %16=x2, %17=x22, %18=x3)
@[expose] def decompress_ir_518 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %19
      .pure .trunc64to32 [19],  -- %20
      .pure .or32 [1, 0],  -- %21
      .pure (.const32 0x0#32) [],  -- %22
      .pure (.const32 0x0#32) [],  -- %23
      .pure .or32 [1, 0],  -- %24
      .pure .zext32to64 [0],  -- %25
      .pure .zext32to64 [4]  -- %26
    ],
    term := .jump 519 [1, 0, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 26, 15, 14, 13, 12, 11, 10, 9, 8] }

theorem decompress_blk518_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_518 decompress_blk_518 = true := by
  decide +kernel

theorem decompress_blk518_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 518 decompress_blk_518 == some decompress_ir_518) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_519 : List (BitVec 8) :=
  [0x2b#8, 0x1d#8, 0x40#8, 0x92#8, 0x49#8, 0x69#8, 0x2b#8, 0x38#8, 0x29#8, 0x05#8, 0x00#8, 0x11#8, 0x1f#8, 0x02#8, 0x29#8, 0x6b#8, 0x88#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_519 : FnMachBlock :=
  { startOff := 13460,
    insts := [
      { inst := .logicalImm .W64 .AND (.gpr 11#5) (.gpr 9#5) 0xff#64 },
      { inst := .str .B8 (.gpr 9#5) (.RegOffset (.gpr 10#5) (.gpr 11#5) .UXTX 0) },
      { inst := .addSubImm .W32 .ADD (.gpr 9#5) (.gpr 9#5) 1#12 false },
      { inst := .addSubExt .W32 .SUBS (.xzr) (.gpr 16#5) (.gpr 9#5) .UXTB 0 }
    ],
    term := some { inst := .bCond .HI 0xfffffffffffffff0#64 } }

-- Block 519 (%0=x9, %1=x16, %2=x8, %3=x6, %4=x15, %5=x23, %6=x14, %7=x27, %8=x1, %9=x7, %10=x12, %11=x13, %12=x24, %13=x30, %14=x25, %15=x0, %16=x26, %17=x21, %18=x2, %19=x22, %20=x3)
@[expose] def decompress_ir_519 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0xff#64) [],  -- %21
      .pure .and64 [21, 0],  -- %22
      .pure (.allocaAddr 0 128) [],  -- %23
      .pure .add64 [0, 1],  -- %24
      .pure .trunc64to32 [24],  -- %25
      .store .B8 1 0,  -- effect
      .pure .trunc64to32 [25],  -- %26
      .pure (.const32 0x1#32) [],  -- %27
      .pure .add32 [1, 0],  -- %28
      .pure .trunc64to32 [27],  -- %29
      .pure .zext8to32 [1],  -- %30
      .pure .sub32 [1, 0],  -- %31
      .pure .subFlags32 [2, 1],  -- %32
      .pure .zext32to64 [4]  -- %33
    ],
    term := .condBr (.flags .HI 1) 519 [0, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13] 520 [31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13] }

theorem decompress_blk519_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_519 decompress_blk_519 = true := by
  decide +kernel

theorem decompress_blk519_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 519 decompress_blk_519 == some decompress_ir_519) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_520 : List (BitVec 8) :=
  [0x1f#8, 0x05#8, 0x00#8, 0x71#8, 0xf4#8, 0x03#8, 0x06#8, 0xaa#8, 0xf2#8, 0x03#8, 0x0f#8, 0x2a#8, 0xe4#8, 0x03#8, 0x17#8, 0xaa#8, 0xfc#8, 0x03#8, 0x0e#8, 0x2a#8, 0xbb#8, 0x43#8, 0x1b#8, 0xb8#8, 0x4b#8, 0x06#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_520 : FnMachBlock :=
  { startOff := 13480,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 1#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 20#5) (.xzr) (.gpr 6#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 18#5) (.xzr) (.gpr 15#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 4#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 28#5) (.xzr) (.gpr 14#5) .LSL 0 },
      { inst := .str .W32 (.gpr 27#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffb4#64) }
    ],
    term := some { inst := .bCond .LT 0xc8#64 } }

-- Block 520 (%0=x8, %1=x6, %2=x15, %3=x23, %4=x14, %5=x27, %6=x1, %7=x7, %8=x12, %9=x13, %10=x24, %11=x30, %12=x25, %13=x0, %14=x26, %15=x21, %16=x2, %17=x22, %18=x3)
@[expose] def decompress_ir_520 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [18],  -- %19
      .pure (.const32 0x1#32) [],  -- %20
      .pure .sub32 [1, 0],  -- %21
      .pure .subFlags32 [2, 1],  -- %22
      .pure (.const64 0x0#64) [],  -- %23
      .pure .or64 [0, 22],  -- %24
      .pure (.const32 0x0#32) [],  -- %25
      .pure .trunc64to32 [23],  -- %26
      .pure .or32 [1, 0],  -- %27
      .pure (.const64 0x0#64) [],  -- %28
      .pure .or64 [0, 25],  -- %29
      .pure (.const32 0x0#32) [],  -- %30
      .pure .trunc64to32 [26],  -- %31
      .pure .or32 [1, 0],  -- %32
      .pure (.allocaAddr 0 136) [],  -- %33
      .pure (.const64 0xffffffffffffffb4#64) [],  -- %34
      .pure .add64 [1, 0],  -- %35
      .pure .trunc64to32 [30],  -- %36
      .store .W32 1 0,  -- effect
      .pure .zext32to64 [4],  -- %37
      .pure .zext32to64 [10],  -- %38
      .pure .zext32to64 [11],  -- %39
      .pure .zext32to64 [7]  -- %40
    ],
    term := .condBr (.flags .LT 18) 528 [34, 33, 32, 31, 16, 30, 26, 27, 11, 25, 28, 29, 3, 24, 2, 23, 22] 521 [1, 29, 28, 32, 30, 27, 34, 33, 31, 16, 0, 26, 11, 25, 24, 23, 22] }

theorem decompress_blk520_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_520 decompress_blk_520 = true := by
  decide +kernel

theorem decompress_blk520_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 520 decompress_blk_520 == some decompress_ir_520) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_521 : List (BitVec 8) :=
  [0xf2#8, 0x7b#8, 0x09#8, 0x29#8, 0xfe#8, 0x03#8, 0x19#8, 0xaa#8, 0xf9#8, 0x53#8, 0x40#8, 0xb9#8, 0xc9#8, 0xa3#8, 0x8c#8, 0x52#8, 0x8a#8, 0xd9#8, 0x83#8, 0x52#8, 0xfb#8, 0x2f#8, 0x40#8, 0xb9#8, 0xec#8, 0x33#8, 0x00#8, 0xb9#8, 0xe6#8, 0x03#8, 0x18#8, 0x2a#8, 0xe8#8, 0x03#8, 0x1f#8, 0xaa#8, 0x09#8, 0x00#8, 0x09#8, 0x8b#8, 0x0a#8, 0x00#8, 0x0a#8, 0x8b#8, 0xab#8, 0x23#8, 0x00#8, 0xd1#8, 0x0c#8, 0x00#8, 0x80#8, 0x12#8, 0xe5#8, 0x03#8, 0x01#8, 0xaa#8, 0xf7#8, 0x03#8, 0x07#8, 0x2a#8, 0xf3#8, 0x03#8, 0x0d#8, 0xaa#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8, 0xfc#8, 0x2b#8, 0x00#8, 0xb9#8, 0x07#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_521 : FnMachBlock :=
  { startOff := 13508,
    insts := [
      { inst := .stp .W32 (.gpr 18#5) (.gpr 30#5) (.Offset (.sp) 0x48#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 30#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 25#5) (.Offset (.sp) 0x50#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x651e#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 10#5) 0x1ecc#16 0 },
      { inst := .ldr .W32 .W32 false (.gpr 27#5) (.Offset (.sp) 0x2c#64) },
      { inst := .str .W32 (.gpr 12#5) (.Offset (.sp) 0x30#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 6#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 8#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 9#5) (.gpr 0#5) (.gpr 9#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 10#5) (.gpr 0#5) (.gpr 10#5) .LSL 0 },
      { inst := .addSubImm .W64 .SUB (.gpr 11#5) (.gpr 29#5) 8#12 false },
      { inst := .moveWide .W32 .MOVN (.gpr 12#5) 0x0#16 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 5#5) (.xzr) (.gpr 1#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 23#5) (.xzr) (.gpr 7#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 19#5) (.xzr) (.gpr 13#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .str .W32 (.gpr 28#5) (.Offset (.sp) 0x28#64) }
    ],
    term := some { inst := .b 0x1c#64 } }

-- Block 521 (%0=x18, %1=x30, %2=x25, %3=x12, %4=x24, %5=x0, %6=x1, %7=x7, %8=x13, %9=x20, %10=x28, %11=x26, %12=x4, %13=x21, %14=x2, %15=x22, %16=x3)
@[expose] def decompress_ir_521 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [16],  -- %17
      .pure .zext32to64 [0],  -- %18
      .pure .trunc64to32 [17],  -- %19
      .pure .zext32to64 [0],  -- %20
      .pure (.shl64Imm 32) [0],  -- %21
      .pure .or64 [3, 0],  -- %22
      .pure (.allocaAddr 0 48) [],  -- %23
      .store .X64 0 1,  -- effect
      .pure (.const64 0x0#64) [],  -- %24
      .pure .or64 [0, 22],  -- %25
      .pure (.allocaAddr 0 56) [],  -- %26
      .load .W32 false false 0,  -- %27
      .pure (.const32 0x651e#32) [],  -- %28
      .pure (.const32 0x1ecc#32) [],  -- %29
      .pure (.allocaAddr 0 20) [],  -- %30
      .load .W32 false false 0,  -- %31
      .pure (.allocaAddr 0 24) [],  -- %32
      .pure .trunc64to32 [29],  -- %33
      .store .W32 1 0,  -- effect
      .pure (.const32 0x0#32) [],  -- %34
      .pure .trunc64to32 [30],  -- %35
      .pure .or32 [1, 0],  -- %36
      .pure (.const64 0x0#64) [],  -- %37
      .pure (.const64 0x0#64) [],  -- %38
      .pure .or64 [1, 0],  -- %39
      .pure .zext32to64 [11],  -- %40
      .pure .add64 [35, 0],  -- %41
      .pure .zext32to64 [12],  -- %42
      .pure .add64 [37, 0],  -- %43
      .pure (.const32 0xffffffff#32) [],  -- %44
      .pure (.const64 0x0#64) [],  -- %45
      .pure .or64 [0, 39],  -- %46
      .pure (.const32 0x0#32) [],  -- %47
      .pure .trunc64to32 [40],  -- %48
      .pure .or32 [1, 0],  -- %49
      .pure (.const64 0x0#64) [],  -- %50
      .pure .or64 [0, 42],  -- %51
      .pure (.const64 0x0#64) [],  -- %52
      .pure .or64 [0, 43],  -- %53
      .pure (.allocaAddr 0 16) [],  -- %54
      .pure .trunc64to32 [44],  -- %55
      .store .W32 1 0,  -- effect
      .pure .zext32to64 [11],  -- %56
      .pure .zext32to64 [29],  -- %57
      .pure .zext32to64 [21],  -- %58
      .pure .zext32to64 [27],  -- %59
      .pure .zext32to64 [10]  -- %60
    ],
    term := .jump 523 [19, 21, 9, 17, 4, 3, 35, 2, 49, 55, 48, 47, 1, 0, 14, 46, 45, 44, 7] }

theorem decompress_blk521_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_521 decompress_blk_521 = true := by
  decide +kernel

theorem decompress_blk521_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 521 decompress_blk_521 == some decompress_ir_521) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_522 : List (BitVec 8) :=
  [0x4d#8, 0x69#8, 0x28#8, 0x38#8, 0x08#8, 0x05#8, 0x00#8, 0x91#8, 0xf3#8, 0x03#8, 0x14#8, 0xaa#8, 0x1f#8, 0x01#8, 0x14#8, 0xeb#8, 0xad#8, 0x83#8, 0x1f#8, 0x38#8, 0xe0#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_522 : FnMachBlock :=
  { startOff := 13584,
    insts := [
      { inst := .str .B8 (.gpr 13#5) (.RegOffset (.gpr 10#5) (.gpr 8#5) .UXTX 0) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.gpr 8#5) 1#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 19#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 8#5) (.gpr 20#5) .LSL 0 },
      { inst := .str .B8 (.gpr 13#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff8#64) }
    ],
    term := some { inst := .bCond .EQ 0x3c#64 } }

-- Block 522 (%0=x10, %1=x8, %2=x13, %3=x20, %4=x25, %5=x30, %6=x6, %7=x9, %8=x26, %9=x12, %10=x0, %11=x4, %12=x21, %13=x27, %14=x23, %15=x5, %16=x2, %17=x22, %18=x3, %19=x1)
@[expose] def decompress_ir_522 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .add64 [19, 18],  -- %20
      .pure .trunc64to32 [18],  -- %21
      .store .B8 1 0,  -- effect
      .pure (.const64 0x1#64) [],  -- %22
      .pure .add64 [21, 0],  -- %23
      .pure (.const64 0x0#64) [],  -- %24
      .pure .or64 [0, 21],  -- %25
      .pure .sub64 [2, 22],  -- %26
      .pure .subFlags64 [3, 23],  -- %27
      .pure (.allocaAddr 0 136) [],  -- %28
      .pure (.const64 0xfffffffffffffff8#64) [],  -- %29
      .pure .add64 [1, 0],  -- %30
      .pure .trunc64to32 [28],  -- %31
      .store .B8 1 0  -- effect
    ],
    term := .condBr (.flags .EQ 4) 527 [27, 26, 6, 25, 23, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12] 523 [24, 8, 6, 31, 22, 27, 26, 25, 23, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12] }

theorem decompress_blk522_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_522 decompress_blk_522 = true := by
  decide +kernel

theorem decompress_blk522_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 522 decompress_blk_522 == some decompress_ir_522) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_523 : List (BitVec 8) :=
  [0x30#8, 0x69#8, 0x68#8, 0x38#8, 0xf4#8, 0x03#8, 0x13#8, 0xaa#8, 0x6d#8, 0x69#8, 0x70#8, 0x38#8, 0xf0#8, 0xfe#8, 0xff#8, 0xb4#8]

@[expose] def decompress_blk_523 : FnMachBlock :=
  { startOff := 13608,
    insts := [
      { inst := .ldr .W32 .B8 false (.gpr 16#5) (.RegOffset (.gpr 9#5) (.gpr 8#5) .UXTX 0) },
      { inst := .logicalShift .W64 .ORR (.gpr 20#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 13#5) (.RegOffset (.gpr 11#5) (.gpr 16#5) .UXTX 0) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 16#5) 0xffffffffffffffdc#64 } }

-- Block 523 (%0=x9, %1=x8, %2=x19, %3=x10, %4=x12, %5=x25, %6=x30, %7=x6, %8=x26, %9=x0, %10=x4, %11=x21, %12=x27, %13=x23, %14=x5, %15=x2, %16=x22, %17=x3, %18=x1)
@[expose] def decompress_ir_523 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .add64 [18, 17],  -- %19
      .load .B8 false false 0,  -- %20
      .pure (.const64 0x0#64) [],  -- %21
      .pure .or64 [0, 19],  -- %22
      .pure (.allocaAddr 0 128) [],  -- %23
      .pure .zext32to64 [3],  -- %24
      .pure .add64 [1, 0],  -- %25
      .load .B8 false false 0,  -- %26
      .pure .zext32to64 [6],  -- %27
      .pure .zext32to64 [1],  -- %28
      .pure .zext32to64 [8],  -- %29
      .pure .zext32to64 [3]  -- %30
    ],
    term := .condBr (.eqZero64 3) 522 [27, 29, 2, 8, 25, 24, 23, 30, 22, 26, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12] 524 [1, 26, 27, 29, 0, 8, 25, 24, 23, 30, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12] }

theorem decompress_blk523_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_523 decompress_blk_523 = true := by
  decide +kernel

theorem decompress_blk523_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 523 decompress_blk_523 == some decompress_ir_523) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_524 : List (BitVec 8) :=
  [0x0e#8, 0x02#8, 0x0c#8, 0x8b#8, 0x6f#8, 0x01#8, 0x10#8, 0x8b#8, 0x10#8, 0x06#8, 0x00#8, 0xd1#8]

@[expose] def decompress_blk_524 : FnMachBlock :=
  { startOff := 13624,
    insts := [
      { inst := .addSubShift .W64 .ADD (.gpr 14#5) (.gpr 16#5) (.gpr 12#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 15#5) (.gpr 11#5) (.gpr 16#5) .LSL 0 },
      { inst := .addSubImm .W64 .SUB (.gpr 16#5) (.gpr 16#5) 1#12 false }
    ],
    term := none }

-- Block 524 (%0=x16, %1=x12, %2=x10, %3=x8, %4=x13, %5=x20, %6=x25, %7=x30, %8=x6, %9=x9, %10=x26, %11=x0, %12=x4, %13=x21, %14=x27, %15=x23, %16=x5, %17=x2, %18=x22, %19=x3, %20=x1)
@[expose] def decompress_ir_524 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .add64 [20, 19],  -- %21
      .pure (.allocaAddr 0 128) [],  -- %22
      .pure .add64 [0, 22],  -- %23
      .pure (.const64 0x1#64) [],  -- %24
      .pure .sub64 [24, 0]  -- %25
    ],
    term := .jump 525 [4, 0, 2, 23, 22, 21, 20, 19, 18, 17, 16, 15, 24, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5] }

theorem decompress_blk524_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_524 decompress_blk_524 = true := by
  decide +kernel

theorem decompress_blk524_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 524 decompress_blk_524 == some decompress_ir_524) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_525 : List (BitVec 8) :=
  [0x71#8, 0x49#8, 0x6e#8, 0x38#8, 0x12#8, 0x1e#8, 0x40#8, 0x92#8, 0xce#8, 0x05#8, 0x00#8, 0xd1#8, 0x10#8, 0x06#8, 0x00#8, 0xd1#8, 0xf1#8, 0xf5#8, 0x1f#8, 0x38#8, 0x72#8, 0xff#8, 0xff#8, 0xb5#8]

@[expose] def decompress_blk_525 : FnMachBlock :=
  { startOff := 13636,
    insts := [
      { inst := .ldr .W32 .B8 false (.gpr 17#5) (.RegOffset (.gpr 11#5) (.gpr 14#5) .UXTW 0) },
      { inst := .logicalImm .W64 .AND (.gpr 18#5) (.gpr 16#5) 0xff#64 },
      { inst := .addSubImm .W64 .SUB (.gpr 14#5) (.gpr 14#5) 1#12 false },
      { inst := .addSubImm .W64 .SUB (.gpr 16#5) (.gpr 16#5) 1#12 false },
      { inst := .str .B8 (.gpr 17#5) (.PostIndex (.gpr 15#5) 0xffffffffffffffff#64) }
    ],
    term := some { inst := .cbz .W64 true (.gpr 18#5) 0xffffffffffffffec#64 } }

-- Block 525 (%0=x14, %1=x16, %2=x15, %3=x10, %4=x8, %5=x13, %6=x20, %7=x25, %8=x30, %9=x6, %10=x9, %11=x26, %12=x12, %13=x0, %14=x4, %15=x21, %16=x27, %17=x23, %18=x5, %19=x2, %20=x22, %21=x3, %22=x1)
@[expose] def decompress_ir_525 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 128) [],  -- %23
      .pure .trunc64to32 [23],  -- %24
      .pure .zext32to64 [0],  -- %25
      .pure .add64 [2, 0],  -- %26
      .load .B8 false false 0,  -- %27
      .pure (.const64 0xff#64) [],  -- %28
      .pure .and64 [27, 0],  -- %29
      .pure (.const64 0x1#64) [],  -- %30
      .pure .sub64 [30, 0],  -- %31
      .pure (.const64 0x1#64) [],  -- %32
      .pure .sub64 [31, 0],  -- %33
      .pure (.const64 0xffffffffffffffff#64) [],  -- %34
      .pure .add64 [32, 0],  -- %35
      .store .B8 33 8  -- effect
    ],
    term := .condBr (.neZero64 6) 525 [4, 2, 0, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13] 526 [32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13] }

theorem decompress_blk525_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_525 decompress_blk_525 = true := by
  decide +kernel

theorem decompress_blk525_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 525 decompress_blk_525 == some decompress_ir_525) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_526 : List (BitVec 8) :=
  [0xed#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_526 : FnMachBlock :=
  { startOff := 13660,
    insts := [
    ],
    term := some { inst := .b 0xffffffffffffffb4#64 } }

-- Block 526 (%0=x10, %1=x8, %2=x13, %3=x20, %4=x25, %5=x30, %6=x6, %7=x9, %8=x26, %9=x12, %10=x0, %11=x4, %12=x21, %13=x27, %14=x23, %15=x5, %16=x2, %17=x22, %18=x3, %19=x1)
@[expose] def decompress_ir_526 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .jump 522 [19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] }

theorem decompress_blk526_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_526 decompress_blk_526 = true := by
  decide +kernel

theorem decompress_blk526_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 526 decompress_blk_526 == some decompress_ir_526) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_527 : List (BitVec 8) :=
  [0xf8#8, 0x03#8, 0x19#8, 0x2a#8, 0xf9#8, 0x03#8, 0x1e#8, 0xaa#8, 0xe8#8, 0x03#8, 0x13#8, 0x2a#8, 0xf2#8, 0x7b#8, 0x49#8, 0x29#8, 0xae#8, 0x03#8, 0x5e#8, 0xf8#8, 0xf0#8, 0x33#8, 0x40#8, 0xb9#8, 0xfc#8, 0x2b#8, 0x40#8, 0xb9#8, 0xef#8, 0x03#8, 0x06#8, 0x2a#8, 0xe6#8, 0x03#8, 0x08#8, 0xaa#8, 0x0c#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_527 : FnMachBlock :=
  { startOff := 13664,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 24#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 25#5) (.xzr) (.gpr 30#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 8#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .ldp .W32 false (.gpr 18#5) (.gpr 30#5) (.Offset (.sp) 0x48#64) },
      { inst := .ldr .W64 .X64 false (.gpr 14#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffe0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 16#5) (.Offset (.sp) 0x30#64) },
      { inst := .ldr .W32 .W32 false (.gpr 28#5) (.Offset (.sp) 0x28#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 15#5) (.xzr) (.gpr 6#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 6#5) (.xzr) (.gpr 8#5) .LSL 0 }
    ],
    term := some { inst := .b 0x30#64 } }

-- Block 527 (%0=x25, %1=x30, %2=x19, %3=x6, %4=x26, %5=x0, %6=x4, %7=x21, %8=x27, %9=x23, %10=x5, %11=x2, %12=x22, %13=x3, %14=x1)
@[expose] def decompress_ir_527 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %15
      .pure .trunc64to32 [15],  -- %16
      .pure .or32 [1, 0],  -- %17
      .pure (.const64 0x0#64) [],  -- %18
      .pure .or64 [0, 17],  -- %19
      .pure (.const32 0x0#32) [],  -- %20
      .pure .trunc64to32 [18],  -- %21
      .pure .or32 [1, 0],  -- %22
      .pure (.allocaAddr 0 48) [],  -- %23
      .load .X64 false true 0,  -- %24
      .pure .trunc64to32 [0],  -- %25
      .pure (.lsr64Imm 32) [1],  -- %26
      .pure .trunc64to32 [0],  -- %27
      .pure (.allocaAddr 0 136) [],  -- %28
      .pure (.const64 0xffffffffffffffe0#64) [],  -- %29
      .pure .add64 [1, 0],  -- %30
      .load .X64 false true 0,  -- %31
      .pure (.allocaAddr 0 24) [],  -- %32
      .load .W32 false false 0,  -- %33
      .pure (.allocaAddr 0 16) [],  -- %34
      .load .W32 false false 0,  -- %35
      .pure (.const32 0x0#32) [],  -- %36
      .pure .trunc64to32 [33],  -- %37
      .pure .or32 [1, 0],  -- %38
      .pure (.const64 0x0#64) [],  -- %39
      .pure .zext32to64 [17],  -- %40
      .pure .or64 [1, 0],  -- %41
      .pure .zext32to64 [3],  -- %42
      .pure .zext32to64 [15],  -- %43
      .pure .zext32to64 [26],  -- %44
      .pure .zext32to64 [11],  -- %45
      .pure .zext32to64 [10],  -- %46
      .pure .zext32to64 [21]  -- %47
    ],
    term := .jump 529 [43, 5, 42, 41, 45, 40, 28, 4, 3, 39, 2, 38, 37, 1, 36, 0, 35, 6, 34, 16, 33] }

theorem decompress_blk527_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_527 decompress_blk_527 = true := by
  decide +kernel

theorem decompress_blk527_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 527 decompress_blk_527 == some decompress_ir_527) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_528 : List (BitVec 8) :=
  [0xe8#8, 0x53#8, 0x40#8, 0xb9#8, 0xfb#8, 0x2f#8, 0x40#8, 0xb9#8, 0xe6#8, 0x03#8, 0x1f#8, 0x2a#8, 0xae#8, 0x03#8, 0x5e#8, 0xf8#8, 0xe5#8, 0x03#8, 0x01#8, 0xaa#8, 0xf7#8, 0x03#8, 0x07#8, 0x2a#8, 0xf0#8, 0x03#8, 0x0c#8, 0x2a#8, 0xf3#8, 0x03#8, 0x0d#8, 0xaa#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8, 0xef#8, 0x03#8, 0x18#8, 0x2a#8, 0xf8#8, 0x03#8, 0x08#8, 0x2a#8]

@[expose] def decompress_blk_528 : FnMachBlock :=
  { startOff := 13704,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.sp) 0x50#64) },
      { inst := .ldr .W32 .W32 false (.gpr 27#5) (.Offset (.sp) 0x2c#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 6#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .ldr .W64 .X64 false (.gpr 14#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffe0#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 5#5) (.xzr) (.gpr 1#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 23#5) (.xzr) (.gpr 7#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 16#5) (.xzr) (.gpr 12#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 19#5) (.xzr) (.gpr 13#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 15#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 24#5) (.xzr) (.gpr 8#5) .LSL 0 }
    ],
    term := none }

-- Block 528 (%0=x1, %1=x7, %2=x12, %3=x13, %4=x20, %5=x24, %6=x26, %7=x0, %8=x4, %9=x21, %10=x25, %11=x30, %12=x28, %13=x2, %14=x18, %15=x22, %16=x3)
@[expose] def decompress_ir_528 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 56) [],  -- %17
      .load .W32 false false 0,  -- %18
      .pure (.allocaAddr 0 20) [],  -- %19
      .load .W32 false false 0,  -- %20
      .pure (.const32 0x0#32) [],  -- %21
      .pure (.const32 0x0#32) [],  -- %22
      .pure .or32 [1, 0],  -- %23
      .pure (.allocaAddr 0 136) [],  -- %24
      .pure (.const64 0xffffffffffffffe0#64) [],  -- %25
      .pure .add64 [1, 0],  -- %26
      .load .X64 false true 0,  -- %27
      .pure (.const64 0x0#64) [],  -- %28
      .pure .or64 [0, 28],  -- %29
      .pure (.const32 0x0#32) [],  -- %30
      .pure .trunc64to32 [29],  -- %31
      .pure .or32 [1, 0],  -- %32
      .pure (.const32 0x0#32) [],  -- %33
      .pure .trunc64to32 [31],  -- %34
      .pure .or32 [1, 0],  -- %35
      .pure (.const64 0x0#64) [],  -- %36
      .pure .or64 [0, 33],  -- %37
      .pure (.const64 0x0#64) [],  -- %38
      .pure .or64 [0, 34],  -- %39
      .pure (.const32 0x0#32) [],  -- %40
      .pure .trunc64to32 [35],  -- %41
      .pure .or32 [1, 0],  -- %42
      .pure (.const32 0x0#32) [],  -- %43
      .pure .or32 [0, 25],  -- %44
      .pure .zext32to64 [2],  -- %45
      .pure .zext32to64 [1],  -- %46
      .pure .zext32to64 [26],  -- %47
      .pure .zext32to64 [12],  -- %48
      .pure .zext32to64 [16],  -- %49
      .pure .zext32to64 [26]  -- %50
    ],
    term := .jump 529 [44, 5, 43, 42, 13, 41, 40, 39, 4, 3, 2, 1, 21, 38, 37, 36, 35, 0, 34, 23, 11] }

theorem decompress_blk528_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_528 decompress_blk_528 = true := by
  decide +kernel

theorem decompress_blk528_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 528 decompress_blk_528 == some decompress_ir_528) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_529 : List (BitVec 8) :=
  [0xf1#8, 0x1f#8, 0x40#8, 0xb9#8, 0xe7#8, 0x03#8, 0x1a#8, 0x2a#8, 0xba#8, 0x43#8, 0x5b#8, 0xb8#8, 0xf4#8, 0x03#8, 0x1f#8, 0x2a#8, 0x9f#8, 0x02#8, 0x0f#8, 0x6b#8, 0x8b#8, 0x9c#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_529 : FnMachBlock :=
  { startOff := 13748,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 17#5) (.Offset (.sp) 0x1c#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 7#5) (.xzr) (.gpr 26#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 26#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffb4#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 20#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 20#5) (.gpr 15#5) .LSL 0 }
    ],
    term := some { inst := .bCond .LT 0xfffffffffffff390#64 } }

-- Block 529 (%0=x26, %1=x15, %2=x0, %3=x4, %4=x19, %5=x21, %6=x25, %7=x30, %8=x24, %9=x27, %10=x16, %11=x23, %12=x5, %13=x28, %14=x2, %15=x18, %16=x22, %17=x6, %18=x3, %19=x14, %20=x1)
@[expose] def decompress_ir_529 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 4) [],  -- %21
      .load .W32 false false 0,  -- %22
      .pure (.const32 0x0#32) [],  -- %23
      .pure .trunc64to32 [23],  -- %24
      .pure .or32 [1, 0],  -- %25
      .pure (.allocaAddr 0 136) [],  -- %26
      .pure (.const64 0xffffffffffffffb4#64) [],  -- %27
      .pure .add64 [1, 0],  -- %28
      .load .W32 false false 0,  -- %29
      .pure (.const32 0x0#32) [],  -- %30
      .pure (.const32 0x0#32) [],  -- %31
      .pure .or32 [1, 0],  -- %32
      .pure .trunc64to32 [31],  -- %33
      .pure .sub32 [1, 0],  -- %34
      .pure .subFlags32 [2, 1],  -- %35
      .pure .zext32to64 [3],  -- %36
      .pure .zext32to64 [11],  -- %37
      .pure .zext32to64 [15],  -- %38
      .pure .zext32to64 [9],  -- %39
      .pure .zext32to64 [14],  -- %40
      .pure .zext32to64 [18],  -- %41
      .pure .zext32to64 [12]  -- %42
    ],
    term := .condBr (.flags .LT 7) 428 [40, 6, 5, 41, 38, 34, 39, 30, 31, 36, 29, 28, 32, 33, 27, 37, 4, 3, 35, 26, 25, 24, 23, 22] 530 [41, 2, 1, 39, 0, 38, 37, 36, 35, 34, 33, 32, 40, 31, 26] }

theorem decompress_blk529_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_529 decompress_blk_529 = true := by
  decide +kernel

theorem decompress_blk529_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 529 decompress_blk_529 == some decompress_ir_529) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_530 : List (BitVec 8) :=
  [0x30#8, 0xfd#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_530 : FnMachBlock :=
  { startOff := 13772,
    insts := [
    ],
    term := some { inst := .b 0xfffffffffffff4c0#64 } }

-- Block 530 (%0=x15, %1=x7, %2=x17, %3=x4, %4=x26, %5=x19, %6=x21, %7=x25, %8=x30, %9=x24, %10=x27, %11=x16, %12=x0, %13=x23, %14=x22)
@[expose] def decompress_ir_530 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .jump 438 [14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] }

theorem decompress_blk530_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_530 decompress_blk_530 = true := by
  decide +kernel

theorem decompress_blk530_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 530 decompress_blk_530 == some decompress_ir_530) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_531 : List (BitVec 8) :=
  [0x28#8, 0xdb#8, 0x7b#8, 0xb8#8, 0x08#8, 0x03#8, 0x08#8, 0x4b#8, 0x1f#8, 0x05#8, 0x04#8, 0x71#8, 0xc8#8, 0x3d#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_531 : FnMachBlock :=
  { startOff := 13776,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.RegOffset (.gpr 25#5) (.gpr 27#5) .SXTW 2) },
      { inst := .addSubShift .W32 .SUB (.gpr 8#5) (.gpr 24#5) (.gpr 8#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 257#12 false }
    ],
    term := some { inst := .bCond .HI 0x7b8#64 } }

-- Block 531 (%0=x25, %1=x27, %2=x24, %3=x1, %4=x7, %5=x11, %6=x4, %7=x5, %8=x23, %9=x19, %10=x26, %11=x18, %12=x22, %13=x6, %14=x30, %15=x20, %16=x15, %17=x2, %18=x3, %19=x21, %20=x28, %21=x17, %22=x16, %23=x14, %24=x0)
@[expose] def decompress_ir_531 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [23],  -- %25
      .pure .sext32to64 [0],  -- %26
      .pure (.shl64Imm 2) [0],  -- %27
      .pure .add64 [27, 0],  -- %28
      .load .W32 false false 0,  -- %29
      .pure .trunc64to32 [27],  -- %30
      .pure .sub32 [0, 1],  -- %31
      .pure (.const32 0x101#32) [],  -- %32
      .pure .sub32 [1, 0],  -- %33
      .pure .subFlags32 [2, 1],  -- %34
      .pure .zext32to64 [3]  -- %35
    ],
    term := .condBr (.flags .HI 1) 602 [23, 22, 21, 20, 30, 19, 26, 24, 18, 17, 16, 15, 28, 14, 27, 31, 13, 34, 33, 25, 12, 29, 35, 32] 532 [32, 0, 31, 30, 29, 28, 27, 26, 25, 24, 11, 17, 15, 35, 12, 20, 14, 34, 19, 23, 22, 21, 18, 13, 33] }

theorem decompress_blk531_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_531 decompress_blk_531 = true := by
  decide +kernel

theorem decompress_blk531_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 531 decompress_blk_531 == some decompress_ir_531) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_532 : List (BitVec 8) :=
  [0x35#8, 0x58#8, 0x68#8, 0xb8#8, 0xea#8, 0x03#8, 0x07#8, 0x2a#8, 0xe7#8, 0x03#8, 0x0b#8, 0x2a#8, 0xe4#8, 0x23#8, 0x00#8, 0xf9#8, 0xe4#8, 0x03#8, 0x05#8, 0xaa#8, 0xf7#8, 0x37#8, 0x00#8, 0xb9#8, 0xf7#8, 0x03#8, 0x13#8, 0xaa#8, 0xba#8, 0x43#8, 0x1b#8, 0xb8#8, 0xaa#8, 0x03#8, 0x1f#8, 0xb8#8, 0xbf#8, 0x02#8, 0x12#8, 0x6b#8, 0x20#8, 0x40#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_532 : FnMachBlock :=
  { startOff := 13792,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 21#5) (.RegOffset (.gpr 1#5) (.gpr 8#5) .UXTW 2) },
      { inst := .logicalShift .W32 .ORR (.gpr 10#5) (.xzr) (.gpr 7#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 7#5) (.xzr) (.gpr 11#5) .LSL 0 },
      { inst := .str .X64 (.gpr 4#5) (.Offset (.sp) 0x40#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 4#5) (.xzr) (.gpr 5#5) .LSL 0 },
      { inst := .str .W32 (.gpr 23#5) (.Offset (.sp) 0x34#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 23#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .str .W32 (.gpr 26#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffb4#64) },
      { inst := .str .W32 (.gpr 10#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff0#64) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 21#5) (.gpr 18#5) .LSL 0 }
    ],
    term := some { inst := .bCond .EQ 0x804#64 } }

-- Block 532 (%0=x1, %1=x8, %2=x7, %3=x11, %4=x4, %5=x5, %6=x23, %7=x19, %8=x26, %9=x18, %10=x0, %11=x3, %12=x28, %13=x25, %14=x14, %15=x20, %16=x17, %17=x27, %18=x15, %19=x22, %20=x6, %21=x30, %22=x2, %23=x16, %24=x24)
@[expose] def decompress_ir_532 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [23],  -- %25
      .pure .zext32to64 [0],  -- %26
      .pure (.shl64Imm 2) [0],  -- %27
      .pure .add64 [27, 0],  -- %28
      .load .W32 false false 0,  -- %29
      .pure (.const32 0x0#32) [],  -- %30
      .pure .trunc64to32 [28],  -- %31
      .pure .or32 [1, 0],  -- %32
      .pure (.const32 0x0#32) [],  -- %33
      .pure .trunc64to32 [30],  -- %34
      .pure .or32 [1, 0],  -- %35
      .pure (.allocaAddr 0 40) [],  -- %36
      .store .X64 0 32,  -- effect
      .pure (.const64 0x0#64) [],  -- %37
      .pure .or64 [0, 32],  -- %38
      .pure (.allocaAddr 0 28) [],  -- %39
      .pure .trunc64to32 [33],  -- %40
      .store .W32 1 0,  -- effect
      .pure (.const64 0x0#64) [],  -- %41
      .pure .or64 [0, 34],  -- %42
      .pure (.allocaAddr 0 136) [],  -- %43
      .pure (.const64 0xffffffffffffffb4#64) [],  -- %44
      .pure .add64 [1, 0],  -- %45
      .pure .trunc64to32 [37],  -- %46
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 136) [],  -- %47
      .pure (.const64 0xfffffffffffffff0#64) [],  -- %48
      .pure .add64 [1, 0],  -- %49
      .store .W32 0 17,  -- effect
      .pure .trunc64to32 [40],  -- %50
      .pure .sub32 [21, 0],  -- %51
      .pure .subFlags32 [22, 1],  -- %52
      .pure .zext32to64 [23],  -- %53
      .pure .zext32to64 [18],  -- %54
      .pure .zext32to64 [25],  -- %55
      .pure .zext32to64 [20]  -- %56
    ],
    term := .condBr (.flags .EQ 4) 610 [46, 3, 45, 18, 14, 2, 43, 42, 44, 41, 40, 39, 37, 36, 35, 38, 34, 33, 32, 56] 533 [1, 18, 44, 14, 0, 56, 43, 41, 39, 47, 38, 45, 37, 36, 35, 34, 40, 33, 32, 42, 46] }

theorem decompress_blk532_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_532 decompress_blk_532 = true := by
  decide +kernel

theorem decompress_blk532_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 532 decompress_blk_532 == some decompress_ir_532) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_533 : List (BitVec 8) :=
  [0xab#8, 0x06#8, 0x00#8, 0x71#8, 0x48#8, 0x02#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_533 : FnMachBlock :=
  { startOff := 13836,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.gpr 11#5) (.gpr 21#5) 1#12 false }
    ],
    term := some { inst := .bCond .HI 0x48#64 } }

-- Block 533 (%0=x21, %1=x4, %2=x28, %3=x23, %4=x7, %5=x1, %6=x25, %7=x20, %8=x27, %9=x18, %10=x15, %11=x3, %12=x22, %13=x6, %14=x30, %15=x2, %16=x17, %17=x16, %18=x24, %19=x14, %20=x0)
@[expose] def decompress_ir_533 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [20],  -- %21
      .pure (.const32 0x1#32) [],  -- %22
      .pure .sub32 [1, 0],  -- %23
      .pure .subFlags32 [2, 1],  -- %24
      .pure .zext32to64 [1]  -- %25
    ],
    term := .condBr (.flags .HI 1) 537 [24, 23, 22, 21, 20, 19, 18, 17, 16, 25, 15, 13, 12, 11, 10, 14, 9, 8, 7, 6, 0, 5] 534 [24, 22, 21, 25, 14, 13, 12, 11, 18, 15, 16, 10, 23, 8, 17, 7, 6, 19, 20, 5] }

theorem decompress_blk533_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_533 decompress_blk_533 = true := by
  decide +kernel

theorem decompress_blk533_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 533 decompress_blk_533 == some decompress_ir_533) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_534 : List (BitVec 8) :=
  [0xad#8, 0x03#8, 0x5f#8, 0xb8#8, 0xe5#8, 0x03#8, 0x04#8, 0xaa#8, 0xe4#8, 0x23#8, 0x40#8, 0xf9#8, 0xba#8, 0x43#8, 0x5b#8, 0xb8#8, 0x11#8, 0x00#8, 0x80#8, 0x12#8, 0x28#8, 0x00#8, 0x80#8, 0x52#8, 0xf3#8, 0x03#8, 0x17#8, 0xaa#8, 0xeb#8, 0x03#8, 0x07#8, 0x2a#8, 0x1f#8, 0x01#8, 0x48#8, 0x71#8, 0xaa#8, 0x11#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_534 : FnMachBlock :=
  { startOff := 13844,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 13#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff0#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 5#5) (.xzr) (.gpr 4#5) .LSL 0 },
      { inst := .ldr .W64 .X64 false (.gpr 4#5) (.Offset (.sp) 0x40#64) },
      { inst := .ldr .W32 .W32 false (.gpr 26#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffb4#64) },
      { inst := .moveWide .W32 .MOVN (.gpr 17#5) 0x0#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x1#16 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 19#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.xzr) (.gpr 7#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 512#12 true }
    ],
    term := some { inst := .bCond .GE 0x234#64 } }

-- Block 534 (%0=x4, %1=x23, %2=x7, %3=x21, %4=x3, %5=x22, %6=x6, %7=x30, %8=x20, %9=x15, %10=x18, %11=x2, %12=x28, %13=x16, %14=x27, %15=x24, %16=x14, %17=x25, %18=x1, %19=x0)
@[expose] def decompress_ir_534 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 136) [],  -- %20
      .pure (.const64 0xfffffffffffffff0#64) [],  -- %21
      .pure .add64 [1, 0],  -- %22
      .load .W32 false false 0,  -- %23
      .pure (.const64 0x0#64) [],  -- %24
      .pure .or64 [0, 24],  -- %25
      .pure (.allocaAddr 0 40) [],  -- %26
      .load .X64 false true 0,  -- %27
      .pure (.allocaAddr 0 136) [],  -- %28
      .pure (.const64 0xffffffffffffffb4#64) [],  -- %29
      .pure .add64 [1, 0],  -- %30
      .load .W32 false false 0,  -- %31
      .pure (.const32 0xffffffff#32) [],  -- %32
      .pure (.const32 0x1#32) [],  -- %33
      .pure (.const64 0x0#64) [],  -- %34
      .pure .or64 [0, 33],  -- %35
      .pure (.const32 0x0#32) [],  -- %36
      .pure .trunc64to32 [34],  -- %37
      .pure .or32 [1, 0],  -- %38
      .pure (.const32 0x200000#32) [],  -- %39
      .pure .sub32 [6, 0],  -- %40
      .pure .subFlags32 [7, 1],  -- %41
      .pure .zext32to64 [8],  -- %42
      .pure .zext32to64 [19],  -- %43
      .pure .zext32to64 [5],  -- %44
      .pure .zext32to64 [12],  -- %45
      .pure .zext32to64 [14],  -- %46
      .pure .zext32to64 [13],  -- %47
      .pure .zext32to64 [15],  -- %48
      .pure .zext32to64 [25],  -- %49
      .pure .zext32to64 [11],  -- %50
      .pure .zext32to64 [19]  -- %51
    ],
    term := .condBr (.flags .GE 10) 564 [9, 8, 46, 45, 44, 43, 7, 42, 16, 41, 40, 47, 48, 39, 26, 6, 38, 37, 36, 5, 35, 24, 34, 33] 535 [4, 48, 3, 47, 40, 2, 16, 32, 1, 46, 45, 44, 43, 42, 41, 39, 26, 38, 37, 36, 0, 35, 24, 34, 33] }

theorem decompress_blk534_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_534 decompress_blk_534 = true := by
  decide +kernel

theorem decompress_blk534_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 534 decompress_blk_534 == some decompress_ir_534) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_535 : List (BitVec 8) :=
  [0x17#8, 0x79#8, 0x1f#8, 0x53#8, 0xbf#8, 0x02#8, 0x00#8, 0x71#8, 0x08#8, 0x01#8, 0x97#8, 0x1a#8, 0x11#8, 0x01#8, 0x11#8, 0x0b#8, 0xc3#8, 0x05#8, 0x00#8, 0x34#8]

@[expose] def decompress_blk_535 : FnMachBlock :=
  { startOff := 13884,
    insts := [
      { inst := .bitfield .W32 .UBFM (.gpr 23#5) (.gpr 8#5) 31 30 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 21#5) 0#12 false },
      { inst := .condSelect .W32 .CSEL (.gpr 8#5) (.gpr 8#5) (.gpr 23#5) .EQ },
      { inst := .addSubShift .W32 .ADD (.gpr 17#5) (.gpr 8#5) (.gpr 17#5) .LSL 0 }
    ],
    term := some { inst := .cbz .W32 false (.gpr 3#5) 0xb8#64 } }

-- Block 535 (%0=x8, %1=x21, %2=x17, %3=x3, %4=x2, %5=x13, %6=x19, %7=x0, %8=x11, %9=x22, %10=x6, %11=x30, %12=x20, %13=x15, %14=x18, %15=x28, %16=x5, %17=x16, %18=x27, %19=x24, %20=x26, %21=x14, %22=x4, %23=x25, %24=x1)
@[expose] def decompress_ir_535 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [24],  -- %25
      .pure (.shl32Imm 1) [0],  -- %26
      .pure .trunc64to32 [25],  -- %27
      .pure (.const32 0x0#32) [],  -- %28
      .pure .sub32 [1, 0],  -- %29
      .pure .subFlags32 [2, 1],  -- %30
      .pure .trunc64to32 [30],  -- %31
      .pure (.csel32 .EQ) [0, 5, 1],  -- %32
      .pure .trunc64to32 [30],  -- %33
      .pure .add32 [1, 0],  -- %34
      .pure .trunc64to32 [31],  -- %35
      .pure .zext32to64 [1],  -- %36
      .pure .zext32to64 [10],  -- %37
      .pure .zext32to64 [3],  -- %38
      .pure .zext32to64 [12]  -- %39
    ],
    term := .condBr (.eqZero32 4) 546 [35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 38, 24, 23, 3, 2, 22, 21, 20, 19, 18, 17, 16, 15] 536 [34, 36, 32, 19, 31, 17, 16, 30, 29, 28, 27, 26, 33, 25, 35, 38, 24, 23, 1, 0, 22, 20, 18, 15] }

theorem decompress_blk535_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_535 decompress_blk_535 = true := by
  decide +kernel

theorem decompress_blk535_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 535 decompress_blk_535 == some decompress_ir_535) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_536 : List (BitVec 8) :=
  [0xe7#8, 0x03#8, 0x0d#8, 0x2a#8, 0x43#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_536 : FnMachBlock :=
  { startOff := 13904,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 7#5) (.xzr) (.gpr 13#5) .LSL 0 }
    ],
    term := some { inst := .b 0x10c#64 } }

-- Block 536 (%0=x13, %1=x3, %2=x0, %3=x26, %4=x11, %5=x4, %6=x25, %7=x22, %8=x6, %9=x30, %10=x20, %11=x15, %12=x19, %13=x18, %14=x2, %15=x21, %16=x28, %17=x5, %18=x17, %19=x23, %20=x16, %21=x24, %22=x14, %23=x1)
@[expose] def decompress_ir_536 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %24
      .pure .trunc64to32 [24],  -- %25
      .pure .or32 [1, 0],  -- %26
      .pure .zext32to64 [0]  -- %27
    ],
    term := .jump 548 [26, 25, 24, 0, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk536_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_536 decompress_blk_536 = true := by
  decide +kernel

theorem decompress_blk536_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 536 decompress_blk_536 == some decompress_ir_536) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_537 : List (BitVec 8) :=
  [0x9f#8, 0x00#8, 0x1c#8, 0x6b#8, 0x4a#8, 0x5b#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_537 : FnMachBlock :=
  { startOff := 13912,
    insts := [
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 4#5) (.gpr 28#5) .LSL 0 }
    ],
    term := some { inst := .bCond .GE 0xb68#64 } }

-- Block 537 (%0=x4, %1=x28, %2=x23, %3=x7, %4=x1, %5=x25, %6=x20, %7=x27, %8=x18, %9=x21, %10=x15, %11=x22, %12=x6, %13=x30, %14=x2, %15=x3, %16=x17, %17=x16, %18=x24, %19=x14, %20=x11, %21=x0)
@[expose] def decompress_ir_537 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [21],  -- %22
      .pure .trunc64to32 [21],  -- %23
      .pure .sub32 [1, 0],  -- %24
      .pure .subFlags32 [2, 1]  -- %25
    ],
    term := .condBr (.flags .GE 0) 647 [23, 25, 22, 14, 13, 12, 19, 15, 17, 11, 10, 16, 24, 9, 8, 18, 7, 6, 20, 21] 538 [21, 20, 19, 18, 17, 16, 15, 24, 5, 4, 8, 9, 6, 10, 25, 11, 23, 22, 14, 13, 12, 7] }

theorem decompress_blk537_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_537 decompress_blk_537 = true := by
  decide +kernel

theorem decompress_blk537_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 537 decompress_blk_537 == some decompress_ir_537) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_538 : List (BitVec 8) :=
  [0xe5#8, 0x03#8, 0x01#8, 0xaa#8, 0xe1#8, 0x03#8, 0x19#8, 0xaa#8, 0xfa#8, 0x03#8, 0x14#8, 0x2a#8, 0xf9#8, 0x03#8, 0x1b#8, 0x2a#8, 0xf2#8, 0x4b#8, 0x00#8, 0xb9#8, 0xf2#8, 0x03#8, 0x15#8, 0x2a#8, 0xbf#8, 0x42#8, 0x00#8, 0x71#8, 0xaf#8, 0x43#8, 0x1d#8, 0xb8#8, 0xfc#8, 0x2b#8, 0x00#8, 0xb9#8, 0xc8#8, 0x0f#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_538 : FnMachBlock :=
  { startOff := 13920,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 5#5) (.xzr) (.gpr 1#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 26#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 25#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .str .W32 (.gpr 18#5) (.Offset (.sp) 0x48#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 18#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 21#5) 16#12 false },
      { inst := .str .W32 (.gpr 15#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffd4#64) },
      { inst := .str .W32 (.gpr 28#5) (.Offset (.sp) 0x28#64) }
    ],
    term := some { inst := .bCond .HI 0x1f8#64 } }

-- Block 538 (%0=x1, %1=x25, %2=x20, %3=x27, %4=x18, %5=x21, %6=x15, %7=x28, %8=x11, %9=x0, %10=x16, %11=x17, %12=x14, %13=x3, %14=x4, %15=x2, %16=x23, %17=x7, %18=x22, %19=x6, %20=x30, %21=x24)
@[expose] def decompress_ir_538 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %22
      .pure .or64 [0, 22],  -- %23
      .pure (.const64 0x0#64) [],  -- %24
      .pure .or64 [0, 23],  -- %25
      .pure (.const32 0x0#32) [],  -- %26
      .pure .trunc64to32 [24],  -- %27
      .pure .or32 [1, 0],  -- %28
      .pure (.const32 0x0#32) [],  -- %29
      .pure .trunc64to32 [26],  -- %30
      .pure .or32 [1, 0],  -- %31
      .pure (.allocaAddr 0 48) [],  -- %32
      .pure .trunc64to32 [28],  -- %33
      .store .W32 1 0,  -- effect
      .pure (.const32 0x0#32) [],  -- %34
      .pure .trunc64to32 [29],  -- %35
      .pure .or32 [1, 0],  -- %36
      .pure .trunc64to32 [31],  -- %37
      .pure (.const32 0x10#32) [],  -- %38
      .pure .sub32 [1, 0],  -- %39
      .pure .subFlags32 [2, 1],  -- %40
      .pure (.allocaAddr 0 136) [],  -- %41
      .pure (.const64 0xffffffffffffffd4#64) [],  -- %42
      .pure .add64 [1, 0],  -- %43
      .pure .trunc64to32 [37],  -- %44
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 16) [],  -- %45
      .pure .trunc64to32 [38],  -- %46
      .store .W32 1 0,  -- effect
      .pure .zext32to64 [10],  -- %47
      .pure .zext32to64 [19],  -- %48
      .pure .zext32to64 [17],  -- %49
      .pure .zext32to64 [13],  -- %50
      .pure .zext32to64 [22],  -- %51
      .pure .zext32to64 [20]  -- %52
    ],
    term := .condBr (.flags .HI 12) 565 [44, 43, 42, 41, 40, 39, 38, 5, 4, 3, 27, 37, 36, 29, 35, 34, 33, 32, 31] 539 [43, 41, 42, 40, 44, 2, 39, 38, 1, 0, 27, 37, 36, 29, 35, 34, 33, 32, 31] }

theorem decompress_blk538_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_538 decompress_blk_538 = true := by
  decide +kernel

theorem decompress_blk538_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 538 decompress_blk_538 == some decompress_ir_538) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_539 : List (BitVec 8) :=
  [0x09#8, 0x8c#8, 0x9e#8, 0xb9#8, 0x0a#8, 0x30#8, 0x3a#8, 0x91#8, 0xfb#8, 0x03#8, 0x11#8, 0x2a#8, 0xf3#8, 0x03#8, 0x10#8, 0x2a#8, 0xf5#8, 0x03#8, 0x0e#8, 0xaa#8, 0x7f#8, 0x11#8, 0x00#8, 0x71#8, 0x28#8, 0x01#8, 0x0b#8, 0x0b#8, 0x48#8, 0x49#8, 0x68#8, 0x38#8, 0x63#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_539 : FnMachBlock :=
  { startOff := 13960,
    insts := [
      { inst := .ldr .W64 .W32 true (.gpr 9#5) (.Offset (.gpr 0#5) 0x1e8c#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 10#5) (.gpr 0#5) 3724#12 false },
      { inst := .logicalShift .W32 .ORR (.gpr 27#5) (.xzr) (.gpr 17#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 19#5) (.xzr) (.gpr 16#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 21#5) (.xzr) (.gpr 14#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 11#5) 4#12 false },
      { inst := .addSubShift .W32 .ADD (.gpr 8#5) (.gpr 9#5) (.gpr 11#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.RegOffset (.gpr 10#5) (.gpr 8#5) .UXTW 0) }
    ],
    term := some { inst := .bCond .CC 0x2c#64 } }

-- Block 539 (%0=x0, %1=x17, %2=x16, %3=x14, %4=x11, %5=x18, %6=x3, %7=x4, %8=x26, %9=x25, %10=x1, %11=x2, %12=x23, %13=x5, %14=x7, %15=x22, %16=x6, %17=x30, %18=x24)
@[expose] def decompress_ir_539 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x1e8c#64) [],  -- %19
      .pure .add64 [19, 0],  -- %20
      .load .W32 true true 0,  -- %21
      .pure (.const64 0xe8c#64) [],  -- %22
      .pure .add64 [22, 0],  -- %23
      .pure (.const32 0x0#32) [],  -- %24
      .pure .trunc64to32 [23],  -- %25
      .pure .or32 [1, 0],  -- %26
      .pure (.const32 0x0#32) [],  -- %27
      .pure .trunc64to32 [25],  -- %28
      .pure .or32 [1, 0],  -- %29
      .pure (.const64 0x0#64) [],  -- %30
      .pure .or64 [0, 27],  -- %31
      .pure .trunc64to32 [27],  -- %32
      .pure (.const32 0x4#32) [],  -- %33
      .pure .sub32 [1, 0],  -- %34
      .pure .subFlags32 [2, 1],  -- %35
      .pure .trunc64to32 [14],  -- %36
      .pure .trunc64to32 [32],  -- %37
      .pure .add32 [1, 0],  -- %38
      .pure .zext32to64 [0],  -- %39
      .pure .add64 [16, 0],  -- %40
      .load .B8 false false 0,  -- %41
      .pure .zext32to64 [0],  -- %42
      .pure .zext32to64 [13],  -- %43
      .pure .zext32to64 [17],  -- %44
      .pure .zext32to64 [3],  -- %45
      .pure .zext32to64 [16],  -- %46
      .pure .zext32to64 [20]  -- %47
    ],
    term := .condBr (.flags .CC 12) 543 [43, 26, 24, 5, 16, 4, 47, 3, 41, 40, 42, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29] 540 [42, 26, 24, 43, 2, 16, 1, 47, 0, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29] }

theorem decompress_blk539_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_539 decompress_blk_539 = true := by
  decide +kernel

theorem decompress_blk539_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 539 decompress_blk_539 == some decompress_ir_539) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_540 : List (BitVec 8) :=
  [0x4c#8, 0x02#8, 0x09#8, 0x0b#8, 0x8c#8, 0x05#8, 0x00#8, 0x51#8]

@[expose] def decompress_blk_540 : FnMachBlock :=
  { startOff := 13996,
    insts := [
      { inst := .addSubShift .W32 .ADD (.gpr 12#5) (.gpr 18#5) (.gpr 9#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUB (.gpr 12#5) (.gpr 12#5) 1#12 false }
    ],
    term := none }

-- Block 540 (%0=x18, %1=x9, %2=x10, %3=x11, %4=x8, %5=x21, %6=x19, %7=x0, %8=x27, %9=x3, %10=x4, %11=x26, %12=x25, %13=x1, %14=x2, %15=x23, %16=x5, %17=x7, %18=x22, %19=x6, %20=x30, %21=x24)
@[expose] def decompress_ir_540 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [21],  -- %22
      .pure .trunc64to32 [21],  -- %23
      .pure .add32 [1, 0],  -- %24
      .pure (.const32 0x1#32) [],  -- %25
      .pure .sub32 [1, 0],  -- %26
      .pure .zext32to64 [0]  -- %27
    ],
    term := .jump 541 [25, 0, 24, 26, 23, 22, 21, 20, 19, 18, 17, 27, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6] }

theorem decompress_blk540_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_540 decompress_blk_540 = true := by
  decide +kernel

theorem decompress_blk540_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 540 decompress_blk_540 == some decompress_ir_540) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_541 : List (BitVec 8) :=
  [0x4d#8, 0xc1#8, 0x2c#8, 0x8b#8, 0x6b#8, 0x11#8, 0x00#8, 0x51#8, 0x8c#8, 0x11#8, 0x00#8, 0x51#8, 0x7f#8, 0x0d#8, 0x00#8, 0x71#8, 0xae#8, 0xc1#8, 0x5f#8, 0xb8#8, 0xae#8, 0xd1#8, 0x1f#8, 0xb8#8, 0x48#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_541 : FnMachBlock :=
  { startOff := 14004,
    insts := [
      { inst := .addSubExt .W64 .ADD (.gpr 13#5) (.gpr 10#5) (.gpr 12#5) .SXTW 0 },
      { inst := .addSubImm .W32 .SUB (.gpr 11#5) (.gpr 11#5) 4#12 false },
      { inst := .addSubImm .W32 .SUB (.gpr 12#5) (.gpr 12#5) 4#12 false },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 11#5) 3#12 false },
      { inst := .ldr .W32 .W32 false (.gpr 14#5) (.UnscaledOffset (.gpr 13#5) 0xfffffffffffffffc#64) },
      { inst := .str .W32 (.gpr 14#5) (.UnscaledOffset (.gpr 13#5) 0xfffffffffffffffd#64) }
    ],
    term := some { inst := .bCond .HI 0xffffffffffffffe8#64 } }

-- Block 541 (%0=x10, %1=x12, %2=x11, %3=x9, %4=x8, %5=x21, %6=x19, %7=x0, %8=x27, %9=x3, %10=x4, %11=x18, %12=x26, %13=x25, %14=x1, %15=x2, %16=x23, %17=x5, %18=x7, %19=x22, %20=x6, %21=x30, %22=x24)
@[expose] def decompress_ir_541 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [21],  -- %23
      .pure .sext32to64 [0],  -- %24
      .pure .add64 [24, 0],  -- %25
      .pure .trunc64to32 [23],  -- %26
      .pure (.const32 0x4#32) [],  -- %27
      .pure .sub32 [1, 0],  -- %28
      .pure .trunc64to32 [27],  -- %29
      .pure (.const32 0x4#32) [],  -- %30
      .pure .sub32 [1, 0],  -- %31
      .pure (.const32 0x3#32) [],  -- %32
      .pure .sub32 [4, 0],  -- %33
      .pure .subFlags32 [5, 1],  -- %34
      .pure (.const64 0xfffffffffffffffc#64) [],  -- %35
      .pure .add64 [10, 0],  -- %36
      .load .W32 false false 0,  -- %37
      .pure (.const64 0xfffffffffffffffd#64) [],  -- %38
      .pure .add64 [13, 0],  -- %39
      .store .W32 0 2,  -- effect
      .pure .zext32to64 [8],  -- %40
      .pure .zext32to64 [12],  -- %41
      .pure .zext32to64 [13]  -- %42
    ],
    term := .condBr (.flags .HI 8) 541 [42, 2, 1, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20] 542 [0, 42, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20] }

theorem decompress_blk541_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_541 decompress_blk_541 = true := by
  decide +kernel

theorem decompress_blk541_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 541 decompress_blk_541 == some decompress_ir_541) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_542 : List (BitVec 8) :=
  [0x6b#8, 0x01#8, 0x00#8, 0x34#8]

@[expose] def decompress_blk_542 : FnMachBlock :=
  { startOff := 14032,
    insts := [
    ],
    term := some { inst := .cbz .W32 false (.gpr 11#5) 0x2c#64 } }

-- Block 542 (%0=x11, %1=x10, %2=x9, %3=x8, %4=x21, %5=x19, %6=x0, %7=x27, %8=x3, %9=x4, %10=x18, %11=x26, %12=x25, %13=x1, %14=x2, %15=x23, %16=x5, %17=x7, %18=x22, %19=x6, %20=x30, %21=x24)
@[expose] def decompress_ir_542 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [21]  -- %22
    ],
    term := .condBr (.eqZero32 0) 545 [21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1] 543 [22, 20, 21, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1] }

theorem decompress_blk542_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_542 decompress_blk_542 = true := by
  decide +kernel

theorem decompress_blk542_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 542 decompress_blk_542 == some decompress_ir_542) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_543 : List (BitVec 8) :=
  [0xec#8, 0x03#8, 0x0b#8, 0x2a#8, 0x6b#8, 0x01#8, 0x09#8, 0x0b#8, 0x8c#8, 0x05#8, 0x00#8, 0xd1#8]

@[expose] def decompress_blk_543 : FnMachBlock :=
  { startOff := 14036,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 12#5) (.xzr) (.gpr 11#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 11#5) (.gpr 11#5) (.gpr 9#5) .LSL 0 },
      { inst := .addSubImm .W64 .SUB (.gpr 12#5) (.gpr 12#5) 1#12 false }
    ],
    term := none }

-- Block 543 (%0=x11, %1=x9, %2=x10, %3=x8, %4=x21, %5=x19, %6=x0, %7=x27, %8=x3, %9=x4, %10=x18, %11=x26, %12=x25, %13=x1, %14=x2, %15=x23, %16=x5, %17=x7, %18=x22, %19=x6, %20=x30, %21=x24)
@[expose] def decompress_ir_543 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %22
      .pure .trunc64to32 [22],  -- %23
      .pure .or32 [1, 0],  -- %24
      .pure .trunc64to32 [24],  -- %25
      .pure .trunc64to32 [24],  -- %26
      .pure .add32 [1, 0],  -- %27
      .pure .zext32to64 [3],  -- %28
      .pure (.const64 0x1#64) [],  -- %29
      .pure .sub64 [1, 0],  -- %30
      .pure .zext32to64 [3]  -- %31
    ],
    term := .jump 544 [0, 1, 29, 30, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10] }

theorem decompress_blk543_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_543 decompress_blk_543 = true := by
  decide +kernel

theorem decompress_blk543_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 543 decompress_blk_543 == some decompress_ir_543) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_544 : List (BitVec 8) :=
  [0x6d#8, 0x05#8, 0x00#8, 0x51#8, 0xef#8, 0x03#8, 0x0c#8, 0x2a#8, 0x8c#8, 0x05#8, 0x00#8, 0xd1#8, 0x4e#8, 0x49#8, 0x6d#8, 0x38#8, 0x4e#8, 0x49#8, 0x2b#8, 0x38#8, 0xeb#8, 0x03#8, 0x0d#8, 0x2a#8, 0x4f#8, 0xff#8, 0xff#8, 0x35#8]

@[expose] def decompress_blk_544 : FnMachBlock :=
  { startOff := 14048,
    insts := [
      { inst := .addSubImm .W32 .SUB (.gpr 13#5) (.gpr 11#5) 1#12 false },
      { inst := .logicalShift .W32 .ORR (.gpr 15#5) (.xzr) (.gpr 12#5) .LSL 0 },
      { inst := .addSubImm .W64 .SUB (.gpr 12#5) (.gpr 12#5) 1#12 false },
      { inst := .ldr .W32 .B8 false (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 13#5) .UXTW 0) },
      { inst := .str .B8 (.gpr 14#5) (.RegOffset (.gpr 10#5) (.gpr 11#5) .UXTW 0) },
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.xzr) (.gpr 13#5) .LSL 0 }
    ],
    term := some { inst := .cbz .W32 true (.gpr 15#5) 0xffffffffffffffe8#64 } }

-- Block 544 (%0=x11, %1=x12, %2=x10, %3=x9, %4=x8, %5=x21, %6=x19, %7=x0, %8=x27, %9=x3, %10=x4, %11=x18, %12=x26, %13=x25, %14=x1, %15=x2, %16=x23, %17=x5, %18=x7, %19=x22, %20=x6, %21=x30, %22=x24)
@[expose] def decompress_ir_544 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [22],  -- %23
      .pure (.const32 0x1#32) [],  -- %24
      .pure .sub32 [1, 0],  -- %25
      .pure (.const32 0x0#32) [],  -- %26
      .pure .trunc64to32 [25],  -- %27
      .pure .or32 [1, 0],  -- %28
      .pure (.const64 0x1#64) [],  -- %29
      .pure .sub64 [28, 0],  -- %30
      .pure .zext32to64 [5],  -- %31
      .pure .add64 [29, 0],  -- %32
      .load .B8 false false 0,  -- %33
      .pure .trunc64to32 [33],  -- %34
      .pure .zext32to64 [0],  -- %35
      .pure .add64 [33, 0],  -- %36
      .store .B8 0 3,  -- effect
      .pure (.const32 0x0#32) [],  -- %37
      .pure .or32 [0, 12],  -- %38
      .pure .zext32to64 [0]  -- %39
    ],
    term := .condBr (.neZero32 11) 544 [0, 9, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17] 545 [37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17] }

theorem decompress_blk544_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_544 decompress_blk_544 = true := by
  decide +kernel

theorem decompress_blk544_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 544 decompress_blk_544 == some decompress_ir_544) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_545 : List (BitVec 8) :=
  [0x48#8, 0x69#8, 0x29#8, 0x38#8, 0xda#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_545 : FnMachBlock :=
  { startOff := 14076,
    insts := [
      { inst := .str .B8 (.gpr 8#5) (.RegOffset (.gpr 10#5) (.gpr 9#5) .UXTX 0) }
    ],
    term := some { inst := .b 0x368#64 } }

-- Block 545 (%0=x10, %1=x9, %2=x8, %3=x21, %4=x19, %5=x0, %6=x27, %7=x3, %8=x4, %9=x18, %10=x26, %11=x25, %12=x1, %13=x2, %14=x23, %15=x5, %16=x7, %17=x22, %18=x6, %19=x30, %20=x24)
@[expose] def decompress_ir_545 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .add64 [20, 19],  -- %21
      .pure .trunc64to32 [19],  -- %22
      .store .B8 1 0  -- effect
    ],
    term := .jump 574 [19, 18, 17, 20, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2] }

theorem decompress_blk545_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_545 decompress_blk_545 = true := by
  decide +kernel

theorem decompress_blk545_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 545 decompress_blk_545 == some decompress_ir_545) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_546 : List (BitVec 8) :=
  [0x48#8, 0x7c#8, 0x40#8, 0x93#8, 0xe7#8, 0x03#8, 0x0d#8, 0x2a#8, 0x02#8, 0x05#8, 0x00#8, 0x91#8, 0x5f#8, 0x00#8, 0x13#8, 0x6b#8, 0xca#8, 0x53#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_546 : FnMachBlock :=
  { startOff := 14084,
    insts := [
      { inst := .bitfield .W64 .SBFM (.gpr 8#5) (.gpr 2#5) 0 31 },
      { inst := .logicalShift .W32 .ORR (.gpr 7#5) (.xzr) (.gpr 13#5) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 2#5) (.gpr 8#5) 1#12 false },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 2#5) (.gpr 19#5) .LSL 0 }
    ],
    term := some { inst := .bCond .GE 0xa78#64 } }

-- Block 546 (%0=x2, %1=x13, %2=x19, %3=x0, %4=x11, %5=x22, %6=x6, %7=x30, %8=x20, %9=x15, %10=x18, %11=x21, %12=x28, %13=x5, %14=x17, %15=x23, %16=x16, %17=x27, %18=x24, %19=x26, %20=x14, %21=x4, %22=x25, %23=x1)
@[expose] def decompress_ir_546 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.sbfm64 0 31) [23],  -- %24
      .pure (.const32 0x0#32) [],  -- %25
      .pure .trunc64to32 [24],  -- %26
      .pure .or32 [1, 0],  -- %27
      .pure (.const64 0x1#64) [],  -- %28
      .pure .add64 [4, 0],  -- %29
      .pure .trunc64to32 [0],  -- %30
      .pure .trunc64to32 [28],  -- %31
      .pure .sub32 [1, 0],  -- %32
      .pure .subFlags32 [2, 1],  -- %33
      .pure .zext32to64 [6],  -- %34
      .pure .zext32to64 [7]  -- %35
    ],
    term := .condBr (.flags .GE 2) 643 [30, 29, 28, 27, 31, 26, 33, 25, 6, 24, 23, 22, 21, 20, 1, 19, 18, 17, 16, 15, 14, 13, 12] 547 [32, 6, 31, 16, 0, 30, 29, 28, 27, 26, 33, 25, 24, 23, 22, 21, 20, 19, 17] }

theorem decompress_blk546_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_546 decompress_blk_546 = true := by
  decide +kernel

theorem decompress_blk546_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 546 decompress_blk_546 == some decompress_ir_546) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_547 : List (BitVec 8) :=
  [0x08#8, 0x00#8, 0x02#8, 0x8b#8, 0x89#8, 0xd9#8, 0x83#8, 0x52#8, 0x8a#8, 0x41#8, 0x9f#8, 0x52#8, 0x0e#8, 0x69#8, 0x69#8, 0x38#8, 0x08#8, 0x81#8, 0x80#8, 0x52#8, 0xe1#8, 0x03#8, 0x0b#8, 0x2a#8, 0x8b#8, 0x2f#8, 0x96#8, 0x52#8, 0x8c#8, 0x3b#8, 0x9c#8, 0x52#8, 0x8d#8, 0x35#8, 0x99#8, 0x52#8, 0xc8#8, 0x01#8, 0xa8#8, 0x9b#8, 0x09#8, 0x08#8, 0x0e#8, 0x8b#8, 0x43#8, 0x06#8, 0x80#8, 0x52#8, 0x29#8, 0x69#8, 0x6a#8, 0xb8#8, 0x04#8, 0x01#8, 0x0b#8, 0x8b#8, 0xeb#8, 0x03#8, 0x01#8, 0x2a#8, 0x01#8, 0x01#8, 0x0c#8, 0x8b#8, 0x19#8, 0x01#8, 0x0d#8, 0x8b#8, 0xa9#8, 0x43#8, 0x1f#8, 0xb8#8]

@[expose] def decompress_blk_547 : FnMachBlock :=
  { startOff := 14104,
    insts := [
      { inst := .addSubShift .W64 .ADD (.gpr 8#5) (.gpr 0#5) (.gpr 2#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x1ecc#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 10#5) 0xfa0c#16 0 },
      { inst := .ldr .W32 .B8 false (.gpr 14#5) (.RegOffset (.gpr 8#5) (.gpr 9#5) .UXTX 0) },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x408#16 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 1#5) (.xzr) (.gpr 11#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 11#5) 0xb17c#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 12#5) 0xe1dc#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 13#5) 0xc9ac#16 0 },
      { inst := .dataProc3 .W64 .UMADDL (.gpr 8#5) (.gpr 14#5) (.gpr 8#5) (.gpr 0#5) },
      { inst := .addSubShift .W64 .ADD (.gpr 9#5) (.gpr 0#5) (.gpr 14#5) .LSL 2 },
      { inst := .moveWide .W32 .MOVZ (.gpr 3#5) 0x32#16 0 },
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.RegOffset (.gpr 9#5) (.gpr 10#5) .UXTX 0) },
      { inst := .addSubShift .W64 .ADD (.gpr 4#5) (.gpr 8#5) (.gpr 11#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.xzr) (.gpr 1#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 1#5) (.gpr 8#5) (.gpr 12#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 25#5) (.gpr 8#5) (.gpr 13#5) .LSL 0 },
      { inst := .str .W32 (.gpr 9#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff4#64) }
    ],
    term := none }

-- Block 547 (%0=x0, %1=x2, %2=x11, %3=x26, %4=x7, %5=x22, %6=x6, %7=x30, %8=x20, %9=x15, %10=x19, %11=x18, %12=x21, %13=x28, %14=x5, %15=x17, %16=x23, %17=x16, %18=x24)
@[expose] def decompress_ir_547 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .add64 [18, 17],  -- %19
      .pure (.const32 0x1ecc#32) [],  -- %20
      .pure (.const32 0xfa0c#32) [],  -- %21
      .pure .zext32to64 [1],  -- %22
      .pure .add64 [3, 0],  -- %23
      .load .B8 false false 0,  -- %24
      .pure (.const32 0x408#32) [],  -- %25
      .pure (.const32 0x0#32) [],  -- %26
      .pure .trunc64to32 [24],  -- %27
      .pure .or32 [1, 0],  -- %28
      .pure (.const32 0xb17c#32) [],  -- %29
      .pure (.const32 0xe1dc#32) [],  -- %30
      .pure (.const32 0xc9ac#32) [],  -- %31
      .pure .umaddl [7, 6, 31],  -- %32
      .pure .zext32to64 [8],  -- %33
      .pure (.shl64Imm 2) [0],  -- %34
      .pure .add64 [34, 0],  -- %35
      .pure (.const32 0x32#32) [],  -- %36
      .pure .zext32to64 [15],  -- %37
      .pure .add64 [2, 0],  -- %38
      .load .W32 false false 0,  -- %39
      .pure .zext32to64 [10],  -- %40
      .pure .add64 [8, 0],  -- %41
      .pure (.const32 0x0#32) [],  -- %42
      .pure .or32 [0, 14],  -- %43
      .pure .zext32to64 [13],  -- %44
      .pure .add64 [12, 0],  -- %45
      .pure .zext32to64 [14],  -- %46
      .pure .add64 [14, 0],  -- %47
      .pure (.allocaAddr 0 136) [],  -- %48
      .pure (.const64 0xfffffffffffffff4#64) [],  -- %49
      .pure .add64 [1, 0],  -- %50
      .store .W32 0 11,  -- effect
      .pure .zext32to64 [14],  -- %51
      .pure .zext32to64 [8],  -- %52
      .pure .zext32to64 [28]  -- %53
    ],
    term := .jump 548 [2, 53, 50, 49, 1, 12, 6, 48, 47, 46, 45, 44, 43, 42, 52, 41, 40, 39, 38, 37, 36, 35, 0, 8] }

theorem decompress_blk547_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_547 decompress_blk_547 = true := by
  decide +kernel

theorem decompress_blk547_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 547 decompress_blk_547 == some decompress_ir_547) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_548 : List (BitVec 8) :=
  [0xbb#8, 0x43#8, 0x5f#8, 0xb8#8, 0x63#8, 0x04#8, 0x00#8, 0x51#8]

@[expose] def decompress_blk_548 : FnMachBlock :=
  { startOff := 14176,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 27#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff4#64) },
      { inst := .addSubImm .W32 .SUB (.gpr 3#5) (.gpr 3#5) 1#12 false }
    ],
    term := none }

-- Block 548 (%0=x3, %1=x0, %2=x26, %3=x7, %4=x11, %5=x4, %6=x25, %7=x22, %8=x6, %9=x30, %10=x20, %11=x15, %12=x19, %13=x18, %14=x2, %15=x21, %16=x28, %17=x5, %18=x17, %19=x23, %20=x16, %21=x24, %22=x14, %23=x1)
@[expose] def decompress_ir_548 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 136) [],  -- %24
      .pure (.const64 0xfffffffffffffff4#64) [],  -- %25
      .pure .add64 [1, 0],  -- %26
      .load .W32 false false 0,  -- %27
      .pure .trunc64to32 [27],  -- %28
      .pure (.const32 0x1#32) [],  -- %29
      .pure .sub32 [1, 0],  -- %30
      .pure .zext32to64 [3],  -- %31
      .pure .zext32to64 [1]  -- %32
    ],
    term := .jump 549 [31, 1, 0, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9] }

theorem decompress_blk548_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_548 decompress_blk_548 = true := by
  decide +kernel

theorem decompress_blk548_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 548 decompress_blk_548 == some decompress_ir_548) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_549 : List (BitVec 8) :=
  [0x08#8, 0x24#8, 0x40#8, 0xb9#8, 0xc9#8, 0x04#8, 0x80#8, 0x52#8, 0x09#8, 0x08#8, 0x00#8, 0xb9#8, 0x1f#8, 0x01#8, 0x1b#8, 0x6b#8, 0xaa#8, 0x03#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_549 : FnMachBlock :=
  { startOff := 14184,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x26#16 0 },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 0#5) 0x8#64) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 8#5) (.gpr 27#5) .LSL 0 }
    ],
    term := some { inst := .bCond .GE 0x74#64 } }

-- Block 549 (%0=x0, %1=x27, %2=x3, %3=x26, %4=x7, %5=x11, %6=x4, %7=x25, %8=x22, %9=x6, %10=x30, %11=x20, %12=x15, %13=x19, %14=x18, %15=x2, %16=x21, %17=x28, %18=x5, %19=x17, %20=x23, %21=x16, %22=x24, %23=x14, %24=x1)
@[expose] def decompress_ir_549 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x24#64) [],  -- %25
      .pure .add64 [25, 0],  -- %26
      .load .W32 false false 0,  -- %27
      .pure (.const32 0x26#32) [],  -- %28
      .pure (.const64 0x8#64) [],  -- %29
      .pure .add64 [29, 0],  -- %30
      .store .W32 0 2,  -- effect
      .pure .trunc64to32 [29],  -- %31
      .pure .sub32 [4, 0],  -- %32
      .pure .subFlags32 [5, 1],  -- %33
      .pure .zext32to64 [6],  -- %34
      .pure .zext32to64 [7]  -- %35
    ],
    term := .condBr (.flags .GE 2) 555 [35, 33, 32, 1, 34, 29, 28, 27, 26, 25, 24, 30, 23, 22, 21, 20, 19, 18, 17, 16, 15, 31, 14, 12, 11] 550 [35, 33, 32, 31, 30, 0, 34, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 29, 28, 11] }

theorem decompress_blk549_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_549 decompress_blk_549 = true := by
  decide +kernel

theorem decompress_blk549_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 549 decompress_blk_549 == some decompress_ir_549) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_550 : List (BitVec 8) :=
  [0x09#8, 0x00#8, 0x40#8, 0xf9#8, 0xa3#8, 0x83#8, 0x1b#8, 0xb8#8, 0xe3#8, 0x03#8, 0x1a#8, 0x2a#8, 0xfa#8, 0x03#8, 0x07#8, 0x2a#8, 0xe7#8, 0x03#8, 0x0b#8, 0x2a#8, 0x2a#8, 0x09#8, 0x40#8, 0xb9#8, 0x4b#8, 0x05#8, 0x00#8, 0x51#8, 0x04#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_550 : FnMachBlock :=
  { startOff := 14204,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .str .W32 (.gpr 3#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffb8#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 3#5) (.xzr) (.gpr 26#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 26#5) (.xzr) (.gpr 7#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 7#5) (.xzr) (.gpr 11#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 9#5) 0x8#64) },
      { inst := .addSubImm .W32 .SUB (.gpr 11#5) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .b 0x10#64 } }

-- Block 550 (%0=x0, %1=x3, %2=x26, %3=x7, %4=x11, %5=x8, %6=x27, %7=x22, %8=x6, %9=x30, %10=x20, %11=x15, %12=x19, %13=x18, %14=x2, %15=x21, %16=x28, %17=x5, %18=x17, %19=x23, %20=x16, %21=x24, %22=x14, %23=x4, %24=x25, %25=x1)
@[expose] def decompress_ir_550 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .X64 false true 25,  -- %26
      .pure (.allocaAddr 0 136) [],  -- %27
      .pure (.const64 0xffffffffffffffb8#64) [],  -- %28
      .pure .add64 [1, 0],  -- %29
      .pure .trunc64to32 [28],  -- %30
      .store .W32 1 0,  -- effect
      .pure (.const32 0x0#32) [],  -- %31
      .pure .trunc64to32 [29],  -- %32
      .pure .or32 [1, 0],  -- %33
      .pure (.const32 0x0#32) [],  -- %34
      .pure .trunc64to32 [31],  -- %35
      .pure .or32 [1, 0],  -- %36
      .pure (.const32 0x0#32) [],  -- %37
      .pure .trunc64to32 [33],  -- %38
      .pure .or32 [1, 0],  -- %39
      .pure (.const64 0x8#64) [],  -- %40
      .pure .add64 [14, 0],  -- %41
      .load .W32 false false 0,  -- %42
      .pure (.const32 0x1#32) [],  -- %43
      .pure .sub32 [1, 0],  -- %44
      .pure .zext32to64 [0],  -- %45
      .pure .zext32to64 [6],  -- %46
      .pure .zext32to64 [10],  -- %47
      .pure .zext32to64 [14]  -- %48
    ],
    term := .jump 552 [3, 22, 48, 43, 2, 42, 1, 0, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23] }

theorem decompress_blk550_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_550 decompress_blk_550 = true := by
  decide +kernel

theorem decompress_blk550_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 550 decompress_blk_550 == some decompress_ir_550) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_551 : List (BitVec 8) :=
  [0x1f#8, 0x01#8, 0x1b#8, 0x6b#8, 0x6b#8, 0x05#8, 0x00#8, 0x51#8, 0xca#8, 0x02#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_551 : FnMachBlock :=
  { startOff := 14236,
    insts := [
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 8#5) (.gpr 27#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUB (.gpr 11#5) (.gpr 11#5) 1#12 false }
    ],
    term := some { inst := .bCond .GE 0x58#64 } }

-- Block 551 (%0=x8, %1=x27, %2=x11, %3=x7, %4=x26, %5=x10, %6=x0, %7=x9, %8=x4, %9=x3, %10=x25, %11=x22, %12=x6, %13=x30, %14=x20, %15=x15, %16=x19, %17=x18, %18=x2, %19=x21, %20=x28, %21=x5, %22=x17, %23=x23, %24=x16, %25=x24, %26=x14, %27=x1)
@[expose] def decompress_ir_551 : BasicBlock :=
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
    term := .condBr (.flags .GE 4) 556 [32, 31, 35, 34, 30, 29, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 9, 8] 552 [0, 28, 29, 35, 32, 34, 31, 26, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 27, 25, 8] }

theorem decompress_blk551_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_551 decompress_blk_551 = true := by
  decide +kernel

theorem decompress_blk551_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 551 decompress_blk_551 == some decompress_ir_551) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_552 : List (BitVec 8) :=
  [0x7f#8, 0x05#8, 0x00#8, 0x31#8, 0xa0#8, 0xb7#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_552 : FnMachBlock :=
  { startOff := 14248,
    insts := [
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 11#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0xfffffffffffff6f4#64 } }

-- Block 552 (%0=x11, %1=x9, %2=x0, %3=x8, %4=x7, %5=x27, %6=x26, %7=x3, %8=x22, %9=x6, %10=x30, %11=x20, %12=x15, %13=x19, %14=x18, %15=x2, %16=x21, %17=x28, %18=x5, %19=x17, %20=x23, %21=x16, %22=x24, %23=x14, %24=x4, %25=x25, %26=x1)
@[expose] def decompress_ir_552 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [26],  -- %27
      .pure (.const32 0x1#32) [],  -- %28
      .pure .add32 [1, 0],  -- %29
      .pure .addFlags32 [2, 1]  -- %30
    ],
    term := .condBr (.flags .EQ 0) 471 [26, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 25, 8, 7, 6, 5, 4] 553 [29, 28, 27, 30, 25, 26, 24, 6, 23, 5, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 4] }

theorem decompress_blk552_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_552 decompress_blk_552 = true := by
  decide +kernel

theorem decompress_blk552_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 552 decompress_blk_552 == some decompress_ir_552) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_553 : List (BitVec 8) :=
  [0x2c#8, 0x01#8, 0x40#8, 0xf9#8, 0x0a#8, 0x20#8, 0x40#8, 0xb9#8, 0x08#8, 0x21#8, 0x00#8, 0x11#8, 0x8d#8, 0x15#8, 0x40#8, 0x38#8, 0x2c#8, 0x01#8, 0x00#8, 0xf9#8, 0x2c#8, 0x0d#8, 0x40#8, 0xb9#8, 0xaa#8, 0x21#8, 0x0a#8, 0x2a#8, 0x8c#8, 0x05#8, 0x00#8, 0x31#8, 0x0a#8, 0x20#8, 0x04#8, 0x29#8, 0x2b#8, 0x31#8, 0x01#8, 0x29#8, 0x23#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_553 : FnMachBlock :=
  { startOff := 14256,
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

-- Block 553 (%0=x9, %1=x0, %2=x8, %3=x11, %4=x27, %5=x7, %6=x26, %7=x4, %8=x3, %9=x25, %10=x22, %11=x6, %12=x30, %13=x20, %14=x15, %15=x19, %16=x18, %17=x2, %18=x21, %19=x28, %20=x5, %21=x17, %22=x23, %23=x16, %24=x24, %25=x14, %26=x1)
@[expose] def decompress_ir_553 : BasicBlock :=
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
    term := .condBr (.flags .CC 17) 551 [3, 57, 58, 56, 55, 2, 60, 61, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35] 554 [61, 1, 57, 58, 56, 55, 0, 60, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35] }

theorem decompress_blk553_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_553 decompress_blk_553 = true := by
  decide +kernel

theorem decompress_blk553_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 553 decompress_blk_553 == some decompress_ir_553) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_554 : List (BitVec 8) :=
  [0x2c#8, 0x11#8, 0x40#8, 0xb9#8, 0x8c#8, 0x05#8, 0x00#8, 0x11#8, 0x2c#8, 0x11#8, 0x00#8, 0xb9#8, 0xed#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_554 : FnMachBlock :=
  { startOff := 14300,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 12#5) (.gpr 12#5) 1#12 false },
      { inst := .str .W32 (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) }
    ],
    term := some { inst := .b 0xffffffffffffffb4#64 } }

-- Block 554 (%0=x9, %1=x8, %2=x27, %3=x11, %4=x7, %5=x26, %6=x10, %7=x0, %8=x4, %9=x3, %10=x25, %11=x22, %12=x6, %13=x30, %14=x20, %15=x15, %16=x19, %17=x18, %18=x2, %19=x21, %20=x28, %21=x5, %22=x17, %23=x23, %24=x16, %25=x24, %26=x14, %27=x1)
@[expose] def decompress_ir_554 : BasicBlock :=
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
    term := .jump 551 [33, 32, 31, 30, 29, 28, 27, 34, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7] }

theorem decompress_blk554_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_554 decompress_blk_554 = true := by
  decide +kernel

theorem decompress_blk554_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 554 decompress_blk_554 == some decompress_ir_554) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_555 : List (BitVec 8) :=
  [0x0a#8, 0x20#8, 0x40#8, 0xb9#8, 0xa3#8, 0x83#8, 0x1b#8, 0xb8#8, 0xe3#8, 0x03#8, 0x1a#8, 0x2a#8, 0x03#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_555 : FnMachBlock :=
  { startOff := 14316,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 0#5) 0x20#64) },
      { inst := .str .W32 (.gpr 3#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffb8#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 3#5) (.xzr) (.gpr 26#5) .LSL 0 }
    ],
    term := some { inst := .b 0xc#64 } }

-- Block 555 (%0=x0, %1=x3, %2=x26, %3=x8, %4=x27, %5=x4, %6=x25, %7=x22, %8=x6, %9=x30, %10=x20, %11=x11, %12=x15, %13=x19, %14=x18, %15=x2, %16=x21, %17=x28, %18=x5, %19=x17, %20=x23, %21=x7, %22=x16, %23=x14, %24=x1)
@[expose] def decompress_ir_555 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x20#64) [],  -- %25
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
      .pure .zext32to64 [7],  -- %35
      .pure .zext32to64 [1]  -- %36
    ],
    term := .jump 557 [33, 32, 1, 36, 31, 0, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12] }

theorem decompress_blk555_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_555 decompress_blk_555 = true := by
  decide +kernel

theorem decompress_blk555_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 555 decompress_blk_555 == some decompress_ir_555) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_556 : List (BitVec 8) :=
  [0xeb#8, 0x03#8, 0x07#8, 0x2a#8, 0xe7#8, 0x03#8, 0x1a#8, 0x2a#8]

@[expose] def decompress_blk_556 : FnMachBlock :=
  { startOff := 14332,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.xzr) (.gpr 7#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 7#5) (.xzr) (.gpr 26#5) .LSL 0 }
    ],
    term := none }

-- Block 556 (%0=x7, %1=x26, %2=x8, %3=x27, %4=x10, %5=x0, %6=x4, %7=x3, %8=x25, %9=x22, %10=x6, %11=x30, %12=x20, %13=x15, %14=x19, %15=x18, %16=x2, %17=x21, %18=x28, %19=x5, %20=x17, %21=x23, %22=x16, %23=x14, %24=x1)
@[expose] def decompress_ir_556 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %25
      .pure .trunc64to32 [25],  -- %26
      .pure .or32 [1, 0],  -- %27
      .pure (.const32 0x0#32) [],  -- %28
      .pure .trunc64to32 [27],  -- %29
      .pure .or32 [1, 0],  -- %30
      .pure .zext32to64 [3],  -- %31
      .pure .zext32to64 [1]  -- %32
    ],
    term := .jump 557 [30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 1, 19, 18, 17, 16, 15, 14, 13, 12, 11, 0, 10, 9, 8] }

theorem decompress_blk556_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_556 decompress_blk_556 = true := by
  decide +kernel

theorem decompress_blk556_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 556 decompress_blk_556 == some decompress_ir_556) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_557 : List (BitVec 8) :=
  [0x08#8, 0x01#8, 0x1b#8, 0x4b#8, 0x09#8, 0x00#8, 0x80#8, 0x12#8, 0x4a#8, 0x25#8, 0xc8#8, 0x1a#8, 0x29#8, 0x21#8, 0xdb#8, 0x1a#8, 0x08#8, 0x24#8, 0x00#8, 0xb9#8, 0x58#8, 0x01#8, 0x29#8, 0x0a#8]

@[expose] def decompress_blk_557 : FnMachBlock :=
  { startOff := 14340,
    insts := [
      { inst := .addSubShift .W32 .SUB (.gpr 8#5) (.gpr 8#5) (.gpr 27#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVN (.gpr 9#5) 0x0#16 0 },
      { inst := .dataProc2 .W32 .LSRV (.gpr 10#5) (.gpr 10#5) (.gpr 8#5) },
      { inst := .dataProc2 .W32 .LSLV (.gpr 9#5) (.gpr 9#5) (.gpr 27#5) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) },
      { inst := .logicalShift .W32 .BIC (.gpr 24#5) (.gpr 10#5) (.gpr 9#5) .LSL 0 }
    ],
    term := none }

-- Block 557 (%0=x8, %1=x27, %2=x10, %3=x0, %4=x4, %5=x3, %6=x25, %7=x22, %8=x6, %9=x30, %10=x20, %11=x11, %12=x15, %13=x19, %14=x18, %15=x2, %16=x21, %17=x28, %18=x5, %19=x17, %20=x23, %21=x7, %22=x16, %23=x14, %24=x1)
@[expose] def decompress_ir_557 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [24],  -- %25
      .pure .trunc64to32 [24],  -- %26
      .pure .sub32 [1, 0],  -- %27
      .pure (.const32 0xffffffff#32) [],  -- %28
      .pure .trunc64to32 [26],  -- %29
      .pure .lsr32 [0, 2],  -- %30
      .pure .trunc64to32 [29],  -- %31
      .pure .shl32 [3, 0],  -- %32
      .pure (.const64 0x24#64) [],  -- %33
      .pure .add64 [30, 0],  -- %34
      .store .W32 0 7,  -- effect
      .pure .bic32 [4, 2],  -- %35
      .pure .zext32to64 [0],  -- %36
      .pure .zext32to64 [9]  -- %37
    ],
    term := .jump 558 [36, 33, 1, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 0, 34] }

theorem decompress_blk557_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_557 decompress_blk_557 = true := by
  decide +kernel

theorem decompress_blk557_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 557 decompress_blk_557 == some decompress_ir_557) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_558 : List (BitVec 8) :=
  [0x7f#8, 0x53#8, 0x00#8, 0x71#8, 0x2c#8, 0x4b#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_558 : FnMachBlock :=
  { startOff := 14364,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 27#5) 20#12 false }
    ],
    term := some { inst := .bCond .GT 0x964#64 } }

-- Block 558 (%0=x27, %1=x4, %2=x24, %3=x3, %4=x25, %5=x22, %6=x6, %7=x30, %8=x20, %9=x11, %10=x15, %11=x19, %12=x18, %13=x2, %14=x21, %15=x28, %16=x5, %17=x17, %18=x23, %19=x7, %20=x16, %21=x14, %22=x1, %23=x8, %24=x0)
@[expose] def decompress_ir_558 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [24],  -- %25
      .pure (.const32 0x14#32) [],  -- %26
      .pure .sub32 [1, 0],  -- %27
      .pure .subFlags32 [2, 1]  -- %28
    ],
    term := .condBr (.flags .GT 0) 642 [25, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 28, 26, 7, 27, 24, 6] 559 [27, 28, 26, 24, 6, 9, 25, 19, 5, 4, 11, 10, 23, 22, 21, 20, 18, 17, 16, 15, 14, 13, 12, 8, 7] }

theorem decompress_blk558_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_558 decompress_blk_558 = true := by
  decide +kernel

theorem decompress_blk558_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 558 decompress_blk_558 == some decompress_ir_558) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_559 : List (BitVec 8) :=
  [0x89#8, 0xd8#8, 0x7b#8, 0xb8#8, 0x1f#8, 0x03#8, 0x09#8, 0x6b#8, 0x6d#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_559 : FnMachBlock :=
  { startOff := 14372,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.RegOffset (.gpr 4#5) (.gpr 27#5) .SXTW 2) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 24#5) (.gpr 9#5) .LSL 0 }
    ],
    term := some { inst := .bCond .LE 0xc#64 } }

-- Block 559 (%0=x4, %1=x27, %2=x24, %3=x25, %4=x1, %5=x7, %6=x3, %7=x11, %8=x8, %9=x0, %10=x17, %11=x23, %12=x22, %13=x6, %14=x30, %15=x20, %16=x15, %17=x19, %18=x18, %19=x2, %20=x21, %21=x28, %22=x5, %23=x16, %24=x14)
@[expose] def decompress_ir_559 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [23],  -- %25
      .pure .sext32to64 [0],  -- %26
      .pure (.shl64Imm 2) [0],  -- %27
      .pure .add64 [27, 0],  -- %28
      .load .W32 false false 0,  -- %29
      .pure .trunc64to32 [27],  -- %30
      .pure .sub32 [0, 1],  -- %31
      .pure .subFlags32 [1, 2]  -- %32
    ],
    term := .condBr (.flags .LE 0) 561 [29, 31, 30, 28, 27, 26, 23, 25, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 32] 560 [31, 27, 25, 24, 23, 30, 32, 26, 29, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 22, 21, 9, 8, 28] }

theorem decompress_blk559_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_559 decompress_blk_559 = true := by
  decide +kernel

theorem decompress_blk559_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 559 decompress_blk_559 == some decompress_ir_559) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_560 : List (BitVec 8) :=
  [0x7b#8, 0x07#8, 0x00#8, 0x11#8, 0xe0#8, 0xfa#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_560 : FnMachBlock :=
  { startOff := 14384,
    insts := [
      { inst := .addSubImm .W32 .ADD (.gpr 27#5) (.gpr 27#5) 1#12 false }
    ],
    term := some { inst := .b 0xffffffffffffeb80#64 } }

-- Block 560 (%0=x27, %1=x7, %2=x11, %3=x8, %4=x0, %5=x24, %6=x4, %7=x3, %8=x25, %9=x22, %10=x6, %11=x30, %12=x20, %13=x15, %14=x19, %15=x18, %16=x2, %17=x21, %18=x28, %19=x5, %20=x17, %21=x23, %22=x16, %23=x14, %24=x1)
@[expose] def decompress_ir_560 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [24],  -- %25
      .pure (.const32 0x1#32) [],  -- %26
      .pure .add32 [1, 0],  -- %27
      .pure .zext32to64 [0]  -- %28
    ],
    term := .jump 372 [27, 26, 25, 24, 23, 0, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk560_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_560 decompress_blk_560 = true := by
  decide +kernel

theorem decompress_blk560_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 560 decompress_blk_560 == some decompress_ir_560) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_561 : List (BitVec 8) :=
  [0x28#8, 0xdb#8, 0x7b#8, 0xb8#8, 0x08#8, 0x03#8, 0x08#8, 0x4b#8, 0x1f#8, 0x05#8, 0x04#8, 0x71#8, 0x08#8, 0x4a#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_561 : FnMachBlock :=
  { startOff := 14392,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.RegOffset (.gpr 25#5) (.gpr 27#5) .SXTW 2) },
      { inst := .addSubShift .W32 .SUB (.gpr 8#5) (.gpr 24#5) (.gpr 8#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 257#12 false }
    ],
    term := some { inst := .bCond .HI 0x940#64 } }

-- Block 561 (%0=x25, %1=x27, %2=x24, %3=x1, %4=x7, %5=x3, %6=x0, %7=x11, %8=x17, %9=x23, %10=x22, %11=x6, %12=x30, %13=x20, %14=x15, %15=x19, %16=x18, %17=x2, %18=x21, %19=x28, %20=x5, %21=x16, %22=x14, %23=x4)
@[expose] def decompress_ir_561 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [22],  -- %24
      .pure .sext32to64 [0],  -- %25
      .pure (.shl64Imm 2) [0],  -- %26
      .pure .add64 [26, 0],  -- %27
      .load .W32 false false 0,  -- %28
      .pure .trunc64to32 [26],  -- %29
      .pure .sub32 [0, 1],  -- %30
      .pure (.const32 0x101#32) [],  -- %31
      .pure .sub32 [1, 0],  -- %32
      .pure .subFlags32 [2, 1],  -- %33
      .pure .zext32to64 [3]  -- %34
    ],
    term := .condBr (.flags .HI 1) 642 [29, 24, 23, 22, 21, 27, 20, 19, 18, 17, 16, 15, 14, 26, 25, 30, 13, 33, 32, 12, 11, 34, 31] 562 [31, 0, 30, 29, 28, 27, 26, 25, 11, 14, 15, 17, 19, 24, 23, 22, 21, 20, 18, 13, 33, 32, 12, 34] }

theorem decompress_blk561_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_561 decompress_blk_561 = true := by
  decide +kernel

theorem decompress_blk561_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 561 decompress_blk_561 == some decompress_ir_561) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_562 : List (BitVec 8) :=
  [0x35#8, 0x58#8, 0x68#8, 0xb8#8, 0xed#8, 0x03#8, 0x07#8, 0x2a#8, 0xfa#8, 0x03#8, 0x03#8, 0x2a#8, 0xbf#8, 0x0a#8, 0x00#8, 0x71#8, 0x62#8, 0x12#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_562 : FnMachBlock :=
  { startOff := 14408,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 21#5) (.RegOffset (.gpr 1#5) (.gpr 8#5) .UXTW 2) },
      { inst := .logicalShift .W32 .ORR (.gpr 13#5) (.xzr) (.gpr 7#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 26#5) (.xzr) (.gpr 3#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 21#5) 2#12 false }
    ],
    term := some { inst := .bCond .CS 0x24c#64 } }

-- Block 562 (%0=x1, %1=x8, %2=x7, %3=x3, %4=x0, %5=x11, %6=x17, %7=x23, %8=x4, %9=x5, %10=x28, %11=x2, %12=x19, %13=x22, %14=x6, %15=x30, %16=x20, %17=x15, %18=x18, %19=x16, %20=x27, %21=x24, %22=x14, %23=x25)
@[expose] def decompress_ir_562 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [22],  -- %24
      .pure .zext32to64 [0],  -- %25
      .pure (.shl64Imm 2) [0],  -- %26
      .pure .add64 [26, 0],  -- %27
      .load .W32 false false 0,  -- %28
      .pure (.const32 0x0#32) [],  -- %29
      .pure .trunc64to32 [27],  -- %30
      .pure .or32 [1, 0],  -- %31
      .pure (.const32 0x0#32) [],  -- %32
      .pure .trunc64to32 [29],  -- %33
      .pure .or32 [1, 0],  -- %34
      .pure (.const32 0x2#32) [],  -- %35
      .pure .sub32 [7, 0],  -- %36
      .pure .subFlags32 [8, 1],  -- %37
      .pure .zext32to64 [3],  -- %38
      .pure .zext32to64 [7],  -- %39
      .pure .zext32to64 [11],  -- %40
      .pure .zext32to64 [12],  -- %41
      .pure .zext32to64 [10],  -- %42
      .pure .zext32to64 [8]  -- %43
    ],
    term := .condBr (.flags .CS 6) 576 [39, 38, 37, 5, 35, 34, 33, 36, 31, 4, 3, 25, 30, 29, 28, 27, 26, 32, 24, 23, 22, 21, 43, 20] 563 [36, 2, 37, 1, 32, 31, 30, 29, 28, 27, 38, 26, 25, 33, 34, 24, 23, 22, 0, 21, 35, 39, 20, 43] }

theorem decompress_blk562_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_562 decompress_blk_562 = true := by
  decide +kernel

theorem decompress_blk562_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 562 decompress_blk_562 == some decompress_ir_562) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_563 : List (BitVec 8) :=
  [0xa3#8, 0x83#8, 0x5b#8, 0xb8#8, 0xe8#8, 0x03#8, 0x17#8, 0x2a#8, 0x1f#8, 0x01#8, 0x48#8, 0x71#8, 0xab#8, 0xee#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_563 : FnMachBlock :=
  { startOff := 14428,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 3#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffb8#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 8#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 512#12 true }
    ],
    term := some { inst := .bCond .LT 0xfffffffffffffdd4#64 } }

-- Block 563 (%0=x23, %1=x21, %2=x17, %3=x13, %4=x2, %5=x19, %6=x22, %7=x6, %8=x30, %9=x20, %10=x11, %11=x15, %12=x18, %13=x28, %14=x5, %15=x16, %16=x27, %17=x24, %18=x26, %19=x14, %20=x4, %21=x0, %22=x25, %23=x1)
@[expose] def decompress_ir_563 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 136) [],  -- %24
      .pure (.const64 0xffffffffffffffb8#64) [],  -- %25
      .pure .add64 [1, 0],  -- %26
      .load .W32 false false 0,  -- %27
      .pure (.const32 0x0#32) [],  -- %28
      .pure .trunc64to32 [28],  -- %29
      .pure .or32 [1, 0],  -- %30
      .pure (.const32 0x200000#32) [],  -- %31
      .pure .sub32 [1, 0],  -- %32
      .pure .subFlags32 [2, 1],  -- %33
      .pure .zext32to64 [3],  -- %34
      .pure .zext32to64 [7],  -- %35
      .pure .zext32to64 [5],  -- %36
      .pure .zext32to64 [9]  -- %37
    ],
    term := .condBr (.flags .LT 4) 535 [3, 36, 35, 2, 33, 34, 32, 16, 27, 31, 30, 29, 28, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 15, 14] 564 [1, 34, 31, 30, 29, 28, 27, 26, 32, 25, 33, 0, 36, 24, 23, 35, 22, 21, 20, 19, 18, 17, 15, 14] }

theorem decompress_blk563_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_563 decompress_blk_563 = true := by
  decide +kernel

theorem decompress_blk563_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 563 decompress_blk_563 == some decompress_ir_563) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_564 : List (BitVec 8) :=
  [0x60#8, 0x00#8, 0x80#8, 0x12#8, 0xf7#8, 0x03#8, 0x08#8, 0x2a#8, 0xe7#8, 0x03#8, 0x0d#8, 0x2a#8, 0x8f#8, 0xfd#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_564 : FnMachBlock :=
  { startOff := 14444,
    insts := [
      { inst := .moveWide .W32 .MOVN (.gpr 0#5) 0x3#16 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 23#5) (.xzr) (.gpr 8#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 7#5) (.xzr) (.gpr 13#5) .LSL 0 }
    ],
    term := some { inst := .b 0xfffffffffffff63c#64 } }

-- Block 564 (%0=x8, %1=x13, %2=x22, %3=x6, %4=x30, %5=x20, %6=x11, %7=x15, %8=x19, %9=x18, %10=x2, %11=x3, %12=x21, %13=x28, %14=x5, %15=x17, %16=x16, %17=x27, %18=x24, %19=x26, %20=x14, %21=x4, %22=x25, %23=x1)
@[expose] def decompress_ir_564 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0xfffffffc#32) [],  -- %24
      .pure (.const32 0x0#32) [],  -- %25
      .pure .trunc64to32 [25],  -- %26
      .pure .or32 [1, 0],  -- %27
      .pure (.const32 0x0#32) [],  -- %28
      .pure .trunc64to32 [27],  -- %29
      .pure .or32 [1, 0],  -- %30
      .pure .zext32to64 [3],  -- %31
      .pure .zext32to64 [1],  -- %32
      .pure .zext32to64 [8]  -- %33
    ],
    term := .jump 475 [31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 2, 1, 17, 16, 15, 14, 13, 12, 11, 10, 0] }

theorem decompress_blk564_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_564 decompress_blk_564 = true := by
  decide +kernel

theorem decompress_blk564_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 564 decompress_blk_564 == some decompress_ir_564) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_565 : List (BitVec 8) :=
  [0x6c#8, 0x7d#8, 0x04#8, 0x53#8, 0x88#8, 0xd1#8, 0x83#8, 0x52#8, 0x09#8, 0x30#8, 0x3a#8, 0x91#8, 0x0a#8, 0x00#8, 0x08#8, 0x8b#8, 0x68#8, 0x0d#8, 0x00#8, 0x72#8, 0xf3#8, 0x03#8, 0x10#8, 0x2a#8, 0x4d#8, 0x59#8, 0x6c#8, 0xb8#8, 0xfb#8, 0x03#8, 0x11#8, 0x2a#8, 0xf5#8, 0x03#8, 0x0e#8, 0xaa#8, 0xa8#8, 0x01#8, 0x08#8, 0x0b#8, 0x28#8, 0xc9#8, 0x68#8, 0x38#8, 0xe0#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_565 : FnMachBlock :=
  { startOff := 14460,
    insts := [
      { inst := .bitfield .W32 .UBFM (.gpr 12#5) (.gpr 11#5) 4 31 },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x1e8c#16 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 9#5) (.gpr 0#5) 3724#12 false },
      { inst := .addSubShift .W64 .ADD (.gpr 10#5) (.gpr 0#5) (.gpr 8#5) .LSL 0 },
      { inst := .logicalImm .W32 .ANDS (.gpr 8#5) (.gpr 11#5) 0xf0000000f#64 },
      { inst := .logicalShift .W32 .ORR (.gpr 19#5) (.xzr) (.gpr 16#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 13#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTW 2) },
      { inst := .logicalShift .W32 .ORR (.gpr 27#5) (.xzr) (.gpr 17#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 21#5) (.xzr) (.gpr 14#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 8#5) (.gpr 13#5) (.gpr 8#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.RegOffset (.gpr 9#5) (.gpr 8#5) .SXTW 0) }
    ],
    term := some { inst := .bCond .EQ 0x3c#64 } }

-- Block 565 (%0=x11, %1=x0, %2=x16, %3=x17, %4=x14, %5=x3, %6=x4, %7=x18, %8=x26, %9=x25, %10=x1, %11=x2, %12=x23, %13=x5, %14=x7, %15=x22, %16=x6, %17=x30, %18=x24)
@[expose] def decompress_ir_565 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [18],  -- %19
      .pure (.lsr32Imm 4) [0],  -- %20
      .pure (.const32 0x1e8c#32) [],  -- %21
      .pure (.const64 0xe8c#64) [],  -- %22
      .pure .add64 [21, 0],  -- %23
      .pure .zext32to64 [2],  -- %24
      .pure .add64 [23, 0],  -- %25
      .pure .trunc64to32 [25],  -- %26
      .pure (.const32 0xf#32) [],  -- %27
      .pure .and32 [1, 0],  -- %28
      .pure .andFlags32 [2, 1],  -- %29
      .pure (.const32 0x0#32) [],  -- %30
      .pure .trunc64to32 [28],  -- %31
      .pure .or32 [1, 0],  -- %32
      .pure .zext32to64 [12],  -- %33
      .pure (.shl64Imm 2) [0],  -- %34
      .pure .add64 [9, 0],  -- %35
      .load .W32 false false 0,  -- %36
      .pure (.const32 0x0#32) [],  -- %37
      .pure .trunc64to32 [34],  -- %38
      .pure .or32 [1, 0],  -- %39
      .pure (.const64 0x0#64) [],  -- %40
      .pure .or64 [0, 36],  -- %41
      .pure .add32 [5, 13],  -- %42
      .pure .sext32to64 [0],  -- %43
      .pure .add64 [20, 0],  -- %44
      .load .B8 false false 0,  -- %45
      .pure .zext32to64 [25],  -- %46
      .pure .zext32to64 [10],  -- %47
      .pure .zext32to64 [2],  -- %48
      .pure .zext32to64 [16],  -- %49
      .pure .zext32to64 [10],  -- %50
      .pure .zext32to64 [14],  -- %51
      .pure .zext32to64 [31],  -- %52
      .pure .zext32to64 [7],  -- %53
      .pure .zext32to64 [21],  -- %54
      .pure .zext32to64 [15]  -- %55
    ],
    term := .condBr (.flags .EQ 26) 569 [9, 8, 54, 30, 32, 7, 14, 6, 5, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37] 566 [4, 55, 54, 30, 3, 32, 2, 14, 1, 0, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37] }

theorem decompress_blk565_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_565 decompress_blk_565 = true := by
  decide +kernel

theorem decompress_blk565_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 565 decompress_blk_565 == some decompress_ir_565) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_566 : List (BitVec 8) :=
  [0xad#8, 0x7d#8, 0x40#8, 0x93#8, 0x6b#8, 0x0d#8, 0x00#8, 0x12#8, 0xab#8, 0x01#8, 0x0b#8, 0x8b#8, 0x6d#8, 0x01#8, 0x00#8, 0x8b#8, 0xae#8, 0x31#8, 0x3a#8, 0x91#8, 0xed#8, 0x03#8, 0x0e#8, 0xaa#8]

@[expose] def decompress_blk_566 : FnMachBlock :=
  { startOff := 14508,
    insts := [
      { inst := .bitfield .W64 .SBFM (.gpr 13#5) (.gpr 13#5) 0 31 },
      { inst := .logicalImm .W32 .AND (.gpr 11#5) (.gpr 11#5) 0xf0000000f#64 },
      { inst := .addSubShift .W64 .ADD (.gpr 11#5) (.gpr 13#5) (.gpr 11#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 13#5) (.gpr 11#5) (.gpr 0#5) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 14#5) (.gpr 13#5) 3724#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 13#5) (.xzr) (.gpr 14#5) .LSL 0 }
    ],
    term := none }

-- Block 566 (%0=x13, %1=x11, %2=x0, %3=x10, %4=x12, %5=x9, %6=x8, %7=x21, %8=x19, %9=x27, %10=x3, %11=x4, %12=x18, %13=x26, %14=x25, %15=x1, %16=x2, %17=x23, %18=x5, %19=x7, %20=x22, %21=x6, %22=x30, %23=x24)
@[expose] def decompress_ir_566 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.sbfm64 0 31) [23],  -- %24
      .pure .trunc64to32 [23],  -- %25
      .pure (.const32 0xf#32) [],  -- %26
      .pure .and32 [1, 0],  -- %27
      .pure .zext32to64 [0],  -- %28
      .pure .add64 [4, 0],  -- %29
      .pure .add64 [0, 27],  -- %30
      .pure (.const64 0xe8c#64) [],  -- %31
      .pure .add64 [1, 0],  -- %32
      .pure (.const64 0x0#64) [],  -- %33
      .pure .or64 [0, 1]  -- %34
    ],
    term := .jump 567 [0, 5, 2, 31, 30, 32, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11] }

theorem decompress_blk566_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_566 decompress_blk_566 = true := by
  decide +kernel

theorem decompress_blk566_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 566 decompress_blk_566 == some decompress_ir_566) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_567 : List (BitVec 8) :=
  [0xaf#8, 0xfd#8, 0x5f#8, 0x38#8, 0x6b#8, 0x05#8, 0x00#8, 0xd1#8, 0xcf#8, 0x01#8, 0x00#8, 0x39#8, 0xee#8, 0x03#8, 0x0d#8, 0xaa#8, 0x4f#8, 0x79#8, 0xac#8, 0xb8#8, 0x7f#8, 0x01#8, 0x0f#8, 0xeb#8, 0x4c#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_567 : FnMachBlock :=
  { startOff := 14532,
    insts := [
      { inst := .ldr .W32 .B8 false (.gpr 15#5) (.PreIndex (.gpr 13#5) 0xffffffffffffffff#64) },
      { inst := .addSubImm .W64 .SUB (.gpr 11#5) (.gpr 11#5) 1#12 false },
      { inst := .str .B8 (.gpr 15#5) (.Offset (.gpr 14#5) 0x0#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 14#5) (.xzr) (.gpr 13#5) .LSL 0 },
      { inst := .ldr .W64 .W32 true (.gpr 15#5) (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 2) },
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 11#5) (.gpr 15#5) .LSL 0 }
    ],
    term := some { inst := .bCond .GT 0xffffffffffffffe8#64 } }

-- Block 567 (%0=x13, %1=x11, %2=x14, %3=x10, %4=x12, %5=x0, %6=x9, %7=x8, %8=x21, %9=x19, %10=x27, %11=x3, %12=x4, %13=x18, %14=x26, %15=x25, %16=x1, %17=x2, %18=x23, %19=x5, %20=x7, %21=x22, %22=x6, %23=x30, %24=x24)
@[expose] def decompress_ir_567 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0xffffffffffffffff#64) [],  -- %25
      .pure .add64 [25, 0],  -- %26
      .load .B8 false false 0,  -- %27
      .pure (.const64 0x1#64) [],  -- %28
      .pure .sub64 [27, 0],  -- %29
      .store .B8 27 2,  -- effect
      .pure (.const64 0x0#64) [],  -- %30
      .pure .or64 [0, 4],  -- %31
      .pure (.shl64Imm 2) [27],  -- %32
      .pure .add64 [29, 0],  -- %33
      .load .W32 true true 0,  -- %34
      .pure .sub64 [5, 0],  -- %35
      .pure .subFlags64 [6, 1]  -- %36
    ],
    term := .condBr (.flags .GT 0) 567 [10, 7, 5, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12] 568 [2, 32, 31, 33, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12] }

theorem decompress_blk567_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_567 decompress_blk_567 = true := by
  decide +kernel

theorem decompress_blk567_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 567 decompress_blk_567 == some decompress_ir_567) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_568 : List (BitVec 8) :=
  [0xed#8, 0x03#8, 0x0f#8, 0x2a#8]

@[expose] def decompress_blk_568 : FnMachBlock :=
  { startOff := 14560,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 13#5) (.xzr) (.gpr 15#5) .LSL 0 }
    ],
    term := none }

-- Block 568 (%0=x15, %1=x12, %2=x0, %3=x10, %4=x9, %5=x8, %6=x21, %7=x19, %8=x27, %9=x3, %10=x4, %11=x18, %12=x26, %13=x25, %14=x1, %15=x2, %16=x23, %17=x5, %18=x7, %19=x22, %20=x6, %21=x30, %22=x24)
@[expose] def decompress_ir_568 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %23
      .pure .trunc64to32 [23],  -- %24
      .pure .or32 [1, 0],  -- %25
      .pure .zext32to64 [0]  -- %26
    ],
    term := .jump 569 [25, 0, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk568_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_568 decompress_blk_568 = true := by
  decide +kernel

theorem decompress_blk568_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 568 decompress_blk_568 == some decompress_ir_568) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_569 : List (BitVec 8) :=
  [0x8e#8, 0xf5#8, 0x7e#8, 0xd3#8, 0x8b#8, 0xd1#8, 0x83#8, 0x52#8, 0xad#8, 0x05#8, 0x00#8, 0x11#8, 0x0f#8, 0x00#8, 0x0b#8, 0x8b#8, 0x8b#8, 0x05#8, 0x00#8, 0x91#8, 0xcc#8, 0x01#8, 0x0f#8, 0x8b#8, 0x4d#8, 0x69#8, 0x2e#8, 0xb8#8]

@[expose] def decompress_blk_569 : FnMachBlock :=
  { startOff := 14564,
    insts := [
      { inst := .bitfield .W64 .UBFM (.gpr 14#5) (.gpr 12#5) 62 61 },
      { inst := .moveWide .W32 .MOVZ (.gpr 11#5) 0x1e8c#16 0 },
      { inst := .addSubImm .W32 .ADD (.gpr 13#5) (.gpr 13#5) 1#12 false },
      { inst := .addSubShift .W64 .ADD (.gpr 15#5) (.gpr 0#5) (.gpr 11#5) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 11#5) (.gpr 12#5) 1#12 false },
      { inst := .addSubShift .W64 .ADD (.gpr 12#5) (.gpr 14#5) (.gpr 15#5) .LSL 0 },
      { inst := .str .W32 (.gpr 13#5) (.RegOffset (.gpr 10#5) (.gpr 14#5) .UXTX 0) }
    ],
    term := none }

-- Block 569 (%0=x12, %1=x13, %2=x0, %3=x10, %4=x9, %5=x8, %6=x21, %7=x19, %8=x27, %9=x3, %10=x4, %11=x18, %12=x26, %13=x25, %14=x1, %15=x2, %16=x23, %17=x5, %18=x7, %19=x22, %20=x6, %21=x30, %22=x24)
@[expose] def decompress_ir_569 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.shl64Imm 2) [22],  -- %23
      .pure (.const32 0x1e8c#32) [],  -- %24
      .pure .trunc64to32 [23],  -- %25
      .pure (.const32 0x1#32) [],  -- %26
      .pure .add32 [1, 0],  -- %27
      .pure .zext32to64 [3],  -- %28
      .pure .add64 [26, 0],  -- %29
      .pure (.const64 0x1#64) [],  -- %30
      .pure .add64 [30, 0],  -- %31
      .pure .add64 [8, 2],  -- %32
      .pure .add64 [29, 9],  -- %33
      .store .W32 0 6  -- effect
    ],
    term := .jump 570 [1, 2, 29, 30, 28, 27, 26, 31, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11] }

theorem decompress_blk569_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_569 decompress_blk_569 = true := by
  decide +kernel

theorem decompress_blk569_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 569 decompress_blk_569 == some decompress_ir_569) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_570 : List (BitVec 8) :=
  [0x8d#8, 0x01#8, 0x80#8, 0xb9#8, 0x6b#8, 0x05#8, 0x00#8, 0xd1#8, 0x7f#8, 0x05#8, 0x00#8, 0xf1#8, 0xad#8, 0x05#8, 0x00#8, 0xd1#8, 0x8d#8, 0x01#8, 0x00#8, 0xb9#8, 0x8e#8, 0xcd#8, 0x9f#8, 0xb8#8, 0x2e#8, 0x01#8, 0x0e#8, 0x8b#8, 0xce#8, 0x3d#8, 0x40#8, 0x39#8, 0x2e#8, 0x69#8, 0x2d#8, 0x38#8, 0xe8#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_570 : FnMachBlock :=
  { startOff := 14592,
    insts := [
      { inst := .ldr .W64 .W32 true (.gpr 13#5) (.Offset (.gpr 12#5) 0x0#64) },
      { inst := .addSubImm .W64 .SUB (.gpr 11#5) (.gpr 11#5) 1#12 false },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 11#5) 1#12 false },
      { inst := .addSubImm .W64 .SUB (.gpr 13#5) (.gpr 13#5) 1#12 false },
      { inst := .str .W32 (.gpr 13#5) (.Offset (.gpr 12#5) 0x0#64) },
      { inst := .ldr .W64 .W32 true (.gpr 14#5) (.PreIndex (.gpr 12#5) 0xfffffffffffffffc#64) },
      { inst := .addSubShift .W64 .ADD (.gpr 14#5) (.gpr 9#5) (.gpr 14#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 14#5) (.Offset (.gpr 14#5) 0xf#64) },
      { inst := .str .B8 (.gpr 14#5) (.RegOffset (.gpr 9#5) (.gpr 13#5) .UXTX 0) }
    ],
    term := some { inst := .bCond .HI 0xffffffffffffffdc#64 } }

-- Block 570 (%0=x12, %1=x11, %2=x9, %3=x10, %4=x8, %5=x21, %6=x19, %7=x0, %8=x27, %9=x3, %10=x4, %11=x18, %12=x26, %13=x25, %14=x1, %15=x2, %16=x23, %17=x5, %18=x7, %19=x22, %20=x6, %21=x30, %22=x24)
@[expose] def decompress_ir_570 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .W32 true true 22,  -- %23
      .pure (.const64 0x1#64) [],  -- %24
      .pure .sub64 [23, 0],  -- %25
      .pure (.const64 0x1#64) [],  -- %26
      .pure .sub64 [1, 0],  -- %27
      .pure .subFlags64 [2, 1],  -- %28
      .pure (.const64 0x1#64) [],  -- %29
      .pure .sub64 [6, 0],  -- %30
      .pure .trunc64to32 [0],  -- %31
      .store .W32 31 0,  -- effect
      .pure (.const64 0xfffffffffffffffc#64) [],  -- %32
      .pure .add64 [32, 0],  -- %33
      .load .W32 true true 0,  -- %34
      .pure .add64 [32, 0],  -- %35
      .pure (.const64 0xf#64) [],  -- %36
      .pure .add64 [1, 0],  -- %37
      .load .B8 false false 0,  -- %38
      .pure .add64 [36, 8],  -- %39
      .store .B8 0 1  -- effect
    ],
    term := .condBr (.flags .HI 11) 570 [6, 14, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17] 571 [36, 37, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17] }

theorem decompress_blk570_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_570 decompress_blk_570 = true := by
  decide +kernel

theorem decompress_blk570_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 570 decompress_blk_570 == some decompress_ir_570) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_571 : List (BitVec 8) :=
  [0x4b#8, 0x01#8, 0x80#8, 0xb9#8, 0x6b#8, 0x05#8, 0x00#8, 0xd1#8, 0x4b#8, 0x01#8, 0x00#8, 0xb9#8, 0x28#8, 0x69#8, 0x2b#8, 0x38#8, 0x4a#8, 0x01#8, 0x40#8, 0xb9#8, 0x6a#8, 0x09#8, 0x00#8, 0x35#8]

@[expose] def decompress_blk_571 : FnMachBlock :=
  { startOff := 14632,
    insts := [
      { inst := .ldr .W64 .W32 true (.gpr 11#5) (.Offset (.gpr 10#5) 0x0#64) },
      { inst := .addSubImm .W64 .SUB (.gpr 11#5) (.gpr 11#5) 1#12 false },
      { inst := .str .W32 (.gpr 11#5) (.Offset (.gpr 10#5) 0x0#64) },
      { inst := .str .B8 (.gpr 8#5) (.RegOffset (.gpr 9#5) (.gpr 11#5) .UXTX 0) },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 10#5) 0x0#64) }
    ],
    term := some { inst := .cbz .W32 true (.gpr 10#5) 0x12c#64 } }

-- Block 571 (%0=x10, %1=x9, %2=x8, %3=x21, %4=x19, %5=x0, %6=x27, %7=x3, %8=x4, %9=x18, %10=x26, %11=x25, %12=x1, %13=x2, %14=x23, %15=x5, %16=x7, %17=x22, %18=x6, %19=x30, %20=x24)
@[expose] def decompress_ir_571 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .W32 true true 20,  -- %21
      .pure (.const64 0x1#64) [],  -- %22
      .pure .sub64 [1, 0],  -- %23
      .pure .trunc64to32 [0],  -- %24
      .store .W32 24 0,  -- effect
      .pure .add64 [23, 1],  -- %25
      .pure .trunc64to32 [23],  -- %26
      .store .B8 1 0,  -- effect
      .load .W32 false false 26  -- %27
    ],
    term := .condBr (.neZero32 0) 574 [24, 23, 22, 25, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7] 572 [22, 26, 24, 23, 25, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7] }

theorem decompress_blk571_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_571 decompress_blk_571 = true := by
  decide +kernel

theorem decompress_blk571_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 571 decompress_blk_571 == some decompress_ir_571) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_572 : List (BitVec 8) :=
  [0x0b#8, 0xd9#8, 0x83#8, 0x52#8, 0x6c#8, 0xd1#8, 0x83#8, 0x52#8, 0xea#8, 0x03#8, 0x1f#8, 0xaa#8, 0x0b#8, 0x00#8, 0x0b#8, 0x8b#8, 0x0c#8, 0x00#8, 0x0c#8, 0x8b#8]

@[expose] def decompress_blk_572 : FnMachBlock :=
  { startOff := 14656,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 11#5) 0x1ec8#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 12#5) 0x1e8b#16 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 10#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 11#5) (.gpr 0#5) (.gpr 11#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 12#5) (.gpr 0#5) (.gpr 12#5) .LSL 0 }
    ],
    term := none }

-- Block 572 (%0=x0, %1=x9, %2=x21, %3=x19, %4=x8, %5=x27, %6=x3, %7=x4, %8=x18, %9=x26, %10=x25, %11=x1, %12=x2, %13=x23, %14=x5, %15=x7, %16=x22, %17=x6, %18=x30, %19=x24)
@[expose] def decompress_ir_572 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x1ec8#32) [],  -- %20
      .pure (.const32 0x1e8b#32) [],  -- %21
      .pure (.const64 0x0#64) [],  -- %22
      .pure (.const64 0x0#64) [],  -- %23
      .pure .or64 [1, 0],  -- %24
      .pure .zext32to64 [4],  -- %25
      .pure .add64 [25, 0],  -- %26
      .pure .zext32to64 [5],  -- %27
      .pure .add64 [27, 0]  -- %28
    ],
    term := .jump 573 [2, 4, 27, 0, 26, 25, 28, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9] }

theorem decompress_blk572_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_572 decompress_blk_572 = true := by
  decide +kernel

theorem decompress_blk572_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 572 decompress_blk_572 == some decompress_ir_572) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_573 : List (BitVec 8) :=
  [0x6d#8, 0x01#8, 0x80#8, 0xb9#8, 0x4f#8, 0xc1#8, 0x3f#8, 0x11#8, 0x2d#8, 0x01#8, 0x0d#8, 0x8b#8, 0xae#8, 0x3d#8, 0x40#8, 0x39#8, 0x8d#8, 0x01#8, 0x0a#8, 0x8b#8, 0x4a#8, 0x41#8, 0x00#8, 0xd1#8, 0x5f#8, 0x01#8, 0x04#8, 0xb1#8, 0xae#8, 0x01#8, 0x00#8, 0x39#8, 0x6e#8, 0x01#8, 0x80#8, 0xb9#8, 0x2e#8, 0x01#8, 0x0e#8, 0x8b#8, 0xce#8, 0x39#8, 0x40#8, 0x39#8, 0xae#8, 0xf1#8, 0x1f#8, 0x38#8, 0x6e#8, 0x01#8, 0x80#8, 0xb9#8, 0x2e#8, 0x01#8, 0x0e#8, 0x8b#8, 0xce#8, 0x35#8, 0x40#8, 0x39#8, 0xae#8, 0xe1#8, 0x1f#8, 0x38#8, 0x6e#8, 0x01#8, 0x80#8, 0xb9#8, 0x2e#8, 0x01#8, 0x0e#8, 0x8b#8, 0xce#8, 0x31#8, 0x40#8, 0x39#8, 0xae#8, 0xd1#8, 0x1f#8, 0x38#8, 0x6e#8, 0x01#8, 0x80#8, 0xb9#8, 0x2e#8, 0x01#8, 0x0e#8, 0x8b#8, 0xce#8, 0x2d#8, 0x40#8, 0x39#8, 0xae#8, 0xc1#8, 0x1f#8, 0x38#8, 0x6e#8, 0x01#8, 0x80#8, 0xb9#8, 0x2e#8, 0x01#8, 0x0e#8, 0x8b#8, 0xce#8, 0x29#8, 0x40#8, 0x39#8, 0xae#8, 0xb1#8, 0x1f#8, 0x38#8, 0x6e#8, 0x01#8, 0x80#8, 0xb9#8, 0x2e#8, 0x01#8, 0x0e#8, 0x8b#8, 0xce#8, 0x25#8, 0x40#8, 0x39#8, 0xae#8, 0xa1#8, 0x1f#8, 0x38#8, 0x6e#8, 0x01#8, 0x80#8, 0xb9#8, 0x2e#8, 0x01#8, 0x0e#8, 0x8b#8, 0xce#8, 0x21#8, 0x40#8, 0x39#8, 0xae#8, 0x91#8, 0x1f#8, 0x38#8, 0x6e#8, 0x01#8, 0x80#8, 0xb9#8, 0x2e#8, 0x01#8, 0x0e#8, 0x8b#8, 0xce#8, 0x1d#8, 0x40#8, 0x39#8, 0xae#8, 0x81#8, 0x1f#8, 0x38#8, 0x6e#8, 0x01#8, 0x80#8, 0xb9#8, 0x2e#8, 0x01#8, 0x0e#8, 0x8b#8, 0xce#8, 0x19#8, 0x40#8, 0x39#8, 0xae#8, 0x71#8, 0x1f#8, 0x38#8, 0x6e#8, 0x01#8, 0x80#8, 0xb9#8, 0x2e#8, 0x01#8, 0x0e#8, 0x8b#8, 0xce#8, 0x15#8, 0x40#8, 0x39#8, 0xae#8, 0x61#8, 0x1f#8, 0x38#8, 0x6e#8, 0x01#8, 0x80#8, 0xb9#8, 0x2e#8, 0x01#8, 0x0e#8, 0x8b#8, 0xce#8, 0x11#8, 0x40#8, 0x39#8, 0xae#8, 0x51#8, 0x1f#8, 0x38#8, 0x6e#8, 0x01#8, 0x80#8, 0xb9#8, 0x2e#8, 0x01#8, 0x0e#8, 0x8b#8, 0xce#8, 0x0d#8, 0x40#8, 0x39#8, 0xae#8, 0x41#8, 0x1f#8, 0x38#8, 0x6e#8, 0x01#8, 0x80#8, 0xb9#8, 0x2e#8, 0x01#8, 0x0e#8, 0x8b#8, 0xce#8, 0x09#8, 0x40#8, 0x39#8, 0xae#8, 0x31#8, 0x1f#8, 0x38#8, 0x6e#8, 0x01#8, 0x80#8, 0xb9#8, 0x2e#8, 0x01#8, 0x0e#8, 0x8b#8, 0xce#8, 0x05#8, 0x40#8, 0x39#8, 0xae#8, 0x21#8, 0x1f#8, 0x38#8, 0x6e#8, 0x01#8, 0x80#8, 0xb9#8, 0x2e#8, 0x69#8, 0x6e#8, 0x38#8, 0xae#8, 0x11#8, 0x1f#8, 0x38#8, 0x6f#8, 0xc5#8, 0x1f#8, 0xb8#8, 0x81#8, 0xf7#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_573 : FnMachBlock :=
  { startOff := 14676,
    insts := [
      { inst := .ldr .W64 .W32 true (.gpr 13#5) (.Offset (.gpr 11#5) 0x0#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 15#5) (.gpr 10#5) 4080#12 false },
      { inst := .addSubShift .W64 .ADD (.gpr 13#5) (.gpr 9#5) (.gpr 13#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 14#5) (.Offset (.gpr 13#5) 0xf#64) },
      { inst := .addSubShift .W64 .ADD (.gpr 13#5) (.gpr 12#5) (.gpr 10#5) .LSL 0 },
      { inst := .addSubImm .W64 .SUB (.gpr 10#5) (.gpr 10#5) 16#12 false },
      { inst := .addSubImm .W64 .ADDS (.xzr) (.gpr 10#5) 256#12 false },
      { inst := .str .B8 (.gpr 14#5) (.Offset (.gpr 13#5) 0x0#64) },
      { inst := .ldr .W64 .W32 true (.gpr 14#5) (.Offset (.gpr 11#5) 0x0#64) },
      { inst := .addSubShift .W64 .ADD (.gpr 14#5) (.gpr 9#5) (.gpr 14#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 14#5) (.Offset (.gpr 14#5) 0xe#64) },
      { inst := .str .B8 (.gpr 14#5) (.UnscaledOffset (.gpr 13#5) 0xffffffffffffffff#64) },
      { inst := .ldr .W64 .W32 true (.gpr 14#5) (.Offset (.gpr 11#5) 0x0#64) },
      { inst := .addSubShift .W64 .ADD (.gpr 14#5) (.gpr 9#5) (.gpr 14#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 14#5) (.Offset (.gpr 14#5) 0xd#64) },
      { inst := .str .B8 (.gpr 14#5) (.UnscaledOffset (.gpr 13#5) 0xfffffffffffffffe#64) },
      { inst := .ldr .W64 .W32 true (.gpr 14#5) (.Offset (.gpr 11#5) 0x0#64) },
      { inst := .addSubShift .W64 .ADD (.gpr 14#5) (.gpr 9#5) (.gpr 14#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 14#5) (.Offset (.gpr 14#5) 0xc#64) },
      { inst := .str .B8 (.gpr 14#5) (.UnscaledOffset (.gpr 13#5) 0xfffffffffffffffd#64) },
      { inst := .ldr .W64 .W32 true (.gpr 14#5) (.Offset (.gpr 11#5) 0x0#64) },
      { inst := .addSubShift .W64 .ADD (.gpr 14#5) (.gpr 9#5) (.gpr 14#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 14#5) (.Offset (.gpr 14#5) 0xb#64) },
      { inst := .str .B8 (.gpr 14#5) (.UnscaledOffset (.gpr 13#5) 0xfffffffffffffffc#64) },
      { inst := .ldr .W64 .W32 true (.gpr 14#5) (.Offset (.gpr 11#5) 0x0#64) },
      { inst := .addSubShift .W64 .ADD (.gpr 14#5) (.gpr 9#5) (.gpr 14#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 14#5) (.Offset (.gpr 14#5) 0xa#64) },
      { inst := .str .B8 (.gpr 14#5) (.UnscaledOffset (.gpr 13#5) 0xfffffffffffffffb#64) },
      { inst := .ldr .W64 .W32 true (.gpr 14#5) (.Offset (.gpr 11#5) 0x0#64) },
      { inst := .addSubShift .W64 .ADD (.gpr 14#5) (.gpr 9#5) (.gpr 14#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 14#5) (.Offset (.gpr 14#5) 0x9#64) },
      { inst := .str .B8 (.gpr 14#5) (.UnscaledOffset (.gpr 13#5) 0xfffffffffffffffa#64) },
      { inst := .ldr .W64 .W32 true (.gpr 14#5) (.Offset (.gpr 11#5) 0x0#64) },
      { inst := .addSubShift .W64 .ADD (.gpr 14#5) (.gpr 9#5) (.gpr 14#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 14#5) (.Offset (.gpr 14#5) 0x8#64) },
      { inst := .str .B8 (.gpr 14#5) (.UnscaledOffset (.gpr 13#5) 0xfffffffffffffff9#64) },
      { inst := .ldr .W64 .W32 true (.gpr 14#5) (.Offset (.gpr 11#5) 0x0#64) },
      { inst := .addSubShift .W64 .ADD (.gpr 14#5) (.gpr 9#5) (.gpr 14#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 14#5) (.Offset (.gpr 14#5) 0x7#64) },
      { inst := .str .B8 (.gpr 14#5) (.UnscaledOffset (.gpr 13#5) 0xfffffffffffffff8#64) },
      { inst := .ldr .W64 .W32 true (.gpr 14#5) (.Offset (.gpr 11#5) 0x0#64) },
      { inst := .addSubShift .W64 .ADD (.gpr 14#5) (.gpr 9#5) (.gpr 14#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 14#5) (.Offset (.gpr 14#5) 0x6#64) },
      { inst := .str .B8 (.gpr 14#5) (.UnscaledOffset (.gpr 13#5) 0xfffffffffffffff7#64) },
      { inst := .ldr .W64 .W32 true (.gpr 14#5) (.Offset (.gpr 11#5) 0x0#64) },
      { inst := .addSubShift .W64 .ADD (.gpr 14#5) (.gpr 9#5) (.gpr 14#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 14#5) (.Offset (.gpr 14#5) 0x5#64) },
      { inst := .str .B8 (.gpr 14#5) (.UnscaledOffset (.gpr 13#5) 0xfffffffffffffff6#64) },
      { inst := .ldr .W64 .W32 true (.gpr 14#5) (.Offset (.gpr 11#5) 0x0#64) },
      { inst := .addSubShift .W64 .ADD (.gpr 14#5) (.gpr 9#5) (.gpr 14#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 14#5) (.Offset (.gpr 14#5) 0x4#64) },
      { inst := .str .B8 (.gpr 14#5) (.UnscaledOffset (.gpr 13#5) 0xfffffffffffffff5#64) },
      { inst := .ldr .W64 .W32 true (.gpr 14#5) (.Offset (.gpr 11#5) 0x0#64) },
      { inst := .addSubShift .W64 .ADD (.gpr 14#5) (.gpr 9#5) (.gpr 14#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 14#5) (.Offset (.gpr 14#5) 0x3#64) },
      { inst := .str .B8 (.gpr 14#5) (.UnscaledOffset (.gpr 13#5) 0xfffffffffffffff4#64) },
      { inst := .ldr .W64 .W32 true (.gpr 14#5) (.Offset (.gpr 11#5) 0x0#64) },
      { inst := .addSubShift .W64 .ADD (.gpr 14#5) (.gpr 9#5) (.gpr 14#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 14#5) (.Offset (.gpr 14#5) 0x2#64) },
      { inst := .str .B8 (.gpr 14#5) (.UnscaledOffset (.gpr 13#5) 0xfffffffffffffff3#64) },
      { inst := .ldr .W64 .W32 true (.gpr 14#5) (.Offset (.gpr 11#5) 0x0#64) },
      { inst := .addSubShift .W64 .ADD (.gpr 14#5) (.gpr 9#5) (.gpr 14#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 14#5) (.Offset (.gpr 14#5) 0x1#64) },
      { inst := .str .B8 (.gpr 14#5) (.UnscaledOffset (.gpr 13#5) 0xfffffffffffffff2#64) },
      { inst := .ldr .W64 .W32 true (.gpr 14#5) (.Offset (.gpr 11#5) 0x0#64) },
      { inst := .ldr .W32 .B8 false (.gpr 14#5) (.RegOffset (.gpr 9#5) (.gpr 14#5) .UXTX 0) },
      { inst := .str .B8 (.gpr 14#5) (.UnscaledOffset (.gpr 13#5) 0xfffffffffffffff1#64) },
      { inst := .str .W32 (.gpr 15#5) (.PostIndex (.gpr 11#5) 0xfffffffffffffffc#64) }
    ],
    term := some { inst := .bCond .NE 0xfffffffffffffef0#64 } }

-- Block 573 (%0=x11, %1=x10, %2=x9, %3=x12, %4=x21, %5=x19, %6=x0, %7=x8, %8=x27, %9=x3, %10=x4, %11=x18, %12=x26, %13=x25, %14=x1, %15=x2, %16=x23, %17=x5, %18=x7, %19=x22, %20=x6, %21=x30, %22=x24)
@[expose] def decompress_ir_573 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .W32 true true 22,  -- %23
      .pure .trunc64to32 [22],  -- %24
      .pure (.const32 0xff0#32) [],  -- %25
      .pure .add32 [1, 0],  -- %26
      .pure .add64 [24, 3],  -- %27
      .pure (.const64 0xf#64) [],  -- %28
      .pure .add64 [1, 0],  -- %29
      .load .B8 false false 0,  -- %30
      .pure .add64 [27, 29],  -- %31
      .pure (.const64 0x10#64) [],  -- %32
      .pure .sub64 [31, 0],  -- %33
      .pure (.const64 0x100#64) [],  -- %34
      .pure .add64 [1, 0],  -- %35
      .pure .addFlags64 [2, 1],  -- %36
      .store .B8 5 6,  -- effect
      .load .W32 true true 36,  -- %37
      .pure .add64 [35, 0],  -- %38
      .pure (.const64 0xe#64) [],  -- %39
      .pure .add64 [1, 0],  -- %40
      .load .B8 false false 0,  -- %41
      .pure (.const64 0xffffffffffffffff#64) [],  -- %42
      .pure .add64 [11, 0],  -- %43
      .store .B8 0 2,  -- effect
      .load .W32 true true 43,  -- %44
      .pure .add64 [42, 0],  -- %45
      .pure (.const64 0xd#64) [],  -- %46
      .pure .add64 [1, 0],  -- %47
      .load .B8 false false 0,  -- %48
      .pure (.const64 0xfffffffffffffffe#64) [],  -- %49
      .pure .add64 [18, 0],  -- %50
      .store .B8 0 2,  -- effect
      .load .W32 true true 50,  -- %51
      .pure .add64 [49, 0],  -- %52
      .pure (.const64 0xc#64) [],  -- %53
      .pure .add64 [1, 0],  -- %54
      .load .B8 false false 0,  -- %55
      .pure (.const64 0xfffffffffffffffd#64) [],  -- %56
      .pure .add64 [25, 0],  -- %57
      .store .B8 0 2,  -- effect
      .load .W32 true true 57,  -- %58
      .pure .add64 [56, 0],  -- %59
      .pure (.const64 0xb#64) [],  -- %60
      .pure .add64 [1, 0],  -- %61
      .load .B8 false false 0,  -- %62
      .pure (.const64 0xfffffffffffffffc#64) [],  -- %63
      .pure .add64 [32, 0],  -- %64
      .store .B8 0 2,  -- effect
      .load .W32 true true 64,  -- %65
      .pure .add64 [63, 0],  -- %66
      .pure (.const64 0xa#64) [],  -- %67
      .pure .add64 [1, 0],  -- %68
      .load .B8 false false 0,  -- %69
      .pure (.const64 0xfffffffffffffffb#64) [],  -- %70
      .pure .add64 [39, 0],  -- %71
      .store .B8 0 2,  -- effect
      .load .W32 true true 71,  -- %72
      .pure .add64 [70, 0],  -- %73
      .pure (.const64 0x9#64) [],  -- %74
      .pure .add64 [1, 0],  -- %75
      .load .B8 false false 0,  -- %76
      .pure (.const64 0xfffffffffffffffa#64) [],  -- %77
      .pure .add64 [46, 0],  -- %78
      .store .B8 0 2,  -- effect
      .load .W32 true true 78,  -- %79
      .pure .add64 [77, 0],  -- %80
      .pure (.const64 0x8#64) [],  -- %81
      .pure .add64 [1, 0],  -- %82
      .load .B8 false false 0,  -- %83
      .pure (.const64 0xfffffffffffffff9#64) [],  -- %84
      .pure .add64 [53, 0],  -- %85
      .store .B8 0 2,  -- effect
      .load .W32 true true 85,  -- %86
      .pure .add64 [84, 0],  -- %87
      .pure (.const64 0x7#64) [],  -- %88
      .pure .add64 [1, 0],  -- %89
      .load .B8 false false 0,  -- %90
      .pure (.const64 0xfffffffffffffff8#64) [],  -- %91
      .pure .add64 [60, 0],  -- %92
      .store .B8 0 2,  -- effect
      .load .W32 true true 92,  -- %93
      .pure .add64 [91, 0],  -- %94
      .pure (.const64 0x6#64) [],  -- %95
      .pure .add64 [1, 0],  -- %96
      .load .B8 false false 0,  -- %97
      .pure (.const64 0xfffffffffffffff7#64) [],  -- %98
      .pure .add64 [67, 0],  -- %99
      .store .B8 0 2,  -- effect
      .load .W32 true true 99,  -- %100
      .pure .add64 [98, 0],  -- %101
      .pure (.const64 0x5#64) [],  -- %102
      .pure .add64 [1, 0],  -- %103
      .load .B8 false false 0,  -- %104
      .pure (.const64 0xfffffffffffffff6#64) [],  -- %105
      .pure .add64 [74, 0],  -- %106
      .store .B8 0 2,  -- effect
      .load .W32 true true 106,  -- %107
      .pure .add64 [105, 0],  -- %108
      .pure (.const64 0x4#64) [],  -- %109
      .pure .add64 [1, 0],  -- %110
      .load .B8 false false 0,  -- %111
      .pure (.const64 0xfffffffffffffff5#64) [],  -- %112
      .pure .add64 [81, 0],  -- %113
      .store .B8 0 2,  -- effect
      .load .W32 true true 113,  -- %114
      .pure .add64 [112, 0],  -- %115
      .pure (.const64 0x3#64) [],  -- %116
      .pure .add64 [1, 0],  -- %117
      .load .B8 false false 0,  -- %118
      .pure (.const64 0xfffffffffffffff4#64) [],  -- %119
      .pure .add64 [88, 0],  -- %120
      .store .B8 0 2,  -- effect
      .load .W32 true true 120,  -- %121
      .pure .add64 [119, 0],  -- %122
      .pure (.const64 0x2#64) [],  -- %123
      .pure .add64 [1, 0],  -- %124
      .load .B8 false false 0,  -- %125
      .pure (.const64 0xfffffffffffffff3#64) [],  -- %126
      .pure .add64 [95, 0],  -- %127
      .store .B8 0 2,  -- effect
      .load .W32 true true 127,  -- %128
      .pure .add64 [126, 0],  -- %129
      .pure (.const64 0x1#64) [],  -- %130
      .pure .add64 [1, 0],  -- %131
      .load .B8 false false 0,  -- %132
      .pure (.const64 0xfffffffffffffff2#64) [],  -- %133
      .pure .add64 [102, 0],  -- %134
      .store .B8 0 2,  -- effect
      .load .W32 true true 134,  -- %135
      .pure .add64 [133, 0],  -- %136
      .load .B8 false false 0,  -- %137
      .pure (.const64 0xfffffffffffffff1#64) [],  -- %138
      .pure .add64 [107, 0],  -- %139
      .store .B8 0 2,  -- effect
      .pure (.const64 0xfffffffffffffffc#64) [],  -- %140
      .pure .add64 [140, 0],  -- %141
      .store .W32 141 115  -- effect
    ],
    term := .condBr (.flags .NE 105) 573 [0, 108, 139, 138, 137, 136, 135, 134, 133, 132, 131, 130, 129, 128, 127, 126, 125, 124, 123, 122, 121, 120, 119] 574 [137, 136, 135, 134, 133, 132, 131, 130, 129, 128, 127, 126, 125, 124, 123, 122, 121, 120, 119] }

theorem decompress_blk573_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_573 decompress_blk_573 = true := by
  decide +kernel

theorem decompress_blk573_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 573 decompress_blk_573 == some decompress_ir_573) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_574 : List (BitVec 8) :=
  [0xee#8, 0x03#8, 0x15#8, 0xaa#8, 0xf0#8, 0x03#8, 0x13#8, 0x2a#8, 0x08#8, 0x40#8, 0x28#8, 0x8b#8, 0x0b#8, 0xb0#8, 0x40#8, 0x39#8, 0xf1#8, 0x03#8, 0x1b#8, 0x2a#8, 0x08#8, 0x31#8, 0x76#8, 0x39#8, 0x09#8, 0x08#8, 0x08#8, 0x8b#8, 0x2a#8, 0x45#8, 0x40#8, 0xb9#8, 0x4a#8, 0x05#8, 0x00#8, 0x11#8, 0x2a#8, 0x45#8, 0x00#8, 0xb9#8, 0xea#8, 0x03#8, 0x03#8, 0x2a#8, 0x0b#8, 0x04#8, 0x00#8, 0x34#8]

@[expose] def decompress_blk_574 : FnMachBlock :=
  { startOff := 14952,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 14#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 16#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .addSubExt .W64 .ADD (.gpr 8#5) (.gpr 0#5) (.gpr 8#5) .UXTW 0 },
      { inst := .ldr .W32 .B8 false (.gpr 11#5) (.Offset (.gpr 0#5) 0x2c#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 17#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.Offset (.gpr 8#5) 0xd8c#64) },
      { inst := .addSubShift .W64 .ADD (.gpr 9#5) (.gpr 0#5) (.gpr 8#5) .LSL 2 },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 9#5) 0x44#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 10#5) (.gpr 10#5) 1#12 false },
      { inst := .str .W32 (.gpr 10#5) (.Offset (.gpr 9#5) 0x44#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 10#5) (.xzr) (.gpr 3#5) .LSL 0 }
    ],
    term := some { inst := .cbz .W32 false (.gpr 11#5) 0x80#64 } }

-- Block 574 (%0=x21, %1=x19, %2=x0, %3=x8, %4=x27, %5=x3, %6=x4, %7=x18, %8=x26, %9=x25, %10=x1, %11=x2, %12=x23, %13=x5, %14=x7, %15=x22, %16=x6, %17=x30, %18=x24)
@[expose] def decompress_ir_574 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %19
      .pure .or64 [0, 19],  -- %20
      .pure (.const32 0x0#32) [],  -- %21
      .pure .trunc64to32 [20],  -- %22
      .pure .or32 [1, 0],  -- %23
      .pure .trunc64to32 [20],  -- %24
      .pure .zext32to64 [0],  -- %25
      .pure .add64 [23, 0],  -- %26
      .pure (.const64 0x2c#64) [],  -- %27
      .pure .add64 [25, 0],  -- %28
      .load .B8 false false 0,  -- %29
      .pure (.const32 0x0#32) [],  -- %30
      .pure .trunc64to32 [26],  -- %31
      .pure .or32 [1, 0],  -- %32
      .pure (.const64 0xd8c#64) [],  -- %33
      .pure .add64 [7, 0],  -- %34
      .load .B8 false false 0,  -- %35
      .pure .zext32to64 [0],  -- %36
      .pure (.shl64Imm 2) [0],  -- %37
      .pure .add64 [35, 0],  -- %38
      .pure (.const64 0x44#64) [],  -- %39
      .pure .add64 [1, 0],  -- %40
      .load .W32 false false 0,  -- %41
      .pure (.const32 0x1#32) [],  -- %42
      .pure .add32 [1, 0],  -- %43
      .pure (.const64 0x44#64) [],  -- %44
      .pure .add64 [6, 0],  -- %45
      .store .W32 0 2,  -- effect
      .pure (.const32 0x0#32) [],  -- %46
      .pure .trunc64to32 [41],  -- %47
      .pure .or32 [1, 0],  -- %48
      .pure .zext32to64 [13],  -- %49
      .pure .zext32to64 [1],  -- %50
      .pure .zext32to64 [18],  -- %51
      .pure .zext32to64 [28],  -- %52
      .pure .zext32to64 [17],  -- %53
      .pure .zext32to64 [5],  -- %54
      .pure .zext32to64 [22],  -- %55
      .pure .zext32to64 [32]  -- %56
    ],
    term := .condBr (.eqZero32 27) 582 [54, 50, 7, 49, 48, 47, 46, 6, 45, 44, 43, 42, 41, 40, 39, 5, 4, 38, 36] 575 [54, 50, 3, 49, 48, 47, 46, 2, 45, 44, 43, 42, 41, 40, 39, 1, 0, 38, 36] }

theorem decompress_blk574_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_574 decompress_blk_574 = true := by
  decide +kernel

theorem decompress_blk574_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 574 decompress_blk_574 == some decompress_ir_574) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_575 : List (BitVec 8) :=
  [0x09#8, 0x2c#8, 0x46#8, 0xf9#8, 0x28#8, 0xd9#8, 0x24#8, 0x78#8, 0x1f#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_575 : FnMachBlock :=
  { startOff := 15000,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 0#5) 0xc58#64) },
      { inst := .str .H16 (.gpr 8#5) (.RegOffset (.gpr 9#5) (.gpr 4#5) .SXTW 1) }
    ],
    term := some { inst := .b 0x7c#64 } }

-- Block 575 (%0=x0, %1=x4, %2=x8, %3=x18, %4=x26, %5=x25, %6=x1, %7=x10, %8=x2, %9=x23, %10=x5, %11=x7, %12=x22, %13=x6, %14=x30, %15=x17, %16=x16, %17=x24, %18=x14)
@[expose] def decompress_ir_575 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0xc58#64) [],  -- %19
      .pure .add64 [19, 0],  -- %20
      .load .X64 false true 0,  -- %21
      .pure .trunc64to32 [20],  -- %22
      .pure .sext32to64 [0],  -- %23
      .pure (.shl64Imm 1) [0],  -- %24
      .pure .add64 [3, 0],  -- %25
      .pure .trunc64to32 [23],  -- %26
      .store .H16 1 0  -- effect
    ],
    term := .jump 583 [23, 22, 21, 25, 20, 19, 18, 17, 16, 15, 26, 14, 13, 12, 11, 10, 9, 8] }

theorem decompress_blk575_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_575 decompress_blk_575 = true := by
  decide +kernel

theorem decompress_blk575_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 575 decompress_blk_575 == some decompress_ir_575) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_576 : List (BitVec 8) :=
  [0x08#8, 0x8c#8, 0x9e#8, 0xb9#8, 0xe7#8, 0x03#8, 0x0b#8, 0x2a#8, 0x0c#8, 0xb0#8, 0x40#8, 0x39#8, 0xa3#8, 0x83#8, 0x5b#8, 0xb8#8, 0x08#8, 0x00#8, 0x08#8, 0x8b#8, 0x08#8, 0x31#8, 0x7a#8, 0x39#8, 0x08#8, 0x00#8, 0x08#8, 0x8b#8, 0x09#8, 0x31#8, 0x76#8, 0x39#8, 0x28#8, 0x06#8, 0x00#8, 0x11#8, 0x0a#8, 0x08#8, 0x09#8, 0x8b#8, 0x4b#8, 0x45#8, 0x40#8, 0xb9#8, 0x6b#8, 0x01#8, 0x08#8, 0x0b#8, 0x4b#8, 0x45#8, 0x00#8, 0xb9#8, 0x2c#8, 0x16#8, 0x00#8, 0x34#8]

@[expose] def decompress_blk_576 : FnMachBlock :=
  { startOff := 15012,
    insts := [
      { inst := .ldr .W64 .W32 true (.gpr 8#5) (.Offset (.gpr 0#5) 0x1e8c#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 7#5) (.xzr) (.gpr 11#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 12#5) (.Offset (.gpr 0#5) 0x2c#64) },
      { inst := .ldr .W32 .W32 false (.gpr 3#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffb8#64) },
      { inst := .addSubShift .W64 .ADD (.gpr 8#5) (.gpr 0#5) (.gpr 8#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.Offset (.gpr 8#5) 0xe8c#64) },
      { inst := .addSubShift .W64 .ADD (.gpr 8#5) (.gpr 0#5) (.gpr 8#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 9#5) (.Offset (.gpr 8#5) 0xd8c#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 17#5) 1#12 false },
      { inst := .addSubShift .W64 .ADD (.gpr 10#5) (.gpr 0#5) (.gpr 9#5) .LSL 2 },
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.gpr 10#5) 0x44#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 11#5) (.gpr 11#5) (.gpr 8#5) .LSL 0 },
      { inst := .str .W32 (.gpr 11#5) (.Offset (.gpr 10#5) 0x44#64) }
    ],
    term := some { inst := .cbz .W32 false (.gpr 12#5) 0x2c4#64 } }

-- Block 576 (%0=x0, %1=x11, %2=x17, %3=x26, %4=x4, %5=x5, %6=x28, %7=x23, %8=x19, %9=x13, %10=x21, %11=x18, %12=x22, %13=x6, %14=x30, %15=x20, %16=x15, %17=x2, %18=x16, %19=x27, %20=x24, %21=x14, %22=x1, %23=x25)
@[expose] def decompress_ir_576 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x1e8c#64) [],  -- %24
      .pure .add64 [24, 0],  -- %25
      .load .W32 true true 0,  -- %26
      .pure (.const32 0x0#32) [],  -- %27
      .pure .trunc64to32 [26],  -- %28
      .pure .or32 [1, 0],  -- %29
      .pure (.const64 0x2c#64) [],  -- %30
      .pure .add64 [30, 0],  -- %31
      .load .B8 false false 0,  -- %32
      .pure (.allocaAddr 0 136) [],  -- %33
      .pure (.const64 0xffffffffffffffb8#64) [],  -- %34
      .pure .add64 [1, 0],  -- %35
      .load .W32 false false 0,  -- %36
      .pure .add64 [36, 10],  -- %37
      .pure (.const64 0xe8c#64) [],  -- %38
      .pure .add64 [1, 0],  -- %39
      .load .B8 false false 0,  -- %40
      .pure .zext32to64 [0],  -- %41
      .pure .add64 [41, 0],  -- %42
      .pure (.const64 0xd8c#64) [],  -- %43
      .pure .add64 [1, 0],  -- %44
      .load .B8 false false 0,  -- %45
      .pure .trunc64to32 [43],  -- %46
      .pure (.const32 0x1#32) [],  -- %47
      .pure .add32 [1, 0],  -- %48
      .pure .zext32to64 [3],  -- %49
      .pure (.shl64Imm 2) [0],  -- %50
      .pure .add64 [50, 0],  -- %51
      .pure (.const64 0x44#64) [],  -- %52
      .pure .add64 [1, 0],  -- %53
      .load .W32 false false 0,  -- %54
      .pure .add32 [0, 6],  -- %55
      .pure (.const64 0x44#64) [],  -- %56
      .pure .add64 [5, 0],  -- %57
      .store .W32 0 2,  -- effect
      .pure .zext32to64 [9],  -- %58
      .pure .zext32to64 [29],  -- %59
      .pure .zext32to64 [14],  -- %60
      .pure .zext32to64 [24],  -- %61
      .pure .zext32to64 [13],  -- %62
      .pure .zext32to64 [33],  -- %63
      .pure .zext32to64 [18],  -- %64
      .pure .zext32to64 [28]  -- %65
    ],
    term := .condBr (.eqZero32 33) 603 [63, 62, 7, 61, 60, 59, 58, 57, 56, 55, 54, 65, 6, 5, 4, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42] 577 [63, 62, 3, 61, 60, 59, 58, 57, 56, 55, 54, 65, 2, 1, 0, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42] }

theorem decompress_blk576_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_576 decompress_blk_576 = true := by
  decide +kernel

theorem decompress_blk576_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 576 decompress_blk_576 == some decompress_ir_576) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_577 : List (BitVec 8) :=
  [0x71#8, 0x18#8, 0xf8#8, 0x37#8]

@[expose] def decompress_blk_577 : FnMachBlock :=
  { startOff := 15068,
    insts := [
    ],
    term := some { inst := .tbz .W32 true (.gpr 17#5) 31 0x30c#64 } }

-- Block 577 (%0=x17, %1=x26, %2=x8, %3=x4, %4=x5, %5=x28, %6=x23, %7=x19, %8=x13, %9=x21, %10=x18, %11=x0, %12=x7, %13=x9, %14=x3, %15=x22, %16=x6, %17=x30, %18=x20, %19=x15, %20=x2, %21=x16, %22=x27, %23=x24, %24=x14, %25=x1, %26=x25)
@[expose] def decompress_ir_577 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.bitOne64 26 31) 608 [25, 24, 23, 22, 20, 19, 18, 17, 16, 15, 21, 14, 12, 1, 0, 8, 4, 7, 2, 11, 10, 9, 6, 5, 3] 578 [22, 21, 24, 14, 18, 15, 13, 11, 10, 9, 8, 7, 19, 16, 6, 12, 17, 20, 5, 4, 3, 25, 2, 23, 0, 1] }

theorem decompress_blk577_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_577 decompress_blk_577 = true := by
  decide +kernel

theorem decompress_blk577_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 577 decompress_blk_577 == some decompress_ir_577) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_578 : List (BitVec 8) :=
  [0xbf#8, 0x00#8, 0x1c#8, 0x6b#8, 0xaa#8, 0x7c#8, 0x40#8, 0x93#8, 0xac#8, 0xc0#8, 0x9c#8, 0x1a#8, 0x8b#8, 0x7d#8, 0x40#8, 0x93#8, 0xe5#8, 0x03#8, 0x0c#8, 0x2a#8]

@[expose] def decompress_blk_578 : FnMachBlock :=
  { startOff := 15072,
    insts := [
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 5#5) (.gpr 28#5) .LSL 0 },
      { inst := .bitfield .W64 .SBFM (.gpr 10#5) (.gpr 5#5) 0 31 },
      { inst := .condSelect .W32 .CSEL (.gpr 12#5) (.gpr 5#5) (.gpr 28#5) .GT },
      { inst := .bitfield .W64 .SBFM (.gpr 11#5) (.gpr 12#5) 0 31 },
      { inst := .logicalShift .W32 .ORR (.gpr 5#5) (.xzr) (.gpr 12#5) .LSL 0 }
    ],
    term := none }

-- Block 578 (%0=x5, %1=x28, %2=x8, %3=x7, %4=x13, %5=x0, %6=x9, %7=x22, %8=x6, %9=x30, %10=x20, %11=x15, %12=x19, %13=x18, %14=x2, %15=x3, %16=x21, %17=x23, %18=x16, %19=x27, %20=x24, %21=x26, %22=x14, %23=x4, %24=x25, %25=x1)
@[expose] def decompress_ir_578 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [25],  -- %26
      .pure .trunc64to32 [25],  -- %27
      .pure .sub32 [1, 0],  -- %28
      .pure .subFlags32 [2, 1],  -- %29
      .pure (.sbfm64 0 31) [29],  -- %30
      .pure .trunc64to32 [30],  -- %31
      .pure .trunc64to32 [30],  -- %32
      .pure (.csel32 .GT) [1, 0, 3],  -- %33
      .pure .zext32to64 [0],  -- %34
      .pure (.sbfm64 0 31) [0],  -- %35
      .pure (.const32 0x0#32) [],  -- %36
      .pure .or32 [0, 3],  -- %37
      .pure .zext32to64 [0]  -- %38
    ],
    term := .jump 579 [3, 8, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 37, 0, 21, 20, 19, 18, 17, 16, 15, 14, 13] }

theorem decompress_blk578_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_578 decompress_blk_578 = true := by
  decide +kernel

theorem decompress_blk578_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 578 decompress_blk_578 == some decompress_ir_578) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_579 : List (BitVec 8) :=
  [0x7f#8, 0x01#8, 0x0a#8, 0xeb#8, 0xc0#8, 0x33#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_579 : FnMachBlock :=
  { startOff := 15092,
    insts := [
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 11#5) (.gpr 10#5) .LSL 0 }
    ],
    term := some { inst := .bCond .EQ 0x678#64 } }

-- Block 579 (%0=x11, %1=x10, %2=x8, %3=x7, %4=x13, %5=x0, %6=x9, %7=x22, %8=x6, %9=x30, %10=x20, %11=x15, %12=x19, %13=x18, %14=x2, %15=x3, %16=x21, %17=x28, %18=x5, %19=x23, %20=x16, %21=x27, %22=x24, %23=x26, %24=x14, %25=x4, %26=x25, %27=x1)
@[expose] def decompress_ir_579 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .sub64 [27, 26],  -- %28
      .pure .subFlags64 [28, 27]  -- %29
    ],
    term := .condBr (.flags .EQ 0) 641 [27, 26, 25, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2] 580 [24, 27, 28, 23, 29, 26, 25, 6, 4, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 5, 3, 2] }

theorem decompress_blk579_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_579 decompress_blk_579 = true := by
  decide +kernel

theorem decompress_blk579_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 579 decompress_blk_579 == some decompress_ir_579) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_580 : List (BitVec 8) :=
  [0x0c#8, 0x2c#8, 0x46#8, 0xf9#8, 0x08#8, 0x05#8, 0x00#8, 0x71#8, 0x89#8, 0x79#8, 0x2a#8, 0x78#8, 0x4a#8, 0x05#8, 0x00#8, 0x91#8, 0x4c#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_580 : FnMachBlock :=
  { startOff := 15100,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 12#5) (.Offset (.gpr 0#5) 0xc58#64) },
      { inst := .addSubImm .W32 .SUBS (.gpr 8#5) (.gpr 8#5) 1#12 false },
      { inst := .str .H16 (.gpr 9#5) (.RegOffset (.gpr 12#5) (.gpr 10#5) .UXTX 1) },
      { inst := .addSubImm .W64 .ADD (.gpr 10#5) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .bCond .GT 0xffffffffffffffe8#64 } }

-- Block 580 (%0=x0, %1=x8, %2=x10, %3=x9, %4=x11, %5=x7, %6=x13, %7=x26, %8=x4, %9=x22, %10=x6, %11=x30, %12=x20, %13=x15, %14=x19, %15=x18, %16=x2, %17=x3, %18=x21, %19=x28, %20=x5, %21=x23, %22=x16, %23=x27, %24=x24, %25=x14, %26=x25, %27=x1)
@[expose] def decompress_ir_580 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0xc58#64) [],  -- %28
      .pure .add64 [28, 0],  -- %29
      .load .X64 false true 0,  -- %30
      .pure .trunc64to32 [29],  -- %31
      .pure (.const32 0x1#32) [],  -- %32
      .pure .sub32 [1, 0],  -- %33
      .pure .subFlags32 [2, 1],  -- %34
      .pure (.shl64Imm 1) [32],  -- %35
      .pure .add64 [5, 0],  -- %36
      .pure .trunc64to32 [33],  -- %37
      .store .H16 1 0,  -- effect
      .pure (.const64 0x1#64) [],  -- %38
      .pure .add64 [36, 0],  -- %39
      .pure .zext32to64 [6],  -- %40
      .pure .zext32to64 [7]  -- %41
    ],
    term := .condBr (.flags .GT 7) 579 [37, 2, 1, 36, 35, 41, 38, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 34, 16, 33, 15, 14] 581 [34, 0, 33, 2, 20, 27, 35, 23, 26, 41, 22, 36, 24, 14, 15, 29, 18, 28, 16, 32, 31, 30, 25, 19, 17] }

theorem decompress_blk580_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_580 decompress_blk_580 = true := by
  decide +kernel

theorem decompress_blk580_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 580 decompress_blk_580 == some decompress_ir_580) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_581 : List (BitVec 8) :=
  [0xb1#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_581 : FnMachBlock :=
  { startOff := 15120,
    insts := [
    ],
    term := some { inst := .b 0x2c4#64 } }

-- Block 581 (%0=x26, %1=x8, %2=x4, %3=x10, %4=x23, %5=x19, %6=x13, %7=x21, %8=x18, %9=x0, %10=x28, %11=x7, %12=x3, %13=x1, %14=x25, %15=x20, %16=x27, %17=x15, %18=x14, %19=x22, %20=x6, %21=x30, %22=x2, %23=x16, %24=x24)
@[expose] def decompress_ir_581 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .jump 607 [24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] }

theorem decompress_blk581_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_581 decompress_blk_581 = true := by
  decide +kernel

theorem decompress_blk581_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 581 decompress_blk_581 == some decompress_ir_581) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_582 : List (BitVec 8) :=
  [0x09#8, 0x28#8, 0x46#8, 0xf9#8, 0x28#8, 0xd9#8, 0x24#8, 0xb8#8]

@[expose] def decompress_blk_582 : FnMachBlock :=
  { startOff := 15124,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 0#5) 0xc50#64) },
      { inst := .str .W32 (.gpr 8#5) (.RegOffset (.gpr 9#5) (.gpr 4#5) .SXTW 2) }
    ],
    term := none }

-- Block 582 (%0=x0, %1=x4, %2=x8, %3=x18, %4=x26, %5=x25, %6=x1, %7=x10, %8=x2, %9=x23, %10=x5, %11=x7, %12=x22, %13=x6, %14=x30, %15=x17, %16=x16, %17=x24, %18=x14)
@[expose] def decompress_ir_582 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0xc50#64) [],  -- %19
      .pure .add64 [19, 0],  -- %20
      .load .X64 false true 0,  -- %21
      .pure .trunc64to32 [20],  -- %22
      .pure .sext32to64 [0],  -- %23
      .pure (.shl64Imm 2) [0],  -- %24
      .pure .add64 [3, 0],  -- %25
      .pure .trunc64to32 [23],  -- %26
      .store .W32 1 0  -- effect
    ],
    term := .jump 583 [23, 22, 21, 25, 20, 19, 18, 17, 16, 15, 26, 14, 13, 12, 11, 10, 9, 8] }

theorem decompress_blk582_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_582 decompress_blk_582 = true := by
  decide +kernel

theorem decompress_blk582_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 582 decompress_blk_582 == some decompress_ir_582) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_583 : List (BitVec 8) :=
  [0xfc#8, 0x2b#8, 0x40#8, 0xb9#8, 0xf5#8, 0x03#8, 0x12#8, 0x2a#8, 0xf4#8, 0x03#8, 0x1a#8, 0x2a#8, 0xf2#8, 0x4b#8, 0x40#8, 0xb9#8, 0xba#8, 0x03#8, 0x5f#8, 0xb8#8, 0xa3#8, 0x43#8, 0x5b#8, 0xb8#8, 0xfb#8, 0x03#8, 0x19#8, 0x2a#8, 0x84#8, 0x04#8, 0x00#8, 0x11#8, 0xf9#8, 0x03#8, 0x01#8, 0xaa#8, 0xaa#8, 0x00#8, 0x00#8, 0x34#8]

@[expose] def decompress_blk_583 : FnMachBlock :=
  { startOff := 15132,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 28#5) (.Offset (.sp) 0x28#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 21#5) (.xzr) (.gpr 18#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 20#5) (.xzr) (.gpr 26#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 18#5) (.Offset (.sp) 0x48#64) },
      { inst := .ldr .W32 .W32 false (.gpr 26#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 3#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffb4#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 27#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .addSubImm .W32 .ADD (.gpr 4#5) (.gpr 4#5) 1#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 25#5) (.xzr) (.gpr 1#5) .LSL 0 }
    ],
    term := some { inst := .cbz .W32 false (.gpr 10#5) 0x14#64 } }

-- Block 583 (%0=x18, %1=x26, %2=x25, %3=x4, %4=x1, %5=x10, %6=x2, %7=x23, %8=x5, %9=x7, %10=x0, %11=x22, %12=x6, %13=x30, %14=x17, %15=x16, %16=x24, %17=x14)
@[expose] def decompress_ir_583 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 16) [],  -- %18
      .load .W32 false false 0,  -- %19
      .pure (.const32 0x0#32) [],  -- %20
      .pure .trunc64to32 [20],  -- %21
      .pure .or32 [1, 0],  -- %22
      .pure (.const32 0x0#32) [],  -- %23
      .pure .trunc64to32 [22],  -- %24
      .pure .or32 [1, 0],  -- %25
      .pure (.allocaAddr 0 48) [],  -- %26
      .load .W32 false false 0,  -- %27
      .pure (.allocaAddr 0 136) [],  -- %28
      .pure (.const64 0xfffffffffffffff0#64) [],  -- %29
      .pure .add64 [1, 0],  -- %30
      .load .W32 false false 0,  -- %31
      .pure (.allocaAddr 0 136) [],  -- %32
      .pure (.const64 0xffffffffffffffb4#64) [],  -- %33
      .pure .add64 [1, 0],  -- %34
      .load .W32 false false 0,  -- %35
      .pure (.const32 0x0#32) [],  -- %36
      .pure .trunc64to32 [34],  -- %37
      .pure .or32 [1, 0],  -- %38
      .pure .trunc64to32 [35],  -- %39
      .pure (.const32 0x1#32) [],  -- %40
      .pure .add32 [1, 0],  -- %41
      .pure (.const64 0x0#64) [],  -- %42
      .pure .or64 [0, 38],  -- %43
      .pure .trunc64to32 [38],  -- %44
      .pure .zext32to64 [3],  -- %45
      .pure .zext32to64 [14],  -- %46
      .pure .zext32to64 [11],  -- %47
      .pure .zext32to64 [22],  -- %48
      .pure .zext32to64 [21],  -- %49
      .pure .zext32to64 [27],  -- %50
      .pure .zext32to64 [31],  -- %51
      .pure .zext32to64 [13],  -- %52
      .pure .zext32to64 [11],  -- %53
      .pure .zext32to64 [22],  -- %54
      .pure .zext32to64 [19],  -- %55
      .pure .zext32to64 [30],  -- %56
      .pure .zext32to64 [37],  -- %57
      .pure .zext32to64 [30],  -- %58
      .pure .zext32to64 [36]  -- %59
    ],
    term := .condBr (.eqZero32 15) 585 [53, 52, 51, 14, 50, 13, 12, 49, 48, 47, 46, 11, 10, 9, 8, 45, 44, 7, 43, 42, 16] 584 [52, 51, 54, 6, 50, 5, 4, 49, 45, 43, 44, 47, 3, 42, 2, 1, 16, 53, 0, 48, 46] }

theorem decompress_blk583_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_583 decompress_blk_583 = true := by
  decide +kernel

theorem decompress_blk583_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 583 decompress_blk_583 == some decompress_ir_583) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_584 : List (BitVec 8) :=
  [0xf3#8, 0x03#8, 0x17#8, 0xaa#8, 0xf7#8, 0x37#8, 0x40#8, 0xb9#8, 0xe1#8, 0x03#8, 0x05#8, 0xaa#8, 0x19#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_584 : FnMachBlock :=
  { startOff := 15172,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 19#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 23#5) (.Offset (.sp) 0x34#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 5#5) .LSL 0 }
    ],
    term := some { inst := .b 0x64#64 } }

-- Block 584 (%0=x23, %1=x5, %2=x10, %3=x4, %4=x7, %5=x26, %6=x3, %7=x0, %8=x17, %9=x24, %10=x16, %11=x6, %12=x20, %13=x14, %14=x28, %15=x18, %16=x25, %17=x2, %18=x21, %19=x22, %20=x30)
@[expose] def decompress_ir_584 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %21
      .pure .or64 [0, 21],  -- %22
      .pure (.allocaAddr 0 28) [],  -- %23
      .load .W32 false false 0,  -- %24
      .pure (.const64 0x0#64) [],  -- %25
      .pure .or64 [0, 24],  -- %26
      .pure .zext32to64 [2]  -- %27
    ],
    term := .jump 587 [25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 5, 1, 15, 14, 0, 13, 12, 11, 10, 9, 8, 7] }

theorem decompress_blk584_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_584 decompress_blk_584 = true := by
  decide +kernel

theorem decompress_blk584_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 584 decompress_blk_584 == some decompress_ir_584) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_585 : List (BitVec 8) :=
  [0x48#8, 0x7c#8, 0x40#8, 0x93#8, 0xf3#8, 0x03#8, 0x17#8, 0xaa#8, 0x02#8, 0x05#8, 0x00#8, 0x91#8, 0x5f#8, 0x00#8, 0x13#8, 0x6b#8, 0x4a#8, 0x34#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_585 : FnMachBlock :=
  { startOff := 15188,
    insts := [
      { inst := .bitfield .W64 .SBFM (.gpr 8#5) (.gpr 2#5) 0 31 },
      { inst := .logicalShift .W64 .ORR (.gpr 19#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 2#5) (.gpr 8#5) 1#12 false },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 2#5) (.gpr 19#5) .LSL 0 }
    ],
    term := some { inst := .bCond .GE 0x688#64 } }

-- Block 585 (%0=x2, %1=x23, %2=x5, %3=x4, %4=x7, %5=x26, %6=x3, %7=x0, %8=x22, %9=x6, %10=x30, %11=x20, %12=x18, %13=x21, %14=x28, %15=x17, %16=x16, %17=x27, %18=x24, %19=x14, %20=x25)
@[expose] def decompress_ir_585 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.sbfm64 0 31) [20],  -- %21
      .pure (.const64 0x0#64) [],  -- %22
      .pure .or64 [0, 21],  -- %23
      .pure (.const64 0x1#64) [],  -- %24
      .pure .add64 [3, 0],  -- %25
      .pure .trunc64to32 [0],  -- %26
      .pure .trunc64to32 [3],  -- %27
      .pure .sub32 [1, 0],  -- %28
      .pure .subFlags32 [2, 1]  -- %29
    ],
    term := .condBr (.flags .GE 0) 648 [27, 26, 25, 24, 23, 21, 20, 19, 18, 6, 17, 4, 16, 15, 14, 13, 12, 11, 10, 9] 586 [22, 4, 26, 25, 24, 23, 14, 11, 13, 20, 6, 18, 15, 17, 16, 21, 19] }

theorem decompress_blk585_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_585 decompress_blk_585 = true := by
  decide +kernel

theorem decompress_blk585_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 585 decompress_blk_585 == some decompress_ir_585) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_586 : List (BitVec 8) :=
  [0x09#8, 0x00#8, 0x02#8, 0x8b#8, 0x8a#8, 0xd9#8, 0x83#8, 0x52#8, 0x8c#8, 0x41#8, 0x9f#8, 0x52#8, 0x29#8, 0x69#8, 0x6a#8, 0x38#8, 0x0a#8, 0x81#8, 0x80#8, 0x52#8, 0x8d#8, 0x2f#8, 0x96#8, 0x52#8, 0x8e#8, 0x3b#8, 0x9c#8, 0x52#8, 0xf7#8, 0x37#8, 0x40#8, 0xb9#8, 0x0b#8, 0x08#8, 0x09#8, 0x8b#8, 0x2a#8, 0x01#8, 0xaa#8, 0x9b#8, 0x6b#8, 0x69#8, 0x6c#8, 0xb8#8, 0x4c#8, 0x01#8, 0x0d#8, 0x8b#8, 0x41#8, 0x01#8, 0x0e#8, 0x8b#8, 0xee#8, 0x03#8, 0x09#8, 0x2a#8, 0xab#8, 0x43#8, 0x1f#8, 0xb8#8, 0x8b#8, 0x35#8, 0x99#8, 0x52#8, 0x59#8, 0x01#8, 0x0b#8, 0x8b#8, 0x4a#8, 0x06#8, 0x80#8, 0x52#8, 0xec#8, 0x23#8, 0x00#8, 0xf9#8]

@[expose] def decompress_blk_586 : FnMachBlock :=
  { startOff := 15208,
    insts := [
      { inst := .addSubShift .W64 .ADD (.gpr 9#5) (.gpr 0#5) (.gpr 2#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 10#5) 0x1ecc#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 12#5) 0xfa0c#16 0 },
      { inst := .ldr .W32 .B8 false (.gpr 9#5) (.RegOffset (.gpr 9#5) (.gpr 10#5) .UXTX 0) },
      { inst := .moveWide .W32 .MOVZ (.gpr 10#5) 0x408#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 13#5) 0xb17c#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 14#5) 0xe1dc#16 0 },
      { inst := .ldr .W32 .W32 false (.gpr 23#5) (.Offset (.sp) 0x34#64) },
      { inst := .addSubShift .W64 .ADD (.gpr 11#5) (.gpr 0#5) (.gpr 9#5) .LSL 2 },
      { inst := .dataProc3 .W64 .UMADDL (.gpr 10#5) (.gpr 9#5) (.gpr 10#5) (.gpr 0#5) },
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.RegOffset (.gpr 11#5) (.gpr 12#5) .UXTX 0) },
      { inst := .addSubShift .W64 .ADD (.gpr 12#5) (.gpr 10#5) (.gpr 13#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 1#5) (.gpr 10#5) (.gpr 14#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 14#5) (.xzr) (.gpr 9#5) .LSL 0 },
      { inst := .str .W32 (.gpr 11#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff4#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 11#5) 0xc9ac#16 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 25#5) (.gpr 10#5) (.gpr 11#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 10#5) 0x32#16 0 },
      { inst := .str .X64 (.gpr 12#5) (.Offset (.sp) 0x40#64) }
    ],
    term := none }

-- Block 586 (%0=x0, %1=x2, %2=x4, %3=x7, %4=x26, %5=x3, %6=x17, %7=x24, %8=x16, %9=x6, %10=x19, %11=x20, %12=x28, %13=x18, %14=x21, %15=x22, %16=x30)
@[expose] def decompress_ir_586 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .add64 [16, 15],  -- %17
      .pure (.const32 0x1ecc#32) [],  -- %18
      .pure (.const32 0xfa0c#32) [],  -- %19
      .pure .zext32to64 [1],  -- %20
      .pure .add64 [3, 0],  -- %21
      .load .B8 false false 0,  -- %22
      .pure (.const32 0x408#32) [],  -- %23
      .pure (.const32 0xb17c#32) [],  -- %24
      .pure (.const32 0xe1dc#32) [],  -- %25
      .pure (.allocaAddr 0 28) [],  -- %26
      .load .W32 false false 0,  -- %27
      .pure .zext32to64 [5],  -- %28
      .pure (.shl64Imm 2) [0],  -- %29
      .pure .add64 [29, 0],  -- %30
      .pure .umaddl [8, 7, 30],  -- %31
      .pure .zext32to64 [12],  -- %32
      .pure .add64 [2, 0],  -- %33
      .load .W32 false false 0,  -- %34
      .pure .zext32to64 [10],  -- %35
      .pure .add64 [4, 0],  -- %36
      .pure .zext32to64 [11],  -- %37
      .pure .add64 [6, 0],  -- %38
      .pure (.const32 0x0#32) [],  -- %39
      .pure .or32 [0, 17],  -- %40
      .pure (.allocaAddr 0 136) [],  -- %41
      .pure (.const64 0xfffffffffffffff4#64) [],  -- %42
      .pure .add64 [1, 0],  -- %43
      .store .W32 0 9,  -- effect
      .pure (.const32 0xc9ac#32) [],  -- %44
      .pure .zext32to64 [0],  -- %45
      .pure .add64 [14, 0],  -- %46
      .pure (.const32 0x32#32) [],  -- %47
      .pure (.allocaAddr 0 40) [],  -- %48
      .store .X64 0 12,  -- effect
      .pure .zext32to64 [1],  -- %49
      .pure .zext32to64 [9],  -- %50
      .pure .zext32to64 [23]  -- %51
    ],
    term := .jump 587 [2, 49, 48, 47, 46, 51, 45, 44, 43, 42, 41, 13, 40, 1, 0, 39, 38, 5, 50, 37, 36, 35] }

theorem decompress_blk586_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_586 decompress_blk_586 = true := by
  decide +kernel

theorem decompress_blk586_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 586 decompress_blk_586 == some decompress_ir_586) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_587 : List (BitVec 8) :=
  [0x4a#8, 0x05#8, 0x00#8, 0x51#8, 0xbb#8, 0x43#8, 0x5f#8, 0xb8#8, 0xaf#8, 0x43#8, 0x5d#8, 0xb8#8, 0xe5#8, 0x03#8, 0x04#8, 0xaa#8, 0xe4#8, 0x23#8, 0x40#8, 0xf9#8, 0xeb#8, 0x03#8, 0x07#8, 0x2a#8, 0xe7#8, 0x03#8, 0x1a#8, 0x2a#8, 0xfa#8, 0x03#8, 0x03#8, 0x2a#8, 0xe3#8, 0x03#8, 0x0a#8, 0x2a#8]

@[expose] def decompress_blk_587 : FnMachBlock :=
  { startOff := 15284,
    insts := [
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 10#5) 1#12 false },
      { inst := .ldr .W32 .W32 false (.gpr 27#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff4#64) },
      { inst := .ldr .W32 .W32 false (.gpr 15#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffd4#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 5#5) (.xzr) (.gpr 4#5) .LSL 0 },
      { inst := .ldr .W64 .X64 false (.gpr 4#5) (.Offset (.sp) 0x40#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.xzr) (.gpr 7#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 7#5) (.xzr) (.gpr 26#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 26#5) (.xzr) (.gpr 3#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 3#5) (.xzr) (.gpr 10#5) .LSL 0 }
    ],
    term := none }

-- Block 587 (%0=x10, %1=x4, %2=x7, %3=x26, %4=x3, %5=x0, %6=x17, %7=x24, %8=x16, %9=x6, %10=x19, %11=x1, %12=x20, %13=x14, %14=x23, %15=x28, %16=x18, %17=x25, %18=x2, %19=x21, %20=x22, %21=x30)
@[expose] def decompress_ir_587 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [21],  -- %22
      .pure (.const32 0x1#32) [],  -- %23
      .pure .sub32 [1, 0],  -- %24
      .pure (.allocaAddr 0 136) [],  -- %25
      .pure (.const64 0xfffffffffffffff4#64) [],  -- %26
      .pure .add64 [1, 0],  -- %27
      .load .W32 false false 0,  -- %28
      .pure (.allocaAddr 0 136) [],  -- %29
      .pure (.const64 0xffffffffffffffd4#64) [],  -- %30
      .pure .add64 [1, 0],  -- %31
      .load .W32 false false 0,  -- %32
      .pure (.const64 0x0#64) [],  -- %33
      .pure .or64 [0, 32],  -- %34
      .pure (.allocaAddr 0 40) [],  -- %35
      .load .X64 false true 0,  -- %36
      .pure (.const32 0x0#32) [],  -- %37
      .pure .trunc64to32 [35],  -- %38
      .pure .or32 [1, 0],  -- %39
      .pure (.const32 0x0#32) [],  -- %40
      .pure .trunc64to32 [37],  -- %41
      .pure .or32 [1, 0],  -- %42
      .pure (.const32 0x0#32) [],  -- %43
      .pure .trunc64to32 [39],  -- %44
      .pure .or32 [1, 0],  -- %45
      .pure (.const32 0x0#32) [],  -- %46
      .pure .or32 [0, 22],  -- %47
      .pure .zext32to64 [19],  -- %48
      .pure .zext32to64 [16],  -- %49
      .pure .zext32to64 [2],  -- %50
      .pure .zext32to64 [5],  -- %51
      .pure .zext32to64 [9],  -- %52
      .pure .zext32to64 [13]  -- %53
    ],
    term := .jump 588 [48, 5, 47, 46, 45, 4, 17, 44, 43, 42, 41, 19, 40, 39, 38, 37, 36, 35, 34, 3, 2, 1, 0, 33, 32] }

theorem decompress_blk587_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_587 decompress_blk_587 = true := by
  decide +kernel

theorem decompress_blk587_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 587 decompress_blk_587 == some decompress_ir_587) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_588 : List (BitVec 8) :=
  [0x08#8, 0x24#8, 0x40#8, 0xb9#8, 0x09#8, 0x05#8, 0x80#8, 0x52#8, 0x09#8, 0x08#8, 0x00#8, 0xb9#8, 0x1f#8, 0x01#8, 0x1b#8, 0x6b#8, 0xea#8, 0x05#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_588 : FnMachBlock :=
  { startOff := 15320,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x28#16 0 },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 0#5) 0x8#64) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 8#5) (.gpr 27#5) .LSL 0 }
    ],
    term := some { inst := .bCond .GE 0xbc#64 } }

-- Block 588 (%0=x0, %1=x27, %2=x17, %3=x24, %4=x16, %5=x15, %6=x4, %7=x6, %8=x19, %9=x1, %10=x20, %11=x5, %12=x14, %13=x23, %14=x28, %15=x18, %16=x25, %17=x2, %18=x21, %19=x3, %20=x26, %21=x7, %22=x11, %23=x22, %24=x30)
@[expose] def decompress_ir_588 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x24#64) [],  -- %25
      .pure .add64 [25, 0],  -- %26
      .load .W32 false false 0,  -- %27
      .pure (.const32 0x28#32) [],  -- %28
      .pure (.const64 0x8#64) [],  -- %29
      .pure .add64 [29, 0],  -- %30
      .store .W32 0 2,  -- effect
      .pure .trunc64to32 [29],  -- %31
      .pure .sub32 [4, 0],  -- %32
      .pure .subFlags32 [5, 1],  -- %33
      .pure .zext32to64 [6],  -- %34
      .pure .zext32to64 [7]  -- %35
    ],
    term := .condBr (.flags .GE 2) 594 [35, 1, 34, 29, 12, 28, 11, 25, 13, 30, 27, 20, 18, 16, 17, 21, 24, 33, 22, 14, 31, 15, 23, 19, 26] 589 [33, 32, 31, 35, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 0, 34, 12, 11] }

theorem decompress_blk588_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_588 decompress_blk_588 = true := by
  decide +kernel

theorem decompress_blk588_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 588 decompress_blk_588 == some decompress_ir_588) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_589 : List (BitVec 8) :=
  [0xe9#8, 0x03#8, 0x11#8, 0x2a#8, 0xf8#8, 0x53#8, 0x00#8, 0xb9#8, 0xf8#8, 0x03#8, 0x10#8, 0x2a#8, 0xf0#8, 0x03#8, 0x09#8, 0x2a#8, 0x09#8, 0x00#8, 0x40#8, 0xf9#8, 0xf1#8, 0x03#8, 0x0f#8, 0x2a#8, 0xef#8, 0x03#8, 0x04#8, 0xaa#8, 0xe4#8, 0x03#8, 0x06#8, 0xaa#8, 0xe6#8, 0x03#8, 0x13#8, 0xaa#8, 0x2a#8, 0x09#8, 0x40#8, 0xb9#8, 0xf3#8, 0x03#8, 0x01#8, 0xaa#8, 0xe1#8, 0x03#8, 0x14#8, 0x2a#8, 0xf4#8, 0x03#8, 0x05#8, 0xaa#8, 0xe5#8, 0x03#8, 0x0e#8, 0xaa#8, 0xee#8, 0x03#8, 0x17#8, 0x2a#8, 0xf7#8, 0x03#8, 0x1c#8, 0x2a#8, 0xfc#8, 0x03#8, 0x12#8, 0x2a#8, 0xf2#8, 0x03#8, 0x19#8, 0xaa#8, 0xf9#8, 0x03#8, 0x02#8, 0xaa#8, 0xe2#8, 0x03#8, 0x15#8, 0x2a#8, 0xf5#8, 0x03#8, 0x03#8, 0x2a#8, 0xe3#8, 0x03#8, 0x1a#8, 0x2a#8, 0xfa#8, 0x03#8, 0x07#8, 0x2a#8, 0xe7#8, 0x03#8, 0x0b#8, 0x2a#8, 0x4b#8, 0x05#8, 0x00#8, 0x51#8, 0x04#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_589 : FnMachBlock :=
  { startOff := 15340,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 9#5) (.xzr) (.gpr 17#5) .LSL 0 },
      { inst := .str .W32 (.gpr 24#5) (.Offset (.sp) 0x50#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 24#5) (.xzr) (.gpr 16#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 16#5) (.xzr) (.gpr 9#5) .LSL 0 },
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 17#5) (.xzr) (.gpr 15#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 15#5) (.xzr) (.gpr 4#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 4#5) (.xzr) (.gpr 6#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 6#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 9#5) 0x8#64) },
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
      { inst := .logicalShift .W32 .ORR (.gpr 21#5) (.xzr) (.gpr 3#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 3#5) (.xzr) (.gpr 26#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 26#5) (.xzr) (.gpr 7#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 7#5) (.xzr) (.gpr 11#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUB (.gpr 11#5) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .b 0x10#64 } }

-- Block 589 (%0=x17, %1=x24, %2=x16, %3=x0, %4=x15, %5=x4, %6=x6, %7=x19, %8=x1, %9=x20, %10=x5, %11=x14, %12=x23, %13=x28, %14=x18, %15=x25, %16=x2, %17=x21, %18=x3, %19=x26, %20=x7, %21=x11, %22=x8, %23=x27, %24=x22, %25=x30)
@[expose] def decompress_ir_589 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %26
      .pure .trunc64to32 [26],  -- %27
      .pure .or32 [1, 0],  -- %28
      .pure (.allocaAddr 0 56) [],  -- %29
      .pure .trunc64to32 [28],  -- %30
      .store .W32 1 0,  -- effect
      .pure (.const32 0x0#32) [],  -- %31
      .pure .trunc64to32 [29],  -- %32
      .pure .or32 [1, 0],  -- %33
      .pure (.const32 0x0#32) [],  -- %34
      .pure .or32 [0, 6],  -- %35
      .load .X64 false true 32,  -- %36
      .pure (.const32 0x0#32) [],  -- %37
      .pure .trunc64to32 [33],  -- %38
      .pure .or32 [1, 0],  -- %39
      .pure (.const64 0x0#64) [],  -- %40
      .pure .or64 [0, 35],  -- %41
      .pure (.const64 0x0#64) [],  -- %42
      .pure .or64 [0, 36],  -- %43
      .pure (.const64 0x0#64) [],  -- %44
      .pure .or64 [0, 37],  -- %45
      .pure (.const64 0x8#64) [],  -- %46
      .pure .add64 [10, 0],  -- %47
      .load .W32 false false 0,  -- %48
      .pure (.const64 0x0#64) [],  -- %49
      .pure .or64 [0, 41],  -- %50
      .pure (.const32 0x0#32) [],  -- %51
      .pure .trunc64to32 [42],  -- %52
      .pure .or32 [1, 0],  -- %53
      .pure (.const64 0x0#64) [],  -- %54
      .pure .or64 [0, 44],  -- %55
      .pure (.const64 0x0#64) [],  -- %56
      .pure .or64 [0, 45],  -- %57
      .pure (.const32 0x0#32) [],  -- %58
      .pure .trunc64to32 [46],  -- %59
      .pure .or32 [1, 0],  -- %60
      .pure (.const32 0x0#32) [],  -- %61
      .pure .trunc64to32 [48],  -- %62
      .pure .or32 [1, 0],  -- %63
      .pure (.const32 0x0#32) [],  -- %64
      .pure .trunc64to32 [50],  -- %65
      .pure .or32 [1, 0],  -- %66
      .pure (.const64 0x0#64) [],  -- %67
      .pure .or64 [0, 52],  -- %68
      .pure (.const64 0x0#64) [],  -- %69
      .pure .or64 [0, 53],  -- %70
      .pure (.const32 0x0#32) [],  -- %71
      .pure .trunc64to32 [54],  -- %72
      .pure .or32 [1, 0],  -- %73
      .pure (.const32 0x0#32) [],  -- %74
      .pure .trunc64to32 [56],  -- %75
      .pure .or32 [1, 0],  -- %76
      .pure (.const32 0x0#32) [],  -- %77
      .pure .trunc64to32 [58],  -- %78
      .pure .or32 [1, 0],  -- %79
      .pure (.const32 0x0#32) [],  -- %80
      .pure .trunc64to32 [60],  -- %81
      .pure .or32 [1, 0],  -- %82
      .pure (.const32 0x0#32) [],  -- %83
      .pure .trunc64to32 [62],  -- %84
      .pure .or32 [1, 0],  -- %85
      .pure (.const32 0x1#32) [],  -- %86
      .pure .sub32 [38, 0],  -- %87
      .pure .zext32to64 [0],  -- %88
      .pure .zext32to64 [53],  -- %89
      .pure .zext32to64 [56],  -- %90
      .pure .zext32to64 [5],  -- %91
      .pure .zext32to64 [9],  -- %92
      .pure .zext32to64 [13],  -- %93
      .pure .zext32to64 [17],  -- %94
      .pure .zext32to64 [21],  -- %95
      .pure .zext32to64 [29],  -- %96
      .pure .zext32to64 [33],  -- %97
      .pure .zext32to64 [37],  -- %98
      .pure .zext32to64 [45],  -- %99
      .pure .zext32to64 [60]  -- %100
    ],
    term := .jump 591 [12, 11, 10, 9, 8, 7, 6, 64, 97, 78, 5, 30, 32, 4, 3, 2, 43, 45, 1, 50, 55, 57, 59, 0, 77, 76, 75] }

theorem decompress_blk589_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_589 decompress_blk_589 = true := by
  decide +kernel

theorem decompress_blk589_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 589 decompress_blk_589 == some decompress_ir_589) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_590 : List (BitVec 8) :=
  [0x1f#8, 0x01#8, 0x1b#8, 0x6b#8, 0x6b#8, 0x05#8, 0x00#8, 0x51#8, 0x8a#8, 0x05#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_590 : FnMachBlock :=
  { startOff := 15444,
    insts := [
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 8#5) (.gpr 27#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUB (.gpr 11#5) (.gpr 11#5) 1#12 false }
    ],
    term := some { inst := .bCond .GE 0xb0#64 } }

-- Block 590 (%0=x8, %1=x27, %2=x11, %3=x16, %4=x7, %5=x26, %6=x3, %7=x21, %8=x24, %9=x2, %10=x25, %11=x18, %12=x28, %13=x23, %14=x14, %15=x5, %16=x20, %17=x1, %18=x19, %19=x6, %20=x4, %21=x15, %22=x17, %23=x10, %24=x0, %25=x9, %26=x22, %27=x30)
@[expose] def decompress_ir_590 : BasicBlock :=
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
    term := .condBr (.flags .GE 4) 597 [32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 35, 34, 12, 11, 9, 8] 591 [0, 32, 27, 31, 30, 29, 28, 10, 11, 35, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 34, 9, 8] }

theorem decompress_blk590_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_590 decompress_blk_590 = true := by
  decide +kernel

theorem decompress_blk590_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 590 decompress_blk_590 == some decompress_ir_590) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_591 : List (BitVec 8) :=
  [0x7f#8, 0x05#8, 0x00#8, 0x31#8, 0x40#8, 0x02#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_591 : FnMachBlock :=
  { startOff := 15456,
    insts := [
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 11#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0x48#64 } }

-- Block 591 (%0=x11, %1=x16, %2=x24, %3=x7, %4=x26, %5=x3, %6=x21, %7=x9, %8=x0, %9=x8, %10=x2, %11=x25, %12=x18, %13=x28, %14=x23, %15=x14, %16=x5, %17=x20, %18=x1, %19=x19, %20=x6, %21=x4, %22=x15, %23=x17, %24=x27, %25=x22, %26=x30)
@[expose] def decompress_ir_591 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [26],  -- %27
      .pure (.const32 0x1#32) [],  -- %28
      .pure .add32 [1, 0],  -- %29
      .pure .addFlags32 [2, 1]  -- %30
    ],
    term := .condBr (.flags .EQ 0) 595 [29, 28, 27, 26, 25, 24, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 5, 4, 6] 592 [23, 22, 21, 30, 6, 29, 27, 26, 25, 24, 28, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 5, 4] }

theorem decompress_blk591_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_591 decompress_blk_591 = true := by
  decide +kernel

theorem decompress_blk591_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 591 decompress_blk_591 == some decompress_ir_591) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_592 : List (BitVec 8) :=
  [0x2c#8, 0x01#8, 0x40#8, 0xf9#8, 0x0a#8, 0x20#8, 0x40#8, 0xb9#8, 0x08#8, 0x21#8, 0x00#8, 0x11#8, 0x8d#8, 0x15#8, 0x40#8, 0x38#8, 0x2c#8, 0x01#8, 0x00#8, 0xf9#8, 0x2c#8, 0x0d#8, 0x40#8, 0xb9#8, 0xaa#8, 0x21#8, 0x0a#8, 0x2a#8, 0x8c#8, 0x05#8, 0x00#8, 0x31#8, 0x0a#8, 0x20#8, 0x04#8, 0x29#8, 0x2b#8, 0x31#8, 0x01#8, 0x29#8, 0x23#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_592 : FnMachBlock :=
  { startOff := 15464,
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

-- Block 592 (%0=x9, %1=x0, %2=x8, %3=x11, %4=x27, %5=x16, %6=x7, %7=x26, %8=x3, %9=x21, %10=x24, %11=x2, %12=x25, %13=x18, %14=x28, %15=x23, %16=x14, %17=x5, %18=x20, %19=x1, %20=x19, %21=x6, %22=x4, %23=x15, %24=x17, %25=x22, %26=x30)
@[expose] def decompress_ir_592 : BasicBlock :=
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
    term := .condBr (.flags .CC 17) 590 [3, 57, 58, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 2, 60, 61, 36, 35] 593 [61, 1, 57, 58, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 0, 60, 36, 35] }

theorem decompress_blk592_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_592 decompress_blk_592 = true := by
  decide +kernel

theorem decompress_blk592_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 592 decompress_blk_592 == some decompress_ir_592) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_593 : List (BitVec 8) :=
  [0x2c#8, 0x11#8, 0x40#8, 0xb9#8, 0x8c#8, 0x05#8, 0x00#8, 0x11#8, 0x2c#8, 0x11#8, 0x00#8, 0xb9#8, 0xed#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_593 : FnMachBlock :=
  { startOff := 15508,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 12#5) (.gpr 12#5) 1#12 false },
      { inst := .str .W32 (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) }
    ],
    term := some { inst := .b 0xffffffffffffffb4#64 } }

-- Block 593 (%0=x9, %1=x8, %2=x27, %3=x11, %4=x16, %5=x7, %6=x26, %7=x3, %8=x21, %9=x24, %10=x2, %11=x25, %12=x18, %13=x28, %14=x23, %15=x14, %16=x5, %17=x20, %18=x1, %19=x19, %20=x6, %21=x4, %22=x15, %23=x17, %24=x10, %25=x0, %26=x22, %27=x30)
@[expose] def decompress_ir_593 : BasicBlock :=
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
    term := .jump 590 [33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 34, 8, 7] }

theorem decompress_blk593_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_593 decompress_blk_593 = true := by
  decide +kernel

theorem decompress_blk593_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 593 decompress_blk_593 == some decompress_ir_593) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_594 : List (BitVec 8) :=
  [0x0a#8, 0x20#8, 0x40#8, 0xb9#8, 0x2e#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_594 : FnMachBlock :=
  { startOff := 15524,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 0#5) 0x20#64) }
    ],
    term := some { inst := .b 0xb8#64 } }

-- Block 594 (%0=x0, %1=x8, %2=x27, %3=x4, %4=x22, %5=x6, %6=x30, %7=x20, %8=x11, %9=x15, %10=x19, %11=x18, %12=x2, %13=x3, %14=x21, %15=x28, %16=x5, %17=x17, %18=x23, %19=x7, %20=x16, %21=x26, %22=x14, %23=x25, %24=x1)
@[expose] def decompress_ir_594 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x20#64) [],  -- %25
      .pure .add64 [25, 0],  -- %26
      .load .W32 false false 0,  -- %27
      .pure .zext32to64 [0]  -- %28
    ],
    term := .jump 598 [27, 26, 0, 28, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk594_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_594 decompress_blk_594 = true := by
  decide +kernel

theorem decompress_blk594_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 594 decompress_blk_594 == some decompress_ir_594) = true := by
  decide +kernel

@[expose] def decompress_shard6_chunks : List (List (BitVec 8) × List (BitVec 8)) :=
  (List.append (List.append (List.append [([], decompress_blkBytes_515), ([], decompress_blkBytes_516), ([], decompress_blkBytes_517), ([], decompress_blkBytes_518), ([], decompress_blkBytes_519), ([], decompress_blkBytes_520), ([], decompress_blkBytes_521), ([], decompress_blkBytes_522), ([], decompress_blkBytes_523), ([], decompress_blkBytes_524)] [([], decompress_blkBytes_525), ([], decompress_blkBytes_526), ([], decompress_blkBytes_527), ([], decompress_blkBytes_528), ([], decompress_blkBytes_529), ([], decompress_blkBytes_530), ([], decompress_blkBytes_531), ([], decompress_blkBytes_532), ([], decompress_blkBytes_533), ([], decompress_blkBytes_534)]) (List.append [([], decompress_blkBytes_535), ([], decompress_blkBytes_536), ([], decompress_blkBytes_537), ([], decompress_blkBytes_538), ([], decompress_blkBytes_539), ([], decompress_blkBytes_540), ([], decompress_blkBytes_541), ([], decompress_blkBytes_542), ([], decompress_blkBytes_543), ([], decompress_blkBytes_544)] [([], decompress_blkBytes_545), ([], decompress_blkBytes_546), ([], decompress_blkBytes_547), ([], decompress_blkBytes_548), ([], decompress_blkBytes_549), ([], decompress_blkBytes_550), ([], decompress_blkBytes_551), ([], decompress_blkBytes_552), ([], decompress_blkBytes_553), ([], decompress_blkBytes_554)])) (List.append (List.append [([], decompress_blkBytes_555), ([], decompress_blkBytes_556), ([], decompress_blkBytes_557), ([], decompress_blkBytes_558), ([], decompress_blkBytes_559), ([], decompress_blkBytes_560), ([], decompress_blkBytes_561), ([], decompress_blkBytes_562), ([], decompress_blkBytes_563), ([], decompress_blkBytes_564)] [([], decompress_blkBytes_565), ([], decompress_blkBytes_566), ([], decompress_blkBytes_567), ([], decompress_blkBytes_568), ([], decompress_blkBytes_569), ([], decompress_blkBytes_570), ([], decompress_blkBytes_571), ([], decompress_blkBytes_572), ([], decompress_blkBytes_573), ([], decompress_blkBytes_574)]) (List.append [([], decompress_blkBytes_575), ([], decompress_blkBytes_576), ([], decompress_blkBytes_577), ([], decompress_blkBytes_578), ([], decompress_blkBytes_579), ([], decompress_blkBytes_580), ([], decompress_blkBytes_581), ([], decompress_blkBytes_582), ([], decompress_blkBytes_583), ([], decompress_blkBytes_584)] [([], decompress_blkBytes_585), ([], decompress_blkBytes_586), ([], decompress_blkBytes_587), ([], decompress_blkBytes_588), ([], decompress_blkBytes_589), ([], decompress_blkBytes_590), ([], decompress_blkBytes_591), ([], decompress_blkBytes_592), ([], decompress_blkBytes_593), ([], decompress_blkBytes_594)])))

@[expose] def decompress_shard6_blks : List FnMachBlock :=
  (List.append (List.append (List.append [decompress_blk_515, decompress_blk_516, decompress_blk_517, decompress_blk_518, decompress_blk_519, decompress_blk_520, decompress_blk_521, decompress_blk_522, decompress_blk_523, decompress_blk_524] [decompress_blk_525, decompress_blk_526, decompress_blk_527, decompress_blk_528, decompress_blk_529, decompress_blk_530, decompress_blk_531, decompress_blk_532, decompress_blk_533, decompress_blk_534]) (List.append [decompress_blk_535, decompress_blk_536, decompress_blk_537, decompress_blk_538, decompress_blk_539, decompress_blk_540, decompress_blk_541, decompress_blk_542, decompress_blk_543, decompress_blk_544] [decompress_blk_545, decompress_blk_546, decompress_blk_547, decompress_blk_548, decompress_blk_549, decompress_blk_550, decompress_blk_551, decompress_blk_552, decompress_blk_553, decompress_blk_554])) (List.append (List.append [decompress_blk_555, decompress_blk_556, decompress_blk_557, decompress_blk_558, decompress_blk_559, decompress_blk_560, decompress_blk_561, decompress_blk_562, decompress_blk_563, decompress_blk_564] [decompress_blk_565, decompress_blk_566, decompress_blk_567, decompress_blk_568, decompress_blk_569, decompress_blk_570, decompress_blk_571, decompress_blk_572, decompress_blk_573, decompress_blk_574]) (List.append [decompress_blk_575, decompress_blk_576, decompress_blk_577, decompress_blk_578, decompress_blk_579, decompress_blk_580, decompress_blk_581, decompress_blk_582, decompress_blk_583, decompress_blk_584] [decompress_blk_585, decompress_blk_586, decompress_blk_587, decompress_blk_588, decompress_blk_589, decompress_blk_590, decompress_blk_591, decompress_blk_592, decompress_blk_593, decompress_blk_594])))

@[expose] def decompress_shard6_irs : List BasicBlock :=
  (List.append (List.append (List.append [decompress_ir_515, decompress_ir_516, decompress_ir_517, decompress_ir_518, decompress_ir_519, decompress_ir_520, decompress_ir_521, decompress_ir_522, decompress_ir_523, decompress_ir_524] [decompress_ir_525, decompress_ir_526, decompress_ir_527, decompress_ir_528, decompress_ir_529, decompress_ir_530, decompress_ir_531, decompress_ir_532, decompress_ir_533, decompress_ir_534]) (List.append [decompress_ir_535, decompress_ir_536, decompress_ir_537, decompress_ir_538, decompress_ir_539, decompress_ir_540, decompress_ir_541, decompress_ir_542, decompress_ir_543, decompress_ir_544] [decompress_ir_545, decompress_ir_546, decompress_ir_547, decompress_ir_548, decompress_ir_549, decompress_ir_550, decompress_ir_551, decompress_ir_552, decompress_ir_553, decompress_ir_554])) (List.append (List.append [decompress_ir_555, decompress_ir_556, decompress_ir_557, decompress_ir_558, decompress_ir_559, decompress_ir_560, decompress_ir_561, decompress_ir_562, decompress_ir_563, decompress_ir_564] [decompress_ir_565, decompress_ir_566, decompress_ir_567, decompress_ir_568, decompress_ir_569, decompress_ir_570, decompress_ir_571, decompress_ir_572, decompress_ir_573, decompress_ir_574]) (List.append [decompress_ir_575, decompress_ir_576, decompress_ir_577, decompress_ir_578, decompress_ir_579, decompress_ir_580, decompress_ir_581, decompress_ir_582, decompress_ir_583, decompress_ir_584] [decompress_ir_585, decompress_ir_586, decompress_ir_587, decompress_ir_588, decompress_ir_589, decompress_ir_590, decompress_ir_591, decompress_ir_592, decompress_ir_593, decompress_ir_594])))

theorem decompress_shard6_mach :
    ListForall2 (fun (p : List (BitVec 8) × List (BitVec 8)) (b : FnMachBlock) => checkFnMachBlockBytes bZ2_decompressAtom.relocs p.2 b = true)
      decompress_shard6_chunks decompress_shard6_blks :=
  (ListForall2.append (ListForall2.append (ListForall2.append (.cons decompress_blk515_mach (.cons decompress_blk516_mach (.cons decompress_blk517_mach (.cons decompress_blk518_mach (.cons decompress_blk519_mach (.cons decompress_blk520_mach (.cons decompress_blk521_mach (.cons decompress_blk522_mach (.cons decompress_blk523_mach (.cons decompress_blk524_mach .nil)))))))))) (.cons decompress_blk525_mach (.cons decompress_blk526_mach (.cons decompress_blk527_mach (.cons decompress_blk528_mach (.cons decompress_blk529_mach (.cons decompress_blk530_mach (.cons decompress_blk531_mach (.cons decompress_blk532_mach (.cons decompress_blk533_mach (.cons decompress_blk534_mach .nil))))))))))) (ListForall2.append (.cons decompress_blk535_mach (.cons decompress_blk536_mach (.cons decompress_blk537_mach (.cons decompress_blk538_mach (.cons decompress_blk539_mach (.cons decompress_blk540_mach (.cons decompress_blk541_mach (.cons decompress_blk542_mach (.cons decompress_blk543_mach (.cons decompress_blk544_mach .nil)))))))))) (.cons decompress_blk545_mach (.cons decompress_blk546_mach (.cons decompress_blk547_mach (.cons decompress_blk548_mach (.cons decompress_blk549_mach (.cons decompress_blk550_mach (.cons decompress_blk551_mach (.cons decompress_blk552_mach (.cons decompress_blk553_mach (.cons decompress_blk554_mach .nil)))))))))))) (ListForall2.append (ListForall2.append (.cons decompress_blk555_mach (.cons decompress_blk556_mach (.cons decompress_blk557_mach (.cons decompress_blk558_mach (.cons decompress_blk559_mach (.cons decompress_blk560_mach (.cons decompress_blk561_mach (.cons decompress_blk562_mach (.cons decompress_blk563_mach (.cons decompress_blk564_mach .nil)))))))))) (.cons decompress_blk565_mach (.cons decompress_blk566_mach (.cons decompress_blk567_mach (.cons decompress_blk568_mach (.cons decompress_blk569_mach (.cons decompress_blk570_mach (.cons decompress_blk571_mach (.cons decompress_blk572_mach (.cons decompress_blk573_mach (.cons decompress_blk574_mach .nil))))))))))) (ListForall2.append (.cons decompress_blk575_mach (.cons decompress_blk576_mach (.cons decompress_blk577_mach (.cons decompress_blk578_mach (.cons decompress_blk579_mach (.cons decompress_blk580_mach (.cons decompress_blk581_mach (.cons decompress_blk582_mach (.cons decompress_blk583_mach (.cons decompress_blk584_mach .nil)))))))))) (.cons decompress_blk585_mach (.cons decompress_blk586_mach (.cons decompress_blk587_mach (.cons decompress_blk588_mach (.cons decompress_blk589_mach (.cons decompress_blk590_mach (.cons decompress_blk591_mach (.cons decompress_blk592_mach (.cons decompress_blk593_mach (.cons decompress_blk594_mach .nil)))))))))))))

theorem decompress_shard6_lift :
    ListForall2 (fun (p : FnMachBlock × Nat) (ir : BasicBlock) => (liftFnBlockFast decompressBlockOffs decompressHints p.2 p.1 .sysv == some ir) = true)
      (decompress_shard6_blks.zipIdx 515) decompress_shard6_irs :=
  (ListForall2.append_zipIdx 555 (ListForall2.append_zipIdx 535 (ListForall2.append_zipIdx 525 (.cons decompress_blk515_lift (.cons decompress_blk516_lift (.cons decompress_blk517_lift (.cons decompress_blk518_lift (.cons decompress_blk519_lift (.cons decompress_blk520_lift (.cons decompress_blk521_lift (.cons decompress_blk522_lift (.cons decompress_blk523_lift (.cons decompress_blk524_lift .nil)))))))))) (.cons decompress_blk525_lift (.cons decompress_blk526_lift (.cons decompress_blk527_lift (.cons decompress_blk528_lift (.cons decompress_blk529_lift (.cons decompress_blk530_lift (.cons decompress_blk531_lift (.cons decompress_blk532_lift (.cons decompress_blk533_lift (.cons decompress_blk534_lift .nil))))))))))) (ListForall2.append_zipIdx 545 (.cons decompress_blk535_lift (.cons decompress_blk536_lift (.cons decompress_blk537_lift (.cons decompress_blk538_lift (.cons decompress_blk539_lift (.cons decompress_blk540_lift (.cons decompress_blk541_lift (.cons decompress_blk542_lift (.cons decompress_blk543_lift (.cons decompress_blk544_lift .nil)))))))))) (.cons decompress_blk545_lift (.cons decompress_blk546_lift (.cons decompress_blk547_lift (.cons decompress_blk548_lift (.cons decompress_blk549_lift (.cons decompress_blk550_lift (.cons decompress_blk551_lift (.cons decompress_blk552_lift (.cons decompress_blk553_lift (.cons decompress_blk554_lift .nil)))))))))))) (ListForall2.append_zipIdx 575 (ListForall2.append_zipIdx 565 (.cons decompress_blk555_lift (.cons decompress_blk556_lift (.cons decompress_blk557_lift (.cons decompress_blk558_lift (.cons decompress_blk559_lift (.cons decompress_blk560_lift (.cons decompress_blk561_lift (.cons decompress_blk562_lift (.cons decompress_blk563_lift (.cons decompress_blk564_lift .nil)))))))))) (.cons decompress_blk565_lift (.cons decompress_blk566_lift (.cons decompress_blk567_lift (.cons decompress_blk568_lift (.cons decompress_blk569_lift (.cons decompress_blk570_lift (.cons decompress_blk571_lift (.cons decompress_blk572_lift (.cons decompress_blk573_lift (.cons decompress_blk574_lift .nil))))))))))) (ListForall2.append_zipIdx 585 (.cons decompress_blk575_lift (.cons decompress_blk576_lift (.cons decompress_blk577_lift (.cons decompress_blk578_lift (.cons decompress_blk579_lift (.cons decompress_blk580_lift (.cons decompress_blk581_lift (.cons decompress_blk582_lift (.cons decompress_blk583_lift (.cons decompress_blk584_lift .nil)))))))))) (.cons decompress_blk585_lift (.cons decompress_blk586_lift (.cons decompress_blk587_lift (.cons decompress_blk588_lift (.cons decompress_blk589_lift (.cons decompress_blk590_lift (.cons decompress_blk591_lift (.cons decompress_blk592_lift (.cons decompress_blk593_lift (.cons decompress_blk594_lift .nil)))))))))))))

end Bzip2ProofLib.Decomp.BZ2_decompress
