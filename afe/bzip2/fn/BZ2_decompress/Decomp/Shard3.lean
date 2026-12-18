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

@[expose] def decompress_blkBytes_268 : List (BitVec 8) :=
  [0xf4#8, 0x03#8, 0x0b#8, 0x2a#8, 0x0b#8, 0x20#8, 0x40#8, 0xb9#8, 0xe1#8, 0x03#8, 0x18#8, 0x2a#8, 0xe6#8, 0x03#8, 0x04#8, 0xaa#8, 0xe4#8, 0x03#8, 0x05#8, 0xaa#8, 0xe5#8, 0x03#8, 0x17#8, 0x2a#8, 0xf7#8, 0x03#8, 0x19#8, 0xaa#8, 0xee#8, 0x03#8, 0x1c#8, 0x2a#8, 0xfc#8, 0x03#8, 0x02#8, 0xaa#8, 0xf3#8, 0x03#8, 0x10#8, 0x2a#8, 0xf9#8, 0x03#8, 0x1b#8, 0x2a#8, 0xef#8, 0x03#8, 0x12#8, 0x2a#8, 0xf8#8, 0x03#8, 0x15#8, 0x2a#8, 0xfb#8, 0x03#8, 0x11#8, 0x2a#8, 0x88#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_268 : FnMachBlock :=
  { startOff := 6676,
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
    term := some { inst := .b 0x220#64 } }

-- Block 268 (%0=x11, %1=x0, %2=x24, %3=x4, %4=x5, %5=x23, %6=x25, %7=x28, %8=x2, %9=x16, %10=x27, %11=x18, %12=x21, %13=x17, %14=x8, %15=x3, %16=x30, %17=x7, %18=x22, %19=x26)
@[expose] def decompress_ir_268 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %20
      .pure .trunc64to32 [20],  -- %21
      .pure .or32 [1, 0],  -- %22
      .pure (.const64 0x20#64) [],  -- %23
      .pure .add64 [22, 0],  -- %24
      .load .W32 false false 0,  -- %25
      .pure (.const32 0x0#32) [],  -- %26
      .pure .trunc64to32 [24],  -- %27
      .pure .or32 [1, 0],  -- %28
      .pure (.const64 0x0#64) [],  -- %29
      .pure .or64 [0, 26],  -- %30
      .pure (.const64 0x0#64) [],  -- %31
      .pure .or64 [0, 27],  -- %32
      .pure (.const32 0x0#32) [],  -- %33
      .pure .trunc64to32 [28],  -- %34
      .pure .or32 [1, 0],  -- %35
      .pure (.const64 0x0#64) [],  -- %36
      .pure .or64 [0, 30],  -- %37
      .pure (.const32 0x0#32) [],  -- %38
      .pure .trunc64to32 [31],  -- %39
      .pure .or32 [1, 0],  -- %40
      .pure (.const64 0x0#64) [],  -- %41
      .pure .or64 [0, 33],  -- %42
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
      .pure (.const32 0x0#32) [],  -- %55
      .pure .trunc64to32 [42],  -- %56
      .pure .or32 [1, 0],  -- %57
      .pure .zext32to64 [32],  -- %58
      .pure .zext32to64 [1],  -- %59
      .pure .zext32to64 [5],  -- %60
      .pure .zext32to64 [12],  -- %61
      .pure .zext32to64 [10],  -- %62
      .pure .zext32to64 [40],  -- %63
      .pure .zext32to64 [23],  -- %64
      .pure .zext32to64 [19],  -- %65
      .pure .zext32to64 [30],  -- %66
      .pure .zext32to64 [38]  -- %67
    ],
    term := .jump 287 [9, 53, 66, 8, 7, 6, 5, 25, 4, 3, 2, 30, 1, 35, 37, 0, 52, 51, 50, 49, 48] }

theorem decompress_blk268_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_268 decompress_blk_268 = true := by
  decide +kernel

theorem decompress_blk268_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 268 decompress_blk_268 == some decompress_ir_268) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_269 : List (BitVec 8) :=
  [0xe9#8, 0x03#8, 0x03#8, 0x2a#8, 0xf2#8, 0x4b#8, 0x00#8, 0xb9#8, 0xf2#8, 0x03#8, 0x19#8, 0xaa#8, 0xf9#8, 0x03#8, 0x02#8, 0xaa#8, 0xe2#8, 0x03#8, 0x15#8, 0x2a#8, 0xf5#8, 0x03#8, 0x09#8, 0x2a#8, 0x09#8, 0x00#8, 0x40#8, 0xf9#8, 0xe3#8, 0x03#8, 0x1e#8, 0x2a#8, 0xfe#8, 0x03#8, 0x18#8, 0x2a#8, 0xf8#8, 0x03#8, 0x10#8, 0x2a#8, 0xf0#8, 0x03#8, 0x11#8, 0x2a#8, 0xf1#8, 0x03#8, 0x1a#8, 0x2a#8, 0x2a#8, 0x09#8, 0x40#8, 0xb9#8, 0xfa#8, 0x03#8, 0x07#8, 0x2a#8, 0xe7#8, 0x03#8, 0x0b#8, 0x2a#8, 0x4a#8, 0x05#8, 0x00#8, 0x51#8, 0x04#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_269 : FnMachBlock :=
  { startOff := 6736,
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

-- Block 269 (%0=x3, %1=x18, %2=x25, %3=x2, %4=x21, %5=x0, %6=x30, %7=x24, %8=x16, %9=x17, %10=x26, %11=x7, %12=x11, %13=x8, %14=x22, %15=x6, %16=x20, %17=x15, %18=x19, %19=x28, %20=x5, %21=x23, %22=x27, %23=x14, %24=x4, %25=x1)
@[expose] def decompress_ir_269 : BasicBlock :=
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
    term := .jump 271 [9, 8, 7, 42, 44, 6, 5, 4, 3, 2, 1, 0, 36, 71, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51] }

theorem decompress_blk269_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_269 decompress_blk_269 = true := by
  decide +kernel

theorem decompress_blk269_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 269 decompress_blk_269 == some decompress_ir_269) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_270 : List (BitVec 8) :=
  [0x08#8, 0x21#8, 0x00#8, 0x31#8, 0x4a#8, 0x05#8, 0x00#8, 0x51#8, 0x85#8, 0x0c#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_270 : FnMachBlock :=
  { startOff := 6804,
    insts := [
      { inst := .addSubImm .W32 .ADDS (.gpr 8#5) (.gpr 8#5) 8#12 false },
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .bCond .PL 0x190#64 } }

-- Block 270 (%0=x8, %1=x10, %2=x30, %3=x3, %4=x4, %5=x5, %6=x23, %7=x18, %8=x28, %9=x7, %10=x25, %11=x24, %12=x27, %13=x2, %14=x16, %15=x17, %16=x21, %17=x11, %18=x0, %19=x26, %20=x9, %21=x22, %22=x6, %23=x20, %24=x15, %25=x19, %26=x14, %27=x1)
@[expose] def decompress_ir_270 : BasicBlock :=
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
    term := .condBr (.flags .PL 6) 286 [35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 2, 19, 16] 271 [1, 21, 24, 27, 30, 28, 18, 22, 23, 26, 35, 34, 17, 19, 0, 16, 15, 14, 13, 12, 29, 32, 31, 25, 11, 33, 10] }

theorem decompress_blk270_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_270 decompress_blk_270 = true := by
  decide +kernel

theorem decompress_blk270_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 270 decompress_blk_270 == some decompress_ir_270) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_271 : List (BitVec 8) :=
  [0x5f#8, 0x05#8, 0x00#8, 0x31#8, 0x00#8, 0x02#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_271 : FnMachBlock :=
  { startOff := 6816,
    insts := [
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0x40#64 } }

-- Block 271 (%0=x10, %1=x21, %2=x2, %3=x25, %4=x18, %5=x7, %6=x26, %7=x17, %8=x16, %9=x24, %10=x30, %11=x3, %12=x9, %13=x0, %14=x8, %15=x22, %16=x6, %17=x20, %18=x15, %19=x19, %20=x28, %21=x5, %22=x23, %23=x27, %24=x14, %25=x4, %26=x1)
@[expose] def decompress_ir_271 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [26],  -- %27
      .pure (.const32 0x1#32) [],  -- %28
      .pure .add32 [1, 0],  -- %29
      .pure .addFlags32 [2, 1]  -- %30
    ],
    term := .condBr (.flags .EQ 0) 274 [29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] 272 [18, 17, 16, 30, 20, 19, 5, 9, 8, 26, 10, 25, 27, 21, 7, 28, 22, 23, 29, 24, 15, 14, 13, 12, 11, 6, 4] }

theorem decompress_blk271_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_271 decompress_blk_271 = true := by
  decide +kernel

theorem decompress_blk271_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 271 decompress_blk_271 == some decompress_ir_271) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_272 : List (BitVec 8) :=
  [0x2c#8, 0x01#8, 0x40#8, 0xf9#8, 0x0b#8, 0x20#8, 0x40#8, 0xb9#8, 0x8d#8, 0x15#8, 0x40#8, 0x38#8, 0x2c#8, 0x01#8, 0x00#8, 0xf9#8, 0x0c#8, 0x41#8, 0x00#8, 0x11#8, 0xab#8, 0x21#8, 0x0b#8, 0x2a#8, 0x2d#8, 0x0d#8, 0x40#8, 0xb9#8, 0x0b#8, 0x30#8, 0x04#8, 0x29#8, 0xac#8, 0x05#8, 0x00#8, 0x31#8, 0x2a#8, 0x31#8, 0x01#8, 0x29#8, 0x23#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_272 : FnMachBlock :=
  { startOff := 6824,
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

-- Block 272 (%0=x9, %1=x0, %2=x8, %3=x10, %4=x30, %5=x3, %6=x4, %7=x5, %8=x23, %9=x18, %10=x28, %11=x7, %12=x25, %13=x24, %14=x27, %15=x2, %16=x16, %17=x17, %18=x21, %19=x26, %20=x22, %21=x6, %22=x20, %23=x15, %24=x19, %25=x14, %26=x1)
@[expose] def decompress_ir_272 : BasicBlock :=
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
    term := .condBr (.flags .CC 9) 270 [57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 1, 58, 40, 59, 39, 38, 37, 36, 35, 34, 33] 273 [59, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 0, 58, 40, 39, 38, 37, 36, 35, 34, 33] }

theorem decompress_blk272_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_272 decompress_blk_272 = true := by
  decide +kernel

theorem decompress_blk272_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 272 decompress_blk_272 == some decompress_ir_272) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_273 : List (BitVec 8) :=
  [0x2c#8, 0x11#8, 0x40#8, 0xb9#8, 0x8c#8, 0x05#8, 0x00#8, 0x11#8, 0x2c#8, 0x11#8, 0x00#8, 0xb9#8, 0xed#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_273 : FnMachBlock :=
  { startOff := 6868,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 12#5) (.gpr 12#5) 1#12 false },
      { inst := .str .W32 (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) }
    ],
    term := some { inst := .b 0xffffffffffffffb4#64 } }

-- Block 273 (%0=x9, %1=x8, %2=x10, %3=x30, %4=x3, %5=x4, %6=x5, %7=x23, %8=x18, %9=x28, %10=x7, %11=x25, %12=x24, %13=x27, %14=x2, %15=x16, %16=x17, %17=x21, %18=x11, %19=x0, %20=x26, %21=x22, %22=x6, %23=x20, %24=x15, %25=x19, %26=x14, %27=x1)
@[expose] def decompress_ir_273 : BasicBlock :=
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
    term := .jump 270 [33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 34, 13, 12, 11, 10, 9, 8, 7] }

theorem decompress_blk273_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_273 decompress_blk_273 = true := by
  decide +kernel

theorem decompress_blk273_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 273 decompress_blk_273 == some decompress_ir_273) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_274 : List (BitVec 8) :=
  [0xe8#8, 0x03#8, 0x15#8, 0x2a#8, 0xf5#8, 0x03#8, 0x02#8, 0x2a#8, 0xe2#8, 0x03#8, 0x19#8, 0xaa#8, 0xf9#8, 0x03#8, 0x12#8, 0xaa#8, 0xf2#8, 0x4b#8, 0x40#8, 0xb9#8, 0xe0#8, 0x03#8, 0x1f#8, 0x2a#8, 0xeb#8, 0x03#8, 0x07#8, 0x2a#8, 0xe7#8, 0x03#8, 0x1a#8, 0x2a#8, 0xfa#8, 0x03#8, 0x11#8, 0x2a#8, 0xf1#8, 0x03#8, 0x10#8, 0x2a#8, 0xf0#8, 0x03#8, 0x18#8, 0x2a#8, 0xf8#8, 0x03#8, 0x1e#8, 0x2a#8, 0xfe#8, 0x03#8, 0x03#8, 0x2a#8, 0xe3#8, 0x03#8, 0x08#8, 0x2a#8, 0xe6#8, 0x04#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_274 : FnMachBlock :=
  { startOff := 6884,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 8#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 21#5) (.xzr) (.gpr 2#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 25#5) (.xzr) (.gpr 18#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 18#5) (.Offset (.sp) 0x48#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 0#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.xzr) (.gpr 7#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 7#5) (.xzr) (.gpr 26#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 26#5) (.xzr) (.gpr 17#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 17#5) (.xzr) (.gpr 16#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 16#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 24#5) (.xzr) (.gpr 30#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 30#5) (.xzr) (.gpr 3#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 3#5) (.xzr) (.gpr 8#5) .LSL 0 }
    ],
    term := some { inst := .b 0x1398#64 } }

-- Block 274 (%0=x21, %1=x2, %2=x25, %3=x18, %4=x7, %5=x26, %6=x17, %7=x16, %8=x24, %9=x30, %10=x3, %11=x22, %12=x6, %13=x20, %14=x15, %15=x19, %16=x28, %17=x5, %18=x23, %19=x27, %20=x14, %21=x4, %22=x1)
@[expose] def decompress_ir_274 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %23
      .pure .trunc64to32 [23],  -- %24
      .pure .or32 [1, 0],  -- %25
      .pure (.const32 0x0#32) [],  -- %26
      .pure .trunc64to32 [25],  -- %27
      .pure .or32 [1, 0],  -- %28
      .pure (.const64 0x0#64) [],  -- %29
      .pure .or64 [0, 27],  -- %30
      .pure (.const64 0x0#64) [],  -- %31
      .pure .or64 [0, 28],  -- %32
      .pure (.allocaAddr 0 48) [],  -- %33
      .load .W32 false false 0,  -- %34
      .pure (.const32 0x0#32) [],  -- %35
      .pure (.const32 0x0#32) [],  -- %36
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
      .pure (.const32 0x0#32) [],  -- %47
      .pure .trunc64to32 [40],  -- %48
      .pure .or32 [1, 0],  -- %49
      .pure (.const32 0x0#32) [],  -- %50
      .pure .trunc64to32 [42],  -- %51
      .pure .or32 [1, 0],  -- %52
      .pure (.const32 0x0#32) [],  -- %53
      .pure .trunc64to32 [44],  -- %54
      .pure .or32 [1, 0],  -- %55
      .pure (.const32 0x0#32) [],  -- %56
      .pure .trunc64to32 [46],  -- %57
      .pure .or32 [1, 0],  -- %58
      .pure (.const32 0x0#32) [],  -- %59
      .pure .or32 [0, 34],  -- %60
      .pure .zext32to64 [2],  -- %61
      .pure .zext32to64 [21],  -- %62
      .pure .zext32to64 [28],  -- %63
      .pure .zext32to64 [3],  -- %64
      .pure .zext32to64 [36],  -- %65
      .pure .zext32to64 [16],  -- %66
      .pure .zext32to64 [23],  -- %67
      .pure .zext32to64 [15],  -- %68
      .pure .zext32to64 [13],  -- %69
      .pure .zext32to64 [23],  -- %70
      .pure .zext32to64 [33]  -- %71
    ],
    term := .jump 475 [60, 59, 10, 58, 9, 57, 56, 8, 41, 7, 6, 55, 54, 5, 53, 4, 3, 52, 2, 1, 51, 50, 39, 49, 0] }

theorem decompress_blk274_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_274 decompress_blk_274 = true := by
  decide +kernel

theorem decompress_blk274_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 274 decompress_blk_274 == some decompress_ir_274) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_275 : List (BitVec 8) :=
  [0x09#8, 0x00#8, 0x40#8, 0xf9#8, 0x2a#8, 0x09#8, 0x40#8, 0xb9#8, 0x4a#8, 0x05#8, 0x00#8, 0x51#8, 0x04#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_275 : FnMachBlock :=
  { startOff := 6944,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 9#5) 0x8#64) },
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .b 0x10#64 } }

-- Block 275 (%0=x0, %1=x8, %2=x7, %3=x26, %4=x22, %5=x6, %6=x30, %7=x20, %8=x15, %9=x19, %10=x18, %11=x2, %12=x3, %13=x21, %14=x28, %15=x5, %16=x17, %17=x23, %18=x16, %19=x27, %20=x24, %21=x14, %22=x4, %23=x25, %24=x1)
@[expose] def decompress_ir_275 : BasicBlock :=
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
    term := .jump 277 [0, 6, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7] }

theorem decompress_blk275_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_275 decompress_blk_275 = true := by
  decide +kernel

theorem decompress_blk275_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 275 decompress_blk_275 == some decompress_ir_275) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_276 : List (BitVec 8) :=
  [0x08#8, 0x21#8, 0x00#8, 0x31#8, 0x4a#8, 0x05#8, 0x00#8, 0x51#8, 0x65#8, 0xf5#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_276 : FnMachBlock :=
  { startOff := 6960,
    insts := [
      { inst := .addSubImm .W32 .ADDS (.gpr 8#5) (.gpr 8#5) 8#12 false },
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .bCond .PL 0xfffffffffffffeac#64 } }

-- Block 276 (%0=x8, %1=x10, %2=x11, %3=x7, %4=x26, %5=x0, %6=x9, %7=x22, %8=x6, %9=x30, %10=x20, %11=x15, %12=x19, %13=x18, %14=x2, %15=x3, %16=x21, %17=x28, %18=x5, %19=x17, %20=x23, %21=x16, %22=x27, %23=x24, %24=x14, %25=x4, %26=x25, %27=x1)
@[expose] def decompress_ir_276 : BasicBlock :=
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
    term := .condBr (.flags .PL 6) 266 [35, 2, 34, 33, 32, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10] 277 [1, 31, 32, 0, 34, 33, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10] }

theorem decompress_blk276_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_276 decompress_blk_276 = true := by
  decide +kernel

theorem decompress_blk276_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 276 decompress_blk_276 == some decompress_ir_276) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_277 : List (BitVec 8) :=
  [0x5f#8, 0x05#8, 0x00#8, 0x31#8, 0x60#8, 0x59#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_277 : FnMachBlock :=
  { startOff := 6972,
    insts := [
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0xb2c#64 } }

-- Block 277 (%0=x10, %1=x9, %2=x0, %3=x8, %4=x7, %5=x26, %6=x22, %7=x6, %8=x30, %9=x20, %10=x15, %11=x19, %12=x18, %13=x2, %14=x3, %15=x21, %16=x28, %17=x5, %18=x17, %19=x23, %20=x16, %21=x27, %22=x24, %23=x14, %24=x4, %25=x25, %26=x1)
@[expose] def decompress_ir_277 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [26],  -- %27
      .pure (.const32 0x1#32) [],  -- %28
      .pure .add32 [1, 0],  -- %29
      .pure .addFlags32 [2, 1]  -- %30
    ],
    term := .condBr (.flags .EQ 0) 401 [26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] 278 [29, 28, 27, 30, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk277_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_277 decompress_blk_277 = true := by
  decide +kernel

theorem decompress_blk277_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 277 decompress_blk_277 == some decompress_ir_277) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_278 : List (BitVec 8) :=
  [0x2c#8, 0x01#8, 0x40#8, 0xf9#8, 0x0b#8, 0x20#8, 0x40#8, 0xb9#8, 0x8d#8, 0x15#8, 0x40#8, 0x38#8, 0x2c#8, 0x01#8, 0x00#8, 0xf9#8, 0x0c#8, 0x41#8, 0x00#8, 0x11#8, 0xab#8, 0x21#8, 0x0b#8, 0x2a#8, 0x2d#8, 0x0d#8, 0x40#8, 0xb9#8, 0x0b#8, 0x30#8, 0x04#8, 0x29#8, 0xac#8, 0x05#8, 0x00#8, 0x31#8, 0x2a#8, 0x31#8, 0x01#8, 0x29#8, 0x23#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_278 : FnMachBlock :=
  { startOff := 6980,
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

-- Block 278 (%0=x9, %1=x0, %2=x8, %3=x10, %4=x7, %5=x26, %6=x22, %7=x6, %8=x30, %9=x20, %10=x15, %11=x19, %12=x18, %13=x2, %14=x3, %15=x21, %16=x28, %17=x5, %18=x17, %19=x23, %20=x16, %21=x27, %22=x24, %23=x14, %24=x4, %25=x25, %26=x1)
@[expose] def decompress_ir_278 : BasicBlock :=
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
    term := .condBr (.flags .CC 9) 276 [57, 56, 1, 55, 54, 58, 59, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33] 279 [59, 57, 56, 0, 55, 54, 58, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33] }

theorem decompress_blk278_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_278 decompress_blk_278 = true := by
  decide +kernel

theorem decompress_blk278_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 278 decompress_blk_278 == some decompress_ir_278) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_279 : List (BitVec 8) :=
  [0x2c#8, 0x11#8, 0x40#8, 0xb9#8, 0x8c#8, 0x05#8, 0x00#8, 0x11#8, 0x2c#8, 0x11#8, 0x00#8, 0xb9#8, 0xed#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_279 : FnMachBlock :=
  { startOff := 7024,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 12#5) (.gpr 12#5) 1#12 false },
      { inst := .str .W32 (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) }
    ],
    term := some { inst := .b 0xffffffffffffffb4#64 } }

-- Block 279 (%0=x9, %1=x8, %2=x10, %3=x11, %4=x7, %5=x26, %6=x0, %7=x22, %8=x6, %9=x30, %10=x20, %11=x15, %12=x19, %13=x18, %14=x2, %15=x3, %16=x21, %17=x28, %18=x5, %19=x17, %20=x23, %21=x16, %22=x27, %23=x24, %24=x14, %25=x4, %26=x25, %27=x1)
@[expose] def decompress_ir_279 : BasicBlock :=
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
    term := .jump 276 [33, 32, 31, 30, 29, 28, 34, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7] }

theorem decompress_blk279_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_279 decompress_blk_279 = true := by
  decide +kernel

theorem decompress_blk279_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 279 decompress_blk_279 == some decompress_ir_279) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_280 : List (BitVec 8) :=
  [0x09#8, 0x00#8, 0x40#8, 0xf9#8, 0xf1#8, 0x03#8, 0x1b#8, 0x2a#8, 0xf5#8, 0x03#8, 0x18#8, 0x2a#8, 0xf2#8, 0x03#8, 0x0f#8, 0x2a#8, 0xfb#8, 0x03#8, 0x19#8, 0x2a#8, 0xf0#8, 0x03#8, 0x13#8, 0x2a#8, 0x2a#8, 0x09#8, 0x40#8, 0xb9#8, 0xe2#8, 0x03#8, 0x1c#8, 0xaa#8, 0xe7#8, 0x03#8, 0x14#8, 0x2a#8, 0xfc#8, 0x03#8, 0x0e#8, 0x2a#8, 0xf9#8, 0x03#8, 0x17#8, 0xaa#8, 0xf7#8, 0x03#8, 0x05#8, 0x2a#8, 0xaf#8, 0xd3#8, 0x7a#8, 0x29#8, 0xe5#8, 0x03#8, 0x04#8, 0xaa#8, 0xe4#8, 0x03#8, 0x06#8, 0xaa#8, 0xf8#8, 0x03#8, 0x01#8, 0x2a#8, 0xb3#8, 0x1b#8, 0x7c#8, 0xa9#8, 0xba#8, 0x03#8, 0x5f#8, 0xb8#8, 0xae#8, 0x07#8, 0x7e#8, 0xa9#8, 0x4a#8, 0x05#8, 0x00#8, 0x51#8, 0x04#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_280 : FnMachBlock :=
  { startOff := 7040,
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

-- Block 280 (%0=x0, %1=x27, %2=x24, %3=x15, %4=x25, %5=x19, %6=x28, %7=x20, %8=x14, %9=x23, %10=x5, %11=x4, %12=x6, %13=x1, %14=x8, %15=x22, %16=x30, %17=x3)
@[expose] def decompress_ir_280 : BasicBlock :=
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
    term := .jump 282 [12, 74, 92, 78, 11, 10, 77, 24, 76, 9, 8, 25, 7, 54, 75, 6, 5, 34, 4, 3, 2, 1, 0, 16, 32, 46, 15] }

theorem decompress_blk280_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_280 decompress_blk_280 = true := by
  decide +kernel

theorem decompress_blk280_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 280 decompress_blk_280 == some decompress_ir_280) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_281 : List (BitVec 8) :=
  [0x08#8, 0x21#8, 0x00#8, 0x31#8, 0x4a#8, 0x05#8, 0x00#8, 0x51#8, 0xc5#8, 0xee#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_281 : FnMachBlock :=
  { startOff := 7124,
    insts := [
      { inst := .addSubImm .W32 .ADDS (.gpr 8#5) (.gpr 8#5) 8#12 false },
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .bCond .PL 0xfffffffffffffdd8#64 } }

-- Block 281 (%0=x8, %1=x10, %2=x11, %3=x7, %4=x0, %5=x9, %6=x26, %7=x22, %8=x6, %9=x30, %10=x20, %11=x15, %12=x19, %13=x18, %14=x2, %15=x3, %16=x21, %17=x28, %18=x5, %19=x17, %20=x23, %21=x16, %22=x27, %23=x24, %24=x14, %25=x4, %26=x25, %27=x1)
@[expose] def decompress_ir_281 : BasicBlock :=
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
    term := .condBr (.flags .PL 6) 263 [35, 2, 34, 33, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10] 282 [1, 32, 33, 0, 34, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10] }

theorem decompress_blk281_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_281 decompress_blk_281 = true := by
  decide +kernel

theorem decompress_blk281_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 281 decompress_blk_281 == some decompress_ir_281) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_282 : List (BitVec 8) :=
  [0x5f#8, 0x05#8, 0x00#8, 0x31#8, 0x40#8, 0x54#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_282 : FnMachBlock :=
  { startOff := 7136,
    insts := [
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0xa88#64 } }

-- Block 282 (%0=x10, %1=x9, %2=x0, %3=x8, %4=x7, %5=x26, %6=x22, %7=x6, %8=x30, %9=x20, %10=x15, %11=x19, %12=x18, %13=x2, %14=x3, %15=x21, %16=x28, %17=x5, %18=x17, %19=x23, %20=x16, %21=x27, %22=x24, %23=x14, %24=x4, %25=x25, %26=x1)
@[expose] def decompress_ir_282 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [26],  -- %27
      .pure (.const32 0x1#32) [],  -- %28
      .pure .add32 [1, 0],  -- %29
      .pure .addFlags32 [2, 1]  -- %30
    ],
    term := .condBr (.flags .EQ 0) 401 [26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] 283 [29, 28, 27, 30, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk282_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_282 decompress_blk_282 = true := by
  decide +kernel

theorem decompress_blk282_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 282 decompress_blk_282 == some decompress_ir_282) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_283 : List (BitVec 8) :=
  [0x2c#8, 0x01#8, 0x40#8, 0xf9#8, 0x0b#8, 0x20#8, 0x40#8, 0xb9#8, 0x8d#8, 0x15#8, 0x40#8, 0x38#8, 0x2c#8, 0x01#8, 0x00#8, 0xf9#8, 0x0c#8, 0x41#8, 0x00#8, 0x11#8, 0xab#8, 0x21#8, 0x0b#8, 0x2a#8, 0x2d#8, 0x0d#8, 0x40#8, 0xb9#8, 0x0b#8, 0x30#8, 0x04#8, 0x29#8, 0xac#8, 0x05#8, 0x00#8, 0x31#8, 0x2a#8, 0x31#8, 0x01#8, 0x29#8, 0x23#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_283 : FnMachBlock :=
  { startOff := 7144,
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

-- Block 283 (%0=x9, %1=x0, %2=x8, %3=x10, %4=x7, %5=x26, %6=x22, %7=x6, %8=x30, %9=x20, %10=x15, %11=x19, %12=x18, %13=x2, %14=x3, %15=x21, %16=x28, %17=x5, %18=x17, %19=x23, %20=x16, %21=x27, %22=x24, %23=x14, %24=x4, %25=x25, %26=x1)
@[expose] def decompress_ir_283 : BasicBlock :=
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
    term := .condBr (.flags .CC 9) 281 [57, 56, 1, 55, 58, 59, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33] 284 [59, 57, 56, 0, 55, 58, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33] }

theorem decompress_blk283_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_283 decompress_blk_283 = true := by
  decide +kernel

theorem decompress_blk283_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 283 decompress_blk_283 == some decompress_ir_283) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_284 : List (BitVec 8) :=
  [0x2c#8, 0x11#8, 0x40#8, 0xb9#8, 0x8c#8, 0x05#8, 0x00#8, 0x11#8, 0x2c#8, 0x11#8, 0x00#8, 0xb9#8, 0xed#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_284 : FnMachBlock :=
  { startOff := 7188,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 12#5) (.gpr 12#5) 1#12 false },
      { inst := .str .W32 (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) }
    ],
    term := some { inst := .b 0xffffffffffffffb4#64 } }

-- Block 284 (%0=x9, %1=x8, %2=x10, %3=x11, %4=x7, %5=x0, %6=x26, %7=x22, %8=x6, %9=x30, %10=x20, %11=x15, %12=x19, %13=x18, %14=x2, %15=x3, %16=x21, %17=x28, %18=x5, %19=x17, %20=x23, %21=x16, %22=x27, %23=x24, %24=x14, %25=x4, %26=x25, %27=x1)
@[expose] def decompress_ir_284 : BasicBlock :=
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
    term := .jump 281 [33, 32, 31, 30, 29, 34, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7] }

theorem decompress_blk284_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_284 decompress_blk_284 = true := by
  decide +kernel

theorem decompress_blk284_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 284 decompress_blk_284 == some decompress_ir_284) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_285 : List (BitVec 8) :=
  [0x60#8, 0x00#8, 0x80#8, 0x12#8, 0x93#8, 0x02#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_285 : FnMachBlock :=
  { startOff := 7204,
    insts := [
      { inst := .moveWide .W32 .MOVN (.gpr 0#5) 0x3#16 0 }
    ],
    term := some { inst := .b 0xa4c#64 } }

-- Block 285 (%0=x26, %1=x22, %2=x6, %3=x30, %4=x20, %5=x11, %6=x15, %7=x19, %8=x18, %9=x2, %10=x3, %11=x21, %12=x28, %13=x5, %14=x17, %15=x23, %16=x16, %17=x27, %18=x24, %19=x14, %20=x4, %21=x25, %22=x1)
@[expose] def decompress_ir_285 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0xfffffffc#32) [],  -- %23
      .pure .zext32to64 [0]  -- %24
    ],
    term := .jump 403 [24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 0] }

theorem decompress_blk285_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_285 decompress_blk_285 = true := by
  decide +kernel

theorem decompress_blk285_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 285 decompress_blk_285 == some decompress_ir_285) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_286 : List (BitVec 8) :=
  [0xef#8, 0x4b#8, 0x40#8, 0xb9#8, 0xe1#8, 0x03#8, 0x1e#8, 0x2a#8, 0xfe#8, 0x03#8, 0x03#8, 0x2a#8, 0xe6#8, 0x03#8, 0x04#8, 0xaa#8, 0xe4#8, 0x03#8, 0x05#8, 0xaa#8, 0xe5#8, 0x03#8, 0x17#8, 0x2a#8, 0xf7#8, 0x03#8, 0x12#8, 0xaa#8, 0xee#8, 0x03#8, 0x1c#8, 0x2a#8, 0xf4#8, 0x03#8, 0x07#8, 0x2a#8, 0xfc#8, 0x03#8, 0x19#8, 0xaa#8, 0xf3#8, 0x03#8, 0x18#8, 0x2a#8, 0xf9#8, 0x03#8, 0x1b#8, 0x2a#8, 0xf8#8, 0x03#8, 0x02#8, 0x2a#8, 0xfb#8, 0x03#8, 0x10#8, 0x2a#8, 0xfa#8, 0x03#8, 0x11#8, 0x2a#8, 0xe3#8, 0x03#8, 0x15#8, 0x2a#8]

@[expose] def decompress_blk_286 : FnMachBlock :=
  { startOff := 7212,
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

-- Block 286 (%0=x30, %1=x3, %2=x4, %3=x5, %4=x23, %5=x18, %6=x28, %7=x7, %8=x25, %9=x24, %10=x27, %11=x2, %12=x16, %13=x17, %14=x21, %15=x11, %16=x8, %17=x0, %18=x22)
@[expose] def decompress_ir_286 : BasicBlock :=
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
      .pure .zext32to64 [6],  -- %62
      .pure .zext32to64 [10],  -- %63
      .pure .zext32to64 [14],  -- %64
      .pure .zext32to64 [44],  -- %65
      .pure .zext32to64 [24],  -- %66
      .pure .zext32to64 [28],  -- %67
      .pure .zext32to64 [21],  -- %68
      .pure .zext32to64 [35],  -- %69
      .pure .zext32to64 [46],  -- %70
      .pure .zext32to64 [9],  -- %71
      .pure .zext32to64 [45],  -- %72
      .pure .zext32to64 [14]  -- %73
    ],
    term := .jump 287 [58, 57, 56, 11, 10, 9, 8, 30, 7, 6, 5, 38, 4, 43, 45, 3, 2, 1, 66, 55, 0] }

theorem decompress_blk286_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_286 decompress_blk_286 = true := by
  decide +kernel

theorem decompress_blk286_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 286 decompress_blk_286 == some decompress_ir_286) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_287 : List (BitVec 8) :=
  [0x69#8, 0x25#8, 0xc8#8, 0x1a#8, 0x08#8, 0x24#8, 0x00#8, 0xb9#8, 0x29#8, 0x1d#8, 0x00#8, 0x12#8, 0x3f#8, 0x4d#8, 0x01#8, 0x71#8, 0xa1#8, 0x77#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_287 : FnMachBlock :=
  { startOff := 7276,
    insts := [
      { inst := .dataProc2 .W32 .LSRV (.gpr 9#5) (.gpr 11#5) (.gpr 8#5) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) },
      { inst := .logicalImm .W32 .AND (.gpr 9#5) (.gpr 9#5) 0xff000000ff#64 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 9#5) 83#12 false }
    ],
    term := some { inst := .bCond .NE 0xef4#64 } }

-- Block 287 (%0=x11, %1=x8, %2=x0, %3=x27, %4=x24, %5=x25, %6=x15, %7=x28, %8=x20, %9=x14, %10=x19, %11=x23, %12=x5, %13=x4, %14=x6, %15=x1, %16=x3, %17=x30, %18=x7, %19=x22, %20=x26)
@[expose] def decompress_ir_287 : BasicBlock :=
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
      .pure (.const32 0x53#32) [],  -- %29
      .pure .sub32 [1, 0],  -- %30
      .pure .subFlags32 [2, 1]  -- %31
    ],
    term := .condBr (.flags .NE 0) 445 [28, 27, 25, 26, 24, 23, 22, 21, 20, 19, 18, 17, 16, 12, 14, 15, 11] 288 [30, 29, 28, 27, 26, 25, 16, 24, 21, 17, 19, 15, 14, 20, 22, 23, 18, 13, 12, 11] }

theorem decompress_blk287_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_287 decompress_blk_287 = true := by
  decide +kernel

theorem decompress_blk287_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 287 decompress_blk_287 == some decompress_ir_287) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_288 : List (BitVec 8) :=
  [0x69#8, 0x02#8, 0x80#8, 0x52#8, 0x08#8, 0x21#8, 0x00#8, 0x71#8, 0x09#8, 0x08#8, 0x00#8, 0xb9#8, 0x4b#8, 0x2e#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_288 : FnMachBlock :=
  { startOff := 7296,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x13#16 0 },
      { inst := .addSubImm .W32 .SUBS (.gpr 8#5) (.gpr 8#5) 8#12 false },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 0#5) 0x8#64) }
    ],
    term := some { inst := .bCond .LT 0x5c8#64 } }

-- Block 288 (%0=x8, %1=x0, %2=x27, %3=x24, %4=x25, %5=x15, %6=x1, %7=x28, %8=x19, %9=x6, %10=x5, %11=x3, %12=x30, %13=x23, %14=x14, %15=x20, %16=x4, %17=x7, %18=x22, %19=x26)
@[expose] def decompress_ir_288 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x13#32) [],  -- %20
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
    term := .condBr (.flags .LT 4) 361 [27, 26, 25, 24, 1, 23, 21, 13, 14, 20, 15, 18, 12, 19, 22, 10, 16, 17, 9, 11] 289 [27, 26, 25, 24, 0, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9] }

theorem decompress_blk288_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_288 decompress_blk_288 = true := by
  decide +kernel

theorem decompress_blk288_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 288 decompress_blk_288 == some decompress_ir_288) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_289 : List (BitVec 8) :=
  [0x0b#8, 0x20#8, 0x40#8, 0xb9#8, 0xf1#8, 0x03#8, 0x1b#8, 0x2a#8, 0xf5#8, 0x03#8, 0x18#8, 0x2a#8, 0xfb#8, 0x03#8, 0x19#8, 0x2a#8]

@[expose] def decompress_blk_289 : FnMachBlock :=
  { startOff := 7312,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.gpr 0#5) 0x20#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 17#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 21#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 27#5) (.xzr) (.gpr 25#5) .LSL 0 }
    ],
    term := none }

-- Block 289 (%0=x0, %1=x27, %2=x24, %3=x25, %4=x8, %5=x15, %6=x1, %7=x28, %8=x19, %9=x6, %10=x5, %11=x3, %12=x30, %13=x23, %14=x14, %15=x20, %16=x4, %17=x7, %18=x22, %19=x26)
@[expose] def decompress_ir_289 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x20#64) [],  -- %20
      .pure .add64 [20, 0],  -- %21
      .load .W32 false false 0,  -- %22
      .pure (.const32 0x0#32) [],  -- %23
      .pure .trunc64to32 [22],  -- %24
      .pure .or32 [1, 0],  -- %25
      .pure (.const32 0x0#32) [],  -- %26
      .pure .trunc64to32 [24],  -- %27
      .pure .or32 [1, 0],  -- %28
      .pure (.const32 0x0#32) [],  -- %29
      .pure .trunc64to32 [26],  -- %30
      .pure .or32 [1, 0],  -- %31
      .pure .zext32to64 [9],  -- %32
      .pure .zext32to64 [7],  -- %33
      .pure .zext32to64 [5],  -- %34
      .pure .zext32to64 [3]  -- %35
    ],
    term := .jump 290 [3, 31, 35, 2, 30, 29, 28, 32, 27, 26, 25, 33, 24, 23, 22, 21, 20, 19, 18, 17, 1, 0, 16] }

theorem decompress_blk289_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_289 decompress_blk_289 = true := by
  decide +kernel

theorem decompress_blk289_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 289 decompress_blk_289 == some decompress_ir_289) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_290 : List (BitVec 8) :=
  [0x69#8, 0x25#8, 0xc8#8, 0x1a#8, 0x08#8, 0x24#8, 0x00#8, 0xb9#8, 0x29#8, 0x1d#8, 0x00#8, 0x12#8, 0x3f#8, 0x65#8, 0x01#8, 0x71#8, 0xc1#8, 0x30#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_290 : FnMachBlock :=
  { startOff := 7328,
    insts := [
      { inst := .dataProc2 .W32 .LSRV (.gpr 9#5) (.gpr 11#5) (.gpr 8#5) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) },
      { inst := .logicalImm .W32 .AND (.gpr 9#5) (.gpr 9#5) 0xff000000ff#64 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 9#5) 89#12 false }
    ],
    term := some { inst := .bCond .NE 0x618#64 } }

-- Block 290 (%0=x11, %1=x8, %2=x0, %3=x17, %4=x15, %5=x1, %6=x28, %7=x25, %8=x19, %9=x6, %10=x5, %11=x24, %12=x3, %13=x30, %14=x23, %15=x14, %16=x20, %17=x4, %18=x7, %19=x22, %20=x21, %21=x27, %22=x26)
@[expose] def decompress_ir_290 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [22],  -- %23
      .pure .trunc64to32 [22],  -- %24
      .pure .lsr32 [1, 0],  -- %25
      .pure (.const64 0x24#64) [],  -- %26
      .pure .add64 [24, 0],  -- %27
      .pure .trunc64to32 [26],  -- %28
      .store .W32 1 0,  -- effect
      .pure (.const32 0xff#32) [],  -- %29
      .pure .and32 [4, 0],  -- %30
      .pure (.const32 0x59#32) [],  -- %31
      .pure .sub32 [1, 0],  -- %32
      .pure .subFlags32 [2, 1]  -- %33
    ],
    term := .condBr (.flags .NE 0) 367 [29, 27, 17, 18, 25, 19, 23, 16, 24, 28, 14, 20, 21, 13, 30, 12, 11] 291 [31, 30, 28, 27, 26, 25, 24, 23, 22, 21, 29, 20, 19, 18, 17, 16, 15, 14, 11] }

theorem decompress_blk290_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_290 decompress_blk_290 = true := by
  decide +kernel

theorem decompress_blk290_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 290 decompress_blk_290 == some decompress_ir_290) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_291 : List (BitVec 8) :=
  [0x08#8, 0x24#8, 0x46#8, 0x29#8, 0xfb#8, 0x03#8, 0x11#8, 0x2a#8, 0x02#8, 0x05#8, 0x00#8, 0x11#8, 0x3f#8, 0x09#8, 0x00#8, 0x71#8, 0x02#8, 0x30#8, 0x00#8, 0xb9#8, 0x4a#8, 0x33#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_291 : FnMachBlock :=
  { startOff := 7348,
    insts := [
      { inst := .ldp .W32 false (.gpr 8#5) (.gpr 9#5) (.Offset (.gpr 0#5) 0x30#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 27#5) (.xzr) (.gpr 17#5) .LSL 0 },
      { inst := .addSubImm .W32 .ADD (.gpr 2#5) (.gpr 8#5) 1#12 false },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 9#5) 2#12 false },
      { inst := .str .W32 (.gpr 2#5) (.Offset (.gpr 0#5) 0x30#64) }
    ],
    term := some { inst := .bCond .GE 0x668#64 } }

-- Block 291 (%0=x0, %1=x17, %2=x1, %3=x28, %4=x25, %5=x19, %6=x6, %7=x5, %8=x24, %9=x3, %10=x15, %11=x30, %12=x23, %13=x14, %14=x20, %15=x4, %16=x7, %17=x22, %18=x26)
@[expose] def decompress_ir_291 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x30#64) [],  -- %19
      .pure .add64 [19, 0],  -- %20
      .load .X64 false true 0,  -- %21
      .pure .trunc64to32 [0],  -- %22
      .pure (.lsr64Imm 32) [1],  -- %23
      .pure .trunc64to32 [0],  -- %24
      .pure (.const32 0x0#32) [],  -- %25
      .pure .trunc64to32 [24],  -- %26
      .pure .or32 [1, 0],  -- %27
      .pure (.const32 0x1#32) [],  -- %28
      .pure .add32 [6, 0],  -- %29
      .pure (.const32 0x2#32) [],  -- %30
      .pure .sub32 [6, 0],  -- %31
      .pure .subFlags32 [7, 1],  -- %32
      .pure (.const64 0x30#64) [],  -- %33
      .pure .add64 [33, 0],  -- %34
      .store .W32 0 5,  -- effect
      .pure .zext32to64 [7],  -- %35
      .pure .zext32to64 [6],  -- %36
      .pure .zext32to64 [9]  -- %37
    ],
    term := .condBr (.flags .GE 5) 371 [35, 37, 34, 33, 32, 31, 30, 29, 2, 28, 27, 26, 25, 24, 23, 22, 1, 21, 20, 19] 292 [37, 0, 29, 27, 33, 25, 34, 23, 24, 32, 30, 22, 31, 35, 20, 26, 28, 19] }

theorem decompress_blk291_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_291 decompress_blk_291 = true := by
  decide +kernel

theorem decompress_blk291_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 291 decompress_blk_291 == some decompress_ir_291) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_292 : List (BitVec 8) :=
  [0x1f#8, 0x68#8, 0x0c#8, 0xb9#8]

@[expose] def decompress_blk_292 : FnMachBlock :=
  { startOff := 7372,
    insts := [
      { inst := .str .W32 (.xzr) (.Offset (.gpr 0#5) 0xc68#64) }
    ],
    term := none }

-- Block 292 (%0=x0, %1=x27, %2=x24, %3=x15, %4=x25, %5=x23, %6=x28, %7=x20, %8=x14, %9=x19, %10=x5, %11=x4, %12=x6, %13=x1, %14=x22, %15=x30, %16=x3, %17=x26)
@[expose] def decompress_ir_292 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0xc68#64) [],  -- %18
      .pure .add64 [18, 0],  -- %19
      .pure (.const32 0x0#32) [],  -- %20
      .store .W32 1 0  -- effect
    ],
    term := .jump 293 [20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3] }

theorem decompress_blk292_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_292 decompress_blk_292 = true := by
  decide +kernel

theorem decompress_blk292_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 292 decompress_blk_292 == some decompress_ir_292) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_293 : List (BitVec 8) :=
  [0x08#8, 0x24#8, 0x40#8, 0xb9#8, 0x89#8, 0x02#8, 0x80#8, 0x52#8, 0x09#8, 0x08#8, 0x00#8, 0xb9#8, 0x08#8, 0x21#8, 0x00#8, 0x71#8, 0x8b#8, 0x28#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_293 : FnMachBlock :=
  { startOff := 7376,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x14#16 0 },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 0#5) 0x8#64) },
      { inst := .addSubImm .W32 .SUBS (.gpr 8#5) (.gpr 8#5) 8#12 false }
    ],
    term := some { inst := .bCond .LT 0x510#64 } }

-- Block 293 (%0=x0, %1=x27, %2=x24, %3=x15, %4=x25, %5=x23, %6=x28, %7=x20, %8=x14, %9=x19, %10=x5, %11=x4, %12=x6, %13=x1, %14=x22, %15=x30, %16=x3, %17=x26)
@[expose] def decompress_ir_293 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x24#64) [],  -- %18
      .pure .add64 [18, 0],  -- %19
      .load .W32 false false 0,  -- %20
      .pure (.const32 0x14#32) [],  -- %21
      .pure (.const64 0x8#64) [],  -- %22
      .pure .add64 [22, 0],  -- %23
      .store .W32 0 2,  -- effect
      .pure (.const32 0x8#32) [],  -- %24
      .pure .sub32 [4, 0],  -- %25
      .pure .subFlags32 [5, 1],  -- %26
      .pure .zext32to64 [1],  -- %27
      .pure .zext32to64 [2]  -- %28
    ],
    term := .condBr (.flags .LT 2) 356 [28, 27, 1, 26, 25, 24, 22, 21, 20, 19, 23, 18, 17, 16, 15, 14, 13, 12, 11] 294 [28, 0, 27, 26, 24, 23, 22, 21, 20, 25, 19, 18, 17, 16, 15, 14, 13, 12, 11] }

theorem decompress_blk293_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_293 decompress_blk_293 = true := by
  decide +kernel

theorem decompress_blk293_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 293 decompress_blk_293 == some decompress_ir_293) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_294 : List (BitVec 8) :=
  [0x0b#8, 0x20#8, 0x40#8, 0xb9#8]

@[expose] def decompress_blk_294 : FnMachBlock :=
  { startOff := 7396,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.gpr 0#5) 0x20#64) }
    ],
    term := none }

-- Block 294 (%0=x0, %1=x8, %2=x27, %3=x24, %4=x25, %5=x23, %6=x28, %7=x20, %8=x14, %9=x15, %10=x19, %11=x5, %12=x4, %13=x6, %14=x1, %15=x22, %16=x30, %17=x3, %18=x26)
@[expose] def decompress_ir_294 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x20#64) [],  -- %19
      .pure .add64 [19, 0],  -- %20
      .load .W32 false false 0,  -- %21
      .pure .zext32to64 [0]  -- %22
    ],
    term := .jump 295 [0, 21, 22, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk294_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_294 decompress_blk_294 = true := by
  decide +kernel

theorem decompress_blk294_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 294 decompress_blk_294 == some decompress_ir_294) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_295 : List (BitVec 8) :=
  [0x69#8, 0x25#8, 0xc8#8, 0x1a#8, 0x0a#8, 0x68#8, 0x4c#8, 0xb9#8, 0x08#8, 0x24#8, 0x00#8, 0xb9#8, 0x49#8, 0x5d#8, 0x18#8, 0x33#8, 0x09#8, 0x68#8, 0x0c#8, 0xb9#8]

@[expose] def decompress_blk_295 : FnMachBlock :=
  { startOff := 7400,
    insts := [
      { inst := .dataProc2 .W32 .LSRV (.gpr 9#5) (.gpr 11#5) (.gpr 8#5) },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 0#5) 0xc68#64) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) },
      { inst := .bitfield .W32 .BFM (.gpr 9#5) (.gpr 10#5) 24 23 },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 0#5) 0xc68#64) }
    ],
    term := none }

-- Block 295 (%0=x11, %1=x8, %2=x0, %3=x27, %4=x24, %5=x25, %6=x23, %7=x28, %8=x20, %9=x14, %10=x15, %11=x19, %12=x5, %13=x4, %14=x6, %15=x1, %16=x22, %17=x30, %18=x3, %19=x26)
@[expose] def decompress_ir_295 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [19],  -- %20
      .pure .trunc64to32 [19],  -- %21
      .pure .lsr32 [1, 0],  -- %22
      .pure (.const64 0xc68#64) [],  -- %23
      .pure .add64 [21, 0],  -- %24
      .load .W32 false false 0,  -- %25
      .pure (.const64 0x24#64) [],  -- %26
      .pure .add64 [24, 0],  -- %27
      .pure .trunc64to32 [26],  -- %28
      .store .W32 1 0,  -- effect
      .pure (.bfm32 24 23) [6, 3],  -- %29
      .pure (.const64 0xc68#64) [],  -- %30
      .pure .add64 [28, 0],  -- %31
      .store .W32 0 2  -- effect
    ],
    term := .jump 296 [30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12] }

theorem decompress_blk295_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_295 decompress_blk_295 = true := by
  decide +kernel

theorem decompress_blk295_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 295 decompress_blk_295 == some decompress_ir_295) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_296 : List (BitVec 8) :=
  [0xa9#8, 0x02#8, 0x80#8, 0x52#8, 0x08#8, 0x21#8, 0x00#8, 0x71#8, 0x09#8, 0x08#8, 0x00#8, 0xb9#8, 0xcb#8, 0x21#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_296 : FnMachBlock :=
  { startOff := 7420,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x15#16 0 },
      { inst := .addSubImm .W32 .SUBS (.gpr 8#5) (.gpr 8#5) 8#12 false },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 0#5) 0x8#64) }
    ],
    term := some { inst := .bCond .LT 0x438#64 } }

-- Block 296 (%0=x8, %1=x0, %2=x27, %3=x24, %4=x25, %5=x23, %6=x28, %7=x20, %8=x14, %9=x15, %10=x19, %11=x5, %12=x4, %13=x6, %14=x1, %15=x22, %16=x30, %17=x3, %18=x26)
@[expose] def decompress_ir_296 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x15#32) [],  -- %19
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
    term := .condBr (.flags .LT 4) 349 [26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 1, 16, 15, 14, 13, 12, 11, 10, 9] 297 [26, 25, 23, 0, 24, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9] }

theorem decompress_blk296_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_296 decompress_blk_296 = true := by
  decide +kernel

theorem decompress_blk296_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 296 decompress_blk_296 == some decompress_ir_296) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_297 : List (BitVec 8) :=
  [0x0b#8, 0x20#8, 0x40#8, 0xb9#8, 0xf1#8, 0x03#8, 0x1b#8, 0x2a#8, 0xfb#8, 0x03#8, 0x19#8, 0x2a#8]

@[expose] def decompress_blk_297 : FnMachBlock :=
  { startOff := 7436,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.gpr 0#5) 0x20#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 17#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 27#5) (.xzr) (.gpr 25#5) .LSL 0 }
    ],
    term := none }

-- Block 297 (%0=x0, %1=x27, %2=x25, %3=x8, %4=x24, %5=x23, %6=x28, %7=x20, %8=x14, %9=x15, %10=x19, %11=x5, %12=x4, %13=x6, %14=x1, %15=x22, %16=x30, %17=x3, %18=x26)
@[expose] def decompress_ir_297 : BasicBlock :=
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
      .pure .zext32to64 [6],  -- %28
      .pure .zext32to64 [1],  -- %29
      .pure .zext32to64 [5]  -- %30
    ],
    term := .jump 298 [2, 27, 30, 26, 25, 1, 0, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12] }

theorem decompress_blk297_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_297 decompress_blk_297 = true := by
  decide +kernel

theorem decompress_blk297_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 297 decompress_blk_297 == some decompress_ir_297) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_298 : List (BitVec 8) :=
  [0x69#8, 0x25#8, 0xc8#8, 0x1a#8, 0x0a#8, 0x68#8, 0x4c#8, 0xb9#8, 0x08#8, 0x24#8, 0x00#8, 0xb9#8, 0x49#8, 0x5d#8, 0x18#8, 0x33#8, 0x09#8, 0x68#8, 0x0c#8, 0xb9#8]

@[expose] def decompress_blk_298 : FnMachBlock :=
  { startOff := 7448,
    insts := [
      { inst := .dataProc2 .W32 .LSRV (.gpr 9#5) (.gpr 11#5) (.gpr 8#5) },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 0#5) 0xc68#64) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) },
      { inst := .bitfield .W32 .BFM (.gpr 9#5) (.gpr 10#5) 24 23 },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 0#5) 0xc68#64) }
    ],
    term := none }

-- Block 298 (%0=x11, %1=x8, %2=x0, %3=x24, %4=x23, %5=x27, %6=x17, %7=x28, %8=x20, %9=x14, %10=x15, %11=x19, %12=x5, %13=x4, %14=x6, %15=x1, %16=x22, %17=x30, %18=x3, %19=x26)
@[expose] def decompress_ir_298 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [19],  -- %20
      .pure .trunc64to32 [19],  -- %21
      .pure .lsr32 [1, 0],  -- %22
      .pure (.const64 0xc68#64) [],  -- %23
      .pure .add64 [21, 0],  -- %24
      .load .W32 false false 0,  -- %25
      .pure (.const64 0x24#64) [],  -- %26
      .pure .add64 [24, 0],  -- %27
      .pure .trunc64to32 [26],  -- %28
      .store .W32 1 0,  -- effect
      .pure (.bfm32 24 23) [6, 3],  -- %29
      .pure (.const64 0xc68#64) [],  -- %30
      .pure .add64 [28, 0],  -- %31
      .store .W32 0 2  -- effect
    ],
    term := .jump 299 [30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12] }

theorem decompress_blk298_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_298 decompress_blk_298 = true := by
  decide +kernel

theorem decompress_blk298_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 298 decompress_blk_298 == some decompress_ir_298) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_299 : List (BitVec 8) :=
  [0xc9#8, 0x02#8, 0x80#8, 0x52#8, 0x08#8, 0x21#8, 0x00#8, 0x71#8, 0x09#8, 0x08#8, 0x00#8, 0xb9#8, 0xcb#8, 0x19#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_299 : FnMachBlock :=
  { startOff := 7468,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x16#16 0 },
      { inst := .addSubImm .W32 .SUBS (.gpr 8#5) (.gpr 8#5) 8#12 false },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 0#5) 0x8#64) }
    ],
    term := some { inst := .bCond .LT 0x338#64 } }

-- Block 299 (%0=x8, %1=x0, %2=x24, %3=x23, %4=x27, %5=x17, %6=x28, %7=x20, %8=x14, %9=x15, %10=x19, %11=x5, %12=x4, %13=x6, %14=x1, %15=x22, %16=x30, %17=x3, %18=x26)
@[expose] def decompress_ir_299 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x16#32) [],  -- %19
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
    term := .condBr (.flags .LT 4) 339 [26, 25, 24, 21, 20, 19, 18, 17, 1, 16, 15, 14, 13, 12, 11, 10, 22, 23, 9] 300 [26, 23, 22, 0, 25, 18, 21, 20, 19, 17, 24, 16, 15, 14, 13, 12, 11, 10, 9] }

theorem decompress_blk299_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_299 decompress_blk_299 = true := by
  decide +kernel

theorem decompress_blk299_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 299 decompress_blk_299 == some decompress_ir_299) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_300 : List (BitVec 8) :=
  [0x0b#8, 0x20#8, 0x40#8, 0xb9#8]

@[expose] def decompress_blk_300 : FnMachBlock :=
  { startOff := 7484,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.gpr 0#5) 0x20#64) }
    ],
    term := none }

-- Block 300 (%0=x0, %1=x27, %2=x17, %3=x8, %4=x24, %5=x15, %6=x28, %7=x20, %8=x14, %9=x19, %10=x23, %11=x5, %12=x4, %13=x6, %14=x1, %15=x22, %16=x30, %17=x3, %18=x26)
@[expose] def decompress_ir_300 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x20#64) [],  -- %19
      .pure .add64 [19, 0],  -- %20
      .load .W32 false false 0,  -- %21
      .pure .zext32to64 [0]  -- %22
    ],
    term := .jump 301 [21, 20, 0, 19, 22, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk300_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_300 decompress_blk_300 = true := by
  decide +kernel

theorem decompress_blk300_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 300 decompress_blk_300 == some decompress_ir_300) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_301 : List (BitVec 8) :=
  [0xf9#8, 0x03#8, 0x1b#8, 0x2a#8, 0xfb#8, 0x03#8, 0x11#8, 0x2a#8, 0x69#8, 0x25#8, 0xc8#8, 0x1a#8, 0x0a#8, 0x68#8, 0x4c#8, 0xb9#8, 0x08#8, 0x24#8, 0x00#8, 0xb9#8, 0x49#8, 0x5d#8, 0x18#8, 0x33#8, 0x09#8, 0x68#8, 0x0c#8, 0xb9#8]

@[expose] def decompress_blk_301 : FnMachBlock :=
  { startOff := 7488,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 25#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 27#5) (.xzr) (.gpr 17#5) .LSL 0 },
      { inst := .dataProc2 .W32 .LSRV (.gpr 9#5) (.gpr 11#5) (.gpr 8#5) },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 0#5) 0xc68#64) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) },
      { inst := .bitfield .W32 .BFM (.gpr 9#5) (.gpr 10#5) 24 23 },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 0#5) 0xc68#64) }
    ],
    term := none }

-- Block 301 (%0=x27, %1=x17, %2=x11, %3=x8, %4=x0, %5=x24, %6=x15, %7=x28, %8=x20, %9=x14, %10=x19, %11=x23, %12=x5, %13=x4, %14=x6, %15=x1, %16=x22, %17=x30, %18=x3, %19=x26)
@[expose] def decompress_ir_301 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %20
      .pure .trunc64to32 [20],  -- %21
      .pure .or32 [1, 0],  -- %22
      .pure (.const32 0x0#32) [],  -- %23
      .pure .trunc64to32 [22],  -- %24
      .pure .or32 [1, 0],  -- %25
      .pure .trunc64to32 [23],  -- %26
      .pure .trunc64to32 [23],  -- %27
      .pure .lsr32 [1, 0],  -- %28
      .pure (.const64 0xc68#64) [],  -- %29
      .pure .add64 [25, 0],  -- %30
      .load .W32 false false 0,  -- %31
      .pure (.const64 0x24#64) [],  -- %32
      .pure .add64 [28, 0],  -- %33
      .pure .trunc64to32 [30],  -- %34
      .store .W32 1 0,  -- effect
      .pure (.bfm32 24 23) [6, 3],  -- %35
      .pure (.const64 0xc68#64) [],  -- %36
      .pure .add64 [32, 0],  -- %37
      .store .W32 0 2,  -- effect
      .pure .zext32to64 [12],  -- %38
      .pure .zext32to64 [16]  -- %39
    ],
    term := .jump 302 [36, 35, 1, 34, 33, 0, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20] }

theorem decompress_blk301_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_301 decompress_blk_301 = true := by
  decide +kernel

theorem decompress_blk301_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 301 decompress_blk_301 == some decompress_ir_301) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_302 : List (BitVec 8) :=
  [0xe9#8, 0x02#8, 0x80#8, 0x52#8, 0x08#8, 0x21#8, 0x00#8, 0x71#8, 0x09#8, 0x08#8, 0x00#8, 0xb9#8, 0x2b#8, 0x15#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_302 : FnMachBlock :=
  { startOff := 7516,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x17#16 0 },
      { inst := .addSubImm .W32 .SUBS (.gpr 8#5) (.gpr 8#5) 8#12 false },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 0#5) 0x8#64) }
    ],
    term := some { inst := .bCond .LT 0x2a4#64 } }

-- Block 302 (%0=x8, %1=x0, %2=x27, %3=x24, %4=x15, %5=x25, %6=x28, %7=x20, %8=x14, %9=x19, %10=x23, %11=x5, %12=x4, %13=x6, %14=x1, %15=x22, %16=x30, %17=x3, %18=x26)
@[expose] def decompress_ir_302 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x17#32) [],  -- %19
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
    term := .condBr (.flags .LT 4) 334 [26, 25, 1, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9] 303 [26, 0, 25, 24, 23, 22, 21, 20, 19, 18, 17, 10, 16, 15, 14, 13, 9, 12, 11] }

theorem decompress_blk302_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_302 decompress_blk_302 = true := by
  decide +kernel

theorem decompress_blk302_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 302 decompress_blk_302 == some decompress_ir_302) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_303 : List (BitVec 8) :=
  [0x0b#8, 0x20#8, 0x40#8, 0xb9#8]

@[expose] def decompress_blk_303 : FnMachBlock :=
  { startOff := 7532,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.gpr 0#5) 0x20#64) }
    ],
    term := none }

-- Block 303 (%0=x0, %1=x8, %2=x27, %3=x24, %4=x15, %5=x25, %6=x28, %7=x20, %8=x14, %9=x19, %10=x23, %11=x3, %12=x5, %13=x4, %14=x6, %15=x1, %16=x26, %17=x22, %18=x30)
@[expose] def decompress_ir_303 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x20#64) [],  -- %19
      .pure .add64 [19, 0],  -- %20
      .load .W32 false false 0,  -- %21
      .pure .zext32to64 [0]  -- %22
    ],
    term := .jump 304 [0, 21, 22, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk303_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_303 decompress_blk_303 = true := by
  decide +kernel

theorem decompress_blk303_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 303 decompress_blk_303 == some decompress_ir_303) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_304 : List (BitVec 8) :=
  [0x69#8, 0x25#8, 0xc8#8, 0x1a#8, 0x0a#8, 0x68#8, 0x4c#8, 0xb9#8, 0x08#8, 0x24#8, 0x00#8, 0xb9#8, 0x49#8, 0x5d#8, 0x18#8, 0x33#8, 0x09#8, 0x68#8, 0x0c#8, 0xb9#8]

@[expose] def decompress_blk_304 : FnMachBlock :=
  { startOff := 7536,
    insts := [
      { inst := .dataProc2 .W32 .LSRV (.gpr 9#5) (.gpr 11#5) (.gpr 8#5) },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 0#5) 0xc68#64) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) },
      { inst := .bitfield .W32 .BFM (.gpr 9#5) (.gpr 10#5) 24 23 },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 0#5) 0xc68#64) }
    ],
    term := none }

-- Block 304 (%0=x11, %1=x8, %2=x0, %3=x27, %4=x24, %5=x15, %6=x25, %7=x28, %8=x20, %9=x14, %10=x19, %11=x23, %12=x3, %13=x5, %14=x4, %15=x6, %16=x1, %17=x26, %18=x22, %19=x30)
@[expose] def decompress_ir_304 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [19],  -- %20
      .pure .trunc64to32 [19],  -- %21
      .pure .lsr32 [1, 0],  -- %22
      .pure (.const64 0xc68#64) [],  -- %23
      .pure .add64 [21, 0],  -- %24
      .load .W32 false false 0,  -- %25
      .pure (.const64 0x24#64) [],  -- %26
      .pure .add64 [24, 0],  -- %27
      .pure .trunc64to32 [26],  -- %28
      .store .W32 1 0,  -- effect
      .pure (.bfm32 24 23) [6, 3],  -- %29
      .pure (.const64 0xc68#64) [],  -- %30
      .pure .add64 [28, 0],  -- %31
      .store .W32 0 2  -- effect
    ],
    term := .jump 305 [30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12] }

theorem decompress_blk304_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_304 decompress_blk_304 = true := by
  decide +kernel

theorem decompress_blk304_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 304 decompress_blk_304 == some decompress_ir_304) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_305 : List (BitVec 8) :=
  [0x09#8, 0x03#8, 0x80#8, 0x52#8, 0x1f#8, 0x05#8, 0x00#8, 0x71#8, 0x09#8, 0x08#8, 0x00#8, 0xb9#8, 0x4b#8, 0x1a#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_305 : FnMachBlock :=
  { startOff := 7556,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x18#16 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 1#12 false },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 0#5) 0x8#64) }
    ],
    term := some { inst := .bCond .LT 0x348#64 } }

-- Block 305 (%0=x8, %1=x0, %2=x27, %3=x24, %4=x15, %5=x25, %6=x28, %7=x20, %8=x14, %9=x19, %10=x23, %11=x3, %12=x5, %13=x4, %14=x6, %15=x1, %16=x26, %17=x22, %18=x30)
@[expose] def decompress_ir_305 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x18#32) [],  -- %19
      .pure .trunc64to32 [19],  -- %20
      .pure (.const32 0x1#32) [],  -- %21
      .pure .sub32 [1, 0],  -- %22
      .pure .subFlags32 [2, 1],  -- %23
      .pure (.const64 0x8#64) [],  -- %24
      .pure .add64 [23, 0],  -- %25
      .store .W32 0 6  -- effect
    ],
    term := .condBr (.flags .LT 2) 344 [24, 23, 25, 22, 21, 20, 19, 18, 17, 16, 15, 13, 12, 11, 10, 8, 7, 14, 9] 306 [24, 25, 23, 14, 9, 22, 21, 20, 16, 19, 18, 17, 15, 13, 12, 11, 10, 8, 7] }

theorem decompress_blk305_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_305 decompress_blk_305 = true := by
  decide +kernel

theorem decompress_blk305_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 305 decompress_blk_305 == some decompress_ir_305) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_306 : List (BitVec 8) :=
  [0x0b#8, 0x20#8, 0x40#8, 0xb9#8]

@[expose] def decompress_blk_306 : FnMachBlock :=
  { startOff := 7572,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.gpr 0#5) 0x20#64) }
    ],
    term := none }

-- Block 306 (%0=x0, %1=x8, %2=x27, %3=x3, %4=x26, %5=x24, %6=x15, %7=x25, %8=x19, %9=x28, %10=x20, %11=x14, %12=x23, %13=x5, %14=x4, %15=x6, %16=x1, %17=x22, %18=x30)
@[expose] def decompress_ir_306 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x20#64) [],  -- %19
      .pure .add64 [19, 0],  -- %20
      .load .W32 false false 0,  -- %21
      .pure .zext32to64 [0]  -- %22
    ],
    term := .jump 307 [21, 22, 0, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk306_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_306 decompress_blk_306 = true := by
  decide +kernel

theorem decompress_blk306_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 306 decompress_blk_306 == some decompress_ir_306) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_307 : List (BitVec 8) :=
  [0x08#8, 0x05#8, 0x00#8, 0x51#8, 0x1f#8, 0x38#8, 0x00#8, 0xb9#8, 0x69#8, 0x25#8, 0xc8#8, 0x1a#8, 0x08#8, 0x24#8, 0x00#8, 0xb9#8, 0x29#8, 0x01#8, 0x00#8, 0x12#8, 0x09#8, 0x50#8, 0x00#8, 0x39#8]

@[expose] def decompress_blk_307 : FnMachBlock :=
  { startOff := 7576,
    insts := [
      { inst := .addSubImm .W32 .SUB (.gpr 8#5) (.gpr 8#5) 1#12 false },
      { inst := .str .W32 (.xzr) (.Offset (.gpr 0#5) 0x38#64) },
      { inst := .dataProc2 .W32 .LSRV (.gpr 9#5) (.gpr 11#5) (.gpr 8#5) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) },
      { inst := .logicalImm .W32 .AND (.gpr 9#5) (.gpr 9#5) 0x100000001#64 },
      { inst := .str .B8 (.gpr 9#5) (.Offset (.gpr 0#5) 0x14#64) }
    ],
    term := none }

-- Block 307 (%0=x8, %1=x0, %2=x11, %3=x27, %4=x3, %5=x26, %6=x24, %7=x15, %8=x25, %9=x19, %10=x28, %11=x20, %12=x14, %13=x23, %14=x5, %15=x4, %16=x6, %17=x1, %18=x22, %19=x30)
@[expose] def decompress_ir_307 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [19],  -- %20
      .pure (.const32 0x1#32) [],  -- %21
      .pure .sub32 [1, 0],  -- %22
      .pure (.const64 0x38#64) [],  -- %23
      .pure .add64 [22, 0],  -- %24
      .pure (.const32 0x0#32) [],  -- %25
      .store .W32 1 0,  -- effect
      .pure .trunc64to32 [23],  -- %26
      .pure .lsr32 [0, 4],  -- %27
      .pure (.const64 0x24#64) [],  -- %28
      .pure .add64 [27, 0],  -- %29
      .store .W32 0 7,  -- effect
      .pure (.const32 0x1#32) [],  -- %30
      .pure .and32 [3, 0],  -- %31
      .pure (.const64 0x14#64) [],  -- %32
      .pure .add64 [31, 0],  -- %33
      .store .B8 0 2,  -- effect
      .pure .zext32to64 [11]  -- %34
    ],
    term := .jump 308 [0, 33, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15] }

theorem decompress_blk307_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_307 decompress_blk_307 = true := by
  decide +kernel

theorem decompress_blk307_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 307 decompress_blk_307 == some decompress_ir_307) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_308 : List (BitVec 8) :=
  [0x29#8, 0x03#8, 0x80#8, 0x52#8, 0x08#8, 0x21#8, 0x00#8, 0x71#8, 0x09#8, 0x08#8, 0x00#8, 0xb9#8, 0x6b#8, 0x0f#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_308 : FnMachBlock :=
  { startOff := 7600,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x19#16 0 },
      { inst := .addSubImm .W32 .SUBS (.gpr 8#5) (.gpr 8#5) 8#12 false },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 0#5) 0x8#64) }
    ],
    term := some { inst := .bCond .LT 0x1ec#64 } }

-- Block 308 (%0=x8, %1=x0, %2=x27, %3=x3, %4=x26, %5=x24, %6=x15, %7=x25, %8=x19, %9=x28, %10=x20, %11=x14, %12=x23, %13=x5, %14=x4, %15=x6, %16=x1, %17=x22, %18=x30)
@[expose] def decompress_ir_308 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x19#32) [],  -- %19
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
    term := .condBr (.flags .LT 4) 329 [26, 25, 1, 22, 21, 20, 18, 17, 16, 19, 15, 24, 14, 13, 12, 11, 23, 10, 9] 309 [26, 0, 24, 23, 25, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9] }

theorem decompress_blk308_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_308 decompress_blk_308 = true := by
  decide +kernel

theorem decompress_blk308_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 308 decompress_blk_308 == some decompress_ir_308) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_309 : List (BitVec 8) :=
  [0x0b#8, 0x20#8, 0x40#8, 0xb9#8]

@[expose] def decompress_blk_309 : FnMachBlock :=
  { startOff := 7616,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.gpr 0#5) 0x20#64) }
    ],
    term := none }

-- Block 309 (%0=x0, %1=x8, %2=x3, %3=x26, %4=x27, %5=x24, %6=x15, %7=x25, %8=x19, %9=x28, %10=x20, %11=x14, %12=x23, %13=x5, %14=x4, %15=x6, %16=x1, %17=x22, %18=x30)
@[expose] def decompress_ir_309 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x20#64) [],  -- %19
      .pure .add64 [19, 0],  -- %20
      .load .W32 false false 0,  -- %21
      .pure .zext32to64 [0]  -- %22
    ],
    term := .jump 310 [0, 21, 22, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk309_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_309 decompress_blk_309 = true := by
  decide +kernel

theorem decompress_blk309_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 309 decompress_blk_309 == some decompress_ir_309) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_310 : List (BitVec 8) :=
  [0x69#8, 0x25#8, 0xc8#8, 0x1a#8, 0x0a#8, 0x38#8, 0x40#8, 0xb9#8, 0xa3#8, 0x83#8, 0x1b#8, 0xb8#8, 0x08#8, 0x24#8, 0x00#8, 0xb9#8, 0x49#8, 0x5d#8, 0x18#8, 0x33#8, 0x09#8, 0x38#8, 0x00#8, 0xb9#8]

@[expose] def decompress_blk_310 : FnMachBlock :=
  { startOff := 7620,
    insts := [
      { inst := .dataProc2 .W32 .LSRV (.gpr 9#5) (.gpr 11#5) (.gpr 8#5) },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 0#5) 0x38#64) },
      { inst := .str .W32 (.gpr 3#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffb8#64) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) },
      { inst := .bitfield .W32 .BFM (.gpr 9#5) (.gpr 10#5) 24 23 },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 0#5) 0x38#64) }
    ],
    term := none }

-- Block 310 (%0=x11, %1=x8, %2=x0, %3=x3, %4=x26, %5=x27, %6=x24, %7=x15, %8=x25, %9=x19, %10=x28, %11=x20, %12=x14, %13=x23, %14=x5, %15=x4, %16=x6, %17=x1, %18=x22, %19=x30)
@[expose] def decompress_ir_310 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [19],  -- %20
      .pure .trunc64to32 [19],  -- %21
      .pure .lsr32 [1, 0],  -- %22
      .pure (.const64 0x38#64) [],  -- %23
      .pure .add64 [21, 0],  -- %24
      .load .W32 false false 0,  -- %25
      .pure (.allocaAddr 0 136) [],  -- %26
      .pure (.const64 0xffffffffffffffb8#64) [],  -- %27
      .pure .add64 [1, 0],  -- %28
      .pure .trunc64to32 [25],  -- %29
      .store .W32 1 0,  -- effect
      .pure (.const64 0x24#64) [],  -- %30
      .pure .add64 [28, 0],  -- %31
      .pure .trunc64to32 [30],  -- %32
      .store .W32 1 0,  -- effect
      .pure (.bfm32 24 23) [10, 7],  -- %33
      .pure (.const64 0x38#64) [],  -- %34
      .pure .add64 [32, 0],  -- %35
      .store .W32 0 2  -- effect
    ],
    term := .jump 311 [31, 34, 33, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16] }

theorem decompress_blk310_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_310 decompress_blk_310 = true := by
  decide +kernel

theorem decompress_blk310_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 310 decompress_blk_310 == some decompress_ir_310) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_311 : List (BitVec 8) :=
  [0xe3#8, 0x03#8, 0x1a#8, 0x2a#8, 0x49#8, 0x03#8, 0x80#8, 0x52#8, 0x08#8, 0x21#8, 0x00#8, 0x71#8, 0x09#8, 0x08#8, 0x00#8, 0xb9#8, 0xcb#8, 0x08#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_311 : FnMachBlock :=
  { startOff := 7644,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 3#5) (.xzr) (.gpr 26#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x1a#16 0 },
      { inst := .addSubImm .W32 .SUBS (.gpr 8#5) (.gpr 8#5) 8#12 false },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 0#5) 0x8#64) }
    ],
    term := some { inst := .bCond .LT 0x118#64 } }

-- Block 311 (%0=x26, %1=x8, %2=x0, %3=x27, %4=x24, %5=x15, %6=x25, %7=x19, %8=x28, %9=x20, %10=x14, %11=x23, %12=x5, %13=x4, %14=x6, %15=x1, %16=x22, %17=x30)
@[expose] def decompress_ir_311 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %18
      .pure .trunc64to32 [18],  -- %19
      .pure .or32 [1, 0],  -- %20
      .pure (.const32 0x1a#32) [],  -- %21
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
    term := .condBr (.flags .LT 6) 324 [29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 3, 2, 15, 14] 312 [28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 29, 1, 0, 15, 14] }

theorem decompress_blk311_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_311 decompress_blk_311 = true := by
  decide +kernel

theorem decompress_blk311_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 311 decompress_blk_311 == some decompress_ir_311) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_312 : List (BitVec 8) :=
  [0xf1#8, 0x03#8, 0x1b#8, 0x2a#8, 0xf5#8, 0x03#8, 0x18#8, 0x2a#8, 0xf2#8, 0x03#8, 0x0f#8, 0x2a#8, 0xfb#8, 0x03#8, 0x19#8, 0x2a#8, 0xf0#8, 0x03#8, 0x13#8, 0x2a#8, 0xe2#8, 0x03#8, 0x1c#8, 0xaa#8, 0xe7#8, 0x03#8, 0x14#8, 0x2a#8, 0xfc#8, 0x03#8, 0x0e#8, 0x2a#8, 0xf9#8, 0x03#8, 0x17#8, 0xaa#8, 0xaf#8, 0xd3#8, 0x7a#8, 0x29#8, 0xf7#8, 0x03#8, 0x05#8, 0x2a#8, 0xe5#8, 0x03#8, 0x04#8, 0xaa#8, 0xe4#8, 0x03#8, 0x06#8, 0xaa#8, 0xb3#8, 0x1b#8, 0x7c#8, 0xa9#8, 0xf8#8, 0x03#8, 0x01#8, 0x2a#8, 0xae#8, 0x07#8, 0x7e#8, 0xa9#8, 0x0b#8, 0x20#8, 0x40#8, 0xb9#8, 0xba#8, 0x03#8, 0x5f#8, 0xb8#8]

@[expose] def decompress_blk_312 : FnMachBlock :=
  { startOff := 7664,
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

-- Block 312 (%0=x27, %1=x24, %2=x15, %3=x25, %4=x19, %5=x28, %6=x20, %7=x14, %8=x23, %9=x5, %10=x4, %11=x6, %12=x1, %13=x0, %14=x8, %15=x3, %16=x22, %17=x30)
@[expose] def decompress_ir_312 : BasicBlock :=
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
      .pure .zext32to64 [15],  -- %80
      .pure .zext32to64 [57],  -- %81
      .pure .zext32to64 [55],  -- %82
      .pure .zext32to64 [53],  -- %83
      .pure .zext32to64 [63],  -- %84
      .pure .zext32to64 [35],  -- %85
      .pure .zext32to64 [45],  -- %86
      .pure .zext32to64 [34],  -- %87
      .pure .zext32to64 [55],  -- %88
      .pure .zext32to64 [41]  -- %89
    ],
    term := .jump 313 [12, 75, 76, 11, 10, 74, 9, 8, 7, 47, 6, 5, 4, 3, 2, 55, 1, 73, 28, 72, 0, 29, 35, 21, 33, 20] }

theorem decompress_blk312_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_312 decompress_blk_312 = true := by
  decide +kernel

theorem decompress_blk312_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 312 decompress_blk_312 == some decompress_ir_312) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_313 : List (BitVec 8) :=
  [0x69#8, 0x25#8, 0xc8#8, 0x1a#8, 0x0a#8, 0x38#8, 0x40#8, 0xb9#8, 0x08#8, 0x24#8, 0x00#8, 0xb9#8, 0x49#8, 0x5d#8, 0x18#8, 0x33#8, 0x09#8, 0x38#8, 0x00#8, 0xb9#8]

@[expose] def decompress_blk_313 : FnMachBlock :=
  { startOff := 7736,
    insts := [
      { inst := .dataProc2 .W32 .LSRV (.gpr 9#5) (.gpr 11#5) (.gpr 8#5) },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 0#5) 0x38#64) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) },
      { inst := .bitfield .W32 .BFM (.gpr 9#5) (.gpr 10#5) 24 23 },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 0#5) 0x38#64) }
    ],
    term := none }

-- Block 313 (%0=x11, %1=x8, %2=x0, %3=x7, %4=x26, %5=x3, %6=x24, %7=x21, %8=x18, %9=x25, %10=x27, %11=x17, %12=x20, %13=x28, %14=x23, %15=x2, %16=x16, %17=x22, %18=x6, %19=x30, %20=x15, %21=x19, %22=x5, %23=x14, %24=x4, %25=x1)
@[expose] def decompress_ir_313 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [25],  -- %26
      .pure .trunc64to32 [25],  -- %27
      .pure .lsr32 [1, 0],  -- %28
      .pure (.const64 0x38#64) [],  -- %29
      .pure .add64 [27, 0],  -- %30
      .load .W32 false false 0,  -- %31
      .pure (.const64 0x24#64) [],  -- %32
      .pure .add64 [30, 0],  -- %33
      .pure .trunc64to32 [32],  -- %34
      .store .W32 1 0,  -- effect
      .pure (.bfm32 24 23) [6, 3],  -- %35
      .pure (.const64 0x38#64) [],  -- %36
      .pure .add64 [34, 0],  -- %37
      .store .W32 0 2  -- effect
    ],
    term := .jump 314 [36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12] }

theorem decompress_blk313_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_313 decompress_blk_313 = true := by
  decide +kernel

theorem decompress_blk313_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 313 decompress_blk_313 == some decompress_ir_313) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_314 : List (BitVec 8) :=
  [0x69#8, 0x03#8, 0x80#8, 0x52#8, 0x08#8, 0x21#8, 0x00#8, 0x71#8, 0x09#8, 0x08#8, 0x00#8, 0xb9#8, 0x6b#8, 0x02#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_314 : FnMachBlock :=
  { startOff := 7756,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x1b#16 0 },
      { inst := .addSubImm .W32 .SUBS (.gpr 8#5) (.gpr 8#5) 8#12 false },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 0#5) 0x8#64) }
    ],
    term := some { inst := .bCond .LT 0x4c#64 } }

-- Block 314 (%0=x8, %1=x0, %2=x7, %3=x26, %4=x3, %5=x24, %6=x21, %7=x18, %8=x25, %9=x27, %10=x17, %11=x20, %12=x28, %13=x23, %14=x2, %15=x16, %16=x22, %17=x6, %18=x30, %19=x15, %20=x19, %21=x5, %22=x14, %23=x4, %24=x1)
@[expose] def decompress_ir_314 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x1b#32) [],  -- %25
      .pure .trunc64to32 [25],  -- %26
      .pure (.const32 0x8#32) [],  -- %27
      .pure .sub32 [1, 0],  -- %28
      .pure .subFlags32 [2, 1],  -- %29
      .pure (.const64 0x8#64) [],  -- %30
      .pure .add64 [29, 0],  -- %31
      .store .W32 0 6,  -- effect
      .pure .zext32to64 [3],  -- %32
      .pure .zext32to64 [4]  -- %33
    ],
    term := .condBr (.flags .LT 4) 319 [32, 1, 31, 30, 29, 17, 16, 15, 22, 14, 13, 26, 19, 27, 21, 12, 23, 20, 18, 24, 28, 11, 10, 25, 9] 315 [32, 0, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9] }

theorem decompress_blk314_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_314 decompress_blk_314 = true := by
  decide +kernel

theorem decompress_blk314_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 314 decompress_blk_314 == some decompress_ir_314) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_315 : List (BitVec 8) :=
  [0x0b#8, 0x20#8, 0x40#8, 0xb9#8]

@[expose] def decompress_blk_315 : FnMachBlock :=
  { startOff := 7772,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.gpr 0#5) 0x20#64) }
    ],
    term := none }

-- Block 315 (%0=x0, %1=x8, %2=x7, %3=x26, %4=x3, %5=x24, %6=x21, %7=x18, %8=x25, %9=x27, %10=x17, %11=x20, %12=x28, %13=x23, %14=x2, %15=x16, %16=x22, %17=x6, %18=x30, %19=x15, %20=x19, %21=x5, %22=x14, %23=x4, %24=x1)
@[expose] def decompress_ir_315 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x20#64) [],  -- %25
      .pure .add64 [25, 0],  -- %26
      .load .W32 false false 0,  -- %27
      .pure .zext32to64 [0]  -- %28
    ],
    term := .jump 316 [0, 27, 28, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk315_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_315 decompress_blk_315 = true := by
  decide +kernel

theorem decompress_blk315_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 315 decompress_blk_315 == some decompress_ir_315) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_316 : List (BitVec 8) :=
  [0x69#8, 0x25#8, 0xc8#8, 0x1a#8, 0x0a#8, 0x38#8, 0x40#8, 0xb9#8, 0x08#8, 0x24#8, 0x00#8, 0xb9#8, 0x4b#8, 0x5d#8, 0x18#8, 0x53#8, 0x49#8, 0x5d#8, 0x18#8, 0x33#8, 0x09#8, 0x38#8, 0x00#8, 0xb9#8, 0x2b#8, 0x01#8, 0xf8#8, 0x37#8]

@[expose] def decompress_blk_316 : FnMachBlock :=
  { startOff := 7776,
    insts := [
      { inst := .dataProc2 .W32 .LSRV (.gpr 9#5) (.gpr 11#5) (.gpr 8#5) },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 0#5) 0x38#64) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 0#5) 0x24#64) },
      { inst := .bitfield .W32 .UBFM (.gpr 11#5) (.gpr 10#5) 24 23 },
      { inst := .bitfield .W32 .BFM (.gpr 9#5) (.gpr 10#5) 24 23 },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 0#5) 0x38#64) }
    ],
    term := some { inst := .tbz .W32 true (.gpr 11#5) 31 0x24#64 } }

-- Block 316 (%0=x11, %1=x8, %2=x0, %3=x7, %4=x26, %5=x3, %6=x24, %7=x21, %8=x18, %9=x25, %10=x27, %11=x17, %12=x20, %13=x28, %14=x23, %15=x2, %16=x16, %17=x22, %18=x6, %19=x30, %20=x15, %21=x19, %22=x5, %23=x14, %24=x4, %25=x1)
@[expose] def decompress_ir_316 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [25],  -- %26
      .pure .trunc64to32 [25],  -- %27
      .pure .lsr32 [1, 0],  -- %28
      .pure (.const64 0x38#64) [],  -- %29
      .pure .add64 [27, 0],  -- %30
      .load .W32 false false 0,  -- %31
      .pure (.const64 0x24#64) [],  -- %32
      .pure .add64 [30, 0],  -- %33
      .pure .trunc64to32 [32],  -- %34
      .store .W32 1 0,  -- effect
      .pure (.shl32Imm 8) [3],  -- %35
      .pure (.bfm32 24 23) [7, 4],  -- %36
      .pure (.const64 0x38#64) [],  -- %37
      .pure .add64 [35, 0],  -- %38
      .store .W32 0 2,  -- effect
      .pure .zext32to64 [3],  -- %39
      .pure .zext32to64 [3]  -- %40
    ],
    term := .condBr (.bitOne64 1 31) 318 [37, 36, 35, 23, 22, 21, 28, 20, 19, 32, 25, 33, 27, 18, 29, 26, 24, 30, 34, 17, 16, 31, 15] 317 [38, 0, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 20, 16, 19, 15, 18, 17, 21, 23, 22] }

theorem decompress_blk316_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_316 decompress_blk_316 = true := by
  decide +kernel

theorem decompress_blk316_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 316 decompress_blk_316 == some decompress_ir_316) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_317 : List (BitVec 8) :=
  [0x08#8, 0x28#8, 0x40#8, 0xb9#8, 0x0a#8, 0xd4#8, 0x90#8, 0x52#8, 0x2a#8, 0x00#8, 0xa0#8, 0x72#8, 0x08#8, 0x7d#8, 0x0a#8, 0x1b#8, 0x4a#8, 0x01#8, 0x80#8, 0x52#8, 0x08#8, 0x01#8, 0x0a#8, 0x2a#8, 0x3f#8, 0x01#8, 0x08#8, 0x6b#8, 0x0d#8, 0x1a#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_317 : FnMachBlock :=
  { startOff := 7804,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x28#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 10#5) 0x86a0#16 0 },
      { inst := .moveWide .W32 .MOVK (.gpr 10#5) 0x1#16 16 },
      { inst := .dataProc3 .W32 .MADD (.gpr 8#5) (.gpr 8#5) (.gpr 10#5) (.xzr) },
      { inst := .moveWide .W32 .MOVZ (.gpr 10#5) 0xa#16 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 8#5) (.gpr 8#5) (.gpr 10#5) .LSL 0 },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 9#5) (.gpr 8#5) .LSL 0 }
    ],
    term := some { inst := .bCond .LE 0x340#64 } }

-- Block 317 (%0=x0, %1=x9, %2=x7, %3=x26, %4=x3, %5=x24, %6=x21, %7=x18, %8=x25, %9=x27, %10=x17, %11=x20, %12=x28, %13=x23, %14=x2, %15=x16, %16=x15, %17=x4, %18=x19, %19=x1, %20=x5, %21=x14, %22=x30, %23=x22, %24=x6)
@[expose] def decompress_ir_317 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x28#64) [],  -- %25
      .pure .add64 [25, 0],  -- %26
      .load .W32 false false 0,  -- %27
      .pure (.const32 0x86a0#32) [],  -- %28
      .pure (.const32 0xffff#32) [],  -- %29
      .pure .and32 [1, 0],  -- %30
      .pure (.const32 0x10000#32) [],  -- %31
      .pure .or32 [1, 0],  -- %32
      .pure .mul32 [5, 0],  -- %33
      .pure (.const32 0xa#32) [],  -- %34
      .pure .or32 [1, 0],  -- %35
      .pure .trunc64to32 [34],  -- %36
      .pure .sub32 [0, 1],  -- %37
      .pure .subFlags32 [1, 2]  -- %38
    ],
    term := .condBr (.flags .LE 0) 355 [36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 38, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15] 318 [36, 35, 34, 15, 14, 16, 27, 22, 20, 31, 24, 32, 26, 18, 28, 25, 23, 29, 33, 17, 21, 30, 19] }

theorem decompress_blk317_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_317 decompress_blk_317 = true := by
  decide +kernel

theorem decompress_blk317_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 317 decompress_blk_317 == some decompress_ir_317) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_318 : List (BitVec 8) :=
  [0x60#8, 0x00#8, 0x80#8, 0x12#8, 0x01#8, 0x04#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_318 : FnMachBlock :=
  { startOff := 7836,
    insts := [
      { inst := .moveWide .W32 .MOVN (.gpr 0#5) 0x3#16 0 }
    ],
    term := some { inst := .b 0x1004#64 } }

-- Block 318 (%0=x7, %1=x26, %2=x3, %3=x22, %4=x6, %5=x30, %6=x20, %7=x15, %8=x19, %9=x18, %10=x2, %11=x21, %12=x28, %13=x5, %14=x17, %15=x23, %16=x16, %17=x27, %18=x24, %19=x14, %20=x4, %21=x25, %22=x1)
@[expose] def decompress_ir_318 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0xfffffffc#32) [],  -- %23
      .pure .zext32to64 [0]  -- %24
    ],
    term := .jump 472 [24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 0] }

theorem decompress_blk318_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_318 decompress_blk_318 = true := by
  decide +kernel

theorem decompress_blk318_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 318 decompress_blk_318 == some decompress_ir_318) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_319 : List (BitVec 8) :=
  [0x09#8, 0x00#8, 0x40#8, 0xf9#8, 0x2a#8, 0x09#8, 0x40#8, 0xb9#8, 0x4a#8, 0x05#8, 0x00#8, 0x51#8, 0x04#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_319 : FnMachBlock :=
  { startOff := 7844,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 9#5) 0x8#64) },
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .b 0x10#64 } }

-- Block 319 (%0=x0, %1=x8, %2=x7, %3=x26, %4=x3, %5=x22, %6=x6, %7=x30, %8=x20, %9=x15, %10=x19, %11=x18, %12=x2, %13=x21, %14=x28, %15=x5, %16=x17, %17=x23, %18=x16, %19=x27, %20=x24, %21=x14, %22=x4, %23=x25, %24=x1)
@[expose] def decompress_ir_319 : BasicBlock :=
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
    term := .jump 321 [0, 6, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7] }

theorem decompress_blk319_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_319 decompress_blk_319 = true := by
  decide +kernel

theorem decompress_blk319_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 319 decompress_blk_319 == some decompress_ir_319) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_320 : List (BitVec 8) :=
  [0x08#8, 0x21#8, 0x00#8, 0x31#8, 0x4a#8, 0x05#8, 0x00#8, 0x51#8, 0x25#8, 0xfd#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_320 : FnMachBlock :=
  { startOff := 7860,
    insts := [
      { inst := .addSubImm .W32 .ADDS (.gpr 8#5) (.gpr 8#5) 8#12 false },
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .bCond .PL 0xffffffffffffffa4#64 } }

-- Block 320 (%0=x8, %1=x10, %2=x11, %3=x0, %4=x9, %5=x7, %6=x26, %7=x3, %8=x24, %9=x21, %10=x18, %11=x25, %12=x27, %13=x17, %14=x20, %15=x28, %16=x23, %17=x2, %18=x16, %19=x22, %20=x6, %21=x30, %22=x15, %23=x19, %24=x5, %25=x14, %26=x4, %27=x1)
@[expose] def decompress_ir_320 : BasicBlock :=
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
    term := .condBr (.flags .PL 6) 316 [35, 2, 34, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10] 321 [1, 33, 34, 0, 32, 31, 30, 18, 17, 16, 23, 15, 14, 27, 20, 28, 22, 13, 24, 21, 19, 25, 29, 12, 11, 26, 10] }

theorem decompress_blk320_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_320 decompress_blk_320 = true := by
  decide +kernel

theorem decompress_blk320_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 320 decompress_blk_320 == some decompress_ir_320) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_321 : List (BitVec 8) :=
  [0x5f#8, 0x05#8, 0x00#8, 0x31#8, 0xe0#8, 0x7e#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_321 : FnMachBlock :=
  { startOff := 7872,
    insts := [
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0xfdc#64 } }

-- Block 321 (%0=x10, %1=x9, %2=x0, %3=x8, %4=x7, %5=x26, %6=x3, %7=x22, %8=x6, %9=x30, %10=x20, %11=x15, %12=x19, %13=x18, %14=x2, %15=x21, %16=x28, %17=x5, %18=x17, %19=x23, %20=x16, %21=x27, %22=x24, %23=x14, %24=x4, %25=x25, %26=x1)
@[expose] def decompress_ir_321 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [26],  -- %27
      .pure (.const32 0x1#32) [],  -- %28
      .pure .add32 [1, 0],  -- %29
      .pure .addFlags32 [2, 1]  -- %30
    ],
    term := .condBr (.flags .EQ 0) 471 [26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] 322 [29, 28, 27, 30, 26, 25, 24, 8, 15, 17, 5, 9, 12, 20, 14, 11, 16, 10, 23, 22, 21, 19, 18, 13, 7, 6, 4] }

theorem decompress_blk321_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_321 decompress_blk_321 = true := by
  decide +kernel

theorem decompress_blk321_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 321 decompress_blk_321 == some decompress_ir_321) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_322 : List (BitVec 8) :=
  [0x2c#8, 0x01#8, 0x40#8, 0xf9#8, 0x0b#8, 0x20#8, 0x40#8, 0xb9#8, 0x8d#8, 0x15#8, 0x40#8, 0x38#8, 0x2c#8, 0x01#8, 0x00#8, 0xf9#8, 0x0c#8, 0x41#8, 0x00#8, 0x11#8, 0xab#8, 0x21#8, 0x0b#8, 0x2a#8, 0x2d#8, 0x0d#8, 0x40#8, 0xb9#8, 0x0b#8, 0x30#8, 0x04#8, 0x29#8, 0xac#8, 0x05#8, 0x00#8, 0x31#8, 0x2a#8, 0x31#8, 0x01#8, 0x29#8, 0x23#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_322 : FnMachBlock :=
  { startOff := 7880,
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

-- Block 322 (%0=x9, %1=x0, %2=x8, %3=x10, %4=x7, %5=x26, %6=x3, %7=x24, %8=x21, %9=x18, %10=x25, %11=x27, %12=x17, %13=x20, %14=x28, %15=x23, %16=x2, %17=x16, %18=x22, %19=x6, %20=x30, %21=x15, %22=x19, %23=x5, %24=x14, %25=x4, %26=x1)
@[expose] def decompress_ir_322 : BasicBlock :=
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
    term := .condBr (.flags .CC 9) 320 [57, 56, 1, 58, 59, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33] 323 [59, 57, 56, 0, 58, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33] }

theorem decompress_blk322_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_322 decompress_blk_322 = true := by
  decide +kernel

theorem decompress_blk322_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 322 decompress_blk_322 == some decompress_ir_322) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_323 : List (BitVec 8) :=
  [0x2c#8, 0x11#8, 0x40#8, 0xb9#8, 0x8c#8, 0x05#8, 0x00#8, 0x11#8, 0x2c#8, 0x11#8, 0x00#8, 0xb9#8, 0xed#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_323 : FnMachBlock :=
  { startOff := 7924,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 12#5) (.gpr 12#5) 1#12 false },
      { inst := .str .W32 (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) }
    ],
    term := some { inst := .b 0xffffffffffffffb4#64 } }

-- Block 323 (%0=x9, %1=x8, %2=x10, %3=x11, %4=x0, %5=x7, %6=x26, %7=x3, %8=x24, %9=x21, %10=x18, %11=x25, %12=x27, %13=x17, %14=x20, %15=x28, %16=x23, %17=x2, %18=x16, %19=x22, %20=x6, %21=x30, %22=x15, %23=x19, %24=x5, %25=x14, %26=x4, %27=x1)
@[expose] def decompress_ir_323 : BasicBlock :=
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
    term := .jump 320 [33, 32, 31, 30, 34, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7] }

theorem decompress_blk323_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_323 decompress_blk_323 = true := by
  decide +kernel

theorem decompress_blk323_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 323 decompress_blk_323 == some decompress_ir_323) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_324 : List (BitVec 8) :=
  [0x09#8, 0x00#8, 0x40#8, 0xf9#8, 0xf1#8, 0x03#8, 0x1b#8, 0x2a#8, 0xf5#8, 0x03#8, 0x18#8, 0x2a#8, 0xf2#8, 0x03#8, 0x0f#8, 0x2a#8, 0xfb#8, 0x03#8, 0x19#8, 0x2a#8, 0xf0#8, 0x03#8, 0x13#8, 0x2a#8, 0x2a#8, 0x09#8, 0x40#8, 0xb9#8, 0xe2#8, 0x03#8, 0x1c#8, 0xaa#8, 0xe7#8, 0x03#8, 0x14#8, 0x2a#8, 0xfc#8, 0x03#8, 0x0e#8, 0x2a#8, 0xf9#8, 0x03#8, 0x17#8, 0xaa#8, 0xf7#8, 0x03#8, 0x05#8, 0x2a#8, 0xaf#8, 0xd3#8, 0x7a#8, 0x29#8, 0xe5#8, 0x03#8, 0x04#8, 0xaa#8, 0xe4#8, 0x03#8, 0x06#8, 0xaa#8, 0xf8#8, 0x03#8, 0x01#8, 0x2a#8, 0xb3#8, 0x1b#8, 0x7c#8, 0xa9#8, 0xba#8, 0x03#8, 0x5f#8, 0xb8#8, 0xae#8, 0x07#8, 0x7e#8, 0xa9#8, 0x4a#8, 0x05#8, 0x00#8, 0x51#8, 0x04#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_324 : FnMachBlock :=
  { startOff := 7940,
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

-- Block 324 (%0=x0, %1=x27, %2=x24, %3=x15, %4=x25, %5=x19, %6=x28, %7=x20, %8=x14, %9=x23, %10=x5, %11=x4, %12=x6, %13=x1, %14=x8, %15=x3, %16=x22, %17=x30)
@[expose] def decompress_ir_324 : BasicBlock :=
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
    term := .jump 326 [12, 74, 92, 78, 11, 10, 77, 76, 24, 75, 9, 8, 25, 7, 54, 6, 5, 34, 4, 3, 2, 1, 0, 16, 32, 46, 15] }

theorem decompress_blk324_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_324 decompress_blk_324 = true := by
  decide +kernel

theorem decompress_blk324_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 324 decompress_blk_324 == some decompress_ir_324) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_325 : List (BitVec 8) :=
  [0x08#8, 0x21#8, 0x00#8, 0x31#8, 0x4a#8, 0x05#8, 0x00#8, 0x51#8, 0xc5#8, 0xf6#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_325 : FnMachBlock :=
  { startOff := 8024,
    insts := [
      { inst := .addSubImm .W32 .ADDS (.gpr 8#5) (.gpr 8#5) 8#12 false },
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .bCond .PL 0xfffffffffffffed8#64 } }

-- Block 325 (%0=x8, %1=x10, %2=x11, %3=x0, %4=x9, %5=x7, %6=x26, %7=x3, %8=x22, %9=x6, %10=x30, %11=x20, %12=x15, %13=x19, %14=x18, %15=x2, %16=x21, %17=x28, %18=x5, %19=x17, %20=x23, %21=x16, %22=x27, %23=x24, %24=x14, %25=x4, %26=x25, %27=x1)
@[expose] def decompress_ir_325 : BasicBlock :=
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
    term := .condBr (.flags .PL 6) 313 [35, 2, 34, 32, 31, 30, 14, 21, 23, 11, 15, 18, 26, 20, 17, 22, 16, 29, 28, 27, 25, 24, 19, 13, 12, 10] 326 [1, 33, 34, 0, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10] }

theorem decompress_blk325_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_325 decompress_blk_325 = true := by
  decide +kernel

theorem decompress_blk325_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 325 decompress_blk_325 == some decompress_ir_325) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_326 : List (BitVec 8) :=
  [0x5f#8, 0x05#8, 0x00#8, 0x31#8, 0xc0#8, 0x79#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_326 : FnMachBlock :=
  { startOff := 8036,
    insts := [
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0xf38#64 } }

-- Block 326 (%0=x10, %1=x9, %2=x0, %3=x8, %4=x7, %5=x26, %6=x3, %7=x22, %8=x6, %9=x30, %10=x20, %11=x15, %12=x19, %13=x18, %14=x2, %15=x21, %16=x28, %17=x5, %18=x17, %19=x23, %20=x16, %21=x27, %22=x24, %23=x14, %24=x4, %25=x25, %26=x1)
@[expose] def decompress_ir_326 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [26],  -- %27
      .pure (.const32 0x1#32) [],  -- %28
      .pure .add32 [1, 0],  -- %29
      .pure .addFlags32 [2, 1]  -- %30
    ],
    term := .condBr (.flags .EQ 0) 471 [26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] 327 [29, 28, 27, 30, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4] }

theorem decompress_blk326_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_326 decompress_blk_326 = true := by
  decide +kernel

theorem decompress_blk326_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 326 decompress_blk_326 == some decompress_ir_326) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_327 : List (BitVec 8) :=
  [0x2c#8, 0x01#8, 0x40#8, 0xf9#8, 0x0b#8, 0x20#8, 0x40#8, 0xb9#8, 0x8d#8, 0x15#8, 0x40#8, 0x38#8, 0x2c#8, 0x01#8, 0x00#8, 0xf9#8, 0x0c#8, 0x41#8, 0x00#8, 0x11#8, 0xab#8, 0x21#8, 0x0b#8, 0x2a#8, 0x2d#8, 0x0d#8, 0x40#8, 0xb9#8, 0x0b#8, 0x30#8, 0x04#8, 0x29#8, 0xac#8, 0x05#8, 0x00#8, 0x31#8, 0x2a#8, 0x31#8, 0x01#8, 0x29#8, 0x23#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_327 : FnMachBlock :=
  { startOff := 8044,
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

-- Block 327 (%0=x9, %1=x0, %2=x8, %3=x10, %4=x7, %5=x26, %6=x3, %7=x22, %8=x6, %9=x30, %10=x20, %11=x15, %12=x19, %13=x18, %14=x2, %15=x21, %16=x28, %17=x5, %18=x17, %19=x23, %20=x16, %21=x27, %22=x24, %23=x14, %24=x4, %25=x25, %26=x1)
@[expose] def decompress_ir_327 : BasicBlock :=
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
    term := .condBr (.flags .CC 9) 325 [57, 56, 1, 58, 59, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33] 328 [59, 57, 56, 0, 58, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33] }

theorem decompress_blk327_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_327 decompress_blk_327 = true := by
  decide +kernel

theorem decompress_blk327_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 327 decompress_blk_327 == some decompress_ir_327) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_328 : List (BitVec 8) :=
  [0x2c#8, 0x11#8, 0x40#8, 0xb9#8, 0x8c#8, 0x05#8, 0x00#8, 0x11#8, 0x2c#8, 0x11#8, 0x00#8, 0xb9#8, 0xed#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_328 : FnMachBlock :=
  { startOff := 8088,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 12#5) (.gpr 12#5) 1#12 false },
      { inst := .str .W32 (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) }
    ],
    term := some { inst := .b 0xffffffffffffffb4#64 } }

-- Block 328 (%0=x9, %1=x8, %2=x10, %3=x11, %4=x0, %5=x7, %6=x26, %7=x3, %8=x22, %9=x6, %10=x30, %11=x20, %12=x15, %13=x19, %14=x18, %15=x2, %16=x21, %17=x28, %18=x5, %19=x17, %20=x23, %21=x16, %22=x27, %23=x24, %24=x14, %25=x4, %26=x25, %27=x1)
@[expose] def decompress_ir_328 : BasicBlock :=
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
    term := .jump 325 [33, 32, 31, 30, 34, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7] }

theorem decompress_blk328_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_328 decompress_blk_328 = true := by
  decide +kernel

theorem decompress_blk328_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 328 decompress_blk_328 == some decompress_ir_328) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_329 : List (BitVec 8) :=
  [0x09#8, 0x00#8, 0x40#8, 0xf9#8, 0xf1#8, 0x03#8, 0x1b#8, 0x2a#8, 0x2a#8, 0x09#8, 0x40#8, 0xb9#8, 0x4a#8, 0x05#8, 0x00#8, 0x51#8, 0x04#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_329 : FnMachBlock :=
  { startOff := 8104,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 17#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 9#5) 0x8#64) },
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .b 0x10#64 } }

-- Block 329 (%0=x0, %1=x27, %2=x8, %3=x24, %4=x15, %5=x25, %6=x28, %7=x20, %8=x14, %9=x19, %10=x23, %11=x3, %12=x5, %13=x4, %14=x6, %15=x1, %16=x26, %17=x22, %18=x30)
@[expose] def decompress_ir_329 : BasicBlock :=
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
    term := .jump 331 [1, 10, 29, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 0, 28] }

theorem decompress_blk329_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_329 decompress_blk_329 = true := by
  decide +kernel

theorem decompress_blk329_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 329 decompress_blk_329 == some decompress_ir_329) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_330 : List (BitVec 8) :=
  [0x08#8, 0x21#8, 0x00#8, 0x31#8, 0x4a#8, 0x05#8, 0x00#8, 0x51#8, 0x05#8, 0xf0#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_330 : FnMachBlock :=
  { startOff := 8124,
    insts := [
      { inst := .addSubImm .W32 .ADDS (.gpr 8#5) (.gpr 8#5) 8#12 false },
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .bCond .PL 0xfffffffffffffe00#64 } }

-- Block 330 (%0=x8, %1=x10, %2=x11, %3=x0, %4=x3, %5=x26, %6=x9, %7=x27, %8=x24, %9=x15, %10=x25, %11=x19, %12=x28, %13=x20, %14=x14, %15=x23, %16=x5, %17=x4, %18=x6, %19=x1, %20=x22, %21=x30, %22=x17)
@[expose] def decompress_ir_330 : BasicBlock :=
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
    term := .condBr (.flags .PL 6) 310 [30, 2, 29, 28, 27, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11] 331 [1, 26, 29, 0, 24, 23, 22, 20, 19, 18, 21, 17, 28, 16, 15, 14, 13, 27, 12, 11, 10, 25] }

theorem decompress_blk330_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_330 decompress_blk_330 = true := by
  decide +kernel

theorem decompress_blk330_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 330 decompress_blk_330 == some decompress_ir_330) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_331 : List (BitVec 8) :=
  [0x5f#8, 0x05#8, 0x00#8, 0x31#8, 0x20#8, 0x3b#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_331 : FnMachBlock :=
  { startOff := 8136,
    insts := [
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0x764#64 } }

-- Block 331 (%0=x10, %1=x9, %2=x0, %3=x8, %4=x24, %5=x15, %6=x25, %7=x28, %8=x20, %9=x14, %10=x19, %11=x23, %12=x3, %13=x5, %14=x4, %15=x6, %16=x1, %17=x26, %18=x22, %19=x30, %20=x17, %21=x27)
@[expose] def decompress_ir_331 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [21],  -- %22
      .pure (.const32 0x1#32) [],  -- %23
      .pure .add32 [1, 0],  -- %24
      .pure .addFlags32 [2, 1]  -- %25
    ],
    term := .condBr (.flags .EQ 0) 412 [21, 20, 19, 18, 17, 16, 15, 14, 12, 11, 10, 9, 7, 6, 13, 5, 8] 332 [24, 23, 22, 25, 13, 8, 4, 21, 20, 19, 15, 18, 17, 16, 14, 12, 11, 10, 9, 7, 6, 5] }

theorem decompress_blk331_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_331 decompress_blk_331 = true := by
  decide +kernel

theorem decompress_blk331_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 331 decompress_blk_331 == some decompress_ir_331) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_332 : List (BitVec 8) :=
  [0x2c#8, 0x01#8, 0x40#8, 0xf9#8, 0x0b#8, 0x20#8, 0x40#8, 0xb9#8, 0x8d#8, 0x15#8, 0x40#8, 0x38#8, 0x2c#8, 0x01#8, 0x00#8, 0xf9#8, 0x0c#8, 0x41#8, 0x00#8, 0x11#8, 0xab#8, 0x21#8, 0x0b#8, 0x2a#8, 0x2d#8, 0x0d#8, 0x40#8, 0xb9#8, 0x0b#8, 0x30#8, 0x04#8, 0x29#8, 0xac#8, 0x05#8, 0x00#8, 0x31#8, 0x2a#8, 0x31#8, 0x01#8, 0x29#8, 0x23#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_332 : FnMachBlock :=
  { startOff := 8144,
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

-- Block 332 (%0=x9, %1=x0, %2=x8, %3=x10, %4=x3, %5=x26, %6=x27, %7=x24, %8=x15, %9=x25, %10=x19, %11=x28, %12=x20, %13=x14, %14=x23, %15=x5, %16=x4, %17=x6, %18=x1, %19=x22, %20=x30, %21=x17)
@[expose] def decompress_ir_332 : BasicBlock :=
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
    term := .condBr (.flags .CC 9) 330 [52, 51, 1, 53, 50, 49, 54, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33] 333 [54, 52, 51, 0, 53, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33] }

theorem decompress_blk332_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_332 decompress_blk_332 = true := by
  decide +kernel

theorem decompress_blk332_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 332 decompress_blk_332 == some decompress_ir_332) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_333 : List (BitVec 8) :=
  [0x2c#8, 0x11#8, 0x40#8, 0xb9#8, 0x8c#8, 0x05#8, 0x00#8, 0x11#8, 0x2c#8, 0x11#8, 0x00#8, 0xb9#8, 0xed#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_333 : FnMachBlock :=
  { startOff := 8188,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 12#5) (.gpr 12#5) 1#12 false },
      { inst := .str .W32 (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) }
    ],
    term := some { inst := .b 0xffffffffffffffb4#64 } }

-- Block 333 (%0=x9, %1=x8, %2=x10, %3=x11, %4=x0, %5=x3, %6=x26, %7=x27, %8=x24, %9=x15, %10=x25, %11=x19, %12=x28, %13=x20, %14=x14, %15=x23, %16=x5, %17=x4, %18=x6, %19=x1, %20=x22, %21=x30, %22=x17)
@[expose] def decompress_ir_333 : BasicBlock :=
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
    term := .jump 330 [28, 27, 26, 25, 24, 23, 29, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7] }

theorem decompress_blk333_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_333 decompress_blk_333 = true := by
  decide +kernel

theorem decompress_blk333_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 333 decompress_blk_333 == some decompress_ir_333) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_334 : List (BitVec 8) :=
  [0x09#8, 0x00#8, 0x40#8, 0xf9#8, 0xf1#8, 0x03#8, 0x1b#8, 0x2a#8, 0x2a#8, 0x09#8, 0x40#8, 0xb9#8, 0x4a#8, 0x05#8, 0x00#8, 0x51#8, 0x04#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_334 : FnMachBlock :=
  { startOff := 8204,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 17#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 9#5) 0x8#64) },
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .b 0x10#64 } }

-- Block 334 (%0=x0, %1=x27, %2=x8, %3=x24, %4=x15, %5=x25, %6=x28, %7=x20, %8=x14, %9=x19, %10=x23, %11=x5, %12=x4, %13=x6, %14=x1, %15=x22, %16=x30, %17=x3, %18=x26)
@[expose] def decompress_ir_334 : BasicBlock :=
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
    term := .jump 336 [1, 10, 29, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 0, 11, 28] }

theorem decompress_blk334_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_334 decompress_blk_334 = true := by
  decide +kernel

theorem decompress_blk334_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 334 decompress_blk_334 == some decompress_ir_334) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_335 : List (BitVec 8) :=
  [0x08#8, 0x21#8, 0x00#8, 0x31#8, 0x4a#8, 0x05#8, 0x00#8, 0x51#8, 0x45#8, 0xea#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_335 : FnMachBlock :=
  { startOff := 8224,
    insts := [
      { inst := .addSubImm .W32 .ADDS (.gpr 8#5) (.gpr 8#5) 8#12 false },
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .bCond .PL 0xfffffffffffffd48#64 } }

-- Block 335 (%0=x8, %1=x10, %2=x11, %3=x0, %4=x9, %5=x27, %6=x24, %7=x15, %8=x25, %9=x28, %10=x20, %11=x14, %12=x19, %13=x23, %14=x5, %15=x4, %16=x6, %17=x1, %18=x22, %19=x30, %20=x3, %21=x17, %22=x26)
@[expose] def decompress_ir_335 : BasicBlock :=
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
    term := .condBr (.flags .PL 6) 304 [30, 2, 29, 27, 26, 25, 24, 23, 22, 21, 20, 19, 12, 18, 17, 16, 15, 10, 14, 13] 336 [1, 28, 29, 0, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 27] }

theorem decompress_blk335_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_335 decompress_blk_335 = true := by
  decide +kernel

theorem decompress_blk335_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 335 decompress_blk_335 == some decompress_ir_335) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_336 : List (BitVec 8) :=
  [0x5f#8, 0x05#8, 0x00#8, 0x31#8, 0x00#8, 0x38#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_336 : FnMachBlock :=
  { startOff := 8236,
    insts := [
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0x700#64 } }

-- Block 336 (%0=x10, %1=x9, %2=x0, %3=x8, %4=x24, %5=x15, %6=x25, %7=x28, %8=x20, %9=x14, %10=x19, %11=x23, %12=x5, %13=x4, %14=x6, %15=x1, %16=x22, %17=x30, %18=x3, %19=x17, %20=x26, %21=x27)
@[expose] def decompress_ir_336 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [21],  -- %22
      .pure (.const32 0x1#32) [],  -- %23
      .pure .add32 [1, 0],  -- %24
      .pure .addFlags32 [2, 1]  -- %25
    ],
    term := .condBr (.flags .EQ 0) 412 [21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5] 337 [24, 23, 22, 25, 4, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5] }

theorem decompress_blk336_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_336 decompress_blk_336 = true := by
  decide +kernel

theorem decompress_blk336_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 336 decompress_blk_336 == some decompress_ir_336) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_337 : List (BitVec 8) :=
  [0x2c#8, 0x01#8, 0x40#8, 0xf9#8, 0x0b#8, 0x20#8, 0x40#8, 0xb9#8, 0x8d#8, 0x15#8, 0x40#8, 0x38#8, 0x2c#8, 0x01#8, 0x00#8, 0xf9#8, 0x0c#8, 0x41#8, 0x00#8, 0x11#8, 0xab#8, 0x21#8, 0x0b#8, 0x2a#8, 0x2d#8, 0x0d#8, 0x40#8, 0xb9#8, 0x0b#8, 0x30#8, 0x04#8, 0x29#8, 0xac#8, 0x05#8, 0x00#8, 0x31#8, 0x2a#8, 0x31#8, 0x01#8, 0x29#8, 0x23#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_337 : FnMachBlock :=
  { startOff := 8244,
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

-- Block 337 (%0=x9, %1=x0, %2=x8, %3=x10, %4=x27, %5=x24, %6=x15, %7=x25, %8=x28, %9=x20, %10=x14, %11=x19, %12=x23, %13=x5, %14=x4, %15=x6, %16=x1, %17=x22, %18=x30, %19=x3, %20=x17, %21=x26)
@[expose] def decompress_ir_337 : BasicBlock :=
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
    term := .condBr (.flags .CC 9) 335 [52, 51, 1, 53, 54, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33] 338 [54, 52, 51, 0, 53, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33] }

theorem decompress_blk337_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_337 decompress_blk_337 = true := by
  decide +kernel

theorem decompress_blk337_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 337 decompress_blk_337 == some decompress_ir_337) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_338 : List (BitVec 8) :=
  [0x2c#8, 0x11#8, 0x40#8, 0xb9#8, 0x8c#8, 0x05#8, 0x00#8, 0x11#8, 0x2c#8, 0x11#8, 0x00#8, 0xb9#8, 0xed#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_338 : FnMachBlock :=
  { startOff := 8288,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 12#5) (.gpr 12#5) 1#12 false },
      { inst := .str .W32 (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) }
    ],
    term := some { inst := .b 0xffffffffffffffb4#64 } }

-- Block 338 (%0=x9, %1=x8, %2=x10, %3=x11, %4=x0, %5=x27, %6=x24, %7=x15, %8=x25, %9=x28, %10=x20, %11=x14, %12=x19, %13=x23, %14=x5, %15=x4, %16=x6, %17=x1, %18=x22, %19=x30, %20=x3, %21=x17, %22=x26)
@[expose] def decompress_ir_338 : BasicBlock :=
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
    term := .jump 335 [28, 27, 26, 25, 29, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7] }

theorem decompress_blk338_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_338 decompress_blk_338 = true := by
  decide +kernel

theorem decompress_blk338_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 338 decompress_blk_338 == some decompress_ir_338) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_339 : List (BitVec 8) :=
  [0x09#8, 0x00#8, 0x40#8, 0xf9#8, 0xf5#8, 0x03#8, 0x18#8, 0x2a#8, 0xf9#8, 0x03#8, 0x17#8, 0xaa#8, 0x2a#8, 0x09#8, 0x40#8, 0xb9#8, 0x4a#8, 0x05#8, 0x00#8, 0x51#8, 0x04#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_339 : FnMachBlock :=
  { startOff := 8304,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 21#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 25#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 9#5) 0x8#64) },
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .b 0x10#64 } }

-- Block 339 (%0=x0, %1=x24, %2=x23, %3=x28, %4=x20, %5=x14, %6=x15, %7=x19, %8=x8, %9=x5, %10=x4, %11=x6, %12=x1, %13=x22, %14=x30, %15=x3, %16=x17, %17=x27, %18=x26)
@[expose] def decompress_ir_339 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .X64 false true 18,  -- %19
      .pure (.const32 0x0#32) [],  -- %20
      .pure .trunc64to32 [19],  -- %21
      .pure .or32 [1, 0],  -- %22
      .pure (.const64 0x0#64) [],  -- %23
      .pure .or64 [0, 21],  -- %24
      .pure (.const64 0x8#64) [],  -- %25
      .pure .add64 [6, 0],  -- %26
      .load .W32 false false 0,  -- %27
      .pure (.const32 0x1#32) [],  -- %28
      .pure .sub32 [1, 0],  -- %29
      .pure .zext32to64 [0],  -- %30
      .pure .zext32to64 [8]  -- %31
    ],
    term := .jump 341 [1, 28, 27, 26, 25, 24, 12, 31, 23, 22, 21, 20, 19, 18, 17, 16, 0, 15, 14, 13, 7, 30, 29] }

theorem decompress_blk339_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_339 decompress_blk_339 = true := by
  decide +kernel

theorem decompress_blk339_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 339 decompress_blk_339 == some decompress_ir_339) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_340 : List (BitVec 8) :=
  [0x08#8, 0x21#8, 0x00#8, 0x31#8, 0x4a#8, 0x05#8, 0x00#8, 0x51#8, 0x85#8, 0xe5#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_340 : FnMachBlock :=
  { startOff := 8328,
    insts := [
      { inst := .addSubImm .W32 .ADDS (.gpr 8#5) (.gpr 8#5) 8#12 false },
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .bCond .PL 0xfffffffffffffcb0#64 } }

-- Block 340 (%0=x8, %1=x10, %2=x27, %3=x17, %4=x11, %5=x0, %6=x28, %7=x20, %8=x14, %9=x15, %10=x19, %11=x9, %12=x5, %13=x4, %14=x6, %15=x1, %16=x22, %17=x30, %18=x3, %19=x21, %20=x26, %21=x25, %22=x24, %23=x23)
@[expose] def decompress_ir_340 : BasicBlock :=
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
    term := .condBr (.flags .PL 6) 301 [31, 30, 29, 2, 28, 11, 24, 27, 26, 25, 23, 10, 21, 20, 19, 18, 17, 16, 15, 13] 341 [1, 27, 26, 25, 24, 23, 22, 28, 0, 21, 20, 19, 18, 17, 16, 15, 14, 30, 31, 13, 12, 11, 10] }

theorem decompress_blk340_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_340 decompress_blk_340 = true := by
  decide +kernel

theorem decompress_blk340_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 340 decompress_blk_340 == some decompress_ir_340) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_341 : List (BitVec 8) :=
  [0x5f#8, 0x05#8, 0x00#8, 0x31#8, 0xc0#8, 0x08#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_341 : FnMachBlock :=
  { startOff := 8340,
    insts := [
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0x118#64 } }

-- Block 341 (%0=x10, %1=x28, %2=x20, %3=x14, %4=x15, %5=x19, %6=x9, %7=x0, %8=x8, %9=x5, %10=x4, %11=x6, %12=x1, %13=x22, %14=x30, %15=x3, %16=x21, %17=x17, %18=x27, %19=x26, %20=x25, %21=x24, %22=x23)
@[expose] def decompress_ir_341 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [22],  -- %23
      .pure (.const32 0x1#32) [],  -- %24
      .pure .add32 [1, 0],  -- %25
      .pure .addFlags32 [2, 1]  -- %26
    ],
    term := .condBr (.flags .EQ 0) 354 [25, 24, 23, 22, 21, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6] 342 [20, 19, 18, 26, 8, 9, 25, 24, 23, 22, 21, 17, 16, 15, 14, 13, 12, 11, 10, 7, 6, 5, 4] }

theorem decompress_blk341_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_341 decompress_blk_341 = true := by
  decide +kernel

theorem decompress_blk341_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 341 decompress_blk_341 == some decompress_ir_341) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_342 : List (BitVec 8) :=
  [0x2c#8, 0x01#8, 0x40#8, 0xf9#8, 0x0b#8, 0x20#8, 0x40#8, 0xb9#8, 0x8d#8, 0x15#8, 0x40#8, 0x38#8, 0x2c#8, 0x01#8, 0x00#8, 0xf9#8, 0x0c#8, 0x41#8, 0x00#8, 0x11#8, 0xab#8, 0x21#8, 0x0b#8, 0x2a#8, 0x2d#8, 0x0d#8, 0x40#8, 0xb9#8, 0x0b#8, 0x30#8, 0x04#8, 0x29#8, 0xac#8, 0x05#8, 0x00#8, 0x31#8, 0x2a#8, 0x31#8, 0x01#8, 0x29#8, 0x23#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_342 : FnMachBlock :=
  { startOff := 8348,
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

-- Block 342 (%0=x9, %1=x0, %2=x8, %3=x10, %4=x27, %5=x17, %6=x28, %7=x20, %8=x14, %9=x15, %10=x19, %11=x5, %12=x4, %13=x6, %14=x1, %15=x22, %16=x30, %17=x3, %18=x21, %19=x26, %20=x25, %21=x24, %22=x23)
@[expose] def decompress_ir_342 : BasicBlock :=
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
    term := .condBr (.flags .CC 9) 340 [53, 52, 51, 50, 1, 54, 49, 48, 47, 46, 45, 55, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33] 343 [55, 53, 52, 51, 50, 0, 54, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33] }

theorem decompress_blk342_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_342 decompress_blk_342 = true := by
  decide +kernel

theorem decompress_blk342_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 342 decompress_blk_342 == some decompress_ir_342) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_343 : List (BitVec 8) :=
  [0x2c#8, 0x11#8, 0x40#8, 0xb9#8, 0x8c#8, 0x05#8, 0x00#8, 0x11#8, 0x2c#8, 0x11#8, 0x00#8, 0xb9#8, 0xed#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_343 : FnMachBlock :=
  { startOff := 8392,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 12#5) (.gpr 12#5) 1#12 false },
      { inst := .str .W32 (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) }
    ],
    term := some { inst := .b 0xffffffffffffffb4#64 } }

-- Block 343 (%0=x9, %1=x8, %2=x10, %3=x27, %4=x17, %5=x11, %6=x0, %7=x28, %8=x20, %9=x14, %10=x15, %11=x19, %12=x5, %13=x4, %14=x6, %15=x1, %16=x22, %17=x30, %18=x3, %19=x21, %20=x26, %21=x25, %22=x24, %23=x23)
@[expose] def decompress_ir_343 : BasicBlock :=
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
    term := .jump 340 [29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 30, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7] }

theorem decompress_blk343_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_343 decompress_blk_343 = true := by
  decide +kernel

theorem decompress_blk343_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 343 decompress_blk_343 == some decompress_ir_343) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_344 : List (BitVec 8) :=
  [0x09#8, 0x00#8, 0x40#8, 0xf9#8, 0xf1#8, 0x03#8, 0x1b#8, 0x2a#8, 0x2a#8, 0x09#8, 0x40#8, 0xb9#8, 0x4a#8, 0x05#8, 0x00#8, 0x51#8, 0x05#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_344 : FnMachBlock :=
  { startOff := 8408,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 17#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 9#5) 0x8#64) },
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .b 0x14#64 } }

-- Block 344 (%0=x0, %1=x27, %2=x8, %3=x24, %4=x15, %5=x25, %6=x28, %7=x20, %8=x14, %9=x19, %10=x23, %11=x5, %12=x4, %13=x6, %14=x1, %15=x22, %16=x30, %17=x3, %18=x26)
@[expose] def decompress_ir_344 : BasicBlock :=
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
    term := .jump 346 [1, 10, 29, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 0, 11, 28] }

theorem decompress_blk344_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_344 decompress_blk_344 = true := by
  decide +kernel

theorem decompress_blk344_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 344 decompress_blk_344 == some decompress_ir_344) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_345 : List (BitVec 8) :=
  [0x0c#8, 0x21#8, 0x00#8, 0x51#8, 0x4a#8, 0x05#8, 0x00#8, 0x51#8, 0x9f#8, 0x21#8, 0x00#8, 0x31#8, 0x0c#8, 0xe5#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_345 : FnMachBlock :=
  { startOff := 8428,
    insts := [
      { inst := .addSubImm .W32 .SUB (.gpr 12#5) (.gpr 8#5) 8#12 false },
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 10#5) 1#12 false },
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 12#5) 8#12 false }
    ],
    term := some { inst := .bCond .GT 0xfffffffffffffca0#64 } }

-- Block 345 (%0=x8, %1=x10, %2=x0, %3=x11, %4=x9, %5=x27, %6=x24, %7=x15, %8=x25, %9=x3, %10=x28, %11=x20, %12=x14, %13=x19, %14=x23, %15=x26, %16=x5, %17=x4, %18=x6, %19=x1, %20=x22, %21=x30, %22=x17)
@[expose] def decompress_ir_345 : BasicBlock :=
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
    term := .condBr (.flags .GT 1) 307 [32, 30, 29, 27, 23, 17, 26, 25, 24, 19, 22, 21, 20, 18, 16, 15, 14, 13, 12, 11] 346 [0, 28, 30, 32, 26, 25, 24, 22, 21, 20, 19, 18, 16, 15, 14, 13, 12, 11, 23, 10, 17, 27] }

theorem decompress_blk345_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_345 decompress_blk_345 = true := by
  decide +kernel

theorem decompress_blk345_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 345 decompress_blk_345 == some decompress_ir_345) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_346 : List (BitVec 8) :=
  [0x5f#8, 0x05#8, 0x00#8, 0x31#8, 0x80#8, 0x31#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_346 : FnMachBlock :=
  { startOff := 8444,
    insts := [
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0x630#64 } }

-- Block 346 (%0=x10, %1=x9, %2=x0, %3=x8, %4=x24, %5=x15, %6=x25, %7=x28, %8=x20, %9=x14, %10=x19, %11=x23, %12=x5, %13=x4, %14=x6, %15=x1, %16=x22, %17=x30, %18=x3, %19=x17, %20=x26, %21=x27)
@[expose] def decompress_ir_346 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [21],  -- %22
      .pure (.const32 0x1#32) [],  -- %23
      .pure .add32 [1, 0],  -- %24
      .pure .addFlags32 [2, 1]  -- %25
    ],
    term := .condBr (.flags .EQ 0) 412 [21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5] 347 [24, 23, 22, 25, 4, 21, 20, 19, 7, 18, 17, 16, 15, 14, 5, 13, 12, 11, 10, 9, 8, 6] }

theorem decompress_blk346_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_346 decompress_blk_346 = true := by
  decide +kernel

theorem decompress_blk346_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 346 decompress_blk_346 == some decompress_ir_346) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_347 : List (BitVec 8) :=
  [0x2c#8, 0x01#8, 0x40#8, 0xf9#8, 0x0b#8, 0x20#8, 0x40#8, 0xb9#8, 0x08#8, 0x21#8, 0x00#8, 0x11#8, 0x8d#8, 0x15#8, 0x40#8, 0x38#8, 0x2c#8, 0x01#8, 0x00#8, 0xf9#8, 0x2c#8, 0x0d#8, 0x40#8, 0xb9#8, 0xab#8, 0x21#8, 0x0b#8, 0x2a#8, 0x8c#8, 0x05#8, 0x00#8, 0x31#8, 0x0b#8, 0x20#8, 0x04#8, 0x29#8, 0x2a#8, 0x31#8, 0x01#8, 0x29#8, 0x03#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_347 : FnMachBlock :=
  { startOff := 8452,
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

-- Block 347 (%0=x9, %1=x0, %2=x8, %3=x10, %4=x27, %5=x24, %6=x15, %7=x25, %8=x3, %9=x28, %10=x20, %11=x14, %12=x19, %13=x23, %14=x26, %15=x5, %16=x4, %17=x6, %18=x1, %19=x22, %20=x30, %21=x17)
@[expose] def decompress_ir_347 : BasicBlock :=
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
    term := .condBr (.flags .CC 17) 345 [3, 53, 55, 2, 56, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35] 348 [56, 1, 53, 55, 0, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35] }

theorem decompress_blk347_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_347 decompress_blk_347 = true := by
  decide +kernel

theorem decompress_blk347_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 347 decompress_blk_347 == some decompress_ir_347) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_348 : List (BitVec 8) :=
  [0x2c#8, 0x11#8, 0x40#8, 0xb9#8, 0x8c#8, 0x05#8, 0x00#8, 0x11#8, 0x2c#8, 0x11#8, 0x00#8, 0xb9#8, 0xec#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_348 : FnMachBlock :=
  { startOff := 8496,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 12#5) (.gpr 12#5) 1#12 false },
      { inst := .str .W32 (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) }
    ],
    term := some { inst := .b 0xffffffffffffffb0#64 } }

-- Block 348 (%0=x9, %1=x8, %2=x10, %3=x0, %4=x11, %5=x27, %6=x24, %7=x15, %8=x25, %9=x3, %10=x28, %11=x20, %12=x14, %13=x19, %14=x23, %15=x26, %16=x5, %17=x4, %18=x6, %19=x1, %20=x22, %21=x30, %22=x17)
@[expose] def decompress_ir_348 : BasicBlock :=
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
    term := .jump 345 [28, 27, 26, 25, 29, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7] }

theorem decompress_blk348_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_348 decompress_blk_348 = true := by
  decide +kernel

theorem decompress_blk348_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 348 decompress_blk_348 == some decompress_ir_348) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_349 : List (BitVec 8) :=
  [0x09#8, 0x00#8, 0x40#8, 0xf9#8, 0xf1#8, 0x03#8, 0x1b#8, 0x2a#8, 0xf5#8, 0x03#8, 0x18#8, 0x2a#8, 0xfb#8, 0x03#8, 0x19#8, 0x2a#8, 0xf9#8, 0x03#8, 0x17#8, 0xaa#8, 0x2a#8, 0x09#8, 0x40#8, 0xb9#8, 0x4a#8, 0x05#8, 0x00#8, 0x51#8, 0x04#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_349 : FnMachBlock :=
  { startOff := 8512,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 17#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 21#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 27#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 25#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 9#5) 0x8#64) },
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .b 0x10#64 } }

-- Block 349 (%0=x0, %1=x27, %2=x24, %3=x25, %4=x23, %5=x28, %6=x20, %7=x14, %8=x15, %9=x19, %10=x8, %11=x5, %12=x4, %13=x6, %14=x1, %15=x22, %16=x30, %17=x3, %18=x26)
@[expose] def decompress_ir_349 : BasicBlock :=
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
      .pure (.const64 0x0#64) [],  -- %29
      .pure .or64 [0, 25],  -- %30
      .pure (.const64 0x8#64) [],  -- %31
      .pure .add64 [12, 0],  -- %32
      .load .W32 false false 0,  -- %33
      .pure (.const32 0x1#32) [],  -- %34
      .pure .sub32 [1, 0],  -- %35
      .pure .zext32to64 [0],  -- %36
      .pure .zext32to64 [11],  -- %37
      .pure .zext32to64 [15],  -- %38
      .pure .zext32to64 [10]  -- %39
    ],
    term := .jump 351 [3, 34, 33, 32, 31, 30, 20, 39, 29, 28, 27, 26, 25, 24, 23, 22, 2, 1, 0, 21, 9, 37, 35] }

theorem decompress_blk349_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_349 decompress_blk_349 = true := by
  decide +kernel

theorem decompress_blk349_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 349 decompress_blk_349 == some decompress_ir_349) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_350 : List (BitVec 8) :=
  [0x08#8, 0x21#8, 0x00#8, 0x31#8, 0x4a#8, 0x05#8, 0x00#8, 0x51#8, 0x85#8, 0xdd#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_350 : FnMachBlock :=
  { startOff := 8544,
    insts := [
      { inst := .addSubImm .W32 .ADDS (.gpr 8#5) (.gpr 8#5) 8#12 false },
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .bCond .PL 0xfffffffffffffbb0#64 } }

-- Block 350 (%0=x8, %1=x10, %2=x11, %3=x0, %4=x28, %5=x20, %6=x14, %7=x15, %8=x19, %9=x9, %10=x24, %11=x23, %12=x5, %13=x4, %14=x6, %15=x1, %16=x27, %17=x17, %18=x22, %19=x30, %20=x3, %21=x21, %22=x26, %23=x25)
@[expose] def decompress_ir_350 : BasicBlock :=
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
    term := .condBr (.flags .PL 6) 298 [31, 2, 30, 23, 22, 17, 16, 29, 28, 27, 26, 25, 21, 20, 19, 18, 15, 14, 13, 11] 351 [1, 29, 28, 27, 26, 25, 24, 30, 0, 21, 20, 19, 18, 15, 14, 13, 12, 16, 17, 11, 10, 23, 22] }

theorem decompress_blk350_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_350 decompress_blk_350 = true := by
  decide +kernel

theorem decompress_blk350_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 350 decompress_blk_350 == some decompress_ir_350) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_351 : List (BitVec 8) :=
  [0x5f#8, 0x05#8, 0x00#8, 0x31#8, 0x00#8, 0x02#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_351 : FnMachBlock :=
  { startOff := 8556,
    insts := [
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0x40#64 } }

-- Block 351 (%0=x10, %1=x28, %2=x20, %3=x14, %4=x15, %5=x19, %6=x9, %7=x0, %8=x8, %9=x5, %10=x4, %11=x6, %12=x1, %13=x22, %14=x30, %15=x3, %16=x21, %17=x17, %18=x27, %19=x26, %20=x25, %21=x24, %22=x23)
@[expose] def decompress_ir_351 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [22],  -- %23
      .pure (.const32 0x1#32) [],  -- %24
      .pure .add32 [1, 0],  -- %25
      .pure .addFlags32 [2, 1]  -- %26
    ],
    term := .condBr (.flags .EQ 0) 354 [25, 24, 23, 22, 21, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6] 352 [20, 19, 18, 26, 25, 24, 23, 22, 21, 5, 4, 17, 16, 15, 14, 8, 9, 13, 12, 11, 10, 7, 6] }

theorem decompress_blk351_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_351 decompress_blk_351 = true := by
  decide +kernel

theorem decompress_blk351_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 351 decompress_blk_351 == some decompress_ir_351) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_352 : List (BitVec 8) :=
  [0x2c#8, 0x01#8, 0x40#8, 0xf9#8, 0x0b#8, 0x20#8, 0x40#8, 0xb9#8, 0x8d#8, 0x15#8, 0x40#8, 0x38#8, 0x2c#8, 0x01#8, 0x00#8, 0xf9#8, 0x0c#8, 0x41#8, 0x00#8, 0x11#8, 0xab#8, 0x21#8, 0x0b#8, 0x2a#8, 0x2d#8, 0x0d#8, 0x40#8, 0xb9#8, 0x0b#8, 0x30#8, 0x04#8, 0x29#8, 0xac#8, 0x05#8, 0x00#8, 0x31#8, 0x2a#8, 0x31#8, 0x01#8, 0x29#8, 0x23#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_352 : FnMachBlock :=
  { startOff := 8564,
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

-- Block 352 (%0=x9, %1=x0, %2=x8, %3=x10, %4=x28, %5=x20, %6=x14, %7=x15, %8=x19, %9=x24, %10=x23, %11=x5, %12=x4, %13=x6, %14=x1, %15=x27, %16=x17, %17=x22, %18=x30, %19=x3, %20=x21, %21=x26, %22=x25)
@[expose] def decompress_ir_352 : BasicBlock :=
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
    term := .condBr (.flags .CC 9) 350 [53, 52, 1, 54, 51, 50, 49, 48, 47, 55, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33] 353 [55, 53, 52, 0, 54, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33] }

theorem decompress_blk352_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_352 decompress_blk_352 = true := by
  decide +kernel

theorem decompress_blk352_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 352 decompress_blk_352 == some decompress_ir_352) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_353 : List (BitVec 8) :=
  [0x2c#8, 0x11#8, 0x40#8, 0xb9#8, 0x8c#8, 0x05#8, 0x00#8, 0x11#8, 0x2c#8, 0x11#8, 0x00#8, 0xb9#8, 0xed#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_353 : FnMachBlock :=
  { startOff := 8608,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 12#5) (.gpr 12#5) 1#12 false },
      { inst := .str .W32 (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) }
    ],
    term := some { inst := .b 0xffffffffffffffb4#64 } }

-- Block 353 (%0=x9, %1=x8, %2=x10, %3=x11, %4=x0, %5=x28, %6=x20, %7=x14, %8=x15, %9=x19, %10=x24, %11=x23, %12=x5, %13=x4, %14=x6, %15=x1, %16=x27, %17=x17, %18=x22, %19=x30, %20=x3, %21=x21, %22=x26, %23=x25)
@[expose] def decompress_ir_353 : BasicBlock :=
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
    term := .jump 350 [29, 28, 27, 26, 25, 24, 23, 22, 21, 30, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7] }

theorem decompress_blk353_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_353 decompress_blk_353 = true := by
  decide +kernel

theorem decompress_blk353_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 353 decompress_blk_353 == some decompress_ir_353) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_354 : List (BitVec 8) :=
  [0xe2#8, 0x03#8, 0x1c#8, 0xaa#8, 0xeb#8, 0x03#8, 0x14#8, 0x2a#8, 0xfc#8, 0x03#8, 0x0e#8, 0x2a#8, 0xae#8, 0x03#8, 0x5e#8, 0xf8#8, 0xb4#8, 0x83#8, 0x5d#8, 0xb8#8, 0xa7#8, 0x03#8, 0x5f#8, 0xb8#8, 0xe0#8, 0x03#8, 0x1f#8, 0x2a#8, 0xf2#8, 0x03#8, 0x0f#8, 0x2a#8, 0xf0#8, 0x03#8, 0x13#8, 0x2a#8, 0xd9#8, 0x01#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_354 : FnMachBlock :=
  { startOff := 8624,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 28#5) (.xzr) (.gpr 14#5) .LSL 0 },
      { inst := .ldr .W64 .X64 false (.gpr 14#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffe0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 20#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffd8#64) },
      { inst := .ldr .W32 .W32 false (.gpr 7#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff0#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 0#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 18#5) (.xzr) (.gpr 15#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 16#5) (.xzr) (.gpr 19#5) .LSL 0 }
    ],
    term := some { inst := .b 0x764#64 } }

-- Block 354 (%0=x28, %1=x20, %2=x14, %3=x15, %4=x19, %5=x5, %6=x4, %7=x6, %8=x1, %9=x22, %10=x30, %11=x3, %12=x21, %13=x17, %14=x27, %15=x26, %16=x25)
@[expose] def decompress_ir_354 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %17
      .pure .or64 [0, 17],  -- %18
      .pure (.const32 0x0#32) [],  -- %19
      .pure .trunc64to32 [18],  -- %20
      .pure .or32 [1, 0],  -- %21
      .pure (.const32 0x0#32) [],  -- %22
      .pure .trunc64to32 [20],  -- %23
      .pure .or32 [1, 0],  -- %24
      .pure (.allocaAddr 0 136) [],  -- %25
      .pure (.const64 0xffffffffffffffe0#64) [],  -- %26
      .pure .add64 [1, 0],  -- %27
      .load .X64 false true 0,  -- %28
      .pure (.allocaAddr 0 136) [],  -- %29
      .pure (.const64 0xffffffffffffffd8#64) [],  -- %30
      .pure .add64 [1, 0],  -- %31
      .load .W32 false false 0,  -- %32
      .pure (.allocaAddr 0 136) [],  -- %33
      .pure (.const64 0xfffffffffffffff0#64) [],  -- %34
      .pure .add64 [1, 0],  -- %35
      .load .W32 false false 0,  -- %36
      .pure (.const32 0x0#32) [],  -- %37
      .pure (.const32 0x0#32) [],  -- %38
      .pure .or32 [1, 0],  -- %39
      .pure (.const32 0x0#32) [],  -- %40
      .pure .trunc64to32 [37],  -- %41
      .pure .or32 [1, 0],  -- %42
      .pure (.const32 0x0#32) [],  -- %43
      .pure .trunc64to32 [39],  -- %44
      .pure .or32 [1, 0],  -- %45
      .pure .zext32to64 [13],  -- %46
      .pure .zext32to64 [25],  -- %47
      .pure .zext32to64 [5],  -- %48
      .pure .zext32to64 [24],  -- %49
      .pure .zext32to64 [13],  -- %50
      .pure .zext32to64 [5],  -- %51
      .pure .zext32to64 [12]  -- %52
    ],
    term := .jump 427 [47, 46, 45, 44, 43, 42, 6, 5, 4, 34, 41, 40, 3, 39, 2, 1, 38, 37, 24, 36, 0] }

theorem decompress_blk354_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_354 decompress_blk_354 = true := by
  decide +kernel

theorem decompress_blk354_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 354 decompress_blk_354 == some decompress_ir_354) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_355 : List (BitVec 8) :=
  [0xeb#8, 0x03#8, 0x07#8, 0x2a#8, 0xe7#8, 0x03#8, 0x1a#8, 0x2a#8, 0xfa#8, 0x03#8, 0x03#8, 0x2a#8, 0xa3#8, 0x83#8, 0x5b#8, 0xb8#8, 0xe6#8, 0x03#8, 0x1f#8, 0x2a#8, 0x49#8, 0x03#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_355 : FnMachBlock :=
  { startOff := 8664,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.xzr) (.gpr 7#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 7#5) (.xzr) (.gpr 26#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 26#5) (.xzr) (.gpr 3#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 3#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffb8#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 6#5) (.xzr) (.xzr) .LSL 0 }
    ],
    term := some { inst := .b 0xd24#64 } }

-- Block 355 (%0=x7, %1=x26, %2=x3, %3=x24, %4=x21, %5=x18, %6=x25, %7=x27, %8=x17, %9=x20, %10=x28, %11=x23, %12=x0, %13=x2, %14=x16, %15=x15, %16=x4, %17=x19, %18=x1, %19=x5, %20=x14, %21=x30, %22=x22)
@[expose] def decompress_ir_355 : BasicBlock :=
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
      .pure (.allocaAddr 0 136) [],  -- %32
      .pure (.const64 0xffffffffffffffb8#64) [],  -- %33
      .pure .add64 [1, 0],  -- %34
      .load .W32 false false 0,  -- %35
      .pure (.const32 0x0#32) [],  -- %36
      .pure (.const32 0x0#32) [],  -- %37
      .pure .or32 [1, 0],  -- %38
      .pure .zext32to64 [0],  -- %39
      .pure .zext32to64 [8],  -- %40
      .pure .zext32to64 [15],  -- %41
      .pure .zext32to64 [6],  -- %42
      .pure .zext32to64 [14]  -- %43
    ],
    term := .jump 478 [4, 40, 39, 3, 38, 37, 36, 35, 34, 2, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 1, 0, 21] }

theorem decompress_blk355_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_355 decompress_blk_355 = true := by
  decide +kernel

theorem decompress_blk355_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 355 decompress_blk_355 == some decompress_ir_355) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_356 : List (BitVec 8) :=
  [0x09#8, 0x00#8, 0x40#8, 0xf9#8, 0xf1#8, 0x03#8, 0x1b#8, 0x2a#8, 0x2a#8, 0x09#8, 0x40#8, 0xb9#8, 0x4a#8, 0x05#8, 0x00#8, 0x51#8, 0x04#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_356 : FnMachBlock :=
  { startOff := 8688,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 17#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 9#5) 0x8#64) },
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .b 0x10#64 } }

-- Block 356 (%0=x0, %1=x27, %2=x8, %3=x24, %4=x15, %5=x25, %6=x28, %7=x20, %8=x14, %9=x19, %10=x23, %11=x5, %12=x4, %13=x6, %14=x1, %15=x22, %16=x30, %17=x3, %18=x26)
@[expose] def decompress_ir_356 : BasicBlock :=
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
    term := .jump 358 [1, 10, 29, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 0, 11, 28] }

theorem decompress_blk356_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_356 decompress_blk_356 = true := by
  decide +kernel

theorem decompress_blk356_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 356 decompress_blk_356 == some decompress_ir_356) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_357 : List (BitVec 8) :=
  [0x08#8, 0x21#8, 0x00#8, 0x31#8, 0x4a#8, 0x05#8, 0x00#8, 0x51#8, 0xe5#8, 0xd6#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_357 : FnMachBlock :=
  { startOff := 8708,
    insts := [
      { inst := .addSubImm .W32 .ADDS (.gpr 8#5) (.gpr 8#5) 8#12 false },
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .bCond .PL 0xfffffffffffffadc#64 } }

-- Block 357 (%0=x8, %1=x10, %2=x11, %3=x0, %4=x9, %5=x27, %6=x24, %7=x25, %8=x23, %9=x15, %10=x28, %11=x20, %12=x14, %13=x19, %14=x5, %15=x4, %16=x6, %17=x1, %18=x22, %19=x30, %20=x3, %21=x17, %22=x26)
@[expose] def decompress_ir_357 : BasicBlock :=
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
    term := .condBr (.flags .PL 6) 295 [30, 2, 29, 27, 26, 25, 24, 22, 21, 20, 23, 19, 18, 17, 16, 15, 14, 13, 12, 10] 358 [1, 28, 29, 0, 26, 23, 25, 22, 21, 20, 19, 24, 18, 17, 16, 15, 14, 13, 12, 11, 10, 27] }

theorem decompress_blk357_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_357 decompress_blk_357 = true := by
  decide +kernel

theorem decompress_blk357_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 357 decompress_blk_357 == some decompress_ir_357) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_358 : List (BitVec 8) :=
  [0x5f#8, 0x05#8, 0x00#8, 0x31#8, 0xe0#8, 0x28#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_358 : FnMachBlock :=
  { startOff := 8720,
    insts := [
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0x51c#64 } }

-- Block 358 (%0=x10, %1=x9, %2=x0, %3=x8, %4=x24, %5=x15, %6=x25, %7=x28, %8=x20, %9=x14, %10=x19, %11=x23, %12=x5, %13=x4, %14=x6, %15=x1, %16=x22, %17=x30, %18=x3, %19=x17, %20=x26, %21=x27)
@[expose] def decompress_ir_358 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [21],  -- %22
      .pure (.const32 0x1#32) [],  -- %23
      .pure .add32 [1, 0],  -- %24
      .pure .addFlags32 [2, 1]  -- %25
    ],
    term := .condBr (.flags .EQ 0) 412 [21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5] 359 [24, 23, 22, 25, 4, 21, 19, 14, 20, 18, 17, 16, 15, 13, 12, 11, 10, 9, 8, 7, 6, 5] }

theorem decompress_blk358_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_358 decompress_blk_358 = true := by
  decide +kernel

theorem decompress_blk358_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 358 decompress_blk_358 == some decompress_ir_358) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_359 : List (BitVec 8) :=
  [0x2c#8, 0x01#8, 0x40#8, 0xf9#8, 0x0b#8, 0x20#8, 0x40#8, 0xb9#8, 0x8d#8, 0x15#8, 0x40#8, 0x38#8, 0x2c#8, 0x01#8, 0x00#8, 0xf9#8, 0x0c#8, 0x41#8, 0x00#8, 0x11#8, 0xab#8, 0x21#8, 0x0b#8, 0x2a#8, 0x2d#8, 0x0d#8, 0x40#8, 0xb9#8, 0x0b#8, 0x30#8, 0x04#8, 0x29#8, 0xac#8, 0x05#8, 0x00#8, 0x31#8, 0x2a#8, 0x31#8, 0x01#8, 0x29#8, 0x23#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_359 : FnMachBlock :=
  { startOff := 8728,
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

-- Block 359 (%0=x9, %1=x0, %2=x8, %3=x10, %4=x27, %5=x24, %6=x25, %7=x23, %8=x15, %9=x28, %10=x20, %11=x14, %12=x19, %13=x5, %14=x4, %15=x6, %16=x1, %17=x22, %18=x30, %19=x3, %20=x17, %21=x26)
@[expose] def decompress_ir_359 : BasicBlock :=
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
    term := .condBr (.flags .CC 9) 357 [52, 51, 1, 53, 54, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33] 360 [54, 52, 51, 0, 53, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33] }

theorem decompress_blk359_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_359 decompress_blk_359 = true := by
  decide +kernel

theorem decompress_blk359_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 359 decompress_blk_359 == some decompress_ir_359) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_360 : List (BitVec 8) :=
  [0x2c#8, 0x11#8, 0x40#8, 0xb9#8, 0x8c#8, 0x05#8, 0x00#8, 0x11#8, 0x2c#8, 0x11#8, 0x00#8, 0xb9#8, 0xed#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_360 : FnMachBlock :=
  { startOff := 8772,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 12#5) (.gpr 12#5) 1#12 false },
      { inst := .str .W32 (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) }
    ],
    term := some { inst := .b 0xffffffffffffffb4#64 } }

-- Block 360 (%0=x9, %1=x8, %2=x10, %3=x11, %4=x0, %5=x27, %6=x24, %7=x25, %8=x23, %9=x15, %10=x28, %11=x20, %12=x14, %13=x19, %14=x5, %15=x4, %16=x6, %17=x1, %18=x22, %19=x30, %20=x3, %21=x17, %22=x26)
@[expose] def decompress_ir_360 : BasicBlock :=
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
    term := .jump 357 [28, 27, 26, 25, 29, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7] }

theorem decompress_blk360_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_360 decompress_blk_360 = true := by
  decide +kernel

theorem decompress_blk360_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 360 decompress_blk_360 == some decompress_ir_360) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_361 : List (BitVec 8) :=
  [0x09#8, 0x00#8, 0x40#8, 0xf9#8, 0xf1#8, 0x03#8, 0x1b#8, 0x2a#8, 0xf5#8, 0x03#8, 0x18#8, 0x2a#8, 0xfb#8, 0x03#8, 0x19#8, 0x2a#8, 0x2a#8, 0x09#8, 0x40#8, 0xb9#8, 0x4a#8, 0x05#8, 0x00#8, 0x51#8, 0x04#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def decompress_blk_361 : FnMachBlock :=
  { startOff := 8788,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 17#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 21#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 27#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 9#5) 0x8#64) },
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .b 0x10#64 } }

-- Block 361 (%0=x0, %1=x27, %2=x24, %3=x25, %4=x8, %5=x15, %6=x28, %7=x20, %8=x14, %9=x19, %10=x23, %11=x5, %12=x4, %13=x6, %14=x1, %15=x22, %16=x30, %17=x3, %18=x26, %19=x7)
@[expose] def decompress_ir_361 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .X64 false true 19,  -- %20
      .pure (.const32 0x0#32) [],  -- %21
      .pure .trunc64to32 [20],  -- %22
      .pure .or32 [1, 0],  -- %23
      .pure (.const32 0x0#32) [],  -- %24
      .pure .trunc64to32 [22],  -- %25
      .pure .or32 [1, 0],  -- %26
      .pure (.const32 0x0#32) [],  -- %27
      .pure .trunc64to32 [24],  -- %28
      .pure .or32 [1, 0],  -- %29
      .pure (.const64 0x8#64) [],  -- %30
      .pure .add64 [10, 0],  -- %31
      .load .W32 false false 0,  -- %32
      .pure (.const32 0x1#32) [],  -- %33
      .pure .sub32 [1, 0],  -- %34
      .pure .zext32to64 [0],  -- %35
      .pure .zext32to64 [12],  -- %36
      .pure .zext32to64 [10],  -- %37
      .pure .zext32to64 [8]  -- %38
    ],
    term := .jump 363 [3, 18, 38, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 2, 23, 22, 21, 1, 0, 20, 35, 36, 19] }

theorem decompress_blk361_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_361 decompress_blk_361 = true := by
  decide +kernel

theorem decompress_blk361_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 361 decompress_blk_361 == some decompress_ir_361) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_362 : List (BitVec 8) :=
  [0x08#8, 0x21#8, 0x00#8, 0x31#8, 0x4a#8, 0x05#8, 0x00#8, 0x51#8, 0x45#8, 0xd1#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_362 : FnMachBlock :=
  { startOff := 8816,
    insts := [
      { inst := .addSubImm .W32 .ADDS (.gpr 8#5) (.gpr 8#5) 8#12 false },
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .bCond .PL 0xfffffffffffffa28#64 } }

-- Block 362 (%0=x8, %1=x10, %2=x11, %3=x0, %4=x17, %5=x9, %6=x15, %7=x1, %8=x28, %9=x25, %10=x19, %11=x6, %12=x5, %13=x24, %14=x3, %15=x30, %16=x23, %17=x14, %18=x20, %19=x4, %20=x7, %21=x22, %22=x21, %23=x27, %24=x26)
@[expose] def decompress_ir_362 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [24],  -- %25
      .pure (.const32 0x8#32) [],  -- %26
      .pure .add32 [1, 0],  -- %27
      .pure .addFlags32 [2, 1],  -- %28
      .pure .trunc64to32 [27],  -- %29
      .pure (.const32 0x1#32) [],  -- %30
      .pure .sub32 [1, 0],  -- %31
      .pure .zext32to64 [4],  -- %32
      .pure .zext32to64 [1],  -- %33
      .pure .zext32to64 [6]  -- %34
    ],
    term := .condBr (.flags .PL 6) 290 [32, 2, 31, 30, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10] 363 [1, 29, 31, 0, 28, 26, 16, 17, 24, 18, 22, 15, 23, 27, 30, 13, 19, 20, 12, 11, 10, 25, 21, 14] }

theorem decompress_blk362_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_362 decompress_blk_362 = true := by
  decide +kernel

theorem decompress_blk362_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 362 decompress_blk_362 == some decompress_ir_362) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_363 : List (BitVec 8) :=
  [0x5f#8, 0x05#8, 0x00#8, 0x31#8, 0x00#8, 0x02#8, 0x00#8, 0x54#8]

@[expose] def decompress_blk_363 : FnMachBlock :=
  { startOff := 8828,
    insts := [
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0x40#64 } }

-- Block 363 (%0=x10, %1=x9, %2=x0, %3=x8, %4=x15, %5=x28, %6=x20, %7=x14, %8=x19, %9=x23, %10=x5, %11=x4, %12=x6, %13=x1, %14=x17, %15=x22, %16=x30, %17=x3, %18=x21, %19=x27, %20=x26, %21=x25, %22=x24, %23=x7)
@[expose] def decompress_ir_363 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [23],  -- %24
      .pure (.const32 0x1#32) [],  -- %25
      .pure .add32 [1, 0],  -- %26
      .pure .addFlags32 [2, 1]  -- %27
    ],
    term := .condBr (.flags .EQ 0) 366 [23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 12, 11, 10, 9, 13, 8, 7] 364 [26, 25, 24, 27, 13, 23, 14, 22, 6, 19, 15, 17, 5, 10, 11, 18, 20, 21, 16, 4, 12, 9, 8, 7] }

theorem decompress_blk363_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_363 decompress_blk_363 = true := by
  decide +kernel

theorem decompress_blk363_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 363 decompress_blk_363 == some decompress_ir_363) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_364 : List (BitVec 8) :=
  [0x2c#8, 0x01#8, 0x40#8, 0xf9#8, 0x0b#8, 0x20#8, 0x40#8, 0xb9#8, 0x8d#8, 0x15#8, 0x40#8, 0x38#8, 0x2c#8, 0x01#8, 0x00#8, 0xf9#8, 0x0c#8, 0x41#8, 0x00#8, 0x11#8, 0xab#8, 0x21#8, 0x0b#8, 0x2a#8, 0x2d#8, 0x0d#8, 0x40#8, 0xb9#8, 0x0b#8, 0x30#8, 0x04#8, 0x29#8, 0xac#8, 0x05#8, 0x00#8, 0x31#8, 0x2a#8, 0x31#8, 0x01#8, 0x29#8, 0x23#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def decompress_blk_364 : FnMachBlock :=
  { startOff := 8836,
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

-- Block 364 (%0=x9, %1=x0, %2=x8, %3=x10, %4=x17, %5=x15, %6=x1, %7=x28, %8=x25, %9=x19, %10=x6, %11=x5, %12=x24, %13=x3, %14=x30, %15=x23, %16=x14, %17=x20, %18=x4, %19=x7, %20=x22, %21=x21, %22=x27, %23=x26)
@[expose] def decompress_ir_364 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .X64 false true 23,  -- %24
      .pure (.const64 0x20#64) [],  -- %25
      .pure .add64 [24, 0],  -- %26
      .load .W32 false false 0,  -- %27
      .pure (.const64 0x1#64) [],  -- %28
      .pure .add64 [4, 0],  -- %29
      .load .B8 false false 5,  -- %30
      .store .X64 30 1,  -- effect
      .pure .trunc64to32 [28],  -- %31
      .pure (.const32 0x10#32) [],  -- %32
      .pure .add32 [1, 0],  -- %33
      .pure (.shl32Imm 8) [6],  -- %34
      .pure .or32 [4, 0],  -- %35
      .pure (.const64 0xc#64) [],  -- %36
      .pure .add64 [36, 0],  -- %37
      .load .W32 false false 0,  -- %38
      .pure .zext32to64 [3],  -- %39
      .pure .zext32to64 [6],  -- %40
      .pure (.shl64Imm 32) [0],  -- %41
      .pure .or64 [2, 0],  -- %42
      .pure (.const64 0x20#64) [],  -- %43
      .pure .add64 [42, 0],  -- %44
      .store .X64 0 2,  -- effect
      .pure (.const32 0x1#32) [],  -- %45
      .pure .add32 [7, 0],  -- %46
      .pure .addFlags32 [8, 1],  -- %47
      .pure .trunc64to32 [44],  -- %48
      .pure .zext32to64 [0],  -- %49
      .pure .zext32to64 [3],  -- %50
      .pure (.shl64Imm 32) [0],  -- %51
      .pure .or64 [2, 0],  -- %52
      .pure (.const64 0x8#64) [],  -- %53
      .pure .add64 [53, 0],  -- %54
      .store .X64 0 2,  -- effect
      .pure .zext32to64 [19],  -- %55
      .pure .zext32to64 [20]  -- %56
    ],
    term := .condBr (.flags .CC 9) 362 [54, 53, 1, 55, 52, 56, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33] 365 [56, 54, 53, 0, 55, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33] }

theorem decompress_blk364_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_364 decompress_blk_364 = true := by
  decide +kernel

theorem decompress_blk364_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 364 decompress_blk_364 == some decompress_ir_364) = true := by
  decide +kernel

@[expose] def decompress_blkBytes_365 : List (BitVec 8) :=
  [0x2c#8, 0x11#8, 0x40#8, 0xb9#8, 0x8c#8, 0x05#8, 0x00#8, 0x11#8, 0x2c#8, 0x11#8, 0x00#8, 0xb9#8, 0xed#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def decompress_blk_365 : FnMachBlock :=
  { startOff := 8880,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 12#5) (.gpr 12#5) 1#12 false },
      { inst := .str .W32 (.gpr 12#5) (.Offset (.gpr 9#5) 0x10#64) }
    ],
    term := some { inst := .b 0xffffffffffffffb4#64 } }

-- Block 365 (%0=x9, %1=x8, %2=x10, %3=x11, %4=x0, %5=x17, %6=x15, %7=x1, %8=x28, %9=x25, %10=x19, %11=x6, %12=x5, %13=x24, %14=x3, %15=x30, %16=x23, %17=x14, %18=x20, %19=x4, %20=x7, %21=x22, %22=x21, %23=x27, %24=x26)
@[expose] def decompress_ir_365 : BasicBlock :=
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
    term := .jump 362 [30, 29, 28, 27, 26, 31, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7] }

theorem decompress_blk365_mach :
    checkFnMachBlockBytes bZ2_decompressAtom.relocs decompress_blkBytes_365 decompress_blk_365 = true := by
  decide +kernel

theorem decompress_blk365_lift :
    (liftFnBlockFast decompressBlockOffs decompressHints 365 decompress_blk_365 == some decompress_ir_365) = true := by
  decide +kernel

@[expose] def decompress_shard3_chunks : List (List (BitVec 8) × List (BitVec 8)) :=
  (List.append (List.append (List.append [([], decompress_blkBytes_268), ([], decompress_blkBytes_269), ([], decompress_blkBytes_270), ([], decompress_blkBytes_271), ([], decompress_blkBytes_272), ([], decompress_blkBytes_273), ([], decompress_blkBytes_274), ([], decompress_blkBytes_275), ([], decompress_blkBytes_276), ([], decompress_blkBytes_277), ([], decompress_blkBytes_278), ([], decompress_blkBytes_279)] [([], decompress_blkBytes_280), ([], decompress_blkBytes_281), ([], decompress_blkBytes_282), ([], decompress_blkBytes_283), ([], decompress_blkBytes_284), ([], decompress_blkBytes_285), ([], decompress_blkBytes_286), ([], decompress_blkBytes_287), ([], decompress_blkBytes_288), ([], decompress_blkBytes_289), ([], decompress_blkBytes_290), ([], decompress_blkBytes_291)]) (List.append [([], decompress_blkBytes_292), ([], decompress_blkBytes_293), ([], decompress_blkBytes_294), ([], decompress_blkBytes_295), ([], decompress_blkBytes_296), ([], decompress_blkBytes_297), ([], decompress_blkBytes_298), ([], decompress_blkBytes_299), ([], decompress_blkBytes_300), ([], decompress_blkBytes_301), ([], decompress_blkBytes_302), ([], decompress_blkBytes_303)] [([], decompress_blkBytes_304), ([], decompress_blkBytes_305), ([], decompress_blkBytes_306), ([], decompress_blkBytes_307), ([], decompress_blkBytes_308), ([], decompress_blkBytes_309), ([], decompress_blkBytes_310), ([], decompress_blkBytes_311), ([], decompress_blkBytes_312), ([], decompress_blkBytes_313), ([], decompress_blkBytes_314), ([], decompress_blkBytes_315), ([], decompress_blkBytes_316)])) (List.append (List.append [([], decompress_blkBytes_317), ([], decompress_blkBytes_318), ([], decompress_blkBytes_319), ([], decompress_blkBytes_320), ([], decompress_blkBytes_321), ([], decompress_blkBytes_322), ([], decompress_blkBytes_323), ([], decompress_blkBytes_324), ([], decompress_blkBytes_325), ([], decompress_blkBytes_326), ([], decompress_blkBytes_327), ([], decompress_blkBytes_328)] [([], decompress_blkBytes_329), ([], decompress_blkBytes_330), ([], decompress_blkBytes_331), ([], decompress_blkBytes_332), ([], decompress_blkBytes_333), ([], decompress_blkBytes_334), ([], decompress_blkBytes_335), ([], decompress_blkBytes_336), ([], decompress_blkBytes_337), ([], decompress_blkBytes_338), ([], decompress_blkBytes_339), ([], decompress_blkBytes_340)]) (List.append [([], decompress_blkBytes_341), ([], decompress_blkBytes_342), ([], decompress_blkBytes_343), ([], decompress_blkBytes_344), ([], decompress_blkBytes_345), ([], decompress_blkBytes_346), ([], decompress_blkBytes_347), ([], decompress_blkBytes_348), ([], decompress_blkBytes_349), ([], decompress_blkBytes_350), ([], decompress_blkBytes_351), ([], decompress_blkBytes_352)] [([], decompress_blkBytes_353), ([], decompress_blkBytes_354), ([], decompress_blkBytes_355), ([], decompress_blkBytes_356), ([], decompress_blkBytes_357), ([], decompress_blkBytes_358), ([], decompress_blkBytes_359), ([], decompress_blkBytes_360), ([], decompress_blkBytes_361), ([], decompress_blkBytes_362), ([], decompress_blkBytes_363), ([], decompress_blkBytes_364), ([], decompress_blkBytes_365)])))

@[expose] def decompress_shard3_blks : List FnMachBlock :=
  (List.append (List.append (List.append [decompress_blk_268, decompress_blk_269, decompress_blk_270, decompress_blk_271, decompress_blk_272, decompress_blk_273, decompress_blk_274, decompress_blk_275, decompress_blk_276, decompress_blk_277, decompress_blk_278, decompress_blk_279] [decompress_blk_280, decompress_blk_281, decompress_blk_282, decompress_blk_283, decompress_blk_284, decompress_blk_285, decompress_blk_286, decompress_blk_287, decompress_blk_288, decompress_blk_289, decompress_blk_290, decompress_blk_291]) (List.append [decompress_blk_292, decompress_blk_293, decompress_blk_294, decompress_blk_295, decompress_blk_296, decompress_blk_297, decompress_blk_298, decompress_blk_299, decompress_blk_300, decompress_blk_301, decompress_blk_302, decompress_blk_303] [decompress_blk_304, decompress_blk_305, decompress_blk_306, decompress_blk_307, decompress_blk_308, decompress_blk_309, decompress_blk_310, decompress_blk_311, decompress_blk_312, decompress_blk_313, decompress_blk_314, decompress_blk_315, decompress_blk_316])) (List.append (List.append [decompress_blk_317, decompress_blk_318, decompress_blk_319, decompress_blk_320, decompress_blk_321, decompress_blk_322, decompress_blk_323, decompress_blk_324, decompress_blk_325, decompress_blk_326, decompress_blk_327, decompress_blk_328] [decompress_blk_329, decompress_blk_330, decompress_blk_331, decompress_blk_332, decompress_blk_333, decompress_blk_334, decompress_blk_335, decompress_blk_336, decompress_blk_337, decompress_blk_338, decompress_blk_339, decompress_blk_340]) (List.append [decompress_blk_341, decompress_blk_342, decompress_blk_343, decompress_blk_344, decompress_blk_345, decompress_blk_346, decompress_blk_347, decompress_blk_348, decompress_blk_349, decompress_blk_350, decompress_blk_351, decompress_blk_352] [decompress_blk_353, decompress_blk_354, decompress_blk_355, decompress_blk_356, decompress_blk_357, decompress_blk_358, decompress_blk_359, decompress_blk_360, decompress_blk_361, decompress_blk_362, decompress_blk_363, decompress_blk_364, decompress_blk_365])))

@[expose] def decompress_shard3_irs : List BasicBlock :=
  (List.append (List.append (List.append [decompress_ir_268, decompress_ir_269, decompress_ir_270, decompress_ir_271, decompress_ir_272, decompress_ir_273, decompress_ir_274, decompress_ir_275, decompress_ir_276, decompress_ir_277, decompress_ir_278, decompress_ir_279] [decompress_ir_280, decompress_ir_281, decompress_ir_282, decompress_ir_283, decompress_ir_284, decompress_ir_285, decompress_ir_286, decompress_ir_287, decompress_ir_288, decompress_ir_289, decompress_ir_290, decompress_ir_291]) (List.append [decompress_ir_292, decompress_ir_293, decompress_ir_294, decompress_ir_295, decompress_ir_296, decompress_ir_297, decompress_ir_298, decompress_ir_299, decompress_ir_300, decompress_ir_301, decompress_ir_302, decompress_ir_303] [decompress_ir_304, decompress_ir_305, decompress_ir_306, decompress_ir_307, decompress_ir_308, decompress_ir_309, decompress_ir_310, decompress_ir_311, decompress_ir_312, decompress_ir_313, decompress_ir_314, decompress_ir_315, decompress_ir_316])) (List.append (List.append [decompress_ir_317, decompress_ir_318, decompress_ir_319, decompress_ir_320, decompress_ir_321, decompress_ir_322, decompress_ir_323, decompress_ir_324, decompress_ir_325, decompress_ir_326, decompress_ir_327, decompress_ir_328] [decompress_ir_329, decompress_ir_330, decompress_ir_331, decompress_ir_332, decompress_ir_333, decompress_ir_334, decompress_ir_335, decompress_ir_336, decompress_ir_337, decompress_ir_338, decompress_ir_339, decompress_ir_340]) (List.append [decompress_ir_341, decompress_ir_342, decompress_ir_343, decompress_ir_344, decompress_ir_345, decompress_ir_346, decompress_ir_347, decompress_ir_348, decompress_ir_349, decompress_ir_350, decompress_ir_351, decompress_ir_352] [decompress_ir_353, decompress_ir_354, decompress_ir_355, decompress_ir_356, decompress_ir_357, decompress_ir_358, decompress_ir_359, decompress_ir_360, decompress_ir_361, decompress_ir_362, decompress_ir_363, decompress_ir_364, decompress_ir_365])))

theorem decompress_shard3_mach :
    ListForall2 (fun (p : List (BitVec 8) × List (BitVec 8)) (b : FnMachBlock) => checkFnMachBlockBytes bZ2_decompressAtom.relocs p.2 b = true)
      decompress_shard3_chunks decompress_shard3_blks :=
  (ListForall2.append (ListForall2.append (ListForall2.append (.cons decompress_blk268_mach (.cons decompress_blk269_mach (.cons decompress_blk270_mach (.cons decompress_blk271_mach (.cons decompress_blk272_mach (.cons decompress_blk273_mach (.cons decompress_blk274_mach (.cons decompress_blk275_mach (.cons decompress_blk276_mach (.cons decompress_blk277_mach (.cons decompress_blk278_mach (.cons decompress_blk279_mach .nil)))))))))))) (.cons decompress_blk280_mach (.cons decompress_blk281_mach (.cons decompress_blk282_mach (.cons decompress_blk283_mach (.cons decompress_blk284_mach (.cons decompress_blk285_mach (.cons decompress_blk286_mach (.cons decompress_blk287_mach (.cons decompress_blk288_mach (.cons decompress_blk289_mach (.cons decompress_blk290_mach (.cons decompress_blk291_mach .nil))))))))))))) (ListForall2.append (.cons decompress_blk292_mach (.cons decompress_blk293_mach (.cons decompress_blk294_mach (.cons decompress_blk295_mach (.cons decompress_blk296_mach (.cons decompress_blk297_mach (.cons decompress_blk298_mach (.cons decompress_blk299_mach (.cons decompress_blk300_mach (.cons decompress_blk301_mach (.cons decompress_blk302_mach (.cons decompress_blk303_mach .nil)))))))))))) (.cons decompress_blk304_mach (.cons decompress_blk305_mach (.cons decompress_blk306_mach (.cons decompress_blk307_mach (.cons decompress_blk308_mach (.cons decompress_blk309_mach (.cons decompress_blk310_mach (.cons decompress_blk311_mach (.cons decompress_blk312_mach (.cons decompress_blk313_mach (.cons decompress_blk314_mach (.cons decompress_blk315_mach (.cons decompress_blk316_mach .nil))))))))))))))) (ListForall2.append (ListForall2.append (.cons decompress_blk317_mach (.cons decompress_blk318_mach (.cons decompress_blk319_mach (.cons decompress_blk320_mach (.cons decompress_blk321_mach (.cons decompress_blk322_mach (.cons decompress_blk323_mach (.cons decompress_blk324_mach (.cons decompress_blk325_mach (.cons decompress_blk326_mach (.cons decompress_blk327_mach (.cons decompress_blk328_mach .nil)))))))))))) (.cons decompress_blk329_mach (.cons decompress_blk330_mach (.cons decompress_blk331_mach (.cons decompress_blk332_mach (.cons decompress_blk333_mach (.cons decompress_blk334_mach (.cons decompress_blk335_mach (.cons decompress_blk336_mach (.cons decompress_blk337_mach (.cons decompress_blk338_mach (.cons decompress_blk339_mach (.cons decompress_blk340_mach .nil))))))))))))) (ListForall2.append (.cons decompress_blk341_mach (.cons decompress_blk342_mach (.cons decompress_blk343_mach (.cons decompress_blk344_mach (.cons decompress_blk345_mach (.cons decompress_blk346_mach (.cons decompress_blk347_mach (.cons decompress_blk348_mach (.cons decompress_blk349_mach (.cons decompress_blk350_mach (.cons decompress_blk351_mach (.cons decompress_blk352_mach .nil)))))))))))) (.cons decompress_blk353_mach (.cons decompress_blk354_mach (.cons decompress_blk355_mach (.cons decompress_blk356_mach (.cons decompress_blk357_mach (.cons decompress_blk358_mach (.cons decompress_blk359_mach (.cons decompress_blk360_mach (.cons decompress_blk361_mach (.cons decompress_blk362_mach (.cons decompress_blk363_mach (.cons decompress_blk364_mach (.cons decompress_blk365_mach .nil))))))))))))))))

theorem decompress_shard3_lift :
    ListForall2 (fun (p : FnMachBlock × Nat) (ir : BasicBlock) => (liftFnBlockFast decompressBlockOffs decompressHints p.2 p.1 .sysv == some ir) = true)
      (decompress_shard3_blks.zipIdx 268) decompress_shard3_irs :=
  (ListForall2.append_zipIdx 317 (ListForall2.append_zipIdx 292 (ListForall2.append_zipIdx 280 (.cons decompress_blk268_lift (.cons decompress_blk269_lift (.cons decompress_blk270_lift (.cons decompress_blk271_lift (.cons decompress_blk272_lift (.cons decompress_blk273_lift (.cons decompress_blk274_lift (.cons decompress_blk275_lift (.cons decompress_blk276_lift (.cons decompress_blk277_lift (.cons decompress_blk278_lift (.cons decompress_blk279_lift .nil)))))))))))) (.cons decompress_blk280_lift (.cons decompress_blk281_lift (.cons decompress_blk282_lift (.cons decompress_blk283_lift (.cons decompress_blk284_lift (.cons decompress_blk285_lift (.cons decompress_blk286_lift (.cons decompress_blk287_lift (.cons decompress_blk288_lift (.cons decompress_blk289_lift (.cons decompress_blk290_lift (.cons decompress_blk291_lift .nil))))))))))))) (ListForall2.append_zipIdx 304 (.cons decompress_blk292_lift (.cons decompress_blk293_lift (.cons decompress_blk294_lift (.cons decompress_blk295_lift (.cons decompress_blk296_lift (.cons decompress_blk297_lift (.cons decompress_blk298_lift (.cons decompress_blk299_lift (.cons decompress_blk300_lift (.cons decompress_blk301_lift (.cons decompress_blk302_lift (.cons decompress_blk303_lift .nil)))))))))))) (.cons decompress_blk304_lift (.cons decompress_blk305_lift (.cons decompress_blk306_lift (.cons decompress_blk307_lift (.cons decompress_blk308_lift (.cons decompress_blk309_lift (.cons decompress_blk310_lift (.cons decompress_blk311_lift (.cons decompress_blk312_lift (.cons decompress_blk313_lift (.cons decompress_blk314_lift (.cons decompress_blk315_lift (.cons decompress_blk316_lift .nil))))))))))))))) (ListForall2.append_zipIdx 341 (ListForall2.append_zipIdx 329 (.cons decompress_blk317_lift (.cons decompress_blk318_lift (.cons decompress_blk319_lift (.cons decompress_blk320_lift (.cons decompress_blk321_lift (.cons decompress_blk322_lift (.cons decompress_blk323_lift (.cons decompress_blk324_lift (.cons decompress_blk325_lift (.cons decompress_blk326_lift (.cons decompress_blk327_lift (.cons decompress_blk328_lift .nil)))))))))))) (.cons decompress_blk329_lift (.cons decompress_blk330_lift (.cons decompress_blk331_lift (.cons decompress_blk332_lift (.cons decompress_blk333_lift (.cons decompress_blk334_lift (.cons decompress_blk335_lift (.cons decompress_blk336_lift (.cons decompress_blk337_lift (.cons decompress_blk338_lift (.cons decompress_blk339_lift (.cons decompress_blk340_lift .nil))))))))))))) (ListForall2.append_zipIdx 353 (.cons decompress_blk341_lift (.cons decompress_blk342_lift (.cons decompress_blk343_lift (.cons decompress_blk344_lift (.cons decompress_blk345_lift (.cons decompress_blk346_lift (.cons decompress_blk347_lift (.cons decompress_blk348_lift (.cons decompress_blk349_lift (.cons decompress_blk350_lift (.cons decompress_blk351_lift (.cons decompress_blk352_lift .nil)))))))))))) (.cons decompress_blk353_lift (.cons decompress_blk354_lift (.cons decompress_blk355_lift (.cons decompress_blk356_lift (.cons decompress_blk357_lift (.cons decompress_blk358_lift (.cons decompress_blk359_lift (.cons decompress_blk360_lift (.cons decompress_blk361_lift (.cons decompress_blk362_lift (.cons decompress_blk363_lift (.cons decompress_blk364_lift (.cons decompress_blk365_lift .nil))))))))))))))))

end Bzip2ProofLib.Decomp.BZ2_decompress
