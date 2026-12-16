/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Lift.FnSound
public import ProofLib.VDec.Lift.FnCert
public import GeneratedLean.BugInjectionMutantAtoms
public import BugInjection.Proofs.Computational.SynSkipKey.MutantVDecCompact

/-!
# Compact VDec Decompilation for `bug15ConsumeMk`

Kernel-checked `checkFnDecompiled` certificate via `SynSkipKey.MutantVDecCompact`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace BugInjection.Proofs.Computational.SynSkipKey.Bug15ConsumeMkDecomp

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift CryptoVerification.BugInjection.MutantAtoms
open BugInjection.Proofs.Computational.Tier1a.VDecCompact
open BugInjection.Proofs.Computational.SynSkipKey.MutantVDecCompact

def savedSlots_0 : List (Loc × SymVal) :=
  savedCalleeSlots 3 [.x29, .x30, .x28, .x27, .x26, .x25, .x24, .x23, .x22, .x21, .x20, .x19]
def symLocs_0 : List (Loc × SymVal) :=
  ([(.gpr 24#5, .entrySp (-248)),
    (.gpr 25#5, .savedCallee .x25),
    (.gpr 27#5, .savedCallee .x27),
    (.gpr 29#5, .entrySp (-96))]
    ++ savedSlots_0)

def bug15ConsumeMkHints : FnHints :=
  { layout := {
      frameSize := 432, maxCalleeStack := 0,
      regions := [
        .pad 0 8, .alloca 0 8 16, .slot 0 24 8, .slot 1 32 8, .slot 2 40 8,
        .alloca 1 48 288, .slot 3 336 8, .slot 4 344 8, .slot 5 352 8, .slot 6 360 8,
        .slot 7 368 8, .slot 8 376 8, .slot 9 384 8, .slot 10 392 8, .slot 11 400 8,
        .slot 12 408 8, .slot 13 416 8, .slot 14 424 8
      ] },
    blockIns := [
      mkBIn 0 allEntryCalleeGprs (g64 [8, 0, 1, 2, 3, 4, 5, 6]),
      mkBIn (-432) symLocs_0 (g64 [22, 28, 3, 21, 26]),
      mkBIn (-432) symLocs_0 (g64 [1, 20, 23, 19, 21, 26, 28]),
      mkBIn (-432) symLocs_0 (g64 [1, 23, 19, 21, 26, 28]),
      mkBIn (-432) symLocs_0 (g64 [11, 9, 10, 19, 21, 26, 28]),
      mkBIn (-432) symLocs_0 (g64 [1, 8, 21, 26, 28]),
      mkBIn (-432) [] [],
      mkBIn (-432) [] [],
      mkBIn (-432) [] [],
      mkBIn (-432) [] [],
      mkBIn (-432) symLocs_0 (g64 [21, 1, 26, 28]),
      mkBIn (-432)
        ([(.gpr 21#5, .entrySp (-248)),
        (.gpr 24#5, .entrySp (-248)),
        (.gpr 25#5, .savedCallee .x25),
        (.gpr 27#5, .savedCallee .x27),
        (.gpr 29#5, .entrySp (-96))]
        ++ savedSlots_0)
        (g64 [20, 22, 26, 28]),
      mkBIn (-432) [] [],
      mkBIn (-432) symLocs_0
        [(.gpr 21#5, .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64), (.slot 2, .i32), (.gpr 22#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64)],
      mkBIn (-432) [] [],
      mkBIn (-432) symLocs_0
        [(.gpr 20#5, .i64), (.slot 0, .i64), (.slot 1, .i64), (.slot 2, .i32), (.gpr 22#5, .i64), (.gpr 26#5, .i64), (.gpr 21#5, .i64), (.gpr 28#5, .i64)],
      mkBIn (-432) [] [],
      mkBIn (-432) symLocs_0
        [(.slot 0, .i64), (.slot 1, .i64), (.slot 2, .i32), (.gpr 10#5, .i64), (.gpr 23#5, .i64), (.gpr 22#5, .i64), (.gpr 26#5, .i64), (.gpr 20#5, .i64), (.gpr 21#5, .i64), (.gpr 28#5, .i64)],
      mkBIn (-432) symLocs_0
        (g64 [22, 8, 9, 23, 10, 13, 26, 14, 20, 21, 28]),
      mkBIn (-432) savedSlots_0 (g64 [22, 20, 21, 28]),
      mkBIn (-432) savedSlots_0 [],
      mkBIn (-432) [] [],
      mkBIn (-432) [] []
    ],
    retRegs := [] }

def bug15ConsumeMkBlocks : List MutantBlock := [
  mb 72, mb 32, mb 8, mb 16, mbFall 16, mb 12, mbUnreach,
  mbUnreach 12, mbUnreach 16, mbUnreach 184, mbGap 1192 24,
  mb 44, mbUnreach, mbGap 12 24, mbUnreach, mbGap 12 16,
  mbUnreach, mbGap 20 36, mbFall 72, mbFall 12, mb 32,
  mbUnreach, mbUnreach 548
]

abbrev bug15ConsumeMkAtomRef : CodeAtom :=
  rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtom

abbrev bug15ConsumeMkSymSigs : List (TargetRef × Nat × Nat) := [
  (.atom rNvXs6_NtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5chainNtB5_10MessageKeyNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtomId 0,
  2, 0), (.atom rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtomId 0,
  3, 2), (.sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, 0, 0),
  (.sym "_RNvXNtCsaH01afIOROt_18libsignal_protocol11sender_keysNtB2_19InvalidSessionErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmt" false,
  0, 0), (.sym "_RNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmt" false,
  0, 0), (.atom libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst16_off150AtomId 0,
  0, 0), (.atom lanon_c518ed943afc4d1f65a73b0e5cb56628_178AtomId 0, 0, 0),
  (.atom str1_1_off5d4AtomId 0,
    0, 0), (.atom libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst16_off160AtomId 0,
  0, 0), (.atom libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst8_off30AtomId 0,
  0, 0), (.atom str1_1_off4dAtomId 0, 0, 0), (.sym "_RNvXsi_NtNtNtCs2kXltWtc1W_4core3fmt3num3impjNtB9_7Display3fmt" false,
  0, 0), (.atom str1_1_off778AtomId 0, 0, 0), (.atom cst16_off180AtomId 0,
  0, 0), (.atom libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst8_off28AtomId 0,
  0, 0), (.atom lanon_c518ed943afc4d1f65a73b0e5cb56628_291AtomId 0, 0, 0),
  (.atom cst16_off190AtomId 0,
    0, 0), (.atom str1_1_off742AtomId 0, 0, 0),
  (.atom libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst8_off20AtomId 0,
  0, 0), (.atom libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst16_off170AtomId 0,
  0, 0), (.atom lanon_c518ed943afc4d1f65a73b0e5cb56628_376AtomId 0, 0, 0),
  (.atom lanon_c518ed943afc4d1f65a73b0e5cb56628_375AtomId 0,
    0, 0), (.atom lanon_c518ed943afc4d1f65a73b0e5cb56628_374AtomId 0,
  0, 0)
]

def bug15ConsumeMkCompact : MutantCompactFn :=
  { atom := bug15ConsumeMkAtomRef
    symSigs := bug15ConsumeMkSymSigs
    blocks := bug15ConsumeMkBlocks
    hints := bug15ConsumeMkHints }

def bug15ConsumeMk_ir_0 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x20#64) [],  -- %8
      .pure .add64 [5, 0],  -- %9
      .load .W32 false false 0,  -- %10
      .pure (.const64 0x0#64) [],  -- %11
      .pure .or64 [0, 9],  -- %12
      .pure (.const64 0x0#64) [],  -- %13
      .pure .or64 [0, 12],  -- %14
      .pure (.const64 0x0#64) [],  -- %15
      .pure .or64 [0, 15],  -- %16
      .pure (.allocaAddr 1 28) [],  -- %17
      .pure .trunc64to32 [13],  -- %18
      .store .W32 1 0,  -- effect
      .pure .trunc64to32 [14],  -- %19
      .pure .sub32 [0, 9],  -- %20
      .pure .subFlags32 [1, 10],  -- %21
      .pure (.allocaAddr 1 32) [],  -- %22
      .storePair64 0 16 15,  -- effect
      .pure (.allocaAddr 1 52) [],  -- %23
      .store .W32 0 13,  -- effect
      .pure .zext32to64 [13]  -- %24
    ],
    term := .condBr (.flags .CS 3) 9 [] 1 [10, 12, 20, 8, 0] }

def bug15ConsumeMk_ir_1 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x8#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .loadPair64 0,  -- %7..%8
      .pure (.const64 0x0#64) [],  -- %9
      .pure .or64 [0, 8],  -- %10
      .pure (.const32 0x0#32) [],  -- %11
      .pure .trunc64to32 [9],  -- %12
      .pure .or32 [1, 0],  -- %13
      .pure (.const64 0x0#64) [],  -- %14
      .pure .or64 [0, 7],  -- %15
      .pure (.const64 0x0#64) [],  -- %16
      .pure .or64 [0, 8],  -- %17
      .call 1 [2, 0, 7] 2,  -- %18..%19
      .pure (.const64 0x1#64) [],  -- %20
      .pure .sub64 [2, 0],  -- %21
      .pure .subFlags64 [3, 1],  -- %22
      .pure .zext32to64 [9]  -- %23
    ],
    term := .condBr (.flags .NE 1) 7 [] 2 [4, 15, 16, 0, 20, 19, 22] }

def bug15ConsumeMk_ir_2 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .sub64 [6, 5],  -- %7
      .pure .subFlags64 [7, 6]  -- %8
    ],
    term := .condBr (.flags .CS 0) 22 [] 3 [8, 6, 5, 4, 3, 2] }

def bug15ConsumeMk_ir_3 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x68#32) [],  -- %6
      .pure .zext32to64 [0],  -- %7
      .pure .madd64 [7, 0, 6],  -- %8
      .pure (.const64 0x40#64) [],  -- %9
      .pure .add64 [1, 0],  -- %10
      .load .X64 false true 0,  -- %11
      .pure .zext32to64 [5]  -- %12
    ],
    term := .condBr (.eqZero64 1) 7 [] 4 [1, 0, 4, 10, 9, 8, 7] }

def bug15ConsumeMk_ir_4 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .mul64 [6, 5],  -- %7
      .pure (.const64 0x38#64) [],  -- %8
      .pure .add64 [6, 0],  -- %9
      .load .X64 false true 0,  -- %10
      .pure (.const32 0x0#32) [],  -- %11
      .pure .trunc64to32 [8],  -- %12
      .pure .or32 [1, 0],  -- %13
      .pure .zext32to64 [0]  -- %14
    ],
    term := .jump 5 [4, 0, 10, 9, 8] }

def bug15ConsumeMk_ir_5 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x60#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .load .W32 false false 0,  -- %7
      .pure .trunc64to32 [6],  -- %8
      .pure .sub32 [1, 0],  -- %9
      .pure .subFlags32 [2, 1]  -- %10
    ],
    term := .condBr (.flags .EQ 0) 10 [8, 10, 7, 6] 6 [] }

def bug15ConsumeMk_ir_10 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %4
      .pure .or64 [0, 4],  -- %5
      .pure (.allocaAddr 1 136) [],  -- %6
      .call 0 [0, 5] 0,  -- call (void)
      .pure (.allocaAddr 1 136) [],  -- %7
      .pure (.const64 0x58#64) [],  -- %8
      .pure .add64 [1, 0],  -- %9
      .load .X64 false true 0  -- %10
    ],
    term := .condBr (.eqZero64 0) 21 [] 11 [0, 5, 8, 7] }

def bug15ConsumeMk_ir_11 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 1 136) [],  -- %4
      .pure (.const64 0x48#64) [],  -- %5
      .pure .add64 [1, 0],  -- %6
      .load .H16 false false 0,  -- %7
      .pure (.allocaAddr 1 136) [],  -- %8
      .pure (.const64 0x4a#64) [],  -- %9
      .pure .add64 [1, 0],  -- %10
      .load .B8 false false 0,  -- %11
      .pure (.allocaAddr 1 136) [],  -- %12
      .pure (.const64 0x4b#64) [],  -- %13
      .pure .add64 [1, 0],  -- %14
      .load .X64 false true 0,  -- %15
      .pure (.allocaAddr 1 288) [],  -- %16
      .pure (.const64 0xffffffffffffff68#64) [],  -- %17
      .pure .add64 [1, 0],  -- %18
      .load .X64 false true 0,  -- %19
      .pure (.allocaAddr 1 136) [],  -- %20
      .pure (.const64 0x53#64) [],  -- %21
      .pure .add64 [1, 0],  -- %22
      .load .X64 false true 0,  -- %23
      .pure (.allocaAddr 1 64) [],  -- %24
      .store .H16 0 17,  -- effect
      .pure (.allocaAddr 1 288) [],  -- %25
      .pure (.const64 0xffffffffffffffc8#64) [],  -- %26
      .pure .add64 [1, 0],  -- %27
      .load .W32 false false 0,  -- %28
      .pure (.allocaAddr 1 66) [],  -- %29
      .store .B8 0 18,  -- effect
      .pure (.allocaAddr 1 67) [],  -- %30
      .store .X64 0 15  -- effect
    ],
    term := .condBr (.eqZero64 11) 13 [15, 7, 30, 2, 29, 28, 27] 12 [] }

def bug15ConsumeMk_ir_13 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i32, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 1 136) [],  -- %7
      .pure (.const64 0x18#64) [],  -- %8
      .pure .add64 [1, 0],  -- %9
      .load .X64 false true 0,  -- %10
      .pure (.lsr64Imm 40) [10],  -- %11
      .pure (.lsr64Imm 40) [10],  -- %12
      .pure (.allocaAddr 1 0) [],  -- %13
      .store .X64 0 12  -- effect
    ],
    term := .condBr (.eqZero64 3) 15 [11, 1, 2, 10, 9, 8, 13, 7] 14 [] }

def bug15ConsumeMk_ir_15 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i32, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 1 136) [],  -- %8
      .pure (.const64 0x30#64) [],  -- %9
      .pure .add64 [1, 0],  -- %10
      .load .X64 false true 0,  -- %11
      .pure (.lsr64Imm 24) [11],  -- %12
      .pure (.const32 0x1#32) [],  -- %13
      .pure .zext32to64 [0]  -- %14
    ],
    term := .condBr (.eqZero64 3) 17 [13, 12, 11, 2, 0, 10, 9, 14, 8, 7] 16 [] }

def bug15ConsumeMk_ir_17 : BasicBlock :=
  { params := [.i64, .i64, .i32, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 1 64) [],  -- %10
      .load .X64 false true 0,  -- %11
      .pure (.allocaAddr 0 8) [],  -- %12
      .load .X64 false true 0,  -- %13
      .pure (.shl64Imm 24) [10],  -- %14
      .pure .or64 [14, 0],  -- %15
      .pure (.allocaAddr 1 0) [],  -- %16
      .load .X64 false true 0,  -- %17
      .pure (.shl64Imm 24) [0],  -- %18
      .pure .or64 [17, 0],  -- %19
      .pure .trunc64to32 [15],  -- %20
      .pure (.const32 0x2#32) [],  -- %21
      .pure .sub32 [1, 0],  -- %22
      .pure .subFlags32 [2, 1],  -- %23
      .pure .zext32to64 [21]  -- %24
    ],
    term := .condBr (.flags .EQ 1) 8 [] 18 [19, 13, 5, 20, 9, 0, 18, 11, 17, 16, 15] }

def bug15ConsumeMk_ir_18 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 1 288) [],  -- %11
      .pure (.const64 0xffffffffffffffe8#64) [],  -- %12
      .pure .add64 [1, 0],  -- %13
      .load .H16 false false 0,  -- %14
      .pure (.allocaAddr 1 288) [],  -- %15
      .pure (.const64 0xffffffffffffffea#64) [],  -- %16
      .pure .add64 [1, 0],  -- %17
      .load .B8 false false 0,  -- %18
      .pure (.const64 0x8#64) [],  -- %19
      .pure .add64 [19, 0],  -- %20
      .storePair64 0 19 18,  -- effect
      .pure (.allocaAddr 1 288) [],  -- %21
      .pure (.const64 0xffffffffffffffe0#64) [],  -- %22
      .pure .add64 [1, 0],  -- %23
      .load .B8 false false 0,  -- %24
      .pure (.allocaAddr 1 136) [],  -- %25
      .pure (.const64 0x70#64) [],  -- %26
      .pure .add64 [1, 0],  -- %27
      .load .X64 false true 0,  -- %28
      .pure .trunc64to32 [25],  -- %29
      .pure .zext32to64 [0],  -- %30
      .undef64,  -- %31
      .pure .trunc64to32 [0],  -- %32
      .pure .zext32to64 [0],  -- %33
      .pure (.shl64Imm 32) [0],  -- %34
      .pure .or64 [4, 0],  -- %35
      .store .X64 35 0,  -- effect
      .pure (.const64 0x28#64) [],  -- %36
      .pure .add64 [36, 0],  -- %37
      .store .H16 0 23,  -- effect
      .pure (.allocaAddr 1 288) [],  -- %38
      .pure (.const64 0xffffffffffffffd0#64) [],  -- %39
      .pure .add64 [1, 0],  -- %40
      .load .W32 false false 0,  -- %41
      .pure (.const64 0x2a#64) [],  -- %42
      .pure .add64 [42, 0],  -- %43
      .store .B8 0 25,  -- effect
      .pure (.allocaAddr 1 136) [],  -- %44
      .pure (.const64 0x6b#64) [],  -- %45
      .pure .add64 [1, 0],  -- %46
      .load .W32 false false 0,  -- %47
      .pure (.const64 0x44#64) [],  -- %48
      .pure .add64 [48, 0],  -- %49
      .store .W32 0 8,  -- effect
      .pure (.const64 0x47#64) [],  -- %50
      .pure .add64 [50, 0],  -- %51
      .store .W32 0 4,  -- effect
      .pure (.const64 0x18#64) [],  -- %52
      .pure .add64 [52, 0],  -- %53
      .store .X64 0 49,  -- effect
      .pure .trunc64to32 [48],  -- %54
      .pure .zext32to64 [0],  -- %55
      .undef64,  -- %56
      .pure .trunc64to32 [0],  -- %57
      .pure .zext32to64 [0],  -- %58
      .pure (.shl64Imm 32) [0],  -- %59
      .pure .or64 [4, 0],  -- %60
      .pure (.const64 0x20#64) [],  -- %61
      .pure .add64 [61, 0],  -- %62
      .store .X64 0 2,  -- effect
      .pure (.const64 0x2b#64) [],  -- %63
      .pure .add64 [63, 0],  -- %64
      .store .X64 0 58,  -- effect
      .pure (.const64 0x33#64) [],  -- %65
      .pure .add64 [65, 0],  -- %66
      .store .X64 0 59,  -- effect
      .pure (.const64 0x43#64) [],  -- %67
      .pure .add64 [67, 0],  -- %68
      .store .B8 0 44,  -- effect
      .pure (.const64 0x3b#64) [],  -- %69
      .pure .add64 [69, 0],  -- %70
      .store .X64 0 42  -- effect
    ],
    term := .jump 19 [70, 62, 61, 60] }

def bug15ConsumeMk_ir_19 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x4b#64) [],  -- %4
      .pure .add64 [4, 0],  -- %5
      .store .X64 0 4,  -- effect
      .pure (.const64 0x53#64) [],  -- %6
      .pure .add64 [6, 0],  -- %7
      .pure .trunc64to32 [5],  -- %8
      .store .B8 1 0,  -- effect
      .pure (.const64 0x54#64) [],  -- %9
      .pure .add64 [9, 0],  -- %10
      .pure .trunc64to32 [7],  -- %11
      .store .W32 1 0  -- effect
    ],
    term := .jump 20 [] }

def bug15ConsumeMk_ir_20 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .ret [] }

def bug15ConsumeMkIrOverrides : List (Nat × BasicBlock) := [
  (0, bug15ConsumeMk_ir_0), (1, bug15ConsumeMk_ir_1),
  (2, bug15ConsumeMk_ir_2), (3, bug15ConsumeMk_ir_3),
  (4, bug15ConsumeMk_ir_4), (5, bug15ConsumeMk_ir_5),
  (10, bug15ConsumeMk_ir_10), (11, bug15ConsumeMk_ir_11),
  (13, bug15ConsumeMk_ir_13), (15, bug15ConsumeMk_ir_15),
  (17, bug15ConsumeMk_ir_17), (18, bug15ConsumeMk_ir_18),
  (19, bug15ConsumeMk_ir_19), (20, bug15ConsumeMk_ir_20)
]

def bug15ConsumeMkMachCFG : FnMachCFG :=
  { entry := 0
    symSigs := bug15ConsumeMkSymSigs
    blocks := bug15ConsumeMkCompact.machBlocks }

def bug15ConsumeMkIR : IRFn :=
  { name := "", entry := 0
    params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64]
    retTys := [], allocas := [16, 288]
    blocks := bug15ConsumeMkCompact.irBlocks bug15ConsumeMkIrOverrides }

private theorem bug15ConsumeMk_meta_ok :
    checkFnCertMeta bug15ConsumeMkAtomRef bug15ConsumeMkMachCFG bug15ConsumeMkHints bug15ConsumeMkIR
      bug15ConsumeMkCompact.chunks bug15ConsumeMkCompact.tailBytes bug15ConsumeMkCompact.blockOffs = true := by
  decide +kernel

private theorem bug15ConsumeMk_mach_c0 :
    (((bug15ConsumeMkCompact.blockOffs.zip bug15ConsumeMkCompact.blocks).drop 0).take 16).all
      bug15ConsumeMkCompact.checkMachEntry = true := by
  decide +kernel
private theorem bug15ConsumeMk_lift_c0 :
    ((((bug15ConsumeMkCompact.blockOffs.zip bug15ConsumeMkCompact.blocks).zipIdx 0).drop 0).take 16).all
      (bug15ConsumeMkCompact.checkLiftEntryDirect bug15ConsumeMkCompact.blockOffs bug15ConsumeMkIrOverrides) = true := by
  decide +kernel
private theorem bug15ConsumeMk_mach_c1 :
    (((bug15ConsumeMkCompact.blockOffs.zip bug15ConsumeMkCompact.blocks).drop 16).take 16).all
      bug15ConsumeMkCompact.checkMachEntry = true := by
  decide +kernel
private theorem bug15ConsumeMk_lift_c1 :
    ((((bug15ConsumeMkCompact.blockOffs.zip bug15ConsumeMkCompact.blocks).zipIdx 0).drop 16).take 16).all
      (bug15ConsumeMkCompact.checkLiftEntryDirect bug15ConsumeMkCompact.blockOffs bug15ConsumeMkIrOverrides) = true := by
  decide +kernel

theorem bug15ConsumeMk_decompiled :
    checkFnDecompiled bug15ConsumeMkAtomRef
      bug15ConsumeMkMachCFG bug15ConsumeMkHints bug15ConsumeMkIR = true := by
  refine bug15ConsumeMkCompact.checkFnDecompiled_ok_direct bug15ConsumeMkIR bug15ConsumeMkIrOverrides rfl bug15ConsumeMk_meta_ok
    (by decide) ?_ ?_ (by decide +kernel)
  · refine list_all_of_chunks _ _ 16 (by decide) fun k => ?_
    match k with
    | 0 => exact bug15ConsumeMk_mach_c0
    | 1 => exact bug15ConsumeMk_mach_c1
    | _ + 2 =>
      have hlen : (bug15ConsumeMkCompact.blockOffs.zip bug15ConsumeMkCompact.blocks).length ≤ 32 := by decide
      rw [List.drop_eq_nil_of_le (by omega)]; rfl
  · refine list_all_of_chunks _ _ 16 (by decide) fun k => ?_
    match k with
    | 0 => exact bug15ConsumeMk_lift_c0
    | 1 => exact bug15ConsumeMk_lift_c1
    | _ + 2 =>
      have hlen : ((bug15ConsumeMkCompact.blockOffs.zip bug15ConsumeMkCompact.blocks).zipIdx 0).length ≤ 32 := by decide
      rw [List.drop_eq_nil_of_le (by omega)]; rfl

theorem bug15ConsumeMk_all64 : bug15ConsumeMkHints.allBlockIn64 = true := by
  decide +kernel

end BugInjection.Proofs.Computational.SynSkipKey.Bug15ConsumeMkDecomp
