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
# Compact VDec Decompilation for `bug15ChainClone`

Kernel-checked `checkFnDecompiled` certificate via `SynSkipKey.MutantVDecCompact`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace BugInjection.Proofs.Computational.SynSkipKey.Bug15ChainCloneDecomp

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift CryptoVerification.BugInjection.MutantAtoms
open BugInjection.Proofs.Computational.Tier1a.VDecCompact
open BugInjection.Proofs.Computational.SynSkipKey.MutantVDecCompact

def savedSlots_0 : List (Loc × SymVal) :=
  savedCalleeSlots 0 [.x29, .x30, .x28, .x27, .x26, .x25, .x24, .x23, .x22, .x21, .x20, .x19]
def symLocs_0 : List (Loc × SymVal) :=
  ([(.gpr 28#5, .savedCallee .x28)] ++ savedSlots_0)

def bug15ChainCloneHints : FnHints :=
  { layout := {
      frameSize := 240, maxCalleeStack := 0,
      regions := [
        .pad 0 4, .alloca 0 4 140, .slot 0 144 8, .slot 1 152 8, .slot 2 160 8,
        .slot 3 168 8, .slot 4 176 8, .slot 5 184 8, .slot 6 192 8, .slot 7 200 8,
        .slot 8 208 8, .slot 9 216 8, .slot 10 224 8, .slot 11 232 8
      ] },
    blockIns := [
      mkBIn 0 allEntryCalleeGprs (g64 [0, 1]),
      mkBIn (-240) symLocs_0 (g64 [25, 20, 19]),
      mkBIn (-240) symLocs_0 (g64 [22, 20, 0, 25, 19]),
      mkBIn (-240) symLocs_0 (g64 [25, 22, 21, 20, 19]),
      mkBIn (-240) symLocs_0 (g64 [24, 22, 0, 25, 21, 20, 19]),
      mkBIn (-240) savedSlots_0 (g64 [25, 23, 21, 20, 19, 22, 0]),
      mkBIn (-240) savedSlots_0
        (g64 [25, 24, 23, 21, 28, 20, 19, 22]),
      mkBIn (-240) savedSlots_0
        (g64 [27, 24, 0, 25, 23, 21, 28, 20, 19, 22]),
      mkBIn (-240) savedSlots_0
        (g64 [19, 20, 21, 22, 23, 24, 28, 26, 0]),
      mkBIn (-240) symLocs_0 (g64 [25, 20, 19, 0]),
      mkBIn (-240) symLocs_0 (g64 [25, 21, 20, 19, 22, 0]),
      mkBIn (-240) symLocs_0 (g64 [25, 23, 21, 20, 19, 22, 0]),
      mkBIn (-240) savedSlots_0
        (g64 [23, 21, 25, 28, 26, 20, 19, 22, 24]),
      mkBIn (-240) savedSlots_0 (g64 [0, 26, 23, 19, 22, 24]),
      mkBIn (-240) savedSlots_0
        (g64 [21, 27, 28, 1, 25, 19, 22, 24, 26, 0]),
      mkBIn (-240) savedSlots_0
        (g64 [28, 1, 25, 27, 21, 19, 22, 24, 26]),
      mkBIn (-240) savedSlots_0 (g64 [19, 22, 24, 26, 25, 0]),
      mkBIn (-240) savedSlots_0
        (g64 [25, 23, 21, 28, 20, 19, 22, 24, 0]),
      mkBIn (-240) savedSlots_0
        (g64 [19, 20, 21, 22, 23, 24, 28, 26, 0]),
      mkBIn (-240) savedSlots_0
        (g64 [19, 20, 21, 22, 23, 24, 28, 26, 25, 0]),
      mkBIn (-240) [] [],
      mkBIn (-240) [] [],
      mkBIn (-240) [] [],
      mkBIn (-240) [] []
    ],
    retRegs := [(.gpr 0#5, .i64)] }

def bug15ChainCloneBlocks : List MutantBlock := [
  mb 48, mb 24, mb 24, mb 24, mb 28, mb 12, mb 24, mb 24, mb 4,
  mb 12, mb 16, mb 12, mb 44, mbFall 24, mb 8, mb 80, mb 16,
  mb 16, mbFall 4, mb 64, mbUnreach, mbUnreach 12, mbUnreach 12,
  mbUnreach 12
]

abbrev bug15ChainCloneAtomRef : CodeAtom :=
  libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom

abbrev bug15ChainCloneSymSigs : List (TargetRef × Nat × Nat) := [
  (.sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false,
    2, 1), (.sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, 0, 0), (.sym "memcpy" false, 3, 1), (.atom rNvXs6_NtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5chainNtB5_10MessageKeyNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtomId 0, 2, 1)
]

def bug15ChainCloneCompact : MutantCompactFn :=
  { atom := bug15ChainCloneAtomRef
    symSigs := bug15ChainCloneSymSigs
    blocks := bug15ChainCloneBlocks
    hints := bug15ChainCloneHints }

def bug15ChainClone_ir_0 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x10#64) [],  -- %2
      .pure .add64 [1, 0],  -- %3
      .load .X64 false true 0,  -- %4
      .pure (.const64 0x0#64) [],  -- %5
      .pure .or64 [0, 4],  -- %6
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [0, 7]  -- %8
    ],
    term := .condBr (.eqZero64 4) 9 [2, 4, 0, 8] 1 [2, 4, 0] }

def bug15ChainClone_ir_1 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0x8#64) [],  -- %3
      .pure .add64 [3, 0],  -- %4
      .load .X64 false true 0,  -- %5
      .call 1 [] 0,  -- call (void)
      .pure (.const64 0x0#64) [],  -- %6
      .pure .or64 [0, 5],  -- %7
      .pure (.const32 0x1#32) [],  -- %8
      .pure .zext32to64 [0],  -- %9
      .call 0 [2, 0] 1  -- %10
    ],
    term := .condBr (.eqZero64 0) 20 [] 2 [5, 9, 0, 10, 8] }

def bug15ChainClone_ir_2 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %5
      .pure .or64 [0, 5],  -- %6
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [0, 6],  -- %8
      .pure (.const64 0x0#64) [],  -- %9
      .pure .or64 [0, 7],  -- %10
      .call 2 [8, 4, 2] 1,  -- %11
      .pure (.const64 0x28#64) [],  -- %12
      .pure .add64 [9, 0],  -- %13
      .load .X64 false true 0  -- %14
    ],
    term := .condBr (.eqZero64 0) 10 [11, 4, 13, 10, 0, 3] 3 [11, 0, 4, 13, 10] }

def bug15ChainClone_ir_3 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x20#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .load .X64 false true 0,  -- %7
      .call 1 [] 0,  -- call (void)
      .pure (.const64 0x0#64) [],  -- %8
      .pure .or64 [0, 7],  -- %9
      .pure (.const32 0x1#32) [],  -- %10
      .pure .zext32to64 [0],  -- %11
      .call 0 [2, 0] 1  -- %12
    ],
    term := .condBr (.eqZero64 0) 21 [] 4 [5, 11, 0, 12, 10, 9, 8] }

def bug15ChainClone_ir_4 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [0, 7],  -- %8
      .pure (.const64 0x0#64) [],  -- %9
      .pure .or64 [0, 8],  -- %10
      .pure (.const64 0x0#64) [],  -- %11
      .pure .or64 [0, 9],  -- %12
      .call 2 [10, 4, 2] 1,  -- %13
      .pure (.const64 0x48#64) [],  -- %14
      .pure .add64 [11, 0],  -- %15
      .load .X64 false true 0,  -- %16
      .pure (.const64 0x1#64) [],  -- %17
      .pure .add64 [1, 0],  -- %18
      .pure .addFlags64 [2, 1]  -- %19
    ],
    term := .condBr (.flags .EQ 0) 11 [16, 7, 15, 14, 13, 18, 6] 5 [16, 7, 15, 14, 13, 18, 6] }

def bug15ChainClone_ir_5 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x58#64) [],  -- %7
      .pure .add64 [7, 0],  -- %8
      .load .X64 false true 0,  -- %9
      .pure (.const64 0x60#64) [],  -- %10
      .pure .add64 [10, 0],  -- %11
      .load .W32 false false 0,  -- %12
      .pure .zext32to64 [0],  -- %13
      .pure .zext32to64 [1]  -- %14
    ],
    term := .condBr (.eqZero64 5) 17 [14, 13, 12, 1, 11, 10, 9, 5, 8] 6 [14, 5, 13, 12, 0, 11, 10, 9] }

def bug15ChainClone_ir_6 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x50#64) [],  -- %8
      .pure .add64 [8, 0],  -- %9
      .load .X64 false true 0,  -- %10
      .call 1 [] 0,  -- call (void)
      .pure (.const64 0x0#64) [],  -- %11
      .pure .or64 [0, 10],  -- %12
      .pure (.const32 0x1#32) [],  -- %13
      .pure .zext32to64 [0],  -- %14
      .call 0 [2, 0] 1  -- %15
    ],
    term := .condBr (.eqZero64 0) 23 [] 7 [5, 14, 0, 15, 13, 12, 11, 10, 9, 8] }

def bug15ChainClone_ir_7 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %10
      .pure .or64 [0, 10],  -- %11
      .pure (.const64 0x0#64) [],  -- %12
      .pure .or64 [0, 11],  -- %13
      .pure (.allocaAddr 0 28) [],  -- %14
      .store .X64 0 12,  -- effect
      .call 2 [12, 3, 1] 1,  -- %15
      .pure (.const64 0x40#64) [],  -- %16
      .pure .add64 [13, 0],  -- %17
      .load .X64 false true 0  -- %18
    ],
    term := .condBr (.neZero64 0) 12 [14, 13, 15, 12, 0, 11, 10, 9, 17] 8 [10, 11, 13, 9, 14, 17, 12, 0, 3] }

def bug15ChainClone_ir_8 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .jump 18 [8, 7, 6, 5, 4, 3, 2, 1, 0] }

def bug15ChainClone_ir_9 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x1#32) [],  -- %4
      .pure (.const64 0x28#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .load .X64 false true 0,  -- %7
      .pure .zext32to64 [3],  -- %8
      .pure .zext32to64 [4]  -- %9
    ],
    term := .condBr (.neZero64 2) 3 [9, 2, 1, 8, 7] 10 [9, 0, 8, 7, 2, 6] }

def bug15ChainClone_ir_10 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x1#32) [],  -- %6
      .pure (.const64 0x48#64) [],  -- %7
      .pure .add64 [7, 0],  -- %8
      .load .X64 false true 0,  -- %9
      .pure (.const64 0x1#64) [],  -- %10
      .pure .add64 [1, 0],  -- %11
      .pure .addFlags64 [2, 1],  -- %12
      .pure .zext32to64 [6],  -- %13
      .pure .zext32to64 [7]  -- %14
    ],
    term := .condBr (.flags .NE 2) 5 [14, 1, 13, 12, 11, 10, 9] 11 [14, 0, 13, 12, 11, 10, 9] }

def bug15ChainClone_ir_11 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0xffffffffffffffff#64) [],  -- %7
      .pure (.const64 0x40#64) [],  -- %8
      .pure .add64 [8, 0],  -- %9
      .load .X64 false true 0,  -- %10
      .undef64,  -- %11
      .undef64  -- %12
    ],
    term := .condBr (.eqZero64 2) 18 [8, 9, 10, 7, 11, 5, 1, 2, 6] 12 [11, 10, 12, 0, 2, 9, 8, 7, 5] }

def bug15ChainClone_ir_12 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 4) [],  -- %9
      .storePair64 0 9 8,  -- effect
      .pure (.const32 0x68#32) [],  -- %10
      .pure (.const64 0x38#64) [],  -- %11
      .pure .add64 [9, 0],  -- %12
      .load .X64 false true 0,  -- %13
      .pure (.allocaAddr 0 0) [],  -- %14
      .pure .trunc64to32 [11],  -- %15
      .store .W32 1 0,  -- effect
      .pure .zext32to64 [5],  -- %16
      .pure .mul64 [12, 0],  -- %17
      .pure (.allocaAddr 0 20) [],  -- %18
      .store .X64 0 13,  -- effect
      .call 1 [] 0,  -- call (void)
      .pure (.const64 0x0#64) [],  -- %19
      .pure .or64 [0, 2],  -- %20
      .pure (.const32 0x8#32) [],  -- %21
      .pure .zext32to64 [0],  -- %22
      .call 0 [2, 0] 1  -- %23
    ],
    term := .condBr (.eqZero64 0) 22 [] 13 [0, 19, 10, 17, 16, 15] }

def bug15ChainClone_ir_13 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x68#32) [],  -- %6
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [0, 7],  -- %8
      .pure (.const64 0x0#64) [],  -- %9
      .pure (.const64 0x0#64) [],  -- %10
      .pure .or64 [1, 0],  -- %11
      .pure .zext32to64 [5],  -- %12
      .pure .mul64 [11, 0],  -- %13
      .pure (.const64 0x0#64) [],  -- %14
      .pure .or64 [0, 13],  -- %15
      .pure (.const64 0x0#64) [],  -- %16
      .pure .or64 [0, 14]  -- %17
    ],
    term := .jump 14 [4, 6, 2, 0, 9, 14, 13, 12, 16, 17] }

def bug15ChainClone_ir_14 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .sub64 [9, 8],  -- %10
      .pure .subFlags64 [10, 9]  -- %11
    ],
    term := .condBr (.flags .EQ 0) 16 [6, 5, 4, 3, 7, 2] 15 [9, 8, 7, 10, 11, 6, 5, 4, 3] }

def bug15ChainClone_ir_15 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x1#64) [],  -- %9
      .pure .sub64 [9, 0],  -- %10
      .pure (.const64 0x68#64) [],  -- %11
      .pure .add64 [10, 0],  -- %12
      .pure .add64 [10, 9],  -- %13
      .pure (.allocaAddr 0 36) [],  -- %14
      .call 3 [0, 13] 1,  -- %15
      .pure (.allocaAddr 0 84) [],  -- %16
      .loadQ 0,  -- %17
      .pure (.allocaAddr 0 100) [],  -- %18
      .loadQ 0,  -- %19
      .pure (.const64 0x68#64) [],  -- %20
      .pure .add64 [17, 0],  -- %21
      .pure (.allocaAddr 0 116) [],  -- %22
      .loadQ 0,  -- %23
      .pure (.allocaAddr 0 68) [],  -- %24
      .loadQ 0,  -- %25
      .pure (.const64 0x0#64) [],  -- %26
      .pure .or64 [0, 14],  -- %27
      .pure (.const64 0x30#64) [],  -- %28
      .pure .add64 [15, 0],  -- %29
      .storePairQ 0 12 10,  -- effect
      .pure (.allocaAddr 0 36) [],  -- %30
      .loadQ 0,  -- %31
      .pure (.allocaAddr 0 52) [],  -- %32
      .loadQ 0,  -- %33
      .pure (.allocaAddr 0 132) [],  -- %34
      .load .X64 false true 0,  -- %35
      .pure (.const64 0x50#64) [],  -- %36
      .pure .add64 [23, 0],  -- %37
      .storeQ 0 14,  -- effect
      .storePairQ 24 6 4,  -- effect
      .pure (.const64 0x60#64) [],  -- %38
      .pure .add64 [25, 0],  -- %39
      .store .X64 0 4,  -- effect
      .pure (.const64 0x20#64) [],  -- %40
      .pure .add64 [27, 0],  -- %41
      .storeQ 0 16  -- effect
    ],
    term := .condBr (.neZero64 31) 14 [37, 20, 31, 14, 39, 36, 35, 34, 33, 26] 16 [36, 35, 34, 33, 39, 26] }

def bug15ChainClone_ir_16 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 12) [],  -- %6
      .loadPair64 0,  -- %7..%8
      .pure (.allocaAddr 0 4) [],  -- %9
      .load .X64 false true 0,  -- %10
      .pure (.allocaAddr 0 0) [],  -- %11
      .load .W32 false false 0,  -- %12
      .pure .zext32to64 [0]  -- %13
    ],
    term := .jump 19 [13, 5, 6, 12, 3, 11, 0, 10, 9, 8] }

def bug15ChainClone_ir_17 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x1#32) [],  -- %9
      .pure (.allocaAddr 0 28) [],  -- %10
      .pure .zext32to64 [1],  -- %11
      .store .X64 1 0,  -- effect
      .pure (.const64 0x40#64) [],  -- %12
      .pure .add64 [12, 0],  -- %13
      .load .X64 false true 0  -- %14
    ],
    term := .condBr (.neZero64 0) 12 [13, 12, 14, 11, 0, 10, 9, 8, 7] 18 [9, 10, 12, 8, 13, 7, 11, 0, 6] }

def bug15ChainClone_ir_18 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x8#32) [],  -- %9
      .pure .zext32to64 [0]  -- %10
    ],
    term := .jump 19 [10, 9, 8, 7, 6, 5, 4, 3, 0, 2] }

def bug15ChainClone_ir_19 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 28) [],  -- %10
      .load .X64 false true 0,  -- %11
      .storePair64 11 10 9,  -- effect
      .pure (.const64 0x10#64) [],  -- %12
      .pure .add64 [12, 0],  -- %13
      .storePair64 0 12 10,  -- effect
      .pure (.const64 0x20#64) [],  -- %14
      .pure .add64 [14, 0],  -- %15
      .storePair64 0 11 12,  -- effect
      .pure (.const64 0x50#64) [],  -- %16
      .pure .add64 [16, 0],  -- %17
      .storePair64 0 6 12,  -- effect
      .pure (.const64 0x60#64) [],  -- %18
      .pure .add64 [18, 0],  -- %19
      .pure .trunc64to32 [13],  -- %20
      .store .W32 1 0,  -- effect
      .pure (.const64 0x30#64) [],  -- %21
      .pure .add64 [21, 0],  -- %22
      .storePair64 0 15 14,  -- effect
      .pure (.const64 0x40#64) [],  -- %23
      .pure .add64 [23, 0],  -- %24
      .storePair64 0 17 19  -- effect
    ],
    term := .ret [15] }

def bug15ChainCloneIrOverrides : List (Nat × BasicBlock) := [
  (0, bug15ChainClone_ir_0), (1, bug15ChainClone_ir_1),
  (2, bug15ChainClone_ir_2), (3, bug15ChainClone_ir_3),
  (4, bug15ChainClone_ir_4), (5, bug15ChainClone_ir_5),
  (6, bug15ChainClone_ir_6), (7, bug15ChainClone_ir_7),
  (8, bug15ChainClone_ir_8), (9, bug15ChainClone_ir_9),
  (10, bug15ChainClone_ir_10), (11, bug15ChainClone_ir_11),
  (12, bug15ChainClone_ir_12), (13, bug15ChainClone_ir_13),
  (14, bug15ChainClone_ir_14), (15, bug15ChainClone_ir_15),
  (16, bug15ChainClone_ir_16), (17, bug15ChainClone_ir_17),
  (18, bug15ChainClone_ir_18), (19, bug15ChainClone_ir_19)
]

def bug15ChainCloneMachCFG : FnMachCFG :=
  { entry := 0
    symSigs := bug15ChainCloneSymSigs
    blocks := bug15ChainCloneCompact.machBlocks }

def bug15ChainCloneIR : IRFn :=
  { name := "", entry := 0
    params := [.i64, .i64]
    retTys := [.i64], allocas := [140]
    blocks := bug15ChainCloneCompact.irBlocks bug15ChainCloneIrOverrides }

private theorem bug15ChainClone_meta_ok :
    checkFnCertMeta bug15ChainCloneAtomRef bug15ChainCloneMachCFG bug15ChainCloneHints bug15ChainCloneIR
      bug15ChainCloneCompact.chunks bug15ChainCloneCompact.tailBytes bug15ChainCloneCompact.blockOffs = true := by
  decide +kernel

private theorem bug15ChainClone_mach_c0 :
    (((bug15ChainCloneCompact.blockOffs.zip bug15ChainCloneCompact.blocks).drop 0).take 16).all
      bug15ChainCloneCompact.checkMachEntry = true := by
  decide +kernel
private theorem bug15ChainClone_lift_c0 :
    ((((bug15ChainCloneCompact.blockOffs.zip bug15ChainCloneCompact.blocks).zipIdx 0).drop 0).take 16).all
      (bug15ChainCloneCompact.checkLiftEntryDirect bug15ChainCloneCompact.blockOffs bug15ChainCloneIrOverrides) = true := by
  decide +kernel
private theorem bug15ChainClone_mach_c1 :
    (((bug15ChainCloneCompact.blockOffs.zip bug15ChainCloneCompact.blocks).drop 16).take 16).all
      bug15ChainCloneCompact.checkMachEntry = true := by
  decide +kernel
private theorem bug15ChainClone_lift_c1 :
    ((((bug15ChainCloneCompact.blockOffs.zip bug15ChainCloneCompact.blocks).zipIdx 0).drop 16).take 16).all
      (bug15ChainCloneCompact.checkLiftEntryDirect bug15ChainCloneCompact.blockOffs bug15ChainCloneIrOverrides) = true := by
  decide +kernel

theorem bug15ChainClone_decompiled :
    checkFnDecompiled bug15ChainCloneAtomRef
      bug15ChainCloneMachCFG bug15ChainCloneHints bug15ChainCloneIR = true := by
  refine bug15ChainCloneCompact.checkFnDecompiled_ok_direct bug15ChainCloneIR bug15ChainCloneIrOverrides rfl bug15ChainClone_meta_ok
    (by decide) ?_ ?_ (by decide +kernel)
  · refine list_all_of_chunks _ _ 16 (by decide) fun k => ?_
    match k with
    | 0 => exact bug15ChainClone_mach_c0
    | 1 => exact bug15ChainClone_mach_c1
    | _ + 2 =>
      have hlen : (bug15ChainCloneCompact.blockOffs.zip bug15ChainCloneCompact.blocks).length ≤ 32 := by decide
      rw [List.drop_eq_nil_of_le (by omega)]; rfl
  · refine list_all_of_chunks _ _ 16 (by decide) fun k => ?_
    match k with
    | 0 => exact bug15ChainClone_lift_c0
    | 1 => exact bug15ChainClone_lift_c1
    | _ + 2 =>
      have hlen : ((bug15ChainCloneCompact.blockOffs.zip bug15ChainCloneCompact.blocks).zipIdx 0).length ≤ 32 := by decide
      rw [List.drop_eq_nil_of_le (by omega)]; rfl

theorem bug15ChainClone_all64 : bug15ChainCloneHints.allBlockIn64 = true := by
  decide +kernel

end BugInjection.Proofs.Computational.SynSkipKey.Bug15ChainCloneDecomp
