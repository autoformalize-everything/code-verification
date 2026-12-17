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
# Compact VDec Decompilation for `bug10PqxdhAccept`

Kernel-checked `checkFnDecompiled` certificate via `SynSkipKey.MutantVDecCompact`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace BugInjection.Proofs.Computational.SynPqxdh.Bug10AcceptDecomp

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift CryptoVerification.BugInjection.MutantAtoms
open BugInjection.Proofs.Computational.Tier1a.VDecCompact
open BugInjection.Proofs.Computational.SynSkipKey.MutantVDecCompact

def savedSlots_0 : List (Loc × SymVal) :=
  savedCalleeSlots 0 [.x29, .x30, .x28, .x24, .x23, .x22, .x21, .x20, .x19]
def symLocs_0 : List (Loc × SymVal) :=
  ([(.gpr 25#5, .savedCallee .x25),
    (.gpr 26#5, .savedCallee .x26),
    (.gpr 27#5, .savedCallee .x27)]
    ++ savedSlots_0)
def symLocs_1 : List (Loc × SymVal) :=
  ([(.gpr 25#5, .savedCallee .x25),
    (.gpr 26#5, .savedCallee .x26),
    (.gpr 27#5, .savedCallee .x27),
    (.gpr 29#5, .entrySp (-80))]
    ++ savedSlots_0)

def bug10PqxdhAcceptHints : FnHints :=
  { layout := {
      frameSize := 4944, maxCalleeStack := 0,
      regions := [
        .pad 0 8, .alloca 0 8 4856, .slot 0 4864 8, .slot 1 4872 8, .slot 2 4880 8,
        .pad 4888 8, .slot 3 4896 8, .slot 4 4904 8, .slot 5 4912 8, .slot 6 4920 8,
        .slot 7 4928 8, .slot 8 4936 8
      ] },
    blockIns := [
      mkBIn 0 allEntryCalleeGprs (g64 [8, 0]),
      mkBIn (-4944) symLocs_1 (g64 [20, 19]),
      mkBIn (-4944) symLocs_1 (g64 [0, 20, 19]),
      mkBIn (-4944) symLocs_1 (g64 [23, 21, 24, 20, 19]),
      mkBIn (-4944) symLocs_1 (g64 [23, 21, 24, 20, 19]),
      mkBIn (-4944) symLocs_1 (g64 [21, 22, 24, 23, 20, 19]),
      mkBIn (-4944) symLocs_0 (g64 [19]),
      mkBIn (-4944) symLocs_0 (g64 [19, 20, 0]),
      mkBIn (-4944) symLocs_1 (g64 [22, 20, 19, 21]),
      mkBIn (-4944) symLocs_1 (g64 [20, 22, 19, 21]),
      mkBIn (-4944) symLocs_1 (g64 [22, 23, 21, 24, 20, 19]),
      mkBIn (-4944) symLocs_1 (g64 [23, 22, 21, 24, 20, 19]),
      mkBIn (-4944) symLocs_1 (g64 [21, 22, 24, 23, 20, 19]),
      mkBIn (-4944) symLocs_1 (g64 [22, 20, 21, 19]),
      mkBIn (-4944) symLocs_1 (g64 [20, 22, 21, 19]),
      mkBIn (-4944) symLocs_0 (g64 [24, 19, 23]),
      mkBIn (-4944) symLocs_0 (g64 [8, 24, 19]),
      mkBIn (-4944) symLocs_0 (g64 [24, 19]),
      mkBIn (-4944) symLocs_0 [],
      mkBIn (-4944) symLocs_0 (g64 [8, 19, 23]),
      mkBIn (-4944) symLocs_0 (g64 [23, 19]),
      mkBIn (-4944) symLocs_0 [],
      mkBIn (-4944) symLocs_0 (g64 [24, 19]),
      mkBIn (-4944) symLocs_0 [],
      mkBIn (-4944) symLocs_0 (g64 [19]),
      mkBIn (-4944) symLocs_0 [],
      mkBIn (-4944) symLocs_1 (g64 [22, 23, 21, 24, 20, 19]),
      mkBIn (-4944) symLocs_1 (g64 [23, 22, 20, 21, 24, 19]),
      mkBIn (-4944) symLocs_1 (g64 [21, 22, 24, 23, 20, 19]),
      mkBIn (-4944) symLocs_1 (g64 [20, 19]),
      mkBIn (-4944) symLocs_1 (g64 [22, 20, 19]),
      mkBIn (-4944) symLocs_1 (g64 [20, 19]),
      mkBIn (-4944) symLocs_0 (g64 [22, 21, 19]),
      mkBIn (-4944) symLocs_0 (g64 [8, 22, 19]),
      mkBIn (-4944) symLocs_0 (g64 [22, 19]),
      mkBIn (-4944) symLocs_1 (g64 [22, 21, 20, 19]),
      mkBIn (-4944) symLocs_1 (g64 [22, 21, 20, 19]),
      mkBIn (-4944) symLocs_1 (g64 [20, 19]),
      mkBIn (-4944) symLocs_1 (g64 [8, 10, 19, 20]),
      mkBIn (-4944) symLocs_1 (g64 [10, 20, 19, 23]),
      mkBIn (-4944) symLocs_1 (g64 [20, 9, 23, 19]),
      mkBIn (-4944) symLocs_1 (g64 [20, 23, 19]),
      mkBIn (-4944)
        ([(.gpr 0#5, .entrySp (-1744)),
        (.gpr 1#5, .entrySp (-4912)),
        (.gpr 2#5, .entrySp (-176)),
        (.gpr 21#5, .entrySp (-4912)),
        (.gpr 25#5, .savedCallee .x25),
        (.gpr 26#5, .savedCallee .x26),
        (.gpr 27#5, .savedCallee .x27)]
        ++ savedSlots_0)
        [(.vreg 2#5, .v128), (.gpr 3#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64)],
      mkBIn (-4944)
        ([(.gpr 21#5, .entrySp (-4912)),
        (.gpr 25#5, .savedCallee .x25),
        (.gpr 26#5, .savedCallee .x26),
        (.gpr 27#5, .savedCallee .x27)]
        ++ savedSlots_0)
        [(.vreg 3#5, .v128), (.vreg 2#5, .v128), (.gpr 19#5, .i64), (.vreg 1#5, .v128), (.vreg 4#5, .v128), (.vreg 5#5, .v128), (.gpr 1#5, .i64), (.gpr 20#5, .i64)],
      mkBIn (-4944) symLocs_0 (g64 [20, 1]),
      mkBIn (-4944) symLocs_0 (g64 [19, 8]),
      mkBIn (-4944) symLocs_0 (g64 [19, 8]),
      mkBIn (-4944) symLocs_0 (g64 [8, 21, 19]),
      mkBIn (-4944) symLocs_0 (g64 [21, 19]),
      mkBIn (-4944) symLocs_0 (g64 [9, 10, 19]),
      mkBIn (-4944) symLocs_0 (g64 [22, 19]),
      mkBIn (-4944) symLocs_0 (g64 [19]),
      mkBIn (-4944) symLocs_0 (g64 [21, 9, 19, 8]),
      mkBIn (-4944) symLocs_0 [],
      mkBIn (-4944) symLocs_0 (g64 [9, 19, 8]),
      mkBIn (-4944) symLocs_0 (g64 [19, 9, 8]),
      mkBIn (-4944) symLocs_0 (g64 [1]),
      mkBIn (-4944) symLocs_0 (g64 [0, 1]),
      mkBIn (-4944) symLocs_0 [],
      mkBIn (-4944) symLocs_1 (g64 [23, 24, 20, 19]),
      mkBIn (-4944) symLocs_1 (g64 [22, 23, 24, 20, 19]),
      mkBIn (-4944) symLocs_1 (g64 [22, 23, 24, 20, 19]),
      mkBIn (-4944) [] [],
      mkBIn (-4944) [] []
    ],
    retRegs := [] }

def bug10PqxdhAcceptBlocks : List MutantBlock := [
  mb 56, mb 20, mb 60, mb 8, mb 8, mb 44, mb 24, mb 60,
  mbFall 4, mb 32, mb 16, mb 4, mb 44, mbFall 4, mb 32, mb 12,
  mb 4, mb 36, mb 4, mb 8, mb 44, mb 4, mb 36, mb 4, mb 36,
  mb 4, mb 16, mb 4, mb 52, mb 4, mb 16, mb 28, mb 12, mb 4,
  mb 16, mb 20, mbFall 16, mb 12, mb 16, mb 16, mb 12,
  mbFall 204, mbFall 120, mb 68, mb 8, mb 8, mb 8, mb 8, mb 20,
  mb 12, mb 20, mbFall 20, mb 28, mb 4, mbFall 4, mb 28,
  mbFall 4, mbFall 8, mb 32, mb 32, mb 32, mb 32, mbUnreach,
  mbUnreach 12
]

abbrev bug10PqxdhAcceptAtomRef : CodeAtom :=
  rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom

abbrev bug10PqxdhAcceptSymSigs : List (TargetRef × Nat × Nat) := [
  (.sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false,
    2, 1), (.sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, 3, 0), (.sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, 0, 0), (.sym "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey12is_canonical" false, 1, 1), (.sym "_RNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreement" false, 2, 0), (.sym "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber11decapsulate" false, 2, 0), (.sym "memcpy" false, 3, 1), (.atom rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId 0, 5, 0), (.atom rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE17expand_multi_infoCsaH01afIOROt_18libsignal_protocolAtomId 0, 4, 1), (.atom rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE7extractCsaH01afIOROt_18libsignal_protocolAtomId 0, 5, 1), (.atom rNvMs_NtCshlmZ2E5RoO1_5alloc3vecINtB4_3VechE15append_elementsCsaH01afIOROt_18libsignal_protocolAtomId 0, 3, 1), (.atom lanon_c518ed943afc4d1f65a73b0e5cb56628_400AtomId 0, 0, 0), (.atom cst16_off4d0AtomId 0, 0, 0), (.atom lanon_c518ed943afc4d1f65a73b0e5cb56628_362AtomId 0, 0, 0)
]

def bug10PqxdhAcceptCompact : MutantCompactFn :=
  { atom := bug10PqxdhAcceptAtomRef
    symSigs := bug10PqxdhAcceptSymSigs
    sretSyms := [4, 5]
    blocks := bug10PqxdhAcceptBlocks
    hints := bug10PqxdhAcceptHints }

def bug10PqxdhAccept_ir_0 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.allocaAddr 0 760) [],  -- %2
      .pure (.const64 0x0#64) [],  -- %3
      .store .X64 1 0,  -- effect
      .pure (.const64 0x0#64) [],  -- %4
      .pure .or64 [0, 3],  -- %5
      .pure (.const64 0xa0#64) [],  -- %6
      .pure .add64 [5, 0],  -- %7
      .pure (.const64 0x0#64) [],  -- %8
      .pure .or64 [0, 8],  -- %9
      .call 3 [2] 1  -- %10
    ],
    term := .condBr (.bitZero64 0 0) 6 [1] 1 [5, 1] }

def bug10PqxdhAccept_ir_1 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .call 2 [] 0,  -- call (void)
      .pure (.const32 0xc0#32) [],  -- %2
      .pure (.const32 0x1#32) [],  -- %3
      .pure .zext32to64 [1],  -- %4
      .pure .zext32to64 [1],  -- %5
      .call 0 [1, 0] 1  -- %6
    ],
    term := .condBr (.eqZero64 0) 62 [] 2 [0, 6, 5] }

def bug10PqxdhAccept_ir_2 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const128 0xffffffffffffffffffffffffffffffff#128) [],  -- %3
      .pure (.const32 0xc0#32) [],  -- %4
      .pure (.const64 0x0#64) [],  -- %5
      .pure .or64 [0, 5],  -- %6
      .pure (.allocaAddr 0 0) [],  -- %7
      .pure .zext32to64 [3],  -- %8
      .storePair64 1 0 8,  -- effect
      .pure (.const32 0x20#32) [],  -- %9
      .pure (.const64 0x80#64) [],  -- %10
      .pure .add64 [9, 0],  -- %11
      .pure (.allocaAddr 0 16) [],  -- %12
      .pure .zext32to64 [3],  -- %13
      .store .X64 1 0,  -- effect
      .storePairQ 13 10 10,  -- effect
      .pure (.const64 0x60#64) [],  -- %14
      .pure .add64 [13, 0],  -- %15
      .pure (.allocaAddr 0 24) [],  -- %16
      .call 4 [0, 1, 5] 0,  -- call (void)
      .pure (.allocaAddr 0 24) [],  -- %17
      .loadPair64 0,  -- %18..%19
      .pure (.allocaAddr 0 40) [],  -- %20
      .load .X64 false true 0,  -- %21
      .pure (.const64 0x1#64) [],  -- %22
      .pure .sub64 [4, 0],  -- %23
      .pure .subFlags64 [5, 1]  -- %24
    ],
    term := .condBr (.flags .EQ 0) 15 [5, 22, 3] 3 [3, 18, 5, 23, 22] }

def bug10PqxdhAccept_ir_3 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0xa1#64) [],  -- %5
      .pure .sub64 [5, 0],  -- %6
      .pure .subFlags64 [6, 1]  -- %7
    ],
    term := .condBr (.flags .CS 0) 59 [7, 5, 4, 3] 4 [7, 6, 5, 4, 3] }

def bug10PqxdhAccept_ir_4 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x20#32) [],  -- %5
      .pure .zext32to64 [0],  -- %6
      .pure .zext32to64 [1]  -- %7
    ],
    term := .condBr (.eqZero64 7) 8 [1, 4, 3, 6] 5 [6, 0, 5, 7, 4, 3] }

def bug10PqxdhAccept_ir_5 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .add64 [5, 4],  -- %6
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [0, 5],  -- %8
      .pure (.const64 0x0#64) [],  -- %9
      .pure .or64 [0, 6],  -- %10
      .call 6 [4, 2, 0] 1,  -- %11
      .pure .add64 [10, 8],  -- %12
      .pure (.const64 0x0#64) [],  -- %13
      .pure .or64 [0, 11],  -- %14
      .pure (.const64 0x0#64) [],  -- %15
      .pure .or64 [0, 12],  -- %16
      .pure (.const32 0x1#32) [],  -- %17
      .pure (.allocaAddr 0 16) [],  -- %18
      .store .X64 0 6,  -- effect
      .pure .zext32to64 [1],  -- %19
      .call 1 [5, 3, 0] 0  -- call (void)
    ],
    term := .jump 9 [15, 7, 14, 19] }

def bug10PqxdhAccept_ir_9 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x20#64) [],  -- %4
      .pure .add64 [4, 0],  -- %5
      .pure (.const64 0xa0#64) [],  -- %6
      .pure .add64 [6, 0],  -- %7
      .pure (.allocaAddr 0 24) [],  -- %8
      .call 4 [0, 3, 1] 0,  -- call (void)
      .pure (.allocaAddr 0 24) [],  -- %9
      .loadPair64 0,  -- %10..%11
      .pure (.allocaAddr 0 40) [],  -- %12
      .load .X64 false true 0,  -- %13
      .pure (.const64 0x1#64) [],  -- %14
      .pure .sub64 [4, 0],  -- %15
      .pure .subFlags64 [5, 1]  -- %16
    ],
    term := .condBr (.flags .EQ 0) 15 [5, 14, 3] 10 [15, 3, 13, 5, 16, 14] }

def bug10PqxdhAccept_ir_10 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 0) [],  -- %6
      .load .X64 false true 0,  -- %7
      .pure .sub64 [0, 7],  -- %8
      .pure .sub64 [7, 0],  -- %9
      .pure .subFlags64 [8, 1]  -- %10
    ],
    term := .condBr (.flags .HI 0) 60 [10, 9, 7, 6, 5] 11 [9, 10, 8, 7, 6, 5] }

def bug10PqxdhAccept_ir_11 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 5) 13 [4, 1, 3, 0] 12 [3, 4, 2, 5, 1, 0] }

def bug10PqxdhAccept_ir_12 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .add64 [5, 4],  -- %6
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [0, 5],  -- %8
      .pure (.const64 0x0#64) [],  -- %9
      .pure .or64 [0, 6],  -- %10
      .call 6 [4, 2, 0] 1,  -- %11
      .pure .add64 [10, 8],  -- %12
      .pure (.const64 0x0#64) [],  -- %13
      .pure .or64 [0, 11],  -- %14
      .pure (.const64 0x0#64) [],  -- %15
      .pure .or64 [0, 12],  -- %16
      .pure (.const32 0x1#32) [],  -- %17
      .pure (.allocaAddr 0 16) [],  -- %18
      .store .X64 0 6,  -- effect
      .pure .zext32to64 [1],  -- %19
      .call 1 [5, 3, 0] 0  -- call (void)
    ],
    term := .jump 14 [15, 7, 19, 14] }

def bug10PqxdhAccept_ir_14 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x60#64) [],  -- %4
      .pure .add64 [4, 0],  -- %5
      .pure (.const64 0xa0#64) [],  -- %6
      .pure .add64 [6, 0],  -- %7
      .pure (.allocaAddr 0 24) [],  -- %8
      .call 4 [0, 3, 1] 0,  -- call (void)
      .pure (.allocaAddr 0 24) [],  -- %9
      .loadPair64 0,  -- %10..%11
      .pure (.allocaAddr 0 40) [],  -- %12
      .load .X64 false true 0,  -- %13
      .pure (.const64 0x1#64) [],  -- %14
      .pure .sub64 [4, 0],  -- %15
      .pure .subFlags64 [5, 1]  -- %16
    ],
    term := .condBr (.flags .NE 0) 26 [15, 3, 14, 5, 16, 13] 15 [5, 13, 3] }

def bug10PqxdhAccept_ir_26 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 0) [],  -- %6
      .load .X64 false true 0,  -- %7
      .pure .sub64 [0, 7],  -- %8
      .pure .sub64 [7, 0],  -- %9
      .pure .subFlags64 [8, 1]  -- %10
    ],
    term := .condBr (.flags .HI 0) 61 [10, 9, 7, 6, 5] 27 [9, 10, 6, 8, 7, 5] }

def bug10PqxdhAccept_ir_27 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 5) 30 [4, 3, 0] 28 [2, 4, 1, 5, 3, 0] }

def bug10PqxdhAccept_ir_28 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .add64 [5, 4],  -- %6
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [0, 5],  -- %8
      .pure (.const64 0x0#64) [],  -- %9
      .pure .or64 [0, 6],  -- %10
      .call 6 [4, 2, 0] 1,  -- %11
      .pure .add64 [10, 8],  -- %12
      .pure (.const64 0x0#64) [],  -- %13
      .pure .or64 [0, 11],  -- %14
      .pure (.const64 0x0#64) [],  -- %15
      .pure .or64 [0, 12],  -- %16
      .pure (.const32 0x1#32) [],  -- %17
      .pure (.allocaAddr 0 16) [],  -- %18
      .store .X64 0 6,  -- effect
      .pure .zext32to64 [1],  -- %19
      .call 1 [5, 3, 0] 0,  -- call (void)
      .pure (.const64 0xe8#64) [],  -- %20
      .pure .add64 [16, 0],  -- %21
      .load .B8 false false 0,  -- %22
      .pure (.const32 0x1#32) [],  -- %23
      .pure .sub32 [1, 0],  -- %24
      .pure .subFlags32 [2, 1]  -- %25
    ],
    term := .condBr (.flags .EQ 0) 31 [21, 20] 29 [21, 20] }

def bug10PqxdhAccept_ir_29 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
    ],
    term := .jump 37 [1, 0] }

def bug10PqxdhAccept_ir_37 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0xe0#64) [],  -- %2
      .pure .add64 [2, 0],  -- %3
      .load .X64 false true 0,  -- %4
      .pure (.const64 0x8#64) [],  -- %5
      .pure .add64 [1, 0],  -- %6
      .load .X64 false true 0  -- %7
    ],
    term := .condBr (.eqZero64 0) 45 [6, 3] 38 [3, 0, 6, 7] }

def bug10PqxdhAccept_ir_38 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .load .X64 false true 3,  -- %4
      .load .B8 false false 0,  -- %5
      .pure .zext32to64 [0],  -- %6
      .pure (.const64 0x8#64) [],  -- %7
      .pure .sub64 [1, 0],  -- %8
      .pure .subFlags64 [2, 1],  -- %9
      .pure .zext32to64 [4]  -- %10
    ],
    term := .condBr (.flags .NE 1) 46 [8, 0] 39 [9, 7, 8, 6] }

def bug10PqxdhAccept_ir_39 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x8#64) [],  -- %4
      .pure (.const64 0x621#64) [],  -- %5
      .pure .sub64 [5, 0],  -- %6
      .pure .subFlags64 [6, 1],  -- %7
      .pure (.const64 0xffffffffffff#64) [],  -- %8
      .pure .and64 [4, 0],  -- %9
      .pure (.const64 0x8000000000000000#64) [],  -- %10
      .pure .or64 [1, 0]  -- %11
    ],
    term := .condBr (.flags .NE 4) 49 [0, 11, 9] 40 [10, 0, 8, 9] }

def bug10PqxdhAccept_ir_40 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0xd8#64) [],  -- %4
      .pure .add64 [4, 0],  -- %5
      .load .X64 false true 0,  -- %6
      .pure (.const64 0xc60#64) [],  -- %7
      .pure .sub64 [1, 0],  -- %8
      .pure .subFlags64 [2, 1]  -- %9
    ],
    term := .condBr (.flags .NE 0) 54 [8, 6, 3] 41 [9, 7, 6] }

def bug10PqxdhAccept_ir_41 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0xd0#64) [],  -- %3
      .pure .add64 [3, 0],  -- %4
      .load .X64 false true 0,  -- %5
      .pure (.const32 0xc5f#32) [],  -- %6
      .pure (.const64 0x1#64) [],  -- %7
      .pure .add64 [2, 0],  -- %8
      .load .B8 false false 3,  -- %9
      .pure (.allocaAddr 0 24) [],  -- %10
      .store .B8 0 1,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %11
      .pure (.const64 0x1#64) [],  -- %12
      .pure .or64 [1, 0],  -- %13
      .pure .zext32to64 [7],  -- %14
      .call 6 [1, 6, 0] 1,  -- %15
      .pure (.const64 0x1#64) [],  -- %16
      .pure .add64 [15, 0],  -- %17
      .load .B8 false false 0,  -- %18
      .pure (.const64 0x2#64) [],  -- %19
      .pure .add64 [18, 0],  -- %20
      .pure (.allocaAddr 0 3192) [],  -- %21
      .pure (.const64 0x1#64) [],  -- %22
      .pure .or64 [1, 0],  -- %23
      .pure (.const32 0x61f#32) [],  -- %24
      .pure (.allocaAddr 0 3192) [],  -- %25
      .store .B8 0 7,  -- effect
      .pure .zext32to64 [1],  -- %26
      .call 6 [3, 6, 0] 1,  -- %27
      .pure (.allocaAddr 0 4760) [],  -- %28
      .pure (.allocaAddr 0 24) [],  -- %29
      .pure (.allocaAddr 0 3192) [],  -- %30
      .call 5 [2, 1, 0] 0,  -- call (void)
      .call 2 [] 0,  -- call (void)
      .pure (.const128 0x0#128) [],  -- %31
      .pure (.allocaAddr 0 8) [],  -- %32
      .loadPair64 0,  -- %33..%34
      .pure (.const64 0x0#64) [],  -- %35
      .pure (.const64 0x0#64) [],  -- %36
      .pure .or64 [1, 0],  -- %37
      .pure (.const64 0x0#64) [],  -- %38
      .pure .or64 [0, 5],  -- %39
      .pure (.allocaAddr 0 24) [],  -- %40
      .pure (.const64 0x12d0#64) [],  -- %41
      .pure .add64 [1, 0],  -- %42
      .storeQ 0 11,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %43
      .pure (.const64 0x12c0#64) [],  -- %44
      .pure .add64 [1, 0],  -- %45
      .storeQ 0 14,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %46
      .pure (.const64 0x12b0#64) [],  -- %47
      .pure .add64 [1, 0],  -- %48
      .storeQ 0 17,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %49
      .pure (.const64 0x12a0#64) [],  -- %50
      .pure .add64 [1, 0],  -- %51
      .storeQ 0 20,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %52
      .pure (.const64 0x1290#64) [],  -- %53
      .pure .add64 [1, 0],  -- %54
      .storeQ 0 23,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %55
      .pure (.const64 0x1280#64) [],  -- %56
      .pure .add64 [1, 0],  -- %57
      .storeQ 0 26,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %58
      .undef64,  -- %59
      .call 9 [1, 22, 0, 20, 25] 1,  -- %60
      .pure (.allocaAddr 0 24) [],  -- %61
      .pure (.const64 0x70#64) [],  -- %62
      .pure .add64 [1, 0],  -- %63
      .loadPairQ 0,  -- %64..%65
      .pure (.symAddr 13 0) [],  -- %66
      .pure (.const32 0x2e#32) [],  -- %67
      .pure (.const32 0x60#32) [],  -- %68
      .pure (.allocaAddr 0 24) [],  -- %69
      .pure (.const64 0xcb0#64) [],  -- %70
      .pure .add64 [1, 0],  -- %71
      .storeQ 0 7,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %72
      .pure (.const64 0x90#64) [],  -- %73
      .pure .add64 [1, 0],  -- %74
      .loadPairQ 0,  -- %75..%76
      .pure (.allocaAddr 0 24) [],  -- %77
      .pure (.const64 0xcc0#64) [],  -- %78
      .pure .add64 [1, 0],  -- %79
      .storeQ 0 14,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %80
      .pure .zext32to64 [13],  -- %81
      .storePair64 1 15 0,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %82
      .pure (.const64 0xcd0#64) [],  -- %83
      .pure .add64 [1, 0],  -- %84
      .storeQ 0 9,  -- effect
      .pure (.allocaAddr 0 72) [],  -- %85
      .loadPairQ 0,  -- %86..%87
      .pure (.allocaAddr 0 24) [],  -- %88
      .pure (.const64 0xce0#64) [],  -- %89
      .pure .add64 [1, 0],  -- %90
      .storeQ 0 14,  -- effect
      .pure (.allocaAddr 0 56) [],  -- %91
      .loadQ 0,  -- %92
      .pure (.allocaAddr 0 24) [],  -- %93
      .pure (.const64 0xc70#64) [],  -- %94
      .pure .add64 [1, 0],  -- %95
      .storeQ 0 9,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %96
      .pure (.const64 0xc80#64) [],  -- %97
      .pure .add64 [1, 0],  -- %98
      .storeQ 0 11,  -- effect
      .pure .zext32to64 [30]  -- %99
    ],
    term := .jump 42 [7, 0, 97, 66] }

def bug10PqxdhAccept_ir_42 : BasicBlock :=
  { params := [.v128, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 104) [],  -- %4
      .loadPairQ 0,  -- %5..%6
      .pure (.allocaAddr 0 24) [],  -- %7
      .pure (.const64 0xc60#64) [],  -- %8
      .pure .add64 [1, 0],  -- %9
      .storeQ 0 9,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %10
      .pure (.const64 0xc90#64) [],  -- %11
      .pure .add64 [1, 0],  -- %12
      .storeQ 0 7,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %13
      .pure (.const64 0xca0#64) [],  -- %14
      .pure .add64 [1, 0],  -- %15
      .storeQ 0 9,  -- effect
      .pure (.allocaAddr 0 3192) [],  -- %16
      .pure (.allocaAddr 0 24) [],  -- %17
      .pure (.allocaAddr 0 4760) [],  -- %18
      .call 8 [2, 1, 0, 17] 1,  -- %19
      .pure (.const128 0x0#128) [],  -- %20
      .pure (.allocaAddr 0 24) [],  -- %21
      .storePairQ 0 1 1,  -- effect
      .pure (.allocaAddr 0 56) [],  -- %22
      .storePairQ 0 2 2,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %23
      .loadQ 0,  -- %24
      .pure (.allocaAddr 0 40) [],  -- %25
      .loadQ 0,  -- %26
      .pure (.allocaAddr 0 56) [],  -- %27
      .loadQ 0,  -- %28
      .pure (.allocaAddr 0 72) [],  -- %29
      .loadQ 0,  -- %30
      .pure (.allocaAddr 0 24) [],  -- %31
      .pure (.const64 0xc90#64) [],  -- %32
      .pure .add64 [1, 0],  -- %33
      .storeQ 0 3,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %34
      .pure (.const64 0xc80#64) [],  -- %35
      .pure .add64 [1, 0],  -- %36
      .storeQ 0 8,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %37
      .pure (.const64 0xc70#64) [],  -- %38
      .pure .add64 [1, 0],  -- %39
      .storeQ 0 13,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %40
      .pure (.const64 0xc60#64) [],  -- %41
      .pure .add64 [1, 0],  -- %42
      .storeQ 0 18,  -- effect
      .pure (.const64 0x64#64) [],  -- %43
      .pure .add64 [41, 0],  -- %44
      .pure (.const32 0x0#32) [],  -- %45
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %46
      .pure (.const64 0x12c0#64) [],  -- %47
      .pure .add64 [1, 0],  -- %48
      .loadQ 0,  -- %49
      .pure (.allocaAddr 0 24) [],  -- %50
      .pure (.const64 0x12d0#64) [],  -- %51
      .pure .add64 [1, 0],  -- %52
      .loadQ 0,  -- %53
      .pure (.allocaAddr 0 24) [],  -- %54
      .pure (.const64 0x1290#64) [],  -- %55
      .pure .add64 [1, 0],  -- %56
      .loadQ 0,  -- %57
      .pure (.allocaAddr 0 24) [],  -- %58
      .pure (.const64 0x1280#64) [],  -- %59
      .pure .add64 [1, 0],  -- %60
      .loadQ 0,  -- %61
      .pure (.allocaAddr 0 24) [],  -- %62
      .pure (.const64 0x12a0#64) [],  -- %63
      .pure .add64 [1, 0],  -- %64
      .loadQ 0,  -- %65
      .pure (.allocaAddr 0 24) [],  -- %66
      .pure (.const64 0x12b0#64) [],  -- %67
      .pure .add64 [1, 0],  -- %68
      .loadQ 0,  -- %69
      .pure (.allocaAddr 0 24) [],  -- %70
      .pure (.const64 0xc80#64) [],  -- %71
      .pure .add64 [1, 0],  -- %72
      .storeQ 0 23,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %73
      .load .X64 false true 0,  -- %74
      .pure (.allocaAddr 0 24) [],  -- %75
      .pure (.const64 0xc90#64) [],  -- %76
      .pure .add64 [1, 0],  -- %77
      .storeQ 0 24,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %78
      .storePairQ 0 17 21,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %79
      .pure (.const64 0xc60#64) [],  -- %80
      .pure .add64 [1, 0],  -- %81
      .storeQ 0 20,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %82
      .pure (.const64 0xc90#64) [],  -- %83
      .pure .add64 [1, 0],  -- %84
      .loadQ 0,  -- %85
      .pure (.allocaAddr 0 24) [],  -- %86
      .pure (.const64 0xc70#64) [],  -- %87
      .pure .add64 [1, 0],  -- %88
      .storeQ 0 31  -- effect
    ],
    term := .jump 43 [19, 23, 86, 3, 39, 35, 14, 85] }

def bug10PqxdhAccept_ir_43 : BasicBlock :=
  { params := [.v128, .v128, .i64, .v128, .v128, .v128, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 24) [],  -- %8
      .pure (.const64 0xc80#64) [],  -- %9
      .pure .add64 [1, 0],  -- %10
      .loadQ 0,  -- %11
      .pure (.allocaAddr 0 24) [],  -- %12
      .pure (.const64 0xcb0#64) [],  -- %13
      .pure .add64 [1, 0],  -- %14
      .storeQ 0 14,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %15
      .pure (.const64 0xca0#64) [],  -- %16
      .pure .add64 [1, 0],  -- %17
      .storeQ 0 16,  -- effect
      .pure (.const64 0x24#64) [],  -- %18
      .pure .add64 [16, 0],  -- %19
      .storeQ 0 8,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %20
      .pure (.const64 0xca0#64) [],  -- %21
      .pure .add64 [1, 0],  -- %22
      .loadQ 0,  -- %23
      .pure (.const64 0x34#64) [],  -- %24
      .pure .add64 [22, 0],  -- %25
      .storeQ 0 22,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %26
      .pure (.const64 0xcb0#64) [],  -- %27
      .pure .add64 [1, 0],  -- %28
      .loadQ 0,  -- %29
      .pure (.const64 0x44#64) [],  -- %30
      .pure .add64 [28, 0],  -- %31
      .storeQ 0 8,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %32
      .pure (.const64 0xc60#64) [],  -- %33
      .pure .add64 [1, 0],  -- %34
      .loadQ 0,  -- %35
      .pure (.const64 0x54#64) [],  -- %36
      .pure .add64 [34, 0],  -- %37
      .storeQ 0 8,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %38
      .pure (.const64 0xc70#64) [],  -- %39
      .pure .add64 [1, 0],  -- %40
      .loadQ 0,  -- %41
      .pure (.allocaAddr 0 56) [],  -- %42
      .storePairQ 0 41 42,  -- effect
      .pure (.allocaAddr 0 88) [],  -- %43
      .storePairQ 0 39 38,  -- effect
      .pure (.const64 0x4#64) [],  -- %44
      .pure .add64 [42, 0],  -- %45
      .storeQ 0 10,  -- effect
      .pure (.const64 0x14#64) [],  -- %46
      .pure .add64 [44, 0],  -- %47
      .storeQ 0 6,  -- effect
      .pure (.const32 0x0#32) [],  -- %48
      .store .W32 46 0  -- effect
    ],
    term := .condBr (.eqZero64 42) 58 [] 44 [41, 42] }

def bug10PqxdhAccept_ir_44 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %2
      .pure .or64 [0, 2]  -- %3
    ],
    term := .jump 57 [0, 2] }

def bug10PqxdhAccept_ir_57 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const32 0x1#32) [],  -- %2
      .pure .zext32to64 [0],  -- %3
      .call 1 [3, 2, 0] 0  -- call (void)
    ],
    term := .jump 58 [] }

def bug10PqxdhAccept_ir_58 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .ret [] }

def bug10PqxdhAcceptIrOverrides : List (Nat × BasicBlock) := [
  (0, bug10PqxdhAccept_ir_0), (1, bug10PqxdhAccept_ir_1),
  (2, bug10PqxdhAccept_ir_2), (3, bug10PqxdhAccept_ir_3),
  (4, bug10PqxdhAccept_ir_4), (5, bug10PqxdhAccept_ir_5),
  (9, bug10PqxdhAccept_ir_9), (10, bug10PqxdhAccept_ir_10),
  (11, bug10PqxdhAccept_ir_11), (12, bug10PqxdhAccept_ir_12),
  (14, bug10PqxdhAccept_ir_14), (26, bug10PqxdhAccept_ir_26),
  (27, bug10PqxdhAccept_ir_27), (28, bug10PqxdhAccept_ir_28),
  (29, bug10PqxdhAccept_ir_29), (37, bug10PqxdhAccept_ir_37),
  (38, bug10PqxdhAccept_ir_38), (39, bug10PqxdhAccept_ir_39),
  (40, bug10PqxdhAccept_ir_40), (41, bug10PqxdhAccept_ir_41),
  (42, bug10PqxdhAccept_ir_42), (43, bug10PqxdhAccept_ir_43),
  (44, bug10PqxdhAccept_ir_44), (57, bug10PqxdhAccept_ir_57),
  (58, bug10PqxdhAccept_ir_58)
]

def bug10PqxdhAcceptMachCFG : FnMachCFG :=
  { entry := 0
    symSigs := bug10PqxdhAcceptSymSigs
    sretSyms := [4, 5]
    blocks := bug10PqxdhAcceptCompact.machBlocks }

def bug10PqxdhAcceptIR : IRFn :=
  { name := "", entry := 0
    params := [.i64, .i64]
    retTys := [], allocas := [4856]
    blocks := bug10PqxdhAcceptCompact.irBlocks bug10PqxdhAcceptIrOverrides }

private theorem bug10PqxdhAccept_meta_ok :
    checkFnCertMeta bug10PqxdhAcceptAtomRef bug10PqxdhAcceptMachCFG bug10PqxdhAcceptHints bug10PqxdhAcceptIR
      bug10PqxdhAcceptCompact.chunks bug10PqxdhAcceptCompact.tailBytes bug10PqxdhAcceptCompact.blockOffs = true := by
  decide +kernel

private theorem bug10PqxdhAccept_mach_c0 :
    (((bug10PqxdhAcceptCompact.blockOffs.zip bug10PqxdhAcceptCompact.blocks).drop 0).take 16).all
      bug10PqxdhAcceptCompact.checkMachEntry = true := by
  decide +kernel
private theorem bug10PqxdhAccept_lift_c0 :
    ((((bug10PqxdhAcceptCompact.blockOffs.zip bug10PqxdhAcceptCompact.blocks).zipIdx 0).drop 0).take 16).all
      (bug10PqxdhAcceptCompact.checkLiftEntryDirect bug10PqxdhAcceptCompact.blockOffs bug10PqxdhAcceptIrOverrides) = true := by
  decide +kernel
private theorem bug10PqxdhAccept_mach_c1 :
    (((bug10PqxdhAcceptCompact.blockOffs.zip bug10PqxdhAcceptCompact.blocks).drop 16).take 16).all
      bug10PqxdhAcceptCompact.checkMachEntry = true := by
  decide +kernel
private theorem bug10PqxdhAccept_lift_c1 :
    ((((bug10PqxdhAcceptCompact.blockOffs.zip bug10PqxdhAcceptCompact.blocks).zipIdx 0).drop 16).take 16).all
      (bug10PqxdhAcceptCompact.checkLiftEntryDirect bug10PqxdhAcceptCompact.blockOffs bug10PqxdhAcceptIrOverrides) = true := by
  decide +kernel
private theorem bug10PqxdhAccept_mach_c2 :
    (((bug10PqxdhAcceptCompact.blockOffs.zip bug10PqxdhAcceptCompact.blocks).drop 32).take 16).all
      bug10PqxdhAcceptCompact.checkMachEntry = true := by
  decide +kernel
private theorem bug10PqxdhAccept_lift_c2 :
    ((((bug10PqxdhAcceptCompact.blockOffs.zip bug10PqxdhAcceptCompact.blocks).zipIdx 0).drop 32).take 16).all
      (bug10PqxdhAcceptCompact.checkLiftEntryDirect bug10PqxdhAcceptCompact.blockOffs bug10PqxdhAcceptIrOverrides) = true := by
  decide +kernel
private theorem bug10PqxdhAccept_mach_c3 :
    (((bug10PqxdhAcceptCompact.blockOffs.zip bug10PqxdhAcceptCompact.blocks).drop 48).take 16).all
      bug10PqxdhAcceptCompact.checkMachEntry = true := by
  decide +kernel
private theorem bug10PqxdhAccept_lift_c3 :
    ((((bug10PqxdhAcceptCompact.blockOffs.zip bug10PqxdhAcceptCompact.blocks).zipIdx 0).drop 48).take 16).all
      (bug10PqxdhAcceptCompact.checkLiftEntryDirect bug10PqxdhAcceptCompact.blockOffs bug10PqxdhAcceptIrOverrides) = true := by
  decide +kernel

theorem bug10PqxdhAccept_decompiled :
    checkFnDecompiled bug10PqxdhAcceptAtomRef
      bug10PqxdhAcceptMachCFG bug10PqxdhAcceptHints bug10PqxdhAcceptIR = true := by
  refine bug10PqxdhAcceptCompact.checkFnDecompiled_ok_direct bug10PqxdhAcceptIR bug10PqxdhAcceptIrOverrides rfl bug10PqxdhAccept_meta_ok
    (by decide) ?_ ?_ (by decide +kernel)
  · refine list_all_of_chunks _ _ 16 (by decide) fun k => ?_
    match k with
    | 0 => exact bug10PqxdhAccept_mach_c0
    | 1 => exact bug10PqxdhAccept_mach_c1
    | 2 => exact bug10PqxdhAccept_mach_c2
    | 3 => exact bug10PqxdhAccept_mach_c3
    | _ + 4 =>
      have hlen : (bug10PqxdhAcceptCompact.blockOffs.zip bug10PqxdhAcceptCompact.blocks).length ≤ 64 := by decide
      rw [List.drop_eq_nil_of_le (by omega)]; rfl
  · refine list_all_of_chunks _ _ 16 (by decide) fun k => ?_
    match k with
    | 0 => exact bug10PqxdhAccept_lift_c0
    | 1 => exact bug10PqxdhAccept_lift_c1
    | 2 => exact bug10PqxdhAccept_lift_c2
    | 3 => exact bug10PqxdhAccept_lift_c3
    | _ + 4 =>
      have hlen : ((bug10PqxdhAcceptCompact.blockOffs.zip bug10PqxdhAcceptCompact.blocks).zipIdx 0).length ≤ 64 := by decide
      rw [List.drop_eq_nil_of_le (by omega)]; rfl

theorem bug10PqxdhAccept_all64 : bug10PqxdhAcceptHints.allBlockIn64 = true := by
  decide +kernel

theorem bug10PqxdhAccept_noVen (pl : LinkPlacement) {sym : TargetRef}
    (hven : ∀ off ∈ [0x30, 0x38, 0x44, 0x74, 0xa4, 0xbc, 0xc4, 0xd4, 0x128, 0x15c, 0x174, 0x18c, 0x280, 0x298, 0x2c8, 0x304, 0x318, 0x370, 0x38c, 0x39c, 0x3a0, 0x3d0, 0x430, 0x58c, 0x5c4, 0x5e4, 0x604, 0x618, 0x624],
      pl.veneerAt bug10PqxdhAcceptAtomRef.id off = none) :
    ∀ r ∈ bug10PqxdhAcceptAtomRef.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt bug10PqxdhAcceptAtomRef.id r.offset = none :=
  noVen_of_offs bug10PqxdhAcceptAtomRef [0x30, 0x38, 0x44, 0x74, 0xa4, 0xbc, 0xc4, 0xd4, 0x128, 0x15c, 0x174, 0x18c, 0x280, 0x298, 0x2c8, 0x304, 0x318, 0x370, 0x38c, 0x39c, 0x3a0, 0x3d0, 0x430, 0x58c, 0x5c4, 0x5e4, 0x604, 0x618, 0x624] pl hven (by decide +kernel)

end BugInjection.Proofs.Computational.SynPqxdh.Bug10AcceptDecomp
