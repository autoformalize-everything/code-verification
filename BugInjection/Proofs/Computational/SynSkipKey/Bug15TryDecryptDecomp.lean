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
# Compact VDec Decompilation for `bug15TryDecrypt`

Kernel-checked `checkFnDecompiled` certificate via `SynSkipKey.MutantVDecCompact`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace BugInjection.Proofs.Computational.SynSkipKey.Bug15TryDecryptDecomp

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift CryptoVerification.BugInjection.MutantAtoms
open BugInjection.Proofs.Computational.Tier1a.VDecCompact
open BugInjection.Proofs.Computational.SynSkipKey.MutantVDecCompact

def savedSlots_0 : List (Loc × SymVal) :=
  savedCalleeSlots 0 [.x29, .x30, .x28, .x27, .x26, .x25, .x24, .x23, .x22, .x21, .x20, .x19]
def symLocs_0 : List (Loc × SymVal) :=
  ([(.gpr 21#5, .entrySp (-1184)),
    (.gpr 25#5, .entrySp (-224)),
    (.gpr 29#5, .entrySp (-96))]
    ++ savedSlots_0)
def symLocs_1 : List (Loc × SymVal) :=
  ([(.gpr 21#5, .entrySp (-1184)),
    (.gpr 23#5, .entrySp (-1104)),
    (.gpr 25#5, .entrySp (-224)),
    (.gpr 29#5, .entrySp (-96))]
    ++ savedSlots_0)

def bug15TryDecryptHints : FnHints :=
  { layout := {
      frameSize := 1504, maxCalleeStack := 0,
      regions := [
        .alloca 0 0 1408, .slot 0 1408 8, .slot 1 1416 8, .slot 2 1424 8,
        .slot 3 1432 8, .slot 4 1440 8, .slot 5 1448 8, .slot 6 1456 8,
        .slot 7 1464 8, .slot 8 1472 8, .slot 9 1480 8, .slot 10 1488 8,
        .slot 11 1496 8
      ] },
    blockIns := [
      mkBIn 0 allEntryCalleeGprs (g64 [0, 1, 2, 3, 4, 5, 6]),
      mkBIn (-1504) symLocs_0 (g64 [20, 28, 23, 22, 26, 19]),
      mkBIn (-1504) [] [],
      mkBIn (-1504) symLocs_0 (g64 [28, 20, 23, 22, 26, 19]),
      mkBIn (-1504) symLocs_0
        (g64 [9, 10, 8, 28, 20, 23, 22, 26, 19]),
      mkBIn (-1504) symLocs_0 (g64 [20, 1, 23, 22, 26, 28, 19]),
      mkBIn (-1504) symLocs_0 (g64 [23, 8, 22, 26, 28, 19, 20]),
      mkBIn (-1504) [] [],
      mkBIn (-1504) [] [],
      mkBIn (-1504) savedSlots_0 [],
      mkBIn (-1504)
        ([(.gpr 21#5, .entrySp (-1184)),
        (.gpr 23#5, .entrySp (-1104)),
        (.gpr 25#5, .entrySp (-224)),
        (.gpr 27#5, .entrySp (-800)),
        (.gpr 29#5, .entrySp (-96))]
        ++ savedSlots_0)
        (g64 [28, 10, 22, 19, 20]),
      mkBIn (-1504)
        ([(.gpr 21#5, .entrySp (-1184)),
        (.gpr 23#5, .entrySp (-1104)),
        (.gpr 25#5, .entrySp (-224)),
        (.gpr 26#5, .entrySp (-800)),
        (.gpr 29#5, .entrySp (-96))]
        ++ savedSlots_0)
        (g64 [9, 8, 10, 28, 22, 19, 20]),
      mkBIn (-1504)
        ([(.gpr 21#5, .entrySp (-1184)),
        (.gpr 23#5, .entrySp (-1104)),
        (.gpr 25#5, .entrySp (-224)),
        (.gpr 26#5, .entrySp (-800)),
        (.gpr 29#5, .entrySp (-96))]
        ++ savedSlots_0)
        (g64 [28, 22, 19, 20]),
      mkBIn (-1504) symLocs_1 (g64 [22, 24, 19, 20]),
      mkBIn (-1504) [] [],
      mkBIn (-1504) ([(.gpr 21#5, .entrySp (-1184))] ++ savedSlots_0)
        (g64 [19, 20]),
      mkBIn (-1504) [] [],
      mkBIn (-1504) [] [],
      mkBIn (-1504) symLocs_1 (g64 [24, 26, 22, 28, 27, 19, 20]),
      mkBIn (-1504) symLocs_1 (g64 [28, 26, 22, 27, 24, 19, 20]),
      mkBIn (-1504) symLocs_1 (g64 [22, 27, 24, 19, 20]),
      mkBIn (-1504)
        ([(.gpr 21#5, .entrySp (-1184)),
        (.gpr 23#5, .entrySp (-1104)),
        (.gpr 25#5, .entrySp (-224)),
        (.gpr 26#5, .entrySp (-1448)),
        (.gpr 28#5, .entrySp (-224)),
        (.gpr 29#5, .entrySp (-96))]
        ++ savedSlots_0)
        (g64 [8, 27, 24, 22, 19, 20]),
      mkBIn (-1504)
        ([(.gpr 21#5, .entrySp (-1184)),
        (.gpr 29#5, .entrySp (-96))]
        ++ savedSlots_0)
        (g64 [8, 22, 19, 20]),
      mkBIn (-1504)
        ([(.gpr 21#5, .entrySp (-1184)),
        (.gpr 23#5, .entrySp (-528)),
        (.gpr 29#5, .entrySp (-96))]
        ++ savedSlots_0)
        (g64 [22, 19, 20]),
      mkBIn (-1504)
        ([(.gpr 21#5, .entrySp (-1184)),
        (.gpr 23#5, .entrySp (-528))]
        ++ savedSlots_0)
        (g64 [19, 20]),
      mkBIn (-1504)
        ([(.gpr 21#5, .entrySp (-1184)),
        (.gpr 22#5, .entrySp (-800))]
        ++ savedSlots_0)
        (g64 [19, 20]),
      mkBIn (-1504) ([(.gpr 21#5, .entrySp (-1184))] ++ savedSlots_0)
        (g64 [1, 19, 20]),
      mkBIn (-1504) [] [],
      mkBIn (-1504) [] [],
      mkBIn (-1504) [] [],
      mkBIn (-1504) [] [],
      mkBIn (-1504) [] [],
      mkBIn (-1504) [] []
    ],
    retRegs := [] }

def bug15TryDecryptBlocks : List MutantBlock := [
  mb 96, mb 76, mbUnreach, mbGap 184 48, mbFall 84, mb 44,
  mb 176, mbUnreach, mbUnreach 180, mbGap 16 32, mb 40,
  mbFall 20, mb 88, mb 52, mbUnreach, mbGap 52 72, mbUnreach,
  mbUnreach 116, mbGap 16 52, mbFall 16, mb 36, mb 148, mb 8,
  mb 44, mb 36, mb 24, mb 16, mbUnreach 276, mbUnreach 92,
  mbUnreach 152, mbUnreach 256, mbUnreach 88, mbUnreach 592
]

abbrev bug15TryDecryptAtomRef : CodeAtom :=
  rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom

abbrev bug15TryDecryptSymSigs : List (TargetRef × Nat × Nat) := [
  (.sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false,
    3, 0), (.sym "_RNvCs9vWyNfiRYgx_4spqr4recv" false, 2, 0), (.sym "_RNvMNtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB2_11IdentityKey15is_same_account" false, 4, 1), (.sym "_RNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_key" false, 7, 0), (.sym "_RNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState23find_receiver_chain_key" false, 2, 0), (.sym "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState18local_identity_key" false, 1, 0), (.sym "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState19remote_identity_key" false, 1, 0), (.sym "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState36clear_unacknowledged_pre_key_message" false, 1, 1), (.sym "_RNvMs_NtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB4_13TripleRatchet18from_session_state" false, 2, 0), (.sym "_RNvMs_NtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB4_13TripleRatchet22apply_to_session_state" false, 2, 0), (.sym "_RNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage25verify_mac_with_addresses" false, 7, 0), (.sym "_RNvMs_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB4_19MessageKeyGenerator13generate_keys" false, 2, 0), (.sym "_RNvNtCs9gJywVhUl3q_13signal_crypto7aes_cbc19aes_256_cbc_decrypt" false, 6, 0), (.sym "_RNvXsm_NtCsam87zzszM7h_14libsignal_core7addressNtB5_15ProtocolAddressNtNtCs2kXltWtc1W_4core3fmt7Display3fmt" false, 2, 1), (.sym "memcpy" false, 3, 1), (.sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, 0, 0), (.atom rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtCsaH01afIOROt_18libsignal_protocol5state7session19InvalidSessionErrorNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtomId 0, 0, 0), (.atom libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst16_off70AtomId 0, 0, 0), (.atom libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst16_off80AtomId 0, 0, 0), (.atom str1_1_off682AtomId 0, 0, 0), (.atom libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst8_off18AtomId 0, 0, 0), (.atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_39AtomId 0, 0, 0), (.atom str1_1_off2beAtomId 0, 0, 0), (.atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_161AtomId 0, 0, 0), (.atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_101AtomId 0, 0, 0), (.atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_19AtomId 0, 0, 0), (.sym "_RNvXsc_Cs9vWyNfiRYgx_4spqrNtB5_5ErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmt" false, 0, 0), (.atom str1_1_off5a8AtomId 0, 0, 0), (.atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_22AtomId 0, 0, 0), (.atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_85AtomId 0, 0, 0), (.atom rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtomId 0, 0, 0), (.atom str1_1_off24fAtomId 0, 0, 0), (.sym "_RNvXs1_NvNtCsaH01afIOROt_18libsignal_protocol18session_management1__NtB7_17CurrentOrPreviousNtNtCs2kXltWtc1W_4core3fmt7Display3fmt" false, 0, 0), (.atom str1_1_off1fbAtomId 0, 0, 0), (.atom rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtCsam87zzszM7h_14libsignal_core7address15ProtocolAddressNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtomId 0, 0, 0), (.atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_26AtomId 0, 0, 0), (.atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_25AtomId 0, 0, 0), (.atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_27AtomId 0, 0, 0)
]

def bug15TryDecryptCompact : MutantCompactFn :=
  { atom := bug15TryDecryptAtomRef
    symSigs := bug15TryDecryptSymSigs
    sretSyms := [1, 3, 4, 5, 6, 8, 10, 11, 12]
    blocks := bug15TryDecryptBlocks
    hints := bug15TryDecryptHints }

def bug15TryDecrypt_ir_0 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [0, 7],  -- %8
      .pure (.const64 0x0#64) [],  -- %9
      .pure .or64 [0, 8],  -- %10
      .pure (.allocaAddr 0 0) [],  -- %11
      .pure (.const64 0x0#64) [],  -- %12
      .store .X64 1 0,  -- effect
      .pure (.const32 0x0#32) [],  -- %13
      .pure .trunc64to32 [7],  -- %14
      .pure .or32 [1, 0],  -- %15
      .pure (.const32 0x0#32) [],  -- %16
      .pure .trunc64to32 [11],  -- %17
      .pure .or32 [1, 0],  -- %18
      .pure (.const64 0x0#64) [],  -- %19
      .pure .or64 [0, 15],  -- %20
      .pure (.const64 0x0#64) [],  -- %21
      .pure .or64 [0, 18],  -- %22
      .pure (.allocaAddr 0 0) [],  -- %23
      .pure (.const64 0x30#64) [],  -- %24
      .pure .add64 [1, 0],  -- %25
      .store .X64 0 23,  -- effect
      .pure (.const64 0x0#64) [],  -- %26
      .pure .or64 [0, 25],  -- %27
      .pure (.allocaAddr 0 400) [],  -- %28
      .call 5 [0, 18] 0,  -- call (void)
      .pure (.allocaAddr 0 0) [],  -- %29
      .pure (.const64 0x190#64) [],  -- %30
      .pure .add64 [1, 0],  -- %31
      .load .B8 false false 0,  -- %32
      .pure (.const32 0x1#32) [],  -- %33
      .pure .sub32 [1, 0],  -- %34
      .pure .subFlags32 [2, 1],  -- %35
      .pure .zext32to64 [17],  -- %36
      .pure .zext32to64 [21]  -- %37
    ],
    term := .condBr (.flags .EQ 2) 2 [] 1 [10, 15, 1, 17, 0, 29] }

def bug15TryDecrypt_ir_1 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 320) [],  -- %6
      .pure (.const64 0x51#64) [],  -- %7
      .pure .add64 [1, 0],  -- %8
      .load .W32 false false 0,  -- %9
      .pure (.allocaAddr 0 0) [],  -- %10
      .pure (.const64 0x194#64) [],  -- %11
      .pure .add64 [1, 0],  -- %12
      .load .W32 false false 0,  -- %13
      .pure (.const64 0x0#64) [],  -- %14
      .pure .or64 [0, 14],  -- %15
      .pure (.allocaAddr 0 0) [],  -- %16
      .pure (.const64 0x1a0#64) [],  -- %17
      .pure .add64 [1, 0],  -- %18
      .loadPair64 0,  -- %19..%20
      .pure (.allocaAddr 0 1408) [],  -- %21
      .pure (.const64 0xffffffffffffff80#64) [],  -- %22
      .pure .add64 [1, 0],  -- %23
      .store .W32 0 14,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %24
      .pure (.const64 0x1b0#64) [],  -- %25
      .pure .add64 [1, 0],  -- %26
      .load .B8 false false 0,  -- %27
      .pure (.allocaAddr 0 1280) [],  -- %28
      .pure (.const64 0x3#64) [],  -- %29
      .pure .add64 [1, 0],  -- %30
      .store .W32 0 17,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %31
      .pure (.const64 0x198#64) [],  -- %32
      .pure .add64 [1, 0],  -- %33
      .load .X64 false true 0,  -- %34
      .pure (.allocaAddr 0 0) [],  -- %35
      .pure (.const64 0x458#64) [],  -- %36
      .pure .add64 [1, 0],  -- %37
      .store .B8 0 10,  -- effect
      .pure (.allocaAddr 0 1408) [],  -- %38
      .pure (.const64 0xffffffffffffff9f#64) [],  -- %39
      .pure .add64 [1, 0],  -- %40
      .store .B8 0 13,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %41
      .pure (.const64 0x450#64) [],  -- %42
      .pure .add64 [1, 0],  -- %43
      .store .X64 0 23,  -- effect
      .pure (.allocaAddr 0 1280) [],  -- %44
      .pure (.const64 0x7#64) [],  -- %45
      .pure .add64 [1, 0],  -- %46
      .store .X64 0 12,  -- effect
      .pure (.allocaAddr 0 1280) [],  -- %47
      .pure (.const64 0xf#64) [],  -- %48
      .pure .add64 [1, 0],  -- %49
      .store .X64 0 30,  -- effect
      .pure (.allocaAddr 0 1280) [],  -- %50
      .pure (.const64 0x17#64) [],  -- %51
      .pure .add64 [1, 0],  -- %52
      .store .X64 0 32,  -- effect
      .pure (.allocaAddr 0 400) [],  -- %53
      .call 6 [0, 38] 0,  -- call (void)
      .pure (.allocaAddr 0 0) [],  -- %54
      .pure (.const64 0x190#64) [],  -- %55
      .pure .add64 [1, 0],  -- %56
      .load .B8 false false 0,  -- %57
      .pure (.const32 0x1#32) [],  -- %58
      .pure .sub32 [1, 0],  -- %59
      .pure .subFlags32 [2, 1]  -- %60
    ],
    term := .condBr (.flags .NE 0) 3 [59, 60, 58, 57, 56, 55] 2 [] }

def bug15TryDecrypt_ir_2 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

def bug15TryDecrypt_ir_3 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 320) [],  -- %6
      .pure (.const64 0x52#64) [],  -- %7
      .pure .add64 [1, 0],  -- %8
      .load .W32 false false 0,  -- %9
      .pure (.allocaAddr 0 0) [],  -- %10
      .pure (.const64 0x196#64) [],  -- %11
      .pure .add64 [1, 0],  -- %12
      .load .H16 false false 0,  -- %13
      .pure (.allocaAddr 0 0) [],  -- %14
      .pure (.const64 0x191#64) [],  -- %15
      .pure .add64 [1, 0],  -- %16
      .load .B8 false false 0,  -- %17
      .pure (.allocaAddr 0 320) [],  -- %18
      .pure (.const64 0x69#64) [],  -- %19
      .pure .add64 [1, 0],  -- %20
      .load .X64 false true 0,  -- %21
      .pure (.allocaAddr 0 0) [],  -- %22
      .pure (.const64 0x1b1#64) [],  -- %23
      .pure .add64 [1, 0],  -- %24
      .load .B8 false false 0,  -- %25
      .pure (.allocaAddr 0 0) [],  -- %26
      .pure (.const64 0x1a8#64) [],  -- %27
      .pure .add64 [1, 0],  -- %28
      .load .B8 false false 0,  -- %29
      .pure (.allocaAddr 0 0) [],  -- %30
      .pure (.const64 0x3d0#64) [],  -- %31
      .pure .add64 [1, 0],  -- %32
      .store .W32 0 23,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %33
      .pure (.const64 0x3d4#64) [],  -- %34
      .pure .add64 [1, 0],  -- %35
      .store .H16 0 22,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %36
      .pure (.const64 0x198#64) [],  -- %37
      .pure .add64 [1, 0],  -- %38
      .loadPair64 0,  -- %39..%40
      .pure (.allocaAddr 0 0) [],  -- %41
      .pure (.const64 0x160#64) [],  -- %42
      .pure .add64 [1, 0],  -- %43
      .store .X64 0 22,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %44
      .pure (.const64 0x168#64) [],  -- %45
      .pure .add64 [1, 0],  -- %46
      .store .B8 0 21,  -- effect
      .pure .zext32to64 [29],  -- %47
      .pure .zext32to64 [18]  -- %48
    ],
    term := .condBr (.bitZero64 1 0) 17 [] 4 [8, 0, 9, 48, 47, 46, 45, 44, 43] }

def bug15TryDecrypt_ir_4 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 0) [],  -- %9
      .pure (.const64 0x3d0#64) [],  -- %10
      .pure .add64 [1, 0],  -- %11
      .load .W32 false false 0,  -- %12
      .pure (.allocaAddr 0 0) [],  -- %13
      .pure (.const64 0x198#64) [],  -- %14
      .pure .add64 [1, 0],  -- %15
      .pure .trunc64to32 [15],  -- %16
      .store .B8 1 0,  -- effect
      .pure (.extr64 8) [15, 16],  -- %17
      .pure (.allocaAddr 0 0) [],  -- %18
      .pure (.const64 0x190#64) [],  -- %19
      .pure .add64 [1, 0],  -- %20
      .store .X64 0 18,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %21
      .pure (.const64 0x3d4#64) [],  -- %22
      .pure .add64 [1, 0],  -- %23
      .load .H16 false false 0,  -- %24
      .pure (.allocaAddr 0 0) [],  -- %25
      .pure (.const64 0x30#64) [],  -- %26
      .pure .add64 [1, 0],  -- %27
      .load .X64 false true 0,  -- %28
      .pure (.allocaAddr 0 0) [],  -- %29
      .pure (.const64 0x38#64) [],  -- %30
      .pure .add64 [1, 0],  -- %31
      .store .W32 0 19,  -- effect
      .pure (.allocaAddr 0 320) [],  -- %32
      .pure (.const64 0x51#64) [],  -- %33
      .pure .add64 [1, 0],  -- %34
      .load .X64 false true 0,  -- %35
      .pure (.allocaAddr 0 0) [],  -- %36
      .pure (.const64 0x3e#64) [],  -- %37
      .pure .add64 [1, 0],  -- %38
      .pure .trunc64to32 [36],  -- %39
      .store .B8 1 0,  -- effect
      .pure (.const64 0x0#64) [],  -- %40
      .pure .or64 [0, 37],  -- %41
      .pure (.allocaAddr 0 0) [],  -- %42
      .pure (.const64 0x160#64) [],  -- %43
      .pure .add64 [1, 0],  -- %44
      .load .X64 false true 0,  -- %45
      .pure (.allocaAddr 0 0) [],  -- %46
      .pure (.const64 0x47#64) [],  -- %47
      .pure .add64 [1, 0],  -- %48
      .store .X64 0 31,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %49
      .pure (.const64 0x168#64) [],  -- %50
      .pure .add64 [1, 0],  -- %51
      .load .B8 false false 0,  -- %52
      .pure (.allocaAddr 0 0) [],  -- %53
      .pure (.const64 0x3c#64) [],  -- %54
      .pure .add64 [1, 0],  -- %55
      .store .H16 0 31,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %56
      .pure (.const64 0x3f#64) [],  -- %57
      .pure .add64 [1, 0],  -- %58
      .store .X64 0 23,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %59
      .pure (.const64 0x4f#64) [],  -- %60
      .pure .add64 [1, 0],  -- %61
      .store .X64 0 16,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %62
      .pure (.const64 0x57#64) [],  -- %63
      .pure .add64 [1, 0],  -- %64
      .store .B8 0 12,  -- effect
      .pure (.allocaAddr 0 1280) [],  -- %65
      .pure (.allocaAddr 0 56) [],  -- %66
      .call 2 [1, 25, 0, 38] 1,  -- %67
      .pure (.const32 0x0#32) [],  -- %68
      .pure .trunc64to32 [1],  -- %69
      .pure .or32 [1, 0],  -- %70
      .pure .zext32to64 [0]  -- %71
    ],
    term := .jump 5 [67, 0, 66, 65, 64, 68, 63] }

def bug15TryDecrypt_ir_5 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [0, 7],  -- %8
      .pure (.allocaAddr 0 400) [],  -- %9
      .call 8 [0, 1, 8] 0,  -- call (void)
      .pure (.allocaAddr 0 0) [],  -- %10
      .pure (.const64 0x190#64) [],  -- %11
      .pure .add64 [1, 0],  -- %12
      .load .X64 false true 0,  -- %13
      .pure (.allocaAddr 0 320) [],  -- %14
      .pure (.const64 0x58#64) [],  -- %15
      .pure .add64 [1, 0],  -- %16
      .loadQ 0,  -- %17
      .pure (.allocaAddr 0 320) [],  -- %18
      .pure (.const64 0x68#64) [],  -- %19
      .pure .add64 [1, 0],  -- %20
      .loadQ 0,  -- %21
      .pure (.allocaAddr 0 320) [],  -- %22
      .pure (.const64 0x78#64) [],  -- %23
      .pure .add64 [1, 0],  -- %24
      .loadQ 0,  -- %25
      .pure (.const64 0x1#64) [],  -- %26
      .pure .add64 [13, 0],  -- %27
      .pure .addFlags64 [14, 1],  -- %28
      .pure (.allocaAddr 0 1280) [],  -- %29
      .storePairQ 0 12 8,  -- effect
      .pure (.allocaAddr 0 1280) [],  -- %30
      .pure (.const64 0x20#64) [],  -- %31
      .pure .add64 [1, 0],  -- %32
      .storeQ 0 7  -- effect
    ],
    term := .condBr (.flags .EQ 4) 8 [] 6 [30, 19, 29, 28, 27, 26, 32] }

def bug15TryDecrypt_ir_6 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 0) [],  -- %7
      .pure (.const64 0x2c#64) [],  -- %8
      .pure .add64 [1, 0],  -- %9
      .pure .trunc64to32 [9],  -- %10
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 400) [],  -- %11
      .pure (.const64 0xc8#64) [],  -- %12
      .pure .add64 [1, 0],  -- %13
      .loadQ 0,  -- %14
      .pure (.allocaAddr 0 400) [],  -- %15
      .pure (.const64 0xd8#64) [],  -- %16
      .pure .add64 [1, 0],  -- %17
      .loadQ 0,  -- %18
      .pure (.allocaAddr 0 0) [],  -- %19
      .pure (.const64 0x38#64) [],  -- %20
      .pure .add64 [1, 0],  -- %21
      .store .X64 0 20,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %22
      .pure (.const64 0x30#64) [],  -- %23
      .pure .add64 [1, 0],  -- %24
      .load .X64 false true 0,  -- %25
      .pure (.allocaAddr 0 400) [],  -- %26
      .pure (.const64 0x38#64) [],  -- %27
      .pure .add64 [1, 0],  -- %28
      .loadQ 0,  -- %29
      .pure (.allocaAddr 0 56) [],  -- %30
      .pure (.const64 0xc8#64) [],  -- %31
      .pure .add64 [1, 0],  -- %32
      .storeQ 0 18,  -- effect
      .pure (.allocaAddr 0 400) [],  -- %33
      .pure (.const64 0xe8#64) [],  -- %34
      .pure .add64 [1, 0],  -- %35
      .loadQ 0,  -- %36
      .pure (.const64 0x38#64) [],  -- %37
      .pure .add64 [35, 0],  -- %38
      .pure (.allocaAddr 0 56) [],  -- %39
      .pure (.const64 0xd8#64) [],  -- %40
      .pure .add64 [1, 0],  -- %41
      .storeQ 0 23,  -- effect
      .pure (.allocaAddr 0 400) [],  -- %42
      .pure (.const64 0xf8#64) [],  -- %43
      .pure .add64 [1, 0],  -- %44
      .loadQ 0,  -- %45
      .pure (.allocaAddr 0 56) [],  -- %46
      .pure (.const64 0xe8#64) [],  -- %47
      .pure .add64 [1, 0],  -- %48
      .storeQ 0 12,  -- effect
      .pure (.allocaAddr 0 400) [],  -- %49
      .pure (.const64 0x88#64) [],  -- %50
      .pure .add64 [1, 0],  -- %51
      .loadQ 0,  -- %52
      .pure (.allocaAddr 0 56) [],  -- %53
      .pure (.const64 0xf8#64) [],  -- %54
      .pure .add64 [1, 0],  -- %55
      .storeQ 0 10,  -- effect
      .pure (.allocaAddr 0 400) [],  -- %56
      .pure (.const64 0x98#64) [],  -- %57
      .pure .add64 [1, 0],  -- %58
      .loadQ 0,  -- %59
      .pure (.allocaAddr 0 56) [],  -- %60
      .pure (.const64 0x88#64) [],  -- %61
      .pure .add64 [1, 0],  -- %62
      .storeQ 0 10,  -- effect
      .pure (.allocaAddr 0 400) [],  -- %63
      .pure (.const64 0xa8#64) [],  -- %64
      .pure .add64 [1, 0],  -- %65
      .loadQ 0,  -- %66
      .pure (.allocaAddr 0 56) [],  -- %67
      .pure (.const64 0x98#64) [],  -- %68
      .pure .add64 [1, 0],  -- %69
      .storeQ 0 10,  -- effect
      .pure (.allocaAddr 0 400) [],  -- %70
      .pure (.const64 0xb8#64) [],  -- %71
      .pure .add64 [1, 0],  -- %72
      .loadQ 0,  -- %73
      .pure (.allocaAddr 0 56) [],  -- %74
      .pure (.const64 0xa8#64) [],  -- %75
      .pure .add64 [1, 0],  -- %76
      .storeQ 0 10,  -- effect
      .pure (.allocaAddr 0 400) [],  -- %77
      .pure (.const64 0x48#64) [],  -- %78
      .pure .add64 [1, 0],  -- %79
      .loadQ 0,  -- %80
      .pure (.allocaAddr 0 56) [],  -- %81
      .pure (.const64 0xb8#64) [],  -- %82
      .pure .add64 [1, 0],  -- %83
      .storeQ 0 10,  -- effect
      .pure (.allocaAddr 0 400) [],  -- %84
      .pure (.const64 0x58#64) [],  -- %85
      .pure .add64 [1, 0],  -- %86
      .loadQ 0,  -- %87
      .pure (.allocaAddr 0 0) [],  -- %88
      .pure (.const64 0x2a0#64) [],  -- %89
      .pure .add64 [1, 0],  -- %90
      .store .X64 0 65,  -- effect
      .pure (.const64 0x68#64) [],  -- %91
      .pure .add64 [89, 0],  -- %92
      .load .W32 false false 0,  -- %93
      .pure (.allocaAddr 0 0) [],  -- %94
      .pure (.const64 0x80#64) [],  -- %95
      .pure .add64 [1, 0],  -- %96
      .storePairQ 0 16 9,  -- effect
      .pure (.allocaAddr 0 400) [],  -- %97
      .pure (.const64 0x68#64) [],  -- %98
      .pure .add64 [1, 0],  -- %99
      .loadQ 0,  -- %100
      .pure (.allocaAddr 0 400) [],  -- %101
      .pure (.const64 0x78#64) [],  -- %102
      .pure .add64 [1, 0],  -- %103
      .loadQ 0,  -- %104
      .pure (.allocaAddr 0 0) [],  -- %105
      .pure (.const64 0x28#64) [],  -- %106
      .pure .add64 [1, 0],  -- %107
      .store .W32 0 14,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %108
      .pure (.const64 0xa0#64) [],  -- %109
      .pure .add64 [1, 0],  -- %110
      .storePairQ 0 10 6,  -- effect
      .pure (.allocaAddr 0 1280) [],  -- %111
      .loadPairQ 0,  -- %112..%113
      .pure (.allocaAddr 0 0) [],  -- %114
      .pure (.const64 0x2ac#64) [],  -- %115
      .pure .add64 [1, 0],  -- %116
      .pure .trunc64to32 [113],  -- %117
      .store .B8 1 0,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %118
      .pure (.const64 0x40#64) [],  -- %119
      .pure .add64 [1, 0],  -- %120
      .storePairQ 0 8 7,  -- effect
      .pure (.allocaAddr 0 1280) [],  -- %121
      .pure (.const64 0x20#64) [],  -- %122
      .pure .add64 [1, 0],  -- %123
      .loadQ 0,  -- %124
      .pure (.allocaAddr 0 0) [],  -- %125
      .pure (.const64 0x60#64) [],  -- %126
      .pure .add64 [1, 0],  -- %127
      .storePairQ 0 3 98,  -- effect
      .pure (.allocaAddr 0 400) [],  -- %128
      .pure (.allocaAddr 0 56) [],  -- %129
      .call 4 [1, 0, 91] 0,  -- call (void)
      .pure (.allocaAddr 0 0) [],  -- %130
      .pure (.const64 0x190#64) [],  -- %131
      .pure .add64 [1, 0],  -- %132
      .load .W32 false false 0,  -- %133
      .pure (.const32 0x2#32) [],  -- %134
      .pure .sub32 [1, 0],  -- %135
      .pure .subFlags32 [2, 1],  -- %136
      .pure .zext32to64 [3]  -- %137
    ],
    term := .condBr (.flags .NE 1) 10 [133, 0, 135, 132, 131] 7 [] }

def bug15TryDecrypt_ir_7 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

def bug15TryDecrypt_ir_8 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

def bug15TryDecrypt_ir_9 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .ret [] }

def bug15TryDecrypt_ir_10 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 0) [],  -- %5
      .pure (.const64 0x20#64) [],  -- %6
      .pure .add64 [1, 0],  -- %7
      .store .X64 0 7,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %8
      .pure (.const64 0x194#64) [],  -- %9
      .pure .add64 [1, 0],  -- %10
      .load .W32 false false 0,  -- %11
      .pure (.allocaAddr 0 0) [],  -- %12
      .pure (.const64 0x198#64) [],  -- %13
      .pure .add64 [1, 0],  -- %14
      .load .X64 false true 0,  -- %15
      .pure (.allocaAddr 0 400) [],  -- %16
      .pure (.const64 0x18#64) [],  -- %17
      .pure .add64 [1, 0],  -- %18
      .loadQ 0,  -- %19
      .pure .trunc64to32 [18],  -- %20
      .pure (.const32 0x1#32) [],  -- %21
      .pure .sub32 [1, 0],  -- %22
      .pure .subFlags32 [2, 1],  -- %23
      .pure (.allocaAddr 0 0) [],  -- %24
      .pure (.const64 0x1a0#64) [],  -- %25
      .pure .add64 [1, 0],  -- %26
      .load .W32 false false 0,  -- %27
      .pure (.allocaAddr 0 0) [],  -- %28
      .pure (.const64 0x1a4#64) [],  -- %29
      .pure .add64 [1, 0],  -- %30
      .load .W32 false false 0,  -- %31
      .pure (.allocaAddr 0 704) [],  -- %32
      .pure (.const64 0xc0#64) [],  -- %33
      .pure .add64 [1, 0],  -- %34
      .storeQ 0 15,  -- effect
      .pure .zext32to64 [23],  -- %35
      .pure .zext32to64 [8],  -- %36
      .pure .zext32to64 [5]  -- %37
    ],
    term := .condBr (.flags .NE 14) 16 [] 11 [22, 2, 1, 0, 35, 34, 33] }

def bug15TryDecrypt_ir_11 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 704) [],  -- %7
      .pure (.const64 0xc0#64) [],  -- %8
      .pure .add64 [1, 0],  -- %9
      .loadQ 0,  -- %10
      .pure (.allocaAddr 0 704) [],  -- %11
      .pure (.const64 0x4#64) [],  -- %12
      .pure .add64 [1, 0],  -- %13
      .store .X64 0 13,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %14
      .pure (.const64 0x2c0#64) [],  -- %15
      .pure .add64 [1, 0],  -- %16
      .pure .trunc64to32 [15],  -- %17
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 400) [],  -- %18
      .pure (.const64 0x120#64) [],  -- %19
      .pure .add64 [1, 0],  -- %20
      .storeQ 0 10,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %21
      .pure (.const64 0x2cc#64) [],  -- %22
      .pure .add64 [1, 0],  -- %23
      .pure .trunc64to32 [21],  -- %24
      .store .W32 1 0  -- effect
    ],
    term := .jump 12 [21, 20, 19, 18] }

def bug15TryDecrypt_ir_12 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 400) [],  -- %4
      .pure (.const64 0x120#64) [],  -- %5
      .pure .add64 [1, 0],  -- %6
      .loadQ 0,  -- %7
      .pure (.const32 0x1#32) [],  -- %8
      .pure (.allocaAddr 0 704) [],  -- %9
      .loadQ 0,  -- %10
      .pure (.allocaAddr 0 0) [],  -- %11
      .pure (.const64 0x3d8#64) [],  -- %12
      .pure .add64 [1, 0],  -- %13
      .pure .zext32to64 [5],  -- %14
      .store .X64 1 0,  -- effect
      .pure (.const32 0x20#32) [],  -- %15
      .pure (.allocaAddr 0 0) [],  -- %16
      .pure (.const64 0x30#64) [],  -- %17
      .pure .add64 [1, 0],  -- %18
      .load .X64 false true 0,  -- %19
      .pure (.allocaAddr 0 704) [],  -- %20
      .pure (.const64 0x24#64) [],  -- %21
      .pure .add64 [1, 0],  -- %22
      .storeQ 0 15,  -- effect
      .pure (.const32 0xffff#32) [],  -- %23
      .pure .and32 [8, 0],  -- %24
      .pure (.const32 0x60000000#32) [],  -- %25
      .pure .or32 [1, 0],  -- %26
      .pure (.symAddr 23 0) [],  -- %27
      .pure (.allocaAddr 0 0) [],  -- %28
      .pure (.const64 0x2f0#64) [],  -- %29
      .pure .add64 [1, 0],  -- %30
      .load .W32 false false 0,  -- %31
      .pure (.allocaAddr 0 0) [],  -- %32
      .pure (.const64 0x410#64) [],  -- %33
      .pure .add64 [1, 0],  -- %34
      .pure .zext32to64 [8],  -- %35
      .store .X64 1 0,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %36
      .pure (.const64 0x2e0#64) [],  -- %37
      .pure .add64 [1, 0],  -- %38
      .pure .trunc64to32 [38],  -- %39
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 704) [],  -- %40
      .pure (.const64 0x10#64) [],  -- %41
      .pure .add64 [1, 0],  -- %42
      .storeQ 0 32,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %43
      .pure (.const64 0x3d0#64) [],  -- %44
      .pure .add64 [1, 0],  -- %45
      .pure (.const64 0x0#64) [],  -- %46
      .store .X64 1 0,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %47
      .pure (.const64 0x3e0#64) [],  -- %48
      .pure .add64 [1, 0],  -- %49
      .pure (.const64 0x0#64) [],  -- %50
      .store .X64 1 0,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %51
      .pure (.const64 0x400#64) [],  -- %52
      .pure .add64 [1, 0],  -- %53
      .pure (.allocaAddr 0 976) [],  -- %54
      .store .X64 1 0,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %55
      .pure (.const64 0x408#64) [],  -- %56
      .pure .add64 [1, 0],  -- %57
      .store .X64 0 30,  -- effect
      .pure (.allocaAddr 0 1024) [],  -- %58
      .call 13 [39, 0] 1,  -- %59
      .pure .trunc64to32 [0],  -- %60
      .pure .zext32to64 [29]  -- %61
    ],
    term := .condBr (.neZero32 1) 32 [] 13 [60, 0, 59, 58] }

def bug15TryDecrypt_ir_13 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 0) [],  -- %4
      .pure (.const64 0x3d8#64) [],  -- %5
      .pure .add64 [1, 0],  -- %6
      .load .X64 false true 0,  -- %7
      .pure (.allocaAddr 0 0) [],  -- %8
      .pure (.const64 0x3e0#64) [],  -- %9
      .pure .add64 [1, 0],  -- %10
      .load .X64 false true 0,  -- %11
      .pure (.allocaAddr 0 0) [],  -- %12
      .pure (.const64 0x28#64) [],  -- %13
      .pure .add64 [1, 0],  -- %14
      .load .X64 false true 0,  -- %15
      .pure .trunc64to32 [0],  -- %16
      .pure (.lsr64Imm 32) [1],  -- %17
      .pure .trunc64to32 [0],  -- %18
      .pure (.allocaAddr 0 0) [],  -- %19
      .pure (.const64 0x3d0#64) [],  -- %20
      .pure .add64 [1, 0],  -- %21
      .load .X64 false true 0,  -- %22
      .pure (.const64 0x38#64) [],  -- %23
      .pure .add64 [23, 0],  -- %24
      .pure (.const64 0x0#64) [],  -- %25
      .pure .or64 [0, 18],  -- %26
      .pure (.allocaAddr 0 400) [],  -- %27
      .pure (.allocaAddr 0 56) [],  -- %28
      .pure (.allocaAddr 0 720) [],  -- %29
      .pure .zext32to64 [13],  -- %30
      .pure .zext32to64 [12],  -- %31
      .call 3 [4, 3, 7, 2, 1, 0, 5, 20] 0,  -- call (void)
      .pure (.allocaAddr 0 0) [],  -- %32
      .pure (.const64 0x190#64) [],  -- %33
      .pure .add64 [1, 0],  -- %34
      .load .W32 false false 0,  -- %35
      .pure (.const32 0x2#32) [],  -- %36
      .pure .sub32 [1, 0],  -- %37
      .pure .subFlags32 [2, 1],  -- %38
      .pure .zext32to64 [3]  -- %39
    ],
    term := .condBr (.flags .NE 1) 18 [38, 17, 39, 32, 0, 37, 36] 14 [] }

def bug15TryDecrypt_ir_15 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.allocaAddr 0 320) [],  -- %2
      .pure (.const64 0x28#64) [],  -- %3
      .pure .add64 [1, 0],  -- %4
      .loadQ 0,  -- %5
      .pure (.allocaAddr 0 0) [],  -- %6
      .pure (.const64 0x178#64) [],  -- %7
      .pure .add64 [1, 0],  -- %8
      .load .X64 false true 0,  -- %9
      .pure (.const32 0x108#32) [],  -- %10
      .pure (.allocaAddr 0 320) [],  -- %11
      .storeQ 0 6,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %12
      .pure (.const64 0x150#64) [],  -- %13
      .pure .add64 [1, 0],  -- %14
      .store .X64 0 5,  -- effect
      .pure (.const64 0x8#64) [],  -- %15
      .pure .add64 [15, 0],  -- %16
      .storeQ 0 11,  -- effect
      .pure (.const64 0x18#64) [],  -- %17
      .pure .add64 [17, 0],  -- %18
      .store .X64 0 9,  -- effect
      .pure (.allocaAddr 0 400) [],  -- %19
      .pure (.allocaAddr 0 56) [],  -- %20
      .pure .zext32to64 [10],  -- %21
      .call 14 [2, 1, 0] 1,  -- %22
      .pure (.const64 0x0#64) [],  -- %23
      .pure .or64 [0, 22],  -- %24
      .pure (.allocaAddr 0 400) [],  -- %25
      .call 9 [0, 1] 0,  -- call (void)
      .pure (.const64 0x0#64) [],  -- %26
      .pure .or64 [0, 25],  -- %27
      .call 7 [0] 1,  -- %28
      .pure (.const64 0xfffffffffffffffe#64) [],  -- %29
      .store .X64 29 0  -- effect
    ],
    term := .jump 9 [] }

def bug15TryDecrypt_ir_18 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 0) [],  -- %7
      .pure (.const64 0x198#64) [],  -- %8
      .pure .add64 [1, 0],  -- %9
      .loadPair64 0,  -- %10..%11
      .pure (.allocaAddr 0 0) [],  -- %12
      .pure (.const64 0x4#64) [],  -- %13
      .pure .add64 [1, 0],  -- %14
      .pure .trunc64to32 [14],  -- %15
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 400) [],  -- %16
      .pure (.const64 0x18#64) [],  -- %17
      .pure .add64 [1, 0],  -- %18
      .loadQ 0,  -- %19
      .pure (.allocaAddr 0 400) [],  -- %20
      .pure (.const64 0x28#64) [],  -- %21
      .pure .add64 [1, 0],  -- %22
      .loadQ 0,  -- %23
      .pure (.allocaAddr 0 400) [],  -- %24
      .pure (.const64 0x38#64) [],  -- %25
      .pure .add64 [1, 0],  -- %26
      .loadQ 0,  -- %27
      .pure (.allocaAddr 0 400) [],  -- %28
      .pure (.const64 0x48#64) [],  -- %29
      .pure .add64 [1, 0],  -- %30
      .loadQ 0,  -- %31
      .pure (.allocaAddr 0 0) [],  -- %32
      .pure (.const64 0x194#64) [],  -- %33
      .pure .add64 [1, 0],  -- %34
      .load .W32 false false 0,  -- %35
      .pure (.allocaAddr 0 1280) [],  -- %36
      .storePairQ 0 17 13,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %37
      .pure (.const64 0x10#64) [],  -- %38
      .pure .add64 [1, 0],  -- %39
      .storePair64 0 28 29,  -- effect
      .pure (.allocaAddr 0 976) [],  -- %40
      .pure (.const64 0x80#64) [],  -- %41
      .pure .add64 [1, 0],  -- %42
      .storePairQ 0 23 19,  -- effect
      .pure (.allocaAddr 0 976) [],  -- %43
      .pure (.const64 0xa0#64) [],  -- %44
      .pure .add64 [1, 0],  -- %45
      .storePairQ 0 18 14,  -- effect
      .pure .zext32to64 [10],  -- %46
      .pure .zext32to64 [11]  -- %47
    ],
    term := .condBr (.eqZero64 46) 20 [45, 43, 1, 42, 41] 19 [44, 46, 45, 43, 0, 42, 41] }

def bug15TryDecrypt_ir_19 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [0, 7],  -- %8
      .pure (.const64 0x0#64) [],  -- %9
      .pure .or64 [0, 8],  -- %10
      .pure (.const32 0x1#32) [],  -- %11
      .pure .zext32to64 [0],  -- %12
      .call 0 [4, 2, 0] 0  -- call (void)
    ],
    term := .jump 20 [10, 9, 8, 7, 6] }

def bug15TryDecrypt_ir_20 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %5
      .pure .or64 [0, 5],  -- %6
      .pure (.allocaAddr 0 1280) [],  -- %7
      .pure (.allocaAddr 0 232) [],  -- %8
      .call 1 [1, 0, 2] 0,  -- call (void)
      .pure (.allocaAddr 0 1408) [],  -- %9
      .pure (.const64 0xffffffffffffff80#64) [],  -- %10
      .pure .add64 [1, 0],  -- %11
      .load .X64 false true 0,  -- %12
      .pure (.const64 0x1#64) [],  -- %13
      .pure .add64 [1, 0],  -- %14
      .pure .addFlags64 [2, 1]  -- %15
    ],
    term := .condBr (.flags .EQ 0) 27 [] 21 [3, 14, 13, 15, 12, 11] }

def bug15TryDecrypt_ir_21 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 1280) [],  -- %6
      .pure (.const64 0x18#64) [],  -- %7
      .pure .add64 [1, 0],  -- %8
      .loadQ 0,  -- %9
      .pure (.allocaAddr 0 0) [],  -- %10
      .pure (.const64 0x8#64) [],  -- %11
      .pure .add64 [1, 0],  -- %12
      .store .X64 0 12,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %13
      .pure (.const64 0x190#64) [],  -- %14
      .pure .add64 [1, 0],  -- %15
      .pure .trunc64to32 [14],  -- %16
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %17
      .pure (.const64 0x18#64) [],  -- %18
      .pure .add64 [1, 0],  -- %19
      .load .X64 false true 0,  -- %20
      .pure (.allocaAddr 0 704) [],  -- %21
      .pure (.const64 0xa0#64) [],  -- %22
      .pure .add64 [1, 0],  -- %23
      .storeQ 0 14,  -- effect
      .pure (.allocaAddr 0 1408) [],  -- %24
      .pure (.const64 0xffffffffffffffa8#64) [],  -- %25
      .pure .add64 [1, 0],  -- %26
      .load .X64 false true 0,  -- %27
      .pure (.allocaAddr 0 976) [],  -- %28
      .pure (.const64 0x80#64) [],  -- %29
      .pure .add64 [1, 0],  -- %30
      .loadPairQ 0,  -- %31..%32
      .pure (.allocaAddr 0 0) [],  -- %33
      .pure (.const64 0x370#64) [],  -- %34
      .pure .add64 [1, 0],  -- %35
      .store .X64 0 8,  -- effect
      .pure (.allocaAddr 0 1408) [],  -- %36
      .pure (.const64 0xffffffffffffff88#64) [],  -- %37
      .pure .add64 [1, 0],  -- %38
      .loadPair64 0,  -- %39..%40
      .pure (.allocaAddr 0 0) [],  -- %41
      .pure (.const64 0x194#64) [],  -- %42
      .pure .add64 [1, 0],  -- %43
      .pure .trunc64to32 [41],  -- %44
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 400) [],  -- %45
      .pure (.const64 0x18#64) [],  -- %46
      .pure .add64 [1, 0],  -- %47
      .storeQ 0 16,  -- effect
      .pure (.allocaAddr 0 400) [],  -- %48
      .pure (.const64 0x28#64) [],  -- %49
      .pure .add64 [1, 0],  -- %50
      .storeQ 0 18,  -- effect
      .pure (.allocaAddr 0 976) [],  -- %51
      .pure (.const64 0xa0#64) [],  -- %52
      .pure .add64 [1, 0],  -- %53
      .loadPairQ 0,  -- %54..%55
      .pure (.allocaAddr 0 0) [],  -- %56
      .pure (.const64 0x18#64) [],  -- %57
      .pure .add64 [1, 0],  -- %58
      .store .X64 0 19,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %59
      .pure (.const64 0x10#64) [],  -- %60
      .pure .add64 [1, 0],  -- %61
      .load .X64 false true 0,  -- %62
      .pure (.allocaAddr 0 0) [],  -- %63
      .pure (.const64 0x198#64) [],  -- %64
      .pure .add64 [1, 0],  -- %65
      .storePair64 0 45 3,  -- effect
      .pure (.allocaAddr 0 400) [],  -- %66
      .pure (.const64 0x38#64) [],  -- %67
      .pure .add64 [1, 0],  -- %68
      .storeQ 0 14,  -- effect
      .pure (.allocaAddr 0 400) [],  -- %69
      .pure (.const64 0x48#64) [],  -- %70
      .pure .add64 [1, 0],  -- %71
      .storeQ 0 16,  -- effect
      .pure (.allocaAddr 0 1280) [],  -- %72
      .pure (.allocaAddr 0 400) [],  -- %73
      .pure (.allocaAddr 0 864) [],  -- %74
      .call 11 [2, 1, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 0) [],  -- %75
      .pure (.const64 0x30#64) [],  -- %76
      .pure .add64 [1, 0],  -- %77
      .load .X64 false true 0,  -- %78
      .pure (.allocaAddr 0 0) [],  -- %79
      .pure (.const64 0x20#64) [],  -- %80
      .pure .add64 [1, 0],  -- %81
      .load .X64 false true 0,  -- %82
      .pure (.const64 0x0#64) [],  -- %83
      .pure .or64 [0, 80],  -- %84
      .pure (.const32 0x20#32) [],  -- %85
      .pure (.allocaAddr 0 400) [],  -- %86
      .pure (.allocaAddr 0 288) [],  -- %87
      .pure (.allocaAddr 0 256) [],  -- %88
      .pure (.allocaAddr 0 1312) [],  -- %89
      .pure .zext32to64 [4],  -- %90
      .call 10 [4, 6, 12, 8, 3, 2, 1, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 0) [],  -- %91
      .pure (.const64 0x190#64) [],  -- %92
      .pure .add64 [1, 0],  -- %93
      .load .X64 false true 0,  -- %94
      .pure (.allocaAddr 0 0) [],  -- %95
      .pure (.const64 0x198#64) [],  -- %96
      .pure .add64 [1, 0],  -- %97
      .load .B8 false false 0,  -- %98
      .pure (.const64 0x2#64) [],  -- %99
      .pure .add64 [5, 0],  -- %100
      .pure .addFlags64 [6, 1],  -- %101
      .pure .zext32to64 [3]  -- %102
    ],
    term := .condBr (.flags .NE 1) 28 [] 22 [0, 99, 98, 97] }

def bug15TryDecrypt_ir_22 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.bitZero64 3 0) 29 [] 23 [2, 1, 0] }

def bug15TryDecrypt_ir_23 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0x18#64) [],  -- %3
      .pure .add64 [3, 0],  -- %4
      .loadPair64 0,  -- %5..%6
      .pure (.const32 0x20#32) [],  -- %7
      .pure (.const32 0x10#32) [],  -- %8
      .pure (.allocaAddr 0 976) [],  -- %9
      .pure (.allocaAddr 0 1280) [],  -- %10
      .pure .zext32to64 [3],  -- %11
      .pure (.allocaAddr 0 1344) [],  -- %12
      .pure .zext32to64 [4],  -- %13
      .call 12 [4, 8, 7, 3, 2, 1, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 0) [],  -- %14
      .pure (.const64 0x3d0#64) [],  -- %15
      .pure .add64 [1, 0],  -- %16
      .load .X64 false true 0,  -- %17
      .pure (.const64 0x1#64) [],  -- %18
      .pure .add64 [1, 0],  -- %19
      .pure .addFlags64 [2, 1]  -- %20
    ],
    term := .condBr (.flags .EQ 0) 30 [] 24 [19, 18] }

def bug15TryDecrypt_ir_24 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.allocaAddr 0 0) [],  -- %2
      .pure (.const64 0x28#64) [],  -- %3
      .pure .add64 [1, 0],  -- %4
      .load .W32 false false 0,  -- %5
      .pure (.allocaAddr 0 0) [],  -- %6
      .pure (.const64 0x4#64) [],  -- %7
      .pure .add64 [1, 0],  -- %8
      .load .W32 false false 0,  -- %9
      .pure (.allocaAddr 0 976) [],  -- %10
      .loadQ 0,  -- %11
      .pure (.allocaAddr 0 0) [],  -- %12
      .pure (.const64 0x3e0#64) [],  -- %13
      .pure .add64 [1, 0],  -- %14
      .load .X64 false true 0,  -- %15
      .pure .sub32 [6, 10],  -- %16
      .pure .subFlags32 [7, 11],  -- %17
      .pure (.allocaAddr 0 704) [],  -- %18
      .pure (.const64 0x40#64) [],  -- %19
      .pure .add64 [1, 0],  -- %20
      .storeQ 0 9,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %21
      .pure (.const64 0x310#64) [],  -- %22
      .pure .add64 [1, 0],  -- %23
      .store .X64 0 8  -- effect
    ],
    term := .condBr (.flags .LS 6) 31 [] 25 [23, 22] }

def bug15TryDecrypt_ir_25 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.allocaAddr 0 704) [],  -- %2
      .pure (.const64 0x40#64) [],  -- %3
      .pure .add64 [1, 0],  -- %4
      .loadQ 0,  -- %5
      .pure (.allocaAddr 0 0) [],  -- %6
      .pure (.const64 0x310#64) [],  -- %7
      .pure .add64 [1, 0],  -- %8
      .load .X64 false true 0,  -- %9
      .pure (.allocaAddr 0 0) [],  -- %10
      .pure (.const64 0x8#64) [],  -- %11
      .pure .add64 [1, 0],  -- %12
      .load .X64 false true 0,  -- %13
      .pure (.allocaAddr 0 320) [],  -- %14
      .pure (.const64 0x28#64) [],  -- %15
      .pure .add64 [1, 0],  -- %16
      .storeQ 0 11,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %17
      .pure (.const64 0x178#64) [],  -- %18
      .pure .add64 [1, 0],  -- %19
      .store .X64 0 10  -- effect
    ],
    term := .condBr (.eqZero64 6) 15 [19, 18] 26 [6, 19, 18] }

def bug15TryDecrypt_ir_26 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 0) [],  -- %3
      .pure (.const64 0x18#64) [],  -- %4
      .pure .add64 [1, 0],  -- %5
      .load .X64 false true 0,  -- %6
      .pure (.const32 0x1#32) [],  -- %7
      .pure .zext32to64 [0],  -- %8
      .call 0 [2, 8, 0] 0  -- call (void)
    ],
    term := .jump 15 [7, 6] }

def bug15TryDecrypt_ir_27 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

def bug15TryDecrypt_ir_30 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

def bug15TryDecryptIrOverrides : List (Nat × BasicBlock) := [
  (0, bug15TryDecrypt_ir_0), (1, bug15TryDecrypt_ir_1),
  (2, bug15TryDecrypt_ir_2), (3, bug15TryDecrypt_ir_3),
  (4, bug15TryDecrypt_ir_4), (5, bug15TryDecrypt_ir_5),
  (6, bug15TryDecrypt_ir_6), (7, bug15TryDecrypt_ir_7),
  (8, bug15TryDecrypt_ir_8), (9, bug15TryDecrypt_ir_9),
  (10, bug15TryDecrypt_ir_10), (11, bug15TryDecrypt_ir_11),
  (12, bug15TryDecrypt_ir_12), (13, bug15TryDecrypt_ir_13),
  (15, bug15TryDecrypt_ir_15), (18, bug15TryDecrypt_ir_18),
  (19, bug15TryDecrypt_ir_19), (20, bug15TryDecrypt_ir_20),
  (21, bug15TryDecrypt_ir_21), (22, bug15TryDecrypt_ir_22),
  (23, bug15TryDecrypt_ir_23), (24, bug15TryDecrypt_ir_24),
  (25, bug15TryDecrypt_ir_25), (26, bug15TryDecrypt_ir_26),
  (27, bug15TryDecrypt_ir_27), (30, bug15TryDecrypt_ir_30)
]

def bug15TryDecryptMachCFG : FnMachCFG :=
  { entry := 0
    symSigs := bug15TryDecryptSymSigs
    sretSyms := [1, 3, 4, 5, 6, 8, 10, 11, 12]
    blocks := bug15TryDecryptCompact.machBlocks }

def bug15TryDecryptIR : IRFn :=
  { name := "", entry := 0
    params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64]
    retTys := [], allocas := [1408]
    blocks := bug15TryDecryptCompact.irBlocks bug15TryDecryptIrOverrides }

private theorem bug15TryDecrypt_meta_ok :
    checkFnCertMeta bug15TryDecryptAtomRef bug15TryDecryptMachCFG bug15TryDecryptHints bug15TryDecryptIR
      bug15TryDecryptCompact.chunks bug15TryDecryptCompact.tailBytes bug15TryDecryptCompact.blockOffs = true := by
  decide +kernel

private theorem bug15TryDecrypt_mach_c0 :
    (((bug15TryDecryptCompact.blockOffs.zip bug15TryDecryptCompact.blocks).drop 0).take 16).all
      bug15TryDecryptCompact.checkMachEntry = true := by
  decide +kernel
private theorem bug15TryDecrypt_lift_c0 :
    ((((bug15TryDecryptCompact.blockOffs.zip bug15TryDecryptCompact.blocks).zipIdx 0).drop 0).take 16).all
      (bug15TryDecryptCompact.checkLiftEntryDirect bug15TryDecryptCompact.blockOffs bug15TryDecryptIrOverrides) = true := by
  decide +kernel
private theorem bug15TryDecrypt_mach_c1 :
    (((bug15TryDecryptCompact.blockOffs.zip bug15TryDecryptCompact.blocks).drop 16).take 16).all
      bug15TryDecryptCompact.checkMachEntry = true := by
  decide +kernel
private theorem bug15TryDecrypt_lift_c1 :
    ((((bug15TryDecryptCompact.blockOffs.zip bug15TryDecryptCompact.blocks).zipIdx 0).drop 16).take 16).all
      (bug15TryDecryptCompact.checkLiftEntryDirect bug15TryDecryptCompact.blockOffs bug15TryDecryptIrOverrides) = true := by
  decide +kernel
private theorem bug15TryDecrypt_mach_c2 :
    (((bug15TryDecryptCompact.blockOffs.zip bug15TryDecryptCompact.blocks).drop 32).take 16).all
      bug15TryDecryptCompact.checkMachEntry = true := by
  decide +kernel
private theorem bug15TryDecrypt_lift_c2 :
    ((((bug15TryDecryptCompact.blockOffs.zip bug15TryDecryptCompact.blocks).zipIdx 0).drop 32).take 16).all
      (bug15TryDecryptCompact.checkLiftEntryDirect bug15TryDecryptCompact.blockOffs bug15TryDecryptIrOverrides) = true := by
  decide +kernel

theorem bug15TryDecrypt_decompiled :
    checkFnDecompiled bug15TryDecryptAtomRef
      bug15TryDecryptMachCFG bug15TryDecryptHints bug15TryDecryptIR = true := by
  refine bug15TryDecryptCompact.checkFnDecompiled_ok_direct bug15TryDecryptIR bug15TryDecryptIrOverrides rfl bug15TryDecrypt_meta_ok
    (by decide) ?_ ?_ (by decide +kernel)
  · refine list_all_of_chunks _ _ 16 (by decide) fun k => ?_
    match k with
    | 0 => exact bug15TryDecrypt_mach_c0
    | 1 => exact bug15TryDecrypt_mach_c1
    | 2 => exact bug15TryDecrypt_mach_c2
    | _ + 3 =>
      have hlen : (bug15TryDecryptCompact.blockOffs.zip bug15TryDecryptCompact.blocks).length ≤ 48 := by decide
      rw [List.drop_eq_nil_of_le (by omega)]; rfl
  · refine list_all_of_chunks _ _ 16 (by decide) fun k => ?_
    match k with
    | 0 => exact bug15TryDecrypt_lift_c0
    | 1 => exact bug15TryDecrypt_lift_c1
    | 2 => exact bug15TryDecrypt_lift_c2
    | _ + 3 =>
      have hlen : ((bug15TryDecryptCompact.blockOffs.zip bug15TryDecryptCompact.blocks).zipIdx 0).length ≤ 48 := by decide
      rw [List.drop_eq_nil_of_le (by omega)]; rfl

theorem bug15TryDecrypt_all64 : bug15TryDecryptHints.allBlockIn64 = true := by
  decide +kernel

end BugInjection.Proofs.Computational.SynSkipKey.Bug15TryDecryptDecomp
