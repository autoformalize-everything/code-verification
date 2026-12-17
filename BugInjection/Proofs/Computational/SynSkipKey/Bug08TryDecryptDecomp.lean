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
# Compact VDec Decompilation for `bug08TryDecrypt`

Kernel-checked `checkFnDecompiled` certificate via `SynSkipKey.MutantVDecCompact`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace BugInjection.Proofs.Computational.SynSkipKey.Bug08TryDecryptDecomp

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift CryptoVerification.BugInjection.MutantAtoms
open BugInjection.Proofs.Computational.Tier1a.VDecCompact
open BugInjection.Proofs.Computational.SynSkipKey.MutantVDecCompact

def savedSlots_0 : List (Loc × SymVal) :=
  savedCalleeSlots 3 [.x29, .x30, .x28, .x27, .x26, .x25, .x24, .x23, .x22, .x21, .x20, .x19]
def symLocs_0 : List (Loc × SymVal) :=
  ([(.gpr 20#5, .entrySp (-1136)),
    (.gpr 23#5, .entrySp (-752)),
    (.gpr 25#5, .entrySp (-1056)),
    (.gpr 29#5, .entrySp (-96))]
    ++ savedSlots_0)
def symLocs_1 : List (Loc × SymVal) :=
  ([(.gpr 20#5, .entrySp (-1136)),
    (.gpr 23#5, .entrySp (-752)),
    (.gpr 29#5, .entrySp (-96))]
    ++ savedSlots_0)
def symLocs_2 : List (Loc × SymVal) :=
  ([(.gpr 20#5, .entrySp (-1136)),
    (.gpr 23#5, .entrySp (-752)),
    (.gpr 25#5, .entrySp (-1056)),
    (.gpr 26#5, .entrySp (-496)),
    (.gpr 28#5, .entrySp (-1400)),
    (.gpr 29#5, .entrySp (-96))]
    ++ savedSlots_0)

def bug08TryDecryptHints : FnHints :=
  { layout := {
      frameSize := 1456, maxCalleeStack := 0,
      regions := [
        .slot 0 0 8, .slot 1 8 8, .slot 2 16 8, .pad 24 4, .alloca 0 28 1332,
        .slot 3 1360 8, .slot 4 1368 8, .slot 5 1376 8, .slot 6 1384 8,
        .slot 7 1392 8, .slot 8 1400 8, .slot 9 1408 8, .slot 10 1416 8,
        .slot 11 1424 8, .slot 12 1432 8, .slot 13 1440 8, .slot 14 1448 8
      ] },
    blockIns := [
      mkBIn 0 allEntryCalleeGprs (g64 [0, 1, 2, 3, 4, 5, 6]),
      mkBIn (-1456) symLocs_1 (g64 [21, 27, 22, 26, 24, 19]),
      mkBIn (-1456) [] [],
      mkBIn (-1456) symLocs_1 (g64 [27, 21, 22, 26, 24, 19]),
      mkBIn (-1456) symLocs_1
        (g64 [9, 10, 8, 27, 21, 22, 26, 24, 19]),
      mkBIn (-1456) symLocs_1 (g64 [21, 1, 22, 26, 27, 24, 19]),
      mkBIn (-1456) symLocs_1 (g64 [8, 22, 26, 27, 24, 19, 21]),
      mkBIn (-1456) [] [],
      mkBIn (-1456) [] [],
      mkBIn (-1456) savedSlots_0 [],
      mkBIn (-1456)
        ([(.gpr 20#5, .entrySp (-1136)),
        (.gpr 23#5, .entrySp (-752)),
        (.gpr 25#5, .entrySp (-1056)),
        (.gpr 28#5, .entrySp (-1400)),
        (.gpr 29#5, .entrySp (-96))]
        ++ savedSlots_0)
        (g64 [27, 10, 22, 24, 19, 21]),
      mkBIn (-1456) [] [],
      mkBIn (-1456) symLocs_0 (g64 [27, 22, 24, 19, 21]),
      mkBIn (-1456) symLocs_0 (g64 [22, 24, 19, 21]),
      mkBIn (-1456) [] [],
      mkBIn (-1456) ([(.gpr 20#5, .entrySp (-1136))] ++ savedSlots_0)
        (g64 [19, 21]),
      mkBIn (-1456) symLocs_2 (g64 [22, 24, 19, 21]),
      mkBIn (-1456) symLocs_2 (g64 [22, 24, 19, 21]),
      mkBIn (-1456) [] [],
      mkBIn (-1456) [] [],
      mkBIn (-1456)
        ([(.gpr 8#5, .entrySp (-496)),
        (.gpr 20#5, .entrySp (-1136)),
        (.gpr 23#5, .entrySp (-752)),
        (.gpr 25#5, .entrySp (-1056)),
        (.gpr 29#5, .entrySp (-96))]
        ++ savedSlots_0)
        (g64 [28, 22, 27, 24, 19, 21]),
      mkBIn (-1456) symLocs_0
        [(.gpr 27#5, .i64), (.gpr 28#5, .i64), (.gpr 22#5, .i64), (.gpr 24#5, .i64), (.slot 2, .i64), (.gpr 26#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)],
      mkBIn (-1456) symLocs_0
        [(.gpr 22#5, .i64), (.gpr 24#5, .i64), (.slot 2, .i64), (.gpr 26#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)],
      mkBIn (-1456)
        ([(.gpr 20#5, .entrySp (-1136)),
        (.gpr 23#5, .entrySp (-752)),
        (.gpr 25#5, .entrySp (-1056)),
        (.gpr 27#5, .entrySp (-1400)),
        (.gpr 29#5, .entrySp (-96))]
        ++ savedSlots_0)
        [(.gpr 8#5, .i64), (.gpr 24#5, .i64), (.slot 2, .i64), (.gpr 26#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)],
      mkBIn (-1456) symLocs_1
        [(.gpr 8#5, .i64), (.gpr 22#5, .i64), (.slot 1, .i64), (.gpr 24#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)],
      mkBIn (-1456)
        ([(.gpr 20#5, .entrySp (-1136)),
        (.gpr 23#5, .entrySp (-752)),
        (.gpr 25#5, .entrySp (-496)),
        (.gpr 29#5, .entrySp (-96))]
        ++ savedSlots_0)
        [(.gpr 22#5, .i64), (.slot 1, .i64), (.gpr 24#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)],
      mkBIn (-1456)
        ([(.gpr 20#5, .entrySp (-1136)),
        (.gpr 23#5, .entrySp (-752)),
        (.gpr 25#5, .entrySp (-496)),
        (.gpr 29#5, .entrySp (-96))]
        ++ savedSlots_0)
        [(.slot 1, .i64), (.gpr 24#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)],
      mkBIn (-1456)
        ([(.gpr 20#5, .entrySp (-1136)),
        (.gpr 23#5, .entrySp (-752))]
        ++ savedSlots_0)
        [(.gpr 1#5, .i64), (.slot 1, .i64), (.gpr 24#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)],
      mkBIn (-1456)
        ([(.gpr 20#5, .entrySp (-1136)),
        (.gpr 23#5, .entrySp (-752))]
        ++ savedSlots_0)
        [(.slot 1, .i64), (.gpr 24#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)],
      mkBIn (-1456) [] [],
      mkBIn (-1456) symLocs_2 (g64 [24, 22, 19, 21]),
      mkBIn (-1456)
        ([(.gpr 0#5, .entrySp (-160)),
        (.gpr 8#5, .entrySp (-336)),
        (.gpr 20#5, .entrySp (-1136)),
        (.gpr 23#5, .entrySp (-752)),
        (.gpr 24#5, .entrySp (-336)),
        (.gpr 25#5, .entrySp (-1056)),
        (.gpr 26#5, .entrySp (-496)),
        (.gpr 28#5, .entrySp (-1400)),
        (.gpr 29#5, .entrySp (-96))]
        ++ savedSlots_0)
        (g64 [22, 27, 19, 21]),
      mkBIn (-1456) [] [],
      mkBIn (-1456) [] [],
      mkBIn (-1456) [] [],
      mkBIn (-1456) symLocs_2 (g64 [22, 27, 19, 21]),
      mkBIn (-1456) [] [],
      mkBIn (-1456) [] [],
      mkBIn (-1456) [] [],
      mkBIn (-1456) symLocs_0 (g64 [0, 24, 28, 27, 22, 19, 21]),
      mkBIn (-1456) symLocs_0
        [(.gpr 0#5, .i64), (.gpr 28#5, .i64), (.slot 2, .i32), (.slot 1, .i64), (.gpr 27#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)],
      mkBIn (-1456) symLocs_0
        [(.gpr 26#5, .i64), (.gpr 28#5, .i64), (.gpr 0#5, .i64), (.slot 2, .i32), (.slot 1, .i64), (.gpr 27#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)],
      mkBIn (-1456) [] [],
      mkBIn (-1456) [] [],
      mkBIn (-1456) symLocs_0
        [(.gpr 28#5, .i64), (.gpr 24#5, .i64), (.slot 2, .i32), (.slot 1, .i64), (.gpr 27#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)],
      mkBIn (-1456) symLocs_0
        [(.gpr 26#5, .i64), (.gpr 28#5, .i64), (.gpr 24#5, .i64), (.slot 2, .i32), (.slot 1, .i64), (.gpr 27#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)],
      mkBIn (-1456) symLocs_0
        [(.gpr 26#5, .i64), (.gpr 28#5, .i64), (.gpr 24#5, .i64), (.slot 2, .i32), (.slot 1, .i64), (.gpr 27#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)],
      mkBIn (-1456)
        ([(.gpr 20#5, .entrySp (-1136)),
        (.gpr 23#5, .entrySp (-752)),
        (.gpr 25#5, .entrySp (-1056)),
        (.gpr 26#5, .entrySp (-1400)),
        (.gpr 29#5, .entrySp (-96))]
        ++ savedSlots_0)
        [(.slot 1, .i64), (.gpr 28#5, .i64), (.slot 2, .i32), (.gpr 27#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)],
      mkBIn (-1456)
        ([(.gpr 20#5, .entrySp (-1136)),
        (.gpr 23#5, .entrySp (-752)),
        (.gpr 25#5, .entrySp (-1056)),
        (.gpr 26#5, .entrySp (-1400)),
        (.gpr 29#5, .entrySp (-96))]
        ++ savedSlots_0)
        [(.slot 2, .i32), (.gpr 10#5, .i64), (.gpr 27#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)],
      mkBIn (-1456) [] []
    ],
    retRegs := [] }

def bug08TryDecryptBlocks : List MutantBlock := [
  mb 96, mb 76, mbUnreach, mbGap 180 48, mbFall 84, mb 44,
  mb 168, mbUnreach, mbUnreach 176, mbGap 16 32, mb 40,
  mbUnreach, mbGap 20 80, mb 60, mbUnreach, mbGap 52 72, mb 12,
  mb 64, mbUnreach, mbUnreach 40, mbGap 16 56, mbFall 16, mb 36,
  mb 152, mb 8, mb 44, mb 24, mbFall 12, mb 36, mbUnreach,
  mbGap 24 152 false, mb 52, mbUnreach, mbUnreach 44,
  mbUnreach 92, mbGap 52 84, mbUnreach, mbUnreach 4,
  mbUnreach 12, mbGap 200 12, mb 28, mb 20, mbUnreach,
  mbUnreach 88, mbGap 4 28, mbFall 8, mb 72, mbFall 20, mb 84,
  mbUnreach 152
]

abbrev bug08TryDecryptAtomRef : CodeAtom :=
  rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom

abbrev bug08TryDecryptSymSigs : List (TargetRef × Nat × Nat) := [
  (.sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false,
    2, 1), (.sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, 3, 0), (.sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, 0, 0), (.sym "_RNvCs9vWyNfiRYgx_4spqr4recv" false, 2, 0), (.sym "_RNvMNtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB2_11IdentityKey15is_same_account" false, 4, 1), (.sym "_RNvMNtNtCsam87zzszM7h_14libsignal_core5curve10curve25519NtB2_10PrivateKey23derive_public_key_bytes" false, 1, 0), (.sym "_RNvMs0_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtNtNtB7_7ratchet4keys8ChainKey5to_pb" false, 1, 0), (.sym "_RNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_key" false, 7, 0), (.sym "_RNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState23find_receiver_chain_key" false, 2, 0), (.sym "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState18local_identity_key" false, 1, 0), (.sym "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState19remote_identity_key" false, 1, 0), (.sym "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState36clear_unacknowledged_pre_key_message" false, 1, 1), (.sym "_RNvMs2_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB5_7RootKey12create_chain" false, 3, 0), (.sym "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serialize" false, 1, 2), (.sym "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainE8grow_oneBU_" false, 1, 0), (.sym "_RNvMs_NtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB4_13TripleRatchet18from_session_state" false, 2, 0), (.sym "_RNvMs_NtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB4_13TripleRatchet22apply_to_session_state" false, 2, 0), (.sym "_RNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage25verify_mac_with_addresses" false, 7, 0), (.sym "_RNvMs_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB4_19MessageKeyGenerator13generate_keys" false, 2, 0), (.sym "_RNvNtCs9gJywVhUl3q_13signal_crypto7aes_cbc19aes_256_cbc_decrypt" false, 6, 0), (.sym "_RNvXsa_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_12StaticSecretNtNtNtCs2kXltWtc1W_4core3ops4drop4Drop4drop" false, 1, 0), (.sym "_RNvXsm_NtCsam87zzszM7h_14libsignal_core7addressNtB5_15ProtocolAddressNtNtCs2kXltWtc1W_4core3fmt7Display3fmt" false, 2, 1), (.sym "memcpy" false, 3, 1), (.sym "signal_session_coins_fill" false, 2, 0), (.sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, 0, 0), (.atom rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtCsaH01afIOROt_18libsignal_protocol5state7session19InvalidSessionErrorNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtomId 0, 0, 0), (.atom libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst16_off70AtomId 0, 0, 0), (.atom libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst16_off80AtomId 0, 0, 0), (.atom str1_1_off64dAtomId 0, 0, 0), (.atom libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst8_off18AtomId 0, 0, 0), (.atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_37AtomId 0, 0, 0), (.atom str1_1_off289AtomId 0, 0, 0), (.atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_159AtomId 0, 0, 0), (.atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_99AtomId 0, 0, 0), (.atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_19AtomId 0, 0, 0), (.sym "_RNvXsc_Cs9vWyNfiRYgx_4spqrNtB5_5ErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmt" false, 0, 0), (.atom str1_1_off573AtomId 0, 0, 0), (.atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_20AtomId 0, 0, 0), (.atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_83AtomId 0, 0, 0), (.atom rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtomId 0, 0, 0), (.atom str1_1_off21aAtomId 0, 0, 0), (.sym "_RNvXs1_NvNtCsaH01afIOROt_18libsignal_protocol18session_management1__NtB7_17CurrentOrPreviousNtNtCs2kXltWtc1W_4core3fmt7Display3fmt" false, 0, 0), (.atom str1_1_off1c6AtomId 0, 0, 0), (.atom rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtCsam87zzszM7h_14libsignal_core7address15ProtocolAddressNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtomId 0, 0, 0), (.atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_24AtomId 0, 0, 0), (.atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_23AtomId 0, 0, 0), (.atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_25AtomId 0, 0, 0)
]

def bug08TryDecryptCompact : MutantCompactFn :=
  { atom := bug08TryDecryptAtomRef
    symSigs := bug08TryDecryptSymSigs
    sretSyms := [3, 5, 6, 7, 8, 9, 10, 12, 15, 17, 18, 19]
    blocks := bug08TryDecryptBlocks
    hints := bug08TryDecryptHints }

def bug08TryDecrypt_ir_0 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [0, 7],  -- %8
      .pure (.const64 0x0#64) [],  -- %9
      .pure .or64 [0, 8],  -- %10
      .pure (.const64 0x0#64) [],  -- %11
      .pure (.const32 0x0#32) [],  -- %12
      .pure .trunc64to32 [6],  -- %13
      .pure .or32 [1, 0],  -- %14
      .pure (.const32 0x0#32) [],  -- %15
      .pure .trunc64to32 [10],  -- %16
      .pure .or32 [1, 0],  -- %17
      .pure (.const64 0x0#64) [],  -- %18
      .pure .or64 [0, 14],  -- %19
      .pure (.const64 0x0#64) [],  -- %20
      .pure .or64 [0, 17],  -- %21
      .pure (.allocaAddr 0 20) [],  -- %22
      .store .X64 0 20,  -- effect
      .pure (.const64 0x0#64) [],  -- %23
      .pure .or64 [0, 22],  -- %24
      .pure (.allocaAddr 0 372) [],  -- %25
      .call 9 [0, 15] 0,  -- call (void)
      .pure (.allocaAddr 0 372) [],  -- %26
      .load .B8 false false 0,  -- %27
      .pure (.const32 0x1#32) [],  -- %28
      .pure .sub32 [1, 0],  -- %29
      .pure .subFlags32 [2, 1],  -- %30
      .pure .zext32to64 [16],  -- %31
      .pure .zext32to64 [14]  -- %32
    ],
    term := .condBr (.flags .EQ 2) 2 [] 1 [8, 11, 13, 1, 0, 24] }

def bug08TryDecrypt_ir_1 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 292) [],  -- %6
      .pure (.const64 0x51#64) [],  -- %7
      .pure .add64 [1, 0],  -- %8
      .load .W32 false false 0,  -- %9
      .pure (.allocaAddr 0 376) [],  -- %10
      .load .W32 false false 0,  -- %11
      .pure (.const64 0x0#64) [],  -- %12
      .pure .or64 [0, 12],  -- %13
      .pure (.allocaAddr 0 388) [],  -- %14
      .loadPair64 0,  -- %15..%16
      .pure (.allocaAddr 0 740) [],  -- %17
      .store .W32 0 8,  -- effect
      .pure (.allocaAddr 0 404) [],  -- %18
      .load .B8 false false 0,  -- %19
      .pure (.allocaAddr 0 676) [],  -- %20
      .pure (.const64 0x43#64) [],  -- %21
      .pure .add64 [1, 0],  -- %22
      .store .W32 0 11,  -- effect
      .pure (.allocaAddr 0 380) [],  -- %23
      .load .X64 false true 0,  -- %24
      .pure (.allocaAddr 0 1332) [],  -- %25
      .pure (.const64 0xffffffffffffff18#64) [],  -- %26
      .pure .add64 [1, 0],  -- %27
      .store .B8 0 8,  -- effect
      .pure (.allocaAddr 0 771) [],  -- %28
      .store .B8 0 9,  -- effect
      .pure (.allocaAddr 0 1332) [],  -- %29
      .pure (.const64 0xffffffffffffff10#64) [],  -- %30
      .pure .add64 [1, 0],  -- %31
      .store .X64 0 15,  -- effect
      .pure (.allocaAddr 0 676) [],  -- %32
      .pure (.const64 0x47#64) [],  -- %33
      .pure .add64 [1, 0],  -- %34
      .store .X64 0 10,  -- effect
      .pure (.allocaAddr 0 676) [],  -- %35
      .pure (.const64 0x4f#64) [],  -- %36
      .pure .add64 [1, 0],  -- %37
      .store .X64 0 22,  -- effect
      .pure (.allocaAddr 0 676) [],  -- %38
      .pure (.const64 0x57#64) [],  -- %39
      .pure .add64 [1, 0],  -- %40
      .store .X64 0 24,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %41
      .call 10 [0, 28] 0,  -- call (void)
      .pure (.allocaAddr 0 372) [],  -- %42
      .load .B8 false false 0,  -- %43
      .pure (.const32 0x1#32) [],  -- %44
      .pure .sub32 [1, 0],  -- %45
      .pure .subFlags32 [2, 1]  -- %46
    ],
    term := .condBr (.flags .NE 0) 3 [45, 46, 44, 43, 42, 41] 2 [] }

def bug08TryDecrypt_ir_3 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 292) [],  -- %6
      .pure (.const64 0x52#64) [],  -- %7
      .pure .add64 [1, 0],  -- %8
      .load .W32 false false 0,  -- %9
      .pure (.allocaAddr 0 378) [],  -- %10
      .load .H16 false false 0,  -- %11
      .pure (.allocaAddr 0 373) [],  -- %12
      .load .B8 false false 0,  -- %13
      .pure (.allocaAddr 0 292) [],  -- %14
      .pure (.const64 0x69#64) [],  -- %15
      .pure .add64 [1, 0],  -- %16
      .load .X64 false true 0,  -- %17
      .pure (.allocaAddr 0 405) [],  -- %18
      .load .B8 false false 0,  -- %19
      .pure (.allocaAddr 0 396) [],  -- %20
      .load .B8 false false 0,  -- %21
      .pure (.allocaAddr 0 692) [],  -- %22
      .store .W32 0 13,  -- effect
      .pure (.allocaAddr 0 696) [],  -- %23
      .store .H16 0 12,  -- effect
      .pure (.allocaAddr 0 380) [],  -- %24
      .loadPair64 0,  -- %25..%26
      .pure (.allocaAddr 0 932) [],  -- %27
      .store .X64 0 10,  -- effect
      .pure (.allocaAddr 0 940) [],  -- %28
      .store .B8 0 9,  -- effect
      .pure .zext32to64 [15],  -- %29
      .pure .zext32to64 [8]  -- %30
    ],
    term := .condBr (.bitZero64 1 0) 19 [] 4 [4, 0, 5, 30, 29, 28, 27, 26, 25] }

def bug08TryDecrypt_ir_4 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 692) [],  -- %9
      .load .W32 false false 0,  -- %10
      .pure (.allocaAddr 0 380) [],  -- %11
      .pure .trunc64to32 [11],  -- %12
      .store .B8 1 0,  -- effect
      .pure (.extr64 8) [11, 12],  -- %13
      .pure (.allocaAddr 0 372) [],  -- %14
      .store .X64 0 12,  -- effect
      .pure (.allocaAddr 0 696) [],  -- %15
      .load .H16 false false 0,  -- %16
      .pure (.allocaAddr 0 20) [],  -- %17
      .load .X64 false true 0,  -- %18
      .pure (.allocaAddr 0 28) [],  -- %19
      .store .W32 0 9,  -- effect
      .pure (.allocaAddr 0 292) [],  -- %20
      .pure (.const64 0x51#64) [],  -- %21
      .pure .add64 [1, 0],  -- %22
      .load .X64 false true 0,  -- %23
      .pure (.allocaAddr 0 34) [],  -- %24
      .pure .trunc64to32 [22],  -- %25
      .store .B8 1 0,  -- effect
      .pure (.const64 0x0#64) [],  -- %26
      .pure .or64 [0, 23],  -- %27
      .pure (.allocaAddr 0 932) [],  -- %28
      .load .X64 false true 0,  -- %29
      .pure (.allocaAddr 0 43) [],  -- %30
      .store .X64 0 17,  -- effect
      .pure (.allocaAddr 0 940) [],  -- %31
      .load .B8 false false 0,  -- %32
      .pure (.allocaAddr 0 32) [],  -- %33
      .store .H16 0 17,  -- effect
      .pure (.allocaAddr 0 35) [],  -- %34
      .store .X64 0 11,  -- effect
      .pure (.allocaAddr 0 51) [],  -- %35
      .store .X64 0 6,  -- effect
      .pure (.allocaAddr 0 59) [],  -- %36
      .store .B8 0 4,  -- effect
      .pure (.allocaAddr 0 740) [],  -- %37
      .pure (.allocaAddr 0 28) [],  -- %38
      .call 4 [1, 11, 0, 20] 1,  -- %39
      .pure (.const32 0x0#32) [],  -- %40
      .pure .trunc64to32 [1],  -- %41
      .pure .or32 [1, 0],  -- %42
      .pure .zext32to64 [0]  -- %43
    ],
    term := .jump 5 [39, 0, 38, 37, 40, 36, 35] }

def bug08TryDecrypt_ir_5 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [0, 7],  -- %8
      .pure (.allocaAddr 0 372) [],  -- %9
      .call 15 [0, 1, 8] 0,  -- call (void)
      .pure (.allocaAddr 0 372) [],  -- %10
      .load .X64 false true 0,  -- %11
      .pure (.allocaAddr 0 292) [],  -- %12
      .pure (.const64 0x58#64) [],  -- %13
      .pure .add64 [1, 0],  -- %14
      .loadQ 0,  -- %15
      .pure (.allocaAddr 0 292) [],  -- %16
      .pure (.const64 0x68#64) [],  -- %17
      .pure .add64 [1, 0],  -- %18
      .loadQ 0,  -- %19
      .pure (.allocaAddr 0 292) [],  -- %20
      .pure (.const64 0x78#64) [],  -- %21
      .pure .add64 [1, 0],  -- %22
      .loadQ 0,  -- %23
      .pure (.const64 0x1#64) [],  -- %24
      .pure .add64 [13, 0],  -- %25
      .pure .addFlags64 [14, 1],  -- %26
      .pure (.allocaAddr 0 676) [],  -- %27
      .pure (.const64 0x40#64) [],  -- %28
      .pure .add64 [1, 0],  -- %29
      .storePairQ 0 14 10,  -- effect
      .pure (.allocaAddr 0 676) [],  -- %30
      .pure (.const64 0x60#64) [],  -- %31
      .pure .add64 [1, 0],  -- %32
      .storeQ 0 9  -- effect
    ],
    term := .condBr (.flags .EQ 6) 8 [] 6 [21, 30, 29, 28, 27, 26, 32] }

def bug08TryDecrypt_ir_6 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 28) [],  -- %7
      .store .X64 0 7,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %8
      .pure (.const64 0xc8#64) [],  -- %9
      .pure .add64 [1, 0],  -- %10
      .loadQ 0,  -- %11
      .pure (.allocaAddr 0 372) [],  -- %12
      .pure (.const64 0xd8#64) [],  -- %13
      .pure .add64 [1, 0],  -- %14
      .loadQ 0,  -- %15
      .pure (.allocaAddr 0 20) [],  -- %16
      .load .X64 false true 0,  -- %17
      .pure (.allocaAddr 0 372) [],  -- %18
      .pure (.const64 0x38#64) [],  -- %19
      .pure .add64 [1, 0],  -- %20
      .loadQ 0,  -- %21
      .pure (.const64 0x38#64) [],  -- %22
      .pure .add64 [21, 0],  -- %23
      .pure (.allocaAddr 0 28) [],  -- %24
      .pure (.const64 0xc8#64) [],  -- %25
      .pure .add64 [1, 0],  -- %26
      .storeQ 0 15,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %27
      .pure (.const64 0xe8#64) [],  -- %28
      .pure .add64 [1, 0],  -- %29
      .loadQ 0,  -- %30
      .pure (.allocaAddr 0 28) [],  -- %31
      .pure (.const64 0xd8#64) [],  -- %32
      .pure .add64 [1, 0],  -- %33
      .storeQ 0 18,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %34
      .pure (.const64 0xf8#64) [],  -- %35
      .pure .add64 [1, 0],  -- %36
      .loadQ 0,  -- %37
      .pure (.allocaAddr 0 28) [],  -- %38
      .pure (.const64 0xe8#64) [],  -- %39
      .pure .add64 [1, 0],  -- %40
      .storeQ 0 10,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %41
      .pure (.const64 0x88#64) [],  -- %42
      .pure .add64 [1, 0],  -- %43
      .loadQ 0,  -- %44
      .pure (.allocaAddr 0 28) [],  -- %45
      .pure (.const64 0xf8#64) [],  -- %46
      .pure .add64 [1, 0],  -- %47
      .storeQ 0 10,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %48
      .pure (.const64 0x98#64) [],  -- %49
      .pure .add64 [1, 0],  -- %50
      .loadQ 0,  -- %51
      .pure (.allocaAddr 0 28) [],  -- %52
      .pure (.const64 0x88#64) [],  -- %53
      .pure .add64 [1, 0],  -- %54
      .storeQ 0 10,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %55
      .pure (.const64 0xa8#64) [],  -- %56
      .pure .add64 [1, 0],  -- %57
      .loadQ 0,  -- %58
      .pure (.allocaAddr 0 28) [],  -- %59
      .pure (.const64 0x98#64) [],  -- %60
      .pure .add64 [1, 0],  -- %61
      .storeQ 0 10,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %62
      .pure (.const64 0xb8#64) [],  -- %63
      .pure .add64 [1, 0],  -- %64
      .loadQ 0,  -- %65
      .pure (.allocaAddr 0 28) [],  -- %66
      .pure (.const64 0xa8#64) [],  -- %67
      .pure .add64 [1, 0],  -- %68
      .storeQ 0 10,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %69
      .pure (.const64 0x48#64) [],  -- %70
      .pure .add64 [1, 0],  -- %71
      .loadQ 0,  -- %72
      .pure (.allocaAddr 0 28) [],  -- %73
      .pure (.const64 0xb8#64) [],  -- %74
      .pure .add64 [1, 0],  -- %75
      .storeQ 0 10,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %76
      .pure (.const64 0x58#64) [],  -- %77
      .pure .add64 [1, 0],  -- %78
      .loadQ 0,  -- %79
      .pure (.allocaAddr 0 644) [],  -- %80
      .store .X64 0 63,  -- effect
      .pure (.const64 0x68#64) [],  -- %81
      .pure .add64 [80, 0],  -- %82
      .load .W32 false false 0,  -- %83
      .pure (.allocaAddr 0 100) [],  -- %84
      .storePairQ 0 12 5,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %85
      .pure (.const64 0x68#64) [],  -- %86
      .pure .add64 [1, 0],  -- %87
      .loadQ 0,  -- %88
      .pure (.allocaAddr 0 372) [],  -- %89
      .pure (.const64 0x78#64) [],  -- %90
      .pure .add64 [1, 0],  -- %91
      .loadQ 0,  -- %92
      .pure (.allocaAddr 0 12) [],  -- %93
      .store .W32 0 10,  -- effect
      .pure (.allocaAddr 0 132) [],  -- %94
      .storePairQ 0 6 2,  -- effect
      .pure (.allocaAddr 0 676) [],  -- %95
      .pure (.const64 0x40#64) [],  -- %96
      .pure .add64 [1, 0],  -- %97
      .loadPairQ 0,  -- %98..%99
      .pure (.allocaAddr 0 656) [],  -- %100
      .pure .trunc64to32 [98],  -- %101
      .store .B8 1 0,  -- effect
      .pure (.allocaAddr 0 36) [],  -- %102
      .storePairQ 0 4 3,  -- effect
      .pure (.allocaAddr 0 676) [],  -- %103
      .pure (.const64 0x60#64) [],  -- %104
      .pure .add64 [1, 0],  -- %105
      .loadQ 0,  -- %106
      .pure (.allocaAddr 0 68) [],  -- %107
      .storePairQ 0 1 86,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %108
      .pure (.allocaAddr 0 28) [],  -- %109
      .call 8 [1, 0, 86] 0,  -- call (void)
      .pure (.allocaAddr 0 372) [],  -- %110
      .load .W32 false false 0,  -- %111
      .pure (.const32 0x2#32) [],  -- %112
      .pure .sub32 [1, 0],  -- %113
      .pure .subFlags32 [2, 1],  -- %114
      .pure .zext32to64 [3]  -- %115
    ],
    term := .condBr (.flags .NE 1) 10 [112, 0, 114, 111, 110, 109] 7 [] }

def bug08TryDecrypt_ir_9 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .ret [] }

def bug08TryDecrypt_ir_10 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 4) [],  -- %6
      .store .X64 0 6,  -- effect
      .pure (.allocaAddr 0 376) [],  -- %7
      .load .W32 false false 0,  -- %8
      .pure (.allocaAddr 0 380) [],  -- %9
      .load .X64 false true 0,  -- %10
      .pure (.allocaAddr 0 372) [],  -- %11
      .pure (.const64 0x18#64) [],  -- %12
      .pure .add64 [1, 0],  -- %13
      .loadQ 0,  -- %14
      .pure .trunc64to32 [13],  -- %15
      .pure (.const32 0x1#32) [],  -- %16
      .pure .sub32 [1, 0],  -- %17
      .pure .subFlags32 [2, 1],  -- %18
      .pure (.allocaAddr 0 388) [],  -- %19
      .load .W32 false false 0,  -- %20
      .pure (.allocaAddr 0 392) [],  -- %21
      .load .W32 false false 0,  -- %22
      .pure (.allocaAddr 0 932) [],  -- %23
      .pure (.const64 0x50#64) [],  -- %24
      .pure .add64 [1, 0],  -- %25
      .storeQ 0 11  -- effect
    ],
    term := .condBr (.flags .NE 7) 16 [23, 22, 21, 20] 11 [] }

def bug08TryDecrypt_ir_12 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x1#32) [],  -- %5
      .pure (.allocaAddr 0 676) [],  -- %6
      .loadQ 0,  -- %7
      .pure (.allocaAddr 0 372) [],  -- %8
      .pure (.const64 0x120#64) [],  -- %9
      .pure .add64 [1, 0],  -- %10
      .loadQ 0,  -- %11
      .pure (.allocaAddr 0 1332) [],  -- %12
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %13
      .pure .add64 [1, 0],  -- %14
      .pure (.const64 0x0#64) [],  -- %15
      .pure .zext32to64 [10],  -- %16
      .storePair64 2 1 0,  -- effect
      .pure (.const32 0x20#32) [],  -- %17
      .pure (.allocaAddr 0 20) [],  -- %18
      .load .X64 false true 0,  -- %19
      .pure (.const32 0xffff#32) [],  -- %20
      .pure .and32 [3, 0],  -- %21
      .pure (.const32 0x60000000#32) [],  -- %22
      .pure .or32 [1, 0],  -- %23
      .pure (.symAddr 32 0) [],  -- %24
      .pure (.allocaAddr 0 948) [],  -- %25
      .pure .zext32to64 [2],  -- %26
      .store .X64 1 0,  -- effect
      .pure (.allocaAddr 0 708) [],  -- %27
      .pure .trunc64to32 [27],  -- %28
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 676) [],  -- %29
      .pure (.const64 0x10#64) [],  -- %30
      .pure .add64 [1, 0],  -- %31
      .storeQ 0 24,  -- effect
      .pure (.allocaAddr 0 676) [],  -- %32
      .pure (.const64 0x24#64) [],  -- %33
      .pure .add64 [1, 0],  -- %34
      .storeQ 0 23,  -- effect
      .pure (.allocaAddr 0 1332) [],  -- %35
      .pure (.const64 0xffffffffffffffd0#64) [],  -- %36
      .pure .add64 [1, 0],  -- %37
      .pure (.const64 0x0#64) [],  -- %38
      .store .X64 1 0,  -- effect
      .pure (.allocaAddr 0 932) [],  -- %39
      .pure (.allocaAddr 0 1268) [],  -- %40
      .store .X64 1 0,  -- effect
      .pure (.allocaAddr 0 940) [],  -- %41
      .store .X64 0 17,  -- effect
      .pure (.allocaAddr 0 932) [],  -- %42
      .call 21 [23, 0] 1,  -- %43
      .pure .trunc64to32 [0]  -- %44
    ],
    term := .condBr (.neZero32 0) 49 [] 13 [43, 42, 41, 40] }

def bug08TryDecrypt_ir_13 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 1332) [],  -- %4
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %5
      .pure .add64 [1, 0],  -- %6
      .loadPair64 0,  -- %7..%8
      .pure (.allocaAddr 0 1332) [],  -- %9
      .pure (.const64 0xffffffffffffffd0#64) [],  -- %10
      .pure .add64 [1, 0],  -- %11
      .load .X64 false true 0,  -- %12
      .pure (.allocaAddr 0 12) [],  -- %13
      .load .W32 false false 0,  -- %14
      .pure (.const64 0x38#64) [],  -- %15
      .pure .add64 [15, 0],  -- %16
      .pure (.const32 0x0#32) [],  -- %17
      .pure .trunc64to32 [16],  -- %18
      .pure .or32 [1, 0],  -- %19
      .pure (.const64 0x0#64) [],  -- %20
      .pure .or64 [0, 12],  -- %21
      .pure (.allocaAddr 0 0) [],  -- %22
      .pure .trunc64to32 [21],  -- %23
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %24
      .pure (.allocaAddr 0 28) [],  -- %25
      .pure (.allocaAddr 0 692) [],  -- %26
      .pure .zext32to64 [12],  -- %27
      .pure .zext32to64 [8],  -- %28
      .call 7 [4, 3, 12, 2, 1, 0, 7, 16] 0,  -- call (void)
      .pure (.allocaAddr 0 372) [],  -- %29
      .load .W32 false false 0,  -- %30
      .pure (.const32 0x2#32) [],  -- %31
      .pure .sub32 [1, 0],  -- %32
      .pure .subFlags32 [2, 1],  -- %33
      .pure .zext32to64 [3]  -- %34
    ],
    term := .condBr (.flags .NE 1) 20 [27, 34, 26, 0, 32, 31] 14 [] }

def bug08TryDecrypt_ir_15 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.allocaAddr 0 292) [],  -- %2
      .pure (.const64 0x28#64) [],  -- %3
      .pure .add64 [1, 0],  -- %4
      .loadQ 0,  -- %5
      .pure (.allocaAddr 0 348) [],  -- %6
      .load .X64 false true 0,  -- %7
      .pure (.const32 0x108#32) [],  -- %8
      .pure (.allocaAddr 0 292) [],  -- %9
      .storeQ 0 4,  -- effect
      .pure (.allocaAddr 0 308) [],  -- %10
      .store .X64 0 3,  -- effect
      .pure (.const64 0x8#64) [],  -- %11
      .pure .add64 [11, 0],  -- %12
      .storeQ 0 7,  -- effect
      .pure (.const64 0x18#64) [],  -- %13
      .pure .add64 [13, 0],  -- %14
      .store .X64 0 7,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %15
      .pure (.allocaAddr 0 28) [],  -- %16
      .pure .zext32to64 [8],  -- %17
      .call 22 [2, 1, 0] 1,  -- %18
      .pure (.const64 0x0#64) [],  -- %19
      .pure .or64 [0, 18],  -- %20
      .pure (.allocaAddr 0 372) [],  -- %21
      .call 16 [0, 1] 0,  -- call (void)
      .pure (.const64 0x0#64) [],  -- %22
      .pure .or64 [0, 21],  -- %23
      .call 11 [0] 1,  -- %24
      .pure (.const64 0xfffffffffffffffe#64) [],  -- %25
      .store .X64 25 0  -- effect
    ],
    term := .jump 9 [] }

def bug08TryDecrypt_ir_16 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 52) [],  -- %4
      .load .W32 false false 0,  -- %5
      .pure (.const32 0x1#32) [],  -- %6
      .pure .sub32 [1, 0],  -- %7
      .pure .subFlags32 [2, 1]  -- %8
    ],
    term := .condBr (.flags .NE 0) 29 [] 17 [8, 7, 6, 5] }

def bug08TryDecrypt_ir_17 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 88) [],  -- %4
      .loadQ 0,  -- %5
      .pure (.allocaAddr 0 104) [],  -- %6
      .loadQ 0,  -- %7
      .pure (.const128 0x0#128) [],  -- %8
      .pure (.allocaAddr 0 172) [],  -- %9
      .loadQ 0,  -- %10
      .pure (.allocaAddr 0 932) [],  -- %11
      .pure (.const64 0x60#64) [],  -- %12
      .pure .add64 [1, 0],  -- %13
      .storePairQ 0 8 6,  -- effect
      .pure (.allocaAddr 0 156) [],  -- %14
      .loadQ 0,  -- %15
      .pure (.const64 0x38#64) [],  -- %16
      .pure .add64 [16, 0],  -- %17
      .pure (.allocaAddr 0 932) [],  -- %18
      .pure (.const64 0x80#64) [],  -- %19
      .pure .add64 [1, 0],  -- %20
      .storePairQ 0 5 10,  -- effect
      .pure (.allocaAddr 0 156) [],  -- %21
      .storeQ 0 13,  -- effect
      .pure (.allocaAddr 0 172) [],  -- %22
      .storeQ 0 14,  -- effect
      .pure (.allocaAddr 0 740) [],  -- %23
      .pure (.allocaAddr 0 1060) [],  -- %24
      .pure (.allocaAddr 0 1028) [],  -- %25
      .call 12 [2, 1, 8, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 740) [],  -- %26
      .load .W32 false false 0,  -- %27
      .pure .zext32to64 [0]  -- %28
    ],
    term := .condBr (.bitZero64 0 0) 30 [27, 28, 26, 25] 18 [] }

def bug08TryDecrypt_ir_20 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 372) [],  -- %6
      .pure (.const64 0x38#64) [],  -- %7
      .pure .add64 [1, 0],  -- %8
      .loadQ 0,  -- %9
      .pure (.allocaAddr 0 380) [],  -- %10
      .loadPair64 0,  -- %11..%12
      .pure (.allocaAddr 0 372) [],  -- %13
      .pure (.const64 0x18#64) [],  -- %14
      .pure .add64 [1, 0],  -- %15
      .loadQ 0,  -- %16
      .pure (.allocaAddr 0 372) [],  -- %17
      .pure (.const64 0x28#64) [],  -- %18
      .pure .add64 [1, 0],  -- %19
      .loadQ 0,  -- %20
      .pure (.allocaAddr 0 372) [],  -- %21
      .pure (.const64 0x48#64) [],  -- %22
      .pure .add64 [1, 0],  -- %23
      .loadQ 0,  -- %24
      .pure (.allocaAddr 0 376) [],  -- %25
      .load .W32 false false 0,  -- %26
      .pure (.allocaAddr 0 932) [],  -- %27
      .pure (.const64 0xc0#64) [],  -- %28
      .pure .add64 [1, 0],  -- %29
      .storeQ 0 20,  -- effect
      .pure (.allocaAddr 0 676) [],  -- %30
      .pure (.const64 0x40#64) [],  -- %31
      .pure .add64 [1, 0],  -- %32
      .storePairQ 0 16 12,  -- effect
      .pure (.allocaAddr 0 932) [],  -- %33
      .pure (.const64 0xd0#64) [],  -- %34
      .pure .add64 [1, 0],  -- %35
      .storeQ 0 11,  -- effect
      .pure (.allocaAddr 0 12) [],  -- %36
      .store .X64 0 25,  -- effect
      .pure (.allocaAddr 0 932) [],  -- %37
      .pure (.const64 0xa0#64) [],  -- %38
      .pure .add64 [1, 0],  -- %39
      .storePairQ 0 23 19,  -- effect
      .pure .zext32to64 [13],  -- %40
      .pure .zext32to64 [14]  -- %41
    ],
    term := .condBr (.eqZero64 41) 22 [40, 38, 29, 1, 37, 36] 21 [39, 41, 40, 38, 29, 0, 37, 36] }

def bug08TryDecrypt_ir_21 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %8
      .pure .or64 [0, 8],  -- %9
      .pure (.const64 0x0#64) [],  -- %10
      .pure .or64 [0, 9],  -- %11
      .pure (.const32 0x1#32) [],  -- %12
      .pure .zext32to64 [0],  -- %13
      .call 1 [4, 2, 0] 0  -- call (void)
    ],
    term := .jump 22 [11, 10, 9, 8, 7, 6] }

def bug08TryDecrypt_ir_22 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %6
      .pure .or64 [0, 6],  -- %7
      .pure (.allocaAddr 0 740) [],  -- %8
      .pure (.allocaAddr 0 204) [],  -- %9
      .call 3 [1, 0, 2] 0,  -- call (void)
      .pure (.allocaAddr 0 740) [],  -- %10
      .load .X64 false true 0,  -- %11
      .pure (.const64 0x1#64) [],  -- %12
      .pure .add64 [1, 0],  -- %13
      .pure .addFlags64 [2, 1]  -- %14
    ],
    term := .condBr (.flags .EQ 0) 33 [] 23 [3, 13, 12, 11, 14, 10, 9] }

def bug08TryDecrypt_ir_23 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 676) [],  -- %7
      .pure (.const64 0x58#64) [],  -- %8
      .pure .add64 [1, 0],  -- %9
      .loadQ 0,  -- %10
      .pure (.allocaAddr 0 780) [],  -- %11
      .load .X64 false true 0,  -- %12
      .pure (.allocaAddr 0 12) [],  -- %13
      .load .X64 false true 0,  -- %14
      .pure (.allocaAddr 0 932) [],  -- %15
      .pure (.const64 0x30#64) [],  -- %16
      .pure .add64 [1, 0],  -- %17
      .storeQ 0 7,  -- effect
      .pure (.allocaAddr 0 932) [],  -- %18
      .pure (.const64 0xa0#64) [],  -- %19
      .pure .add64 [1, 0],  -- %20
      .loadPairQ 0,  -- %21..%22
      .pure (.allocaAddr 0 996) [],  -- %23
      .store .X64 0 11,  -- effect
      .pure (.allocaAddr 0 748) [],  -- %24
      .load .X64 false true 0,  -- %25
      .pure (.allocaAddr 0 372) [],  -- %26
      .pure .trunc64to32 [25],  -- %27
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 756) [],  -- %28
      .load .X64 false true 0,  -- %29
      .pure (.allocaAddr 0 372) [],  -- %30
      .pure (.const64 0x18#64) [],  -- %31
      .pure .add64 [1, 0],  -- %32
      .storeQ 0 11,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %33
      .pure (.const64 0x28#64) [],  -- %34
      .pure .add64 [1, 0],  -- %35
      .storeQ 0 13,  -- effect
      .pure (.allocaAddr 0 932) [],  -- %36
      .pure (.const64 0xc0#64) [],  -- %37
      .pure .add64 [1, 0],  -- %38
      .loadPairQ 0,  -- %39..%40
      .pure (.allocaAddr 0 12) [],  -- %41
      .store .X64 0 16,  -- effect
      .pure (.allocaAddr 0 376) [],  -- %42
      .pure .trunc64to32 [39],  -- %43
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 380) [],  -- %44
      .storePair64 0 30 42,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %45
      .pure (.const64 0x38#64) [],  -- %46
      .pure .add64 [1, 0],  -- %47
      .storeQ 0 8,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %48
      .pure (.const64 0x48#64) [],  -- %49
      .pure .add64 [1, 0],  -- %50
      .storeQ 0 10,  -- effect
      .pure (.allocaAddr 0 740) [],  -- %51
      .pure (.allocaAddr 0 372) [],  -- %52
      .pure (.allocaAddr 0 980) [],  -- %53
      .call 18 [2, 1, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 20) [],  -- %54
      .load .X64 false true 0,  -- %55
      .pure (.allocaAddr 0 4) [],  -- %56
      .load .X64 false true 0,  -- %57
      .pure (.const64 0x0#64) [],  -- %58
      .pure .or64 [0, 54],  -- %59
      .pure (.const32 0x20#32) [],  -- %60
      .pure (.allocaAddr 0 372) [],  -- %61
      .pure (.allocaAddr 0 260) [],  -- %62
      .pure (.allocaAddr 0 228) [],  -- %63
      .pure (.allocaAddr 0 772) [],  -- %64
      .pure .zext32to64 [4],  -- %65
      .call 17 [4, 6, 10, 8, 3, 2, 1, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 372) [],  -- %66
      .load .X64 false true 0,  -- %67
      .pure (.allocaAddr 0 380) [],  -- %68
      .load .B8 false false 0,  -- %69
      .pure (.const64 0x2#64) [],  -- %70
      .pure .add64 [3, 0],  -- %71
      .pure .addFlags64 [4, 1],  -- %72
      .pure .zext32to64 [3]  -- %73
    ],
    term := .condBr (.flags .NE 1) 34 [] 24 [0, 69, 73, 44, 68, 67] }

def bug08TryDecrypt_ir_24 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.bitZero64 5 0) 38 [] 25 [4, 3, 2, 1, 0] }

def bug08TryDecrypt_ir_25 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x18#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .loadPair64 0,  -- %7..%8
      .pure (.const32 0x20#32) [],  -- %9
      .pure (.const32 0x10#32) [],  -- %10
      .pure (.allocaAddr 0 1268) [],  -- %11
      .pure (.allocaAddr 0 740) [],  -- %12
      .pure .zext32to64 [3],  -- %13
      .pure (.allocaAddr 0 804) [],  -- %14
      .pure .zext32to64 [4],  -- %15
      .call 19 [4, 8, 7, 3, 2, 1, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 1332) [],  -- %16
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %17
      .pure .add64 [1, 0],  -- %18
      .load .X64 false true 0,  -- %19
      .pure (.const64 0x1#64) [],  -- %20
      .pure .add64 [1, 0],  -- %21
      .pure .addFlags64 [2, 1]  -- %22
    ],
    term := .condBr (.flags .EQ 0) 42 [] 26 [21, 20, 19, 18] }

def bug08TryDecrypt_ir_26 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 932) [],  -- %4
      .pure (.const64 0x150#64) [],  -- %5
      .pure .add64 [1, 0],  -- %6
      .loadQ 0,  -- %7
      .pure (.allocaAddr 0 1332) [],  -- %8
      .pure (.const64 0xffffffffffffffd0#64) [],  -- %9
      .pure .add64 [1, 0],  -- %10
      .load .X64 false true 0,  -- %11
      .pure (.allocaAddr 0 204) [],  -- %12
      .load .X64 false true 0,  -- %13
      .pure (.allocaAddr 0 676) [],  -- %14
      .pure (.const64 0xa0#64) [],  -- %15
      .pure .add64 [1, 0],  -- %16
      .storeQ 0 9,  -- effect
      .pure (.allocaAddr 0 852) [],  -- %17
      .store .X64 0 6  -- effect
    ],
    term := .condBr (.eqZero64 4) 28 [17, 16, 15, 14] 27 [4, 17, 16, 15, 14] }

def bug08TryDecrypt_ir_27 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 212) [],  -- %5
      .load .X64 false true 0,  -- %6
      .pure (.const32 0x1#32) [],  -- %7
      .pure .zext32to64 [0],  -- %8
      .call 1 [2, 8, 0] 0  -- call (void)
    ],
    term := .jump 28 [7, 6, 5, 4] }

def bug08TryDecrypt_ir_28 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 12) [],  -- %4
      .load .X64 false true 0,  -- %5
      .pure (.allocaAddr 0 676) [],  -- %6
      .pure (.const64 0xa0#64) [],  -- %7
      .pure .add64 [1, 0],  -- %8
      .loadQ 0,  -- %9
      .pure (.allocaAddr 0 220) [],  -- %10
      .store .X64 0 9,  -- effect
      .pure (.allocaAddr 0 204) [],  -- %11
      .storePair64 0 11 6,  -- effect
      .pure (.allocaAddr 0 852) [],  -- %12
      .load .X64 false true 0,  -- %13
      .pure (.allocaAddr 0 292) [],  -- %14
      .pure (.const64 0x28#64) [],  -- %15
      .pure .add64 [1, 0],  -- %16
      .storeQ 0 7,  -- effect
      .pure (.allocaAddr 0 348) [],  -- %17
      .store .X64 0 4  -- effect
    ],
    term := .jump 15 [15, 14] }

def bug08TryDecrypt_ir_30 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 676) [],  -- %4
      .pure (.const64 0x64#64) [],  -- %5
      .pure .add64 [1, 0],  -- %6
      .loadQ 0,  -- %7
      .pure (.allocaAddr 0 676) [],  -- %8
      .pure (.const64 0x50#64) [],  -- %9
      .pure .add64 [1, 0],  -- %10
      .loadQ 0,  -- %11
      .pure (.allocaAddr 0 676) [],  -- %12
      .pure (.const64 0x78#64) [],  -- %13
      .pure .add64 [1, 0],  -- %14
      .loadQ 0,  -- %15
      .pure (.allocaAddr 0 748) [],  -- %16
      .load .X64 false true 0,  -- %17
      .pure (.const32 0x20#32) [],  -- %18
      .pure (.allocaAddr 0 932) [],  -- %19
      .pure (.const64 0x150#64) [],  -- %20
      .pure .add64 [1, 0],  -- %21
      .storeQ 0 14,  -- effect
      .pure (.allocaAddr 0 744) [],  -- %22
      .load .W32 false false 0,  -- %23
      .pure (.allocaAddr 0 792) [],  -- %24
      .load .W32 false false 0,  -- %25
      .pure (.allocaAddr 0 932) [],  -- %26
      .pure (.const64 0xa0#64) [],  -- %27
      .pure .add64 [1, 0],  -- %28
      .storeQ 0 17,  -- effect
      .pure (.allocaAddr 0 932) [],  -- %29
      .pure (.const64 0xfc#64) [],  -- %30
      .pure .add64 [1, 0],  -- %31
      .storeQ 0 20,  -- effect
      .pure (.allocaAddr 0 932) [],  -- %32
      .pure (.const64 0x150#64) [],  -- %33
      .pure .add64 [1, 0],  -- %34
      .loadQ 0,  -- %35
      .pure (.allocaAddr 0 932) [],  -- %36
      .pure (.const64 0xe0#64) [],  -- %37
      .pure .add64 [1, 0],  -- %38
      .storeQ 0 23,  -- effect
      .pure (.allocaAddr 0 676) [],  -- %39
      .pure (.const64 0x100#64) [],  -- %40
      .pure .add64 [1, 0],  -- %41
      .storeQ 0 6,  -- effect
      .pure (.allocaAddr 0 932) [],  -- %42
      .pure (.const64 0xe0#64) [],  -- %43
      .pure .add64 [1, 0],  -- %44
      .loadQ 0,  -- %45
      .pure (.allocaAddr 0 932) [],  -- %46
      .pure (.const64 0xf4#64) [],  -- %47
      .pure .add64 [1, 0],  -- %48
      .store .X64 0 31,  -- effect
      .pure (.allocaAddr 0 772) [],  -- %49
      .load .W32 false false 0,  -- %50
      .pure (.allocaAddr 0 932) [],  -- %51
      .pure (.const64 0x14#64) [],  -- %52
      .pure .add64 [1, 0],  -- %53
      .storeQ 0 8,  -- effect
      .pure (.const128 0x0#128) [],  -- %54
      .pure (.allocaAddr 0 0) [],  -- %55
      .pure .trunc64to32 [55],  -- %56
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 1332) [],  -- %57
      .pure (.const64 0xffffffffffffff60#64) [],  -- %58
      .pure .add64 [1, 0],  -- %59
      .store .W32 0 36,  -- effect
      .pure (.allocaAddr 0 1332) [],  -- %60
      .pure (.const64 0xffffffffffffff7c#64) [],  -- %61
      .pure .add64 [1, 0],  -- %62
      .store .W32 0 12,  -- effect
      .pure (.allocaAddr 0 932) [],  -- %63
      .pure (.const64 0x110#64) [],  -- %64
      .pure .add64 [1, 0],  -- %65
      .storePairQ 0 50 58,  -- effect
      .pure (.allocaAddr 0 948) [],  -- %66
      .store .W32 0 41,  -- effect
      .pure (.allocaAddr 0 676) [],  -- %67
      .pure (.const64 0x40#64) [],  -- %68
      .pure .add64 [1, 0],  -- %69
      .storePairQ 0 15 15,  -- effect
      .pure (.allocaAddr 0 740) [],  -- %70
      .pure .zext32to64 [52],  -- %71
      .call 23 [1, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 771) [],  -- %72
      .load .B8 false false 0,  -- %73
      .pure (.allocaAddr 0 740) [],  -- %74
      .load .B8 false false 0,  -- %75
      .pure (.const32 0x40#32) [],  -- %76
      .pure (.bfm32 0 5) [0, 3],  -- %77
      .pure (.const32 0xf8#32) [],  -- %78
      .pure .and32 [3, 0],  -- %79
      .pure (.allocaAddr 0 740) [],  -- %80
      .store .B8 0 1,  -- effect
      .pure (.allocaAddr 0 771) [],  -- %81
      .store .B8 0 4,  -- effect
      .pure (.allocaAddr 0 676) [],  -- %82
      .pure (.const64 0x40#64) [],  -- %83
      .pure .add64 [1, 0],  -- %84
      .loadPairQ 0,  -- %85..%86
      .pure (.allocaAddr 0 932) [],  -- %87
      .pure (.const64 0x150#64) [],  -- %88
      .pure .add64 [1, 0],  -- %89
      .storePairQ 0 4 3,  -- effect
      .pure .zext32to64 [64]  -- %90
    ],
    term := .jump 31 [89, 0, 88, 87] }

def bug08TryDecrypt_ir_31 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 1092) [],  -- %4
      .pure (.allocaAddr 0 1268) [],  -- %5
      .call 5 [1, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 932) [],  -- %6
      .pure (.const64 0x150#64) [],  -- %7
      .pure .add64 [1, 0],  -- %8
      .loadPairQ 0,  -- %9..%10
      .pure (.allocaAddr 0 932) [],  -- %11
      .pure (.const64 0xc0#64) [],  -- %12
      .pure .add64 [1, 0],  -- %13
      .storePairQ 0 4 3,  -- effect
      .pure (.allocaAddr 0 1268) [],  -- %14
      .call 20 [0] 0,  -- call (void)
      .pure (.const64 0x38#64) [],  -- %15
      .pure .add64 [15, 0],  -- %16
      .pure (.allocaAddr 0 740) [],  -- %17
      .pure (.allocaAddr 0 1172) [],  -- %18
      .pure (.allocaAddr 0 1124) [],  -- %19
      .call 12 [2, 1, 3, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 740) [],  -- %20
      .load .W32 false false 0,  -- %21
      .pure (.const32 0x1#32) [],  -- %22
      .pure .sub32 [1, 0],  -- %23
      .pure .subFlags32 [2, 1]  -- %24
    ],
    term := .condBr (.flags .NE 0) 35 [24, 23, 22, 21] 32 [] }

def bug08TryDecrypt_ir_35 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 152) [],  -- %4
      .load .W32 false false 0,  -- %5
      .pure (.allocaAddr 0 676) [],  -- %6
      .pure (.const64 0x78#64) [],  -- %7
      .pure .add64 [1, 0],  -- %8
      .loadQ 0,  -- %9
      .pure (.const64 0x38#64) [],  -- %10
      .pure .add64 [10, 0],  -- %11
      .pure (.allocaAddr 0 676) [],  -- %12
      .pure (.const64 0x50#64) [],  -- %13
      .pure .add64 [1, 0],  -- %14
      .loadQ 0,  -- %15
      .pure (.allocaAddr 0 676) [],  -- %16
      .pure (.const64 0x64#64) [],  -- %17
      .pure .add64 [1, 0],  -- %18
      .loadQ 0,  -- %19
      .pure (.allocaAddr 0 772) [],  -- %20
      .load .W32 false false 0,  -- %21
      .pure (.const32 0x0#32) [],  -- %22
      .pure .sub32 [17, 0],  -- %23
      .pure .subFlags32 [18, 1],  -- %24
      .pure (.allocaAddr 0 792) [],  -- %25
      .load .W32 false false 0,  -- %26
      .pure (.const32 0x0#32) [],  -- %27
      .pure (.const32 0x0#32) [],  -- %28
      .pure (.csinc32 .EQ) [1, 0, 4],  -- %29
      .pure (.allocaAddr 0 932) [],  -- %30
      .pure (.const64 0x130#64) [],  -- %31
      .pure .add64 [1, 0],  -- %32
      .storePairQ 0 23 13,  -- effect
      .pure .sub32 [27, 3],  -- %33
      .pure (.allocaAddr 0 744) [],  -- %34
      .load .W32 false false 0,  -- %35
      .pure (.allocaAddr 0 28) [],  -- %36
      .pure (.const64 0x8c#64) [],  -- %37
      .pure .add64 [1, 0],  -- %38
      .storeQ 0 23,  -- effect
      .pure (.allocaAddr 0 196) [],  -- %39
      .store .W32 0 6,  -- effect
      .pure (.allocaAddr 0 748) [],  -- %40
      .load .X64 false true 0,  -- %41
      .pure (.allocaAddr 0 184) [],  -- %42
      .store .W32 0 21,  -- effect
      .pure (.allocaAddr 0 156) [],  -- %43
      .store .W32 0 8,  -- effect
      .pure (.allocaAddr 0 28) [],  -- %44
      .pure (.const64 0x84#64) [],  -- %45
      .pure .add64 [1, 0],  -- %46
      .store .X64 0 5,  -- effect
      .call 13 [35] 2,  -- %47..%48
      .pure (.const64 0x0#64) [],  -- %49
      .pure .or64 [0, 1],  -- %50
      .pure .zext32to64 [24]  -- %51
    ],
    term := .condBr (.bitZero64 3 63) 39 [4, 0, 1, 50, 51, 49, 48] 36 [] }

def bug08TryDecrypt_ir_39 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [5]  -- %7
    ],
    term := .condBr (.eqZero64 5) 43 [] 40 [7, 5, 0, 7, 4, 3, 2, 1] }

def bug08TryDecrypt_ir_40 : BasicBlock :=
  { params := [.i64, .i64, .i32, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %8
      .pure .or64 [0, 8],  -- %9
      .call 2 [] 0,  -- call (void)
      .pure (.const64 0x0#64) [],  -- %10
      .pure .or64 [0, 9],  -- %11
      .pure (.const32 0x1#32) [],  -- %12
      .pure (.const32 0x1#32) [],  -- %13
      .pure .zext32to64 [1],  -- %14
      .call 0 [3, 0] 1  -- %15
    ],
    term := .condBr (.eqZero64 0) 37 [] 41 [6, 14, 0, 13, 12, 11, 10, 9, 8] }

def bug08TryDecrypt_ir_41 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i32, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %9
      .pure .or64 [0, 9],  -- %10
      .pure (.const64 0x0#64) [],  -- %11
      .pure .or64 [0, 10],  -- %12
      .pure (.const64 0x0#64) [],  -- %13
      .pure .or64 [0, 11],  -- %14
      .call 22 [12, 4, 2] 1  -- %15
    ],
    term := .jump 44 [14, 1, 12, 11, 10, 9, 8, 7] }

def bug08TryDecrypt_ir_44 : BasicBlock :=
  { params := [.i64, .i64, .i32, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 740) [],  -- %8
      .pure (.allocaAddr 0 932) [],  -- %9
      .call 6 [1, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 44) [],  -- %10
      .load .X64 false true 0,  -- %11
      .pure (.allocaAddr 0 28) [],  -- %12
      .load .X64 false true 0,  -- %13
      .pure .sub64 [2, 0],  -- %14
      .pure .subFlags64 [3, 1]  -- %15
    ],
    term := .condBr (.flags .NE 0) 46 [4, 15, 14, 13, 12, 11, 10, 9, 8] 45 [4, 15, 14, 13, 12, 11, 10, 9, 8] }

def bug08TryDecrypt_ir_45 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i32, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 28) [],  -- %9
      .call 14 [0] 0  -- call (void)
    ],
    term := .jump 46 [9, 8, 7, 6, 5, 4, 3, 2, 1] }

def bug08TryDecrypt_ir_46 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i32, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x68#32) [],  -- %9
      .pure (.allocaAddr 0 36) [],  -- %10
      .load .X64 false true 0,  -- %11
      .pure (.const32 0x1#32) [],  -- %12
      .pure .zext32to64 [3],  -- %13
      .pure .madd64 [13, 0, 2],  -- %14
      .pure (.const32 0x8#32) [],  -- %15
      .storePair64 1 14 13,  -- effect
      .pure (.const64 0x10#64) [],  -- %16
      .pure .add64 [2, 0],  -- %17
      .pure (.const64 0x0#64) [],  -- %18
      .storePair64 1 17 0,  -- effect
      .pure (.const64 0x20#64) [],  -- %19
      .pure .add64 [5, 0],  -- %20
      .pure .zext32to64 [8],  -- %21
      .pure (.const64 0x0#64) [],  -- %22
      .storePair64 2 1 0,  -- effect
      .pure (.const64 0x30#64) [],  -- %23
      .pure .add64 [9, 0],  -- %24
      .pure (.const64 0x0#64) [],  -- %25
      .pure .zext32to64 [10],  -- %26
      .storePair64 2 1 0,  -- effect
      .pure (.const64 0x1#64) [],  -- %27
      .pure .add64 [27, 0],  -- %28
      .pure (.const64 0x40#64) [],  -- %29
      .pure .add64 [15, 0],  -- %30
      .pure (.const64 0x0#64) [],  -- %31
      .store .X64 1 0,  -- effect
      .pure (.allocaAddr 0 676) [],  -- %32
      .pure (.const64 0x40#64) [],  -- %33
      .pure .add64 [1, 0],  -- %34
      .loadQ 0,  -- %35
      .pure (.const64 0x48#64) [],  -- %36
      .pure .add64 [22, 0],  -- %37
      .storeQ 0 2,  -- effect
      .pure (.allocaAddr 0 676) [],  -- %38
      .pure (.const64 0x50#64) [],  -- %39
      .pure .add64 [1, 0],  -- %40
      .loadQ 0,  -- %41
      .pure (.const64 0x58#64) [],  -- %42
      .pure .add64 [28, 0],  -- %43
      .storeQ 0 2,  -- effect
      .pure (.allocaAddr 0 44) [],  -- %44
      .store .X64 0 16,  -- effect
      .pure .zext32to64 [32]  -- %45
    ],
    term := .condBr (.eqZero64 44) 48 [42, 0, 40, 39, 38, 37] 47 [41, 44, 42, 40, 39, 38, 37] }

def bug08TryDecrypt_ir_47 : BasicBlock :=
  { params := [.i64, .i64, .i32, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [0, 6],  -- %8
      .pure (.const32 0x1#32) [],  -- %9
      .pure .zext32to64 [0],  -- %10
      .call 1 [10, 2, 0] 0,  -- call (void)
      .pure (.const32 0x1#32) [],  -- %11
      .pure .zext32to64 [0]  -- %12
    ],
    term := .jump 48 [10, 0, 9, 8, 7, 6] }

def bug08TryDecrypt_ir_48 : BasicBlock :=
  { params := [.i32, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 0) [],  -- %6
      .load .W32 false false 0,  -- %7
      .pure (.allocaAddr 0 932) [],  -- %8
      .pure (.const64 0xa0#64) [],  -- %9
      .pure .add64 [1, 0],  -- %10
      .loadPairQ 0,  -- %11..%12
      .pure (.allocaAddr 0 52) [],  -- %13
      .pure .trunc64to32 [12],  -- %14
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 932) [],  -- %15
      .pure (.const64 0x130#64) [],  -- %16
      .pure .add64 [1, 0],  -- %17
      .loadPairQ 0,  -- %18..%19
      .pure (.allocaAddr 0 136) [],  -- %20
      .store .W32 0 20,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %21
      .storePairQ 0 10 9,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %22
      .pure (.const64 0x40#64) [],  -- %23
      .pure .add64 [1, 0],  -- %24
      .storeQ 0 5,  -- effect
      .pure (.allocaAddr 0 28) [],  -- %25
      .pure (.const64 0x5c#64) [],  -- %26
      .pure .add64 [1, 0],  -- %27
      .storeQ 0 8,  -- effect
      .pure (.allocaAddr 0 932) [],  -- %28
      .pure (.const64 0xc0#64) [],  -- %29
      .pure .add64 [1, 0],  -- %30
      .loadPairQ 0,  -- %31..%32
      .pure (.allocaAddr 0 28) [],  -- %33
      .pure (.const64 0x2c#64) [],  -- %34
      .pure .add64 [1, 0],  -- %35
      .storeQ 0 23,  -- effect
      .pure (.allocaAddr 0 28) [],  -- %36
      .pure (.const64 0x1c#64) [],  -- %37
      .pure .add64 [1, 0],  -- %38
      .storeQ 0 27,  -- effect
      .pure (.allocaAddr 0 932) [],  -- %39
      .pure (.const64 0x110#64) [],  -- %40
      .pure .add64 [1, 0],  -- %41
      .loadPairQ 0,  -- %42..%43
      .pure (.allocaAddr 0 372) [],  -- %44
      .pure (.const64 0x20#64) [],  -- %45
      .pure .add64 [1, 0],  -- %46
      .storePairQ 0 15 14,  -- effect
      .pure (.allocaAddr 0 28) [],  -- %47
      .pure (.const64 0x4c#64) [],  -- %48
      .pure .add64 [1, 0],  -- %49
      .storeQ 0 17,  -- effect
      .pure (.allocaAddr 0 28) [],  -- %50
      .pure (.const64 0x3c#64) [],  -- %51
      .pure .add64 [1, 0],  -- %52
      .storeQ 0 21,  -- effect
      .pure (.allocaAddr 0 140) [],  -- %53
      .storeQ 0 35,  -- effect
      .pure (.allocaAddr 0 676) [],  -- %54
      .storeQ 0 11,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %55
      .pure (.const64 0x120#64) [],  -- %56
      .pure .add64 [1, 0],  -- %57
      .storeQ 0 15,  -- effect
      .pure .zext32to64 [50]  -- %58
    ],
    term := .jump 12 [56, 55, 0, 54, 53] }

def bug08TryDecryptIrOverrides : List (Nat × BasicBlock) := [
  (0, bug08TryDecrypt_ir_0), (1, bug08TryDecrypt_ir_1),
  (3, bug08TryDecrypt_ir_3), (4, bug08TryDecrypt_ir_4),
  (5, bug08TryDecrypt_ir_5), (6, bug08TryDecrypt_ir_6),
  (9, bug08TryDecrypt_ir_9), (10, bug08TryDecrypt_ir_10),
  (12, bug08TryDecrypt_ir_12), (13, bug08TryDecrypt_ir_13),
  (15, bug08TryDecrypt_ir_15), (16, bug08TryDecrypt_ir_16),
  (17, bug08TryDecrypt_ir_17), (20, bug08TryDecrypt_ir_20),
  (21, bug08TryDecrypt_ir_21), (22, bug08TryDecrypt_ir_22),
  (23, bug08TryDecrypt_ir_23), (24, bug08TryDecrypt_ir_24),
  (25, bug08TryDecrypt_ir_25), (26, bug08TryDecrypt_ir_26),
  (27, bug08TryDecrypt_ir_27), (28, bug08TryDecrypt_ir_28),
  (30, bug08TryDecrypt_ir_30), (31, bug08TryDecrypt_ir_31),
  (35, bug08TryDecrypt_ir_35), (39, bug08TryDecrypt_ir_39),
  (40, bug08TryDecrypt_ir_40), (41, bug08TryDecrypt_ir_41),
  (44, bug08TryDecrypt_ir_44), (45, bug08TryDecrypt_ir_45),
  (46, bug08TryDecrypt_ir_46), (47, bug08TryDecrypt_ir_47),
  (48, bug08TryDecrypt_ir_48)
]

def bug08TryDecryptMachCFG : FnMachCFG :=
  { entry := 0
    symSigs := bug08TryDecryptSymSigs
    sretSyms := [3, 5, 6, 7, 8, 9, 10, 12, 15, 17, 18, 19]
    blocks := bug08TryDecryptCompact.machBlocks }

def bug08TryDecryptIR : IRFn :=
  { name := "", entry := 0
    params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64]
    retTys := [], allocas := [1332]
    blocks := bug08TryDecryptCompact.irBlocks bug08TryDecryptIrOverrides }

private theorem bug08TryDecrypt_meta_ok :
    checkFnCertMeta bug08TryDecryptAtomRef bug08TryDecryptMachCFG bug08TryDecryptHints bug08TryDecryptIR
      bug08TryDecryptCompact.chunks bug08TryDecryptCompact.tailBytes bug08TryDecryptCompact.blockOffs = true := by
  decide +kernel

private theorem bug08TryDecrypt_mach_c0 :
    (((bug08TryDecryptCompact.blockOffs.zip bug08TryDecryptCompact.blocks).drop 0).take 16).all
      bug08TryDecryptCompact.checkMachEntry = true := by
  decide +kernel
private theorem bug08TryDecrypt_lift_c0 :
    ((((bug08TryDecryptCompact.blockOffs.zip bug08TryDecryptCompact.blocks).zipIdx 0).drop 0).take 16).all
      (bug08TryDecryptCompact.checkLiftEntryDirect bug08TryDecryptCompact.blockOffs bug08TryDecryptIrOverrides) = true := by
  decide +kernel
private theorem bug08TryDecrypt_mach_c1 :
    (((bug08TryDecryptCompact.blockOffs.zip bug08TryDecryptCompact.blocks).drop 16).take 16).all
      bug08TryDecryptCompact.checkMachEntry = true := by
  decide +kernel
private theorem bug08TryDecrypt_lift_c1 :
    ((((bug08TryDecryptCompact.blockOffs.zip bug08TryDecryptCompact.blocks).zipIdx 0).drop 16).take 16).all
      (bug08TryDecryptCompact.checkLiftEntryDirect bug08TryDecryptCompact.blockOffs bug08TryDecryptIrOverrides) = true := by
  decide +kernel
private theorem bug08TryDecrypt_mach_c2 :
    (((bug08TryDecryptCompact.blockOffs.zip bug08TryDecryptCompact.blocks).drop 32).take 16).all
      bug08TryDecryptCompact.checkMachEntry = true := by
  decide +kernel
private theorem bug08TryDecrypt_lift_c2 :
    ((((bug08TryDecryptCompact.blockOffs.zip bug08TryDecryptCompact.blocks).zipIdx 0).drop 32).take 16).all
      (bug08TryDecryptCompact.checkLiftEntryDirect bug08TryDecryptCompact.blockOffs bug08TryDecryptIrOverrides) = true := by
  decide +kernel
private theorem bug08TryDecrypt_mach_c3 :
    (((bug08TryDecryptCompact.blockOffs.zip bug08TryDecryptCompact.blocks).drop 48).take 16).all
      bug08TryDecryptCompact.checkMachEntry = true := by
  decide +kernel
private theorem bug08TryDecrypt_lift_c3 :
    ((((bug08TryDecryptCompact.blockOffs.zip bug08TryDecryptCompact.blocks).zipIdx 0).drop 48).take 16).all
      (bug08TryDecryptCompact.checkLiftEntryDirect bug08TryDecryptCompact.blockOffs bug08TryDecryptIrOverrides) = true := by
  decide +kernel

theorem bug08TryDecrypt_decompiled :
    checkFnDecompiled bug08TryDecryptAtomRef
      bug08TryDecryptMachCFG bug08TryDecryptHints bug08TryDecryptIR = true := by
  refine bug08TryDecryptCompact.checkFnDecompiled_ok_direct bug08TryDecryptIR bug08TryDecryptIrOverrides rfl bug08TryDecrypt_meta_ok
    (by decide) ?_ ?_ (by decide +kernel)
  · refine list_all_of_chunks _ _ 16 (by decide) fun k => ?_
    match k with
    | 0 => exact bug08TryDecrypt_mach_c0
    | 1 => exact bug08TryDecrypt_mach_c1
    | 2 => exact bug08TryDecrypt_mach_c2
    | 3 => exact bug08TryDecrypt_mach_c3
    | _ + 4 =>
      have hlen : (bug08TryDecryptCompact.blockOffs.zip bug08TryDecryptCompact.blocks).length ≤ 64 := by decide
      rw [List.drop_eq_nil_of_le (by omega)]; rfl
  · refine list_all_of_chunks _ _ 16 (by decide) fun k => ?_
    match k with
    | 0 => exact bug08TryDecrypt_lift_c0
    | 1 => exact bug08TryDecrypt_lift_c1
    | 2 => exact bug08TryDecrypt_lift_c2
    | 3 => exact bug08TryDecrypt_lift_c3
    | _ + 4 =>
      have hlen : ((bug08TryDecryptCompact.blockOffs.zip bug08TryDecryptCompact.blocks).zipIdx 0).length ≤ 64 := by decide
      rw [List.drop_eq_nil_of_le (by omega)]; rfl

theorem bug08TryDecrypt_all64 : bug08TryDecryptHints.allBlockIn64 = true := by
  decide +kernel

end BugInjection.Proofs.Computational.SynSkipKey.Bug08TryDecryptDecomp
