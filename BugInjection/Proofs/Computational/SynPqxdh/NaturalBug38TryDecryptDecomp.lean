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
# Compact VDec Decompilation for `natBug38TryDecrypt`

Kernel-checked `checkFnDecompiled` certificate via `SynSkipKey.MutantVDecCompact`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace BugInjection.Proofs.Computational.SynPqxdh.NaturalBug38TryDecryptDecomp

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift CryptoVerification.BugInjection.MutantAtoms
open BugInjection.Proofs.Computational.Tier1a.VDecCompact
open BugInjection.Proofs.Computational.SynSkipKey.MutantVDecCompact

def savedSlots_0 : List (Loc × SymVal) :=
  savedCalleeSlots 3 [.x29, .x30, .x28, .x27, .x26, .x25, .x24, .x23, .x22, .x21, .x20, .x19]
def symLocs_0 : List (Loc × SymVal) :=
  ([(.gpr 20#5, .entrySp (-1152)),
    (.gpr 23#5, .entrySp (-224)),
    (.gpr 25#5, .entrySp (-1072)),
    (.gpr 29#5, .entrySp (-96))]
    ++ savedSlots_0)
def symLocs_1 : List (Loc × SymVal) :=
  ([(.gpr 20#5, .entrySp (-1152))] ++ savedSlots_0)
def symLocs_2 : List (Loc × SymVal) :=
  ([(.gpr 20#5, .entrySp (-1152)),
    (.gpr 23#5, .entrySp (-224)),
    (.gpr 29#5, .entrySp (-96))]
    ++ savedSlots_0)
def symLocs_3 : List (Loc × SymVal) :=
  ([(.gpr 11#5, .entrySp (-768)),
    (.gpr 20#5, .entrySp (-1152)),
    (.gpr 23#5, .entrySp (-224)),
    (.gpr 25#5, .entrySp (-1072)),
    (.gpr 29#5, .entrySp (-96))]
    ++ savedSlots_0)
def symLocs_4 : List (Loc × SymVal) :=
  ([(.gpr 11#5, .entrySp (-768)),
    (.gpr 20#5, .entrySp (-1152)),
    (.gpr 25#5, .entrySp (-1072))]
    ++ savedSlots_0)

def natBug38TryDecryptHints : FnHints :=
  { layout := {
      frameSize := 1472, maxCalleeStack := 0,
      regions := [
        .slot 0 0 8, .slot 1 8 8, .slot 2 16 8, .pad 24 4, .alloca 0 28 1348,
        .slot 3 1376 8, .slot 4 1384 8, .slot 5 1392 8, .slot 6 1400 8,
        .slot 7 1408 8, .slot 8 1416 8, .slot 9 1424 8, .slot 10 1432 8,
        .slot 11 1440 8, .slot 12 1448 8, .slot 13 1456 8, .slot 14 1464 8
      ] },
    blockIns := [
      mkBIn 0 allEntryCalleeGprs (g64 [0, 1, 2, 3, 4, 5, 6]),
      mkBIn (-1472) symLocs_2 (g64 [21, 28, 19, 22, 26, 24]),
      mkBIn (-1472) symLocs_2 (g64 [21, 19, 22, 26, 28, 24]),
      mkBIn (-1472) symLocs_2 (g64 [8, 9, 21, 19, 22, 26, 28, 24]),
      mkBIn (-1472) symLocs_2 (g64 [21, 19, 22, 26, 28, 24]),
      mkBIn (-1472) symLocs_2 (g64 [21, 19, 22, 26, 28, 24]),
      mkBIn (-1472) symLocs_2 (g64 [28, 21, 19, 22, 26, 24]),
      mkBIn (-1472) symLocs_2
        (g64 [9, 10, 8, 28, 21, 19, 22, 26, 24]),
      mkBIn (-1472) symLocs_2 (g64 [21, 1, 19, 22, 26, 28, 24]),
      mkBIn (-1472) symLocs_2 (g64 [8, 22, 26, 28, 24, 19, 21]),
      mkBIn (-1472)
        ([(.gpr 20#5, .entrySp (-1152)),
        (.gpr 25#5, .entrySp (-1072))]
        ++ savedSlots_0)
        (g64 [28, 19]),
      mkBIn (-1472) symLocs_4 (g64 [28, 19]),
      mkBIn (-1472) symLocs_4 (g64 [28, 8, 19, 26]),
      mkBIn (-1472) symLocs_1 (g64 [19, 26]),
      mkBIn (-1472) savedSlots_0 (g64 [20, 21]),
      mkBIn (-1472) savedSlots_0 (g64 [19, 21, 20]),
      mkBIn (-1472) savedSlots_0 (g64 [20]),
      mkBIn (-1472) savedSlots_0 (g64 [20, 8]),
      mkBIn (-1472) savedSlots_0 [],
      mkBIn (-1472) savedSlots_0 (g64 [1]),
      mkBIn (-1472) ([(.gpr 23#5, .entrySp (-224))] ++ savedSlots_0)
        (g64 [19]),
      mkBIn (-1472) savedSlots_0 [],
      mkBIn (-1472)
        ([(.gpr 20#5, .entrySp (-1152)),
        (.gpr 22#5, .entrySp (-768)),
        (.gpr 23#5, .entrySp (-224)),
        (.gpr 25#5, .entrySp (-1072)),
        (.gpr 27#5, .entrySp (-1416)),
        (.gpr 29#5, .entrySp (-96))]
        ++ savedSlots_0)
        (g64 [28, 10, 26, 24, 19, 21]),
      mkBIn (-1472) symLocs_3 (g64 [9, 26, 8, 10, 28, 24, 19, 21]),
      mkBIn (-1472) symLocs_3 (g64 [28, 22, 24, 19, 21]),
      mkBIn (-1472) symLocs_0 (g64 [22, 24, 19, 21]),
      mkBIn (-1472)
        ([(.gpr 20#5, .entrySp (-1152)),
        (.gpr 23#5, .entrySp (-224)),
        (.gpr 25#5, .entrySp (-1072))]
        ++ savedSlots_0)
        (g64 [27, 28, 19, 21]),
      mkBIn (-1472) symLocs_1 (g64 [28, 27, 26, 19, 21]),
      mkBIn (-1472) symLocs_1 (g64 [26, 19, 21]),
      mkBIn (-1472) symLocs_1 (g64 [19, 21]),
      mkBIn (-1472)
        ([(.gpr 11#5, .entrySp (-768)),
        (.gpr 20#5, .entrySp (-1152)),
        (.gpr 23#5, .entrySp (-224)),
        (.gpr 25#5, .entrySp (-1072)),
        (.gpr 27#5, .entrySp (-1416)),
        (.gpr 29#5, .entrySp (-96))]
        ++ savedSlots_0)
        (g64 [26, 24, 28, 19, 21]),
      mkBIn (-1472)
        ([(.gpr 11#5, .entrySp (-768)),
        (.gpr 20#5, .entrySp (-1152)),
        (.gpr 23#5, .entrySp (-224)),
        (.gpr 25#5, .entrySp (-1072)),
        (.gpr 27#5, .entrySp (-1416)),
        (.gpr 29#5, .entrySp (-96))]
        ++ savedSlots_0)
        (g64 [26, 24, 19, 21]),
      mkBIn (-1472) symLocs_0 (g64 [19, 22, 24, 21]),
      mkBIn (-1472) symLocs_3 (g64 [28, 22, 24, 19, 21]),
      mkBIn (-1472) symLocs_2 (g64 [21, 19, 22, 26, 28, 24]),
      mkBIn (-1472) symLocs_0 (g64 [27, 22, 28, 24, 19, 21]),
      mkBIn (-1472) symLocs_0
        [(.gpr 28#5, .i64), (.gpr 27#5, .i64), (.gpr 22#5, .i64), (.slot 2, .i64), (.gpr 24#5, .i64), (.gpr 26#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)],
      mkBIn (-1472) symLocs_0
        [(.gpr 22#5, .i64), (.slot 2, .i64), (.gpr 24#5, .i64), (.gpr 26#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)],
      mkBIn (-1472) symLocs_0
        [(.gpr 1#5, .i64), (.slot 2, .i64), (.gpr 24#5, .i64), (.gpr 26#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)],
      mkBIn (-1472)
        ([(.gpr 20#5, .entrySp (-1152)),
        (.gpr 25#5, .entrySp (-1072)),
        (.gpr 27#5, .entrySp (-528)),
        (.gpr 29#5, .entrySp (-96))]
        ++ savedSlots_0)
        [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.slot 2, .i64), (.gpr 24#5, .i64), (.gpr 26#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)],
      mkBIn (-1472)
        ([(.gpr 20#5, .entrySp (-1152)),
        (.gpr 25#5, .entrySp (-1072)),
        (.gpr 27#5, .entrySp (-528)),
        (.gpr 29#5, .entrySp (-96))]
        ++ savedSlots_0)
        [(.slot 2, .i64), (.gpr 24#5, .i64), (.gpr 26#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)],
      mkBIn (-1472)
        ([(.gpr 20#5, .entrySp (-1152)),
        (.gpr 27#5, .entrySp (-528)),
        (.gpr 29#5, .entrySp (-96))]
        ++ savedSlots_0)
        (g64 [8, 22, 19, 21]),
      mkBIn (-1472)
        ([(.gpr 20#5, .entrySp (-1152)),
        (.gpr 27#5, .entrySp (-528)),
        (.gpr 29#5, .entrySp (-96))]
        ++ savedSlots_0)
        (g64 [22, 19, 21]),
      mkBIn (-1472)
        ([(.gpr 20#5, .entrySp (-1152)),
        (.gpr 27#5, .entrySp (-528))]
        ++ savedSlots_0)
        (g64 [19, 21]),
      mkBIn (-1472) symLocs_4 (g64 [28, 19]),
      mkBIn (-1472)
        ([(.gpr 20#5, .entrySp (-1152)),
        (.gpr 23#5, .entrySp (-224)),
        (.gpr 25#5, .entrySp (-1072)),
        (.gpr 27#5, .entrySp (-1416)),
        (.gpr 29#5, .entrySp (-96))]
        ++ savedSlots_0)
        (g64 [24, 22, 19, 21]),
      mkBIn (-1472)
        ([(.gpr 0#5, .entrySp (-224)),
        (.gpr 8#5, .entrySp (-480)),
        (.gpr 20#5, .entrySp (-1152)),
        (.gpr 23#5, .entrySp (-224)),
        (.gpr 24#5, .entrySp (-480)),
        (.gpr 25#5, .entrySp (-1072)),
        (.gpr 26#5, .entrySp (-528)),
        (.gpr 27#5, .entrySp (-1416)),
        (.gpr 29#5, .entrySp (-96))]
        ++ savedSlots_0)
        (g64 [22, 19, 28, 21]),
      mkBIn (-1472) symLocs_0 (g64 [19, 22, 21]),
      mkBIn (-1472) symLocs_3 (g64 [28, 22, 24, 19, 21]),
      mkBIn (-1472)
        ([(.gpr 20#5, .entrySp (-1152)),
        (.gpr 25#5, .entrySp (-1072)),
        (.gpr 27#5, .entrySp (-224))]
        ++ savedSlots_0)
        [(.gpr 24#5, .i64), (.gpr 19#5, .i64), (.slot 2, .i64)],
      mkBIn (-1472)
        ([(.gpr 8#5, .entrySp (-1072)),
        (.gpr 20#5, .entrySp (-1152)),
        (.gpr 25#5, .entrySp (-1072))]
        ++ savedSlots_0)
        [(.gpr 24#5, .i64), (.gpr 19#5, .i64), (.slot 2, .i64)],
      mkBIn (-1472)
        ([(.gpr 20#5, .entrySp (-1152)),
        (.gpr 25#5, .entrySp (-1072)),
        (.gpr 27#5, .entrySp (-528))]
        ++ savedSlots_0)
        (g64 [8, 19, 26]),
      mkBIn (-1472)
        ([(.gpr 20#5, .entrySp (-1152)),
        (.gpr 23#5, .entrySp (-224)),
        (.gpr 25#5, .entrySp (-1072)),
        (.gpr 26#5, .entrySp (-528)),
        (.gpr 27#5, .entrySp (-1416)),
        (.gpr 29#5, .entrySp (-96))]
        ++ savedSlots_0)
        (g64 [22, 28, 19, 21]),
      mkBIn (-1472) [] [],
      mkBIn (-1472) [] [],
      mkBIn (-1472) symLocs_1 (g64 [19]),
      mkBIn (-1472) symLocs_1 (g64 [0, 10, 19]),
      mkBIn (-1472)
        ([(.gpr 8#5, .entrySp (-1072)),
        (.gpr 20#5, .entrySp (-1152)),
        (.gpr 25#5, .entrySp (-1072))]
        ++ savedSlots_0)
        [(.gpr 24#5, .i64), (.gpr 19#5, .i64), (.slot 2, .i64)],
      mkBIn (-1472)
        ([(.gpr 20#5, .entrySp (-1152)),
        (.gpr 25#5, .entrySp (-1072))]
        ++ savedSlots_0)
        [(.gpr 24#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.slot 2, .i64)],
      mkBIn (-1472) symLocs_1
        [(.gpr 19#5, .i64), (.gpr 26#5, .i64), (.slot 2, .i64)],
      mkBIn (-1472) symLocs_1
        [(.slot 2, .i64), (.gpr 1#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64)],
      mkBIn (-1472) symLocs_0 (g64 [0, 26, 24, 28, 22, 19, 21]),
      mkBIn (-1472) symLocs_0
        [(.gpr 27#5, .i64), (.gpr 24#5, .i64), (.slot 2, .i32), (.gpr 28#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)],
      mkBIn (-1472) symLocs_0
        [(.slot 0, .i64), (.gpr 24#5, .i64), (.gpr 0#5, .i64), (.slot 2, .i32), (.gpr 28#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)],
      mkBIn (-1472) symLocs_1 (g64 [22, 19]),
      mkBIn (-1472) symLocs_1 (g64 [8, 22, 19]),
      mkBIn (-1472) symLocs_0
        [(.gpr 24#5, .i64), (.gpr 27#5, .i64), (.slot 2, .i32), (.gpr 28#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)],
      mkBIn (-1472) symLocs_0
        [(.slot 1, .i64), (.gpr 24#5, .i64), (.gpr 27#5, .i64), (.slot 2, .i32), (.gpr 28#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)],
      mkBIn (-1472) symLocs_0
        [(.gpr 26#5, .i64), (.slot 1, .i64), (.gpr 24#5, .i64), (.gpr 27#5, .i64), (.slot 2, .i32), (.gpr 28#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)],
      mkBIn (-1472) symLocs_0
        [(.gpr 26#5, .i64), (.slot 1, .i64), (.gpr 24#5, .i64), (.gpr 27#5, .i64), (.slot 2, .i32), (.gpr 28#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)],
      mkBIn (-1472) symLocs_0
        [(.gpr 27#5, .i64), (.gpr 24#5, .i64), (.slot 2, .i32), (.gpr 28#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)],
      mkBIn (-1472) symLocs_0
        [(.gpr 26#5, .i64), (.slot 2, .i32), (.gpr 28#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)],
      mkBIn (-1472) symLocs_0
        [(.gpr 26#5, .i64), (.slot 2, .i32), (.gpr 28#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)],
      mkBIn (-1472)
        ([(.gpr 20#5, .entrySp (-1152)),
        (.gpr 23#5, .entrySp (-224)),
        (.gpr 24#5, .entrySp (-1072)),
        (.gpr 25#5, .entrySp (-1072)),
        (.gpr 29#5, .entrySp (-96))]
        ++ savedSlots_0)
        [(.gpr 26#5, .i64), (.slot 2, .i32), (.gpr 28#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)],
      mkBIn (-1472)
        ([(.gpr 20#5, .entrySp (-1152)),
        (.gpr 23#5, .entrySp (-224)),
        (.gpr 24#5, .entrySp (-1072)),
        (.gpr 25#5, .entrySp (-1072)),
        (.gpr 29#5, .entrySp (-96))]
        ++ savedSlots_0)
        [(.gpr 27#5, .i64), (.slot 2, .i32), (.gpr 28#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)],
      mkBIn (-1472) symLocs_0
        [(.slot 2, .i32), (.gpr 28#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)],
      mkBIn (-1472) symLocs_1 (g64 [19]),
      mkBIn (-1472) symLocs_1 (g64 [19]),
      mkBIn (-1472) symLocs_1 (g64 [19]),
      mkBIn (-1472) [] [],
      mkBIn (-1472) [] [],
      mkBIn (-1472) [] []
    ],
    retRegs := [] }

def natBug38TryDecryptBlocks : List MutantBlock := [
  mb 96, mb 76, mbFall 4, mb 32, mb 140, mb 8, mb 48, mbFall 84,
  mb 44, mb 180, mbFall 20, mbFall 12, mbFall 28, mb 44,
  mbFall 4, mb 20, mb 8, mbFall 20, mb 8, mb 16, mbFall 16,
  mb 32, mb 40, mbFall 24, mb 84, mb 60, mb 28, mbFall 16, mb 8,
  mb 72, mb 12, mb 68, mb 44, mb 4, mb 16, mb 52, mbFall 16,
  mb 36, mb 40, mbFall 8, mb 120, mb 4, mb 48, mb 20, mb 24,
  mbFall 160, mb 52, mb 48, mb 4, mb 32, mb 60, mb 44, mb 84,
  mbUnreach, mbUnreach 4, mbGap 12 24, mb 52, mbFall 60, mb 28,
  mb 8, mb 16, mb 12, mb 28, mb 24, mb 8, mb 68, mbFall 8,
  mb 28, mbFall 8, mb 72, mbFall 20, mb 8, mbFall 4, mb 92,
  mb 60, mb 96, mb 16, mbFall 96, mb 32, mbUnreach,
  mbUnreach 36, mbUnreach 12
]

abbrev natBug38TryDecryptAtomRef : CodeAtom :=
  rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom

abbrev natBug38TryDecryptSymSigs : List (TargetRef × Nat × Nat) := [
  (.sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false,
    2, 1), (.sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, 3, 0), (.sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, 0, 0), (.sym "_RNvCs9vWyNfiRYgx_4spqr4recv" false, 2, 0), (.sym "_RNvMNtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB2_11IdentityKey15is_same_account" false, 4, 1), (.sym "_RNvMNtNtCsam87zzszM7h_14libsignal_core5curve10curve25519NtB2_10PrivateKey23derive_public_key_bytes" false, 1, 0), (.sym "_RNvMs0_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtNtNtB7_7ratchet4keys8ChainKey5to_pb" false, 1, 0), (.sym "_RNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_key" false, 7, 0), (.sym "_RNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState23find_receiver_chain_key" false, 2, 0), (.sym "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState18local_identity_key" false, 1, 0), (.sym "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState19remote_identity_key" false, 1, 0), (.sym "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState36clear_unacknowledged_pre_key_message" false, 1, 1), (.sym "_RNvMs2_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB5_7RootKey12create_chain" false, 3, 0), (.sym "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serialize" false, 1, 2), (.sym "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainE8grow_oneBU_" false, 1, 0), (.sym "_RNvMs_NtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB4_13TripleRatchet18from_session_state" false, 2, 0), (.sym "_RNvMs_NtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB4_13TripleRatchet22apply_to_session_state" false, 2, 0), (.sym "_RNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage25verify_mac_with_addresses" false, 7, 0), (.sym "_RNvMs_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB4_19MessageKeyGenerator13generate_keys" false, 2, 0), (.sym "_RNvNtCs9gJywVhUl3q_13signal_crypto7aes_cbc19aes_256_cbc_decrypt" false, 6, 0), (.sym "_RNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_inner" false, 2, 0), (.sym "_RNvXs0_NtCsgkHwHkA7nyL_3log13___private_apiNtB5_12GlobalLoggerNtB7_3Log3log" false, 2, 0), (.sym "_RNvXsa_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_12StaticSecretNtNtNtCs2kXltWtc1W_4core3ops4drop4Drop4drop" false, 1, 0), (.sym "_RNvXsm_NtCsam87zzszM7h_14libsignal_core7addressNtB5_15ProtocolAddressNtNtCs2kXltWtc1W_4core3fmt7Display3fmt" false, 2, 1), (.sym "memcpy" false, 3, 1), (.sym "memmove" false, 3, 1), (.sym "signal_session_coins_fill" false, 2, 0), (.atom rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId 0, 1, 0), (.atom rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId 0, 4, 1), (.sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, 0, 0), (.atom rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtCsaH01afIOROt_18libsignal_protocol5state7session19InvalidSessionErrorNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtomId 0, 0, 0), (.atom cst16_off0AtomId 0, 0, 0), (.atom cst16_off10AtomId 0, 0, 0), (.atom str1_1_off319AtomId 0, 0, 0), (.atom cst8_off0AtomId 0, 0, 0), (.atom lanon_f338034f43cf1bed19add95adef97012_16AtomId 0, 0, 0), (.atom str1_1_off9fAtomId 0, 0, 0), (.atom lanon_f338034f43cf1bed19add95adef97012_115AtomId 0, 0, 0), (.atom lanon_f338034f43cf1bed19add95adef97012_57AtomId 0, 0, 0), (.atom lanon_f338034f43cf1bed19add95adef97012_2AtomId 0, 0, 0), (.sym "_RNvXsc_Cs9vWyNfiRYgx_4spqrNtB5_5ErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmt" false, 0, 0), (.atom str1_1_off2faAtomId 0, 0, 0), (.atom lanon_f338034f43cf1bed19add95adef97012_5AtomId 0, 0, 0), (.atom lanon_f338034f43cf1bed19add95adef97012_54AtomId 0, 0, 0), (.atom rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtomId 0, 0, 0), (.atom str1_1_off89AtomId 0, 0, 0), (.sym "_RNvXs1_NvNtCsaH01afIOROt_18libsignal_protocol18session_management1__NtB7_17CurrentOrPreviousNtNtCs2kXltWtc1W_4core3fmt7Display3fmt" false, 0, 0), (.atom str1_1_off35AtomId 0, 0, 0), (.atom rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtCsam87zzszM7h_14libsignal_core7address15ProtocolAddressNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtomId 0, 0, 0), (.atom lanon_f338034f43cf1bed19add95adef97012_9AtomId 0, 0, 0), (.atom lanon_f338034f43cf1bed19add95adef97012_8AtomId 0, 0, 0), (.atom lanon_f338034f43cf1bed19add95adef97012_10AtomId 0, 0, 0)
]

def natBug38TryDecryptCompact : MutantCompactFn :=
  { atom := natBug38TryDecryptAtomRef
    symSigs := natBug38TryDecryptSymSigs
    sretSyms := [3, 5, 6, 7, 8, 9, 10, 12, 15, 17, 18, 19, 20]
    blocks := natBug38TryDecryptBlocks
    hints := natBug38TryDecryptHints }

def natBug38TryDecrypt_ir_0 : BasicBlock :=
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
      .pure .zext32to64 [14],  -- %32
      .pure .zext32to64 [18],  -- %33
      .pure .zext32to64 [16]  -- %34
    ],
    term := .condBr (.flags .EQ 4) 2 [10, 26, 15, 3, 13, 2] 1 [10, 13, 26, 15, 1, 0] }

def natBug38TryDecrypt_ir_1 : BasicBlock :=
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
      .pure (.allocaAddr 0 1348) [],  -- %17
      .pure (.const64 0xffffffffffffff80#64) [],  -- %18
      .pure .add64 [1, 0],  -- %19
      .store .W32 0 10,  -- effect
      .pure (.allocaAddr 0 404) [],  -- %20
      .load .B8 false false 0,  -- %21
      .pure (.allocaAddr 0 1220) [],  -- %22
      .pure (.const64 0x3#64) [],  -- %23
      .pure .add64 [1, 0],  -- %24
      .store .W32 0 13,  -- effect
      .pure (.allocaAddr 0 380) [],  -- %25
      .load .X64 false true 0,  -- %26
      .pure (.allocaAddr 0 1052) [],  -- %27
      .store .B8 0 6,  -- effect
      .pure (.allocaAddr 0 1348) [],  -- %28
      .pure (.const64 0xffffffffffffff9f#64) [],  -- %29
      .pure .add64 [1, 0],  -- %30
      .store .B8 0 9,  -- effect
      .pure (.allocaAddr 0 1044) [],  -- %31
      .store .X64 0 15,  -- effect
      .pure (.allocaAddr 0 1220) [],  -- %32
      .pure (.const64 0x7#64) [],  -- %33
      .pure .add64 [1, 0],  -- %34
      .store .X64 0 8,  -- effect
      .pure (.allocaAddr 0 1220) [],  -- %35
      .pure (.const64 0xf#64) [],  -- %36
      .pure .add64 [1, 0],  -- %37
      .store .X64 0 22,  -- effect
      .pure (.allocaAddr 0 1220) [],  -- %38
      .pure (.const64 0x17#64) [],  -- %39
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
    term := .condBr (.flags .NE 0) 6 [45, 46, 44, 43, 42, 41] 2 [46, 44, 43, 42, 45, 41] }

def natBug38TryDecrypt_ir_6 : BasicBlock :=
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
      .pure (.allocaAddr 0 916) [],  -- %22
      .store .W32 0 13,  -- effect
      .pure (.allocaAddr 0 920) [],  -- %23
      .store .H16 0 12,  -- effect
      .pure (.allocaAddr 0 380) [],  -- %24
      .loadPair64 0,  -- %25..%26
      .pure (.allocaAddr 0 324) [],  -- %27
      .store .X64 0 10,  -- effect
      .pure (.allocaAddr 0 332) [],  -- %28
      .store .B8 0 9,  -- effect
      .pure .zext32to64 [15],  -- %29
      .pure .zext32to64 [8]  -- %30
    ],
    term := .condBr (.bitZero64 1 0) 34 [29, 28, 27, 26, 30, 25] 7 [4, 0, 5, 30, 29, 28, 27, 26, 25] }

def natBug38TryDecrypt_ir_7 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 916) [],  -- %9
      .load .W32 false false 0,  -- %10
      .pure (.allocaAddr 0 380) [],  -- %11
      .pure .trunc64to32 [11],  -- %12
      .store .B8 1 0,  -- effect
      .pure (.extr64 8) [11, 12],  -- %13
      .pure (.allocaAddr 0 372) [],  -- %14
      .store .X64 0 12,  -- effect
      .pure (.allocaAddr 0 920) [],  -- %15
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
      .pure (.allocaAddr 0 324) [],  -- %28
      .load .X64 false true 0,  -- %29
      .pure (.allocaAddr 0 43) [],  -- %30
      .store .X64 0 17,  -- effect
      .pure (.allocaAddr 0 332) [],  -- %31
      .load .B8 false false 0,  -- %32
      .pure (.allocaAddr 0 32) [],  -- %33
      .store .H16 0 17,  -- effect
      .pure (.allocaAddr 0 35) [],  -- %34
      .store .X64 0 11,  -- effect
      .pure (.allocaAddr 0 51) [],  -- %35
      .store .X64 0 6,  -- effect
      .pure (.allocaAddr 0 59) [],  -- %36
      .store .B8 0 4,  -- effect
      .pure (.allocaAddr 0 1220) [],  -- %37
      .pure (.allocaAddr 0 28) [],  -- %38
      .call 4 [1, 11, 0, 20] 1,  -- %39
      .pure (.const32 0x0#32) [],  -- %40
      .pure .trunc64to32 [1],  -- %41
      .pure .or32 [1, 0],  -- %42
      .pure .zext32to64 [0]  -- %43
    ],
    term := .jump 8 [39, 0, 38, 37, 36, 40, 35] }

def natBug38TryDecrypt_ir_8 : BasicBlock :=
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
      .pure (.allocaAddr 0 1220) [],  -- %27
      .storePairQ 0 12 8,  -- effect
      .pure (.allocaAddr 0 1220) [],  -- %28
      .pure (.const64 0x20#64) [],  -- %29
      .pure .add64 [1, 0],  -- %30
      .storeQ 0 7  -- effect
    ],
    term := .condBr (.flags .EQ 4) 20 [28] 9 [19, 27, 26, 25, 24, 28, 30] }

def natBug38TryDecrypt_ir_9 : BasicBlock :=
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
      .pure (.const64 0x0#64) [],  -- %22
      .pure .or64 [0, 21],  -- %23
      .pure (.allocaAddr 0 28) [],  -- %24
      .pure (.const64 0xc8#64) [],  -- %25
      .pure .add64 [1, 0],  -- %26
      .storeQ 0 15,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %27
      .pure (.const64 0xe8#64) [],  -- %28
      .pure .add64 [1, 0],  -- %29
      .loadQ 0,  -- %30
      .pure (.const64 0x38#64) [],  -- %31
      .pure .add64 [30, 0],  -- %32
      .pure (.allocaAddr 0 28) [],  -- %33
      .pure (.const64 0xd8#64) [],  -- %34
      .pure .add64 [1, 0],  -- %35
      .storeQ 0 20,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %36
      .pure (.const64 0xf8#64) [],  -- %37
      .pure .add64 [1, 0],  -- %38
      .loadQ 0,  -- %39
      .pure (.allocaAddr 0 28) [],  -- %40
      .pure (.const64 0xe8#64) [],  -- %41
      .pure .add64 [1, 0],  -- %42
      .storeQ 0 12,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %43
      .pure (.const64 0x88#64) [],  -- %44
      .pure .add64 [1, 0],  -- %45
      .loadQ 0,  -- %46
      .pure (.allocaAddr 0 28) [],  -- %47
      .pure (.const64 0xf8#64) [],  -- %48
      .pure .add64 [1, 0],  -- %49
      .storeQ 0 10,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %50
      .pure (.const64 0x98#64) [],  -- %51
      .pure .add64 [1, 0],  -- %52
      .loadQ 0,  -- %53
      .pure (.allocaAddr 0 28) [],  -- %54
      .pure (.const64 0x88#64) [],  -- %55
      .pure .add64 [1, 0],  -- %56
      .storeQ 0 10,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %57
      .pure (.const64 0xa8#64) [],  -- %58
      .pure .add64 [1, 0],  -- %59
      .loadQ 0,  -- %60
      .pure (.allocaAddr 0 28) [],  -- %61
      .pure (.const64 0x98#64) [],  -- %62
      .pure .add64 [1, 0],  -- %63
      .storeQ 0 10,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %64
      .pure (.const64 0xb8#64) [],  -- %65
      .pure .add64 [1, 0],  -- %66
      .loadQ 0,  -- %67
      .pure (.allocaAddr 0 28) [],  -- %68
      .pure (.const64 0xa8#64) [],  -- %69
      .pure .add64 [1, 0],  -- %70
      .storeQ 0 10,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %71
      .pure (.const64 0x48#64) [],  -- %72
      .pure .add64 [1, 0],  -- %73
      .loadQ 0,  -- %74
      .pure (.allocaAddr 0 28) [],  -- %75
      .pure (.const64 0xb8#64) [],  -- %76
      .pure .add64 [1, 0],  -- %77
      .storeQ 0 10,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %78
      .pure (.const64 0x58#64) [],  -- %79
      .pure .add64 [1, 0],  -- %80
      .loadQ 0,  -- %81
      .pure (.allocaAddr 0 644) [],  -- %82
      .store .X64 0 65,  -- effect
      .pure (.const64 0x68#64) [],  -- %83
      .pure .add64 [82, 0],  -- %84
      .load .W32 false false 0,  -- %85
      .pure (.allocaAddr 0 100) [],  -- %86
      .storePairQ 0 12 5,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %87
      .pure (.const64 0x68#64) [],  -- %88
      .pure .add64 [1, 0],  -- %89
      .loadQ 0,  -- %90
      .pure (.allocaAddr 0 372) [],  -- %91
      .pure (.const64 0x78#64) [],  -- %92
      .pure .add64 [1, 0],  -- %93
      .loadQ 0,  -- %94
      .pure (.allocaAddr 0 12) [],  -- %95
      .store .W32 0 10,  -- effect
      .pure (.allocaAddr 0 132) [],  -- %96
      .storePairQ 0 6 2,  -- effect
      .pure (.allocaAddr 0 1220) [],  -- %97
      .loadPairQ 0,  -- %98..%99
      .pure (.allocaAddr 0 656) [],  -- %100
      .pure .trunc64to32 [98],  -- %101
      .store .B8 1 0,  -- effect
      .pure (.const64 0x0#64) [],  -- %102
      .pure .or64 [0, 79],  -- %103
      .pure (.allocaAddr 0 36) [],  -- %104
      .storePairQ 0 6 5,  -- effect
      .pure (.allocaAddr 0 1220) [],  -- %105
      .pure (.const64 0x20#64) [],  -- %106
      .pure .add64 [1, 0],  -- %107
      .loadQ 0,  -- %108
      .pure (.allocaAddr 0 68) [],  -- %109
      .storePairQ 0 1 88,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %110
      .pure (.allocaAddr 0 28) [],  -- %111
      .call 8 [1, 0, 79] 0,  -- call (void)
      .pure (.allocaAddr 0 372) [],  -- %112
      .load .W32 false false 0,  -- %113
      .pure (.const32 0x2#32) [],  -- %114
      .pure .sub32 [1, 0],  -- %115
      .pure .subFlags32 [2, 1],  -- %116
      .pure .zext32to64 [3]  -- %117
    ],
    term := .condBr (.flags .NE 1) 22 [114, 0, 14, 113, 112, 111] 10 [114, 112] }

def natBug38TryDecrypt_ir_21 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .ret [] }

def natBug38TryDecrypt_ir_22 : BasicBlock :=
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
      .pure (.allocaAddr 0 676) [],  -- %23
      .pure (.const64 0xa0#64) [],  -- %24
      .pure .add64 [1, 0],  -- %25
      .storeQ 0 11,  -- effect
      .pure .zext32to64 [3],  -- %26
      .pure .zext32to64 [18],  -- %27
      .pure .zext32to64 [7],  -- %28
      .pure .zext32to64 [6]  -- %29
    ],
    term := .condBr (.flags .NE 11) 30 [27, 26, 3, 25, 24] 23 [19, 27, 2, 1, 0, 26, 25, 24] }

def natBug38TryDecrypt_ir_23 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 676) [],  -- %8
      .pure (.const64 0xa0#64) [],  -- %9
      .pure .add64 [1, 0],  -- %10
      .loadQ 0,  -- %11
      .pure (.allocaAddr 0 676) [],  -- %12
      .pure (.const64 0x4#64) [],  -- %13
      .pure .add64 [1, 0],  -- %14
      .store .X64 0 14,  -- effect
      .pure (.const64 0x0#64) [],  -- %15
      .pure .or64 [0, 14],  -- %16
      .pure (.allocaAddr 0 676) [],  -- %17
      .pure .trunc64to32 [15],  -- %18
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %19
      .pure (.const64 0x120#64) [],  -- %20
      .pure .add64 [1, 0],  -- %21
      .storeQ 0 10,  -- effect
      .pure (.allocaAddr 0 688) [],  -- %22
      .pure .trunc64to32 [19],  -- %23
      .store .W32 1 0  -- effect
    ],
    term := .jump 24 [19, 7, 18, 17, 16] }

def natBug38TryDecrypt_ir_24 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x1#32) [],  -- %5
      .pure (.allocaAddr 0 676) [],  -- %6
      .loadQ 0,  -- %7
      .pure (.allocaAddr 0 372) [],  -- %8
      .pure (.const64 0x120#64) [],  -- %9
      .pure .add64 [1, 0],  -- %10
      .loadQ 0,  -- %11
      .pure (.allocaAddr 0 924) [],  -- %12
      .pure .zext32to64 [7],  -- %13
      .store .X64 1 0,  -- effect
      .pure (.const32 0x20#32) [],  -- %14
      .pure (.allocaAddr 0 20) [],  -- %15
      .load .X64 false true 0,  -- %16
      .pure (.const32 0xffff#32) [],  -- %17
      .pure .and32 [3, 0],  -- %18
      .pure (.const32 0x60000000#32) [],  -- %19
      .pure .or32 [1, 0],  -- %20
      .pure (.symAddr 37 0) [],  -- %21
      .pure (.allocaAddr 0 980) [],  -- %22
      .pure .zext32to64 [2],  -- %23
      .store .X64 1 0,  -- effect
      .pure (.allocaAddr 0 708) [],  -- %24
      .pure .trunc64to32 [24],  -- %25
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 676) [],  -- %26
      .pure (.const64 0x10#64) [],  -- %27
      .pure .add64 [1, 0],  -- %28
      .storeQ 0 21,  -- effect
      .pure (.allocaAddr 0 676) [],  -- %29
      .pure (.const64 0x24#64) [],  -- %30
      .pure .add64 [1, 0],  -- %31
      .storeQ 0 20,  -- effect
      .pure (.allocaAddr 0 916) [],  -- %32
      .pure (.const64 0x0#64) [],  -- %33
      .store .X64 1 0,  -- effect
      .pure (.allocaAddr 0 932) [],  -- %34
      .pure (.const64 0x0#64) [],  -- %35
      .store .X64 1 0,  -- effect
      .pure (.allocaAddr 0 964) [],  -- %36
      .pure (.allocaAddr 0 916) [],  -- %37
      .store .X64 1 0,  -- effect
      .pure (.allocaAddr 0 972) [],  -- %38
      .store .X64 0 17,  -- effect
      .pure (.allocaAddr 0 964) [],  -- %39
      .call 23 [23, 0] 1,  -- %40
      .pure .trunc64to32 [0]  -- %41
    ],
    term := .condBr (.neZero32 0) 79 [] 25 [40, 39, 38, 37] }

def natBug38TryDecrypt_ir_25 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 924) [],  -- %4
      .load .X64 false true 0,  -- %5
      .pure (.allocaAddr 0 932) [],  -- %6
      .load .X64 false true 0,  -- %7
      .pure (.allocaAddr 0 12) [],  -- %8
      .load .W32 false false 0,  -- %9
      .pure (.allocaAddr 0 916) [],  -- %10
      .load .X64 false true 0,  -- %11
      .pure (.const64 0x38#64) [],  -- %12
      .pure .add64 [12, 0],  -- %13
      .pure (.const32 0x0#32) [],  -- %14
      .pure .trunc64to32 [13],  -- %15
      .pure .or32 [1, 0],  -- %16
      .pure (.const64 0x0#64) [],  -- %17
      .pure .or64 [0, 12],  -- %18
      .pure (.allocaAddr 0 0) [],  -- %19
      .pure .trunc64to32 [18],  -- %20
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %21
      .pure (.allocaAddr 0 28) [],  -- %22
      .pure (.allocaAddr 0 692) [],  -- %23
      .pure .zext32to64 [14],  -- %24
      .pure .zext32to64 [8],  -- %25
      .call 7 [4, 3, 12, 2, 1, 0, 7, 18] 0,  -- call (void)
      .pure (.allocaAddr 0 372) [],  -- %26
      .load .W32 false false 0,  -- %27
      .pure (.const32 0x2#32) [],  -- %28
      .pure .sub32 [1, 0],  -- %29
      .pure .subFlags32 [2, 1],  -- %30
      .pure .zext32to64 [3]  -- %31
    ],
    term := .condBr (.flags .NE 1) 35 [20, 31, 26, 0, 29, 28] 26 [20, 26, 29, 28] }

def natBug38TryDecrypt_ir_29 : BasicBlock :=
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
      .call 24 [2, 1, 0] 1,  -- %18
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
    term := .jump 21 [] }

def natBug38TryDecrypt_ir_30 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 52) [],  -- %5
      .load .W32 false false 0,  -- %6
      .pure (.const32 0x1#32) [],  -- %7
      .pure .sub32 [1, 0],  -- %8
      .pure .subFlags32 [2, 1]  -- %9
    ],
    term := .condBr (.flags .NE 0) 44 [7, 6] 31 [9, 8, 6, 5] }

def natBug38TryDecrypt_ir_31 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 88) [],  -- %4
      .loadQ 0,  -- %5
      .pure (.allocaAddr 0 104) [],  -- %6
      .loadQ 0,  -- %7
      .pure (.const128 0x0#128) [],  -- %8
      .pure (.allocaAddr 0 172) [],  -- %9
      .loadQ 0,  -- %10
      .pure (.allocaAddr 0 676) [],  -- %11
      .pure (.const64 0xb0#64) [],  -- %12
      .pure .add64 [1, 0],  -- %13
      .storePairQ 0 8 6,  -- effect
      .pure (.allocaAddr 0 156) [],  -- %14
      .loadQ 0,  -- %15
      .pure (.const64 0x38#64) [],  -- %16
      .pure .add64 [16, 0],  -- %17
      .pure (.const64 0x0#64) [],  -- %18
      .pure .or64 [0, 18],  -- %19
      .pure (.allocaAddr 0 676) [],  -- %20
      .pure (.const64 0xd0#64) [],  -- %21
      .pure .add64 [1, 0],  -- %22
      .storePairQ 0 7 12,  -- effect
      .pure (.allocaAddr 0 156) [],  -- %23
      .storeQ 0 15,  -- effect
      .pure (.allocaAddr 0 172) [],  -- %24
      .storeQ 0 16,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %25
      .pure (.allocaAddr 0 884) [],  -- %26
      .pure (.allocaAddr 0 852) [],  -- %27
      .call 12 [2, 1, 10, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 372) [],  -- %28
      .load .W32 false false 0,  -- %29
      .pure .zext32to64 [0]  -- %30
    ],
    term := .condBr (.bitZero64 0 0) 45 [29, 11, 28, 27] 32 [28, 11, 29, 27] }

def natBug38TryDecrypt_ir_32 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 372) [],  -- %4
      .pure (.const64 0x10#64) [],  -- %5
      .pure .add64 [1, 0],  -- %6
      .loadQ 0,  -- %7
      .pure (.allocaAddr 0 372) [],  -- %8
      .pure (.const64 0x24#64) [],  -- %9
      .pure .add64 [1, 0],  -- %10
      .loadQ 0,  -- %11
      .pure (.allocaAddr 0 380) [],  -- %12
      .load .X64 false true 0,  -- %13
      .pure (.allocaAddr 0 404) [],  -- %14
      .load .W32 false false 0,  -- %15
      .pure (.allocaAddr 0 424) [],  -- %16
      .load .W32 false false 0,  -- %17
      .pure (.allocaAddr 0 676) [],  -- %18
      .storeQ 0 11,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %19
      .pure (.const64 0x120#64) [],  -- %20
      .pure .add64 [1, 0],  -- %21
      .storeQ 0 10,  -- effect
      .pure (.const64 0x2#64) [],  -- %22
      .pure .add64 [9, 0],  -- %23
      .pure .addFlags64 [10, 1],  -- %24
      .pure .zext32to64 [9],  -- %25
      .pure .zext32to64 [8],  -- %26
      .pure .zext32to64 [11]  -- %27
    ],
    term := .condBr (.flags .NE 3) 12 [2, 1, 27, 14] 33 [0, 26, 25, 27, 24] }

def natBug38TryDecrypt_ir_33 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .jump 24 [4, 3, 2, 1, 0] }

def natBug38TryDecrypt_ir_35 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 380) [],  -- %6
      .loadPair64 0,  -- %7..%8
      .pure (.allocaAddr 0 372) [],  -- %9
      .pure (.const64 0x18#64) [],  -- %10
      .pure .add64 [1, 0],  -- %11
      .loadQ 0,  -- %12
      .pure (.allocaAddr 0 372) [],  -- %13
      .pure (.const64 0x28#64) [],  -- %14
      .pure .add64 [1, 0],  -- %15
      .loadQ 0,  -- %16
      .pure (.allocaAddr 0 372) [],  -- %17
      .pure (.const64 0x38#64) [],  -- %18
      .pure .add64 [1, 0],  -- %19
      .loadQ 0,  -- %20
      .pure (.allocaAddr 0 372) [],  -- %21
      .pure (.const64 0x48#64) [],  -- %22
      .pure .add64 [1, 0],  -- %23
      .loadQ 0,  -- %24
      .pure (.allocaAddr 0 376) [],  -- %25
      .load .W32 false false 0,  -- %26
      .pure (.allocaAddr 0 1220) [],  -- %27
      .storePairQ 0 15 11,  -- effect
      .pure (.allocaAddr 0 12) [],  -- %28
      .store .X64 0 21,  -- effect
      .pure (.allocaAddr 0 916) [],  -- %29
      .pure (.const64 0x80#64) [],  -- %30
      .pure .add64 [1, 0],  -- %31
      .storePairQ 0 19 15,  -- effect
      .pure (.allocaAddr 0 916) [],  -- %32
      .pure (.const64 0xa0#64) [],  -- %33
      .pure .add64 [1, 0],  -- %34
      .storePairQ 0 14 10,  -- effect
      .pure .zext32to64 [8],  -- %35
      .pure .zext32to64 [9]  -- %36
    ],
    term := .condBr (.eqZero64 36) 37 [35, 28, 33, 1, 32, 31] 36 [34, 36, 35, 28, 33, 0, 32, 31] }

def natBug38TryDecrypt_ir_36 : BasicBlock :=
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
    term := .jump 37 [11, 10, 9, 8, 7, 6] }

def natBug38TryDecrypt_ir_37 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %6
      .pure .or64 [0, 6],  -- %7
      .pure (.allocaAddr 0 1220) [],  -- %8
      .pure (.allocaAddr 0 204) [],  -- %9
      .call 3 [1, 0, 2] 0,  -- call (void)
      .pure (.allocaAddr 0 1348) [],  -- %10
      .pure (.const64 0xffffffffffffff80#64) [],  -- %11
      .pure .add64 [1, 0],  -- %12
      .load .X64 false true 0,  -- %13
      .pure (.const64 0x1#64) [],  -- %14
      .pure .add64 [1, 0],  -- %15
      .pure .addFlags64 [2, 1]  -- %16
    ],
    term := .condBr (.flags .EQ 0) 49 [14, 12, 15] 38 [3, 15, 14, 13, 16, 12, 11] }

def natBug38TryDecrypt_ir_38 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 1220) [],  -- %7
      .pure (.const64 0x10#64) [],  -- %8
      .pure .add64 [1, 0],  -- %9
      .loadPairQ 0,  -- %10..%11
      .pure (.allocaAddr 0 1348) [],  -- %12
      .pure (.const64 0xffffffffffffff88#64) [],  -- %13
      .pure .add64 [1, 0],  -- %14
      .load .X64 false true 0,  -- %15
      .pure (.allocaAddr 0 676) [],  -- %16
      .pure (.const64 0x40#64) [],  -- %17
      .pure .add64 [1, 0],  -- %18
      .storePairQ 0 8 7,  -- effect
      .pure (.allocaAddr 0 676) [],  -- %19
      .pure (.const64 0x48#64) [],  -- %20
      .pure .add64 [1, 0],  -- %21
      .loadQ 0,  -- %22
      .pure (.allocaAddr 0 764) [],  -- %23
      .load .X64 false true 0,  -- %24
      .pure (.allocaAddr 0 916) [],  -- %25
      .pure (.const64 0xd0#64) [],  -- %26
      .pure .add64 [1, 0],  -- %27
      .storeQ 0 5,  -- effect
      .pure (.allocaAddr 0 1348) [],  -- %28
      .pure (.const64 0xffffffffffffff30#64) [],  -- %29
      .pure .add64 [1, 0],  -- %30
      .store .X64 0 6  -- effect
    ],
    term := .condBr (.eqZero64 30) 40 [29, 28, 27, 26, 25, 24] 39 [15, 30, 29, 28, 27, 26, 25, 24] }

def natBug38TryDecrypt_ir_39 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x1#32) [],  -- %8
      .pure .zext32to64 [0],  -- %9
      .call 1 [9, 8, 0] 0  -- call (void)
    ],
    term := .jump 40 [7, 6, 5, 4, 3, 2] }

def natBug38TryDecrypt_ir_40 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 916) [],  -- %6
      .pure (.const64 0x80#64) [],  -- %7
      .pure .add64 [1, 0],  -- %8
      .loadPairQ 0,  -- %9..%10
      .pure (.allocaAddr 0 12) [],  -- %11
      .load .X64 false true 0,  -- %12
      .pure (.allocaAddr 0 372) [],  -- %13
      .pure .trunc64to32 [12],  -- %14
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %15
      .pure (.const64 0x18#64) [],  -- %16
      .pure .add64 [1, 0],  -- %17
      .storeQ 0 8,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %18
      .pure (.const64 0x28#64) [],  -- %19
      .pure .add64 [1, 0],  -- %20
      .storeQ 0 10,  -- effect
      .pure (.allocaAddr 0 916) [],  -- %21
      .pure (.const64 0xa0#64) [],  -- %22
      .pure .add64 [1, 0],  -- %23
      .loadPairQ 0,  -- %24..%25
      .pure (.allocaAddr 0 380) [],  -- %26
      .storePair64 0 14 26,  -- effect
      .pure (.allocaAddr 0 376) [],  -- %27
      .pure .trunc64to32 [25],  -- %28
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %29
      .pure (.const64 0x38#64) [],  -- %30
      .pure .add64 [1, 0],  -- %31
      .storeQ 0 7,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %32
      .pure (.const64 0x48#64) [],  -- %33
      .pure .add64 [1, 0],  -- %34
      .storeQ 0 9,  -- effect
      .pure (.allocaAddr 0 1220) [],  -- %35
      .pure (.allocaAddr 0 372) [],  -- %36
      .pure (.allocaAddr 0 1124) [],  -- %37
      .call 18 [2, 1, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 20) [],  -- %38
      .load .X64 false true 0,  -- %39
      .pure (.allocaAddr 0 4) [],  -- %40
      .load .X64 false true 0,  -- %41
      .pure (.const64 0x0#64) [],  -- %42
      .pure .or64 [0, 39],  -- %43
      .pure (.const32 0x20#32) [],  -- %44
      .pure (.allocaAddr 0 372) [],  -- %45
      .pure (.allocaAddr 0 260) [],  -- %46
      .pure (.allocaAddr 0 228) [],  -- %47
      .pure (.allocaAddr 0 1252) [],  -- %48
      .pure .zext32to64 [4],  -- %49
      .call 17 [4, 6, 10, 8, 3, 2, 1, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 372) [],  -- %50
      .load .X64 false true 0,  -- %51
      .pure (.allocaAddr 0 380) [],  -- %52
      .load .B8 false false 0,  -- %53
      .pure (.const64 0x2#64) [],  -- %54
      .pure .add64 [3, 0],  -- %55
      .pure .addFlags64 [4, 1],  -- %56
      .pure .zext32to64 [3],  -- %57
      .pure .zext32to64 [4]  -- %58
    ],
    term := .condBr (.flags .NE 2) 51 [1, 54, 7] 41 [0, 55, 54, 53] }

def natBug38TryDecrypt_ir_41 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.bitZero64 3 0) 55 [1] 42 [2, 1, 0] }

def natBug38TryDecrypt_ir_42 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0x18#64) [],  -- %3
      .pure .add64 [3, 0],  -- %4
      .loadPair64 0,  -- %5..%6
      .pure (.const32 0x20#32) [],  -- %7
      .pure (.const32 0x10#32) [],  -- %8
      .pure (.allocaAddr 0 916) [],  -- %9
      .pure (.allocaAddr 0 1220) [],  -- %10
      .pure .zext32to64 [3],  -- %11
      .pure (.allocaAddr 0 1284) [],  -- %12
      .pure .zext32to64 [4],  -- %13
      .call 19 [4, 8, 7, 3, 2, 1, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 916) [],  -- %14
      .load .X64 false true 0,  -- %15
      .pure (.allocaAddr 0 0) [],  -- %16
      .load .W32 false false 0,  -- %17
      .pure (.const64 0x1#64) [],  -- %18
      .pure .add64 [3, 0],  -- %19
      .pure .addFlags64 [4, 1],  -- %20
      .pure .zext32to64 [3]  -- %21
    ],
    term := .condBr (.flags .EQ 1) 64 [0, 20] 43 [20, 19] }

def natBug38TryDecrypt_ir_43 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.allocaAddr 0 916) [],  -- %2
      .loadQ 0,  -- %3
      .pure (.allocaAddr 0 932) [],  -- %4
      .load .X64 false true 0,  -- %5
      .pure (.allocaAddr 0 292) [],  -- %6
      .pure (.const64 0x28#64) [],  -- %7
      .pure .add64 [1, 0],  -- %8
      .storeQ 0 5,  -- effect
      .pure (.allocaAddr 0 348) [],  -- %9
      .store .X64 0 4  -- effect
    ],
    term := .jump 29 [9, 8] }

def natBug38TryDecrypt_ir_45 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 372) [],  -- %4
      .pure (.const64 0x24#64) [],  -- %5
      .pure .add64 [1, 0],  -- %6
      .loadQ 0,  -- %7
      .pure (.allocaAddr 0 380) [],  -- %8
      .load .X64 false true 0,  -- %9
      .pure (.allocaAddr 0 372) [],  -- %10
      .pure (.const64 0x10#64) [],  -- %11
      .pure .add64 [1, 0],  -- %12
      .loadQ 0,  -- %13
      .pure (.allocaAddr 0 372) [],  -- %14
      .pure (.const64 0x38#64) [],  -- %15
      .pure .add64 [1, 0],  -- %16
      .loadQ 0,  -- %17
      .pure (.allocaAddr 0 916) [],  -- %18
      .pure (.const64 0x30#64) [],  -- %19
      .pure .add64 [1, 0],  -- %20
      .storeQ 0 13,  -- effect
      .pure (.allocaAddr 0 376) [],  -- %21
      .load .W32 false false 0,  -- %22
      .pure (.const32 0x20#32) [],  -- %23
      .pure (.allocaAddr 0 916) [],  -- %24
      .pure (.const64 0xd4#64) [],  -- %25
      .pure .add64 [1, 0],  -- %26
      .store .X64 0 17,  -- effect
      .pure (.allocaAddr 0 404) [],  -- %27
      .load .W32 false false 0,  -- %28
      .pure (.allocaAddr 0 424) [],  -- %29
      .load .W32 false false 0,  -- %30
      .pure (.allocaAddr 0 1220) [],  -- %31
      .storeQ 0 18,  -- effect
      .pure (.allocaAddr 0 916) [],  -- %32
      .pure (.const64 0xdc#64) [],  -- %33
      .pure .add64 [1, 0],  -- %34
      .storeQ 0 21,  -- effect
      .pure (.allocaAddr 0 916) [],  -- %35
      .pure (.const64 0x30#64) [],  -- %36
      .pure .add64 [1, 0],  -- %37
      .loadQ 0,  -- %38
      .pure (.allocaAddr 0 916) [],  -- %39
      .pure (.const64 0x70#64) [],  -- %40
      .pure .add64 [1, 0],  -- %41
      .storeQ 0 24,  -- effect
      .pure (.allocaAddr 0 1348) [],  -- %42
      .pure (.const64 0xffffffffffffff3c#64) [],  -- %43
      .pure .add64 [1, 0],  -- %44
      .store .W32 0 16,  -- effect
      .pure (.allocaAddr 0 676) [],  -- %45
      .pure (.const64 0xf0#64) [],  -- %46
      .pure .add64 [1, 0],  -- %47
      .storeQ 0 9,  -- effect
      .pure (.allocaAddr 0 916) [],  -- %48
      .pure (.const64 0x70#64) [],  -- %49
      .pure .add64 [1, 0],  -- %50
      .loadQ 0,  -- %51
      .pure (.allocaAddr 0 0) [],  -- %52
      .pure .trunc64to32 [52],  -- %53
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 916) [],  -- %54
      .pure (.const64 0x14#64) [],  -- %55
      .pure .add64 [1, 0],  -- %56
      .storeQ 0 5,  -- effect
      .pure (.const128 0x0#128) [],  -- %57
      .pure (.allocaAddr 0 1348) [],  -- %58
      .pure (.const64 0xffffffffffffff20#64) [],  -- %59
      .pure .add64 [1, 0],  -- %60
      .store .W32 0 38,  -- effect
      .pure (.allocaAddr 0 916) [],  -- %61
      .pure (.const64 0xf0#64) [],  -- %62
      .pure .add64 [1, 0],  -- %63
      .storePairQ 0 46 56,  -- effect
      .pure (.allocaAddr 0 932) [],  -- %64
      .store .W32 0 34,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %65
      .storePairQ 0 8 8,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %66
      .pure .zext32to64 [43],  -- %67
      .call 26 [1, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 403) [],  -- %68
      .load .B8 false false 0,  -- %69
      .pure (.allocaAddr 0 372) [],  -- %70
      .load .B8 false false 0,  -- %71
      .pure (.const32 0x40#32) [],  -- %72
      .pure (.bfm32 0 5) [0, 3],  -- %73
      .pure (.const32 0xf8#32) [],  -- %74
      .pure .and32 [3, 0],  -- %75
      .pure (.allocaAddr 0 372) [],  -- %76
      .store .B8 0 1,  -- effect
      .pure (.allocaAddr 0 403) [],  -- %77
      .store .B8 0 4,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %78
      .loadPairQ 0,  -- %79..%80
      .pure (.allocaAddr 0 1220) [],  -- %81
      .storePairQ 0 2 1,  -- effect
      .pure .zext32to64 [51]  -- %82
    ],
    term := .jump 46 [81, 80, 0, 79] }

def natBug38TryDecrypt_ir_46 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 964) [],  -- %4
      .pure (.allocaAddr 0 1220) [],  -- %5
      .call 5 [1, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 1220) [],  -- %6
      .loadPairQ 0,  -- %7..%8
      .pure (.allocaAddr 0 916) [],  -- %9
      .pure (.const64 0x50#64) [],  -- %10
      .pure .add64 [1, 0],  -- %11
      .storePairQ 0 4 3,  -- effect
      .pure (.allocaAddr 0 1220) [],  -- %12
      .call 22 [0] 0,  -- call (void)
      .pure (.const64 0x38#64) [],  -- %13
      .pure .add64 [13, 0],  -- %14
      .pure (.allocaAddr 0 372) [],  -- %15
      .pure (.allocaAddr 0 1124) [],  -- %16
      .pure (.allocaAddr 0 996) [],  -- %17
      .call 12 [2, 1, 3, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 372) [],  -- %18
      .load .W32 false false 0,  -- %19
      .pure (.const32 0x1#32) [],  -- %20
      .pure .sub32 [1, 0],  -- %21
      .pure .subFlags32 [2, 1]  -- %22
    ],
    term := .condBr (.flags .NE 0) 52 [22, 20, 21, 19] 47 [21, 22, 19] }

def natBug38TryDecrypt_ir_47 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 372) [],  -- %3
      .pure (.const64 0x10#64) [],  -- %4
      .pure .add64 [1, 0],  -- %5
      .loadQ 0,  -- %6
      .pure (.allocaAddr 0 380) [],  -- %7
      .load .X64 false true 0,  -- %8
      .pure (.allocaAddr 0 372) [],  -- %9
      .pure (.const64 0x24#64) [],  -- %10
      .pure .add64 [1, 0],  -- %11
      .loadQ 0,  -- %12
      .pure (.allocaAddr 0 404) [],  -- %13
      .load .W32 false false 0,  -- %14
      .pure (.allocaAddr 0 424) [],  -- %15
      .load .W32 false false 0,  -- %16
      .pure (.allocaAddr 0 0) [],  -- %17
      .load .W32 false false 0,  -- %18
      .pure (.allocaAddr 0 676) [],  -- %19
      .storeQ 0 13,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %20
      .pure (.const64 0x120#64) [],  -- %21
      .pure .add64 [1, 0],  -- %22
      .storeQ 0 10,  -- effect
      .pure (.const64 0x2#64) [],  -- %23
      .pure .add64 [15, 0],  -- %24
      .pure .addFlags64 [16, 1],  -- %25
      .pure .zext32to64 [11],  -- %26
      .pure .zext32to64 [10],  -- %27
      .pure .zext32to64 [13],  -- %28
      .pure .zext32to64 [10]  -- %29
    ],
    term := .condBr (.flags .NE 4) 12 [3, 2, 29, 21] 48 [1, 28, 0, 29, 27] }

def natBug38TryDecrypt_ir_48 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .jump 24 [4, 3, 2, 1, 0] }

def natBug38TryDecrypt_ir_52 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 152) [],  -- %4
      .load .W32 false false 0,  -- %5
      .pure (.allocaAddr 0 372) [],  -- %6
      .pure (.const64 0x38#64) [],  -- %7
      .pure .add64 [1, 0],  -- %8
      .loadQ 0,  -- %9
      .pure (.const64 0x38#64) [],  -- %10
      .pure .add64 [10, 0],  -- %11
      .pure (.allocaAddr 0 372) [],  -- %12
      .pure (.const64 0x24#64) [],  -- %13
      .pure .add64 [1, 0],  -- %14
      .loadQ 0,  -- %15
      .pure (.allocaAddr 0 372) [],  -- %16
      .pure (.const64 0x10#64) [],  -- %17
      .pure .add64 [1, 0],  -- %18
      .loadQ 0,  -- %19
      .pure (.allocaAddr 0 404) [],  -- %20
      .load .W32 false false 0,  -- %21
      .pure (.const32 0x0#32) [],  -- %22
      .pure .sub32 [17, 0],  -- %23
      .pure .subFlags32 [18, 1],  -- %24
      .pure (.const32 0x0#32) [],  -- %25
      .pure (.const32 0x0#32) [],  -- %26
      .pure (.csinc32 .EQ) [1, 0, 2],  -- %27
      .pure (.allocaAddr 0 916) [],  -- %28
      .pure (.const64 0x110#64) [],  -- %29
      .pure .add64 [1, 0],  -- %30
      .storePairQ 0 21 15,  -- effect
      .pure (.allocaAddr 0 424) [],  -- %31
      .load .W32 false false 0,  -- %32
      .pure .sub32 [27, 5],  -- %33
      .pure (.allocaAddr 0 376) [],  -- %34
      .load .W32 false false 0,  -- %35
      .pure (.allocaAddr 0 28) [],  -- %36
      .pure (.const64 0x8c#64) [],  -- %37
      .pure .add64 [1, 0],  -- %38
      .storeQ 0 19,  -- effect
      .pure (.allocaAddr 0 196) [],  -- %39
      .store .W32 0 6,  -- effect
      .pure (.allocaAddr 0 380) [],  -- %40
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
      .pure .zext32to64 [18]  -- %51
    ],
    term := .condBr (.bitZero64 3 63) 61 [4, 0, 1, 50, 51, 49, 48] 53 [] }

def natBug38TryDecrypt_ir_61 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [0, 7],  -- %8
      .pure .trunc64to32 [7]  -- %9
    ],
    term := .condBr (.eqZero64 7) 66 [7, 1, 0, 6, 5, 4, 3] 62 [1, 7, 0, 6, 5, 4, 3] }

def natBug38TryDecrypt_ir_62 : BasicBlock :=
  { params := [.i64, .i64, .i32, .i64, .i64, .i64, .i64],
    ops := [
      .call 2 [] 0,  -- call (void)
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [0, 6],  -- %8
      .pure (.const32 0x1#32) [],  -- %9
      .pure (.const32 0x1#32) [],  -- %10
      .pure .zext32to64 [1],  -- %11
      .call 0 [3, 0] 1  -- %12
    ],
    term := .condBr (.eqZero64 0) 54 [] 63 [12, 11, 0, 10, 9, 8, 7, 6] }

def natBug38TryDecrypt_ir_63 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i32, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %8
      .pure .or64 [0, 7],  -- %9
      .pure (.const64 0x0#64) [],  -- %10
      .pure .or64 [0, 10],  -- %11
      .call 24 [9, 0, 2] 1  -- %12
    ],
    term := .jump 67 [10, 11, 12, 9, 8, 7, 6, 5] }

def natBug38TryDecrypt_ir_66 : BasicBlock :=
  { params := [.i64, .i64, .i32, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x1#32) [],  -- %7
      .pure .zext32to64 [0]  -- %8
    ],
    term := .jump 67 [0, 8, 7, 6, 5, 4, 3, 2] }

def natBug38TryDecrypt_ir_67 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i32, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 372) [],  -- %8
      .pure (.allocaAddr 0 916) [],  -- %9
      .call 6 [1, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 44) [],  -- %10
      .load .X64 false true 0,  -- %11
      .pure (.allocaAddr 0 28) [],  -- %12
      .load .X64 false true 0,  -- %13
      .pure .sub64 [2, 0],  -- %14
      .pure .subFlags64 [3, 1]  -- %15
    ],
    term := .condBr (.flags .NE 0) 69 [4, 15, 14, 13, 12, 11, 10, 9, 8] 68 [4, 15, 14, 13, 12, 11, 10, 9, 8] }

def natBug38TryDecrypt_ir_68 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i32, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 28) [],  -- %9
      .call 14 [0] 0  -- call (void)
    ],
    term := .jump 69 [9, 8, 7, 6, 5, 4, 3, 2, 1] }

def natBug38TryDecrypt_ir_69 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i32, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x68#32) [],  -- %9
      .pure (.allocaAddr 0 36) [],  -- %10
      .load .X64 false true 0,  -- %11
      .pure .zext32to64 [2],  -- %12
      .pure .madd64 [12, 0, 1],  -- %13
      .pure (.const64 0x1#64) [],  -- %14
      .pure .add64 [14, 0],  -- %15
      .storePair64 2 13 14,  -- effect
      .pure (.const32 0x1#32) [],  -- %16
      .pure (.const64 0x20#64) [],  -- %17
      .pure .add64 [4, 0],  -- %18
      .pure .zext32to64 [2],  -- %19
      .pure (.const64 0x0#64) [],  -- %20
      .storePair64 2 1 0,  -- effect
      .pure (.const32 0x8#32) [],  -- %21
      .pure (.const64 0x10#64) [],  -- %22
      .pure .add64 [9, 0],  -- %23
      .pure (.const64 0x0#64) [],  -- %24
      .storePair64 1 22 0,  -- effect
      .pure (.const64 0x30#64) [],  -- %25
      .pure .add64 [12, 0],  -- %26
      .pure (.const64 0x0#64) [],  -- %27
      .pure .zext32to64 [6],  -- %28
      .storePair64 2 1 0,  -- effect
      .pure (.const64 0x40#64) [],  -- %29
      .pure .add64 [16, 0],  -- %30
      .pure (.const64 0x0#64) [],  -- %31
      .store .X64 1 0,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %32
      .loadQ 0,  -- %33
      .pure (.const64 0x48#64) [],  -- %34
      .pure .add64 [21, 0],  -- %35
      .storeQ 0 2,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %36
      .pure (.const64 0x10#64) [],  -- %37
      .pure .add64 [1, 0],  -- %38
      .loadQ 0,  -- %39
      .pure (.const64 0x58#64) [],  -- %40
      .pure .add64 [27, 0],  -- %41
      .storeQ 0 2,  -- effect
      .pure (.allocaAddr 0 44) [],  -- %42
      .store .X64 0 27  -- effect
    ],
    term := .condBr (.eqZero64 40) 71 [27, 38, 37, 36, 35, 34] 70 [39, 40, 38, 37, 36, 35, 34] }

def natBug38TryDecrypt_ir_70 : BasicBlock :=
  { params := [.i64, .i64, .i32, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [0, 7],  -- %8
      .pure (.const64 0x0#64) [],  -- %9
      .pure .or64 [0, 8],  -- %10
      .pure (.const32 0x1#32) [],  -- %11
      .pure .zext32to64 [0],  -- %12
      .call 1 [4, 2, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 44) [],  -- %13
      .load .X64 false true 0  -- %14
    ],
    term := .jump 71 [0, 12, 11, 10, 9, 8] }

def natBug38TryDecrypt_ir_71 : BasicBlock :=
  { params := [.i64, .i32, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x6#64) [],  -- %6
      .pure .sub64 [6, 0],  -- %7
      .pure .subFlags64 [7, 1]  -- %8
    ],
    term := .condBr (.flags .CC 0) 75 [7, 6, 5, 4, 3] 72 [8, 7, 6, 5, 4, 3] }

def natBug38TryDecrypt_ir_72 : BasicBlock :=
  { params := [.i64, .i32, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .jump 73 [5, 4, 3, 2, 1, 0] }

def natBug38TryDecrypt_ir_73 : BasicBlock :=
  { params := [.i64, .i32, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 36) [],  -- %6
      .load .X64 false true 0,  -- %7
      .pure (.const32 0x68#32) [],  -- %8
      .pure (.const64 0xffffffffffffff98#64) [],  -- %9
      .pure .zext32to64 [1],  -- %10
      .pure .madd64 [10, 0, 1],  -- %11
      .pure (.const64 0x28#64) [],  -- %12
      .pure .add64 [5, 0],  -- %13
      .loadQ 0,  -- %14
      .load .X64 false true 7,  -- %15
      .pure (.const64 0x68#64) [],  -- %16
      .pure .add64 [9, 0],  -- %17
      .pure (.allocaAddr 0 1220) [],  -- %18
      .pure (.const64 0x20#64) [],  -- %19
      .pure .add64 [1, 0],  -- %20
      .storeQ 0 6,  -- effect
      .pure (.const64 0x38#64) [],  -- %21
      .pure .add64 [14, 0],  -- %22
      .loadQ 0,  -- %23
      .pure (.allocaAddr 0 1220) [],  -- %24
      .pure (.const64 0x30#64) [],  -- %25
      .pure .add64 [1, 0],  -- %26
      .storeQ 0 3,  -- effect
      .pure (.const64 0x48#64) [],  -- %27
      .pure .add64 [20, 0],  -- %28
      .loadQ 0,  -- %29
      .pure (.allocaAddr 0 1220) [],  -- %30
      .pure (.const64 0x40#64) [],  -- %31
      .pure .add64 [1, 0],  -- %32
      .storeQ 0 3,  -- effect
      .pure (.const64 0x58#64) [],  -- %33
      .pure .add64 [26, 0],  -- %34
      .loadQ 0,  -- %35
      .pure (.allocaAddr 0 1220) [],  -- %36
      .pure (.const64 0x50#64) [],  -- %37
      .pure .add64 [1, 0],  -- %38
      .storeQ 0 3,  -- effect
      .pure (.const64 0x8#64) [],  -- %39
      .pure .add64 [32, 0],  -- %40
      .loadQ 0,  -- %41
      .pure (.allocaAddr 0 1220) [],  -- %42
      .storeQ 0 1,  -- effect
      .pure (.const64 0x18#64) [],  -- %43
      .pure .add64 [36, 0],  -- %44
      .loadQ 0,  -- %45
      .pure (.allocaAddr 0 1220) [],  -- %46
      .pure (.const64 0x10#64) [],  -- %47
      .pure .add64 [1, 0],  -- %48
      .storeQ 0 3,  -- effect
      .call 25 [41, 31, 37] 1,  -- %49
      .pure (.const64 0x1#64) [],  -- %50
      .pure .sub64 [50, 0],  -- %51
      .pure (.const64 0x1#64) [],  -- %52
      .pure .add64 [37, 0],  -- %53
      .pure .addFlags64 [38, 1],  -- %54
      .pure (.allocaAddr 0 44) [],  -- %55
      .store .X64 0 4  -- effect
    ],
    term := .condBr (.flags .EQ 1) 81 [] 74 [40, 54, 53, 52, 51, 50] }

def natBug38TryDecrypt_ir_74 : BasicBlock :=
  { params := [.i64, .i32, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 1220) [],  -- %6
      .pure (.const64 0x20#64) [],  -- %7
      .pure .add64 [1, 0],  -- %8
      .loadPairQ 0,  -- %9..%10
      .pure (.allocaAddr 0 372) [],  -- %11
      .store .X64 0 11,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %12
      .pure (.const64 0x28#64) [],  -- %13
      .pure .add64 [1, 0],  -- %14
      .storeQ 0 5,  -- effect
      .pure (.allocaAddr 0 1220) [],  -- %15
      .pure (.const64 0x40#64) [],  -- %16
      .pure .add64 [1, 0],  -- %17
      .loadPairQ 0,  -- %18..%19
      .pure (.allocaAddr 0 372) [],  -- %20
      .pure (.const64 0x38#64) [],  -- %21
      .pure .add64 [1, 0],  -- %22
      .storeQ 0 12,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %23
      .pure (.const64 0x58#64) [],  -- %24
      .pure .add64 [1, 0],  -- %25
      .storeQ 0 6,  -- effect
      .pure (.allocaAddr 0 1220) [],  -- %26
      .loadPairQ 0,  -- %27..%28
      .pure (.allocaAddr 0 372) [],  -- %29
      .pure (.const64 0x48#64) [],  -- %30
      .pure .add64 [1, 0],  -- %31
      .storeQ 0 13,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %32
      .pure (.const64 0x8#64) [],  -- %33
      .pure .add64 [1, 0],  -- %34
      .storeQ 0 7,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %35
      .pure (.const64 0x18#64) [],  -- %36
      .pure .add64 [1, 0],  -- %37
      .storeQ 0 9,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %38
      .call 27 [0] 0,  -- call (void)
      .pure (.allocaAddr 0 44) [],  -- %39
      .load .X64 false true 0,  -- %40
      .pure (.const64 0x5#64) [],  -- %41
      .pure .sub64 [1, 0],  -- %42
      .pure .subFlags64 [2, 1]  -- %43
    ],
    term := .condBr (.flags .HI 0) 73 [3, 42, 41, 40, 39, 38] 75 [42, 41, 40, 39, 38] }

def natBug38TryDecrypt_ir_75 : BasicBlock :=
  { params := [.i32, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x1#32) [],  -- %5
      .pure (.allocaAddr 0 916) [],  -- %6
      .pure (.const64 0x110#64) [],  -- %7
      .pure .add64 [1, 0],  -- %8
      .loadPairQ 0,  -- %9..%10
      .pure (.allocaAddr 0 916) [],  -- %11
      .pure (.const64 0x30#64) [],  -- %12
      .pure .add64 [1, 0],  -- %13
      .loadPairQ 0,  -- %14..%15
      .pure (.allocaAddr 0 0) [],  -- %16
      .load .W32 false false 0,  -- %17
      .pure (.allocaAddr 0 52) [],  -- %18
      .store .W32 0 13,  -- effect
      .pure (.allocaAddr 0 916) [],  -- %19
      .pure (.const64 0xc0#64) [],  -- %20
      .pure .add64 [1, 0],  -- %21
      .storeQ 0 11,  -- effect
      .pure (.allocaAddr 0 28) [],  -- %22
      .pure (.const64 0x5c#64) [],  -- %23
      .pure .add64 [1, 0],  -- %24
      .storeQ 0 14,  -- effect
      .pure (.allocaAddr 0 916) [],  -- %25
      .pure (.const64 0x50#64) [],  -- %26
      .pure .add64 [1, 0],  -- %27
      .loadPairQ 0,  -- %28..%29
      .pure (.allocaAddr 0 916) [],  -- %30
      .pure (.const64 0x80#64) [],  -- %31
      .pure .add64 [1, 0],  -- %32
      .storePairQ 0 18 17,  -- effect
      .pure (.allocaAddr 0 28) [],  -- %33
      .pure (.const64 0x2c#64) [],  -- %34
      .pure .add64 [1, 0],  -- %35
      .storeQ 0 20,  -- effect
      .pure (.allocaAddr 0 28) [],  -- %36
      .pure (.const64 0x1c#64) [],  -- %37
      .pure .add64 [1, 0],  -- %38
      .storeQ 0 24,  -- effect
      .pure (.allocaAddr 0 916) [],  -- %39
      .pure (.const64 0xf0#64) [],  -- %40
      .pure .add64 [1, 0],  -- %41
      .loadPairQ 0,  -- %42..%43
      .pure (.allocaAddr 0 28) [],  -- %44
      .pure (.const64 0x4c#64) [],  -- %45
      .pure .add64 [1, 0],  -- %46
      .storeQ 0 17,  -- effect
      .pure (.allocaAddr 0 28) [],  -- %47
      .pure (.const64 0x3c#64) [],  -- %48
      .pure .add64 [1, 0],  -- %49
      .storeQ 0 21,  -- effect
      .pure (.allocaAddr 0 916) [],  -- %50
      .pure (.const64 0xa0#64) [],  -- %51
      .pure .add64 [1, 0],  -- %52
      .storePairQ 0 24 23,  -- effect
      .pure (.allocaAddr 0 136) [],  -- %53
      .store .W32 0 53,  -- effect
      .pure (.allocaAddr 0 140) [],  -- %54
      .storeQ 0 45,  -- effect
      .pure (.allocaAddr 0 676) [],  -- %55
      .storeQ 0 12,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %56
      .pure (.const64 0x120#64) [],  -- %57
      .pure .add64 [1, 0],  -- %58
      .storeQ 0 16,  -- effect
      .pure .zext32to64 [41]  -- %59
    ],
    term := .jump 24 [58, 57, 0, 56, 55] }

def natBug38TryDecryptIrOverrides : List (Nat × BasicBlock) := [
  (0, natBug38TryDecrypt_ir_0), (1, natBug38TryDecrypt_ir_1),
  (6, natBug38TryDecrypt_ir_6), (7, natBug38TryDecrypt_ir_7),
  (8, natBug38TryDecrypt_ir_8), (9, natBug38TryDecrypt_ir_9),
  (21, natBug38TryDecrypt_ir_21), (22, natBug38TryDecrypt_ir_22),
  (23, natBug38TryDecrypt_ir_23), (24, natBug38TryDecrypt_ir_24),
  (25, natBug38TryDecrypt_ir_25), (29, natBug38TryDecrypt_ir_29),
  (30, natBug38TryDecrypt_ir_30), (31, natBug38TryDecrypt_ir_31),
  (32, natBug38TryDecrypt_ir_32), (33, natBug38TryDecrypt_ir_33),
  (35, natBug38TryDecrypt_ir_35), (36, natBug38TryDecrypt_ir_36),
  (37, natBug38TryDecrypt_ir_37), (38, natBug38TryDecrypt_ir_38),
  (39, natBug38TryDecrypt_ir_39), (40, natBug38TryDecrypt_ir_40),
  (41, natBug38TryDecrypt_ir_41), (42, natBug38TryDecrypt_ir_42),
  (43, natBug38TryDecrypt_ir_43), (45, natBug38TryDecrypt_ir_45),
  (46, natBug38TryDecrypt_ir_46), (47, natBug38TryDecrypt_ir_47),
  (48, natBug38TryDecrypt_ir_48), (52, natBug38TryDecrypt_ir_52),
  (61, natBug38TryDecrypt_ir_61), (62, natBug38TryDecrypt_ir_62),
  (63, natBug38TryDecrypt_ir_63), (66, natBug38TryDecrypt_ir_66),
  (67, natBug38TryDecrypt_ir_67), (68, natBug38TryDecrypt_ir_68),
  (69, natBug38TryDecrypt_ir_69), (70, natBug38TryDecrypt_ir_70),
  (71, natBug38TryDecrypt_ir_71), (72, natBug38TryDecrypt_ir_72),
  (73, natBug38TryDecrypt_ir_73), (74, natBug38TryDecrypt_ir_74),
  (75, natBug38TryDecrypt_ir_75)
]

def natBug38TryDecryptMachCFG : FnMachCFG :=
  { entry := 0
    symSigs := natBug38TryDecryptSymSigs
    sretSyms := [3, 5, 6, 7, 8, 9, 10, 12, 15, 17, 18, 19, 20]
    blocks := natBug38TryDecryptCompact.machBlocks }

def natBug38TryDecryptIR : IRFn :=
  { name := "", entry := 0
    params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64]
    retTys := [], allocas := [1348]
    blocks := natBug38TryDecryptCompact.irBlocks natBug38TryDecryptIrOverrides }

private theorem natBug38TryDecrypt_meta_ok :
    checkFnCertMeta natBug38TryDecryptAtomRef natBug38TryDecryptMachCFG natBug38TryDecryptHints natBug38TryDecryptIR
      natBug38TryDecryptCompact.chunks natBug38TryDecryptCompact.tailBytes natBug38TryDecryptCompact.blockOffs = true := by
  decide +kernel

private theorem natBug38TryDecrypt_mach_c0 :
    (((natBug38TryDecryptCompact.blockOffs.zip natBug38TryDecryptCompact.blocks).drop 0).take 16).all
      natBug38TryDecryptCompact.checkMachEntry = true := by
  decide +kernel
private theorem natBug38TryDecrypt_lift_c0 :
    ((((natBug38TryDecryptCompact.blockOffs.zip natBug38TryDecryptCompact.blocks).zipIdx 0).drop 0).take 16).all
      (natBug38TryDecryptCompact.checkLiftEntryDirect natBug38TryDecryptCompact.blockOffs natBug38TryDecryptIrOverrides) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_mach_c1 :
    (((natBug38TryDecryptCompact.blockOffs.zip natBug38TryDecryptCompact.blocks).drop 16).take 16).all
      natBug38TryDecryptCompact.checkMachEntry = true := by
  decide +kernel
private theorem natBug38TryDecrypt_lift_c1 :
    ((((natBug38TryDecryptCompact.blockOffs.zip natBug38TryDecryptCompact.blocks).zipIdx 0).drop 16).take 16).all
      (natBug38TryDecryptCompact.checkLiftEntryDirect natBug38TryDecryptCompact.blockOffs natBug38TryDecryptIrOverrides) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_mach_c2 :
    (((natBug38TryDecryptCompact.blockOffs.zip natBug38TryDecryptCompact.blocks).drop 32).take 16).all
      natBug38TryDecryptCompact.checkMachEntry = true := by
  decide +kernel
private theorem natBug38TryDecrypt_lift_c2 :
    ((((natBug38TryDecryptCompact.blockOffs.zip natBug38TryDecryptCompact.blocks).zipIdx 0).drop 32).take 16).all
      (natBug38TryDecryptCompact.checkLiftEntryDirect natBug38TryDecryptCompact.blockOffs natBug38TryDecryptIrOverrides) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_mach_c3 :
    (((natBug38TryDecryptCompact.blockOffs.zip natBug38TryDecryptCompact.blocks).drop 48).take 16).all
      natBug38TryDecryptCompact.checkMachEntry = true := by
  decide +kernel
private theorem natBug38TryDecrypt_lift_c3 :
    ((((natBug38TryDecryptCompact.blockOffs.zip natBug38TryDecryptCompact.blocks).zipIdx 0).drop 48).take 16).all
      (natBug38TryDecryptCompact.checkLiftEntryDirect natBug38TryDecryptCompact.blockOffs natBug38TryDecryptIrOverrides) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_mach_c4 :
    (((natBug38TryDecryptCompact.blockOffs.zip natBug38TryDecryptCompact.blocks).drop 64).take 16).all
      natBug38TryDecryptCompact.checkMachEntry = true := by
  decide +kernel
private theorem natBug38TryDecrypt_lift_c4 :
    ((((natBug38TryDecryptCompact.blockOffs.zip natBug38TryDecryptCompact.blocks).zipIdx 0).drop 64).take 16).all
      (natBug38TryDecryptCompact.checkLiftEntryDirect natBug38TryDecryptCompact.blockOffs natBug38TryDecryptIrOverrides) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_mach_c5 :
    (((natBug38TryDecryptCompact.blockOffs.zip natBug38TryDecryptCompact.blocks).drop 80).take 16).all
      natBug38TryDecryptCompact.checkMachEntry = true := by
  decide +kernel
private theorem natBug38TryDecrypt_lift_c5 :
    ((((natBug38TryDecryptCompact.blockOffs.zip natBug38TryDecryptCompact.blocks).zipIdx 0).drop 80).take 16).all
      (natBug38TryDecryptCompact.checkLiftEntryDirect natBug38TryDecryptCompact.blockOffs natBug38TryDecryptIrOverrides) = true := by
  decide +kernel

theorem natBug38TryDecrypt_decompiled :
    checkFnDecompiled natBug38TryDecryptAtomRef
      natBug38TryDecryptMachCFG natBug38TryDecryptHints natBug38TryDecryptIR = true := by
  refine natBug38TryDecryptCompact.checkFnDecompiled_ok_direct natBug38TryDecryptIR natBug38TryDecryptIrOverrides rfl natBug38TryDecrypt_meta_ok
    (by decide) ?_ ?_ (by decide +kernel)
  · refine list_all_of_chunks _ _ 16 (by decide) fun k => ?_
    match k with
    | 0 => exact natBug38TryDecrypt_mach_c0
    | 1 => exact natBug38TryDecrypt_mach_c1
    | 2 => exact natBug38TryDecrypt_mach_c2
    | 3 => exact natBug38TryDecrypt_mach_c3
    | 4 => exact natBug38TryDecrypt_mach_c4
    | 5 => exact natBug38TryDecrypt_mach_c5
    | _ + 6 =>
      have hlen : (natBug38TryDecryptCompact.blockOffs.zip natBug38TryDecryptCompact.blocks).length ≤ 96 := by decide
      rw [List.drop_eq_nil_of_le (by omega)]; rfl
  · refine list_all_of_chunks _ _ 16 (by decide) fun k => ?_
    match k with
    | 0 => exact natBug38TryDecrypt_lift_c0
    | 1 => exact natBug38TryDecrypt_lift_c1
    | 2 => exact natBug38TryDecrypt_lift_c2
    | 3 => exact natBug38TryDecrypt_lift_c3
    | 4 => exact natBug38TryDecrypt_lift_c4
    | 5 => exact natBug38TryDecrypt_lift_c5
    | _ + 6 =>
      have hlen : ((natBug38TryDecryptCompact.blockOffs.zip natBug38TryDecryptCompact.blocks).zipIdx 0).length ≤ 96 := by decide
      rw [List.drop_eq_nil_of_le (by omega)]; rfl

theorem natBug38TryDecrypt_all64 : natBug38TryDecryptHints.allBlockIn64 = true := by
  decide +kernel

end BugInjection.Proofs.Computational.SynPqxdh.NaturalBug38TryDecryptDecomp
