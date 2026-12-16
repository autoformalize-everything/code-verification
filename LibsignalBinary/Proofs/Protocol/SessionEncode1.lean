/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a -- proof-setup: allow-public-import

/-!
# Pure Protobuf Storage Encoders & `VecU8CapOwn` Helpers (`Protocol.SessionEncode1`)

Defines the pure `prost` 0.14.4 protobuf encoders (`encodeMessageKey`, `encodeChainKey`,
`encodeChainRaw`, `encodeChainField`, `encodePendingPreKey`, `encodePendingKyber`,
`encodeSessionStructure`, `encodeRecordStructure`, `sessEnc`), proves exact byte-length bridges to
`CodecsEncodedLen1`, defines `OptPendingPreKeyU32Own` / `SessionStructureU32Own` (`rustc 1.98.1`
32-bit `Option<u32>` discriminant at `PendingPreKey + 24`), and re-exports the shared `VecU8CapOwn`
step helpers from `CodecsWireMsg5a` for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionEncode1

open Arm64
open AtomSep (SepProp Dfrac Entails)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeVarint)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  ProtoMessageKeyData ProtoChainKeyData ProtoChainData
  ProtoPendingPreKeyData OptPendingPreKeyOwn
  ProtoPendingKyberData ProtoSessionData SessionStructureOwn
)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (
  varintLen varintLen_bounds
  u32Proto3FieldLen i32Proto3FieldLen u64Proto3FieldLen bytesProto3FieldLen
  optU32FieldLen nestedMsgFieldLen protoMessageKeyEncodedLen
)

/-! ## 1. `Proto.encodeVarint` ↔ `varintLen` Exact Length Bridge -/

export LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a (
  proto_encodeVarint_eq_wire bv64_eq_iff_nat cap_ne_len_of_lt
  cap_sub_len_not_lt n_le_cap_sub_len
)
export LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a (
  vecU8CapOwn_pure vecU8CapOwn_open_push1 vecU8CapOwn_close_push1
  vecU8CapOwn_open_copy vecU8CapOwn_close_copy
)

@[simp] theorem encodeVarint_length (v : BitVec 64) :
    (encodeVarint v).length = varintLen v :=
  CodecsWireMsg5a.spqrProto_encodeVarint_length v

theorem encodeVarint_length_bounds (v : BitVec 64) :
    1 ≤ (encodeVarint v).length ∧ (encodeVarint v).length ≤ 10 := by
  rw [encodeVarint_length]; exact varintLen_bounds v

/-! ## 2. Pure Protobuf Field & Storage Message Encoders -/

@[expose] def encodeProto3U32 (tagByte : BitVec 8) (v : BitVec 32) : List (BitVec 8) :=
  if v = 0#32 then [] else [tagByte] ++ encodeVarint (v.zeroExtend 64)

@[expose] def encodeProto3I32 (tagByte : BitVec 8) (v : BitVec 32) : List (BitVec 8) :=
  if v = 0#32 then [] else [tagByte] ++ encodeVarint (v.signExtend 64)

@[expose] def encodeProto3U64 (tagByte : BitVec 8) (v : BitVec 64) : List (BitVec 8) :=
  if v = 0#64 then [] else [tagByte] ++ encodeVarint v

@[expose] def encodeProto3Bytes (tagByte : BitVec 8) (bs : List (BitVec 8)) : List (BitVec 8) :=
  if bs.length = 0 then []
  else [tagByte] ++ encodeVarint (BitVec.ofNat 64 bs.length) ++ bs

@[expose] def encodeOptU32 (tagByte : BitVec 8) : Option (BitVec 32) → List (BitVec 8)
  | none => []
  | some v => [tagByte] ++ encodeVarint (v.zeroExtend 64)

@[expose] def encodeDelimited (tagByte : BitVec 8) (body : List (BitVec 8)) : List (BitVec 8) :=
  [tagByte] ++ encodeVarint (BitVec.ofNat 64 body.length) ++ body

@[simp] theorem encodeProto3U32_length (tagByte : BitVec 8) (v : BitVec 32) :
    (encodeProto3U32 tagByte v).length = u32Proto3FieldLen v := by
  unfold encodeProto3U32 u32Proto3FieldLen; split <;> (simp; try omega)

@[simp] theorem encodeProto3I32_length (tagByte : BitVec 8) (v : BitVec 32) :
    (encodeProto3I32 tagByte v).length = i32Proto3FieldLen v := by
  unfold encodeProto3I32 i32Proto3FieldLen; split <;> (simp; try omega)

@[simp] theorem encodeProto3U64_length (tagByte : BitVec 8) (v : BitVec 64) :
    (encodeProto3U64 tagByte v).length = u64Proto3FieldLen v := by
  unfold encodeProto3U64 u64Proto3FieldLen; split <;> (simp; try omega)

@[simp] theorem encodeProto3Bytes_length (tagByte : BitVec 8) (bs : List (BitVec 8)) :
    (encodeProto3Bytes tagByte bs).length = bytesProto3FieldLen bs.length := by
  unfold encodeProto3Bytes bytesProto3FieldLen; split <;> (simp; try omega)

@[simp] theorem encodeOptU32_length (tagByte : BitVec 8) (opt : Option (BitVec 32)) :
    (encodeOptU32 tagByte opt).length = optU32FieldLen opt := by
  cases opt <;> (simp [encodeOptU32, optU32FieldLen]; try omega)

@[simp] theorem encodeDelimited_length (tagByte : BitVec 8) (body : List (BitVec 8)) :
    (encodeDelimited tagByte body).length = nestedMsgFieldLen body.length := by
  simp [encodeDelimited, nestedMsgFieldLen]; omega

/-- Pure `chain::MessageKey` body encoding (`tags 1..5`). -/
@[expose] def encodeMessageKey (mk : ProtoMessageKeyData) : List (BitVec 8) :=
  encodeProto3U32 0x08#8 mk.index ++
  encodeProto3Bytes 0x12#8 mk.cipherKey ++
  encodeProto3Bytes 0x1a#8 mk.macKey ++
  encodeProto3Bytes 0x22#8 mk.iv ++
  encodeProto3Bytes 0x2a#8 mk.seed

@[simp] theorem encodeMessageKey_length (mk : ProtoMessageKeyData) :
    (encodeMessageKey mk).length = protoMessageKeyEncodedLen mk := by
  simp [encodeMessageKey, protoMessageKeyEncodedLen, Nat.add_assoc]

/-- Pure `chain::ChainKey` body encoding (`tags 1..2`). -/
@[expose] def encodeChainKey (ck : ProtoChainKeyData) : List (BitVec 8) :=
  encodeProto3U32 0x08#8 ck.index ++
  encodeProto3Bytes 0x12#8 ck.key

@[expose] def encodeOptChainKey : Option ProtoChainKeyData → List (BitVec 8)
  | none => []
  | some ck => encodeDelimited 0x1a#8 (encodeChainKey ck)

@[expose] def encodeMessageKeyList : List ProtoMessageKeyData → List (BitVec 8)
  | [] => []
  | mk :: mks => encodeDelimited 0x22#8 (encodeMessageKey mk) ++ encodeMessageKeyList mks

/-- Pure `session_structure::Chain` body encoding (`tags 1..4`). -/
@[expose] def encodeChainRaw (ch : ProtoChainData) : List (BitVec 8) :=
  encodeProto3Bytes 0x0a#8 ch.senderRatchetKey ++
  encodeProto3Bytes 0x12#8 ch.senderRatchetKeyPrivate ++
  encodeOptChainKey ch.chainKey ++
  encodeMessageKeyList ch.messageKeys

/-- Pure `prost::encoding::message::encode::<Chain, Vec<u8>>(tag, ch)` (`P034`). -/
@[expose] def encodeChainField (tag : BitVec 32) (ch : ProtoChainData) : List (BitVec 8) :=
  encodeVarint (((tag <<< 3) ||| 2#32).zeroExtend 64) ++
  encodeVarint (BitVec.ofNat 64 (encodeChainRaw ch).length) ++
  encodeChainRaw ch

@[expose] def encodeOptChain : Option ProtoChainData → List (BitVec 8)
  | none => []
  | some ch => encodeDelimited 0x32#8 (encodeChainRaw ch)

@[expose] def encodeChainList : List ProtoChainData → List (BitVec 8)
  | [] => []
  | ch :: chs => encodeDelimited 0x3a#8 (encodeChainRaw ch) ++ encodeChainList chs

theorem encodeChainField_6 (ch : ProtoChainData) :
    encodeChainField 6#32 ch = encodeDelimited 0x32#8 (encodeChainRaw ch) := rfl

theorem encodeChainField_7 (ch : ProtoChainData) :
    encodeChainField 7#32 ch = encodeDelimited 0x3a#8 (encodeChainRaw ch) := rfl

/-- Pure `PendingPreKey` body encoding (`tags 1..4`). -/
@[expose] def encodePendingPreKey (p : ProtoPendingPreKeyData) : List (BitVec 8) :=
  encodeOptU32 0x08#8 p.preKeyId ++
  encodeProto3Bytes 0x12#8 p.baseKey ++
  encodeProto3I32 0x18#8 p.signedPreKeyId ++
  encodeProto3U64 0x20#8 p.timestamp

@[expose] def encodeOptPendingPreKey : Option ProtoPendingPreKeyData → List (BitVec 8)
  | none => []
  | some p => encodeDelimited 0x4a#8 (encodePendingPreKey p)

/-- Pure `PendingKyberPreKey` body encoding (`tags 1..2`). -/
@[expose] def encodePendingKyber (p : ProtoPendingKyberData) : List (BitVec 8) :=
  encodeProto3U32 0x08#8 p.preKeyId ++
  encodeProto3Bytes 0x12#8 p.ciphertext

@[expose] def encodeOptPendingKyber : Option ProtoPendingKyberData → List (BitVec 8)
  | none => []
  | some p => encodeDelimited 0x72#8 (encodePendingKyber p)

/-- Pure `SessionStructure::encode_raw` (`P030`, `tags 1..7, 9..11, 13..15`). -/
@[expose] def encodeSessionStructure (sd : ProtoSessionData) : List (BitVec 8) :=
  encodeProto3U32 0x08#8 sd.sessionVersion ++
  encodeProto3Bytes 0x12#8 sd.localIdentityPublic ++
  encodeProto3Bytes 0x1a#8 sd.remoteIdentityPublic ++
  encodeProto3Bytes 0x22#8 sd.rootKey ++
  encodeProto3U32 0x28#8 sd.previousCounter ++
  encodeOptChain sd.senderChain ++
  encodeChainList sd.receiverChains ++
  encodeOptPendingPreKey sd.pendingPreKey ++
  encodeProto3U32 0x50#8 sd.remoteRegistrationId ++
  encodeProto3U32 0x58#8 sd.localRegistrationId ++
  encodeProto3Bytes 0x6a#8 sd.aliceBaseKey ++
  encodeOptPendingKyber sd.pendingKyberPreKey ++
  encodeProto3Bytes 0x7a#8 sd.pqRatchetState

@[expose] def encodePrevSessions : List (List (BitVec 8)) → List (BitVec 8)
  | [] => []
  | bs :: rest => encodeDelimited 0x12#8 bs ++ encodePrevSessions rest

/-- Pure `RecordStructure` protobuf encoding (`current_session` tag 1 + `previous_sessions` tag 2). -/
@[expose] def encodeRecordStructure (prev : List (List (BitVec 8)))
    (curr : Option ProtoSessionData) : List (BitVec 8) :=
  (match curr with
   | none => []
   | some sd => encodeDelimited 0x0a#8 (encodeSessionStructure sd)) ++
  encodePrevSessions prev

/-- Concrete `sessEnc` pure model for `SessionRecord::serialize` (`P060`). -/
@[expose] def sessEnc (prev : List (List (BitVec 8)))
    (curr : Option ProtoSessionData) : Option (List (BitVec 8)) :=
  some (encodeRecordStructure prev curr)

/-! ## 3. `OptPendingPreKeyU32Own` & `SessionStructureU32Own` (`rustc 1.98.1` `u32` `Option<u32>` Tag) -/

/-- Alias for `DefsLayout.OptPendingPreKeyOwn` (`u32` `Option<u32>` discriminant at `+24`). -/
abbrev OptPendingPreKeyU32Own := OptPendingPreKeyOwn

/-- Alias for `DefsLayout.SessionStructureOwn` (`u32` `Option<u32>` discriminant in `pendingPreKey`). -/
abbrev SessionStructureU32Own := SessionStructureOwn

theorem optPendingPreKeyU32Own_to_own (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (opt : Option ProtoPendingPreKeyData) :
    OptPendingPreKeyU32Own block ptr dq opt ⊢ OptPendingPreKeyOwn block ptr dq opt :=
  Entails.rfl

theorem sessionStructureU32Own_to_own (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) :
    SessionStructureU32Own block ptr dq sd ⊢ SessionStructureOwn block ptr dq sd :=
  Entails.rfl

theorem sessionStructureOwn_none_eq_u32 (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData)
    (_hnone : sd.pendingPreKey = none) :
    SessionStructureOwn block ptr dq sd = SessionStructureU32Own block ptr dq sd :=
  rfl

end LibsignalBinary.Proofs.Protocol.SessionEncode1
