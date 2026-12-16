/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.UntrustedSpecs.SpqrV1.SyncCalibDefs
import LibsignalBinary.Proofs.SpqrV1Sync.Codec.Msg
import LibsignalBinary.Proofs.SpqrV1Sync.Codec.PbState
import LibsignalBinary.Proofs.SpqrV1Sync.Codec.Varint
import LibsignalBinary.Proofs.SpqrV1Sync.Codec.VarintPure
import LibsignalBinary.Proofs.SpqrV1Sync.Erasure.DecoderCodec
import LibsignalBinary.Proofs.SpqrV1Sync.Erasure.EncoderCodec

/-!
# SPQR V1 Synchronization: Wire-Message, Protobuf, Varint, and Erasure Codec Theorems

**Checked by Lean.** Public theorem facade for wire-message round-trips, protobuf state
round-trips, varint length/round-trip lemmas, and erasure codec length identities, delegating
proofs privately to `LibsignalBinary.Proofs.SpqrV1Sync.{Codec.*, Erasure.*}`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.UntrustedSpecs.SpqrV1.SyncCodec

open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 hiding WireType DecodeErr decodeVarint encodeVarint
open CryptoVerification.SpqrV1Sync.Codec
open CryptoVerification.SpqrV1Sync.Erasure

/-! ## Wire-Message Serialization (`Codec.Msg`) -/

theorem spqrPolyApi_mkChunk (c : spqrPolyApi.Chunk) :
    spqrPolyApi.mkChunk (spqrPolyApi.chunkIndex c) (spqrPolyApi.chunkData c) = c :=
  CryptoVerification.SpqrV1Sync.Codec.spqrPolyApi_mkChunk c

theorem serialize_eq {P : PolyApi} (m : Message P) (index : BitVec 32) :
    m.serialize index =
      1#8 :: (encode_varint m.epoch [] ++ (encode_varint (index.zeroExtend 64) [] ++
        ((MessageType.from_payload m.payload).toU8 :: payloadBytes m.payload))) :=
  CryptoVerification.SpqrV1Sync.Codec.serialize_eq m index

theorem deserialize_payload (P : PolyApi)
    (hmk : ∀ c, P.mkChunk (P.chunkIndex c) (P.chunkData c) = c) (epoch : Epoch)
    (p : MessagePayload P) (hp : p ≠ .ct1Ack false) :
    Message.deserialize P epoch ((MessageType.from_payload p).toU8 :: payloadBytes p) =
      .ok { epoch := epoch, payload := p } :=
  CryptoVerification.SpqrV1Sync.Codec.deserialize_payload P hmk epoch p hp

theorem msg_preamble_serialize {P : PolyApi} (m : Message P) (index : BitVec 32)
    (he : m.epoch ≠ 0#64) :
    msg_preamble (m.serialize index) =
      .ok { version := 1#8, epoch := m.epoch, index := index,
            remaining := (MessageType.from_payload m.payload).toU8 :: payloadBytes m.payload } :=
  CryptoVerification.SpqrV1Sync.Codec.msg_preamble_serialize m index he

theorem preamble_deserialize_serialize (P : PolyApi)
    (hmk : ∀ c, P.mkChunk (P.chunkIndex c) (P.chunkData c) = c) (m : Message P) (index : BitVec 32)
    (he : m.epoch ≠ 0#64) (hp : m.payload ≠ .ct1Ack false) :
    ∃ rem, msg_preamble (m.serialize index) =
        .ok { version := 1#8, epoch := m.epoch, index := index, remaining := rem } ∧
      Message.deserialize P m.epoch rem = .ok m :=
  CryptoVerification.SpqrV1Sync.Codec.preamble_deserialize_serialize P hmk m index he hp

theorem spqrDeps_preamble_msgDeserialize_serialize (F : ShaCompress) (K : MlKem)
    (m : Message spqrPolyApi) (index : BitVec 32) (he : m.epoch ≠ 0#64)
    (hp : m.payload ≠ .ct1Ack false) :
    ∃ rem, msgPreamble ((spqrDeps F K).msgSerialize m index) =
        .ok { version := 1#8, epoch := m.epoch, index := index, remaining := rem } ∧
      (spqrDeps F K).msgDeserialize m.epoch rem = .ok m :=
  CryptoVerification.SpqrV1Sync.Codec.spqrDeps_preamble_msgDeserialize_serialize F K m index he hp

/-! ## Protobuf State Round-Trips (`Codec.PbState`) -/

theorem v1State_default_innerState : (default : V1State).innerState = none :=
  CryptoVerification.SpqrV1Sync.Codec.v1State_default_innerState

theorem decode_v1State (m : V1State) (h : (V1State.encodeRaw m).length < 2 ^ 64) :
    V1State.decode (V1State.encodeRaw m) = .ok m :=
  CryptoVerification.SpqrV1Sync.Codec.decode_v1State m h

theorem spqrDecodeState_encodeState (s : PqRatchetState) (h : (Proto.encodeState s).length < 2 ^ 64) :
    Proto.spqrDecodeState (Proto.encodeState s) = .ok s :=
  CryptoVerification.SpqrV1Sync.Codec.spqrDecodeState_encodeState s h

theorem decodeState_spqrDeps_encodeState_pb (F : ShaCompress) (K : MlKem) (s : PqRatchetState)
    (h : (Proto.encodeState s).length < 2 ^ 64) :
    decodeState (spqrDeps F K) (Proto.encodeState s) = .ok (pqRatchetStateToPb s) :=
  CryptoVerification.SpqrV1Sync.Codec.decodeState_spqrDeps_encodeState_pb F K s h

/-! ## Varint Length & Round-Trips (`Codec.VarintPure`, `Codec.Varint`) -/

theorem proto_encodeVarint_length (v : BitVec 64) :
    1 ≤ (Proto.encodeVarint v).length ∧ (Proto.encodeVarint v).length ≤ 10 :=
  CryptoVerification.SpqrV1Sync.Codec.proto_encodeVarint_length v

theorem encodeVarintLoop_eq_proto (v : BitVec 64) :
    encodeVarintLoop 10 v = Proto.encodeVarint v :=
  CryptoVerification.SpqrV1Sync.Codec.encodeVarintLoop_eq_proto v

theorem decode_varint_encode_varint (v : BitVec 64) (rest : Bytes) :
    decode_varint (encode_varint v [] ++ rest) = .ok (v, rest) :=
  CryptoVerification.SpqrV1Sync.Codec.decode_varint_encode_varint v rest

theorem proto_decodeVarint_encodeVarint (v : BitVec 64) (rest : Bytes) :
    Proto.decodeVarint (Proto.encodeVarint v ++ rest) = .ok (v, rest) :=
  CryptoVerification.SpqrV1Sync.Codec.proto_decodeVarint_encodeVarint v rest

/-! ## Erasure Codec Length Lemmas (`Erasure.DecoderCodec`, `Erasure.EncoderCodec`) -/

theorem length_flatMap_serialize (l : List Pt) :
    (l.flatMap Pt.serialize).length = 4 * l.length :=
  CryptoVerification.SpqrV1Sync.Erasure.DecoderCodec.length_flatMap_serialize l

theorem flatMap_u16ToBeBytes_length (cs : List GF16) :
    (cs.flatMap (fun c => u16ToBeBytes c.value)).length = 2 * cs.length :=
  CryptoVerification.SpqrV1Sync.Erasure.EncoderCodec.flatMap_u16ToBeBytes_length cs

theorem msgPoints_length (msg : List (BitVec 8)) : (msgPoints msg).length = 16 :=
  CryptoVerification.SpqrV1Sync.Erasure.EncoderCodec.msgPoints_length msg

end LibsignalBinary.UntrustedSpecs.SpqrV1.SyncCodec
