/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.UntrustedSpecs.Wire.ProtoCodecDefs
import LibsignalBinary.Proofs.ProtoCodecRoundTrip

set_option autoImplicit false

/-!
# Public Untrusted-Spec Theorems for `protoSignalCodec` Round-Trip

**Checked by Lean.** Public theorem interface for varint, key, field-merge, and full
`protoSignalCodec` round-trip lemmas, backed privately by `LibsignalBinary.Proofs.ProtoCodecRoundTrip`.
-/

public section

namespace LibsignalBinary.UntrustedSpecs.Wire.ProtoCodec

open CryptoGames.LibsignalSession
open CryptoVerification.LibsignalProtoCodec

/-- `decodeVarint` left-inverts `encodeVarint` for any trailing byte suffix `rest`. -/
theorem decodeVarint_encodeVarint (v : BitVec 64) (rest : List (BitVec 8)) :
    decodeVarint (encodeVarint v ++ rest) = some (v, rest) :=
  CryptoVerification.LibsignalProtoCodec.decodeVarint_encodeVarint v rest

/-- Every `encodeVarint` output is non-empty. -/
theorem encodeVarint_ne_nil (v : BitVec 64) : encodeVarint v ≠ [] :=
  CryptoVerification.LibsignalProtoCodec.encodeVarint_ne_nil v

/-- `decodeKey` left-inverts `encodeKey` for valid protobuf field tags. -/
theorem decodeKey_encodeKey (t : ℕ) (wt : WireType) (rest : List (BitVec 8)) (h1 : 1 ≤ t)
    (h2 : t < 2 ^ 28) : decodeKey (encodeKey t wt ++ rest) = some ((t, wt), rest) :=
  CryptoVerification.LibsignalProtoCodec.decodeKey_encodeKey t wt rest h1 h2

/-- `mergeBytes` recovers a length-delimited byte slice shorter than `2^64`. -/
theorem mergeBytes_encode (v rest : List (BitVec 8)) (h : v.length < 2 ^ 64) :
    mergeBytes .lengthDelimited (encodeVarint (BitVec.ofNat 64 v.length) ++ (v ++ rest)) =
      some (v, rest) :=
  CryptoVerification.LibsignalProtoCodec.mergeBytes_encode v rest h

/-- `mergeUint32` recovers a varint-encoded 32-bit unsigned integer. -/
theorem mergeUint32_encode (x : BitVec 32) (rest : List (BitVec 8)) :
    mergeUint32 .varint (encodeVarint (x.zeroExtend 64) ++ rest) = some (x, rest) :=
  CryptoVerification.LibsignalProtoCodec.mergeUint32_encode x rest

/-- Base case for `LoopsTo` on an empty input stream. -/
theorem loopsTo_nil (m : ProtoSignalMessage) : LoopsTo m [] m :=
  CryptoVerification.LibsignalProtoCodec.loopsTo_nil m

/-- Peel one encoded `(tag, wireType)` field off `decodeLoop` via `mergeField`. -/
theorem loopsTo_field (t : ℕ) (wt : WireType) (h1 : 1 ≤ t) (h2 : t < 2 ^ 28)
    (m m' r : ProtoSignalMessage) (body rest : List (BitVec 8))
    (hmerge : mergeField m t wt (body ++ rest) = some (m', rest)) (h : LoopsTo m' rest r) :
    LoopsTo m (encodeKey t wt ++ (body ++ rest)) r :=
  CryptoVerification.LibsignalProtoCodec.loopsTo_field t wt h1 h2 m m' r body rest hmerge h

/-- `protoSignalCodec.decode` left-inverts `protoSignalCodec.encode` whenever `LengthsFit m` holds. -/
theorem protoSignalCodec_roundTrip (m : ProtoSignalMessage) (h : LengthsFit m) :
    protoSignalCodec.decode (protoSignalCodec.encode m) = some m :=
  CryptoVerification.LibsignalProtoCodec.protoSignalCodec_roundTrip m h

end LibsignalBinary.UntrustedSpecs.Wire.ProtoCodec
