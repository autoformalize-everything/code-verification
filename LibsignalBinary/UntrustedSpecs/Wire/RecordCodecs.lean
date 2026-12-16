/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.UntrustedSpecs.Wire.RecordCodecsDefs
import LibsignalBinary.Proofs.RecordCodecs.RoundTrip

set_option autoImplicit false

/-!
# Public Untrusted-Spec Theorems for `RecordCodecs` Round-Trip

**Checked by Lean.** Public theorem interface for `PreKeyRecordStructure`,
`SignedPreKeyRecordStructure`, `IdentityKeyPairStructure`, `IdentityKey`, and generic
`decodeFieldsLoop` round-trip lemmas, backed privately by `LibsignalBinary.Proofs.RecordCodecs.RoundTrip`.
-/

public section

namespace LibsignalBinary.UntrustedSpecs.Wire.RecordCodecs

open CryptoGames CryptoGames.LibsignalSession CryptoVerification.LibsignalProtoCodec
open CryptoVerification.RecordCodecs

section Loop

variable {M : Type} (mf : M → ℕ → WireType → List (BitVec 8) → Option (M × List (BitVec 8)))

/-- Base case for `LoopsTo` on an empty input stream. -/
theorem loopsTo_nil (m : M) : LoopsTo mf m [] m :=
  CryptoVerification.RecordCodecs.loopsTo_nil mf m

/-- One field: key, then a body that `mf` consumes. -/
theorem loopsTo_field (t : ℕ) (wt : WireType) (h1 : 1 ≤ t) (h2 : t < 2 ^ 28)
    (m m' r : M) (body rest : List (BitVec 8))
    (hmerge : mf m t wt (body ++ rest) = some (m', rest)) (h : LoopsTo mf m' rest r) :
    LoopsTo mf m (encodeKey t wt ++ (body ++ rest)) r :=
  CryptoVerification.RecordCodecs.loopsTo_field mf t wt h1 h2 m m' r body rest hmerge h

end Loop

/-- `PreKeyRecordStructure.decode` left-inverts `PreKeyRecordStructure.encode`. -/
theorem PreKeyRecordStructure.decode_encode (m : PreKeyRecordStructure)
    (hpub : m.publicKey.length < 2 ^ 64) (hpriv : m.privateKey.length < 2 ^ 64) :
    PreKeyRecordStructure.decode m.encode = some m :=
  CryptoVerification.RecordCodecs.PreKeyRecordStructure.decode_encode m hpub hpriv

/-- `SignedPreKeyRecordStructure.decode` left-inverts `SignedPreKeyRecordStructure.encode`. -/
theorem SignedPreKeyRecordStructure.decode_encode (m : SignedPreKeyRecordStructure)
    (hpub : m.publicKey.length < 2 ^ 64) (hpriv : m.privateKey.length < 2 ^ 64)
    (hsig : m.signature.length < 2 ^ 64) :
    SignedPreKeyRecordStructure.decode m.encode = some m :=
  CryptoVerification.RecordCodecs.SignedPreKeyRecordStructure.decode_encode m hpub hpriv hsig

/-- `IdentityKeyPairStructure.decode` left-inverts `IdentityKeyPairStructure.encode`. -/
theorem IdentityKeyPairStructure.decode_encode (m : IdentityKeyPairStructure)
    (hpub : m.publicKey.length < 2 ^ 64) (hpriv : m.privateKey.length < 2 ^ 64) :
    IdentityKeyPairStructure.decode m.encode = some m :=
  CryptoVerification.RecordCodecs.IdentityKeyPairStructure.decode_encode m hpub hpriv

/-- `decodeIdentityKey` left-inverts `IdentityKey.serialize`. -/
theorem decodeIdentityKey_serialize (k : IdentityKey) :
    decodeIdentityKey k.serialize = .ok k :=
  CryptoVerification.RecordCodecs.decodeIdentityKey_serialize k

end LibsignalBinary.UntrustedSpecs.Wire.RecordCodecs
