/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalPqxdh.Model
public import LibsignalBinary.Specifications.LibsignalE2E.PqxdhCorrectModel
public import LibsignalBinary.Specifications.LibsignalE2E.PqxdhModelLink
public import LibsignalBinary.Specifications.LibsignalE2E.StateXModel
public import LibsignalBinary.Specifications.LibsignalE2E.SchemeModel
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSessionApi
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Init

/-!
# Untrusted Spec Definitions for PQXDH and End-to-End State Models

**Checked by Lean.** Proof-side definitions shared across `LibsignalBinary/Proofs/`, `Symbolic/`,
and `Computational/`: `SignalPqxdh.WellFormedPrimitives`, `SignalPqxdh.fitBytes`,
`CryptoVerification.E2E.pqxdhSpqrModel`, `CryptoVerification.E2E.preKeyStoreEventsBytes`,
`CryptoVerification.E2E.recvPrekeyModel`, and `CryptoVerification.E2E.seedRecordExtras`.
-/

public section

set_option autoImplicit false

namespace SignalPqxdh

/-- Algebraic and structural well-formedness of `P : Primitives` with perfect KEM
decapsulation correctness: `WellFormedPrimitivesδ P` (`Model.lean`) extended with `kem_corr`. -/
structure WellFormedPrimitives (P : Primitives) : Prop extends WellFormedPrimitivesδ P where
  kem_corr : ∀ seed r ss ct,
               P.kemEncaps (P.kemKeyGen seed).1 r = some (ss, ct) →
               P.kemDecaps (P.kemKeyGen seed).2 ct = some ss

/-- Pad or truncate a `Bytes` list to exactly `n` bytes with trailing `0`s. -/
@[expose] def fitBytes (n : Nat) (bs : Bytes) : Bytes :=
  bs.take n ++ List.replicate (n - bs.length) 0

end SignalPqxdh

namespace CryptoVerification.E2E
open CryptoGames CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification.LibsignalProtoCodec
open CryptoVerification.LibsignalAesCbc (toLEBytes)

/-- The V1 SPQR model (`LibsignalSpqrV1.spqrV1`) at `W`'s SHA-256 compression function `W.C.F`
and ML-KEM-768 primitives `W.Q.K`. -/
@[expose] def pqxdhSpqrModel (W : PEParams) : LibsignalTripleRatchet.SpqrModel :=
  LibsignalSpqrV1.spqrV1 W.C.F W.Q.K

/-- The 47-byte events header that `recvPrekeyModel` puts before the plaintext after a
successful `message_decrypt_prekey` on `m`. It records one
`mark_kyber_pre_key_used(kpk_id, spk_id, base_key)` call, then `remove_pre_key(opk_id)` if a
one-time pre-key was used. -/
@[expose] def preKeyStoreEventsBytes (m : PreKeyMessageFields) : List (BitVec 8) :=
  1#8 :: toLEBytes 4 m.kpkId ++ toLEBytes 4 m.spkId ++ djbKey m.baseKey ++
    (match m.opkId with
     | some i => 1#8 :: toLEBytes 4 i
     | none => 0#8 :: toLEBytes 4 (0#32))

/-- Bob's pre-key `recv` outcome as bytes: `recvPrekeyState`'s, with the record
`encodeRecordUnderExtras` of its state under its extras and the message part `preKeyStoreEventsBytes m ‖ plaintext`. -/
@[expose] def recvPrekeyModel (X : UnreachedPqxdhPrimitives) (W : PEParams) (P : Party) (me : LocalIdentity) (k : ResponderPreKeySecrets)
    (m : PreKeyMessageFields) (rc : BitVec 256) : Option (Option (Bytes × Bytes)) :=
  (recvPrekeyState X W P me k m rc).map
    (Option.map fun (x, g, pt) => (encodeRecordUnderExtras (fun _ => x) g, preKeyStoreEventsBytes m ++ pt))

/-- The constant extras that `encodeRecord` (`State.lean`) writes, the same for both parties:
pending pre-key `{pre_key_id: none, signed_pre_key_id: 0, base_key: 0x05 ‖ 0^32, timestamp: 0}`,
no Kyber pre-key, registration ids 0, empty `alice_base_key`. -/
@[expose] def seedRecordExtras : Party → RecordExtras := fun _ =>
  { pending := { preKeyId := none, signedPreKeyId := 0#32, baseKey := placeholderBaseKey,
                 timestamp := 0#64 }
    kyber := none
    remoteRegistrationId := 0#32
    localRegistrationId := 0#32
    aliceBaseKey := [] }

end CryptoVerification.E2E
