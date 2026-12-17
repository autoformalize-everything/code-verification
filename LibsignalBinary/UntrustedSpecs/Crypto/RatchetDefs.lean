/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.CryptoGames.Ratchet.CreateChainDefs
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.RootKdfDefs
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.ChainDefs
public import LibsignalBinary.Specifications.CryptoGames.PRNG.Defs
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSessionSM
public import LibsignalBinary.Specifications.CryptoGames.Party
public import LibsignalBinary.Specifications.CryptoGames.AEAD.WireAeadDefs
public import LibsignalBinary.Specifications.LibsignalSignalMessage

/-!
# Ratchet & Session Proof-Side Definitions

**Checked by Lean.** Untrusted public definitions shared between `LibsignalBinary/Proofs/` and
`Computational/` for the Signal ratchet and session models:
- `CryptoGames.Ratchet.X25519Fn.toListFn`, `CryptoGames.Ratchet.keysToBytes`
- `CryptoGames.Ratchet.rootStepPRG`, `CryptoGames.Ratchet.rootStepRed`
- `CryptoGames.LibsignalSession.SessionState.messageDecrypt`, `CryptoGames.LibsignalSession.SignalMessage.wire`
- `CryptoGames.LibsignalSession.GhostState.Aligned`, `CryptoGames.LibsignalSession.InitKeys.equiv`
-/

public section

open OracleComp OracleSpec ENNReal

namespace CryptoGames

namespace Ratchet

open HMAC HKDF CBC MACScheme

/-- An `X25519Fn` on byte lists (the argument type of `CKA.X25519Model`): `X` on 32-byte inputs,
`[]` otherwise. -/
@[expose] def X25519Fn.toListFn (X : X25519Fn) : List (BitVec 8) → List (BitVec 8) → List (BitVec 8) :=
  fun k u =>
    if hk : k.length = 32 then
      if hu : u.length = 32 then (X ⟨k, hk⟩ ⟨u, hu⟩).toList else []
    else []

/-- The 64 bytes `root_key ‖ chain_key` of a `(RootKey, ChainKey)` pair, as the binary returns
them (the tuple `([u8; 32], [u8; 32])`, root key first). -/
@[expose] def keysToBytes (p : RootKey × ChainKey) : List (BitVec 8) :=
  keyToBytes32 p.1 ++ keyToBytes32 p.2

/-- One `rootKdf` step on a uniform root key and fixed public input `I`, viewed as a PRG. -/
@[expose] def rootStepPRG (F : ShaState → List (BitVec 8) → ShaState) {Pt : Type}
    (enc : Pt → List (BitVec 8)) (I : Pt) : PRGScheme RootKey (RootKey × ChainKey) :=
  ⟨fun σ => rootKdf F σ (enc I)⟩

/-- PRF reduction for `rootStepPRG`: queries `extractPRF` at `I`, expands the output, and runs `B`. -/
@[expose] def rootStepRed (F : ShaState → List (BitVec 8) → ShaState) {Pt : Type} (I : Pt)
    (B : PRGScheme.PRGAdversary (RootKey × ChainKey)) : PRFAdversary Pt (BitVec 256) :=
  show OracleComp (unifSpec + prfSpec Pt (BitVec 256)) Bool from do
  let prk ← evalQuery (Input := Pt) (Tag := BitVec 256) I
  (liftM (B ((expandPRG F).gen prk)) : OracleComp (unifSpec + prfSpec Pt (BitVec 256)) Bool)

end Ratchet

namespace LibsignalSession

open HMAC HKDF CBC LibsignalAead

namespace SessionState

/-- `message_decrypt_signal` decryption on raw wire bytes (`SignalMessage::try_from` followed by
`try_decrypt_from_record` with `msg_type = Whisper`, omitting identity-trust and store steps). -/
@[expose] def messageDecrypt {PQ PQC : Type} [Inhabited PQ] (C : Crypto) (codec : SignalMessageProtoCodec)
    (spqr : Spqr PQ PQC)
    (expected : Option (List (BitVec 8))) (wire : List (BitVec 8)) (coins : BitVec 256)
    (record : SessionState PQ) :
    Except SignalProtocolError (List (BitVec 8)) × SessionState PQ :=
  match SignalMessage.tryFrom codec wire with
  | .error e => (.error e, record)
  | .ok m => tryDecryptFromRecord C spqr expected m .whisper coins record

end SessionState

/-- Splits a serialized `SignalMessage` into the prefix before the MAC and the 8-byte MAC as a
little-endian `BitVec 64`. -/
@[expose] def SignalMessage.wire (m : SignalMessage) : List (BitVec 8) × BitVec 64 :=
  (m.serialized.take (m.serialized.length - macLength),
    bytesToWord64LE (m.serialized.drop (m.serialized.length - macLength)))

@[expose] def GhostState.Aligned {PQ : Type} (g : GhostState PQ) : Prop :=
  g.chainEpochs.length = g.session.receiverChains.length

@[expose] def InitKeys.equiv : (BitVec 256 × BitVec 256 × BitVec 256 × BitVec 256 × BitVec 256) ≃ InitKeys where
  toFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2⟩
  invFun k := (k.rootKey, k.chainKey, k.bobSpkCoins, k.aliceRatchetCoins, k.pqrKey)
  left_inv _ := rfl
  right_inv _ := rfl

end LibsignalSession

end CryptoGames
