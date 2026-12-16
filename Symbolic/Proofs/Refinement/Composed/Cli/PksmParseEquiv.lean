/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.PksmParse
import Symbolic.Proofs.Refinement.EncodeWithCovered
public import Symbolic.Proofs.LegacyFromInit.TraceExplanation
import LibsignalBinary.UntrustedSpecs.SignalSession.PqClosure

/-!
# Equivalence of `pksmParse` and `parsePreKey`
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Refinement.Composed.Cli

open CryptoGames CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification.LibsignalProtoCodec
open CryptoVerification.SignalSession (
  decodeProto decodeProtoLoop emptyProto kyberOk kyberPayloadOf mergeProtoField pksmParse
)
open LibsignalBinary.UntrustedSpecs.SignalSession (tryFrom_serialized)
open DY.Libsignal.PQXDH.Refinement (PreKeyProto)
open DY.Libsignal.Composed.Refinement
  (PreKeyFields emptyPreKeyMsg mergePreKeyField decodePreKeyLoop decodePreKey ecKeyParses parsePreKey)

/-! ## Protobuf decoder equivalence -/

/-- Converts `ProtoPreKeySignalMessage` to `PreKeyProto`. -/
@[expose] def protoToPreKeyMsg (m : ProtoPreKeySignalMessage) : PreKeyProto where
  registrationId := m.registrationId
  preKeyId := m.preKeyId
  signedPreKeyId := m.signedPreKeyId
  kyberPreKeyId := m.kyberPreKeyId
  kyberCiphertext := m.kyberCiphertext
  baseKey := m.baseKey
  identityKey := m.identityKey
  message := m.message

@[simp]
theorem protoToPreKeyMsg_emptyProto : protoToPreKeyMsg emptyProto = emptyPreKeyMsg := rfl

theorem mergePreKeyField_protoToPreKeyMsg (m : ProtoPreKeySignalMessage)
    (tag : Nat) (wt : WireType) (bs : List (BitVec 8)) :
    mergePreKeyField (protoToPreKeyMsg m) tag wt bs =
      (mergeProtoField m tag wt bs).map (fun (m', r) => (protoToPreKeyMsg m', r)) := by
  rcases tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | tag <;>
    simp [mergePreKeyField, mergeProtoField, Option.map_map, Function.comp_def, protoToPreKeyMsg]

theorem decodePreKeyLoop_protoToPreKeyMsg :
    ∀ (fuel : Nat) (m : ProtoPreKeySignalMessage) (bs : List (BitVec 8)),
      decodePreKeyLoop fuel (protoToPreKeyMsg m) bs =
        (decodeProtoLoop fuel m bs).map protoToPreKeyMsg
  | _, _, [] => by simp [decodePreKeyLoop, decodeProtoLoop]
  | 0, _, _ :: _ => by simp [decodePreKeyLoop, decodeProtoLoop]
  | fuel + 1, m, b :: bs => by
    simp only [decodePreKeyLoop, decodeProtoLoop]
    cases decodeKey (b :: bs) with
    | none => rfl
    | some kr =>
      rcases kr with ⟨⟨tag, wt⟩, rest⟩
      simp only [mergePreKeyField_protoToPreKeyMsg]
      cases mergeProtoField m tag wt rest with
      | none => rfl
      | some mr =>
        rcases mr with ⟨m', rest'⟩; simp only [Option.map_some]
        exact decodePreKeyLoop_protoToPreKeyMsg fuel m' rest'

theorem decodePreKey_eq_map_decodeProto (body : List (BitVec 8)) :
    decodePreKey body = (decodeProto body).map protoToPreKeyMsg :=
  decodePreKeyLoop_protoToPreKeyMsg body.length emptyProto body

/-! ## Version, Kyber, and Curve25519 key helpers -/

private theorem ecKeyParses_of_deserialize_ok {b : List (BitVec 8)} {k : PublicKey}
    (h : PublicKey.deserialize b = .ok k) :
    ecKeyParses b = true ∧ b.take 33 = k.serialize ∧ b.take 33 = 5#8 :: k.bytes.toList := by
  cases b with
  | nil => simp [PublicKey.deserialize] at h
  | cons t rest =>
    dsimp only [PublicKey.deserialize] at h; split_ifs at h with ht hl
    simp only [ne_eq, Decidable.not_not] at ht; subst ht; cases h
    exact ⟨by simp [ecKeyParses, djbType]; omega, rfl, rfl⟩

private theorem ecKeyParses_false_of_deserialize_err {b : List (BitVec 8)}
    {e : SignalProtocolError} (h : PublicKey.deserialize b = .error e) :
    ecKeyParses b = false := by
  cases b with
  | nil => rfl
  | cons t rest =>
    unfold PublicKey.deserialize at h
    by_cases ht : t = djbType
    · subst ht; by_cases hl : 32 ≤ rest.length
      · simp [hl] at h
      · simp [ecKeyParses, djbType]; omega
    · have ht' : t ≠ 5#8 := ht; simp [ecKeyParses, ht']

/-! ## Joint parse equivalence -/

/-- Fieldwise correspondence between `pm : PreKeySignalMessage` and `q : PreKeyFields`. -/
structure PreKeyFieldsAgree (body : List (BitVec 8))
    (pm : PreKeySignalMessage) (q : PreKeyFields) : Prop where
  version_eq : q.version = pm.messageVersion.toNat
  preKeyId_eq : q.preKeyId = pm.preKeyId
  signedPreKeyId_eq : q.signedPreKeyId = pm.signedPreKeyId
  kyberPreKeyId_eq : q.kyberPreKeyId = pm.kyberPayload.map (·.preKeyId)
  kyberCiphertext_eq : q.kyberCiphertext = pm.kyberPayload.map (·.ciphertext)
  baseKey_take33_eq : q.baseKey.take 33 = pm.baseKey.serialize
  identityKey_take33_eq : q.identityKey.take 33 = 5#8 :: pm.identityKey.publicKey.bytes.toList
  inner_eq : q.inner = pm.message
  tryFrom_message_eq : SignalMessage.tryFrom protoSignalCodec q.message = .ok pm.message
  message_serialized_eq : pm.message.serialized = q.message
  serialized_eq : pm.serialized = body

/-- Joint outcome characterization of `pksmParse body` and `parsePreKey body`. -/
theorem pksmParse_parsePreKey_cases (body : List (BitVec 8)) :
    (pksmParse body = none ∧ parsePreKey body = none) ∨
      ∃ (pm : PreKeySignalMessage) (q : PreKeyFields),
        pksmParse body = some pm ∧ parsePreKey body = some q ∧ PreKeyFieldsAgree body pm q := by
  cases body with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons vb rest =>
    unfold pksmParse parsePreKey; dsimp only
    have hv_iff : ((vb >>> 4) < preKyberVersion ∨ currentVersion < (vb >>> 4)) ↔
        ((vb >>> 4).toNat < 3 ∨ 4 < (vb >>> 4).toNat) := by
      simp [preKyberVersion, currentVersion, BitVec.lt_def]
    by_cases hver : (vb >>> 4) < preKyberVersion ∨ currentVersion < (vb >>> 4)
    · exact Or.inl ⟨by simp only [hver, ↓reduceIte], by simp only [hv_iff.mp hver, ↓reduceIte]⟩
    · simp only [hver, show ¬ ((vb >>> 4).toNat < 3 ∨ 4 < (vb >>> 4).toNat) from mt hv_iff.mpr hver,
        ↓reduceIte, decodePreKey_eq_map_decodeProto]
      rcases decodeProto rest with _ | m; · exact Or.inl ⟨rfl, rfl⟩
      dsimp only [Option.map_some, protoToPreKeyMsg]
      rcases m.baseKey with _ | bk; · exact Or.inl ⟨rfl, rfl⟩
      rcases m.identityKey with _ | ik; · exact Or.inl ⟨rfl, rfl⟩
      rcases m.message with _ | msg; · exact Or.inl ⟨rfl, rfl⟩
      rcases m.signedPreKeyId with _ | sid; · exact Or.inl ⟨rfl, rfl⟩
      dsimp only
      have hkyb_eq : kyberOk (vb >>> 4) m =
          ((m.kyberPreKeyId.isSome && m.kyberCiphertext.isSome) ||
           (m.kyberPreKeyId.isNone && m.kyberCiphertext.isNone && decide ((vb >>> 4).toNat ≤ 3))) := by
        simp [kyberOk, preKyberVersion, BitVec.le_def]
      cases hkyb : kyberOk (vb >>> 4) m
      · rw [hkyb] at hkyb_eq; rw [← hkyb_eq]
        exact Or.inl ⟨by simp, by simp⟩
      · simp only [↓reduceIte, hkyb_eq.symm.trans hkyb, Bool.true_and]
        rcases hbk_d : PublicKey.deserialize bk with e | baseKey
        · exact Or.inl ⟨rfl, by simp [ecKeyParses_false_of_deserialize_err hbk_d]⟩
        · obtain ⟨hec_bk, hbk33, _⟩ := ecKeyParses_of_deserialize_ok hbk_d
          rcases hik_d : PublicKey.deserialize ik with e | idKey
          · exact Or.inl ⟨rfl, by simp [hec_bk, ecKeyParses_false_of_deserialize_err hik_d]⟩
          · obtain ⟨hec_ik, _, hik33⟩ := ecKeyParses_of_deserialize_ok hik_d
            simp only [hec_bk, hec_ik, Bool.and_self, ↓reduceIte]
            rcases htry : SignalMessage.tryFrom protoSignalCodec msg with e | inner
            · exact Or.inl ⟨rfl, rfl⟩
            · have hkp : m.kyberPreKeyId = (kyberPayloadOf m.kyberPreKeyId m.kyberCiphertext).map (·.preKeyId) ∧
                  m.kyberCiphertext = (kyberPayloadOf m.kyberPreKeyId m.kyberCiphertext).map (·.ciphertext) := by
                rcases h1 : m.kyberPreKeyId with _ | _ <;> rcases h2 : m.kyberCiphertext with _ | _ <;>
                  first | exact ⟨rfl, rfl⟩ | simp [kyberOk, h1, h2] at hkyb
              exact Or.inr ⟨_, _, rfl, rfl,
                ⟨rfl, rfl, rfl, hkp.1, hkp.2, hbk33, hik33, rfl, htry, tryFrom_serialized htry, rfl⟩⟩

end Symbolic.Proofs.Refinement.Composed.Cli
