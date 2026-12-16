/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.CryptoGames.AEAD.CBCDecDefs
public import LibsignalBinary.Specifications.CryptoGames.AEAD.HKDFDefs
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSessionApi
public import Symbolic.Proofs.Refinement.RecordBytesBridge -- proof-setup: allow-public-import
public import Symbolic.Proofs.SpecLemmas.CliPureBytes -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.GammaBridge -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Sem -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.GhostsPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.SendRetCoinsCliPureB -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.TRREF.SpqrSemOf -- proof-setup: allow-public-import
public import Symbolic.Specifications.Concrete.MachineEvents
public import Symbolic.Specifications.Concrete.SessionRecord
public import Symbolic.Specifications.Refinement.Concretization
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.SendRetCoinsCliPureA


public section

cref_hide_foreign_instances
set_option autoImplicit false

namespace Symbolic.Swarm.CREF.CliPure.TR.SendRetCoins

section

cref_open
open CryptoGames.LibsignalSessionApi (Session)
open CryptoVerification.E2E.Record (encSession encodeRecord)
open Swarm.Phase0WholeFunctionBridge (sessionToSessionRec)

abbrev SpqrSem := OpaqueSymbolSemantics

theorem keyToBytes32_bytesToKey32_c (bs : List (BitVec 8)) (h : bs.length = 32) :
    CryptoGames.HMAC.keyToBytes32 (CryptoGames.HKDF.bytesToKey32 bs) = bs :=
  SendRetCoinsCliPure.keyToBytes32_bytesToKey32_c bs h

theorem blockToBytesLE_bytesToBlock_c (bs : List (BitVec 8)) (h : bs.length = 16) :
    CryptoGames.CBC.blockToBytesLE (CryptoGames.CBC.bytesToBlock bs) = bs :=
  SendRetCoinsCliPure.blockToBytesLE_bytesToBlock_c bs h

@[expose] def sessionToRecordRecPending (s : Session (List (BitVec 8))) : RecordRec :=
  { current :=
      { sessionToSessionRec s with
        pendingPreKey := s.pendingPreKey.map fun p =>
          (CryptoVerification.E2E.Record.encPendingPreKey p, []),
        pendingKyberPreKey := s.pendingKyberPreKey.map fun p =>
          (CryptoVerification.E2E.Record.encPendingKyber p, []) },
    previous := [] }

theorem recordBytes_sessionToRecordRecPending_eq_encodeRecord_64
    (s : Session (List (BitVec 8))) (halice : s.aliceBaseKey.length < 2 ^ 64)
    (hpq : s.state.pqRatchetState.length < 2 ^ 64)
    (hseeds : ∀ rc ∈ s.state.receiverChains,
      ∀ mk ∈ rc.messageKeys, mk.seed.length < 2 ^ 63)
    (hsess_len : (encSession s).length < 2 ^ 64) :
    recordBytes (sessionToRecordRecPending s) = encodeRecord ⟨some s⟩ :=
  SendRetCoinsCliPure.recordBytes_sessionToRecordRecPending_eq_encodeRecord_64
    s halice hpq hseeds hsess_len

theorem encSession_length_le_encodeRecord (s : Session (List (BitVec 8))) :
    (encSession s).length ≤ (encodeRecord ⟨some s⟩).length := by
  unfold encodeRecord CryptoVerification.E2E.Record.msgField CryptoVerification.E2E.Record.lenField
  simp only [Option.map_some, List.length_append]
  omega

theorem pqRatchetState_length_le_encSession (s : Session (List (BitVec 8))) :
    s.state.pqRatchetState.length ≤ (encSession s).length := by
  unfold encSession
  have : s.state.pqRatchetState.length ≤
      (CryptoVerification.E2E.Record.bytesField 15 s.state.pqRatchetState).length := by
    unfold CryptoVerification.E2E.Record.bytesField CryptoVerification.E2E.Record.lenField
    split_ifs with h <;> simp [h]
    omega
  simp only [List.length_append]
  omega

end

section

cref_open
open DY.Libsignal.Refinement (x25519PublicKeySymbol)
open DY.Libsignal.TripleRatchet (TRState)
open CryptoGames.LibsignalSession (IdentityKey SenderChain)
open CryptoGames.LibsignalSessionApi (Session)
open CryptoProofLib.Refinement (ExternInterpretation)
open Swarm.Phase0WholeFunctionBridge
  (sessionToRecordRec sessionToSessionRec senderChainToChainRec)
open Symbolic.Swarm.CREF.TR (StateRel sessionOf serializedKey eraseSkipped eraseUnmodelled)

abbrev gamma_litOf := @SendRetCoinsCliPure.gamma_litOf
abbrev gamma_concat_tr := @SendRetCoinsCliPure.gamma_concat_tr
abbrev gamma_symEnc_tr := @SendRetCoinsCliPure.gamma_symEnc_tr
abbrev gamma_kdfExtract_tr := @SendRetCoinsCliPure.gamma_kdfExtract_tr
abbrev gamma_trunc8_tr := @SendRetCoinsCliPure.gamma_trunc8_tr
abbrev gamma_litByte_tr := @SendRetCoinsCliPure.gamma_litByte_tr
abbrev gamma_whisperMessageKeys_tr := @SendRetCoinsCliPure.gamma_whisperMessageKeys_tr
abbrev gamma_hkdfBlock1_tr := @SendRetCoinsCliPure.gamma_hkdfBlock1_tr
abbrev gamma_hkdfBlock2_tr := @SendRetCoinsCliPure.gamma_hkdfBlock2_tr
abbrev gamma_hkdfBlock3_tr := @SendRetCoinsCliPure.gamma_hkdfBlock3_tr
abbrev gamma_hmac_pqSalt_eq_hkdfExtract :=
  @SendRetCoinsCliPure.gamma_hmac_pqSalt_eq_hkdfExtract
abbrev gamma_trMsgKeys_append_eq_hkdfExpand :=
  @SendRetCoinsCliPure.gamma_trMsgKeys_append_eq_hkdfExpand
abbrev gamma_trMsgKeys_eq_generateKeys :=
  @SendRetCoinsCliPure.gamma_trMsgKeys_eq_generateKeys
abbrev eraseSkipped_eraseUnmodelled_sessionToSessionRec_TR :=
  @SendRetCoinsCliPure.eraseSkipped_eraseUnmodelled_sessionToSessionRec_TR

theorem stateRel_sessionToRecordRec_extract_TR
    (interpretation : ExternInterpretation) (S : SpqrSem) (g : Ghost) (st : TRState)
    (s : Session (List (BitVec 8)))
    (hrel : StateRel interpretation S g st (sessionToRecordRec s)) :
    let gam := gamma interpretation S g
    let sk := clamp (gam st.dhs)
    s.state.sessionVersion = 4#32 ∧ s.state.previousCounter = st.pn.toBitVec ∧
    s.state.pqRatchetState = gam st.spqr ∧
    s.state.localIdentity.serialize = serializedKey ((gam st.myIk).drop 1) ∧
    (∃ remote : IdentityKey, s.state.remoteIdentity = some remote ∧
      remote.serialize = serializedKey ((gam st.peerIk).drop 1)) ∧
    (∃ sc : SenderChain, s.state.senderChain = some sc ∧
      sc.ratchetKey.publicKey.serialize =
        serializedKey ((interpretation x25519PublicKeySymbol [sk]).getD []) ∧
      sc.ratchetKey.privateKey.bytes.toList = sk ∧
      sc.chainKey.index = st.ns.toBitVec ∧
      CryptoGames.HMAC.keyToBytes32 sc.chainKey.key = gam st.cks) := by
  dsimp only
  have heq : eraseSkipped (eraseUnmodelled (sessionToSessionRec s)) =
      sessionOf interpretation (gamma interpretation S g) st := hrel.2
  rw [eraseSkipped_eraseUnmodelled_sessionToSessionRec_TR] at heq
  unfold sessionOf at heq
  injection heq with h1 h2 h3 _ h5 h6 _ _ _ _ _ _ h13
  refine ⟨h1, h5, h13, h2, ?_, ?_⟩
  · cases hrem : s.state.remoteIdentity with
    | none => rw [hrem] at h3; simp [ecKey] at h3
    | some rem => rw [hrem] at h3; exact ⟨rem, rfl, h3⟩
  · cases hsc : s.state.senderChain with
    | none => rw [hsc] at h6; simp at h6
    | some sc =>
      rw [hsc] at h6
      dsimp only [Option.map_some, senderChainToChainRec] at h6
      injection h6 with hc; injection hc with hp hv hck _
      injection hck with hpair; injection hpair with hi hk
      exact ⟨sc, rfl, hp, hv, hi, hk⟩

abbrev spqrSemOf := compSemOf

end

end Symbolic.Swarm.CREF.CliPure.TR.SendRetCoins
