/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptRecRelPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Initiate.PostTrace -- proof-setup: allow-public-import
import DY.Actions.ProtocolEvent
public import Symbolic.Proofs.Swarm.CREF.Initiate.InitOk35Pure -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.Prelude
import DyLeanLemmas.DY.Actions.ProtocolEvent
public import Symbolic.Proofs.Swarm.CREF.TR.PureCanon -- proof-setup: allow-public-import
import Symbolic.Proofs.Refinement.RecordBytesBridge

/-!
# Session Initiation Postcondition Bridge

Connects the byte-level postcondition `AliceInitiatedV1PostPure` of a successful `initiate` run
and an `aliceStart` trace step to `PureAliceInitPending`.
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.CliPure.IniPure

open Symbolic.Swarm.CREF Symbolic.Swarm.CREF.CliPure
cref_open

open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.HwEvents (MachineEvent)
open CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open Symbolic.Swarm.CREF.TR Symbolic.Swarm.COMPOSED
open CryptoVerification.E2E.Record

/-- Session-record postcondition of a successful `initiate` run producing `recState`. -/
@[expose] def AliceInitiatedV1PostPure (interpretation : ExternInterpretation) (r : ProtocolSetup)
    (bundle : HwBytes) (ds : List HwBytes) (recState : HwBytes) : Prop :=
  let g0 : Ghost := ⟨fun _ _ => [], fun _ => []⟩
  let S0 : OpaqueSymbolSemantics := compSemOf interpretation r
  let agr0 := aliceLitAgreement r bundle ds
  let pqr0 := gamma interpretation S0 g0 agr0.2.pqr
  let pqBytes := S0.init pqr0 [0#8]
  ∃ (ourIdentity theirIdentity : IdentityKey) (theirRatchetKey baseKey : PublicKey)
    (rk1 : RootKey) (ck0 : BitVec 256) (sendingKeyPair : KeyPair) (ck1 : ChainKey)
    (opkId? : Option (BitVec 32)) (spkId kyberPreKeyId remoteRegId : BitVec 32),
    let sess := aliceInitiatedSessionV1
      ourIdentity theirIdentity theirRatchetKey baseKey rk1 ck0 sendingKeyPair ck1 opkId?
      spkId kyberPreKeyId remoteRegId r.regIdA
      (kyberKey (gamma interpretation S0 g0 agr0.1)) pqBytes
    TR.Pure.slots_RecordCanonical_Q TR.Pure.slots_NonEmptyV1Q recState sess ∧
    TR.Pure.slots_RecordInScopeP ⟨some sess⟩ ∧
    TR.Pure.slots_RecordScopeP TR.Pure.slots_NonEmptyV1Q ⟨some sess⟩ ∧
    recState.length < 2 ^ 62 ∧
    ourIdentity.serialize = ecKey (pubBytes interpretation (secretBytes r 0)) ∧
    theirIdentity.serialize = ecKey (pubBytes interpretation (secretBytes r 1)) ∧
    baseKey.serialize = ecKey (pubBytes interpretation (ds.getD 0 [])) ∧
    sendingKeyPair.publicKey.bytes.toList = pubBytes interpretation (ds.getD 33 []) ∧
    ck1.index = 0#32 ∧
    CryptoGames.HMAC.keyToBytes32 ck1.key = gamma interpretation S0 g0 (DY.Libsignal.PQXDH.createChain agr0.2.rk
          (DY.DiffieHellman.dhPk (hwLit (secretBytes r 2))) (hwLit (ds.getD 33 []))).2 ∧
    CryptoGames.HMAC.keyToBytes32 rk1 = gamma interpretation S0 g0 (DY.Libsignal.TripleRatchet.createChain agr0.2.rk
          (DY.DiffieHellman.dhPk (hwLit (secretBytes r 2))) (hwLit (ds.getD 33 []))).1 ∧
    sendingKeyPair.privateKey.bytes.toList = clamp (ds.getD 33 []) ∧
    theirRatchetKey.serialize = ecKey (pubBytes interpretation (secretBytes r 2)) ∧
    CryptoGames.HMAC.keyToBytes32 ck0 = gamma interpretation S0 g0 agr0.2.ck ∧
    (opkId?, spkId, kyberPreKeyId) = DY.Libsignal.Composed.Refinement.bundlePreKeyIds bundle

theorem gamma_tr_createChain_fst (interpretation : ExternInterpretation)
    (hEq : DY.Libsignal.Refinement.ExternCryptoLawsHold interpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (rk theirPk ourSk : DY.Bytes) :
    gamma interpretation S g (DY.Libsignal.TripleRatchet.createChain rk theirPk ourSk).1 =
      createChainRootBytes interpretation (gamma interpretation S g rk)
        (gamma interpretation S g theirPk) (gamma interpretation S g ourSk) := by
  have hcc : (DY.Libsignal.TripleRatchet.createChain rk theirPk ourSk).1 =
      DY.Libsignal.TripleRatchet.hkdfBlock1 (DY.Libsignal.TripleRatchet.hmac rk (PQXDH.agree theirPk ourSk))
        (DY.Libsignal.TripleRatchet.lit "WhisperRatchet") := rfl
  rw [hcc, TR.gamma_hkdfBlock1, TR.gamma_hmac, TR.gamma_agree interpretation hEq, TR.gamma_whisperRatchet]; rfl

/-- Pure byte-level form of `AliceInitiatedV1PostPure`. -/
theorem aliceInitiatedV1_bytes_pure (interpretation : ExternInterpretation)
    (hEq : DY.Libsignal.Refinement.ExternCryptoLawsHold interpretation)
    (r : ProtocolSetup) (bundle : HwBytes) (ds : List HwBytes) (recState : HwBytes)
    (hV1 : AliceInitiatedV1PostPure interpretation r bundle ds recState) :
    let F := DY.Libsignal.Refinement.sha256CompressFunction interpretation
    let kdfB := pqxdhKdfBytes F (aliceLitIkmBytes interpretation r bundle ds)
    let ctB := kemEncapCtBytes interpretation (r.opaqueBytes (setupPublic r 6)) (entropyBytes ds)
    let pqBytes := (compSemOf interpretation r).init kdfB.2.2 [0#8]
    ∃ (ourIdentity theirIdentity : IdentityKey) (theirRatchetKey baseKey : PublicKey)
      (rk1 : RootKey) (ck0 : BitVec 256) (sendingKeyPair : KeyPair) (ck1 : ChainKey)
      (opkId? : Option (BitVec 32)) (spkId kyberPreKeyId remoteRegId : BitVec 32),
      let sess := aliceInitiatedSessionV1
        ourIdentity theirIdentity theirRatchetKey baseKey rk1 ck0 sendingKeyPair ck1 opkId?
        spkId kyberPreKeyId remoteRegId r.regIdA (kyberKey ctB) pqBytes
      TR.Pure.slots_RecordCanonical_Q TR.Pure.slots_NonEmptyV1Q recState sess ∧
      TR.Pure.slots_RecordInScopeP ⟨some sess⟩ ∧
      TR.Pure.slots_RecordScopeP TR.Pure.slots_NonEmptyV1Q ⟨some sess⟩ ∧
      recState.length < 2 ^ 62 ∧
      ourIdentity.serialize = ecKey (pubBytes interpretation (secretBytes r 0)) ∧
      theirIdentity.serialize = ecKey (pubBytes interpretation (secretBytes r 1)) ∧
      baseKey.serialize = ecKey (pubBytes interpretation (ds.getD 0 [])) ∧
      sendingKeyPair.publicKey.bytes.toList = pubBytes interpretation (ds.getD 33 []) ∧
      ck1.index = 0#32 ∧
      CryptoGames.HMAC.keyToBytes32 ck1.key = createChainKeyBytes interpretation
          kdfB.1 (pubBytes interpretation (secretBytes r 2)) (ds.getD 33 []) ∧
      CryptoGames.HMAC.keyToBytes32 rk1 = createChainRootBytes interpretation
          kdfB.1 (pubBytes interpretation (secretBytes r 2)) (ds.getD 33 []) ∧
      sendingKeyPair.privateKey.bytes.toList = clamp (ds.getD 33 []) ∧
      theirRatchetKey.serialize = ecKey (pubBytes interpretation (secretBytes r 2)) ∧
      CryptoGames.HMAC.keyToBytes32 ck0 = kdfB.2.1 ∧
      (opkId?, spkId, kyberPreKeyId) = DY.Libsignal.Composed.Refinement.bundlePreKeyIds bundle := by
  intro F kdfB ctB pqBytes
  let g0 : Ghost := ⟨fun _ _ => [], fun _ => []⟩
  let S0 := compSemOf interpretation r
  have hagr : gamma interpretation S0 g0 (aliceLitAgreement r bundle ds).1 = ctB ∧
      gamma interpretation S0 g0 (aliceLitAgreement r bundle ds).2.rk = kdfB.1 ∧
      gamma interpretation S0 g0 (aliceLitAgreement r bundle ds).2.ck = kdfB.2.1 ∧
      gamma interpretation S0 g0 (aliceLitAgreement r bundle ds).2.pqr = kdfB.2.2 :=
    comp_gamma_aliceAgreement interpretation hEq r g0 bundle ds
      (gamma_hwLit interpretation S0 g0 (secretBytes r 0))
      (gamma_hwLit interpretation S0 g0 (ds.getD 0 []))
      (by rw [gamma_dhPk, gamma_hwLit]; rfl) (by rw [gamma_dhPk, gamma_hwLit]; rfl)
      (gamma_hwLit interpretation S0 g0 (r.opaqueBytes (setupPublic r 6)))
      (by split_ifs <;> [exact congrArg some (gamma_hwLit interpretation S0 g0 _); rfl])
      (gamma_hwLit interpretation S0 g0 (entropyBytes ds))
  rcases hagr with ⟨hct, hrk, hck, hpqr⟩
  have hcc2 : gamma interpretation S0 g0 (DY.Libsignal.PQXDH.createChain
        (aliceLitAgreement r bundle ds).2.rk
        (DY.DiffieHellman.dhPk (hwLit (secretBytes r 2))) (hwLit (ds.getD 33 []))).2 =
      createChainKeyBytes interpretation kdfB.1 (pubBytes interpretation (secretBytes r 2)) (ds.getD 33 []) := by
    rw [gamma_pqxdh_createChain_snd interpretation hEq S0 g0, hrk, gamma_dhPk, gamma_hwLit, gamma_hwLit]; rfl
  have hcc1 : gamma interpretation S0 g0 (DY.Libsignal.TripleRatchet.createChain
        (aliceLitAgreement r bundle ds).2.rk
        (DY.DiffieHellman.dhPk (hwLit (secretBytes r 2))) (hwLit (ds.getD 33 []))).1 =
      createChainRootBytes interpretation kdfB.1 (pubBytes interpretation (secretBytes r 2)) (ds.getD 33 []) := by
    rw [gamma_tr_createChain_fst interpretation hEq S0 g0, hrk, gamma_dhPk, gamma_hwLit, gamma_hwLit]; rfl
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := hV1
  have hpq_eq : S0.init (gamma interpretation S0 g0 (aliceLitAgreement r bundle ds).2.pqr) [0#8] = pqBytes := by
    rw [hpqr]
  dsimp only [S0, g0] at hct hck hcc2 hcc1 hpq_eq
  rw [hct, hpq_eq] at h1 h2 h3; rw [hcc2] at h10; rw [hcc1] at h11; rw [hck] at h14
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

private theorem length_le_lenField (tag : Nat) (body : List (BitVec 8)) :
    body.length ≤ (lenField tag body).length := by
  simp only [lenField, List.length_append]; omega

/-- An accepted `initiate` step explained by `aliceStart` establishes `PureAliceInitPending`
for `recState`. -/
theorem initiate_post_bridge (interpretation : ExternInterpretation)
    (hext : PureExternContracts interpretation) (r : ProtocolSetup) (hwf : ProtocolSetupWF r)
    {who : List Participant} (g : Ghost) (ms : List Move) (acc : List MachineEvent)
    (bundle : HwBytes) (ds : List HwBytes) (recState : HwBytes) (bh : DY.Libsignal.PQXDH.BundleHandles)
    (hhon : HonestBundle interpretation r bundle)
    (hV1 : AliceInitiatedV1PostPure interpretation r bundle ds recState)
    (hds_lens : ds.map List.length = initiateFullDrawLengths)
    (hm : MatchedPrefix interpretation r (compSemOf interpretation r) who g
      (ms ++ [.aliceStart r.alice r.bob 4 6 bh 35])
      (acc ++ (.recv bundle :: ds.map MachineEvent.rng))) :
    PureAliceInitPending interpretation r (compSemOf interpretation r) g
      (ms ++ [.aliceStart r.alice r.bob 4 6 bh 35]) recState := by
  let S := compSemOf interpretation r; let tr := runTraceMoves r ms
  let F := DY.Libsignal.Refinement.sha256CompressFunction interpretation
  let kdfB := pqxdhKdfBytes F (aliceLitIkmBytes interpretation r bundle ds)
  let ctB := kemEncapCtBytes interpretation (r.opaqueBytes (setupPublic r 6)) (entropyBytes ds)
  let pqBytes := S.init kdfB.2.2 [0#8]
  obtain ⟨ourIdentity, theirIdentity, theirRatchetKey, baseKey, rk1, ck0,
    sendingKeyPair, ck1, opkId?, spkId, kyberPreKeyId, remoteRegId,
    hcanon, hscopeP, hscopeQ, hlen62, hourId, htheirId, hbaseKey, hsendPub, hckIdx, hckKey,
    hrk1, hsendPriv, htheirRatchet, hck0, _⟩ :=
    aliceInitiatedV1_bytes_pure interpretation hext.1 r bundle ds recState hV1
  let sess := aliceInitiatedSessionV1 ourIdentity theirIdentity theirRatchetKey baseKey rk1 ck0
    sendingKeyPair ck1 opkId? spkId kyberPreKeyId remoteRegId r.regIdA (kyberKey ctB) pqBytes
  have hds_len : ds.length = 34 := by simpa [initiateFullDrawLengths] using congrArg List.length hds_lens
  rcases List.length_eq_two.1 (show (ds.drop 32).length = 2 by simp [hds_len]) with ⟨d32, d33, hd32_33⟩
  have hmap_eq : acc ++ (.recv bundle :: ds.map MachineEvent.rng) =
      (acc ++ (.recv bundle :: (ds.take 32).map MachineEvent.rng) ++ [.rng d32]) ++ [.rng d33] := by
    conv => lhs; rw [← List.take_append_drop 32 ds]
    simp [hd32_33, List.append_assoc]
  have hhm_for := hm.2.2.2.2.2
  rcases aliceStart_next_cases r.alice r.bob 4 6 bh 35 tr with hnext_id | hnext_rnd |
    ⟨ikA, ikB, vkB, spk, spkSig, pqpk, pqpkSig, opk, honest,
      hstA, hregB, hspk_msg, hspkSig_msg, hpq_msg, hpqSig_msg, hopkH, hnext_ok⟩
  · rw [runVis_snoc, hmap_eq, vis_aliceStart_of_next_id hnext_id] at hhm_for
    have hlast := (forall₂_snoc_inv hhm_for).2.1; simp [eventKind] at hlast
  · rw [runVis_snoc, hmap_eq, vis_aliceStart_of_next_rnd hnext_rnd] at hhm_for
    have h1 : runVis r ms ++ [⟨.recv, received tr ([bh.spk, bh.spkSig, bh.pqpk, bh.pqpkSig] ++ bh.opk.toList), .bundle, none⟩,
        rngEntry (randTerm tr.length 32)] =
        (runVis r ms ++ [⟨.recv, received tr ([bh.spk, bh.spkSig, bh.pqpk, bh.pqpkSig] ++ bh.opk.toList), .bundle, none⟩]) ++
        [rngEntry (randTerm tr.length 32)] := by simp [List.append_assoc]
    rw [h1] at hhm_for
    have hpen := (forall₂_snoc_inv (forall₂_snoc_inv hhm_for).1).2.1; simp [eventKind] at hpen
  · have hle_tr := setupTrace_le_runTrace r ms
    obtain rfl : ikA = setupSecret r 0 := by
      unfold CompTrace.PQXDHStoredAt at hstA; rw [at?_4_of_le r hwf.1 hle_tr] at hstA
      injection hstA with h1; injection h1 with h2; injection h2 with _ h3; injection h3 with _ h4; exact h4.symm
    obtain rfl : ikB = setupPublic r 2 := by
      simp only [DY.Trace.EventLoggedAt_eq_1] at hregB; rw [at?_6_of_le r hwf.1 hle_tr] at hregB
      injection hregB with h1; injection h1 with h2; injection h2 with _ h3 _ _; exact h3.symm
    let o := CompTrace.aliceOut tr (setupSecret r 0) (setupPublic r 2) spk pqpk opk
    have htr' : runTraceMoves r (ms ++ [.aliceStart r.alice r.bob 4 6 bh 35]) =
        aliceStartTrOfOut tr r.alice r.bob o := runTrace_snoc r ms _ ▸ hnext_ok
    rw [runVis_snoc, vis_aliceStart_35 hnext_ok] at hhm_for
    cases forall₂_append_suffix_of_length_eq hhm_for (by simp [kyberCoinEntries, hds_len]) with
    | cons hhead hF_rng =>
      have hrec_eq : received tr ([bh.spk, bh.spkSig, bh.pqpk, bh.pqpkSig] ++ bh.opk.toList) =
          [spk, spkSig, pqpk, pqpkSig] ++ opk.toList := by
        rcases hopkH with ⟨hbh, rfl⟩ | ⟨_, _, hbh, rfl, hu⟩
        · simp [received, hbh, getMessageSentAt_of_netMsgAt hspk_msg,
            getMessageSentAt_of_netMsgAt hspkSig_msg, getMessageSentAt_of_netMsgAt hpq_msg,
            getMessageSentAt_of_netMsgAt hpqSig_msg]
        · simp [received, hbh, getMessageSentAt_of_netMsgAt hspk_msg,
            getMessageSentAt_of_netMsgAt hspkSig_msg, getMessageSentAt_of_netMsgAt hpq_msg,
            getMessageSentAt_of_netMsgAt hpqSig_msg, getMessageSentAt_of_netMsgAt hu]
      obtain ⟨hγ_spk, hγ_pqpk, hopk_map⟩ := bundleMatches_honest (hrec_eq ▸ hhead.2) hhon
      obtain ⟨hγ_ek, hγ_e, hγ_dhs⟩ := rng_vis_aliceStart_35 hds_lens hF_rng
      have hs0 := (gamma_setupSecret interpretation r hwf.1 S g hm.1).1
      obtain ⟨_, hp2, _⟩ := gamma_setupPublic_0_2_6 interpretation r S g hm.1 hwf.1
      have ho_agr : gamma interpretation S g o.ct = ctB ∧
          gamma interpretation S g o.keys.rk = kdfB.1 ∧
          gamma interpretation S g o.keys.ck = kdfB.2.1 ∧
          gamma interpretation S g o.keys.pqr = kdfB.2.2 :=
        comp_gamma_aliceAgreement interpretation hext.1 r g bundle ds
          hs0 hγ_ek hp2 hγ_spk hγ_pqpk hopk_map hγ_e
      rcases ho_agr with ⟨ho_ct, ho_rk, ho_ck, ho_pqr⟩
      have hdhs_len : (gamma interpretation S g (randTerm (tr.length + 2) 32)).length = 32 := by
        rw [hγ_dhs, length_getD_of_map_length hds_lens]; rfl
      have hck0_len : (gamma interpretation S g o.keys.ck).length = 32 :=
        (length_gamma_pqxdhKdf interpretation S g _).2.1
      have hourId_st : ourIdentity.serialize = gamma interpretation S g (PQXDH.serializedIk o.ikA) := by
        dsimp only [o, CompTrace.aliceOut]; rw [hourId, gamma_serializedIk, gamma_dhPk, hs0]; rfl
      have htheirId_st : theirIdentity.serialize = gamma interpretation S g (PQXDH.serializedIk o.ikB) := by
        dsimp only [o, CompTrace.aliceOut]; rw [htheirId, gamma_serializedIk, hp2]
      have hrk1_st : CryptoGames.HMAC.keyToBytes32 rk1 = gamma interpretation S g
          (DY.Libsignal.TripleRatchet.createChain o.keys.rk o.spk (randTerm (tr.length + 2) 32)).1 := by
        rw [hrk1, gamma_tr_createChain_fst interpretation hext.1 S g, ho_rk,
          show o.spk = spk from rfl, hγ_spk, hγ_dhs]
      have hsendPub_st : sendingKeyPair.publicKey.bytes.toList =
          gamma interpretation S g (DY.DiffieHellman.dhPk (randTerm (tr.length + 2) 32)) := by
        rw [hsendPub, gamma_dhPk, hγ_dhs]; rfl
      have hsendPriv_st : sendingKeyPair.privateKey.bytes.toList =
          clamp (gamma interpretation S g (randTerm (tr.length + 2) 32)) := by rw [hsendPriv, hγ_dhs]
      have hckKey_st : CryptoGames.HMAC.keyToBytes32 ck1.key = gamma interpretation S g
          (DY.Libsignal.TripleRatchet.createChain o.keys.rk o.spk (randTerm (tr.length + 2) 32)).2 := by
        rw [hckKey, gamma_createChain_snd interpretation hext.1 S g, ho_rk,
          show o.spk = spk from rfl, hγ_spk, hγ_dhs]
      have htheirRatchet_st : theirRatchetKey.serialize = TR.serializedKey (gamma interpretation S g o.spk) := by
        dsimp only [o, CompTrace.aliceOut]; rw [htheirRatchet, hγ_spk]
      have hck0_st : CryptoGames.HMAC.keyToBytes32 ck0 = gamma interpretation S g o.keys.ck :=
        hck0.trans ho_ck.symm
      have hpq_st : pqBytes = gamma interpretation S g (DY.Spqr.spqrInit o.keys.pqr TripleRatchet.spqrA2B) := by
        dsimp only [pqBytes]; rw [gamma_spqrInit, ho_pqr, gamma_spqrParams_a2b]
      refine ⟨sess, ⟨sendingKeyPair, ck1⟩, theirIdentity,
        { preKeyId := opkId?, signedPreKeyId := spkId, baseKey, timestamp := 0#64 },
        { preKeyId := kyberPreKeyId, ciphertext := kyberKey ctB },
        aliceStartState tr r.bob o, tr.length + 8, tr.length + 3, tr.length + 4, o.ek, o.ct,
        hcanon, hscopeP, hscopeQ, htr' ▸ getLocalState_aliceStartTrOfOut tr r.alice r.bob o,
        htr' ▸ isCurrentSnapshot_aliceStartTrOfOut tr r.alice r.bob o, rfl, rfl,
        htr' ▸ getMessageSentAt_ek_aliceStartTrOfOut tr r.alice r.bob o,
        htr' ▸ getMessageSentAt_ct_aliceStartTrOfOut tr r.alice r.bob o, rfl, rfl, rfl,
        hourId_st, rfl, htheirId_st, rfl, hsendPub_st, hckKey_st, hckIdx, rfl, rfl,
        by rw [hbaseKey, show o.ek = DY.DiffieHellman.dhPk (randTerm tr.length 32) from rfl,
          gamma_dhPk, hγ_ek]; rfl,
        rfl, congrArg kyberKey ho_ct.symm, hpq_st, ?_⟩
      refine ⟨sessionToRecordRecPending sess, ?_, aliceStart_stateRel_pending interpretation r g tr o
          ourIdentity theirIdentity theirRatchetKey baseKey rk1 ck0 sendingKeyPair ck1
          opkId? spkId kyberPreKeyId remoteRegId (kyberKey ctB) pqBytes hdhs_len hck0_len
          hourId_st htheirId_st hrk1_st hsendPub_st hsendPriv_st hckIdx hckKey_st
          htheirRatchet_st hck0_st hpq_st,
        trKeyShape_aliceStartState interpretation r g tr o ds hds_lens hγ_dhs,
        fun c hc => by
          dsimp only [sessionToRecordRecPending, Symbolic.Swarm.CREF.Cli.sessionToRecordRecPending,
            sess, aliceInitiatedSessionV1, aliceInitiatedStateV1,
            Swarm.Phase0WholeFunctionBridge.sessionToSessionRec,
            Swarm.Phase0WholeFunctionBridge.receiverChainToChainRec] at hc
          simp only [List.map_cons, List.map_nil, List.mem_singleton] at hc; subst hc; rfl,
        by dsimp only [sessionToRecordRecPending, Symbolic.Swarm.CREF.Cli.sessionToRecordRecPending,
            sess, aliceInitiatedSessionV1, aliceInitiatedStateV1,
            Swarm.Phase0WholeFunctionBridge.sessionToSessionRec,
            Swarm.Phase0WholeFunctionBridge.receiverChainToChainRec]; simp⟩
      have hsess_len : (encSession sess).length < 2 ^ 62 := by
        have hle := length_le_lenField 1 (encSession sess)
        have hcan_len : recState.length = (lenField 1 (encSession sess)).length := congrArg List.length hcanon.1
        omega
      have hpq_len : pqBytes.length < 2 ^ 63 := by
        have hle : pqBytes.length ≤ (CryptoVerification.E2E.Record.bytesField 15 pqBytes).length := by
          unfold CryptoVerification.E2E.Record.bytesField
          split_ifs with h <;> [simp [h]; exact length_le_lenField 15 pqBytes]
        have hsub : (CryptoVerification.E2E.Record.bytesField 15 sess.state.pqRatchetState).length ≤
            (encSession sess).length := by
          unfold encSession; simp only [List.length_append]; omega
        change (CryptoVerification.E2E.Record.bytesField 15 pqBytes).length ≤ _ at hsub; omega
      have hrc_len : ∀ rc ∈ sess.state.receiverChains, (encReceiverChain rc).length < 2 ^ 64 := by
        intro rc hrc
        dsimp only [sess, aliceInitiatedSessionV1, aliceInitiatedStateV1] at hrc
        rw [List.mem_singleton] at hrc; subst hrc
        have h1 := Swarm.Phase0WholeFunctionBridge.record_bytesField_length_le 1 theirRatchetKey.serialize
        have h2 := Swarm.Phase0WholeFunctionBridge.lenField_length_le 3 (encChainKey ⟨ck0, 0#32⟩)
        have h3 := Swarm.Phase0WholeFunctionBridge.encChainKey_length_lt ⟨ck0, 0#32⟩
        have hpub : theirRatchetKey.serialize.length = 33 := by simp [PublicKey.serialize]
        simp only [encReceiverChain, Option.map_some, CryptoVerification.E2E.Record.msgField,
          List.map_nil, List.flatten_nil, List.append_nil, List.length_append]; omega
      rw [hcanon.1, recordBytes_sessionToRecordRecPending sess
        (by simp [sess, aliceInitiatedSessionV1, PublicKey.serialize]) hpq_len
        (fun rc hrc mk hmk => by
          dsimp only [sess, aliceInitiatedSessionV1, aliceInitiatedStateV1] at hrc
          rw [List.mem_singleton] at hrc; subst hrc; cases hmk)
        hrc_len (Nat.lt_trans hsess_len (by decide))]

end Symbolic.Swarm.CREF.CliPure.IniPure

namespace Symbolic.Swarm.CREF.CliPure
export IniPure (AliceInitiatedV1PostPure)
end Symbolic.Swarm.CREF.CliPure
