/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Keygen.SlotEnv -- proof-setup: allow-public-import
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import Symbolic.Proofs.DyWP.GhostFrame
import Symbolic.Proofs.DyWP.StepWP
import Symbolic.Proofs.Keygen.RecvPrekeyN
import Symbolic.Proofs.Keygen.SlotCommon
import Symbolic.Proofs.Refinement.Composed.Cli.ParD3PureGates
import Symbolic.Proofs.Swarm.COMPOSED.CompInv
import Symbolic.Proofs.Swarm.CREF.BobRecBaseKeyStart
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.OooRpkPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepRatchetDHaPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvFreshLinkSincePure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SkippedFreshPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SkippedKeyNoNewPure
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.RecvPrekeyNewDecrypt
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.RecvPrekeyNewModel
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.RecvPrekeyNewTie
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.RecvPrekeyNewTieBundle
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.RecvPrekeyNewTieCrypto
import Symbolic.Proofs.Swarm.CREF.Grow.PqInit
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptBobHistPure
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptRecRelT1Pure
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptRecSizePure
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptRelPureA
import Symbolic.Proofs.Swarm.TRREF.GrowthRecvPure.BranchesBPure
import Symbolic.Proofs.Swarm.UA.PendingPreKey

/-!
# Shared Direct-`ExplainsKeygen` Bob Non-Whisper Pre-Key `recv` Slot (`SlotRecvNo`)

Proves the Slot 5 non-whisper Bob pre-key `recv` preservation wrapper
(`recv_prekey_no_step_explained`) over `SlotEnv` + `RecvPrekeyN` for arbitrary
`0 ≤ nA, nB ≤ 100` and arbitrary `ValidAddressPair ks.aliceAddr ks.bobAddr`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Keygen.SlotRecvNo

open scoped DY.Libsignal.Composed DY.Libsignal.Composed.Refinement
open CryptoGames (Party)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (GhostState IdentityKey SessionState SignalMessage
  initializeRecipientSession)
open CryptoGames.LibsignalSession.Mut (exec)
open CryptoGames.LibsignalSessionApi (Session)
open CryptoGames.MLKEM (kyber1024KeyPair toByteVec)
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.E2E (PreKeyMessageFields RecordExtras ResponderPreKeySecrets
  UnreachedPqxdhPrimitives djbKey encodeRecordUnderExtras keyPairOf ofU8 pqxdhSpqrSession
  preKeyStoreEventsBytes wirePrekey)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.SignalSession (Address DirReadEquiv Inputs Outcome OutcomeDirReadEquiv
  PqParty PqSessionMatches bundleDir coinsFile filesOf markKyberUsed
  observe preKeysNamedBy realPEParams removeOpk sessionFile stdinCapBytes)
open DY (Bytes ExecTrace Participant Traceful)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed (reachability)
open DY.Libsignal.Composed.Refinement (Ghost OpaqueSymbolSemantics PreKeyFields Step VisEntry
  ecKey exposures gamma parsePreKey parsePreKeyWire pubBytes randTerm receivedPlaintext rngEntry
  secretBytes)
open DY.Libsignal.Composed.Refinement.Cli (DirectorySnapshot PqFieldsMatch
  addrOfPair noMatchRecordBytes peerOfPair preKeyOfBody? sessionPathOfPair)
open DY.Libsignal.Composed.Refinement.Cli.ParD3 (noMatchRecordBytes_eq_recordBytes
  noMatchRecordBytes_ne_nil pqFieldsMatch_iff_pqSessionMatches preKeyOfBody?_some_inv)
open DY.Libsignal.Composed.Refinement.Keygen (ActiveBobBaseKeyMatchesKg
  CliCallKg CliEventKg CliTurnKg ExplainsKeygen ExternContractsHoldKeygen FilesBoundedKg
  FreshKyberPreKeyOnKg InputsForKg KeygenBoot KeygenSetup KeygenSetupWF KyberMismatchOnKeygen
  ModelRunWFN NextEventCollidesKeygen OutputsMatchKeygen PreKeyNoMatchKg
  PreKeyRecvOpkMatchesKeygen PreKeyRepKg ReadCollisionKeygen RealPrimsMatchKg
  StdinBoundedKg ValidCallKeygen activeBobBaseKeyKg availableStatesKeygen
  bobDoneLrBaseKeysKg bobDonePqPksKg bobOpkTerm? bobPqskTerm? keygenIkSec keygenKyberSeed?
  keygenLrKyberSeed keygenOpkSec keygenOtKyberSeed keygenRegId keygenSpkSec nextBobBaseKeyKg
  nextBundleIdsKg preKeyRepresentationsOnKeygen realOpaqueSem runEventOfKg runInputKg runTraceN
  samePath scrubDir setupTraceN)
open DY.Libsignal.PQXDH (BobKeyHandles PQXDHEvent PreKeyMsgHandles agree errToOption
  opkUsedB pqxdhIkm)
open DY.Libsignal.PQXDH.Refinement (kyberDecapsSymbol wirePrekeyTag)
open DY.Libsignal.Refinement (sha256CompressFunction x25519PublicKeySymbol)
open DY.Libsignal.Rust (RecordRec recordBytes)
open DY.Libsignal.TripleRatchet (TREvent TRState chainKeyAt findRecvChain
  isCurrentSnapshot setRecvChain)
open DY.Libsignal.TripleRatchet.Refinement (clamp wireWhisperTag)
open DY.PersistentLocalState (getLocalState)
open LibsignalBinary.UntrustedSpecs.Cli (NoMatchSessionFilePureFor
  OutcomeMatchesModelExceptPathFor PqxdhPartyInSpecDomainFor ReachablePqxdhSessionFor addrOfParty
  encodeDirFor pqRecvInputsFor pqRecvPrekeyModelFor pqxdhExpectedOutcomeFor pqxdhSessionParamsFor
  recvPrekeyStateFor)
open Swarm.Phase0WholeFunctionBridge (sessionToRecordRec sessionToSessionRec)
open Symbolic.Proofs.DyWP.FsBootEnv (isFsTwin_pqInputsFor_noExtra
  not_eligible_of_not_pqFieldsMatch not_preKeyNoMatchKg_of_records_none scrubDir_after_nomatch_ok
  scrubDir_after_ok_noExtra scrubDir_after_reject_noExtra)
open Symbolic.Proofs.DyWP.GhostFrame (matchesEventsAtKeygen_append_invisible)
open Symbolic.Proofs.DyWP.StepWP (caller_ctx_of_pqDirInvFor markKyberUsed_removeOpk_partyInvFor
  partyInvFor_alice_accepted_mono)
open Symbolic.Proofs.DyWP.TraceWP (runSteps_reachable skippedKeySrcLt_runTraceN step_next_eq_move_next)
open Symbolic.Proofs.Keygen.BootBridge (toByteVec_toList_of_len)
open Symbolic.Proofs.Keygen.PqPartyInvN (coinsOfParty_bob encodeDirForAddrs expectedKyberKey
  isPublicPath_false_of_head_ne normalizePath_sessionFile_of_valid not_isBaseKeysPath_of_head_ne
  partyTagOf_bob peerIkSecOf_bob)
open Symbolic.Proofs.Keygen.RecvPrekeyN (BobKeyStoreInvN BobPrekeyRecvContract BobRecvStepInvN
  gamma_bobKemShareN keygenIkSec_length keygenSpkSec_length preKeysNamedBy_of_bobKeyStore
  recv_prekey_n_explained rpkKg_acceptSt0_and_decrypt syntheticSetupKg
  syntheticSetupKg_kyberDecapsBytes syntheticSetupKg_secretBytes)
open Symbolic.Proofs.Keygen.SlotCommon (aliceBaseKey_and_kyberNone_of_rb_kg
  drawsMatch_singleton_randTerm_eq_kg eventLoggedAt_append_ne_tr getKey_eq_some_of_at?_kg
  isCurrentSnapshot_of_le mem_availableStatesKeygen_of_cases pqEvents_append_nonPQ
  pqEvents_append_pqEv pqEvents_logSkippedKeysTr randTerm_inj_ts realOpaqueSem_spqr_interpOfParams
  setupKeyProv_of_matchesEventsAtKeygen)
open Symbolic.Proofs.Keygen.SlotEnv (PartyInvFor PostBootCliCorrectFor PqBobInvFor
  RoleSnapshotsKg SteadyRecordCanonKg StepInvAtKg StepInvKg
  activeBobBaseKeyKg_snoc_run appendsOnlyEnv_of_all_invisible bob_opk_present_iff_nonempty
  bob_ot_kyber_present_iff_nonempty dir_sessionPathOfPair_of_partyInvFor finalInitIdsKg
  finalInitIdsKg_snoc_run gamma_dhPk_kg gamma_randTerm_pos ghost_sigma_of_setup_rnd
  lt_length_of_at?_some matchesEventsKeygen_snoc_run1_split nextBundleIdsOfEventKg_of_exit0
  records_of_partyInvFor runSteps_append sendsFitKg_snoc_run_nonSend sentBodiesKg
  sentBodiesKg_append setupTraceN_full_layout stepInvAtKg_of_appendsOnlyEnv stepInvKg_rejected_run
  stepsWF_append_iff)
open Symbolic.Proofs.Swarm.UA.PendingPreKey (NoNewHsFrom handshakeSessionValid_reachable
  noNewHs_step pendingPreKey_eq_none_of_initiator_false pendingPreKey_eq_ppkOf pendingPreKey_mono
  ppkOf_eq_of_noHs sessionHasDecrypted_of_le)
open Symbolic.Swarm.COMPOSED.CompTermAlgebra (dhPk_inj dh_eq_dh_dhPk_cases dh_eq_of_sk_ne
  kemEncap_snd_inj kemPk_inj kemRejKey_inj kemRejKey_ne_kemEncap_snd pqxdhIkm_inj
  pqxdhIkm_inj_parts pqxdhKdf_rk_inj view_concat_bobKemShare x25519Key_of_isCanonicalKey)
open Symbolic.Swarm.COMPOSED.CompTrace (TRStE getLocalState_tr_fst)
open Symbolic.Swarm.CREF (BobStartOk SpqrOooBounded bksS_bobStartTr bksS_length_preSkip bobInitSt
  bobOut bobRatchetedChain bobRatchetedSt bobStartPreSkipTr bobStartTr pqStateOf
  rpkBH_trStateStoredAt_bobStartTr rpkR_bobStartTr_last rpkR_finalSt rpkT_getMessageSentAt_of_at?)
open Symbolic.Swarm.CREF.Cli (encodeRecordX_eq_encodeRecord_pqSession encodeRecordX_ne_nil
  externContractsHoldCli_interpOfParams gamma_interpOfParams
  interpOfParams interpOfParams_other keyToBytes32_bytesToKey32 pqSession pqSession_aliceBaseKey
  pqSession_pendingKyberPreKey_of_false pqSession_pendingPreKey_of_false
  pqSession_sessionVersion_of_wfPqFor pubBytes_length_of_modelAgree reachPqInvPure_of_wfPqFor
  recordBytes_sessionToRecordRecPending_of_encodeRecord_lt sessionToRecordRecPending)
open Symbolic.Swarm.CREF.Cli.Slots (bobSaltSeed_keys_of_st0Invs coinsOf_eq_bytesToKey32
  encodeRecordX_lt_2_31_of_pqRatchetState_le_for preKeyFieldsOf_baseKey_take_33
  recvPrekeyStateFor_some_some_inv rpkNew_preKeyFieldsOf rpkNew_record_facts_of_wfPqFor
  spqrInitOf_b2a_ooo_and_len_le wfPqFor_minSessionParty)
open Symbolic.Swarm.CREF.CliPure (b2Frame b2FrameFx
  b2Frame_eventLoggedAt b2Frame_getLocalState b2Frame_getMessageSentAt b2Frame_isCurrentSnapshot
  b2Frame_refl b2Frame_receiverKeyUsedB b2Frame_skippedKeyUsedB b2_next_bobStart
  bobNewSession e5_senderClamp_of_decrypt e5l_clamp_fix gamma_spqrInit_aux gamma_spqrParams_b2a_aux
  pureSpqrEmptyAsNone recvPrekey_accept_canon recvPrekey_accept_record
  rpkBH_eventLoggedAt_skippedKeyStored_preSkip rpkBH_senderRatchetKey_len_notLow
  rpkN_acceptSt0ModelInvs_norm rpkRR_skipped_T3 rpkSF_bobRatchetedChain_root rpkSpkPub
  rpkSpkPub_serialize rpkT1_recordBytes_of_binSessionInv rpkT1_rkLen rpkT1_spqr_of_faithfulInner
  rpkT1_trDh_bobInitSt)
open Symbolic.Swarm.CREF.CliPure.AcceptD (AcceptTieD spqrOoo_of_acceptDecrypt)
open Symbolic.Swarm.CREF.CliPure.RpkCli (pqStateOf_recordBytes pureCoinsOf
  spqrOooBounded_tryDecryptWithStateW_pureSpqrOf)
open Symbolic.Swarm.CREF.CliPure.RpkDHa (rpkD_stateRel_and_consumeMessageKey_of_dhRatchetStep
  rpkSessionNorm)
open Symbolic.Swarm.CREF.Stage1Kyber (errToOption_kemDecap_eq_some_iff)
open Symbolic.Swarm.CREF.TR (StateRel TRKeyShape dhAgreeBytes ekBytes eraseSkipped
  eraseUnmodelled gamma_agree gamma_hmac gamma_pqxdhIkm gamma_pqxdhKdf
  gamma_serializedIk length_hmacWith pqxdhIkmBytes
  serializedKey sessionOf)
open Symbolic.Swarm.CREF.TR.RecvDec (at?_append_non_entry
  at?_trEntry_logSkippedKeysTr_add at?_trEntry_logSkippedKeysTr_lt
  getLocalState_append_stEntry_at_length isCurrentSnapshot_append_stEntry_at_length
  logSkippedKeysTr logSkippedKeysTr_length logSkippedKeys_run)
open Symbolic.Swarm.SHARED.HookAuth (hmacFnOf mlkemOf)

/-! ## 1. Address-Parametric `scrubDir` & Post-Accept Record Bundles -/

private abbrev BobRecPostKg (ks : KeygenSetup) (t' : CliTurnKg)
    (x' : RecordExtras) (g' : GhostState HwBytes) : Prop :=
  (t'.records ks ks.bob = some (encodeRecordUnderExtras (fun _ => x') g') ∧
    ((encodeRecordUnderExtras (fun _ => x') g').length < 2 ^ 32 - 2 ^ 20 →
      SteadyRecordCanonKg (encodeRecordUnderExtras (fun _ => x') g'))) ∨
  (∃ (x_old : RecordExtras) (g_old : GhostState HwBytes) (rr_arch : RecordRec),
    t'.records ks ks.bob = some (noMatchRecordBytes x_old g_old x' g') ∧
    noMatchRecordBytes x_old g_old x' g' = recordBytes rr_arch ∧ rr_arch.previous ≠ [] ∧
    recordBytes { rr_arch with previous := [] } = encodeRecordUnderExtras (fun _ => x') g' ∧
    ((encodeRecordUnderExtras (fun _ => x') g').length < 2 ^ 32 - 2 ^ 20 →
      SteadyRecordCanonKg (encodeRecordUnderExtras (fun _ => x') g')))

private abbrev OpkMatchKg (ks : KeygenSetup) (m : PreKeyMessageFields)
    (k : ResponderPreKeySecrets) (opkSec? : Option HwBytes) : Prop :=
  (m.opkId = none ∧ k.opk = none ∧ opkSec? = none) ∨
  (∃ oidx, oidx < ks.nB ∧ m.opkId = some (BitVec.ofNat 32 (oidx + 1)) ∧
    bobOpkTerm? ks (BitVec.ofNat 32 (oidx + 1)) = some (randTerm (22 + 10 * oidx) 32) ∧
    k.opk = some (BitVec.ofNat 32 (oidx + 1), toByteVec 32 (keygenOpkSec ks.coinsB oidx)) ∧
    opkSec? = some (keygenOpkSec ks.coinsB oidx))

private abbrev KyberMatchKg (ks : KeygenSetup) (m : PreKeyMessageFields)
    (pqskTerm : Bytes) (kseed : HwBytes) : Prop :=
  (m.kpkId = 1#32 ∧ pqskTerm = randTerm 16 64 ∧ kseed = keygenLrKyberSeed ks.coinsB) ∨
  (∃ kidx, kidx < ks.nB ∧ m.kpkId = BitVec.ofNat 32 (kidx + 2) ∧
    pqskTerm = randTerm (26 + 10 * kidx) 64 ∧ kseed = keygenOtKyberSeed ks.coinsB kidx)

private theorem bob_accept_record_bundle_for_rn {interp : ExternInterpretation}
    {X : UnreachedPqxdhPrimitives}
    (hcontracts : ExternContractsHoldKeygen interp) (hmatch : RealPrimsMatchKg interp)
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks)
    {stB : PqParty} {m : PreKeyMessageFields} {inner : SignalMessage}
    {k : ResponderPreKeySecrets} {x' : RecordExtras} {g' : GhostState HwBytes}
    {coins pt kseed : HwBytes} {opkSec? : Option HwBytes}
    (hwfB : PqxdhPartyInSpecDomainFor realPEParams ks.aliceAddr ks.bobAddr stB)
    (hpartyB : stB.party = .B)
    (hme : stB.me = ⟨toByteVec 32 (keygenIkSec ks.coinsB), keygenRegId ks.coinsB⟩)
    (htf : SignalMessage.tryFrom protoSignalCodec m.inner = .ok inner)
    (hid_pub : m.idPub.toList = pubBytes interp (keygenIkSec ks.coinsA))
    (hspk_priv : k.spkPriv = toByteVec 32 (keygenSpkSec ks.coinsB))
    (hk_kpkSec : k.kpkSec = toByteVec 3168 (kyber1024KeyPair kseed).2)
    (hopk : OpkMatchKg ks m k opkSec?)
    (hcoins : coins.length = 32)
    (hdec : recvPrekeyStateFor X realPEParams ks.aliceAddr ks.bobAddr .B stB.me k m
      (bytesToKey32 coins) = some (some (x', g', pt))) :
    let interp' := interpOfParams interp realPEParams
    let r := syntheticSetupKg ks kseed opkSec?
    let b_new := encodeRecordUnderExtras (fun _ => x') g'
    let pf := rpkNew_preKeyFieldsOf m inner
    ∃ (dk : SignalPqxdh.DRKey) (st' : SessionState HwBytes),
      m.spkId = k.spkId ∧ m.kpkId = k.kpkId ∧
      SignalPqxdh.Model.acceptKeys (CryptoVerification.E2E.modelPrims X realPEParams)
        (CryptoVerification.E2E.acceptInput realPEParams stB.me k m) = some dk ∧
      SessionState.tryDecryptFromRecord realPEParams.C (pqxdhSpqrSession realPEParams)
        ((pqxdhSessionParamsFor realPEParams ks.aliceAddr ks.bobAddr).expectedAddrs .B)
        inner .preKey (bytesToKey32 coins)
        (initializeRecipientSession (pqxdhSpqrSession realPEParams)
          ⟨(keyPairOf realPEParams.C stB.me.idPriv).publicKey⟩ ⟨⟨m.idPub⟩⟩
          (keyPairOf realPEParams.C k.spkPriv) (bytesToKey32 (ofU8 dk.rootKey))
          (bytesToKey32 (ofU8 dk.chainKey)) (bytesToKey32 (ofU8 dk.pqrKey))) = (.ok pt, st') ∧
      b_new.length < 2 ^ 31 ∧
      ReachablePqxdhSessionFor realPEParams ks.aliceAddr ks.bobAddr stB.me x' g' ∧
      AcceptTieD interp' r pf coins pt ⟨b_new, preKeyStoreEventsBytes m ++ pt⟩ ∧
      SpqrOooBounded (pqStateOf b_new) ∧
      (∀ rr : RecordRec, b_new = recordBytes rr →
        rr.current.aliceBaseKey = djbKey m.baseKey ∧ rr.current.pendingKyberPreKey = none) ∧
      (b_new.length < 2 ^ 32 - 2 ^ 20 → SteadyRecordCanonKg b_new) ∧
      pf.inner.senderRatchetKey.bytes.toList.length = 32 ∧
      DY.X25519.isLowOrderKey (pf.inner.senderRatchetKey.bytes.toList.map BitVec.toNat) =
        false := by
  intro interp' r b_new pf
  obtain ⟨inner', dk, st', htf', hspk_k, hkpk_k, hacc, hdec_rec, hx', hg', hrpq⟩ :=
    recvPrekeyStateFor_some_some_inv hdec
  cases Except.ok.inj (htf'.symm.trans htf)
  have hExt' := externContractsHoldCli_interpOfParams realPEParams hcontracts
  have hbase_take : pf.baseKey.take 33 = djbKey m.baseKey := preKeyFieldsOf_baseKey_take_33 m inner
  obtain ⟨_, _, hsk2_len, hpqr_len, hpq_init, hinv0, hsc0, _, hdecW, hdec_empty⟩ :=
    rpkKg_acceptSt0_and_decrypt hcontracts hmatch hwf (q := pf) rfl rfl rfl hbase_take htf
      hid_pub (congrArg CryptoVerification.E2E.LocalIdentity.idPriv hme) hspk_priv hk_kpkSec
      (hopk.imp_right fun ⟨o, ho, h1, _, h2, h3⟩ => ⟨o, ho, h1, h2, h3⟩) hacc hdec_rec
  let st0 := initializeRecipientSession (pqxdhSpqrSession realPEParams)
    ⟨(keyPairOf realPEParams.C stB.me.idPriv).publicKey⟩ ⟨⟨m.idPub⟩⟩
    (keyPairOf realPEParams.C k.spkPriv) (bytesToKey32 (ofU8 dk.rootKey))
    (bytesToKey32 (ofU8 dk.chainKey)) (bytesToKey32 (ofU8 dk.pqrKey))
  have hpq_st0 : st0.pqRatchetState =
      (pqxdhSpqrSession realPEParams).init .b2a (bytesToKey32 (ofU8 dk.pqrKey)) := rfl
  obtain ⟨hppk, hcl', _⟩ := bobSaltSeed_keys_of_st0Invs hExt' hsk2_len hinv0 hdecW
  obtain ⟨hooo_init, hlen_init⟩ := spqrInitOf_b2a_ooo_and_len_le interp' hpqr_len
  have hst0_pq_len : st0.pqRatchetState.length ≤ 1208 := by rw [hpq_st0, hpq_init]; exact hlen_init
  dsimp only [st0] at hst0_pq_len
  have hpq_grow := (spqrOooBounded_tryDecryptWithStateW_pureSpqrOf _ _ interp' _ _ _ _ _ _ _
    hdecW (by rw [hpq_st0, hpq_init]; exact hooo_init) (by omega)).2
  have hppk_g' : g'.session.pendingPreKey = false := by rw [hg']; exact hppk
  have hrec_lt31 : b_new.length < 2 ^ 31 :=
    encodeRecordX_lt_2_31_of_pqRatchetState_le_for hrpq hppk_g' (by rw [hg']; dsimp only; omega)
  obtain ⟨hscopeP, hbin, _, henc_eq, _⟩ := rpkNew_record_facts_of_wfPqFor
    (wfPqFor_minSessionParty hwfB hrpq (by rw [hg', hpartyB]) hrec_lt31) rfl hppk_g'
  have hpq_eq : pqSession x' g' = bobNewSession st' (pf.baseKey.take 33) m.regId r.regIdB := by
    have h1 := pqSession_pendingPreKey_of_false x' g' hppk_g'
    have h2 := pqSession_pendingKyberPreKey_of_false x' g' hppk_g'
    have h3 : (pqSession x' g').aliceBaseKey = pf.baseKey.take 33 := by rw [pqSession_aliceBaseKey, hx', hbase_take]; rfl
    cases hpq : pqSession x' g'
    have h4 : (pqSession x' g').state = st' := by rw [hg']; rfl
    have h5 : (pqSession x' g').remoteRegistrationId = m.regId := by rw [hx']; rfl
    have h6 : (pqSession x' g').localRegistrationId = r.regIdB := by rw [hx', hme]; rfl
    rw [hpq] at h1 h2 h3 h4 h5 h6; simp_all [bobNewSession]
  rw [hpq_eq] at hscopeP hbin henc_eq
  have hdec_empty' : exec (Proofs.libsignal.SR.SessionState.tryDecryptWithStateW
      (Proofs.libsignal.Hooks2.cryptoOf' interp') (Proofs.libsignal.SR.interpW interp')
      (pureSpqrEmptyAsNone (sha256CompressFunction interp') (mlkemOf interp') (hmacFnOf interp'))
      ((pqxdhSessionParamsFor realPEParams ks.aliceAddr ks.bobAddr).expectedAddrs .B)
      pf.inner .preKey (pureCoinsOf coins)) st0 = (.ok pt, st') := by
    rwa [coinsOf_eq_bytesToKey32 hcoins]
  have hTie : AcceptTieD interp' r pf coins pt ⟨b_new, preKeyStoreEventsBytes m ++ pt⟩ :=
    ⟨st0, st', _, ⟨rfl, m.regId, hscopeP, hbin, henc_eq⟩, hinv0, hsc0, hdec_empty'⟩
  have hooo_st' := spqrOoo_of_acceptDecrypt hExt'.1 hinv0 hdec_empty'
  have halice_len : (pf.baseKey.take 33).length = 33 := by rw [hbase_take]; simp [djbKey]
  obtain ⟨hrk_len, hrk_low⟩ := rpkBH_senderRatchetKey_len_notLow hExt'.1 hTie
  refine ⟨dk, st', hspk_k, hkpk_k, hacc, hdec_rec, hrec_lt31, hrpq, hTie,
    by rw [show b_new = _ from rpkT1_recordBytes_of_binSessionInv hbin henc_eq, pqStateOf_recordBytes]
       exact hooo_st',
    fun rr hrr => by
      obtain ⟨rr₀, hrb₀, _, hcur₀, _, hkyb₀⟩ :=
        recvPrekey_accept_record hscopeP hbin halice_len hcl' henc_eq
      exact aliceBaseKey_and_kyberNone_of_rb_kg (hrr.symm.trans hrb₀) (by rw [hcur₀]; exact hbase_take) hkyb₀,
    fun hlt => by
      obtain ⟨hcl'', hrem_eq⟩ := e5_senderClamp_of_decrypt
        (fun sc hsc => by rw [hsc0 sc hsc]; exact e5l_clamp_fix _ hsk2_len) hdec_empty'
      obtain ⟨_, _, _, _, _, _, _, hrem0, _⟩ := hinv0
      have hc := recvPrekey_accept_canon r ks.bob hscopeP hbin (hrem_eq.trans hrem0)
        halice_len hcl'' hooo_st' (henc_eq ▸ hlt)
      rwa [← henc_eq] at hc,
    hrk_len, hrk_low⟩

/-! ## 2. Trace-Level `BobStartOk` Preservation (`0 ≤ nA, nB ≤ 100`) -/

private theorem stateRel_interpOfParams_iff_rn (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (st : TRState) (rec : RecordRec) :
    StateRel (interpOfParams interp realPEParams) S g st rec ↔ StateRel interp S g st rec := by
  have hpub : ∀ xs, interpOfParams interp realPEParams x25519PublicKeySymbol xs =
      interp x25519PublicKeySymbol xs := fun xs =>
    interpOfParams_other interp realPEParams x25519PublicKeySymbol xs (by
      unfold Symbolic.Swarm.CREF.Cli.isSpqrOrHmacSymbol; decide)
  have hgam : gamma (interpOfParams interp realPEParams) S g = gamma interp S g :=
    congrFun (congrFun (gamma_interpOfParams interp realPEParams) S) g
  unfold StateRel sessionOf; simp only [hgam, hpub]

private theorem bobStartTr_frame_rn {tr : ExecTrace} {b a : Participant} {kh : BobKeyHandles}
    {regA : Nat} {mh : PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32}
    (w : BobStartOk tr b a kh regA mh pqIdx spqrMsgIdx) :
    b2Frame b tr (bobStartTr tr b a w.out w.msg w.c' w.spqr' w.key w.seed w.pqSalt w.m) := by
  have h1 := b2_next_bobStart
    (m := DY.Libsignal.Composed.Refinement.Move.bobStart b a kh regA mh pqIdx spqrMsgIdx 0)
    (b2FrameFx b tr) rfl (b2Frame_refl b tr)
  rwa [w.next_eq 0] at h1

/-! ## 3. Slot 5 Assembly (`recv_prekey_no_step_explained`) -/

section Slot5Helpers
variable {Rel : Inputs → Option Outcome → Prop} {interp : ExternInterpretation}
  {ks : KeygenSetup} {kb : KeygenBoot Rel ks} {t : CliTurnKg} {evs : List CliEventKg}
  {accepted : List HwBytes} {c : CliCallKg} {stB : PqParty}

private theorem bobKeyStoreInvN_of_partyInvFor_rn (hwf : KeygenSetupWF ks) {d : DirectorySnapshot}
    (h : PartyInvFor interp realPEParams ks accepted ks.bob stB d) :
    BobKeyStoreInvN interp ks accepted stB where
  me_eq := by simpa [coinsOfParty_bob hwf.1] using h.me_eq
  peerId_eq := by simpa [peerIkSecOf_bob hwf.1] using h.peerId_eq
  signed_eq := by simpa [coinsOfParty_bob hwf.1] using h.signed_eq
  oneTime_len := by simpa [coinsOfParty_bob hwf.1] using h.oneTime_len
  oneTime_entries := by simpa [coinsOfParty_bob hwf.1] using h.oneTime_entries
  kyberOneTime_len := by simpa [coinsOfParty_bob hwf.1] using h.kyberOneTime_len
  kyberOneTime_entries := by simpa [coinsOfParty_bob hwf.1] using h.kyberOneTime_entries
  kyberLastResort_inv := by
    have h1 := h.kyberLastResort_inv; rw [coinsOfParty_bob hwf.1] at h1
    rcases h1 with ⟨seen, hlr, hspk, hacc⟩; exact ⟨seen, hlr, hspk, hacc rfl⟩

private theorem stepInvAtKg_after_bob_accept_rn (hcontracts : ExternContractsHoldKeygen interp)
    (hmatch : RealPrimsMatchKg interp) (hwf : KeygenSetupWF ks) {accepted' : List HwBytes}
    {peer : Address} {out body : HwBytes} {files : DirectorySnapshot} {st' : PqParty}
    {m : PreKeyMessageFields} {q : PreKeyFields} {inner : SignalMessage}
    {k : ResponderPreKeySecrets} {x' : RecordExtras} {g' : GhostState HwBytes}
    {kseed : HwBytes} {pqskTerm : Bytes} {opkSec? : Option HwBytes}
    (hinv : StepInvKg interp ks kb t evs accepted)
    (hbob : c.party = ks.bob) (hcmd : c.cmd = .recv peer)
    (hstdin : c.stdin = wirePrekeyTag :: body) (hcoins : c.coins.length = 32)
    (hq : parsePreKey body = some q) (hm : preKeyOfBody? body = some m)
    (htf : SignalMessage.tryFrom protoSignalCodec m.inner = .ok inner)
    (hnotActive : ∀ p, parsePreKeyWire c.stdin = some p →
      ¬ ActiveBobBaseKeyMatchesKg (activeBobBaseKeyKg ks evs) p)
    (hboF : t.bobOff = false)
    (hB : PartyInvFor interp realPEParams ks accepted ks.bob stB (t.dirs ks.bob))
    (hB' : PqBobInvFor interp realPEParams ks accepted'
      (t.after ks c 0 out files).bobOff st' ((t.after ks c 0 out files).dirs ks.bob))
    (hacc'_eq : accepted' = if m.kpkId = 1#32 then accepted ++ [djbKey m.baseKey] else accepted)
    (hkot_pres : ∀ kidx < ks.nB,
      (∃ ky, st'.kyberOneTime[kidx]? = some (BitVec.ofNat 32 (kidx + 2), some ky)) →
      (∃ ky₀, stB.kyberOneTime[kidx]? = some (BitVec.ofNat 32 (kidx + 2), some ky₀)) ∧
        BitVec.ofNat 32 (kidx + 2) ≠ m.kpkId)
    (hot_pres : ∀ oidx < ks.nB,
      (∃ sk, st'.oneTime[oidx]? = some (BitVec.ofNat 32 (oidx + 1), some sk)) →
      (∃ sk₀, stB.oneTime[oidx]? = some (BitVec.ofNat 32 (oidx + 1), some sk₀)) ∧
        m.opkId ≠ some (BitVec.ofNat 32 (oidx + 1)))
    (hpqT : bobPqskTerm? ks m.kpkId = some pqskTerm)
    (hseed_eq : keygenKyberSeed? ks.coinsB ks.nB m.kpkId = some kseed)
    (hky_cases : KyberMatchKg ks m pqskTerm kseed)
    (hopk_cases : OpkMatchKg ks m k opkSec?)
    (hTie : AcceptTieD (interpOfParams interp realPEParams)
      (syntheticSetupKg ks kseed opkSec?) (rpkNew_preKeyFieldsOf m inner) c.coins out
      ⟨encodeRecordUnderExtras (fun _ => x') g', preKeyStoreEventsBytes m ++ out⟩)
    (hrk_len : (rpkNew_preKeyFieldsOf m inner).inner.senderRatchetKey.bytes.toList.length = 32)
    (hrk_low : DY.X25519.isLowOrderKey
      ((rpkNew_preKeyFieldsOf m inner).inner.senderRatchetKey.bytes.toList.map BitVec.toNat) = false)
    (hrecB_case : BobRecPostKg ks (t.after ks c 0 out files) x' g')
    (hrrB_bk : ∀ rr : RecordRec, (t.after ks c 0 out files).records ks ks.bob = some (recordBytes rr) →
      rr.current.aliceBaseKey = djbKey m.baseKey)
    (hrec_other : ∀ p, p ≠ ks.bob → (t.after ks c 0 out files).records ks p = t.records ks p)
    {g : Ghost} {ss : List Step} {vis : List VisEntry}
    (hE : ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g ss vis
      (evs ++ [.run (runEventOfKg c (some (0, out)))]))
    (hnrc : ¬ ReadCollisionKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g ss
      (evs ++ [.run (runEventOfKg c (some (0, out)))])) :
    StepInvAtKg interp ks (realOpaqueSem interp) g ss (t.after ks c 0 out files)
      (evs ++ [.run (runEventOfKg c (some (0, out)))]) accepted' := by
  let ev := runEventOfKg c (some (0, out))
  let t' := t.after ks c 0 out files
  let S := realOpaqueSem interp
  let interp' := interpOfParams interp realPEParams
  let r := syntheticSetupKg ks kseed opkSec?
  let pf := rpkNew_preKeyFieldsOf m inner
  let b_new := encodeRecordUnderExtras (fun _ => x') g'
  have hev_in : ev.input = wirePrekeyTag :: body := by
    simp [ev, runEventOfKg, runInputKg, hcmd, hstdin]
  have hparse_wire : parsePreKeyWire ev.input = some q := by
    rw [hev_in]; unfold parsePreKeyWire; simpa using hq
  have hparse_stdin : parsePreKeyWire c.stdin = some q := by
    rw [hstdin]; unfold parsePreKeyWire; simpa using hq
  obtain ⟨q', hq', _, hminner, hq_opk, _, hq_kpk, hq_kct, hq_bk, _, hq_try⟩ :=
    preKeyOfBody?_some_inv hm
  cases Option.some.inj (hq.symm.trans hq')
  have hinner_eq : q.inner = inner := by rw [htf] at hq_try; exact (Except.ok.inj hq_try).symm
  have hsent_eq : t'.sent = t.sent := by simp [t', CliTurnKg.after, hcmd]
  have hinitIds_eq : finalInitIdsKg (evs ++ [.run ev]) = finalInitIdsKg evs := by
    rw [finalInitIdsKg_snoc_run, nextBundleIdsOfEventKg_of_exit0 _ rfl]
    simp [nextBundleIdsKg, ev, runEventOfKg, hcmd]
  obtain ⟨ss₁, pre, s, tail, vis₁, vis₂, hss_eq, hvis_eq, hE₁, hnrc₁, hpre, htail, hrm⟩ :=
    matchesEventsKeygen_snoc_run1_split rfl hE hnrc
  have hi_pre : StepInvAtKg interp ks S g (ss₁ ++ pre) t evs accepted :=
    stepInvAtKg_of_appendsOnlyEnv (by
      unfold runTraceN; rw [runSteps_append]; exact appendsOnlyEnv_of_all_invisible pre _ hpre)
      rfl (hinv.clean g ss₁ vis₁ hE₁ hnrc₁)
  have hfits := hrm.2.2.1; rw [show ev.cmd = .recv peer from hcmd] at hfits
  cases hs_eq : s with
  | messageDecrypt _ _ _ _ _ | messageDecryptSkipped _ _ _ _ _ _ =>
    rw [hs_eq] at hrm
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpath_dec⟩ := hrm
    exact False.elim (hnotActive q hparse_stdin (hpath_dec q hparse_wire).1)
  | bobStart b a kh regA mh pqIdx spqrMsgIdx =>
    rw [hs_eq] at hrm
    have hb_eq : b = ks.bob := Option.some.inj (hbob ▸ hrm.2.1)
    have ha_eq : a = ks.alice := hrm.2.2.2.1; subst hb_eq ha_eq
    let tr := runTraceN ks (ss₁ ++ pre)
    have hreach_of : ∀ {l₁ l₂ : List Step}, ModelRunWFN ks (l₁ ++ l₂) →
        (runTraceN ks l₁).Reachable reachability := fun h =>
      runSteps_reachable _ h.2.1 ((stepsWF_append_iff _ _ _).mp h.2.2.1).1
    have hreach : tr.Reachable reachability :=
      hreach_of (l₂ := s :: tail) (by simpa [hss_eq, List.append_assoc, hs_eq] using hE.2.2.2.1)
    have hreach' : (runTraceN ks ((ss₁ ++ pre) ++ [s])).Reachable reachability :=
      hreach_of (l₂ := tail) (by simpa [hss_eq, List.append_assoc, hs_eq] using hE.2.2.2.1)
    obtain ⟨_, _, _, _, hok, _, hvis, inp, drs, outs, hvis_split,
        hinp_match, hdrs, houts, hread, hpath⟩ := hrm
    have hexp_nil : exposures tr ((Step.bobStart ks.bob ks.alice kh regA mh pqIdx spqrMsgIdx).next tr) = [] := by
      rw [step_next_eq_move_next rfl]
      exact Symbolic.Swarm.CREF.exposures_nil_of_not_leakKind rfl (by rintro ⟨⟩)
    unfold OutputsMatchKeygen at houts; rw [show ev.cmd = .recv peer from hcmd] at houts
    obtain ⟨v_acc, rfl, hv_kind, _⟩ := houts
    obtain ⟨pt_tr, hpt, ⟨w⟩⟩ : ∃ pt_tr,
        receivedPlaintext tr ((Step.bobStart ks.bob ks.alice kh regA mh pqIdx spqrMsgIdx).next tr) = some pt_tr ∧
        Nonempty (BobStartOk tr ks.bob ks.alice kh regA mh pqIdx spqrMsgIdx) := by
      have hv_mem : v_acc ∈ vis₂ := by
        rw [hvis_split]; exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _))
      rw [hvis] at hv_mem; change v_acc ∈ DY.Libsignal.Composed.Refinement.stepView _ tr _ at hv_mem
      have hok' : (Step.bobStart ks.bob ks.alice kh regA mh pqIdx spqrMsgIdx).ok tr = true := hok
      unfold DY.Libsignal.Composed.Refinement.stepView DY.Libsignal.Composed.Refinement.bobVis at hv_mem
      simp only [hok', ↓reduceIte, hexp_nil, List.append_nil, List.mem_cons, List.mem_append, List.mem_map] at hv_mem
      rcases hv_mem with (rfl | ⟨_, _, h⟩) | hacc
      · cases hv_kind
      · rw [← h] at hv_kind; cases hv_kind
      · cases hpt : receivedPlaintext tr
            ((Step.bobStart ks.bob ks.alice kh regA mh pqIdx spqrMsgIdx).next tr) with
        | none => rw [hpt] at hacc; simp at hacc
        | some pt_tr =>
          refine ⟨pt_tr, rfl, ?_⟩
          rw [step_next_eq_move_next rfl] at hpt; exact Symbolic.Swarm.CREF.rpkT_bobStart_inv hpt
    let tr' := bobStartTr tr ks.bob ks.alice w.out w.msg w.c' w.spqr' w.key w.seed w.pqSalt w.m
    have hnext : (Step.bobStart ks.bob ks.alice kh regA mh pqIdx spqrMsgIdx).next tr = tr' := by
      rw [step_next_eq_move_next rfl, w.next_eq 0]
    have htr'_eq : runTraceN ks ((ss₁ ++ pre) ++ [s]) = tr' := by
      unfold runTraceN; rw [runSteps_append, hs_eq]; exact hnext
    have hreach_tr' : tr'.Reachable reachability := htr'_eq ▸ hreach'
    have hrec_w : DY.Libsignal.Composed.Refinement.received tr [mh.ek, mh.ct, mh.msg] =
        [w.ek, w.ct, w.raw] := by
      simp only [DY.Libsignal.Composed.Refinement.received, List.filterMap_cons, List.filterMap_nil,
        rpkT_getMessageSentAt_of_at? w.hek, rpkT_getMessageSentAt_of_at? w.hct,
        rpkT_getMessageSentAt_of_at? w.hmsg]
    have hnr : DY.Libsignal.Composed.Refinement.newRandoms tr
        ((Step.bobStart ks.bob ks.alice kh regA mh pqIdx spqrMsgIdx).next tr) =
        [(randTerm tr.length 32, 32)] :=
      hnext ▸ Symbolic.Swarm.CREF.CliPure.rpkT1_newRandoms_bobStartTr
        tr ks.bob ks.alice w.out w.msg w.c' w.spqr' w.key w.seed w.pqSalt w.m
    have hvis2_eq : vis₂ = ⟨.recv, [w.ek, w.ct, w.raw] ++ (w.opk.map DY.DiffieHellman.dhPk).toList,
        .preKeyRecv, none⟩ :: rngEntry (randTerm tr.length 32) ::
        [⟨.accept, [pt_tr], .single, DY.Libsignal.Composed.Refinement.eventIdx
          DY.Libsignal.Composed.Refinement.isBobDone tr
          ((Step.bobStart ks.bob ks.alice kh regA mh pqIdx spqrMsgIdx).next tr)⟩] := by
      rw [hvis]; change DY.Libsignal.Composed.Refinement.stepView _ tr _ = _
      unfold DY.Libsignal.Composed.Refinement.stepView DY.Libsignal.Composed.Refinement.bobVis
      have hok' : (Step.bobStart ks.bob ks.alice kh regA mh pqIdx spqrMsgIdx).ok tr = true := hok
      simp only [hok', ↓reduceIte, hexp_nil, List.append_nil, hrec_w, hpt,
        Symbolic.Swarm.CREF.bobOpkPk_eq tr ks.bob kh w.opk w.hopk,
        hnr, List.map_cons, List.map_nil, List.cons_append, List.nil_append, Option.map_some,
        Option.toList_some]
    rw [hvis2_eq] at hvis_split; injection hvis_split with hinp_eq htail_eq; subst hinp_eq
    have hopk_match : PreKeyRecvOpkMatchesKeygen interp ks S g ev.input
        ([w.ek, w.ct, w.raw] ++ (w.opk.map DY.DiffieHellman.dhPk).toList) := hinp_match.2
    have hrep : (⟨w.ek, w.ct, w.raw⟩ : PreKeyRepKg) ∈
        preKeyRepresentationsOnKeygen interp ks S g tr ev.input := hread
    have hrng_eq : g.σ tr.length 32 = c.coins ∧ gamma interp S g (randTerm tr.length 32) = c.coins := by
      have hdrs_eq : drs = [rngEntry (randTerm tr.length 32)] := by
        rcases drs with _ | ⟨_, _ | _⟩ <;> simp at htail_eq
        exact congrArg List.singleton htail_eq.1.symm
      have h := drawsMatch_singleton_randTerm_eq_kg (by decide) hE.2.2.1
        (by rw [hvis_eq]; exact List.mem_append_right _ (by rw [hvis2_eq]; simp)) (hdrs_eq ▸ hdrs)
      have htk : c.coins.take 32 = c.coins := List.take_of_length_le (Nat.le_of_eq hcoins)
      exact ⟨h.1.trans htk, h.2.trans htk⟩
    have hM_pre := matchesEventsAtKeygen_append_invisible hpre hE₁.2.2.2.2
    obtain ⟨_, h_ikB, h_spkB, h_regA, _⟩ := setupKeyProv_of_matchesEventsAtKeygen hwf.1 hM_pre
    have hpf := hpath q hparse_wire
    have hikB_eq : w.ikB = randTerm 5 32 := h_ikB kh.ik _ w.hik rfl
    have hspk_eq : w.spk = randTerm 10 32 := h_spkB kh.spk _ w.hspk rfl
    have hikA_eq : w.ikAPk = DY.DiffieHellman.dhPk (randTerm 0 32) := h_regA regA w.ikAPk w.vkA w.honest w.hreg
    have hpqsk_eq : w.pqsk = pqskTerm := by
      have hgk := hpf.2.2.1 m.kpkId pqskTerm hq_kpk hpqT
      rw [getKey_eq_some_of_at?_kg w.hpq] at hgk; exact Option.some.inj hgk
    have hopk_none_fn : q.preKeyId = none → w.opk = none := fun hnone => by
      cases hopk : w.opk with
      | none => rfl
      | some _ =>
        rw [hopk] at hopk_match; obtain ⟨_, p', _, hp', hid, _⟩ := hopk_match
        cases Option.some.inj (hparse_wire.symm.trans hp'); rw [hnone] at hid; cases hid
    have hopk_some_fn : ∀ id opkTerm, q.preKeyId = some id → bobOpkTerm? ks id = some opkTerm →
        w.opk = some opkTerm := fun id opkTerm hid hopkT => by
      obtain ⟨_, hkh, hgk⟩ := hpf.2.2.2 id opkTerm hid hopkT
      have hst := w.hopk; unfold Symbolic.Swarm.CREF.StOpt at hst; rw [hkh] at hst
      cases hopk : w.opk with
      | none => rw [hopk] at hst; exact False.elim hst
      | some _ =>
        rw [hopk] at hst; rw [getKey_eq_some_of_at?_kg hst] at hgk
        exact congrArg some (Option.some.inj hgk)
    have hnkm_pf : ¬ KyberMismatchOnKeygen interp kyber1024KeyPair ks S g pf ⟨w.ek, w.ct, w.raw⟩ := by
      rintro ⟨kid, pqT, sd, eT, ctW, ssW, h1, h2, h3, h4, h5, h6, h7, h8⟩
      exact hnrc ⟨evs, ev, [], ss₁ ++ pre, tail, .bobStart ks.bob ks.alice kh regA mh pqIdx spqrMsgIdx,
        vis₁, out, rfl, by simpa [List.append_assoc, hs_eq] using hss_eq, ⟨peer, hcmd⟩, rfl,
        hM_pre, ⟨q, w.ek, w.ct, w.raw, hparse_wire, rpkT_getMessageSentAt_of_at? w.hek,
         rpkT_getMessageSentAt_of_at? w.hct, rpkT_getMessageSentAt_of_at? w.hmsg,
         ⟨kid, pqT, sd, eT, ctW, ssW, hq_kpk ▸ h1, h2, h3, h4, h5, hq_kct ▸ h6, h7, h8⟩⟩⟩
    have hlay := setupTraceN_full_layout ks hwf
    have hγ_s : ∀ idx, (setupTraceN ks).at? idx = some (Symbolic.Proofs.Keygen.SlotEnv.RndEntry 32) →
        gamma interp S g (randTerm idx 32) = ks.fresh idx 32 := fun idx h => by
      rw [gamma_randTerm_pos _ _ _ idx 32 (by omega), ghost_sigma_of_setup_rnd hE h]
    have hγ_ikA : gamma interp S g (randTerm 0 32) = keygenIkSec ks.coinsA := hγ_s 0 hlay.rnd_ikA
    have hγ_ikB : gamma interp S g (randTerm 5 32) = keygenIkSec ks.coinsB := hγ_s 5 hlay.rnd_ikB
    have hγ_spk : gamma interp S g (randTerm 10 32) = keygenSpkSec ks.coinsB := hγ_s 10 hlay.rnd_spkB
    obtain ⟨_, _, _, ⟨q₁, hq₁_w, hbk₁, hct₁, _, _⟩,
        q₂, hq₂_w, ⟨msg', hparse', hwire_g, hmac_g, hspqr_mac, hct_g, hrk_g, hpqr_g, hcnt_g, hver_g⟩⟩ := hrep
    rw [hparse_wire] at hq₁_w hq₂_w; cases Option.some.inj hq₁_w; cases Option.some.inj hq₂_w
    rw [w.hparse] at hparse'; cases Option.some.inj hparse'
    have hγ_ek_ec : djbKey m.baseKey = ecKey (gamma interp S g w.ek) := hq_bk.symm.trans hbk₁
    have hγ_ek : gamma interp S g w.ek = ekBytes pf := by
      unfold djbKey ecKey at hγ_ek_ec
      rw [Symbolic.Swarm.CREF.Cli.Slots.ekBytes_preKeyFieldsOf]; exact (List.cons.inj hγ_ek_ec).2.symm
    have hγ_ct : gamma interp S g w.ct = m.kyberCt.toList := by
      rw [hq_kct] at hct₁; exact (List.cons.inj (Option.some.inj hct₁)).2.symm
    have hγ_eq : ∀ t, gamma interp' S g t = gamma interp S g t := fun t =>
      congrFun (congrFun (congrFun (gamma_interpOfParams interp realPEParams) S) g) t
    have hExt' := externContractsHoldCli_interpOfParams realPEParams hcontracts
    obtain ⟨hInit', hRecvState'⟩ := realOpaqueSem_spqr_interpOfParams hmatch
    have hγ_kem : gamma interp' S g ((errToOption (DY.PQKem.kemDecap w.pqsk w.ct)).getD
        (DY.PQKem.kemRejKey w.pqsk w.ct)) =
        (DY.Libsignal.Composed.Refinement.kyberDecapsBytes interp' r m.kyberCt.toList).getD [] := by
      rw [hγ_eq, hpqsk_eq,
        gamma_bobKemShareN hwf hE.2.1 hnkm_pf rfl hpqT hseed_eq
          (by simp [pf, rpkNew_preKeyFieldsOf]; unfold CryptoVerification.E2E.kyberKey DY.Libsignal.Composed.Refinement.kyberKey; rw [hγ_ct])
          (by rw [hγ_ct]; simp),
        hγ_ct, syntheticSetupKg_kyberDecapsBytes]
      dsimp only [interp']; rw [interpOfParams_other interp realPEParams kyberDecapsSymbol _ (by decide)]
    have hsec_r := syntheticSetupKg_secretBytes ks hwf kseed opkSec?
    have hγ_opk : Option.map (gamma interp' S g) (w.opk.map (agree w.ek ·)) =
        pf.preKeyId.map (fun _ => dhAgreeBytes interp' (secretBytes r 6) (ekBytes pf)) := by
      rcases hopk_cases with ⟨hop_none, _, rfl⟩ | ⟨oidx, hoidx, hop_some, hopT, _, rfl⟩
      · simp [pf, rpkNew_preKeyFieldsOf, hop_none, hopk_none_fn (hq_opk.trans hop_none)]
      · have hγ_o : gamma interp' S g (randTerm (22 + 10 * oidx) 32) = keygenOpkSec ks.coinsB oidx := by
          rw [hγ_eq, gamma_randTerm_pos _ _ _ (22 + 10 * oidx) 32 (by omega),
            ghost_sigma_of_setup_rnd hE (hlay.bob_pairs oidx hoidx).1]
          unfold KeygenSetup.fresh; dsimp only
          repeat first | rw [ite_eq_right_iff.mpr fun h => by omega] | rw [ite_eq_left_iff.mpr fun h => by omega]
          congr 1; omega
        simp only [pf, rpkNew_preKeyFieldsOf, hop_some,
          hopk_some_fn _ _ (hq_opk.trans hop_some) hopT, Option.map_some, Option.some.injEq]
        rw [gamma_agree interp' hExt'.1, hγ_o, hγ_eq, hγ_ek, hsec_r.2.2.2 _ rfl]; rfl
    have hPk_eq : gamma interp' S g w.msg.ratchetKey = pf.inner.senderRatchetKey.bytes.toList := by
      rw [hγ_eq, hrk_g, hinner_eq]; rfl
    have hPkLen : (gamma interp' S g w.msg.ratchetKey).length = 32 := hPk_eq ▸ hrk_len
    have hTheir := (Proofs.libsignal.RngG.CliPure.R3.publicKey_eq_vec32_of_toList_eq hPk_eq.symm).1
    have hCtr : UInt32.ofBitVec pf.inner.counter = w.msg.counter := by
      rw [← UInt32.ofBitVec_toBitVec w.msg.counter]; congr 1; apply BitVec.eq_of_toNat_eq
      change pf.inner.counter.toNat = w.msg.counter.toNat
      rw [show pf.inner.counter = q.inner.counter by simp [pf, rpkNew_preKeyFieldsOf, hinner_eq]]
      exact hcnt_g.symm
    have hfresh_sk : ∀ j < w.msg.counter.toNat, DY.Libsignal.TripleRatchet.receiverKeyUsedB tr
        ((rpkR_finalSt w).sessionInfo ks.bob)
        (DY.Libsignal.TripleRatchet.kdfCk (chainKeyAt
          (bobRatchetedChain w.out.keys w.msg.ratchetKey w.out.spkSk).chainKey j)).2
        (UInt32.ofNat j) 2 = false := fun j _ => by
      apply Symbolic.Swarm.CREF.CliPure.TR.receiverKeyUsedB_false_of_no_messageKey_tr
      intro pqSalt n rIdx pIdx i hev
      obtain ⟨_, _, doneIdx, ikm, dh₁, ck₀, hs, hroot, hseed⟩ :=
        (Symbolic.Swarm.COMPOSED.CompRatchet.compScheduleInv_reachable hreach).eventOK _ ⟨i, hev⟩
      obtain ⟨ikm_w, e_w, he_w_def, hikm_w_def, _, hroot_w⟩ := rpkSF_bobRatchetedChain_root w
      have hck₀_eq : ck₀ = (bobRatchetedChain w.out.keys w.msg.ratchetKey w.out.spkSk).chainKey :=
        (Symbolic.Swarm.COMPOSED.CompRatchet.chainKeyAt_root_inj hroot_w.isChainRoot hroot.isChainRoot
          (Symbolic.Swarm.COMPOSED.CompTermAlgebra.kdfCk_snd_inj hseed)).1.symm
      subst hck₀_eq
      have hikm_eq : ikm = ikm_w := (hroot.eq_iff hroot_w).2.1
      obtain ⟨_, _, hrole⟩ := hs
      simp only [show ((rpkR_finalSt w).sessionInfo ks.bob).initiator = false from rfl,
        Bool.false_eq_true, ↓reduceIte] at hrole
      obtain ⟨b', a', keys', ikB', ikA', spkSk', pqsk', opk', ek', ct', dh4', e',
        _, _, hne_ik_spk, hevB, _, _, hikm', _⟩ := hrole
      obtain ⟨sB, sS, sQ, oB, eB, _, _, _, _, _, h_pqpk, _, _, hcan', hdecB, hkeysB, -⟩ :=
        (Symbolic.Swarm.COMPOSED.CompInv.spqrInv_of_reachable tr hreach).bobDone _ _ _ _ _ _ _ _ _ _ doneIdx hevB
      have h_eB_eq : eB = e_w := (pqxdhIkm_inj
        (hdecB ▸ view_concat_bobKemShare sQ ct') (he_w_def ▸ view_concat_bobKemShare w.pqsk w.ct)
        ((pqxdhKdf_rk_inj (congrArg DY.Libsignal.PQXDH.HandshakeKeys.rk hkeysB)).symm.trans
          (hikm_eq.trans hikm_w_def))).2.2.2.2
      have hpqpk_eq : DY.PQKem.kemPk pqsk' = DY.PQKem.kemPk w.pqsk := by
        rw [h_pqpk]; rw [hdecB, he_w_def] at h_eB_eq
        rcases hd1 : errToOption (DY.PQKem.kemDecap sQ ct') with _ | ss1 <;>
        rcases hd2 : errToOption (DY.PQKem.kemDecap w.pqsk w.ct) with _ | ss2 <;>
          simp only [hd1, hd2, Option.getD_none, Option.getD_some] at h_eB_eq
        · exact congrArg DY.PQKem.kemPk (kemRejKey_inj.mp h_eB_eq).1
        · obtain ⟨_, _, rfl⟩ := errToOption_kemDecap_eq_some_iff.mp hd2; exact (kemRejKey_ne_kemEncap_snd _ _ _ _ h_eB_eq).elim
        · obtain ⟨_, _, rfl⟩ := errToOption_kemDecap_eq_some_iff.mp hd1; exact (kemRejKey_ne_kemEncap_snd _ _ _ _ h_eB_eq.symm).elim
        · obtain ⟨_, _, rfl⟩ := errToOption_kemDecap_eq_some_iff.mp hd1
          obtain ⟨_, _, rfl⟩ := errToOption_kemDecap_eq_some_iff.mp hd2; exact (kemEncap_snd_inj h_eB_eq).1
      have hlt_done := DY.Trace.EventLoggedAt_implies_i_le_length _ _ _ hevB
      have hget_done : tr.getEventAt PQXDHEvent doneIdx = some (.BobDone b' a'
          (DY.DiffieHellman.dhPk ikB') ikA' (DY.DiffieHellman.dhPk spkSk')
          (DY.PQKem.kemPk pqsk') opk' ek' ct' (DY.Libsignal.PQXDH.pqxdhKdf ikm)) := by
        simp only [DY.Trace.getEventAt_eq_1, (DY.Trace.EventLoggedAt_eq_1 ..).mp hevB]
      have hfr : FreshKyberPreKeyOnKg interp ks S g tr q := (hpath q hparse_wire).2.1
      unfold FreshKyberPreKeyOnKg at hfr; rw [hq_kpk] at hfr
      by_cases h1 : m.kpkId = 1#32
      · simp only [h1, ↓reduceIte] at hfr
        have hw_lr : w.pqsk = randTerm 16 64 := by
          have hp := hpqsk_eq ▸ hpqT
          unfold bobPqskTerm? at hp; simp only [h1, ↓reduceIte, Option.some.injEq] at hp; exact hp.symm
        have hparts := pqxdhIkm_inj_parts (by simpa only [agree] using hikm'.symm.trans (hikm_eq.trans hikm_w_def))
        have hspk_e : spkSk' = w.spk := Classical.byContradiction fun hne_spk => by
          obtain ⟨hek₁, hek₂⟩ := dh_eq_of_sk_ne hne_spk hparts.2.2.1
          have hdh2 := hparts.2.1; rw [hek₁, hek₂] at hdh2
          exact (dh_eq_dh_dhPk_cases hdh2).elim (fun h => hne_spk (dhPk_inj h.1).symm) (fun h => hne_ik_spk h.2)
        subst hspk_e
        have hek_e : ek' = w.ek := by
          rw [← x25519Key_of_isCanonicalKey hcan', ← x25519Key_of_isCanonicalKey w.hcan,
              Symbolic.Swarm.COMPOSED.CompRatchet.dh_right_inj hparts.2.2.1]
        subst hek_e
        exact hfr w.ek (List.mem_filterMap.mpr ⟨doneIdx, List.mem_range.mpr hlt_done,
          by simp [hget_done, hpqpk_eq, hw_lr]⟩) hbk₁
      · simp only [h1, ↓reduceIte, hpqsk_eq ▸ hpqT] at hfr
        exact hfr (hpqpk_eq ▸ List.mem_filterMap.mpr ⟨doneIdx, List.mem_range.mpr hlt_done, by rw [hget_done]⟩)
    obtain ⟨rec_new, hb_new_eq, hrel_new', hsk_new', hnd_new'⟩ :
        Symbolic.Swarm.CREF.RpkRecRel interp' S g tr' ks.bob (rpkR_finalSt w) b_new := by
      obtain ⟨st0, st', _, ⟨_, f248, _, hbin, hsm⟩, hinv_t, _, hdec_t⟩ := hTie
      have ⟨_, _, hrc0, _⟩ := hinv_t
      obtain ⟨_, tr_out, _, hTr, hSt2⟩ := Proofs.libsignal.RngG.R3.tryDecryptWithStateW_ok_inv hdec_t
      obtain ⟨_, _, r2, _, newPqrState, pqrKey, hEnsure, hConsume, hspqr, hMac, _, hTrOut⟩ :=
        Proofs.libsignal.RngG.R3.tripleRatchet_decryptW_ok_inv hTr
      have hst' : st' =
        { st0 with
          rootKey := r2.rootKey, previousCounter := r2.previousCounter,
          senderChain := r2.senderChain, receiverChains := r2.receiverChains,
          pqRatchetState := newPqrState, pendingPreKey := false } := by rw [hSt2, hTrOut]
      let s0 : Session (List (BitVec 8)) :=
        { state := st0, pendingPreKey := none, pendingKyberPreKey := none,
          aliceBaseKey := pf.baseKey.take 33, remoteRegistrationId := f248, localRegistrationId := r.regIdB }
      have hrel0 : StateRel interp' S g (bobInitSt ks.alice w.out.ikB w.out.ikA w.out.keys w.out.spkSk
            w.msg.ratchetKey) (sessionToRecordRec (rpkSessionNorm (rpkSpkPub interp' r) s0)) := by
        let stInit := bobInitSt ks.alice w.out.ikB w.out.ikA w.out.keys w.out.spkSk w.msg.ratchetKey
        let sN := rpkSessionNorm (rpkSpkPub interp' r) s0
        obtain ⟨ct_w', hst0_ver, hst0_rc, hct_eq, _, _, _, hik_eq, hloc_eq, hst0_rk,
            ⟨pubKp, hst0_sc⟩, hst0_pq⟩ := rpkN_acceptSt0ModelInvs_norm (s := s0) (rpkSpkPub interp' r) hinv_t
        have : ct_w' = m.kyberCt.toList := (List.cons.inj (Option.some.inj hct_eq)).2.symm; subst this
        let ikm := pqxdhIkm (agree (DY.DiffieHellman.dhPk (randTerm 0 32)) (randTerm 10 32))
          (agree w.ek (randTerm 5 32)) (agree w.ek (randTerm 10 32)) (w.opk.map (agree w.ek ·))
          ((errToOption (DY.PQKem.kemDecap w.pqsk w.ct)).getD (DY.PQKem.kemRejKey w.pqsk w.ct))
        have hkeys_eq : w.keys = DY.Libsignal.PQXDH.pqxdhKdf ikm := by
          have hag := w.hagree; unfold DY.Libsignal.PQXDH.bobAgreement at hag
          simp only [Pure.pure, Option.some.injEq] at hag; rw [hikB_eq, hspk_eq, hikA_eq] at hag; exact hag.symm
        have hγ_ikAPk : gamma interp' S g (DY.DiffieHellman.dhPk (randTerm 0 32)) =
            pubBytes interp' (secretBytes r 0) := by rw [gamma_dhPk_kg, hγ_eq, hγ_ikA, hsec_r.1]
        have hikm_gamma : gamma interp' S g ikm = pqxdhIkmBytes
              (dhAgreeBytes interp' (secretBytes r 2) (pubBytes interp' (secretBytes r 0)))
              (dhAgreeBytes interp' (secretBytes r 1) (ekBytes pf))
              (dhAgreeBytes interp' (secretBytes r 2) (ekBytes pf))
              (pf.preKeyId.map fun _ => dhAgreeBytes interp' (secretBytes r 6) (ekBytes pf))
              ((DY.Libsignal.Composed.Refinement.kyberDecapsBytes interp' r m.kyberCt.toList).getD []) := by
          dsimp only [ikm]
          rw [gamma_pqxdhIkm, hγ_opk, gamma_agree interp' hExt'.1, gamma_agree interp' hExt'.1,
            gamma_agree interp' hExt'.1, hγ_ikAPk, hγ_eq, hγ_eq, hγ_eq, hγ_ikB, hγ_spk,
            ← hsec_r.2.1, ← hsec_r.2.2.1, hγ_ek, hγ_kem]; rfl
        obtain ⟨hrk_gamma, hck_gamma, hpqr_gamma⟩ := by
          have hk := gamma_pqxdhKdf interp' S g ikm; rw [← hkeys_eq, hikm_gamma] at hk; exact hk
        rw [← hck_gamma] at hst0_sc
        have hofFn : ∀ (l : HwBytes), l.length = 32 →
            (List.Vector.ofFn (n := 32) (fun i => l.getD i.val 0#8)).toList = l :=
          fun l hl => toByteVec_toList_of_len hl
        have hid_ser : ∀ b : HwBytes, (pubBytes interp' b).length = 32 →
            (IdentityKey.mk ⟨List.Vector.ofFn (fun i : Fin 32 => (pubBytes interp' b).getD i.val 0#8)⟩).serialize =
            serializedKey ((ecKey (pubBytes interp' b)).drop 1) := fun b hb => by
          unfold IdentityKey.serialize CryptoGames.LibsignalSession.PublicKey.serialize serializedKey ecKey
          rw [hofFn _ hb]; rfl
        have hpub_ser : pubKp.serialize =
            serializedKey ((interp' x25519PublicKeySymbol [clamp (gamma interp' S g w.out.spkSk)]).getD []) := by
          have hpk_eq : pubKp = rpkSpkPub interp' r := by
            have hsc_def : sN.state.senderChain = s0.state.senderChain.map (fun sc =>
                { sc with ratchetKey := { sc.ratchetKey with publicKey := rpkSpkPub interp' r } }) := rfl
            rw [hst0_sc] at hsc_def
            cases hsc0 : s0.state.senderChain with
            | none => rw [hsc0] at hsc_def; cases hsc_def
            | some _ => rw [hsc0, Option.map_some] at hsc_def; exact congrArg (·.ratchetKey.publicKey) (Option.some.inj hsc_def)
          rw [hpk_eq, rpkSpkPub_serialize hExt'.1 r]
          show _ = serializedKey ((interp' x25519PublicKeySymbol [clamp (gamma interp' S g w.spk)]).getD [])
          rw [hspk_eq, hγ_eq, hγ_spk, hsec_r.2.2.1]
        have hloc : sN.state.localIdentity.serialize = serializedKey ((gamma interp' S g stInit.myIk).drop 1) := by
          dsimp only [stInit, bobInitSt, BobStartOk.out, bobOut]
          rw [hloc_eq, hikB_eq, gamma_serializedIk, gamma_dhPk_kg, hγ_eq, hγ_ikB, ← hsec_r.2.1]
          exact hid_ser _ (hExt'.1.x25519_public_key_length _)
        have hrem : (sN.state.remoteIdentity.map IdentityKey.serialize).getD [] =
            serializedKey ((gamma interp' S g stInit.peerIk).drop 1) := by
          dsimp only [stInit, bobInitSt, BobStartOk.out, bobOut]
          rw [hik_eq, Option.map_some, Option.getD_some, hikA_eq, gamma_serializedIk, hγ_ikAPk]
          exact hid_ser _ (hExt'.1.x25519_public_key_length _)
        have hrk : keyToBytes32 sN.state.rootKey = gamma interp' S g stInit.rk := by
          rw [hst0_rk, ← hrk_gamma, Proofs.libsignal.RngG.CliPure.DecCrypto.keyToBytes32_bytesToKey32_of_length_eq_32
            _ (by rw [hrk_gamma]; exact length_hmacWith _ _ _)]; rfl
        have hpriv : (List.Vector.ofFn (n := 32) (fun i => (clamp (secretBytes r 2)).getD i.val 0#8)).toList =
            clamp (gamma interp' S g stInit.dhs) := by
          rw [hofFn _ (by rw [hsec_r.2.2.1]; unfold clamp; simp [keygenSpkSec_length hwf.2.2.2.2.2])]
          show clamp (secretBytes r 2) = clamp (gamma interp' S g w.spk)
          rw [hspk_eq, hγ_eq, hγ_spk, hsec_r.2.2.1]
        have hck : keyToBytes32 (bytesToKey32 (gamma interp' S g w.keys.ck)) = gamma interp' S g w.keys.ck :=
          Proofs.libsignal.RngG.CliPure.DecCrypto.keyToBytes32_bytesToKey32_of_length_eq_32
            _ (by rw [hck_gamma]; exact length_hmacWith _ _ _)
        have hpq : sN.state.pqRatchetState = gamma interp' S g stInit.spqr := by
          dsimp only [stInit, bobInitSt, BobStartOk.out, bobOut]
          rw [hst0_pq, ← hpqr_gamma, gamma_spqrInit_aux, gamma_spqrParams_b2a_aux, hInit']
        refine ⟨rfl, ?_⟩
        unfold sessionToRecordRec eraseSkipped eraseUnmodelled sessionOf sessionToSessionRec
          Swarm.Phase0WholeFunctionBridge.senderChainToChainRec
        rw [hst0_ver, hst0_rc, hst0_sc, hloc, hrem, hrk, hpq]
        dsimp only [Option.map_some, List.map_nil]; rw [hpub_ser, hpriv, hck]; rfl
      have hspqr' : gamma interp' S g w.spqr' = newPqrState := by
        have hpq0 : st0.pqRatchetState =
            gamma interp' S g (DY.Spqr.spqrInit w.keys.pqr DY.Libsignal.TripleRatchet.spqrB2A) := by
          simpa [sessionOf, bobInitSt, BobStartOk.out, bobOut, eraseSkipped, eraseUnmodelled,
            sessionToRecordRec, sessionToSessionRec, rpkSessionNorm, s0] using congrArg (·.pqRatchetState) hrel0.2
        exact rpkT1_spqr_of_faithfulInner hRecvState' w
          ⟨w.msg, w.hparse, (hγ_eq _).trans (by rw [hwire_g, show pf.message = q.message from hminner]),
           (hγ_eq _).trans (by rw [hmac_g, show pf.message = q.message from hminner]), hspqr_mac,
           (hγ_eq _).trans (by rw [hct_g, hinner_eq]; rfl), hPk_eq,
           by rw [hγ_eq, hpqr_g, hinner_eq]; rfl,
           hcnt_g.trans (by rw [hinner_eq]; rfl), hver_g.trans (by rw [hinner_eq]; rfl)⟩
          st0 newPqrState pqrKey hpq0 hspqr
      cases Proofs.libsignal.RngG.R3.decryptOkBranch_of_ensure_consume hEnsure hConsume hMac with
      | skipped _ hFind _ _ _ | existing _ _ _ _ hFind _ _ _ _ _ _ _ =>
        obtain ⟨_, _, _, hrc', _, _⟩ :=
          Proofs.libsignal.RngG.CliPure.R3.findReceiverChainKey_ok_some _ _ _ hFind
        have hm := List.mem_of_getElem? hrc'; rw [hrc0] at hm; cases hm
      | ratchet ck ck_adv ck_next r1 r_adv hFind hDh hNotLt hJump hAdv hNext hSet _ _ =>
        obtain ⟨_, _, _, _, _, _, _, hr1_eq⟩ := Proofs.libsignal.RngG.R3.dhRatchetStep_ok_inv hDh
        have h := rpkD_stateRel_and_consumeMessageKey_of_dhRatchetStep interp' S g hExt'.1
          (s := s0) (P := rpkSpkPub interp' r) (hrel := hrel0) (hRkLen := rpkT1_rkLen w)
          (hDhsLen := by
            show (gamma interp' S g w.spk).length = 32
            rw [hγ_eq, hspk_eq, hγ_spk]; exact keygenSpkSec_length hwf.2.2.2.2.2)
          (hCkLens := by intro c hc; simp [bobInitSt] at hc) (hTheir := hTheir)
          (hPkLen := hPkLen) (hRng := hrng_eq.1) (hRngLen := hcoins) (hspqr' := hspqr')
          (hFindNone := hFind) (hStep := hDh) (hNotLt := hNotLt)
          (hJump := by rw [hr1_eq] at hJump; omega) (hAdv := hAdv) (hNext := hNext) (hSet := hSet)
        rw [rpkT1_trDh_bobInitSt] at h; dsimp only at h
        obtain ⟨-, mks', seed, c', hcons, -, -, -, -, -, -, -, hRel, hRcMem, hMks'⟩ := h
        rw [hCtr] at hcons; rcases Prod.mk.inj (Option.some.inj (hcons.symm.trans w.hcons)) with ⟨rfl, rfl⟩
        let s1 := bobNewSession st' (pf.baseKey.take 33) f248 r.regIdB
        have hs1_eq : s1 =
          { s0 with
            state :=
              { s0.state with
                rootKey := r2.rootKey, previousCounter := r2.previousCounter,
                senderChain := r2.senderChain, receiverChains := r2.receiverChains,
                pqRatchetState := newPqrState, pendingPreKey := false },
            pendingPreKey := none, pendingKyberPreKey := none } := by
          dsimp only [s1, bobNewSession, s0]; rw [hst']
        refine ⟨sessionToRecordRec s1, rpkT1_recordBytes_of_binSessionInv hbin hsm,
          by rw [hs1_eq]; exact hRel, fun c hc k hk => ?_,
          Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.nodup_and_lt_of_dhRatchetStep_tr
            (s := s0) (s' := s1) hFind hDh hNotLt hAdv hNext hSet (congrArg (·.state.receiverChains) hs1_eq)
            (by refine ⟨?_, ?_, ?_⟩ <;> simp [s0, hrc0, sessionToRecordRec, sessionToSessionRec])⟩
        obtain ⟨rc, hrc, rfl⟩ := List.mem_map.1 hc
        have hrc_eq : rc = ⟨pf.inner.senderRatchetKey, some ck_next, mks'⟩ := by
          rw [hs1_eq] at hrc
          exact (hRcMem rc hrc).resolve_left fun h0 => by have : rc ∈ st0.receiverChains := h0; simp [hrc0] at this
        subst hrc_eq; obtain ⟨mk, hmk, rfl⟩ := List.mem_map.1 hk
        obtain ⟨j, hj, -, hctr, -, hseed, -⟩ := hMks' mk hmk
        have hj' : j < w.msg.counter.toNat := by rw [hCtr] at hj; simpa [bobRatchetedChain] using hj
        have hctr_j : UInt32.ofBitVec mk.counter = UInt32.ofNat j := by rw [hctr]; simp [bobRatchetedChain]
        obtain ⟨hlog, hsk, hrk⟩ := rpkRR_skipped_T3 tr hreach ks.bob ks.alice w.out w.msg w.c' w.spqr'
          w.key w.seed w.pqSalt w.m hj' (hfresh_sk j hj')
        refine ⟨w.msg.ratchetKey, 2,
          (bobStartPreSkipTr tr ks.bob ks.alice w.out w.msg w.key).length + w.msg.counter.toNat + 2,
          (bobStartPreSkipTr tr ks.bob ks.alice w.out w.msg w.key).length + j,
          (DY.Libsignal.TripleRatchet.kdfCk (chainKeyAt
            (bobRatchetedChain w.out.keys w.msg.ratchetKey w.out.spkSk).chainKey j)).2,
          by rw [hctr_j]; exact hlog, by rw [hsk]; rfl,
          by rw [hctr_j]
             change (!DY.Libsignal.TripleRatchet.receiverKeyUsedB _
               ((bobRatchetedSt ks.alice w.out.ikB w.out.ikA w.out.keys w.out.spkSk w.msg.ratchetKey
                 (randTerm tr.length 32)).sessionInfo ks.bob) _ _ _) = true
             rw [hrk]; rfl, hseed.symm,
          by show pf.inner.senderRatchetKey.serialize = _; rw [hTheir]
             unfold CryptoGames.LibsignalSession.PublicKey.serialize serializedKey; congr 1
             exact Proofs.libsignal.RngG.CliPure.DecCrypto.vec32_toList_of_length_eq_32 _ hPkLen,
          by dsimp only [rpkR_finalSt, bobRatchetedSt, bobRatchetedChain, setRecvChain, findRecvChain, List.map]
             by_cases h : (w.msg.ratchetKey == w.c'.ratchetKey) = true
             · simp [(beq_iff_eq.mp h).symm]
             · simp [h]⟩
    obtain ⟨tr₀, htr₀⟩ := rpkR_bobStartTr_last w
    have hbob_get : ((getLocalState ks.bob tr₀.length : Traceful TRState).run tr').1 =
        some (rpkR_finalSt w) := by
      rw [show tr' = tr₀.append (TRStE ks.bob (rpkR_finalSt w)) from htr₀]
      exact getLocalState_append_stEntry_at_length tr₀ ks.bob (rpkR_finalSt w)
    have hbob_cur : isCurrentSnapshot tr' tr₀.length = true := by
      rw [show tr' = tr₀.append (TRStE ks.bob (rpkR_finalSt w)) from htr₀]
      exact isCurrentSnapshot_append_stEntry_at_length tr₀ ks.bob (rpkR_finalSt w)
    have hks_new : TRKeyShape interp S g (rpkR_finalSt w) :=
      ⟨by dsimp only [rpkR_finalSt, bobRatchetedSt]; rw [hrng_eq.2]; exact hcoins,
       by dsimp only [rpkR_finalSt, bobRatchetedSt]
          unfold DY.Libsignal.TripleRatchet.createChain DY.X25519.agree
            DY.Libsignal.TripleRatchet.kdfRk DY.Libsignal.TripleRatchet.hkdfBlock1
            DY.Libsignal.TripleRatchet.hkdfBlock2
          dsimp only; rw [gamma_hmac]; exact length_hmacWith _ _ _,
       by dsimp only [rpkR_finalSt, bobRatchetedSt]; rw [gamma_serializedIk]; rfl,
       by dsimp only [rpkR_finalSt, bobRatchetedSt]; rw [gamma_serializedIk]; rfl⟩
    have hrel_new : StateRel interp S g (rpkR_finalSt w) rec_new :=
      (stateRel_interpOfParams_iff_rn interp S g _ _).mp hrel_new'
    have hsk_new : Symbolic.Proofs.Keygen.SlotCommon.SkInvKg interp g tr' ks.bob (rpkR_finalSt w) rec_new :=
      fun ch hch kv hkv => by
        obtain ⟨pk, rIdx, srcIdx, skIdx, seed, h1, h2, h3, h4, h5, h6⟩ := hsk_new' ch hch kv hkv
        exact ⟨pk, rIdx, srcIdx, skIdx, seed, h1, h2, h3, (hγ_eq _).symm.trans h4,
          by rw [← hγ_eq]; exact h5, h6⟩
    have hrole_tr' : RoleSnapshotsKg ks tr' := fun p st i hat =>
      (rpkBH_trStateStoredAt_bobStartTr w hat).elim (hi_pre.roles p st i ·.2)
        fun ⟨_, h1, h2⟩ => by subst h1 h2; exact (decide_eq_false hwf.1.symm).symm
    have hfr := bobStartTr_frame_rn w
    have hi_step : StepInvAtKg interp ks S g ((ss₁ ++ pre) ++ [s]) t' (evs ++ [.run ev]) accepted' :=
      { recInv := fun p b hb => by
          rw [htr'_eq]; by_cases hpb : p = ks.bob
          · subst hpb; refine ⟨Or.inr rfl, rec_new, rpkR_finalSt w, tr₀.length, ?_,
              hbob_get, hbob_cur, hrel_new, hsk_new, hks_new, hnd_new'⟩
            rcases hrecB_case with ⟨hrec_eq, _⟩ | ⟨x_old, g_old, rr_arch, hrec_eq, harch_eq, _, hstrip, _⟩
            · rw [hrec_eq] at hb; cases Option.some.inj hb; exact Or.inl hb_new_eq
            · rw [hrec_eq] at hb; cases Option.some.inj hb
              refine Or.inr ⟨⟨rec_new.current, rr_arch.previous⟩, ?_,
                by cases rec_new; congr 1; exact hrel_new.1⟩
              rw [harch_eq]
              have hrb : recordBytes rr_arch =
                  recordBytes { rr_arch with previous := [] } ++
                    rr_arch.previous.flatMap (DY.Libsignal.Rust.msgField 2) := by unfold recordBytes; simp
              rw [hrb, hstrip]; dsimp only [b_new] at hb_new_eq; rw [hb_new_eq]; unfold recordBytes; simp [hrel_new.1]
          · rw [hrec_other p hpb] at hb
            obtain ⟨hp_ab, rec, st, stateIdx, hb0, hget, hcur, hrel, hsk, hks, hnd⟩ :=
              hi_pre.recInv p b hb
            refine ⟨hp_ab, rec, st, stateIdx, hb0, b2Frame_getLocalState hfr hget,
              b2Frame_isCurrentSnapshot hfr hpb hget hcur, hrel, fun c hc k hk => ?_, hks, hnd⟩
            obtain ⟨pk, rIdx, srcIdx, skIdx, seed, h1, h2, h3, h4, h5, h6⟩ := hsk c hc k hk
            exact ⟨pk, rIdx, srcIdx, skIdx, seed, b2Frame_eventLoggedAt hfr h1,
              b2Frame_skippedKeyUsedB hfr h2, b2Frame_receiverKeyUsedB hfr hpb h3, h4, h5, h6⟩
        recCanon := fun p b hb => by
          rw [htr'_eq, hinitIds_eq]; by_cases hpb : p = ks.bob
          · subst hpb
            rcases hrecB_case with ⟨hrec_eq, hcan_new⟩ | ⟨_, _, rr_arch, hrec_eq, harch_eq, hprev_ne, hstrip, hcan_new⟩
            · rw [hrec_eq] at hb; cases Option.some.inj hb
              refine Or.inl ⟨hcan_new, fun st stateIdx hget _ => ?_⟩
              have hat := Symbolic.Swarm.CREF.TR.FreshSigma.at?_eq_some_of_getLocalState_some hget
              exact pendingPreKey_eq_none_of_initiator_false (handshakeSessionValid_reachable hreach_tr')
                hat (by rw [hrole_tr' ks.bob st stateIdx hat]; exact decide_eq_false hwf.1.symm)
            · rw [hrec_eq] at hb; cases Option.some.inj hb
              exact Or.inr (Or.inr ⟨rr_arch, harch_eq, hprev_ne, hstrip ▸ hcan_new⟩)
          · rw [hrec_other p hpb] at hb
            have hpa : p = ks.alice := (hi_pre.recInv p b hb).1.resolve_right hpb; subst hpa
            have hv := handshakeSessionValid_reachable hreach
            rcases hi_pre.recCanon ks.alice b hb with ⟨hsteady, hnone⟩ | ⟨_, hpend⟩ | harch
            · left; refine ⟨hsteady, fun st stateIdx hget hcur => ?_⟩
              have hat := Symbolic.Swarm.CREF.TR.FreshSigma.at?_eq_some_of_getLocalState_some hget
              rcases rpkBH_trStateStoredAt_bobStartTr w hat with ⟨hlt, hat0⟩ | ⟨_, hab, _⟩
              · have hget0 : ((getLocalState ks.alice stateIdx : Traceful TRState).run tr).1 = some st := by
                  rw [getLocalState_tr_fst, hat0]; simp
                have hnoHs : NoNewHsFrom ks.alice tr.length tr' := by
                  have hstep := noNewHs_step (alice := ks.alice) (n₀ := tr.length) (tr := tr)
                    (s := Step.bobStart ks.bob ks.alice kh regA mh pqIdx spqrMsgIdx)
                    ⟨(fun _ _ _ _ h => by cases h),
                     (fun _ _ _ _ _ _ h => by injection h with hba; exact hwf.1 hba.symm)⟩
                    ⟨Nat.le_refl _, fun _ h1 h2 _ _ _ => by omega⟩
                  rwa [step_next_eq_move_next rfl, w.next_eq 0] at hstep
                rw [pendingPreKey_eq_ppkOf hat, sessionHasDecrypted_of_le hfr.1 (Nat.le_of_lt hlt),
                  ppkOf_eq_of_noHs hv hfr.1 hnoHs rfl, ← pendingPreKey_eq_ppkOf hat0]
                exact hnone st stateIdx hget0 (isCurrentSnapshot_of_le hfr.1 hlt hcur)
              · exact (hwf.1 hab).elim
            · right; left
              obtain ⟨sess, sc, remote, items, kpk, st, stateIdx, ekIdx, ctIdx, ek, ct,
                h1, h2, h3, hget, hcur, hinit, hpeer, hek, hct, hppk, rest⟩ := hpend
              exact ⟨rfl, sess, sc, remote, items, kpk, st, stateIdx, ekIdx, ctIdx, ek, ct,
                h1, h2, h3, b2Frame_getLocalState hfr hget, b2Frame_isCurrentSnapshot hfr hwf.1 hget hcur,
                hinit, hpeer, b2Frame_getMessageSentAt hfr hek, b2Frame_getMessageSentAt hfr hct,
                pendingPreKey_mono hv hfr.1 hppk, rest⟩
            · exact Or.inr (Or.inr harch)
        pkTrack := by
          rw [htr'_eq]
          have h_net := fun (t0 : ExecTrace) (e : Symbolic.Swarm.COMPOSED.CompTrace.NetEntry) => pqEvents_append_nonPQ t0 e rfl
          have h_rnd := fun (t0 : ExecTrace) (e : Symbolic.Swarm.COMPOSED.CompTrace.RndEntry) => pqEvents_append_nonPQ t0 e rfl
          have h_st := fun (t0 : ExecTrace) (e : Symbolic.Swarm.COMPOSED.CompTrace.TRStEntry) => pqEvents_append_nonPQ t0 e rfl
          have h_c := fun (t0 : ExecTrace) (e : Symbolic.Swarm.COMPOSED.CompTrace.CEntry) => pqEvents_append_nonPQ t0 e rfl
          have h_tr := fun (t0 : ExecTrace) (e : Symbolic.Swarm.COMPOSED.CompTrace.TREntry) => pqEvents_append_nonPQ t0 e rfl
          have ⟨hbd_lr, hbd_pq, hopk_tr'⟩ :
              bobDoneLrBaseKeysKg tr' = bobDoneLrBaseKeysKg tr ++
                (if w.out.pqpk = DY.PQKem.kemPk (randTerm 16 64) then [w.out.ek] else []) ∧
              bobDonePqPksKg tr' = bobDonePqPksKg tr ++ [w.out.pqpk] ∧
              ∀ p opk, opkUsedB tr' p opk = (opkUsedB tr p opk ||
                match w.out.opk with | some opkPk => decide (ks.bob = p ∧ opkPk = opk) | none => false) := by
            refine ⟨?_, ?_, fun p opk => ?_⟩ <;> (
              dsimp only [tr']; unfold bobStartTr bobStartPreSkipTr; dsimp only
              rw [(logSkippedKeys_run ..).2]
              cases w.out.opk <;> dsimp only <;>
                simp only [h_net, h_rnd, h_st, h_c, h_tr, pqEvents_logSkippedKeysTr,
                  pqEvents_append_pqEv, Bool.or_false, List.append_nil])
          have hpqpk_out : w.out.pqpk = DY.PQKem.kemPk pqskTerm := by
            dsimp only [BobStartOk.out, bobOut]; rw [hpqsk_eq]
          exact
            { lr_baseKeys_iff := fun bk => by
                rw [hacc'_eq, hbd_lr, hpqpk_out]
                rcases hky_cases with ⟨hk1, rfl, _⟩ | ⟨kidx, _, hk_id, rfl, _⟩
                · simp only [hk1, ↓reduceIte, List.mem_append, List.mem_singleton]
                  exact ⟨fun h => h.elim (fun hm =>
                      let ⟨ek, hek, heq⟩ := (hi_pre.pkTrack.lr_baseKeys_iff bk).mp hm; ⟨ek, Or.inl hek, heq⟩)
                      (fun h => ⟨w.ek, Or.inr rfl, h ▸ hγ_ek_ec⟩),
                    fun ⟨ek, hek, heq⟩ => hek.elim
                      (fun h0 => Or.inl ((hi_pre.pkTrack.lr_baseKeys_iff bk).mpr ⟨ek, h0, heq⟩))
                      (fun h => Or.inr (heq.trans (h ▸ hγ_ek_ec.symm)))⟩
                · have hne1 : m.kpkId ≠ 1#32 := by
                    have := hwf.2.2.2.1; rw [hk_id]; intro heq
                    have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat] at this; omega
                  have hne_pk : DY.PQKem.kemPk (randTerm (26 + 10 * kidx) 64) ≠
                      DY.PQKem.kemPk (randTerm 16 64) := fun h => by
                    have := randTerm_inj_ts (kemPk_inj h); omega
                  simp only [hne1, hne_pk, ↓reduceIte, List.append_nil]
                  exact hi_pre.pkTrack.lr_baseKeys_iff bk
              ot_kyber_fresh_of_unused := fun stX hX kidx hkidx hsome => by
                obtain ⟨hsome0, hne_kid⟩ := hkot_pres kidx hkidx
                  ((bob_ot_kyber_present_iff_nonempty hwf hkidx hB').mpr
                    ((bob_ot_kyber_present_iff_nonempty hwf hkidx hX).mp hsome))
                rw [hbd_pq, hpqpk_out, List.mem_append, List.mem_singleton]
                rintro (h0 | h1)
                · exact hi_pre.pkTrack.ot_kyber_fresh_of_unused stB
                    (by simpa [PqBobInvFor, hboF] using hB) kidx hkidx hsome0 h0
                · rcases hky_cases with ⟨_, rfl, _⟩ | ⟨kidx', _, hk_id, rfl, _⟩
                  · have := randTerm_inj_ts (kemPk_inj h1); omega
                  · have := randTerm_inj_ts (kemPk_inj h1)
                    exact hne_kid ((show kidx = kidx' by omega) ▸ hk_id.symm)
              bob_opk_unused_of_present := fun stX hX oidx hoidx hsome => by
                obtain ⟨hsome0, hne_oid⟩ := hot_pres oidx hoidx
                  ((bob_opk_present_iff_nonempty hwf hoidx hB').mpr
                    ((bob_opk_present_iff_nonempty hwf hoidx hX).mp hsome))
                rw [hopk_tr', hi_pre.pkTrack.bob_opk_unused_of_present stB
                  (by simpa [PqBobInvFor, hboF] using hB) oidx hoidx hsome0, Bool.false_or]
                dsimp only [BobStartOk.out, bobOut]
                rcases hopk_cases with ⟨hop_none, _, _⟩ | ⟨oidx', _, hop_some, hopT, _, _⟩
                · rw [hopk_none_fn (hq_opk.trans hop_none)]; rfl
                · rw [hopk_some_fn _ _ (hq_opk.trans hop_some) hopT]
                  simp only [Option.map_some, decide_eq_false_iff_not, not_and]; intro _ heq
                  have := randTerm_inj_ts (dhPk_inj heq)
                  exact hne_oid ((show oidx' = oidx by omega) ▸ hop_some)
              alice_opk_unused := fun opk => by
                rw [hopk_tr', hi_pre.pkTrack.alice_opk_unused opk, Bool.false_or]
                cases w.out.opk <;> simp [hwf.1.symm] }
        bobBaseKey := fun rr hrr stateIdx st hget hcur => by
          rw [htr'_eq] at hget hcur ⊢; rw [(hrrB_bk rr hrr).trans hγ_ek_ec]
          exact bksS_bobStartTr w (fun i st₀ hat => by
            rw [hrole_tr' ks.bob st₀ i hat]; exact decide_eq_false hwf.1.symm)
            stateIdx st hget hcur
        nsBound := by
          rw [htr'_eq, hsent_eq]
          intro p stateIdx st hget
          rcases rpkBH_trStateStoredAt_bobStartTr w
            (Symbolic.Swarm.CREF.TR.FreshSigma.at?_eq_some_of_getLocalState_some hget)
            with ⟨_, hat0⟩ | ⟨_, _, rfl⟩
          · exact hi_pre.nsBound p stateIdx st (by rw [getLocalState_tr_fst, hat0]; simp)
          · exact Nat.zero_le _
        chist := by
          rw [htr'_eq]
          have hav : ∀ st ∈ availableStatesKeygen ks tr', st ∈ availableStatesKeygen ks tr ∨ st = rpkR_finalSt w :=
            mem_availableStatesKeygen_of_cases fun i p st' hat =>
              (rpkBH_trStateStoredAt_bobStartTr w hat).imp (fun h => h.2) (fun h => h.2.2)
          have hrk : w.c'.ratchetKey = w.msg.ratchetKey :=
            Symbolic.Swarm.CREF.CliPure.TR.RecRecvRkOkStart.consumeMessageKey_ratchetKey
              (bobRatchetedChain w.out.keys w.msg.ratchetKey w.out.spkSk) w.c' w.msg.counter w.seed w.hcons
          have hrecv_st : ∀ c ∈ (rpkR_finalSt w).recv, (gamma interp S g c.ratchetKey).length = 32 ∧
              DY.X25519.isLowOrderKey ((gamma interp S g c.ratchetKey).map BitVec.toNat) = false := by
            intro c hc
            dsimp only [rpkR_finalSt, bobRatchetedSt, setRecvChain, bobRatchetedChain, List.map] at hc
            simp only [hrk, beq_self_eq_true, ↓reduceIte, List.mem_singleton] at hc
            subst hc; rw [hrk]; exact ⟨hγ_eq _ ▸ hPkLen, by rw [← hγ_eq, hPk_eq]; exact hrk_low⟩
          refine ⟨fun st hst c hc => (hav st hst).elim (hi_pre.chist.1 st · c hc) (fun h => by subst h; exact (hrecv_st c hc).1),
            fun st hst c hc => (hav st hst).elim (hi_pre.chist.2.1 st · c hc) (fun h => by subst h; exact (hrecv_st c hc).2), ?_,
            fun st hst => (hav st hst).elim (hi_pre.chist.2.2.2 st) fun h => by
              subst h; dsimp only [rpkR_finalSt, bobRatchetedSt, setRecvChain, bobRatchetedChain, List.map]; simp⟩
          intro s' pk' n' seed' rIdx' src' i' p₀ st₀ c₀ hlog hst₀ hrc c_m hc_m
          let c_ch := bobRatchetedChain w.out.keys w.msg.ratchetKey w.out.spkSk
          let st_r := bobRatchetedSt ks.alice w.out.ikB w.out.ikA w.out.keys w.out.spkSk w.msg.ratchetKey
            (randTerm tr.length 32)
          let tr_hs := bobStartPreSkipTr tr ks.bob ks.alice w.out w.msg w.key
          let skipped := w.msg.counter.toNat - c_ch.index.toNat
          let childIdx := tr_hs.length + skipped + 2
          let tr1 := logSkippedKeysTr (st_r.sessionInfo ks.bob) w.msg.ratchetKey c_ch.rIdx childIdx
            c_ch.chainKey c_ch.index skipped tr_hs
          have hlog_tr1 : (tr1.at? i' : Option (DY.ProtocolEvent.ExecEntryT TREvent)) =
              some ⟨.SkippedKeyStored s' pk' n' seed' rIdx' src'⟩ := by
            have hlog' := (DY.Trace.EventLoggedAt_eq_1 ..).mp hlog
            dsimp only [tr'] at hlog'; unfold bobStartTr at hlog'; dsimp only at hlog'
            rw [(logSkippedKeys_run ..).2, at?_append_non_entry _ _ rfl] at hlog'
            exact (DY.Trace.EventLoggedAt_eq_1 ..).mp
              (eventLoggedAt_append_ne_tr (by rintro ⟨⟩)
                (eventLoggedAt_append_ne_tr (by rintro ⟨⟩) ((DY.Trace.EventLoggedAt_eq_1 ..).mpr hlog')))
          rcases Nat.lt_or_ge i' tr_hs.length with hi_lt | hi_ge
          · have hlog0 := rpkBH_eventLoggedAt_skippedKeyStored_preSkip
              tr ks.bob ks.alice w.out w.msg w.key s' pk' n' seed' rIdx' src' i'
              ((DY.Trace.EventLoggedAt_eq_1 ..).mpr (by rwa [at?_trEntry_logSkippedKeysTr_lt _ _ _ _ _ _ _ _ hi_lt] at hlog_tr1))
            have hsrc_lt : src' < tr.length := skippedKeySrcLt_runTraceN ks _ s' pk' n' seed' rIdx' src' i' hlog0
            rcases rpkBH_trStateStoredAt_bobStartTr w hst₀ with ⟨_, hst_tr⟩ | ⟨hsrc_eq, _, _⟩
            · exact hi_pre.chist.2.2.1 s' pk' n' seed' rIdx' src' i' p₀ st₀ c₀ hlog0 hst_tr hrc c_m hc_m
            · have := bksS_length_preSkip tr ks.bob ks.alice w.out w.msg w.key; omega
          · have hi_lt1 := lt_length_of_at?_some hlog_tr1
            have htr1_len : tr1.length = tr_hs.length + skipped := logSkippedKeysTr_length ..
            have hat_add := at?_trEntry_logSkippedKeysTr_add (st_r.sessionInfo ks.bob) w.msg.ratchetKey
              c_ch.rIdx childIdx c_ch.chainKey c_ch.index skipped tr_hs (by omega : i' - tr_hs.length < skipped)
            rw [show i' = tr_hs.length + (i' - tr_hs.length) by omega, hat_add] at hlog_tr1
            injection hlog_tr1 with hE; injection hE with hE'
            injection hE' with _ hpk_eq _ _ _ hsrc_eq; subst hpk_eq hsrc_eq
            rcases rpkBH_trStateStoredAt_bobStartTr w hst₀ with ⟨hsrc_lt, _⟩ | ⟨_, _, rfl⟩
            · have := bksS_length_preSkip tr ks.bob ks.alice w.out w.msg w.key
              dsimp only [childIdx, tr_hs] at hsrc_lt; omega
            · have hfind : findRecvChain (rpkR_finalSt w).recv w.msg.ratchetKey = some w.c' := by
                dsimp only [rpkR_finalSt, bobRatchetedSt, setRecvChain, findRecvChain, List.map,
                  bobRatchetedChain]; simp [hrk]
              rw [Symbolic.Swarm.CREF.CliPure.TR.recvChainFor_eq_some_false_of_findRecvChain_some hfind]
                at hrc; nomatch hrc
        roles := by rw [htr'_eq]; exact hrole_tr' }
    rw [show ss = ((ss₁ ++ pre) ++ [s]) ++ tail by simpa [List.append_assoc, hs_eq] using hss_eq]
    exact stepInvAtKg_of_appendsOnlyEnv (by
      unfold runTraceN; rw [runSteps_append ((ss₁ ++ pre) ++ [s]) tail]
      exact appendsOnlyEnv_of_all_invisible tail _ htail) rfl hi_step
  | _ => rw [hs_eq] at hfits; exact False.elim hfits

end Slot5Helpers

/-- Unpacks an accepting `pqRecvPrekeyModelFor` call on a session-cleared `PqParty`, transporting
`markKyberUsed` back to the original party state `st` and exposing `g'.party = st.party`. -/
theorem pqRecvPrekeyModelFor_none_ok_inv {X : UnreachedPqxdhPrimitives} {aA aB : Address}
    {st st_out : PqParty} {m : PreKeyMessageFields} {rc : BitVec 256} {pt : HwBytes}
    (hmod : pqRecvPrekeyModelFor X realPEParams aA aB { st with session := none } m rc =
      some (some (st_out, pt))) :
    ∃ (inner : SignalMessage) (k : ResponderPreKeySecrets) (x' : RecordExtras)
      (g' : GhostState HwBytes) (st1 : PqParty),
      SignalMessage.tryFrom protoSignalCodec m.inner = .ok inner ∧
      st.trusts ⟨⟨m.idPub⟩⟩ = true ∧ preKeysNamedBy st m = some k ∧
      recvPrekeyStateFor X realPEParams aA aB st.party st.me k m rc = some (some (x', g', pt)) ∧
      g'.party = st.party ∧ markKyberUsed st m = some st1 ∧
      st_out = { removeOpk st1 m with peerId := some ⟨⟨m.idPub⟩⟩, session := some (x', g') } := by
  unfold pqRecvPrekeyModelFor at hmod; dsimp only at hmod
  rcases htf : SignalMessage.tryFrom protoSignalCodec m.inner with _ | inner <;> simp only [htf] at hmod; · cases hmod
  change (if !st.trusts ⟨⟨m.idPub⟩⟩ then some none else _) = _ at hmod
  cases htr : st.trusts ⟨⟨m.idPub⟩⟩ <;> simp only [htr, Bool.not_true, Bool.not_false, ↓reduceIte] at hmod; · cases hmod
  change (match preKeysNamedBy st m with | none => some none | some k => _) = _ at hmod
  rcases hk : preKeysNamedBy st m with _ | k <;> simp only [hk] at hmod; · cases hmod
  rcases hdec : recvPrekeyStateFor X realPEParams aA aB st.party st.me k m rc with
    _ | _ | ⟨x', g', pt'⟩ <;> simp only [hdec] at hmod <;> try (cases hmod; done)
  rcases hmk0 : markKyberUsed { st with session := none } m with _ | st1_none <;> simp only [hmk0] at hmod; · cases hmod
  rcases Prod.mk.inj (Option.some.inj (Option.some.inj hmod)) with ⟨hst_out, rfl⟩
  have hg'_party : g'.party = st.party := by
    have hrp := hdec; unfold recvPrekeyStateFor at hrp; rw [htf] at hrp; dsimp only at hrp
    split_ifs at hrp; · cases hrp
    rcases hak : SignalPqxdh.Model.acceptKeys _ _ with _ | dk <;> rw [hak] at hrp; · cases hrp
    dsimp only at hrp; split at hrp <;> [skip; cases hrp; cases hrp]
    simp only [Option.some.injEq, Prod.mk.injEq] at hrp; rw [← hrp.2.1]
  have ⟨st1, hmk, hst1⟩ : ∃ st1, markKyberUsed st m = some st1 ∧ st1_none = { st1 with session := none } := by
    unfold markKyberUsed at hmk0 ⊢; dsimp only at hmk0 ⊢
    rcases hlk : List.lookup m.kpkId st.kyberOneTime with _ | _ | _ <;> simp only [hlk] at hmk0 ⊢
    case some.some => exact ⟨_, rfl, (Option.some.inj hmk0).symm⟩
    all_goals
      rcases hlr : List.lookup m.kpkId st.kyberLastResort with _ | ⟨_, seen⟩ <;> simp only [hlr] at hmk0 ⊢; · cases hmk0
      split_ifs at hmk0 ⊢; exact ⟨_, rfl, (Option.some.inj hmk0).symm⟩
  exact ⟨inner, k, x', g', st1, rfl, rfl, rfl, hdec, hg'_party, hmk,
    by rw [← hst_out, hst1]; unfold removeOpk; cases m.opkId <;> rfl⟩

/-- Slot 5 (`CliKeygenSlotContracts.recvPrekeyNoMatch`): preserves `StepInvKg` across every
non-whisper Bob `recv` call whose pre-key message does not match Bob's existing session (all 4
non-whisper reject arms, fresh `stB.session = none` pre-key accept/reject, and archived no-match
`stB.session = some (x, g)` pre-key accept/reject), or exhibits `NextEventCollidesKeygen`. -/
theorem recv_prekey_no_step_explained {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation}
    (hcontracts : ExternContractsHoldKeygen interp) (hmatch : RealPrimsMatchKg interp)
    (hpost : PostBootCliCorrectFor Rel)
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {kb : KeygenBoot Rel ks}
    {t : CliTurnKg} {evs : List CliEventKg} {accepted : List HwBytes}
    {c : CliCallKg} {peer : Address} {i : Inputs} {code : Nat} {out : HwBytes}
    {files : DirectorySnapshot}
    (hinv : StepInvKg interp ks kb t evs accepted)
    (hvc : ValidCallKeygen ks kb.rawDirB t c) (hbob : c.party = ks.bob) (hcmd : c.cmd = .recv peer)
    (hnw : c.stdin.head? ≠ some wireWhisperTag)
    (hnomatch : ∀ (stB : PqParty) (x : RecordExtras) (g_s : GhostState HwBytes)
      (body : HwBytes) (q : PreKeyFields),
      PartyInvFor interp realPEParams ks accepted ks.bob stB (t.dirs ks.bob) →
      stB.session = some (x, g_s) → c.stdin = wirePrekeyTag :: body →
      parsePreKey body = some q → ¬ PqFieldsMatch x g_s q)
    (hin : InputsForKg c (t.dirs c.party) i) (hrun : Rel i (some (.exited code out files))) :
    (∃ accepted', StepInvKg interp ks kb (t.after ks c code out files)
      (evs ++ [.run (runEventOfKg c (some (code, out)))]) accepted') ∨
    ∃ g ss vis, ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g ss vis evs ∧
      NextEventCollidesKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g ss vis evs
        (runEventOfKg c (some (code, out))) := by
  have hbo := hvc.2.2.2.1
  have hboF : t.bobOff = false := by cases h : t.bobOff with | false => rfl | true => exact absurd hbob (hbo h)
  obtain ⟨stB, hB_c, hmy_eq, hpr_eq, hpeer_valid, hwfB, ⟨_, seen₀, hklr₀⟩, hdeq_c⟩ :=
    caller_ctx_of_pqDirInvFor hwf hinv.dirInv hvc.2.2.1 hbo (Or.inr hbob)
  have hB : PartyInvFor interp realPEParams ks accepted ks.bob stB (t.dirs ks.bob) := hbob ▸ hB_c
  have hpartyB : stB.party = .B := by rw [hB.party_eq, partyTagOf_bob hwf.1]
  have hbnd : FilesBoundedKg (t.dirs ks.bob) := hbob ▸ hvc.2.2.1
  have hcoins : c.coins.length = 32 := by have h1 := hvc.1; rw [hcmd] at h1; exact h1
  have hvc_recv := hvc.2.2.2.2; rw [hcmd] at hvc_recv
  have hbundle : c.bundle = [] := hvc_recv.2.2.1
  have hinB : InputsForKg c (t.dirs ks.bob) i := hbob ▸ hin
  let rc : BitVec 256 := bytesToKey32 c.coins
  have hrc_eq : keyToBytes32 rc = c.coins := keyToBytes32_bytesToKey32 hcoins
  have haddr_bob : addrOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob =
      addrOfParty ks.aliceAddr ks.bobAddr .B := by simpa [hpartyB, hbob] using hmy_eq.symm
  have hpeer_bob : peerOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob =
      addrOfParty ks.aliceAddr ks.bobAddr Party.B.other := by simpa [hpartyB, hbob] using hpr_eq.symm
  have hdeq_B : DirReadEquiv (t.dirs ks.bob) (filesOf (encodeDirForAddrs realPEParams
      (addrOfParty ks.aliceAddr ks.bobAddr stB.party)
      (addrOfParty ks.aliceAddr ks.bobAddr stB.party.other) stB)) := hbob ▸ hdeq_c
  obtain ⟨hin_valid, hargv, hstdin_i, hfs⟩ :=
    isFsTwin_pqInputsFor_noExtra realPEParams ks.aliceAddr ks.bobAddr (st := stB)
      (cmd := .recv (addrOfParty ks.aliceAddr ks.bobAddr stB.party.other))
      (coins := keyToBytes32 rc) (stdin := c.stdin) hpeer_valid hklr₀ hdeq_B hinB
      (by rw [hcmd, hvc_recv.2.1, hpr_eq]) (fun _ _ h => by cases h) hbundle rfl hrc_eq.symm
  have hsb := hvc.2.1; unfold StdinBoundedKg at hsb; rw [hcmd] at hsb
  have hstdin_lt : c.stdin.length < 2 ^ 32 := hsb.2.1 hnw
  let Goal : Prop :=
    (∃ accepted', StepInvKg interp ks kb (t.after ks c code out files)
      (evs ++ [.run (runEventOfKg c (some (code, out)))]) accepted') ∨
    ∃ g ss vis, ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g ss vis evs ∧
      NextEventCollidesKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g ss vis evs
        (runEventOfKg c (some (code, out)))
  have hreject_done : ∀ {c₁ : Nat}, c₁ ≠ 0 →
      OutcomeDirReadEquiv
        (filesOf (pqRecvInputsFor realPEParams ks.aliceAddr ks.bobAddr stB c.stdin rc).files)
        (filesOf i.files)
        (.exited c₁ [] (filesOf (pqRecvInputsFor realPEParams ks.aliceAddr ks.bobAddr stB c.stdin rc).files))
        (.exited code out files) → Goal := fun hc₁ hodeq => by
    obtain ⟨hcode_eq, hdeq_out, hpub_out⟩ := scrubDir_after_reject_noExtra realPEParams ks.aliceAddr ks.bobAddr
      (st := stB) (cmd := .recv (addrOfParty ks.aliceAddr ks.bobAddr stB.party.other))
      (coins := keyToBytes32 rc) (stdin := c.stdin) hpeer_valid hklr₀ hdeq_B hinB hbundle hodeq
    exact Or.inl ⟨accepted, stepInvKg_rejected_run hwf (hcode_eq ▸ hc₁) (Or.inr hbob) hbo
      (hbob.symm ▸ hdeq_out) (hbob.symm ▸ hpub_out) hinv⟩
  by_cases hnpk : c.stdin.head? ≠ some wirePrekey
  · have hodeq := hpost.recvOther ks.aliceAddr ks.bobAddr hwf.2.1 stB c.stdin rc i code out files
      hwfB hstdin_lt hnw hnpk hin_valid hargv hstdin_i hfs hrun
    split_ifs at hodeq <;> exact hreject_done (by omega) hodeq
  · push Not at hnpk
    cases hst_cons : c.stdin with
    | nil => rw [hst_cons] at hnpk; cases hnpk
    | cons hd body =>
      rw [hst_cons] at hnpk; have hhd : hd = wirePrekeyTag := Option.some.inj hnpk; subst hhd
      have hbody_lt : body.length < 2 ^ 32 := by rw [hst_cons] at hstdin_lt; simp at hstdin_lt; omega
      have harg := hst_cons ▸ hargv; have hst_i := hst_cons ▸ hstdin_i; have hfs' := hst_cons ▸ hfs
      have hrej_b := fun {c₁} (hc₁ : c₁ ≠ 0) h => hreject_done hc₁ (hst_cons.symm ▸ h)
      by_cases hcap : (wirePrekeyTag :: body).length > stdinCapBytes
      · exact hrej_b (by omega) (hpost.recvOverStdinCap ks.aliceAddr ks.bobAddr hwf.2.1 stB body rc i
          code out files hwfB (hst_cons ▸ hstdin_lt) hcap hin_valid harg hst_i hfs' hrun)
      · have hcap_le : (wirePrekey :: body).length ≤ stdinCapBytes := Nat.not_lt.mp hcap
        cases hparse : parsePreKey body with
        | none =>
          exact hrej_b (by omega) (hpost.recvPrekeyReject ks.aliceAddr ks.bobAddr hwf.2.1 stB body rc i
            code out files hwfB hbody_lt hcap_le hparse hin_valid harg hst_i hfs' hrun)
        | some q =>
          cases hpm : preKeyOfBody? body with
          | none =>
            exact hrej_b (by omega) (hpost.recvPrekeyUntyped ks.aliceAddr ks.bobAddr hwf.2.1 stB body q rc i
              code out files hwfB hbody_lt hcap_le hparse hpm
              (fun x g hs => hnomatch stB x g body q hB hs hst_cons hparse) hin_valid harg hst_i hfs' hrun)
          | some m =>
            let X := Symbolic.Swarm.CREF.Cli.Xof interp realPEParams
            obtain ⟨q', hq', hv4, hminner, hq_opk, hq_spk, hq_kpk, hq_kct, hq_bk, hq_ik, hq_try⟩ :=
              preKeyOfBody?_some_inv hpm
            cases Option.some.inj (hparse.symm.trans hq')
            have hparse_wire : parsePreKeyWire c.stdin = some q := by
              rw [hst_cons]; unfold parsePreKeyWire; simpa using hparse
            have hmlt : m.inner.length + 2048 < 2 ^ 32 := hminner ▸ hsb.2.2.1 q hparse_wire
            have hrb_of : ∀ (x : RecordExtras) (g : GhostState HwBytes),
                (encodeRecordUnderExtras (fun _ => x) g).length < 2 ^ 31 →
                encodeRecordUnderExtras (fun _ => x) g =
                  recordBytes (sessionToRecordRecPending (pqSession x g)) := fun x g hlt => by
              have henc := encodeRecordX_eq_encodeRecord_pqSession x g
              exact henc.trans (recordBytes_sessionToRecordRecPending_of_encodeRecord_lt _ (by rw [← henc]; omega)).symm
            have hmod_cases : ∀ (o₁ : Outcome),
                OutcomeMatchesModelExceptPathFor realPEParams ks.aliceAddr ks.bobAddr
                  (pqRecvInputsFor realPEParams ks.aliceAddr ks.bobAddr stB (wirePrekey :: body) rc)
                  (sessionFile (addrOfParty ks.aliceAddr ks.bobAddr stB.party.other))
                  (pqRecvPrekeyModelFor X realPEParams ks.aliceAddr ks.bobAddr
                    { stB with session := none } m rc) o₁ →
                OutcomeDirReadEquiv (filesOf (pqRecvInputsFor realPEParams ks.aliceAddr ks.bobAddr
                    stB (wirePrekey :: body) rc).files) (filesOf i.files) o₁ (.exited code out files) →
                ((stB.session = none ∧ o₁ = pqxdhExpectedOutcomeFor realPEParams ks.aliceAddr
                    ks.bobAddr (pqRecvInputsFor realPEParams ks.aliceAddr ks.bobAddr stB
                      (wirePrekey :: body) rc)
                    (pqRecvPrekeyModelFor X realPEParams ks.aliceAddr ks.bobAddr
                      { stB with session := none } m rc)) ∨
                  (∃ x_old g_old, stB.session = some (x_old, g_old) ∧ ¬ PqSessionMatches x_old g_old m ∧
                    PreKeyNoMatchKg ks t c ∧ (encodeRecordUnderExtras (fun _ => x_old) g_old).length < 2 ^ 31 ∧
                    NoMatchSessionFilePureFor X realPEParams ks.aliceAddr ks.bobAddr stB
                      x_old g_old m rc o₁)) → Goal := by
              intro o₁ hagree hodeq hsess_case
              cases hmod : pqRecvPrekeyModelFor X realPEParams ks.aliceAddr ks.bobAddr
                  { stB with session := none } m rc with
              | none =>
                unfold OutcomeMatchesModelExceptPathFor at hagree; rw [hmod] at hagree
                rw [hagree] at hodeq; cases hodeq
              | some opt => cases opt with
                | none =>
                  unfold OutcomeMatchesModelExceptPathFor at hagree; rw [hmod] at hagree
                  rw [hagree] at hodeq; exact hrej_b (by omega) hodeq
                | some res =>
                  rcases res with ⟨st_out, pt⟩
                  obtain ⟨inner, k, x', g', st1, htf, htrust, hk, hdec, hg'_party', hmk, hst_out_canonical⟩ :=
                    pqRecvPrekeyModelFor_none_ok_inv hmod
                  obtain ⟨hspk_id, _, hspk_priv, hky_raw, hop_raw⟩ :=
                    preKeysNamedBy_of_bobKeyStore (bobKeyStoreInvN_of_partyInvFor_rn hwf hB) hk
                  have hnB_lt : ks.nB ≤ 100 := hwf.2.2.2.1
                  obtain ⟨opkSec?, hopk_cases⟩ : ∃ opkSec?, OpkMatchKg ks m k opkSec? := by
                    rcases hop_raw with ⟨h1, h2⟩ | ⟨oidx, hoidx, h1, _, h2⟩
                    · exact ⟨none, Or.inl ⟨h1, h2, rfl⟩⟩
                    · have htn : (BitVec.ofNat 32 (oidx + 1)).toNat = oidx + 1 := by rw [BitVec.toNat_ofNat]; omega
                      exact ⟨some _, Or.inr ⟨oidx, hoidx, h1,
                        by unfold bobOpkTerm?; simp [htn, show 1 ≤ oidx + 1 by omega, show oidx + 1 ≤ ks.nB by omega],
                        h2, rfl⟩⟩
                  obtain ⟨kseed, pqskTerm, hpqT, hseed_eq, hksec, hky_cases⟩ :
                      ∃ kseed pqskTerm, bobPqskTerm? ks m.kpkId = some pqskTerm ∧
                        keygenKyberSeed? ks.coinsB ks.nB m.kpkId = some kseed ∧
                        k.kpkSec = toByteVec 3168 (kyber1024KeyPair kseed).2 ∧
                        KyberMatchKg ks m pqskTerm kseed := by
                    have hsec_eq : ∀ ik sd nc, (expectedKyberKey ik sd nc).sec =
                        toByteVec 3168 (kyber1024KeyPair sd).2 := fun _ sd _ => by
                      unfold expectedKyberKey; cases kyber1024KeyPair sd; rfl
                    rcases hky_raw with ⟨hk1, _, _, hksec⟩ | ⟨kidx, hkidx, hk_id, _, _, _, hksec⟩
                    · exact ⟨_, randTerm 16 64, by simp [bobPqskTerm?, hk1], by simp [keygenKyberSeed?, hk1],
                        hksec.trans (hsec_eq ..), Or.inl ⟨hk1, rfl, rfl⟩⟩
                    · have htn : (BitVec.ofNat 32 (kidx + 2)).toNat = kidx + 2 := by rw [BitVec.toNat_ofNat]; omega
                      have hne1 : BitVec.ofNat 32 (kidx + 2) ≠ 1#32 := fun heq => by
                        have := congrArg BitVec.toNat heq; rw [htn] at this; simp at this
                      exact ⟨_, randTerm (26 + 10 * kidx) 64,
                        by unfold bobPqskTerm?; rw [hk_id]; simp [hne1, htn, show 2 ≤ kidx + 2 by omega, show kidx + 2 ≤ ks.nB + 1 by omega],
                        by unfold keygenKyberSeed?; rw [hk_id]; simp [hne1, htn, show 2 ≤ kidx + 2 by omega, show kidx + 2 ≤ ks.nB + 1 by omega],
                        hksec.trans (hsec_eq ..), Or.inr ⟨kidx, hkidx, hk_id, rfl, rfl⟩⟩
                  have hmeB : stB.me = ⟨toByteVec 32 (keygenIkSec ks.coinsB), keygenRegId ks.coinsB⟩ := by
                    simpa [coinsOfParty_bob hwf.1] using hB.me_eq
                  have hid_pub : m.idPub.toList = pubBytes interp (keygenIkSec ks.coinsA) := by
                    unfold CryptoVerification.SignalSession.PqParty.trusts at htrust
                    rw [hB.peerId_eq] at htrust
                    have hid_eq := of_decide_eq_true htrust; rw [peerIkSecOf_bob hwf.1] at hid_eq
                    have hbytes := congrArg (fun id : IdentityKey => id.publicKey.bytes) hid_eq.symm
                    dsimp only at hbytes; rw [hbytes]
                    exact toByteVec_toList_of_len (pubBytes_length_of_modelAgree
                      (P := realPEParams) hmatch (keygenIkSec_length hwf.2.2.2.2.1))
                  obtain ⟨dk, st_dec, hspk_k, hkpk_k, hacc_k, hdec_rec, hlen_bnew, hrpq,
                      hTie, hooo_new, hrr_new, hcan_new, hrk_len, hrk_low⟩ :=
                    bob_accept_record_bundle_for_rn hcontracts hmatch hwf hwfB hpartyB hmeB
                      htf hid_pub hspk_priv hksec hopk_cases hcoins (hpartyB ▸ hdec)
                  have hq_inner_eq : q.inner = inner := by rw [htf] at hq_try; exact (Except.ok.inj hq_try).symm
                  let accepted' : List HwBytes :=
                    if m.kpkId = 1#32 then accepted ++ [djbKey m.baseKey] else accepted
                  obtain ⟨hparty_st', ⟨seen', hklr_st'⟩, _, hpaths_st', hkot_pres, hot_pres, hB_mk⟩ :=
                    markKyberUsed_removeOpk_partyInvFor hwf hB hspk_id htrust hmk hrpq hg'_party'
                  have hdir_pair_of : ∀ {d₀ : DirectorySnapshot},
                      DirReadEquiv d₀ (filesOf (encodeDirForAddrs realPEParams
                        (addrOfParty ks.aliceAddr ks.bobAddr st_out.party)
                        (addrOfParty ks.aliceAddr ks.bobAddr st_out.party.other) st_out)) →
                      DirReadEquiv d₀ (filesOf (encodeDirForAddrs realPEParams
                        (addrOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob)
                        (peerOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob) st_out)) := fun hde => by
                    simpa only [hst_out_canonical, hparty_st', hpartyB, haddr_bob, hpeer_bob] using hde
                  have hbranch_out : code = 0 ∧ out = pt ∧
                      PqBobInvFor interp realPEParams ks accepted'
                        (t.after ks c 0 out files).bobOff st_out
                        ((t.after ks c 0 out files).dirs ks.bob) ∧
                      SpqrOooBounded (pqStateOf (((t.after ks c 0 out files).records
                        ks ks.bob).getD [])) ∧
                      (∃ bB, (t.after ks c 0 out files).records ks ks.bob = some bB) ∧
                      BobRecPostKg ks (t.after ks c 0 out files) x' g' ∧
                      (∀ rr : RecordRec,
                        (t.after ks c 0 out files).records ks ks.bob = some (recordBytes rr) →
                        rr.current.aliceBaseKey = djbKey m.baseKey ∧
                        rr.current.pendingKyberPreKey = none) := by
                    rcases hsess_case with ⟨hsess_none, ho₁_eq⟩ |
                        ⟨x_old, g_old, hsess_some, _, hnm_kg, hlen_old, hnm_file⟩
                    · rw [ho₁_eq, hmod] at hodeq
                      obtain ⟨hcode0, hout_pt, hdeq_acc, hpub_acc⟩ :=
                        scrubDir_after_ok_noExtra realPEParams ks.aliceAddr ks.bobAddr (st := stB)
                          (st' := st_out) (cmd := .recv (addrOfParty ks.aliceAddr ks.bobAddr stB.party.other))
                          (coins := keyToBytes32 rc) (stdin := wirePrekey :: body)
                          (expOut := pt) hpeer_valid (hst_out_canonical ▸ hparty_st')
                          (hst_out_canonical ▸ hklr_st') (hst_out_canonical ▸ hpaths_st') hinB hbundle hodeq
                      have hB_acc : PartyInvFor interp realPEParams ks accepted' ks.bob
                          st_out (scrubDir files) :=
                        hst_out_canonical ▸ hB_mk (scrubDir files) (hst_out_canonical ▸ hdir_pair_of hdeq_acc) hpub_acc
                      have hnot_nm := not_preKeyNoMatchKg_of_records_none (c := c) (by
                        have h1 := dir_sessionPathOfPair_of_partyInvFor hwf hB
                        rw [hsess_none] at h1; unfold CliTurnKg.records; rw [h1]; rfl)
                      have hrec_new_eq : (t.after ks c 0 out files).records ks ks.bob =
                          some (encodeRecordUnderExtras (fun _ => x') g') := by
                        have h1 := dir_sessionPathOfPair_of_partyInvFor hwf hB_acc
                        rw [show st_out.session = some (x', g') by rw [hst_out_canonical]] at h1
                        unfold CliTurnKg.records
                        simp only [CliTurnKg.after, hbob, ↓reduceIte, h1, Option.map_some, encodeRecordX_ne_nil x' g']
                      exact ⟨hcode0, hout_pt, by
                          unfold PqBobInvFor
                          rw [show (t.after ks c 0 out files).bobOff = false by simp [CliTurnKg.after, hboF, hnot_nm]]
                          simpa [CliTurnKg.after, hbob] using hB_acc,
                        by rw [hrec_new_eq]; exact hooo_new, ⟨_, hrec_new_eq⟩,
                        Or.inl ⟨hrec_new_eq, hcan_new⟩,
                        fun rr hrr => by rw [hrec_new_eq] at hrr; exact hrr_new rr (Option.some.inj hrr)⟩
                    · let sessPath := sessionFile (addrOfParty ks.aliceAddr ks.bobAddr stB.party.other)
                      have hagree' : Outcome.AgreeExcept sessPath o₁
                          (.exited 0 pt (filesOf ((pqRecvInputsFor realPEParams ks.aliceAddr ks.bobAddr
                            stB (wirePrekey :: body) rc).files ++
                            encodeDirFor realPEParams ks.aliceAddr ks.bobAddr st_out))) := by
                        unfold OutcomeMatchesModelExceptPathFor at hagree; rw [hmod] at hagree
                        simpa [pqxdhExpectedOutcomeFor, Option.map, observe, sessPath] using hagree
                      obtain ⟨hcode0, hout_pt, d₀, hsame_d₀, hdeq_d₀, hpub_d₀⟩ :=
                        scrubDir_after_nomatch_ok realPEParams ks.aliceAddr ks.bobAddr hpeer_valid
                          (hst_out_canonical ▸ hparty_st') (hst_out_canonical ▸ hklr_st')
                          (hst_out_canonical ▸ hpaths_st') hinB hbundle hagree' hodeq
                      have hscrub_sess : scrubDir files sessPath =
                          some (noMatchRecordBytes x_old g_old x' g') := by
                        rcases ho₁ : o₁ with ⟨c₁, o₁_out, fs₁⟩ | _; swap; · rw [ho₁] at hagree'; cases hagree'
                        rw [ho₁] at hodeq
                        have hnorm := normalizePath_sessionFile_of_valid hpeer_valid
                        have hsh : (Arm64.normalizePath sessPath).head? = some "sessions" := by
                          change (Arm64.normalizePath (sessionFile _)).head? = _; rw [hnorm]; rfl
                        have hsc : samePath sessPath coinsFile = false := by
                          unfold samePath; change (Arm64.normalizePath (sessionFile _) == _) = _
                          rw [hnorm, show Arm64.normalizePath coinsFile = ["coins"] by decide]; rfl
                        unfold scrubDir; simp only [hsc, hsh, show (some "sessions" == some bundleDir) = false by decide,
                          Bool.or_false, Bool.false_eq_true, ↓reduceIte]
                        rw [← hodeq.2.2.1.1 sessPath (isPublicPath_false_of_head_ne hsh (by decide))
                              (not_isBaseKeysPath_of_head_ne hsh (by decide)),
                            hnm_file st_out pt x' g' hmod (by rw [hst_out_canonical]) c₁ o₁_out fs₁ ho₁]; rfl
                      have hB_d₀ : PartyInvFor interp realPEParams ks accepted' ks.bob st_out d₀ :=
                        hst_out_canonical ▸ hB_mk d₀ (hst_out_canonical ▸ hdir_pair_of hdeq_d₀) hpub_d₀
                      have hsp_eq : sessPath = sessionPathOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob := by
                        unfold sessPath sessionPathOfPair peerOfPair; rw [hpartyB]
                        simp [hwf.1.symm, addrOfParty, Party.other]
                      have hrec_arch_eq : (t.after ks c 0 out files).records ks ks.bob =
                          some (noMatchRecordBytes x_old g_old x' g') := by
                        unfold CliTurnKg.records
                        simp only [CliTurnKg.after, hbob, ↓reduceIte, ← hsp_eq, hscrub_sess,
                          noMatchRecordBytes_ne_nil x_old g_old x' g']
                      have hrb' := hrb_of x' g' hlen_bnew
                      let rr_arch : RecordRec :=
                        { sessionToRecordRecPending (pqSession x' g') with
                          previous := [CryptoVerification.E2E.encStateUnderExtras x_old
                            { g_old.session with pendingPreKey := false }] }
                      have harch_eq : noMatchRecordBytes x_old g_old x' g' = recordBytes rr_arch :=
                        noMatchRecordBytes_eq_recordBytes hlen_old (by omega)
                      exact ⟨hcode0, hout_pt, by
                          unfold PqBobInvFor
                          rw [show (t.after ks c 0 out files).bobOff = true by simp [CliTurnKg.after, hnm_kg]]
                          simp only [↓reduceIte, CliTurnKg.after, hbob]
                          exact ⟨d₀, hB_d₀, fun q hq => hsame_d₀ q (by change samePath q sessPath = false; rwa [hsp_eq])⟩,
                        by rw [hrec_arch_eq, Option.getD_some, harch_eq, pqStateOf_recordBytes]
                           rwa [hrb', pqStateOf_recordBytes] at hooo_new,
                        ⟨_, hrec_arch_eq⟩,
                        Or.inr ⟨x_old, g_old, rr_arch, hrec_arch_eq, harch_eq, by simp [rr_arch], hrb'.symm, hcan_new⟩,
                        fun rr hrr => by
                          rw [hrec_arch_eq] at hrr
                          exact aliceBaseKey_and_kyberNone_of_rb_kg ((Option.some.inj hrr).symm.trans harch_eq)
                            (hrr_new _ hrb').1 (hrr_new _ hrb').2⟩
                  obtain ⟨hcode0, hout_pt, hB', hoooB, ⟨_, hrecB_some⟩, hrecB_case, hrrB⟩ :=
                    hbranch_out; subst hcode0
                  have hrecvContract : BobPrekeyRecvContract stB c 0 out :=
                    { exit_zero_model := fun _ =>
                        ⟨body, q, m, k, dk, st1,
                         (pqxdhSessionParamsFor realPEParams ks.aliceAddr ks.bobAddr).expectedAddrs .B,
                         st_dec, X, hst_cons, hparse, hv4, hminner, hq_opk, hq_spk, hq_kpk, hq_kct,
                         hq_bk, hq_ik, hq_inner_eq.symm ▸ htf, htrust, hk, hspk_k, hkpk_k, hacc_k,
                         by rw [hq_inner_eq, hout_pt]; exact hdec_rec, hmk⟩ }
                  obtain ⟨g_w, ss_w, vis_w, hE_w, hnrc_w⟩ := hinv.witness
                  have hnotActive : ∀ p, parsePreKeyWire c.stdin = some p →
                      ¬ ActiveBobBaseKeyMatchesKg (activeBobBaseKeyKg ks evs) p := fun p hp hact => by
                    rw [hst_cons] at hp; unfold parsePreKeyWire at hp; simp only [↓reduceIte] at hp
                    have hrec := records_of_partyInvFor hwf hB
                    cases hsess : stB.session with
                    | none => rw [hsess] at hrec; rw [hinv.bobActiveBk.1 hrec] at hact; cases hact.1
                    | some xg =>
                      rcases xg with ⟨x, g_s⟩; rw [hsess] at hrec
                      have hdir_sess := dir_sessionPathOfPair_of_partyInvFor hwf hB; rw [hsess] at hdir_sess
                      have hrb := (hrb_of x g_s (hbnd _ _ hdir_sess)).symm
                      have hact_eq := hinv.bobActiveBk.2 (sessionToRecordRecPending (pqSession x g_s))
                        (by simpa only [Option.map_some, hrb] using hrec)
                      have hsver : g_s.session.sessionVersion = 4#32 := pqSession_sessionVersion_of_wfPqFor hwfB hsess
                      exact hnomatch stB x g_s body p hB hsess hst_cons hp
                        ⟨Option.some.inj (hact_eq.symm.trans hact.1), by rw [hsver, hact.2]; rfl⟩
                  have hstepInv : BobRecvStepInvN interp ks kb (realOpaqueSem interp) stB
                      accepted evs :=
                    { lr_baseKeys_in_accepted := fun g' ss' vis' hex' hnrc' ek hek =>
                        ((hinv.clean g' ss' vis' hex' hnrc').pkTrack.lr_baseKeys_iff _).mpr ⟨ek, hek, rfl⟩
                      ot_kyber_fresh_of_unused := fun g' ss' vis' hex' hnrc' kidx hkidx hsome =>
                        (hinv.clean g' ss' vis' hex' hnrc').pkTrack.ot_kyber_fresh_of_unused
                          stB (by simpa [PqBobInvFor, hboF] using hB) kidx hkidx hsome
                      opk_unused_of_present := fun g' ss' vis' hex' hnrc' oidx hoidx hsome =>
                        (hinv.clean g' ss' vis' hex' hnrc').pkTrack.bob_opk_unused_of_present
                          stB (by simpa [PqBobInvFor, hboF] using hB) oidx hoidx hsome }
                  rcases recv_prekey_n_explained interp hcontracts hmatch ks hwf kb accepted stB
                      (bobKeyStoreInvN_of_partyInvFor_rn hwf hB) evs g_w ss_w vis_w hE_w hnrc_w
                      hstepInv c 0 out hbob ⟨peer, hcmd⟩ (fun _ => hcoins) hnotActive hrecvContract
                    with hwit' | hcol
                  · have hrec_other : ∀ p, p ≠ ks.bob →
                        (t.after ks c 0 out files).records ks p = t.records ks p :=
                      fun p hp => by simp [CliTurnKg.records, CliTurnKg.after, hbob, hp]
                    refine Or.inl ⟨accepted',
                      { dirInv := ⟨(by
                          obtain ⟨stA, hA⟩ := hinv.dirInv.1
                          refine ⟨stA, ?_⟩
                          rw [show (t.after ks c 0 out files).dirs ks.alice = t.dirs ks.alice by
                            simp [CliTurnKg.after, hbob, hwf.1]]
                          exact partyInvFor_alice_accepted_mono hwf hA),
                          ⟨st_out, hB'⟩,
                          fun p hpa hpb => by
                            simp only [CliTurnKg.after, hbob, hpb, ↓reduceIte]
                            exact hinv.dirInv.2.2 p hpa hpb⟩
                        oooAll := fun p rec hr =>
                          if hpb : p = ks.bob then by subst hpb; simpa [hr] using hoooB
                          else hinv.oooAll p rec (by rwa [hrec_other p hpb] at hr)
                        bobKyberNone := fun rr hrr => (hrrB rr hrr).2
                        bobActiveBk := by
                          have hact_new : activeBobBaseKeyKg ks
                              (evs ++ [.run (runEventOfKg c (some (0, out)))]) = some (djbKey m.baseKey) := by
                            rw [activeBobBaseKeyKg_snoc_run]; unfold nextBobBaseKeyKg
                            simp only [runEventOfKg, runInputKg, hcmd, hbob, ↓reduceIte]
                            rw [hparse_wire]; dsimp only; rw [hq_bk]
                          rw [hact_new]
                          exact ⟨(fun hnone => by rw [hrecB_some] at hnone; cases hnone),
                            fun rr hrr => congrArg some (hrrB rr hrr).1.symm⟩
                        sendsFit := sendsFitKg_snoc_run_nonSend
                          (fun _ h => by simp only [runEventOfKg, hcmd] at h; cases h) hinv.sendsFit
                        sentMatch := by
                          rw [sentBodiesKg_append]
                          simp [sentBodiesKg, runEventOfKg, hcmd, CliTurnKg.after, hinv.sentMatch]
                        witness := hwit'
                        clean := fun g ss vis hE hnrc =>
                          stepInvAtKg_after_bob_accept_rn hcontracts hmatch hwf hinv hbob hcmd
                            hst_cons hcoins hparse hpm htf hnotActive hboF hB
                            (hst_out_canonical ▸ hB') rfl hkot_pres hot_pres hpqT hseed_eq hky_cases
                            hopk_cases (hout_pt.symm ▸ hTie) hrk_len hrk_low hrecB_case
                            (fun rr hrr => (hrrB rr hrr).1) hrec_other hE hnrc }⟩
                  · exact Or.inr ⟨g_w, ss_w, vis_w, hE_w, hcol⟩
            cases hsessB : stB.session with
            | none =>
              have hstB_none : { stB with session := none } = stB := by
                cases stB; dsimp only at hsessB; subst hsessB; rfl
              have hodeq := hpost.recvPrekeyParsed ks.aliceAddr ks.bobAddr hwf.2.1 X stB body m rc
                i code out files hwfB hbody_lt hcap_le hpm hmlt (fun _ _ hs => by rw [hsessB] at hs; cases hs)
                hin_valid harg hst_i hfs' hrun
              rw [← congrArg (fun s => pqRecvPrekeyModelFor X realPEParams ks.aliceAddr ks.bobAddr s m rc) hstB_none] at hodeq
              refine hmod_cases _ ?_ hodeq (Or.inl ⟨hsessB, rfl⟩)
              unfold OutcomeMatchesModelExceptPathFor
              cases pqRecvPrekeyModelFor X realPEParams ks.aliceAddr ks.bobAddr { stB with session := none } m rc with
              | none => rfl | some opt => cases opt with | none => rfl | some _ => exact ⟨rfl, rfl, fun _ _ => rfl⟩
            | some pair =>
              rcases pair with ⟨x_old, g_old⟩
              have hdir_old : t.dirs ks.bob (sessionPathOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob) =
                  some (encodeRecordUnderExtras (fun _ => x_old) g_old) := by
                have h1 := dir_sessionPathOfPair_of_partyInvFor hwf hB
                rw [hsessB] at h1; simpa only [Option.map_some] using h1
              have hrec_old : t.records ks ks.bob = some (encodeRecordUnderExtras (fun _ => x_old) g_old) := by
                unfold CliTurnKg.records; simp only [hdir_old, encodeRecordX_ne_nil x_old g_old, ↓reduceIte]
              have hnm_sess : ¬ PqSessionMatches x_old g_old m := fun hsm =>
                hnomatch stB x_old g_old body q hB hsessB hst_cons hparse
                  ((pqFieldsMatch_iff_pqSessionMatches x_old g_old hparse hpm).mpr hsm)
              have hnm_kg : PreKeyNoMatchKg ks t c :=
                ⟨hbob, ⟨peer, hcmd⟩, hnw, _, hrec_old,
                 hst_cons ▸ not_eligible_of_not_pqFieldsMatch hwfB hsessB hparse hpm hnm_sess⟩
              obtain ⟨o₁, hagree, hnm_file, hodeq⟩ := hpost.recvPrekeyParsedNoMatch ks.aliceAddr
                ks.bobAddr hwf.2.1 X stB x_old g_old body m rc i code out files hwfB hsessB
                hbody_lt hcap_le hpm hmlt hnm_sess hin_valid harg hst_i hfs' hrun
              exact hmod_cases o₁ hagree hodeq
                (Or.inr ⟨x_old, g_old, hsessB, hnm_sess, hnm_kg, (reachPqInvPure_of_wfPqFor hwfB hsessB).2.2, hnm_file⟩)

end Symbolic.Proofs.Keygen.SlotRecvNo
