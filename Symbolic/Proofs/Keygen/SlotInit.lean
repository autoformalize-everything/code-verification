/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Keygen.SlotEnv -- proof-setup: allow-public-import
import DY.Trace.BaseAttackerKnowledge
import DyLeanLemmas.DY.ALaCarte.Basic
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Trace.BaseAttackerKnowledge
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.Monad
import LibsignalBinary.UntrustedSpecs.Cli.Spec
import Symbolic.Proofs.DyWP.ComposedWP
import Symbolic.Proofs.DyWP.GhostFrame
import Symbolic.Proofs.DyWP.StepWP
import Symbolic.Proofs.Keygen.SlotCommon
import Symbolic.Proofs.Refinement.Composed.Cli.ParD7PureGates
import Symbolic.Proofs.Refinement.LemmasPure
import Symbolic.Proofs.Swarm.COMPOSED.CompRatchet
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.DecCryptoAPure
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.InitiateRecordAux
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.InitiateShaHmac
import Symbolic.Proofs.Swarm.CREF.Initiate.EntryPureA
import Symbolic.Proofs.Swarm.CREF.OooPure
import Symbolic.Proofs.Swarm.CREF.TR.FreshSigmaReach
import Symbolic.Proofs.Swarm.SharedLowHelpers
import Symbolic.Proofs.Swarm.SharedTactics
import Symbolic.Proofs.Swarm.UA.PendingPreKey

/-!
# Shared Direct-`ExplainsKeygen` `init` Slot (`SlotInit`)

Proves `stepInvKg_alice_init`, preserving `SlotEnv.StepInvKg` across both exit-0 accepted and
exit-≠0 rejected directory-opaque `init <peer> bundle` invocations for arbitrary `0 ≤ nA, nB ≤ 100`
and arbitrary `ValidAddressPair ks.aliceAddr ks.bobAddr`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Keygen.SlotInit

open scoped DY.Libsignal.Composed DY.Libsignal.Composed.Refinement
open CryptoGames.HKDF (bytesToKey32 hkdfExtract)
open CryptoGames.HMAC (hmacWith keyToBytes32)
open CryptoGames.LibsignalSession (
  ChainKey GhostState IdentityKey KeyPair PublicKey RootKey SessionState rootCreateChain
)
open CryptoGames.LibsignalSessionApi (Session)
open CryptoGames.MLKEM (kyber1024KeyPair toByteVec)
open CryptoGames.Ratchet (clampScalar rootKdf rootSalt whisperRatchetInfo)
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.E2E (
  PreKeyBundleFields RecordExtras UnreachedPqxdhPrimitives djbKey encodeRecordUnderExtras
  initiateInput initiateKemCoins initiateState initiateTapeLen initiatorRecordExtras keyPairOf
  modelPrims ofU8 pqxdhSpqrSession toU8 u8Vec vecU8
)
open CryptoVerification.SignalSession
  (Address Inputs Outcome PqParty bundleDir filesOf le32 pqInitModel publicBundleOf realPEParams)
open DY (ExecTrace ExecTraceTypes Participant Trace TraceEntryHas)
open DY.DiffieHellman (dhPk)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed (reachability)
open DY.Libsignal.Composed.Refinement
  (Ghost OpaqueSymbolSemantics Step VisEntry aliceVis clamp decodeLe32 ecKey gamma kyberCoinEntries
   kyberKey pubBytes randTerm received rngEntry runSteps stepView vec32)
open DY.Libsignal.Composed.Refinement.Cli (DirectorySnapshot bundleBlob)
open DY.Libsignal.Composed.Refinement.Keygen
  (BundleSignedKeysMatchKg BytesMatchEntryKeygen CliCallKg CliEventKg CliTurnKg DrawsMatchKeygen
   ExplainsKeygen ExternContractsHoldKeygen FitsCmdKg GhostAndSemMatchKeygenSetup GhostWFKeygen
   InputsForKg KeygenBoot KeygenSetup KeygenSetupWF ModelRunWFN OutputsMatchKeygen
   PreKeyBundleLayoutMatchesKg PreKeyNoMatchKg ReadCollisionKeygen RealPrimsMatchKg RunMatchesKeygen
   ValidBundleChoice ValidCallKeygen activeBobBaseKeyKg availableStatesKeygen bobDoneLrBaseKeysKg
   bobDonePqPksKg bundleFromPublic bundlePreKeyIdsKg inputKindKg keygenCoinsLen keygenIkSec
   keygenLrKyberNonce keygenLrKyberSeed keygenOpkSec keygenOtKyberNonce keygenOtKyberSeed keygenRegId
   keygenSpkNonce keygenSpkSec nextBobBaseKeyKg nextBundleIdsKg realKemPk realOpaqueSem runEventOfKg
   runInputKg runTraceN runWrappedKg setupTraceN)
open DY.Libsignal.HwEvents (RunEvent)
open DY.Libsignal.PQXDH
  (AliceHandshakeOut BundleHandles PQXDHEvent agree aliceHandshake encodeEC encodeKEM opkUsedB pqxdhIkm
   serializedIk)
open DY.Libsignal.PQXDH.Refinement.BundleBlob (
  hasOpkByte kpkId kpkPub kpkSig opkId opkPub spkId spkPub spkSig
)
open DY.Libsignal.Refinement (ExternCryptoLawsHold sha256CompressFunction)
open DY.Libsignal.Rust (ChainRec recordBytes)
open DY.Libsignal.TripleRatchet (TREvent TRState spqrA2B x25519LowOrder)
open DY.PersistentGlobalState (storeGlobalState_eq_1)
open DY.PersistentLocalState (storeLocalState_eq_1)
open DY.PQKem (kemEncap kemPk)
open DY.ProtocolEvent (logEvent_eq_1)
open DY.ReachabilityConfig (make)
open DY.Signature (sign)
open DY.Trace (append_eq_1 getEventAt_eq_1 length_eq_2)
open DY.Traceful (run_bind run_mk run_pure)
open LibsignalBinary.UntrustedSpecs.Cli
  (ReachablePqxdhSessionFor addrOfParty pqInitInputsFor pqInitModelFor pqxdhExpectedOutcomeFor)
open Proofs.libsignal.RngG.CliPure.DecCrypto (
  clampScalar_idem keyToBytes32_bytesToKey32_of_length_eq_32
)
open SignalPqxdh.Model (initiateKeys)
open Swarm.Phase0WholeFunctionBridge (
  receiverChainToChainRec senderChainToChainRec sessionToSessionRec
)
open Symbolic.Proofs.DyWP.FsBootEnv (
  dirReadEquiv_and_isFsTwin_pqInputsFor_of_inputsForKg partyInvFor_of_pqInitModel
  partyInvFor_records_eq peerId_eq_of_trusts regularFileList_bundleFromPublic
  regularFileList_of_bundleFilesFlat same_paths_of_session_update scrubDir_after_ok
  scrubDir_after_reject
)
open Symbolic.Proofs.DyWP.GhostFrame (
  GammaAgreeLt gammaAgreeLt_of_addr_sigma gammaAgreeLt_rev_of_addr_sigma
  lt_of_stampsLt_randTerm matchesEventsAtKeygen_append_invisible
  matchesEventsAtKeygen_congr_of_stampsLt not_readCollisionKeygen_snoc_run1
  readCollisionKeygen_congr_of_gammaAgree visStampsLt_of_matchesEventsAtKeygen
)
open Symbolic.Proofs.DyWP.StepWP (caller_ctx_of_pqDirInvFor)
open Symbolic.Proofs.DyWP.TraceWP (runSteps_reachable skippedKeySrcLt_runTraceN)
open Symbolic.Proofs.Keygen.BootBridge (
  KeygenRunMatchesModel keygenBoot_bundleFromPublic_eq keygenBoot_publicMatches
  toByteVec_toList_of_len
)
open Symbolic.Proofs.Keygen.PqPartyInvN (coinsOfParty)
open Symbolic.Proofs.Keygen.SlotCommon (
  isCurrentSnapshot_of_le lt_length_of_mem_setupRandomsAtN mem_availableStatesKeygen_of_cases
  pqEvents_append_nonPQ pqEvents_append_pqEv randTerm_inj setupKeyProv_of_matchesEventsAtKeygen
)
open Symbolic.Proofs.Keygen.SlotEnv (
  AliceInitPendingKg PartyInvFor PostBootCliCorrectFor RecordEntryInvKg
  RoleSnapshotsKg StepInvAtKg StepInvKg TrStE activeBobBaseKeyKg_snoc_run
  appendsOnlyEnv_of_all_invisible at?_eq_of_le_lt at?_some_of_le finalInitIdsKg finalInitIdsKg_snoc_run
  gamma_dhPk_kg gamma_kemPk_kg gamma_randTerm_pos ghost_sigma_of_setup_rnd lt_length_of_at?_some
  matchesEventsAtKeygen_snoc_run1 matchesEventsKeygen_snoc_run1_split mem_sessionBaseKeys_of_le
  mem_setupRandomsAtN_of_at? modelRunWFN_append_noLoad modelRunWFN_reachable
  nextBundleIdsOfEventKg_of_exit0 runSteps_append runSteps_le sendsFitKg_snoc_run_nonSend
  sentBodiesKg sentBodiesKg_append setupTraceN_full_layout stepIn_next stepIn_ok
  stepIn_preCond_of stepInvAtKg_of_appendsOnlyEnv stepInvKg_rejected_run stepsWF_append_iff
)
open Symbolic.Proofs.Swarm.UA.PendingPreKey (
  handshakeSessionValid_reachable pendingPreKey_eq_none_of_initiator_false
  pendingPreKey_iniAliceStartTr
)
open Symbolic.Swarm.COMPOSED.CompTrace (
  NetMsgAt PQXDHStoredAt aliceOut getLocalState_tr_fst run_bind_fst run_bind_snd
)
open Symbolic.Swarm.CREF (
  NetOpt SpqrOooBounded aliceInitiatedSessionV1 aliceInitiatedStateV1 aliceStartState
  aliceStartTrOfOut aliceStart_next_cases b5_aliceStart_next eventIdx_isAliceDone_aliceStartTrOfOut
  exposures_aliceStartTrOfOut gamma_spqrInit getEventAt_tr_aliceStartTrOfOut
  getLocalState_aliceStartTrOfOut getMessageSentAt_ct_aliceStartTrOfOut
  getMessageSentAt_ek_aliceStartTrOfOut getMessageSentAt_of_netMsgAt ini_NetE ini_gamma_encodeEC
  ini_gamma_encodeKEM ini_gamma_sign isCurrentSnapshot_aliceStartTrOfOut length_gamma_createChain
  newRandoms_aliceStartTrOfOut pqStateOf serializedKey_drop1_ecKey spqrOooBounded_spqrInitOf_a2b
)
open Symbolic.Swarm.CREF.Cli (
  RegularFileList encodeRecordX_eq_encodeRecord_pqSession filesOf_eq_optFold pqSession
  pqSession_aliceBaseKey pqSession_pendingKyberPreKey pqSession_pendingPreKey
  pureBinCanonSession_of_deserializeScopeP_Q_any reachPq_invFor
  recordBytes_sessionToRecordRecPending_of_encodeRecord_lt recordScopeP_of_encodeRecordX_length
  regularFileList_bundle_files sessionToRecordRecPending
)
open Symbolic.Swarm.CREF.Cli.Slots (
  bundleBlob_publicBundleOf_length clampScalar_toList_eq_composedClamp
  encodeRecordX_initiateState_lt_2pow31 initiateDrawsOfCoins initiateDrawsOfCoins_flatten
  initiateDrawsOfCoins_nonempty keyPair_generate_bytesToKey32_eq_keyPairOf ofU8_append
  ofU8_f_x25519_eq ofU8_hkdfDerive96_modelPrims ofU8_toU8 ofU8_vecU8 u8Vec_toList_of_len u8Vec_vecU8
)
open Symbolic.Swarm.CREF.CliPure.IniPure (
  b2Frame_aliceStartTrOfOut b2Frame_eventLoggedAt b2Frame_getLocalState b2Frame_isCurrentSnapshot
  b2Frame_receiverKeyUsedB b2Frame_skippedKeyUsedB b2NsInv_aliceStartTrOfOut
  pqStateOf_of_pureRecordCanonical_Q
)
open Symbolic.Swarm.CREF.TR (
  StateRel TRKeyShape at?_append_of_lt eraseSkipped eraseUnmodelled gamma_agree
  gamma_kemEncap_fst gamma_kemEncap_snd gamma_pqxdhIkm gamma_pqxdhKdf gamma_serializedIk
  gamma_spqrParams_a2b pqxdhIkmBytes serializedKey sessionOf
)
open Symbolic.Swarm.CREF.TR.FreshSigma (
  at?_eq_some_of_getLocalState_some traceEntriesLt_of_reachable updateFreshAt
)
open Symbolic.Swarm.CREF.TR.Pure (
  slots_DeserializeScopeP_Q slots_NonEmptyV1Q slots_RecordCanonical_Q slots_RecordInScopeP
  slots_RecordScopeP
)

/-! ## 1. Multi-Key Bundle Bridge (`bundleFromPublic` → `PreKeyBundleFields`) -/

private def dummyUnreachedPrimsKg : UnreachedPqxdhPrimitives where
  sigPkGen _ := []
  sigSign _ _ _ := []
  scalarMul _ _ := []
  scalarAdd _ _ := []
  kemKeyGen _ := ([], [])
  pow8 _ := []
  isValidDhTriple _ _ _ := false

private theorem decodeLe32_comp_le32_kg (v : BitVec 32) :
    decodeLe32 (DY.Libsignal.Composed.Refinement.le32 v) = v := by
  have happ : ∀ {W : Nat} (b : BitVec W) (s₂ s₁ n₂ n₁ : Nat), s₂ = s₁ + n₁ →
      b.extractLsb' s₂ n₂ ++ b.extractLsb' s₁ n₁ = b.extractLsb' s₁ (n₂ + n₁) := by
    intro W b s₂ s₁ n₂ n₁ h; subst h; ext i hi
    simp only [BitVec.getElem_append, BitVec.getElem_extractLsb']; split <;> [rfl; (congr 1; omega)]
  rw [Symbolic.Swarm.CREF.Cli.Slots.comp_le32_eq_toLEBytes4]
  simp only [CryptoVerification.LibsignalAesCbc.toLEBytes, List.ofFn_succ, List.ofFn_zero,
    Fin.val_zero, Fin.val_succ, decodeLe32, DY.Libsignal.PQXDH.Refinement.bundleU32, Option.getD_some]
  rw [happ v 24 16 8 8 rfl, happ v 16 8 16 8 rfl, happ v 8 0 24 8 rfl]; ext i hi; simp

private theorem split_le32_key_sig_kg {id1 id2 : BitVec 32} {k1 k2 s1 s2 : HwBytes}
    (h : DY.Libsignal.Composed.Refinement.le32 id1 ++ k1 ++ s1 =
         le32 id2 ++ k2 ++ s2)
    (hk : k1.length = k2.length) :
    id2 = id1 ∧ k2 = k1 ∧ s2 = s1 := by
  rw [List.append_assoc, List.append_assoc] at h
  obtain ⟨h1, h23⟩ := List.append_inj h (by simp [DY.Libsignal.Composed.Refinement.le32, le32])
  obtain ⟨h2, h3⟩ := List.append_inj h23 hk
  exact ⟨by simpa [decodeLe32_comp_le32_kg] using congrArg decodeLe32 h1.symm, h2.symm, h3.symm⟩

private def kpkTermKg : Sum Unit Nat → DY.Bytes
  | .inl () => kemPk (randTerm 16 64)
  | .inr kid => kemPk (randTerm (26 + 10 * (kid - 2)) 64)

private def kpkSigTermKg : Sum Unit Nat → DY.Bytes
  | .inl () => sign (randTerm 5 32) (randTerm 17 64) (encodeKEM (kemPk (randTerm 16 64)))
  | .inr kid =>
    sign (randTerm 5 32) (randTerm (27 + 10 * (kid - 2)) 64)
      (encodeKEM (kemPk (randTerm (26 + 10 * (kid - 2)) 64)))

private def KpkFieldsMatchKg (interp : ExternInterpretation) (ks : KeygenSetup)
    (b : PreKeyBundleFields) : Sum Unit Nat → Prop
  | .inl () =>
    let S := realOpaqueSem interp
    b.kpkId = 1#32 ∧ b.kpkPub.toList = S.kemPk (keygenLrKyberSeed ks.coinsB) ∧
    b.kpkSig.toList = S.sign (keygenIkSec ks.coinsB) (keygenLrKyberNonce ks.coinsB)
      (kyberKey (S.kemPk (keygenLrKyberSeed ks.coinsB)))
  | .inr kid =>
    let S := realOpaqueSem interp
    2 ≤ kid ∧ kid ≤ ks.nB + 1 ∧ b.kpkId = BitVec.ofNat 32 kid ∧
    b.kpkPub.toList = S.kemPk (keygenOtKyberSeed ks.coinsB (kid - 2)) ∧
    b.kpkSig.toList = S.sign (keygenIkSec ks.coinsB) (keygenOtKyberNonce ks.coinsB (kid - 2))
      (kyberKey (S.kemPk (keygenOtKyberSeed ks.coinsB (kid - 2))))

private def OpkFieldsMatchKg (interp : ExternInterpretation) (ks : KeygenSetup)
    (b : PreKeyBundleFields) : Option Nat → Prop
  | none => b.opk = none
  | some oid =>
    1 ≤ oid ∧ oid ≤ ks.nB ∧
    ∃ okVec, b.opk = some (BitVec.ofNat 32 oid, okVec) ∧
      okVec.toList = pubBytes interp (keygenOpkSec ks.coinsB (oid - 1))

private theorem keygenBoot_bundleFromPublic_fields {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {kb : KeygenBoot Rel ks}
    (hmod : KeygenRunMatchesModel Rel) (hcontracts : ExternContractsHoldKeygen interp)
    (hmatch : RealPrimsMatchKg interp) (hwf : KeygenSetupWF ks)
    (kpkChoice : Sum Unit Nat) (opkChoice : Option Nat)
    (hchoice : ValidBundleChoice ks.nB kpkChoice opkChoice) :
    ∃ b : PreKeyBundleFields,
      filesOf (bundleFromPublic kb.rawDirB kpkChoice opkChoice) =
        filesOf ((publicBundleOf b).files bundleDir) ∧
      b.idPub.toList = pubBytes interp (keygenIkSec ks.coinsB) ∧
      b.regId = keygenRegId ks.coinsB ∧ b.spkId = 1#32 ∧
      b.spkPub.toList = pubBytes interp (keygenSpkSec ks.coinsB) ∧
      b.spkSig.toList = (realOpaqueSem interp).sign (keygenIkSec ks.coinsB)
        (keygenSpkNonce ks.coinsB) (ecKey (pubBytes interp (keygenSpkSec ks.coinsB))) ∧
      KpkFieldsMatchKg interp ks b kpkChoice ∧ OpkFieldsMatchKg interp ks b opkChoice := by
  obtain ⟨b, hb_eq⟩ := keygenBoot_bundleFromPublic_eq hmod ks hwf kb kpkChoice opkChoice hchoice
  obtain ⟨hpub_id, hpub_reg, hpub_spk, hpub_lr, hpub_ot⟩ :=
    (keygenBoot_publicMatches hmod interp hcontracts hmatch ks hwf kb).2
  have hreg_lhs := (regularFileList_bundleFromPublic kb.rawDirB kpkChoice opkChoice).1
  have hreg_rhs := regularFileList_bundle_files (publicBundleOf b)
  let fL := filesOf (bundleFromPublic kb.rawDirB kpkChoice opkChoice)
  let fR := filesOf ((publicBundleOf b).files "bundle")
  have hpt : ∀ p, fL p = fR p := congrFun hb_eq
  have hn : Arm64.normalizePath "bundle/identity-key" = ["bundle", "identity-key"] ∧
      Arm64.normalizePath "bundle/registration-id" = ["bundle", "registration-id"] ∧
      Arm64.normalizePath "bundle/signed-pre-key" = ["bundle", "signed-pre-key"] ∧
      Arm64.normalizePath "bundle/kyber-pre-key" = ["bundle", "kyber-pre-key"] ∧
      Arm64.normalizePath "bundle/one-time-pre-key" = ["bundle", "one-time-pre-key"] := by decide
  have hL :
      fL "bundle/identity-key" = some ((kb.rawDirB "public/identity-key").getD []) ∧
      fL "bundle/registration-id" = some ((kb.rawDirB "public/registration-id").getD []) ∧
      fL "bundle/signed-pre-key" = some ((kb.rawDirB "public/signed-pre-keys/1").getD []) ∧
      fL "bundle/kyber-pre-key" = some ((kb.rawDirB (match kpkChoice with
        | .inl () => "public/last-resort-kyber-pre-keys/1"
        | .inr id => "public/one-time-kyber-pre-keys/" ++ toString id)).getD []) ∧
      fL "bundle/one-time-pre-key" = (match opkChoice with
        | none => none | some id => some ((kb.rawDirB ("public/one-time-pre-keys/" ++ toString id)).getD [])) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (dsimp only [fL]; rw [filesOf_eq_optFold hreg_lhs]) <;>
      cases kpkChoice <;> cases opkChoice <;> simp [bundleFromPublic, bundleDir, hn]
  have hR :
      fR "bundle/identity-key" = some (djbKey b.idPub) ∧ fR "bundle/registration-id" = some (le32 b.regId) ∧
      fR "bundle/signed-pre-key" = some (le32 b.spkId ++ djbKey b.spkPub ++ b.spkSig.toList) ∧
      fR "bundle/kyber-pre-key" = some (le32 b.kpkId ++ CryptoVerification.E2E.kyberKey b.kpkPub ++ b.kpkSig.toList) ∧
      fR "bundle/one-time-pre-key" = b.opk.map (fun (oid, ok) => le32 oid ++ djbKey ok) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (dsimp only [fR]; rw [filesOf_eq_optFold (by simpa [bundleDir] using hreg_rhs)]) <;>
      cases hopk : b.opk <;> simp [publicBundleOf, CryptoVerification.SignalSession.PublicBundle.files, hopk, hn]
  have hspk_eq := hpt "bundle/signed-pre-key"
  rw [hL.2.2.1, hR.2.2.1, hpub_spk, Option.getD_some, Option.some.injEq] at hspk_eq
  have hspk := split_le32_key_sig_kg hspk_eq (by simp [ecKey, djbKey, pubBytes, hcontracts.1.x25519_public_key_length])
  have hsplit_kpk : ∀ {id : BitVec 32} {seed nonce : HwBytes},
      let S := realOpaqueSem interp
      fL "bundle/kyber-pre-key" = some (DY.Libsignal.Composed.Refinement.le32 id ++
        kyberKey (S.kemPk seed) ++ S.sign (keygenIkSec ks.coinsB) nonce (kyberKey (S.kemPk seed))) →
      b.kpkId = id ∧ b.kpkPub.toList = S.kemPk seed ∧
        b.kpkSig.toList = S.sign (keygenIkSec ks.coinsB) nonce (kyberKey (S.kemPk seed)) := fun h => by
    have h' := (h.symm.trans (hpt "bundle/kyber-pre-key")).trans hR.2.2.2.1
    have hk := split_le32_key_sig_kg (Option.some.inj h')
      (by simp [kyberKey, CryptoVerification.E2E.kyberKey, realOpaqueSem, realKemPk, kyber1024KeyPair])
    exact ⟨hk.1, (List.cons.inj hk.2.1).2, hk.2.2⟩
  refine ⟨b, hb_eq,
    by have h := hpt "bundle/identity-key"; rw [hL.1, hR.1, hpub_id, Option.getD_some, Option.some.injEq] at h
       exact (List.cons.inj h).2.symm,
    by have h := hpt "bundle/registration-id"; rw [hL.2.1, hR.2.1, hpub_reg, Option.getD_some, Option.some.injEq] at h
       simpa [decodeLe32_comp_le32_kg] using congrArg decodeLe32 h.symm,
    hspk.1, (List.cons.inj hspk.2.1).2, hspk.2.2, ?_, ?_⟩
  · cases kpkChoice with
    | inl u => cases u; exact hsplit_kpk (by simpa [hpub_lr] using hL.2.2.2.1)
    | inr kid =>
      obtain ⟨hk1, hk2⟩ := hchoice.1
      have hpub_k := (hpub_ot (kid - 2) (by omega)).2; rw [show kid - 2 + 2 = kid by omega] at hpub_k
      dsimp only at hL
      exact ⟨hk1, hk2, hsplit_kpk (by rw [hL.2.2.2.1, hpub_k, Option.getD_some])⟩
  · cases opkChoice with
    | none =>
      have h := hpt "bundle/one-time-pre-key"; rw [hL.2.2.2.2, hR.2.2.2.2] at h
      cases hb_opk : b.opk with | none => exact hb_opk | some _ => rw [hb_opk] at h; cases h
    | some oid =>
      obtain ⟨ho1, ho2⟩ := hchoice.2
      have hpub_o := (hpub_ot (oid - 1) (by omega)).1; rw [show oid - 1 + 1 = oid by omega] at hpub_o
      have h := hpt "bundle/one-time-pre-key"; rw [hL.2.2.2.2, hR.2.2.2.2] at h; dsimp only at h
      rw [hpub_o, Option.getD_some] at h
      cases hb_opk : b.opk with
      | none => rw [hb_opk] at h; cases h
      | some okp =>
        rcases okp with ⟨bid, okVec⟩; rw [hb_opk] at h; simp only [Option.map_some, Option.some.injEq] at h
        obtain ⟨h1, h2⟩ := List.append_inj h (by simp [DY.Libsignal.Composed.Refinement.le32, le32])
        have hbid : bid = BitVec.ofNat 32 oid := by
          simpa [decodeLe32_comp_le32_kg] using congrArg decodeLe32 h1.symm
        subst hbid; exact ⟨ho1, ho2, okVec, hb_opk, (List.cons.inj h2).2.symm⟩

private def initBundleHandlesKg (kpkChoice : Sum Unit Nat) (opkChoice : Option Nat) : BundleHandles where
  spk := 14
  spkSig := 15
  pqpk := match kpkChoice with | .inl () => 20 | .inr kid => 30 + 10 * (kid - 2)
  pqpkSig := match kpkChoice with | .inl () => 21 | .inr kid => 31 + 10 * (kid - 2)
  opk := opkChoice.map fun oid => 25 + 10 * (oid - 1)

private theorem bundleBlob_publicBundleOf_all (bE : PreKeyBundleFields) :
    let bundle := bundleBlob (publicBundleOf bE)
    bundlePreKeyIdsKg bundle = (bE.opk.map Prod.fst, bE.spkId, bE.kpkId) ∧
    spkPub bundle = djbKey bE.spkPub ∧ spkSig bundle = bE.spkSig.toList ∧
    kpkPub bundle = CryptoVerification.E2E.kyberKey bE.kpkPub ∧ kpkSig bundle = bE.kpkSig.toList ∧
    (match bE.opk with
     | none => hasOpkByte bundle = some 0#8
     | some (_, ok) => hasOpkByte bundle = some 1#8 ∧ opkPub bundle = djbKey ok) := by
  intro bundle
  have hl4 : ∀ v : BitVec 32, (le32 v).length = 4 := fun _ => by simp [le32]
  have hld : ∀ v : List.Vector (BitVec 8) 32, (djbKey v).length = 33 := fun _ => by simp [djbKey]
  have hls : ∀ v : List.Vector (BitVec 8) 64, v.toList.length = 64 := fun v => v.2
  have hlk : ∀ v : List.Vector (BitVec 8) 1568, (CryptoVerification.E2E.kyberKey v).length = 1569 :=
    fun _ => by simp [CryptoVerification.E2E.kyberKey]
  let opkBlock := match bE.opk with
    | none => List.replicate 38 0#8
    | some (oid, ok) => [1#8] ++ le32 oid ++ djbKey ok
  let p1 := le32 bE.regId ++ opkBlock
  let p2 := p1 ++ le32 bE.spkId
  let p3 := p2 ++ djbKey bE.spkPub
  let p4 := p3 ++ bE.spkSig.toList
  let p5 := p4 ++ le32 bE.kpkId
  let p6 := p5 ++ CryptoVerification.E2E.kyberKey bE.kpkPub
  have hlay : opkBlock.length = 38 ∧ bundle = p6 ++ bE.kpkSig.toList ++ djbKey bE.idPub := by
    cases hopk : bE.opk with
    | none =>
      exact ⟨by simp [opkBlock, hopk],
        by unfold bundle bundleBlob publicBundleOf; simp [p6, p5, p4, p3, p2, p1, opkBlock, hopk, List.append_assoc]⟩
    | some ik =>
      rcases ik with ⟨oid, ok⟩
      exact ⟨by simp [opkBlock, hopk, hl4, hld],
        by unfold bundle bundleBlob publicBundleOf
           simp [p6, p5, p4, p3, p2, p1, opkBlock, hopk, List.cons_append, List.append_assoc]⟩
  obtain ⟨hopk_len, hblob⟩ := hlay
  have hcut : ∀ (pre mid suf : HwBytes) (pos len : Nat),
      bundle = pre ++ (mid ++ suf) → pre.length = pos → mid.length = len →
      DY.Libsignal.Composed.Refinement.slice bundle pos len = mid := fun pre mid suf _ _ heq hp hl => by
    unfold DY.Libsignal.Composed.Refinement.slice
    subst hp; subst hl; rw [heq, List.drop_left, List.take_left]
  have hget4 : ∀ (hd : BitVec 8) (rest : HwBytes), opkBlock = hd :: rest → hasOpkByte bundle = some hd := fun hd rest h => by
    unfold hasOpkByte; rw [hblob]; simp only [p6, p5, p4, p3, p2, p1, h, List.append_assoc]
    rw [List.getElem?_append_right (by rw [hl4])]; simp [hl4]
  let hcut' (pre mid suf : HwBytes) (pos len : Nat) (hl : mid.length = len)
      (heq : bundle = pre ++ (mid ++ suf) := by rw [hblob]; simp [p6, p5, p4, p3, p2, p1, List.append_assoc]; rfl)
      (hp : pre.length = pos := by simp [p6, p5, p4, p3, p2, p1, hl4, hopk_len, hld, hls, hlk]) :=
    hcut pre mid suf pos len heq hp hl
  refine ⟨Prod.ext ?_ (Prod.ext ?_ ?_), hcut' p2 (djbKey bE.spkPub) _ 46 33 (hld _),
    hcut' p3 bE.spkSig.toList _ 79 64 (hls _), hcut' p5 (CryptoVerification.E2E.kyberKey bE.kpkPub) _ 147 1569 (hlk _),
    hcut' p6 bE.kpkSig.toList _ 1716 64 (hls _), ?_⟩
  · unfold bundlePreKeyIdsKg opkId
    cases hopk : bE.opk with
    | none => rw [hget4 0#8 (List.replicate 37 0#8) (by simp [opkBlock, hopk])]; rfl
    | some ik =>
      rcases ik with ⟨oid, ok⟩
      rw [hget4 1#8 (le32 oid ++ djbKey ok) (by simp [opkBlock, hopk])]; simp only [beq_self_eq_true, ↓reduceIte]
      rw [hcut (le32 bE.regId ++ [1#8]) (le32 oid) _ 5 4
        (by rw [hblob]; simp [p6, p5, p4, p3, p2, p1, opkBlock, hopk, List.append_assoc]; rfl)
        (by simp [hl4]) (hl4 _), decodeLe32_comp_le32_kg]; rfl
  · unfold bundlePreKeyIdsKg spkId
    rw [hcut' p1 (le32 bE.spkId) _ 42 4 (hl4 _), decodeLe32_comp_le32_kg]
  · unfold bundlePreKeyIdsKg kpkId
    rw [hcut' p4 (le32 bE.kpkId) _ 143 4 (hl4 _), decodeLe32_comp_le32_kg]
  · cases hopk : bE.opk with
    | none => exact hget4 0#8 (List.replicate 37 0#8) (by simp [opkBlock, hopk])
    | some ik =>
      rcases ik with ⟨oid, ok⟩
      exact ⟨hget4 1#8 (le32 oid ++ djbKey ok) (by simp [opkBlock, hopk]),
        hcut (le32 bE.regId ++ [1#8] ++ le32 oid) (djbKey ok) _ 9 33
          (by rw [hblob]; simp [p6, p5, p4, p3, p2, p1, opkBlock, hopk, List.append_assoc]; rfl)
          (by simp [hl4]) (hld _)⟩

/-! ## 2. Closed `realOpaqueSem` `initiateKeys` & `initiateState` Bridge -/

private theorem option_guard_eq_some_kg {p : Prop} [Decidable p] {u : Unit} :
    (_root_.guard p : Option Unit) = some u ↔ p := by
  cases u; by_cases hp : p <;> simp [_root_.guard, pure, hp]

private theorem ofU8_modelPrims_x25519_kg {interp : ExternInterpretation}
    (hmatch : RealPrimsMatchKg interp) (X : UnreachedPqxdhPrimitives)
    {sk pk : SignalPqxdh.Bytes} (hsk : sk.length = 32) (hpk : pk.length = 32) :
    ofU8 ((modelPrims X realPEParams).x25519 sk pk) =
      (interp DY.Libsignal.Refinement.x25519AgreementSymbol [clamp (ofU8 sk), ofU8 pk]).getD [] := by
  change ofU8 (vecU8 (realPEParams.C.X (clampScalar (u8Vec 32 sk)) (u8Vec 32 pk))) = _
  rw [ofU8_vecU8]
  have hag := hmatch.2.2.2.1 (clampScalar (u8Vec 32 sk)) (u8Vec 32 pk)
  rw [clampScalar_toList_eq_composedClamp, u8Vec_toList_of_len hsk, u8Vec_toList_of_len hpk] at hag
  rw [hag, Option.getD_some]; rfl

private theorem spqrPq_init_a2b_eq_realOpaqueSem {interp : ExternInterpretation}
    {pqr0 : HwBytes} (hpqr : pqr0.length = 32) :
    (pqxdhSpqrSession realPEParams).init .a2b (bytesToKey32 pqr0) = (realOpaqueSem interp).init pqr0 [0#8] := by
  unfold pqxdhSpqrSession CryptoVerification.LibsignalSpqrV1.spqrV1Session
    CryptoVerification.LibsignalTripleRatchet.SpqrModel.spqrWith
    CryptoVerification.LibsignalSpqrV1.spqrV1Init
    CryptoVerification.LibsignalSpqrV1.spqrV1InitialStateFor
    CryptoVerification.LibsignalSpqrV1.libsignalSpqrParams
    realOpaqueSem DY.Libsignal.Composed.Refinement.Keygen.realSpqrInitKg
    DY.Libsignal.Composed.Refinement.Keygen.spqrDirOfParamsKg?
  dsimp only
  rw [keyToBytes32_bytesToKey32_of_length_eq_32 pqr0 hpqr]; rfl

private theorem rootCreateChain_eq_gamma_createChain_kg
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    (hEq : ExternCryptoLawsHold interp) (hmatch : RealPrimsMatchKg interp) {rkTerm spkTerm dhsTerm : DY.Bytes}
    {rkBytes : HwBytes} {theirRatchetKey : PublicKey}
    {ephACoins : List.Vector (BitVec 8) 32} {rk1 : RootKey} {ck1 : ChainKey}
    (hrk : rkBytes = gamma interp S g rkTerm) (hrk_len : rkBytes.length = 32)
    (htheir : theirRatchetKey.bytes.toList = gamma interp S g spkTerm)
    (heph : (clampScalar ephACoins).toList = clamp (gamma interp S g dhsTerm))
    (hcc : rootCreateChain realPEParams.C (bytesToKey32 rkBytes)
      theirRatchetKey ⟨clampScalar ephACoins⟩ = .ok (rk1, ck1)) :
    ck1.index = 0#32 ∧
    keyToBytes32 rk1 = gamma interp S g (DY.Libsignal.TripleRatchet.createChain rkTerm spkTerm dhsTerm).1 ∧
    keyToBytes32 ck1.key = gamma interp S g (DY.Libsignal.TripleRatchet.createChain rkTerm spkTerm dhsTerm).2 := by
  unfold rootCreateChain CryptoGames.Ratchet.createChain at hcc; dsimp only at hcc; split_ifs at hcc
  dsimp only at hcc; rcases Prod.mk.inj (Except.ok.inj hcc) with ⟨rfl, rfl⟩
  let F := sha256CompressFunction interp
  have hF_eq : realPEParams.C.F = F := hmatch.1
  let dhBytes := (realPEParams.C.X (clampScalar (clampScalar ephACoins)) theirRatchetKey.bytes).toList
  obtain ⟨_, htake1, htake2⟩ :=
    Proofs.libsignal.RngG.CliPure.DecCrypto.hkdf_64_whisperRatchet F (rootSalt (bytesToKey32 rkBytes)) dhBytes
  have hdh_eq : dhBytes = Symbolic.Swarm.CREF.TR.dhAgreeBytes interp (gamma interp S g dhsTerm) (gamma interp S g spkTerm) := by
    dsimp only [dhBytes, Symbolic.Swarm.CREF.TR.dhAgreeBytes]
    have hag := hmatch.2.2.2.1 (clampScalar ephACoins) theirRatchetKey.bytes
    rw [heph, htheir] at hag
    rw [hag, Option.getD_some, clampScalar_idem]; rfl
  have hprk_eq : hkdfExtract F (rootSalt (bytesToKey32 rkBytes)) dhBytes = hmacWith F rkBytes dhBytes := by
    change hmacWith F (keyToBytes32 (bytesToKey32 rkBytes)) dhBytes = _
    rw [keyToBytes32_bytesToKey32_of_length_eq_32 rkBytes hrk_len]
  have hwr : whisperRatchetInfo = Symbolic.Swarm.CREF.TR.whisperRatchetBytes := by
    unfold whisperRatchetInfo Symbolic.Swarm.CREF.TR.whisperRatchetBytes
    rw [String.toUTF8_eq_toByteArray, ← String.ofList_toList (s := "WhisperRatchet"), String.toByteArray_ofList]; decide
  have hk2b := keyToBytes32_bytesToKey32_of_length_eq_32
  refine ⟨rfl, ?_, ?_⟩
  · change keyToBytes32 (rootKdf realPEParams.C.F (bytesToKey32 rkBytes) dhBytes).1 = _
    dsimp only [rootKdf]; rw [hF_eq, htake1, hk2b _ (CryptoVerification.LibsignalSpqrV1.length_hmacWith F _ _),
      hprk_eq, hdh_eq, List.nil_append, hwr,
      Symbolic.Swarm.CREF.CliPure.IniPure.gamma_tr_createChain_fst interp hEq S g, ← hrk]; rfl
  · change keyToBytes32 (rootKdf realPEParams.C.F (bytesToKey32 rkBytes) dhBytes).2 = _
    dsimp only [rootKdf]; rw [hF_eq, htake2, hk2b _ (CryptoVerification.LibsignalSpqrV1.length_hmacWith F _ _),
      hprk_eq, hdh_eq, List.nil_append, List.append_assoc, hwr,
      Symbolic.Swarm.CREF.TR.gamma_createChain_snd interp hEq S g, ← hrk]; rfl

private theorem canonical_and_ooo_of_initiateState {interp : ExternInterpretation} {ks : KeygenSetup}
    {X : UnreachedPqxdhPrimitives} {stA : PqParty} {b : PreKeyBundleFields}
    {tVec : List.Vector (BitVec 8) initiateTapeLen} {x : RecordExtras} {gSess : GhostState HwBytes}
    (hmatch : RealPrimsMatchKg interp)
    (hinit : initiateState X realPEParams stA.party stA.me b tVec = some (x, gSess)) :
    let recState := encodeRecordUnderExtras (fun _ => x) gSess
    let sess := pqSession x gSess
    slots_RecordCanonical_Q slots_NonEmptyV1Q recState sess ∧
    slots_RecordInScopeP ⟨some sess⟩ ∧ slots_RecordScopeP slots_NonEmptyV1Q ⟨some sess⟩ ∧
    recState = recordBytes (sessionToRecordRecPending sess) ∧ SpqrOooBounded (pqStateOf recState) := by
  intro recState sess
  have hreach := ReachablePqxdhSessionFor.initiate (aA := ks.aliceAddr) (aB := ks.bobAddr) X stA.party stA.me b tVec x gSess hinit
  have hlen31 := encodeRecordX_initiateState_lt_2pow31 hinit
  obtain ⟨_, hseeds, hrcLe, _, _, hrep, _, hts, _, habk, hkyb⟩ := reachPq_invFor hreach
  have hscope : slots_RecordScopeP slots_NonEmptyV1Q ⟨some sess⟩ := recordScopeP_of_encodeRecordX_length x gSess (by omega)
  have hinScope : slots_RecordInScopeP ⟨some sess⟩ := fun _ hs => by
    cases Option.some.inj hs
    refine ⟨hseeds, by dsimp [sess, pqSession]; unfold CryptoGames.LibsignalSession.maxReceiverChains at hrcLe; omega,
      fun k hk => by
        simp only [sess, pqSession_pendingKyberPreKey] at hk
        split at hk
        · have hkl := hkyb k hk; omega
        · cases hk⟩
  have hdeser : slots_DeserializeScopeP_Q slots_NonEmptyV1Q ⟨some sess⟩ :=
    ⟨⟨hinScope, hscope, fun _ hs => by
        cases Option.some.inj hs
        exact ⟨hrep.1, hrep.2, by dsimp [Session.Wf, sess, pqSession]; cases gSess.session.pendingPreKey <;> rfl,
          by simp only [sess, pqSession_aliceBaseKey]; omega⟩⟩,
      sess, rfl,
      ⟨hrcLe,
       (fun _ hp => by simp only [sess, pqSession_pendingPreKey] at hp; split at hp; cases Option.some.inj hp; exact hts; cases hp),
       (fun k hk => by simp only [sess, pqSession_pendingKyberPreKey] at hk; split at hk; exact hkyb k hk; cases hk),
       Or.inr (by simpa only [sess, pqSession_aliceBaseKey] using habk)⟩⟩
  have henc := encodeRecordX_eq_encodeRecord_pqSession x gSess
  have hcanon : slots_RecordCanonical_Q slots_NonEmptyV1Q recState sess :=
    ⟨henc, hdeser, pureBinCanonSession_of_deserializeScopeP_Q_any hdeser⟩
  refine ⟨hcanon, hinScope, hscope,
    by dsimp only [recState]; rw [henc, recordBytes_sessionToRecordRecPending_of_encodeRecord_lt sess (by rw [← henc]; omega)], ?_⟩
  rw [pqStateOf_of_pureRecordCanonical_Q hcanon]
  unfold initiateState at hinit
  rcases hik : initiateKeys (modelPrims X realPEParams) (initiateInput realPEParams stA.me b tVec) with _ | ⟨dk, hdr⟩
  · simp [hik] at hinit
  · rw [hik] at hinit; dsimp only [CryptoGames.LibsignalSession.initializeInitiatorSession, bind, Except.bind, pure, Except.pure] at hinit
    rcases hrc : rootCreateChain realPEParams.C (bytesToKey32 (ofU8 dk.rootKey)) ⟨b.spkPub⟩
        (KeyPair.generate realPEParams.C (bytesToKey32 ((tVec.toList.drop 160).take 32))).privateKey with _ | ⟨rk1, ck1⟩
    · simp [hrc] at hinit
    · rw [hrc] at hinit; rcases Prod.mk.inj (Option.some.inj hinit) with ⟨rfl, rfl⟩
      have hpqr_len : (ofU8 dk.pqrKey).length = 32 := by
        unfold initiateKeys at hik; simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, option_guard_eq_some_kg] at hik
        obtain ⟨⟨⟩, _, ⟨⟩, _, ⟨⟩, _, ⟨⟨ss, kemCt⟩, _, ⟨⟩, _, ⟨⟩, _, ⟨⟩, _, ⟨⟩, _, hdr_eq⟩⟩ := hik
        rw [← (Prod.mk.inj (Option.some.inj hdr_eq)).1]; exact (ofU8_hkdfDerive96_modelPrims X realPEParams _).2.2.2
      have hspqr_eq : (realOpaqueSem interp).init (ofU8 dk.pqrKey) [0#8] =
          Symbolic.Swarm.SHARED.SpqrBytes.spqrInitOf interp (ofU8 dk.pqrKey) [0#8] := by
        have hF : CryptoVerification.SignalSession.realCrypto.F = sha256CompressFunction interp := hmatch.1
        unfold realOpaqueSem DY.Libsignal.Composed.Refinement.Keygen.realSpqrInitKg
          Symbolic.Swarm.SHARED.SpqrBytes.spqrInitOf Symbolic.Swarm.SHARED.SpqrBytes.spqrInitB
        dsimp only; rw [hF]; rfl
      change SpqrOooBounded ((pqxdhSpqrSession realPEParams).init .a2b (bytesToKey32 (ofU8 dk.pqrKey)))
      rw [spqrPq_init_a2b_eq_realOpaqueSem (interp := interp) hpqr_len, hspqr_eq]
      exact (spqrOooBounded_spqrInitOf_a2b interp (ofU8 dk.pqrKey) (by omega)).1

private theorem initiateState_ok_aliceInitPendingKg
    {interp : ExternInterpretation} {ks : KeygenSetup} {accepted : List HwBytes}
    {stA : PqParty} {dA : DirectorySnapshot} {X : UnreachedPqxdhPrimitives} {b : PreKeyBundleFields}
    {tVec : List.Vector (BitVec 8) initiateTapeLen} {x : RecordExtras} {gSess : GhostState HwBytes}
    {g : Ghost} {tr_pre : ExecTrace} {spk pqpk : DY.Bytes} {opk : Option DY.Bytes} (hwf : KeygenSetupWF ks)
    (hcontracts : ExternContractsHoldKeygen interp) (hmatch : RealPrimsMatchKg interp)
    (hreach : tr_pre.Reachable reachability) (hA : PartyInvFor interp realPEParams ks accepted ks.alice stA dA)
    (hid_b : b.idPub.toList = pubBytes interp (keygenIkSec ks.coinsB))
    (hinit : initiateState X realPEParams stA.party stA.me b tVec = some (x, gSess))
    (hγ_ikA : gamma interp (realOpaqueSem interp) g (randTerm 0 32) = keygenIkSec ks.coinsA)
    (hγ_ikB : gamma interp (realOpaqueSem interp) g (dhPk (randTerm 5 32)) = pubBytes interp (keygenIkSec ks.coinsB))
    (hγ_spk : gamma interp (realOpaqueSem interp) g spk = b.spkPub.toList)
    (hγ_pqpk : gamma interp (realOpaqueSem interp) g pqpk = b.kpkPub.toList)
    (hγ_opk : opk.map (gamma interp (realOpaqueSem interp) g) = b.opk.map (fun p => p.2.toList))
    (hγ_ek : gamma interp (realOpaqueSem interp) g (randTerm tr_pre.length 32) = tVec.toList.take 32)
    (hγ_e : gamma interp (realOpaqueSem interp) g (randTerm (tr_pre.length + 1) 32) = (initiateKemCoins tVec).toList)
    (hγ_dhs : gamma interp (realOpaqueSem interp) g (randTerm (tr_pre.length + 2) 32) = (tVec.toList.drop 160).take 32) :
    let o := aliceOut tr_pre (randTerm 0 32) (dhPk (randTerm 5 32)) spk pqpk opk
    let tr' := aliceStartTrOfOut tr_pre ks.alice ks.bob o
    let recState := encodeRecordUnderExtras (fun _ => x) gSess
    AliceInitPendingKg interp ks (realOpaqueSem interp) g tr'
      (some (bundlePreKeyIdsKg (bundleBlob (publicBundleOf b)))) recState ∧
    RecordEntryInvKg interp (realOpaqueSem interp) g tr' ks.alice recState := by
  intro o tr' recState
  let S := realOpaqueSem interp
  let γ := gamma interp S g
  let dhs := (tVec.toList.drop 160).take 32
  let kp := keyPairOf realPEParams.C (vec32 dhs)
  let rc := sessionToRecordRecPending (pqSession x gSess)
  have hEq : ExternCryptoLawsHold interp := hcontracts.1
  obtain ⟨hcanon, hinScope, hscope, hrecBytes, _⟩ := canonical_and_ooo_of_initiateState (ks := ks) hmatch hinit
  have hme_A : stA.me = ⟨toByteVec 32 (keygenIkSec ks.coinsA), keygenRegId ks.coinsA⟩ := by
    simpa [coinsOfParty] using hA.me_eq
  have hikA_len : (keygenIkSec ks.coinsA).length = 32 := by
    have hc := hwf.2.2.2.2.1; unfold keygenCoinsLen at hc
    unfold keygenIkSec clamp DY.Libsignal.Refinement.slice
    simp only [List.drop_zero, List.length_take, hc, show 32 ≤ 452 + 352 * ks.nA by omega,
      Nat.min_eq_left, ↓reduceIte, List.length_mapIdx]
  have hvec_ikA := toByteVec_toList_of_len hikA_len
  have ht_len : tVec.toList.length = 192 := tVec.toList_length
  unfold initiateState at hinit
  rcases hik : initiateKeys (modelPrims X realPEParams) (initiateInput realPEParams stA.me b tVec) with _ | ⟨dk, hdr⟩
  · simp [hik] at hinit
  · rw [hik] at hinit
    dsimp only [CryptoGames.LibsignalSession.initializeInitiatorSession, bind, Except.bind, pure, Except.pure] at hinit
    rcases hrc : rootCreateChain realPEParams.C (bytesToKey32 (ofU8 dk.rootKey)) ⟨b.spkPub⟩
        (KeyPair.generate realPEParams.C (bytesToKey32 dhs)).privateKey with _ | ⟨rk1, ck1⟩
    · rw [hrc] at hinit; cases hinit
    · rw [hrc] at hinit; rcases Prod.mk.inj (Option.some.inj hinit) with ⟨hx_eq, hg_eq⟩
      have hik' := hik; unfold initiateKeys at hik'
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, option_guard_eq_some_kg] at hik'
      obtain ⟨⟨⟩, _, ⟨⟩, _, ⟨⟩, _, ⟨⟨ss, kemCt⟩, hkem, ⟨⟩, _, ⟨⟩, _, ⟨⟩, _, ⟨⟩, _, hdr_eq⟩⟩ := hik'
      rcases Prod.mk.inj (Option.some.inj hdr_eq) with ⟨hdk_eq, hhdr_eq⟩
      let M := modelPrims X realPEParams
      let inp := initiateInput realPEParams stA.me b tVec
      have hkem' : M.kemEncaps inp.bundle.pqspkB inp.kemCoins = some (ss, kemCt) := hkem
      dsimp only [M, modelPrims, CryptoVerification.E2E.blockLevelPrims, inp, initiateInput] at hkem'
      simp only [show ((vecU8 b.kpkPub).length == SignalPqxdh.kyberPkLen) = true by
        simp [vecU8, toU8, SignalPqxdh.kyberPkLen], ↓reduceIte] at hkem'
      change (match realPEParams.Q.encaps (u8Vec 1568 (vecU8 b.kpkPub)) (u8Vec 32 (vecU8 (initiateKemCoins tVec))) with
        | (ct, ss') => some (vecU8 ss', vecU8 ct)) = some (ss, kemCt) at hkem'
      rw [u8Vec_vecU8, u8Vec_vecU8] at hkem'
      rcases Prod.mk.inj (Option.some.inj
        (hkem' : some (vecU8 (realPEParams.Q.encaps b.kpkPub (initiateKemCoins tVec)).2,
          vecU8 (realPEParams.Q.encaps b.kpkPub (initiateKemCoins tVec)).1) = some (ss, kemCt))) with ⟨hss_eq, hct_eq⟩
      have henc_ag := hmatch.2.2.2.2.2.1 b.kpkPub (initiateKemCoins tVec)
      have hent_len : (initiateKemCoins tVec).toList.length = 32 := List.Vector.toList_length _
      have hct_eq_γ : (u8Vec 1568 hdr.kemCt).toList = γ o.ct := by
        rw [← hhdr_eq]; dsimp only; rw [← hct_eq, u8Vec_vecU8]
        dsimp only [γ, o, aliceOut, DY.Libsignal.PQXDH.aliceAgreement]
        rw [gamma_kemEncap_fst, show Symbolic.Swarm.COMPOSED.CompTrace.mkRand (tr_pre.length + 1) 32 =
          randTerm (tr_pre.length + 1) 32 from rfl, hγ_pqpk, hγ_e]; simp only [hent_len, ↓reduceIte]
        rw [henc_ag, Option.getD_some, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]; rfl
      have hss_eq_γ : ofU8 ss = γ (kemEncap pqpk (randTerm (tr_pre.length + 1) 32)).2 := by
        dsimp only [γ]; rw [← hss_eq, ofU8_vecU8, gamma_kemEncap_snd, hγ_pqpk, hγ_e]
        simp only [hent_len, ↓reduceIte]; rw [henc_ag, Option.getD_some, List.drop_left' (by simp)]; rfl
      have hpub_cl : ∀ (v : List.Vector (BitVec 8) 32) (t : DY.Bytes),
          v.toList = γ t → (realPEParams.C.pubKey (clampScalar v)).toList = γ (dhPk t) := fun v t hv => by
        have hpub := hmatch.2.2.2.2.1 (clampScalar v)
        rw [clampScalar_toList_eq_composedClamp, hv] at hpub
        dsimp only [γ]; rw [gamma_dhPk_kg]; unfold pubBytes; rw [hpub, Option.getD_some]; rfl
      have hek_eq_γ : (u8Vec 32 hdr.ekAPk).toList = γ o.ek := by
        rw [← hhdr_eq]; dsimp only [o, aliceOut]
        change (u8Vec 32 (vecU8 (realPEParams.C.pubKey (clampScalar (u8Vec 32 (toU8 (tVec.toList.take 32))))))).toList = _
        rw [u8Vec_vecU8]
        exact hpub_cl _ _ (by dsimp only [γ, S]; rw [u8Vec_toList_of_len (by simp [ht_len]), ofU8_toU8, ← hγ_ek]; rfl)
      have hdh_ek : ∀ (pkV : List.Vector (BitVec 8) 32) (pkT : DY.Bytes),
          γ pkT = pkV.toList →
          ofU8 (M.x25519 (toU8 (tVec.toList.take 32)) (vecU8 pkV)) = γ (agree pkT (randTerm tr_pre.length 32)) :=
        fun pkV pkT hpk => by
          dsimp only [γ, S] at hpk ⊢
          rw [ofU8_modelPrims_x25519_kg hmatch X (by simp [ht_len]) (by simp [vecU8]),
            ofU8_toU8, ofU8_vecU8, gamma_agree interp hEq, hγ_ek, hpk]
      have hdh1 : ofU8 (M.x25519 inp.ikASk inp.bundle.spkB) = γ (agree spk (randTerm 0 32)) := by
        have hcl_ikA : clamp (keygenIkSec ks.coinsA) = keygenIkSec ks.coinsA :=
          DY.Libsignal.Composed.Refinement.clamp_clamp _
        dsimp only [γ, S, inp, initiateInput]
        rw [hme_A, ofU8_modelPrims_x25519_kg hmatch X (by simp [vecU8]) (by simp [vecU8]),
          ofU8_vecU8, ofU8_vecU8, gamma_agree interp hEq, hγ_ikA, hγ_spk]
        unfold keyPairOf; dsimp only; rw [clampScalar_toList_eq_composedClamp, hvec_ikA, hcl_ikA, hcl_ikA]
      have hdh2 : ofU8 (M.x25519 inp.ekASk inp.bundle.ikB) =
          γ (agree (dhPk (randTerm 5 32)) (randTerm tr_pre.length 32)) :=
        hdh_ek b.idPub _ (hγ_ikB.trans hid_b.symm)
      have hdh3 : ofU8 (M.x25519 inp.ekASk inp.bundle.spkB) = γ (agree spk (randTerm tr_pre.length 32)) :=
        hdh_ek b.spkPub spk hγ_spk
      let ikm := pqxdhIkm (agree spk (randTerm 0 32))
        (agree (dhPk (randTerm 5 32)) (randTerm tr_pre.length 32))
        (agree spk (randTerm tr_pre.length 32)) (opk.map (agree · (randTerm tr_pre.length 32)))
        (kemEncap pqpk (randTerm (tr_pre.length + 1) 32)).2
      have hsec_eq : ofU8 (SignalPqxdh.buildSecrets (M.x25519 inp.ikASk inp.bundle.spkB)
            (M.x25519 inp.ekASk inp.bundle.ikB) (M.x25519 inp.ekASk inp.bundle.spkB)
            (inp.bundle.opkB?.map fun (_, opkPk) => M.x25519 inp.ekASk opkPk) ss) = γ ikm := by
        dsimp only [γ, S] at hdh1 hdh2 hdh3 hss_eq_γ ⊢
        dsimp only [ikm]; rw [gamma_pqxdhIkm, ← hdh1, ← hdh2, ← hdh3, ← hss_eq_γ]
        cases hopk_b : b.opk <;> cases opk <;> rw [hopk_b] at hγ_opk <;> try (simp at hγ_opk)
        · simp [SignalPqxdh.buildSecrets, pqxdhIkmBytes, inp, initiateInput, hopk_b, ofU8_append, ofU8_f_x25519_eq, List.append_assoc]
        · rename_i ik opkT; rcases ik with ⟨oid, okVec⟩
          have hd := hdh_ek okVec opkT hγ_opk; dsimp only [γ, S] at hd
          simp [SignalPqxdh.buildSecrets, pqxdhIkmBytes, inp, initiateInput, hopk_b, ofU8_append, ofU8_f_x25519_eq, hd, List.append_assoc]
      obtain ⟨hkdf_eq, hrk_l, hck_l, hpqr_l⟩ := ofU8_hkdfDerive96_modelPrims X realPEParams _
      rw [hdk_eq] at hkdf_eq hrk_l hck_l hpqr_l
      dsimp only [M, inp] at hsec_eq
      rw [hsec_eq, show realPEParams.C.F = sha256CompressFunction interp from hmatch.1] at hkdf_eq
      have hγ_kdf := gamma_pqxdhKdf interp S g ikm
      have hrk_bytes : ofU8 dk.rootKey = γ o.keys.rk := (congrArg Prod.fst hkdf_eq).trans hγ_kdf.1.symm
      have hck_bytes : ofU8 dk.chainKey = γ o.keys.ck := (congrArg (fun p => p.2.1) hkdf_eq).trans hγ_kdf.2.1.symm
      have hpqr_bytes : ofU8 dk.pqrKey = γ o.keys.pqr := (congrArg (fun p => p.2.2) hkdf_eq).trans hγ_kdf.2.2.symm
      have hdhs_len : dhs.length = 32 := by simp [dhs, ht_len]
      have hkp33_eq := keyPair_generate_bytesToKey32_eq_keyPairOf realPEParams.C hdhs_len
      have hsend_priv_γ : kp.privateKey.bytes.toList = clamp (γ (randTerm (tr_pre.length + 2) 32)) := by
        unfold kp keyPairOf; dsimp only [γ, S]
        rw [clampScalar_toList_eq_composedClamp, Proofs.libsignal.Hooks2.vec32_toList_of_length_32' _ hdhs_len, hγ_dhs]
      have hsend_pub_γ : kp.publicKey.bytes.toList = γ (dhPk (randTerm (tr_pre.length + 2) 32)) :=
        hpub_cl (vec32 dhs) _ (by dsimp only [γ, S]; rw [Proofs.libsignal.Hooks2.vec32_toList_of_length_32' _ hdhs_len, hγ_dhs])
      rw [hkp33_eq] at hrc
      obtain ⟨hck1_idx, hrk1_γ, hck1_γ⟩ :=
        rootCreateChain_eq_gamma_createChain_kg hEq hmatch hrk_bytes hrk_l hγ_spk.symm hsend_priv_γ hrc
      have hpqBytes_eq : (pqxdhSpqrSession realPEParams).init .a2b (bytesToKey32 (ofU8 dk.pqrKey)) =
          γ (DY.Spqr.spqrInit o.keys.pqr spqrA2B) := by
        dsimp only [γ, S]
        rw [spqrPq_init_a2b_eq_realOpaqueSem (interp := interp) hpqr_l, gamma_spqrInit, hpqr_bytes, gamma_spqrParams_a2b]
      have hour_ser : (⟨(keyPairOf realPEParams.C stA.me.idPriv).publicKey⟩ : IdentityKey).serialize =
          γ (serializedIk o.ikA) := by
        rw [hme_A]; dsimp only [γ, o, aliceOut]; rw [gamma_serializedIk]
        unfold IdentityKey.serialize PublicKey.serialize keyPairOf ecKey; dsimp only
        rw [hpub_cl (toByteVec 32 (keygenIkSec ks.coinsA)) _ (hvec_ikA.trans hγ_ikA.symm)]; rfl
      have htheir_ser : (⟨⟨b.idPub⟩⟩ : IdentityKey).serialize = γ (serializedIk o.ikB) := by
        dsimp only [γ, o, aliceOut]; rw [gamma_serializedIk, hγ_ikB]
        unfold IdentityKey.serialize PublicKey.serialize ecKey; rw [hid_b]; rfl
      have hsess_eq : pqSession x gSess = aliceInitiatedSessionV1
            ⟨(keyPairOf realPEParams.C stA.me.idPriv).publicKey⟩ ⟨⟨b.idPub⟩⟩ ⟨b.spkPub⟩
            ⟨u8Vec 32 hdr.ekAPk⟩ rk1 (bytesToKey32 (ofU8 dk.chainKey)) kp ck1
            (b.opk.map Prod.fst) b.spkId b.kpkId b.regId (keygenRegId ks.coinsA)
            (kyberKey (γ o.ct)) (γ (DY.Spqr.spqrInit o.keys.pqr spqrA2B)) := by
        subst hx_eq hg_eq; rw [hkp33_eq, hpqBytes_eq]
        have hregA : stA.me.regId = keygenRegId ks.coinsA := by rw [hme_A]
        unfold pqSession aliceInitiatedSessionV1 aliceInitiatedStateV1 initiatorRecordExtras
        simp [kp, SessionState.new, SessionState.addReceiverChain, SessionState.setSenderChain,
          SessionState.setUnacknowledgedPreKeyMessage, CryptoGames.LibsignalSession.currentVersion,
          CryptoGames.LibsignalSession.maxReceiverChains, hregA, CryptoVerification.E2E.kyberKey, kyberKey, hct_eq_γ]
      have hstRel : StateRel interp S g (aliceStartState tr_pre ks.bob o) rc := by
        unfold rc; rw [hsess_eq]; refine ⟨rfl, ?_⟩
        unfold sessionToRecordRecPending eraseSkipped eraseUnmodelled sessionOf sessionToSessionRec
          senderChainToChainRec receiverChainToChainRec aliceInitiatedSessionV1 aliceInitiatedStateV1 aliceStartState
        simp only [Option.map_some, Option.getD_some, List.map_cons, List.map_nil]
        have hpub_ser : kp.publicKey.serialize =
            serializedKey ((interp DY.Libsignal.Refinement.x25519PublicKeySymbol
              [clamp (γ (randTerm (tr_pre.length + 2) 32))]).getD []) := by
          change 0x05#8 :: _ = _; rw [hsend_pub_γ]; dsimp only [γ, S]; rw [gamma_dhPk_kg]; rfl
        have hck0_γ : keyToBytes32 (bytesToKey32 (ofU8 dk.chainKey)) = γ o.keys.ck := by
          rw [keyToBytes32_bytesToKey32_of_length_eq_32 _ hck_l, hck_bytes]
        have hspk_ser : (⟨b.spkPub⟩ : PublicKey).serialize = serializedKey (γ o.spk) := by
          unfold PublicKey.serialize serializedKey ecKey; dsimp only [γ, o, aliceOut]; rw [hγ_spk]; rfl
        rw [hour_ser, htheir_ser]; dsimp only [γ]
        rw [gamma_serializedIk, gamma_serializedIk, serializedKey_drop1_ecKey, serializedKey_drop1_ecKey,
          hrk1_γ, hpub_ser, hsend_priv_γ, hck1_idx, hck1_γ, hspk_ser, hck0_γ]; rfl
      have hks_tr : TRKeyShape interp S g (aliceStartState tr_pre ks.bob o) :=
        ⟨by dsimp only [aliceStartState]; rw [hγ_dhs, hdhs_len],
         (length_gamma_createChain interp S g o.keys.rk o.spk (randTerm (tr_pre.length + 2) 32)).2,
         by dsimp only [aliceStartState]; rw [gamma_serializedIk]; rfl,
         by dsimp only [aliceStartState]; rw [gamma_serializedIk]; rfl⟩
      have hmk_nil : ∀ c ∈ rc.current.receiverChains, c.messageKeys = [] := fun c hc => by
        unfold rc at hc; rw [hsess_eq] at hc
        simp only [sessionToRecordRecPending, aliceInitiatedSessionV1, aliceInitiatedStateV1,
          sessionToSessionRec, receiverChainToChainRec, List.map_cons, List.map_nil, List.mem_singleton] at hc
        subst hc; rfl
      have hrc_nd : (rc.current.receiverChains.map ChainRec.senderRatchetKey).Nodup := by
        unfold rc; rw [hsess_eq]; simp [sessionToRecordRecPending, aliceInitiatedSessionV1,
          aliceInitiatedStateV1, sessionToSessionRec, receiverChainToChainRec]
      have hgetSt := getLocalState_aliceStartTrOfOut tr_pre ks.alice ks.bob o
      have hcurSt := isCurrentSnapshot_aliceStartTrOfOut tr_pre ks.alice ks.bob o
      exact
        ⟨⟨pqSession x gSess, ⟨kp, ck1⟩, ⟨⟨b.idPub⟩⟩,
          { preKeyId := b.opk.map Prod.fst, signedPreKeyId := b.spkId, baseKey := ⟨u8Vec 32 hdr.ekAPk⟩, timestamp := 0#64 },
          { preKeyId := b.kpkId, ciphertext := kyberKey (γ o.ct) },
          aliceStartState tr_pre ks.bob o, tr_pre.length + 8, tr_pre.length + 3, tr_pre.length + 4, o.ek, o.ct,
          hcanon, hinScope, hscope, hgetSt, hcurSt, rfl, rfl,
          getMessageSentAt_ek_aliceStartTrOfOut tr_pre ks.alice ks.bob o,
          getMessageSentAt_ct_aliceStartTrOfOut tr_pre ks.alice ks.bob o,
          pendingPreKey_iniAliceStartTr (handshakeSessionValid_reachable hreach) ks.alice ks.bob o,
          congrArg some (bundleBlob_publicBundleOf_all b).1, by rw [hsess_eq]; rfl, by rw [hsess_eq]; rfl,
          by rw [hsess_eq]; rfl, by rw [hsess_eq]; exact hour_ser, by rw [hsess_eq]; rfl, htheir_ser,
          by rw [hsess_eq]; rfl, hsend_pub_γ, hck1_γ, hck1_idx, by rw [hsess_eq]; rfl, rfl,
          by unfold PublicKey.serialize ecKey; rw [hek_eq_γ]; rfl,
          by rw [hsess_eq]; rfl, rfl, by rw [hsess_eq]; rfl, ⟨rc, hrecBytes, hstRel, hks_tr, hmk_nil, hrc_nd⟩⟩,
         ⟨rc, aliceStartState tr_pre ks.bob o, tr_pre.length + 8, Or.inl hrecBytes, hgetSt, hcurSt, hstRel,
          (fun c hc k hk => by rw [hmk_nil c hc] at hk; cases hk), hks_tr, hrc_nd,
          (fun c hc => by rw [hmk_nil c hc]; simp), (fun c hc k hk => by rw [hmk_nil c hc] at hk; cases hk)⟩⟩

/-! ## 3. `Step.aliceStart` Mechanics & `StepInvAtKg` Preservation -/

private theorem step_aliceStart_ok_inv {tr : ExecTrace} {a b : Participant} {idS regB : Nat} {bh : BundleHandles}
    (hok : (Step.aliceStart a b idS regB bh).ok tr = true) :
    ∃ (ikA ikB vkB spk spkSig pqpk pqpkSig : DY.Bytes) (opk : Option DY.Bytes) (honest : Bool),
      PQXDHStoredAt tr a { kind := .identity, sk := ikA } idS ∧
      tr.EventLoggedAt (PQXDHEvent.IdentityRegistered b ikB vkB honest) regB ∧
      NetMsgAt spk bh.spk tr ∧ NetMsgAt spkSig bh.spkSig tr ∧
      NetMsgAt pqpk bh.pqpk tr ∧ NetMsgAt pqpkSig bh.pqpkSig tr ∧
      ((bh.opk = none ∧ opk = none) ∨ (∃ idx u, bh.opk = some idx ∧ opk = some u ∧ NetMsgAt u idx tr)) ∧
      (Step.aliceStart a b idS regB bh).next tr = aliceStartTrOfOut tr a b (aliceOut tr ikA ikB spk pqpk opk) := by
  have hnext_mv : (Step.aliceStart a b idS regB bh).next tr =
      (DY.Libsignal.Composed.Refinement.Move.aliceStart a b idS regB bh 35).next tr := by
    unfold Step.next Step.toInput DY.Libsignal.Composed.Refinement.Move.next DY.Libsignal.Composed.Refinement.Move.act
    dsimp only; rw [stepIn_next DY.Libsignal.Composed.aliceStart.reachability (a, b, idS, regB, bh) tr, run_bind]
    dsimp only [DY.Libsignal.Composed.aliceStart.reachability, make]
    cases ((DY.Libsignal.Composed.aliceStart a b idS regB bh).run tr).1 <;> simp [run_pure]
  have hok' : ((DY.Libsignal.Composed.aliceStart a b idS regB bh).run tr).1.isSome = true := by
    unfold Step.ok Step.toInput at hok; dsimp only at hok
    rwa [stepIn_ok DY.Libsignal.Composed.aliceStart.reachability (a, b, idS, regB, bh) tr] at hok
  have hlen_ge : tr.length + 4 ≤ ((Step.aliceStart a b idS regB bh).next tr).length := by
    rw [hnext_mv, b5_aliceStart_next]
    sym_zeta_simp [DY.Libsignal.Composed.aliceStart_eq_inline] at hok' ⊢
    rw [run_bind_fst] at hok'
    rw [run_bind_snd]
    rcases h1 : ((aliceHandshake a b idS regB bh).run tr).1 with _ | o
    · simp [h1] at hok'
    · have hle := DY.Trace.length_le _ _ ((aliceHandshake a b idS regB bh).run tr).2.property
      simp only [DY.Libsignal.TripleRatchet.traceLength, DY.Random.genRand_eq_1, DY.Network.sendMessage_eq_1,
        logEvent_eq_1, storeLocalState_eq_1, storeGlobalState_eq_1, DY.appendEntry_eq_1, run_bind,
        run_mk, run_pure, append_eq_1, length_eq_2, Nat.add_assoc]; omega
  have hcases := aliceStart_next_cases a b idS regB bh 35 tr
  rw [← hnext_mv] at hcases
  rcases hcases with h_id | h_rnd |
    ⟨ikA, ikB, vkB, spk, spkSig, pqpk, pqpkSig, opk, honest, hstA, hregB, hspk, hspkSig, hpq, hpqSig, hopk, hnext⟩
  · rw [h_id] at hlen_ge; omega
  · rw [h_rnd] at hlen_ge; simp only [append_eq_1, length_eq_2] at hlen_ge; omega
  · exact ⟨ikA, ikB, vkB, spk, spkSig, pqpk, pqpkSig, opk, honest, hstA, hregB, hspk, hspkSig, hpq, hpqSig, hopk, hnext⟩

private theorem stepView_aliceStart_of_next {tr : ExecTrace} {a b : Participant}
    {idS regB : Nat} {bh : BundleHandles} {o : AliceHandshakeOut} {wrapped : Bool}
    (hok : (Step.aliceStart a b idS regB bh).ok tr = true)
    (hnext : (Step.aliceStart a b idS regB bh).next tr = aliceStartTrOfOut tr a b o) :
    stepView (Step.aliceStart a b idS regB bh) tr wrapped =
      ⟨.recv, received tr ([bh.spk, bh.spkSig, bh.pqpk, bh.pqpkSig] ++ bh.opk.toList), .bundle, none⟩ ::
        (rngEntry (randTerm tr.length 32) :: kyberCoinEntries (randTerm (tr.length + 1) 32) ++
          [{ rngEntry (randTerm (tr.length + 2) 32) with anchor := some (tr.length + 5) }]) := by
  unfold stepView; rw [hok, hnext]
  simp only [↓reduceIte, exposures_aliceStartTrOfOut, List.append_nil]
  unfold aliceVis; rw [newRandoms_aliceStartTrOfOut, eventIdx_isAliceDone_aliceStartTrOfOut]; rfl

private theorem aliceStart_draws_pin {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ts : Nat} {tVec : List.Vector (BitVec 8) initiateTapeLen}
    (hdraws : DrawsMatchKeygen interp kemKeyGen ks S g
      (rngEntry (randTerm ts 32) :: kyberCoinEntries (randTerm (ts + 1) 32) ++
        [{ rngEntry (randTerm (ts + 2) 32) with anchor := some (ts + 5) }]) tVec.toList)
    (hlen0 : (g.σ ts 32).length = 32) (hlen2 : (g.σ (ts + 2) 32).length = 32) :
    gamma interp S g (randTerm ts 32) = tVec.toList.take 32 ∧
    gamma interp S g (randTerm (ts + 1) 32) = (initiateKemCoins tVec).toList ∧
    gamma interp S g (randTerm (ts + 2) 32) = (tVec.toList.drop 160).take 32 := by
  let γ := gamma interp S g
  obtain ⟨pieces, _, ⟨suf, hsuf⟩, hF⟩ := hdraws
  have hlen_p : pieces.length = 34 := hF.length_eq.trans (by simp [kyberCoinEntries])
  have hget : ∀ i (hi : i < 34), BytesMatchEntryKeygen interp kemKeyGen ks S g .rng pieces[i]
      (rngEntry (randTerm ts 32) :: kyberCoinEntries (randTerm (ts + 1) 32) ++
        [{ rngEntry (randTerm (ts + 2) 32) with anchor := some (ts + 5) }])[i] :=
    fun i hi => (List.forall₂_iff_get.mp hF).2 i (by omega) (by simp [kyberCoinEntries]; omega)
  have hp0 : pieces[0] = γ (randTerm ts 32) := by
    simpa [rngEntry] using (hget 0 (by omega)).2.symm
  have hp0_len : pieces[0].length = 32 := by rw [hp0]; dsimp only [γ]; rw [gamma_randTerm_pos _ _ _ ts 32 (by decide), hlen0]
  have hp_mid : ∀ j (hj : j < 32), pieces[j + 1].length = 4 ∧ (γ (randTerm (ts + 1) 32)).length = 32 ∧
      pieces[j + 1].head? = (γ (randTerm (ts + 1) 32))[j]? := fun j hj => by
    have hmj := (hget (j + 1) (by omega)).2; simp only [List.cons_append, List.getElem_cons_succ] at hmj
    rw [List.getElem_append_left (by simp [kyberCoinEntries]; omega)] at hmj
    simp only [kyberCoinEntries, List.getElem_map, List.getElem_range] at hmj
    obtain ⟨hl4, t, ht, htlen, hhd⟩ := hmj; cases (List.cons.inj ht).1; exact ⟨hl4, htlen, hhd⟩
  have hp33 : pieces[33] = γ (randTerm (ts + 2) 32) := by
    have h33 := (hget 33 (by omega)).2; simp only [List.cons_append, List.getElem_cons_succ] at h33
    rw [List.getElem_append_right (by simp [kyberCoinEntries])] at h33
    simpa [kyberCoinEntries, rngEntry] using h33.symm
  have hp33_len : pieces[33].length = 32 := by rw [hp33]; dsimp only [γ]; rw [gamma_randTerm_pos _ _ _ (ts + 2) 32 (by decide), hlen2]
  let ps := (pieces.drop 1).take 32
  have hsplit : pieces = [pieces[0]] ++ ps ++ [pieces[33]] := by
    refine List.ext_getElem (by simp [ps, hlen_p]) fun i hi1 _ => ?_
    rcases i with _ | j
    · simp
    · by_cases hj : j < 32
      · simp [ps, List.getElem_append_left, hj, hlen_p]
      · have hj32 : j = 32 := by omega
        subst hj32; simp [ps, List.getElem_append_right, hlen_p]
  have hsum_get : ∀ k (hk : k ≤ 32), ((pieces.drop 1).take k).flatten.length = 4 * k ∧
      ∀ j (hj : j < k), ((pieces.drop 1).take k).flatten[4 * j]? = (pieces[j + 1]'(by omega))[0]? := by
    intro k; induction k with
    | zero => intro _; exact ⟨by simp, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hk; obtain ⟨hlen_k, hget_k⟩ := ih (by omega)
      have htk := List.take_succ_eq_append_getElem (l := pieces.drop 1) (i := k) (by simp [hlen_p]; omega)
      have h4 : (pieces[1 + k]'(by omega)).length = 4 := by simpa [Nat.add_comm] using (hp_mid k (by omega)).1
      refine ⟨by rw [htk, List.flatten_append, List.flatten_singleton, List.length_append, hlen_k, List.getElem_drop]; omega,
        fun j hj => ?_⟩
      rw [htk, List.flatten_append, List.flatten_singleton]
      by_cases hjk : j < k
      · rw [List.getElem?_append_left (by omega)]; exact hget_k j hjk
      · have hjeq : j = k := by omega
        subst hjeq; rw [List.getElem?_append_right (by omega), hlen_k, Nat.sub_self, List.getElem_drop]; simp only [Nat.add_comm 1 j]
  have hmid_len : ps.flatten.length = 128 := (hsum_get 32 (Nat.le_refl 32)).1
  have hmid_get := (hsum_get 32 (Nat.le_refl 32)).2
  have hflat_len : pieces.flatten.length = 192 := by
    conv => lhs; rw [hsplit]
    simp only [List.flatten_append, List.flatten_singleton, List.length_append, hp0_len, hmid_len, hp33_len]
  have hsuf_nil : suf = [] := List.eq_nil_of_length_eq_zero (by
    have hl := congrArg List.length hsuf; rw [List.length_append, hflat_len, tVec.toList_length] at hl; unfold initiateTapeLen at hl; omega)
  have hsplit_flat : tVec.toList = pieces[0] ++ ps.flatten ++ pieces[33] := by
    have hf := congrArg List.flatten hsplit
    rw [← (by simpa [hsuf_nil] using hsuf : pieces.flatten = tVec.toList), hf]; simp
  refine ⟨hp0.symm.trans (by rw [hsplit_flat, List.append_assoc, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]),
    ?_, hp33.symm.trans (by
      rw [hsplit_flat, List.append_assoc, List.drop_append, hp0_len, List.drop_eq_nil_of_le (by omega), List.nil_append,
        show 160 - 32 = 128 from rfl, List.drop_append, hmid_len, List.drop_eq_nil_of_le (by omega),
        List.nil_append, Nat.sub_self, List.drop_zero, List.take_of_length_le (by omega)])⟩
  have hlen_e : (gamma interp S g (randTerm (ts + 1) 32)).length = 32 := (hp_mid 0 (by decide)).2.1
  refine List.ext_getElem? fun j => ?_
  by_cases hj : j < 32
  · rw [← (hp_mid j hj).2.2, List.head?_eq_getElem?, ← hmid_get j hj]
    have ht_idx : tVec.toList[32 + 4 * j]? = ps.flatten[4 * j]? := by
      rw [hsplit_flat, List.append_assoc, List.getElem?_append_right (by omega), hp0_len, Nat.add_sub_cancel_left,
        List.getElem?_append_left (by omega)]
    rw [← ht_idx, List.getElem?_eq_getElem (by rw [tVec.toList_length]; unfold initiateTapeLen; omega)]
    unfold initiateKemCoins; simp only [List.Vector.toList_ofFn, List.getElem?_ofFn, hj, ↓reduceDIte, Option.some.injEq]
    exact (List.Vector.get_eq_get_toList tVec ⟨32 + 4 * j, by unfold initiateTapeLen; omega⟩).symm
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by rw [List.Vector.toList_length]; omega)]

private theorem pqEv_summary_aliceStartTrOfOut (tr : ExecTrace) (a b : Participant)
    (o : AliceHandshakeOut) (p : Participant) (pk : DY.Bytes) :
    bobDoneLrBaseKeysKg (aliceStartTrOfOut tr a b o) = bobDoneLrBaseKeysKg tr ∧
    bobDonePqPksKg (aliceStartTrOfOut tr a b o) = bobDonePqPksKg tr ∧
    opkUsedB (aliceStartTrOfOut tr a b o) p pk = opkUsedB tr p pk := by
  have h1 := fun {E : Type} [ExecTraceTypes.Has E] (t : ExecTrace) (x : E)
      (hp : (TraceEntryHas.proj (TraceEntryHas.inj x : ExecTrace.Entry) : Option Symbolic.Proofs.Keygen.SlotCommon.PqEvEntry) = none) =>
    pqEvents_append_nonPQ t x hp
  have h2 := fun t => pqEvents_append_pqEv t (.AliceDone a b o.ikA o.ikB o.spk o.pqpk o.opk o.ek o.ct o.keys)
  unfold aliceStartTrOfOut; dsimp only
  refine ⟨by repeat first | rw [(h1 _ _ rfl).1] | rw [(h2 _).1, List.append_nil],
    by repeat first | rw [(h1 _ _ rfl).2.1] | rw [(h2 _).2.1, List.append_nil],
    by repeat first | rw [(h1 _ _ rfl).2.2] | rw [(h2 _).2.2, Bool.or_false]⟩

private theorem stepInvAtKg_snoc_aliceStart {interp : ExternInterpretation} {ks : KeygenSetup} {t t' : CliTurnKg}
    {evs : List CliEventKg} {accepted : List HwBytes} {g : Ghost} {ss_pre : List Step} {idS regB : Nat}
    {bh : BundleHandles} {ev : RunEvent} {peer : Address} {dir : String} {stA : PqParty} {dA : DirectorySnapshot}
    {X : UnreachedPqxdhPrimitives} {b : PreKeyBundleFields} {tVec : List.Vector (BitVec 8) initiateTapeLen}
    {x : RecordExtras} {gSess : GhostState HwBytes} {spk pqpk : DY.Bytes} {opk : Option DY.Bytes}
    (hwf : KeygenSetupWF ks) (hcontracts : ExternContractsHoldKeygen interp) (hmatch : RealPrimsMatchKg interp)
    (hreach : (runTraceN ks ss_pre).Reachable reachability)
    (hA : PartyInvFor interp realPEParams ks accepted ks.alice stA dA)
    (hid_b : b.idPub.toList = pubBytes interp (keygenIkSec ks.coinsB))
    (hspk_b : b.spkPub.toList = pubBytes interp (keygenSpkSec ks.coinsB))
    (hinit : initiateState X realPEParams stA.party stA.me b tVec = some (x, gSess))
    (hcmd : ev.cmd = .init peer dir) (hexit : ev.exit = some (0, []))
    (hinp : ev.input = bundleBlob (publicBundleOf b))
    (hrec_A : t'.records ks ks.alice = some (encodeRecordUnderExtras (fun _ => x) gSess))
    (hrec_other : ∀ p, p ≠ ks.alice → t'.records ks p = t.records ks p)
    (hdir_bob : t'.dirs ks.bob = t.dirs ks.bob) (hbobOff : t'.bobOff = t.bobOff) (hsent : t'.sent = t.sent)
    (hnext : (Step.aliceStart ks.alice ks.bob idS regB bh).next (runTraceN ks ss_pre) =
      aliceStartTrOfOut (runTraceN ks ss_pre) ks.alice ks.bob (aliceOut (runTraceN ks ss_pre) (randTerm 0 32)
          (dhPk (randTerm 5 32)) spk pqpk opk))
    (hγ_ikA : gamma interp (realOpaqueSem interp) g (randTerm 0 32) = keygenIkSec ks.coinsA)
    (hγ_ikB : gamma interp (realOpaqueSem interp) g (dhPk (randTerm 5 32)) = pubBytes interp (keygenIkSec ks.coinsB))
    (hγ_spk : gamma interp (realOpaqueSem interp) g spk = b.spkPub.toList)
    (hγ_pqpk : gamma interp (realOpaqueSem interp) g pqpk = b.kpkPub.toList)
    (hγ_opk : opk.map (gamma interp (realOpaqueSem interp) g) = b.opk.map (fun p => p.2.toList))
    (hγ_ek : gamma interp (realOpaqueSem interp) g (randTerm (runTraceN ks ss_pre).length 32) = tVec.toList.take 32)
    (hγ_e : gamma interp (realOpaqueSem interp) g (randTerm ((runTraceN ks ss_pre).length + 1) 32) = (initiateKemCoins tVec).toList)
    (hγ_dhs : gamma interp (realOpaqueSem interp) g (randTerm ((runTraceN ks ss_pre).length + 2) 32) = (tVec.toList.drop 160).take 32)
    (hi : StepInvAtKg interp ks (realOpaqueSem interp) g ss_pre t evs accepted) :
    StepInvAtKg interp ks (realOpaqueSem interp) g (ss_pre ++ [.aliceStart ks.alice ks.bob idS regB bh]) t' (evs ++ [.run ev]) accepted := by
  let tr := runTraceN ks ss_pre
  let o := aliceOut tr (randTerm 0 32) (dhPk (randTerm 5 32)) spk pqpk opk
  let tr' := aliceStartTrOfOut tr ks.alice ks.bob o
  have htr'_eq : runTraceN ks (ss_pre ++ [.aliceStart ks.alice ks.bob idS regB bh]) = tr' := by
    unfold runTraceN; rw [runSteps_append, runSteps, runSteps]; exact hnext
  have hle_tr : tr ≤ tr' := by rw [← htr'_eq]; unfold runTraceN; rw [runSteps_append]; exact runSteps_le _ _
  have hids : finalInitIdsKg (evs ++ [.run ev]) = some (bundlePreKeyIdsKg (bundleBlob (publicBundleOf b))) := by
    rw [finalInitIdsKg_snoc_run, nextBundleIdsOfEventKg_of_exit0 _ hexit]; unfold nextBundleIdsKg; rw [hcmd, hinp]
  obtain ⟨hpending, hrecInv_A⟩ := initiateState_ok_aliceInitPendingKg hwf hcontracts hmatch hreach hA hid_b hinit
    hγ_ikA hγ_ikB hγ_spk hγ_pqpk hγ_opk hγ_ek hγ_e hγ_dhs
  have hreach' : tr'.Reachable reachability := by
    rw [show tr' = (Step.aliceStart ks.alice ks.bob idS regB bh).next tr from hnext.symm]
    exact Trace.Reachable.Step (Step.aliceStart ks.alice ks.bob idS regB bh).toInput
      (stepIn_preCond_of DY.Libsignal.Composed.aliceStart.reachability (ks.alice, ks.bob, idS, regB, bh) tr trivial) hreach
  have h8 : (tr'.at? (tr.length + 8) : Option TrStE) = some ⟨⟨ks.alice, aliceStartState tr ks.bob o⟩⟩ :=
    at?_eq_some_of_getLocalState_some (getLocalState_aliceStartTrOfOut tr ks.alice ks.bob o)
  have hnone_lt8 : ∀ k, tr.length ≤ k → k < tr.length + 8 → (tr'.at? k : Option TrStE) = none := fun k hk1 hk2 => by
    have hl : ∀ {E : Type} [ExecTraceTypes.Has E] (t : ExecTrace) (x : E), (t.append x).length = t.length + 1 :=
      fun _ _ => by simp [append_eq_1, length_eq_2]
    have hself : ∀ {E : Type} [ExecTraceTypes.Has E] (t : ExecTrace) (e : E) (n : Nat),
        n = t.length → (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option TrStE) = none →
        ((t.append e).at? n : Option TrStE) = none := fun t e n hn hp => by
      subst hn; rw [Symbolic.Proofs.DyWP.ComposedWP.at?_append_self_proj, hp]
    unfold tr' aliceStartTrOfOut; dsimp only; rw [at?_append_of_lt _ _ (by simp [hl]; omega)]
    rcases (show k = tr.length ∨ k = tr.length + 1 ∨ k = tr.length + 2 ∨ k = tr.length + 3 ∨
        k = tr.length + 4 ∨ k = tr.length + 5 ∨ k = tr.length + 6 ∨ k = tr.length + 7 by omega)
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · repeat (rw [at?_append_of_lt _ _ (by simp only [hl]; omega)])
        exact hself _ _ _ (by simp only [hl]) rfl
  have hlen_tr' : tr'.length = tr.length + 9 := Symbolic.Swarm.CREF.length_aliceStartTrOfOut tr ks.alice ks.bob o
  have hat_cases : ∀ idx p st, (tr'.at? idx : Option TrStE) = some ⟨⟨p, st⟩⟩ →
      (idx < tr.length ∧ (tr.at? idx : Option TrStE) = some ⟨⟨p, st⟩⟩) ∨
      (idx = tr.length + 8 ∧ p = ks.alice ∧ st = aliceStartState tr ks.bob o) := fun idx p st hat => by
    by_cases hlt : idx < tr.length
    · exact Or.inl ⟨hlt, by rwa [at?_eq_of_le_lt (E := TrStE) hle_tr hlt] at hat⟩
    · have := lt_length_of_at?_some hat
      by_cases h8_eq : idx = tr.length + 8
      · subst h8_eq; rw [h8] at hat; injection hat with h1; injection h1 with h2; cases h2
        exact Or.inr ⟨rfl, rfl, rfl⟩
      · rw [hnone_lt8 idx (by omega) (by omega)] at hat; cases hat
  have hroles' : RoleSnapshotsKg ks tr' := fun p st idx hat =>
    (hat_cases idx p st hat).elim (fun ⟨_, h0⟩ => hi.roles p st idx h0)
      (fun ⟨_, hp, hs⟩ => by subst hp hs; simp [aliceStartState])
  have hrec_eq_tr' : ∀ st : TRState, st ∈ availableStatesKeygen ks tr' →
      st ∈ availableStatesKeygen ks tr ∨ st = aliceStartState tr ks.bob o :=
    mem_availableStatesKeygen_of_cases fun idx p st₀ hat =>
      (hat_cases idx p st₀ hat).elim (fun ⟨_, h0⟩ => Or.inl h0) (fun ⟨_, _, hs⟩ => Or.inr hs)
  refine
    { recInv := fun p rec_b hp => by
        rw [htr'_eq]
        by_cases hpa : p = ks.alice
        · subst hpa; rw [hrec_A, Option.some.injEq] at hp; subst hp; exact ⟨Or.inl rfl, hrecInv_A⟩
        · rw [hrec_other p hpa] at hp; obtain ⟨hpab, ⟨rec, st, sidx, hrb, hget, hcur, hsr, hsk, hks, hnd1, hnd2, hlt⟩⟩ := hi.recInv p rec_b hp
          have hpb := hpab.resolve_left hpa; subst hpb
          have hfr := b2Frame_aliceStartTrOfOut tr ks.alice ks.bob o
          exact ⟨Or.inr rfl, rec, st, sidx, hrb, b2Frame_getLocalState hfr hget,
            b2Frame_isCurrentSnapshot hfr hwf.1.symm hget hcur, hsr,
            fun c hc k hk =>
              let ⟨pk, rIdx, src, i_ev, seed, hev, hnotSk, hnotRc, hseed, hpk, hfind⟩ := hsk c hc k hk
              ⟨pk, rIdx, src, i_ev, seed, b2Frame_eventLoggedAt hfr hev, b2Frame_skippedKeyUsedB hfr hnotSk,
                b2Frame_receiverKeyUsedB hfr hwf.1.symm hnotRc, hseed, hpk, hfind⟩, hks, hnd1, hnd2, hlt⟩
      recCanon := fun p rec_b hp => by
        rw [htr'_eq, hids]
        by_cases hpa : p = ks.alice
        · subst hpa; rw [hrec_A, Option.some.injEq] at hp; subst hp; exact Or.inr (Or.inl ⟨rfl, hpending⟩)
        · rw [hrec_other p hpa] at hp
          rcases hi.recCanon p rec_b hp with h1 | ⟨hpa', _⟩ | h3
          · refine Or.inl ⟨h1.1, fun st stateIdx hget _ => ?_⟩
            have hat' := at?_eq_some_of_getLocalState_some hget
            exact pendingPreKey_eq_none_of_initiator_false (handshakeSessionValid_reachable hreach') hat'
              (by simpa [hpa] using hroles' p st stateIdx hat')
          · exact absurd hpa' hpa
          · exact Or.inr (Or.inr h3)
      pkTrack := by
        rw [htr'_eq]
        have hsum := fun p pk => pqEv_summary_aliceStartTrOfOut tr ks.alice ks.bob o p pk
        exact
          { lr_baseKeys_iff := fun bk => by rw [(hsum ks.bob (randTerm 0 32)).1]; exact hi.pkTrack.lr_baseKeys_iff bk
            ot_kyber_fresh_of_unused := fun stB hB' kidx hk hmem => by
              rw [(hsum ks.bob (randTerm 0 32)).2.1]; rw [hbobOff, hdir_bob] at hB'
              exact hi.pkTrack.ot_kyber_fresh_of_unused stB hB' kidx hk hmem
            bob_opk_unused_of_present := fun stB hB' oidx ho hmem => by
              rw [(hsum ..).2.2]; rw [hbobOff, hdir_bob] at hB'
              exact hi.pkTrack.bob_opk_unused_of_present stB hB' oidx ho hmem
            alice_opk_unused := fun opk' => by rw [(hsum ..).2.2]; exact hi.pkTrack.alice_opk_unused opk' }
      bobBaseKey := fun rr hrr stateIdx st hget hcur => by
        rw [htr'_eq] at hget hcur ⊢; rw [hrec_other ks.bob hwf.1.symm] at hrr
        rcases hat_cases stateIdx ks.bob st (at?_eq_some_of_getLocalState_some hget) with ⟨hlt_idx, hat₀⟩ | ⟨_, hpa, _⟩
        · obtain ⟨ek, hek, hbk⟩ := hi.bobBaseKey rr hrr stateIdx st (by rw [getLocalState_tr_fst, hat₀]; simp)
            (isCurrentSnapshot_of_le hle_tr hlt_idx hcur)
          exact ⟨ek, mem_sessionBaseKeys_of_le hle_tr hek, hbk⟩
        · exact absurd hpa.symm hwf.1
      nsBound := by rw [htr'_eq, hsent]; exact b2NsInv_aliceStartTrOfOut ks.alice ks.bob o hi.nsBound
      chist := by
        rw [htr'_eq]; obtain ⟨hlens, hlow, hbf, hhist⟩ := hi.chist
        have hspk_len_32 : (gamma interp (realOpaqueSem interp) g spk).length = 32 := by
          rw [hγ_spk, hspk_b]; exact hcontracts.1.x25519_public_key_length _
        have hspk_not_low : DY.X25519.isLowOrderKey ((gamma interp (realOpaqueSem interp) g spk).map BitVec.toNat) = false := by
          rw [hγ_spk, hspk_b]; have hc := hwf.2.2.2.2.2; unfold keygenCoinsLen at hc
          have h32 : (keygenSpkSec ks.coinsB).length = 32 := by
            unfold keygenSpkSec clamp DY.Libsignal.Refinement.slice; simp [show ((ks.coinsB.drop 36).take 32).length = 32 by simp [hc]; omega]
          exact hcontracts.1.x25519_public_key_not_low_order _ (by unfold clamp; simp [h32])
        refine ⟨fun st hst c hc => (hrec_eq_tr' st hst).elim (hlens st · c hc)
            (fun h0 => by subst h0; dsimp only [aliceStartState, o, aliceOut] at hc; rw [List.mem_singleton.mp hc]; exact hspk_len_32),
          fun st hst c hc => (hrec_eq_tr' st hst).elim (hlow st · c hc)
            (fun h0 => by subst h0; dsimp only [aliceStartState, o, aliceOut] at hc; rw [List.mem_singleton.mp hc]; exact hspk_not_low),
          ?_,
          fun st hst => (hrec_eq_tr' st hst).elim (hhist st) (fun h0 => by subst h0; exact List.nodup_singleton _)⟩
        intro s_info pk n seed rIdx src i_ev p₀ st₀ c₀ hev hsrc hrc c hc
        have hev_lt : i_ev < tr.length := by
          by_contra hge; have hlt' := lt_length_of_at?_some ((DY.Trace.EventLoggedAt_eq_1 ..).mp hev)
          rcases getEventAt_tr_aliceStartTrOfOut tr ks.alice ks.bob o with ⟨hg0, hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8⟩
          have hev_get : (aliceStartTrOfOut tr ks.alice ks.bob o).getEventAt TREvent i_ev =
              some (TREvent.SkippedKeyStored s_info pk n seed rIdx src) := by rw [getEventAt_eq_1, (DY.Trace.EventLoggedAt_eq_1 ..).mp hev]
          rcases (show i_ev = tr.length ∨ i_ev = tr.length + 1 ∨ i_ev = tr.length + 2 ∨ i_ev = tr.length + 3 ∨
              i_ev = tr.length + 4 ∨ i_ev = tr.length + 5 ∨ i_ev = tr.length + 6 ∨ i_ev = tr.length + 7 ∨ i_ev = tr.length + 8 by omega)
            with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
        have hev₀ : tr.EventLoggedAt (TREvent.SkippedKeyStored s_info pk n seed rIdx src) i_ev := by
          simp only [DY.Trace.EventLoggedAt_eq_1] at hev ⊢
          rwa [← at?_eq_of_le_lt (E := DY.ProtocolEvent.ExecEntryT TREvent) hle_tr hev_lt]
        exact hbf s_info pk n seed rIdx src i_ev p₀ st₀ c₀ hev₀
          (by rwa [← at?_eq_of_le_lt (E := TrStE) hle_tr (skippedKeySrcLt_runTraceN ks ss_pre s_info pk n seed rIdx src i_ev hev₀)]) hrc c hc
      roles := by rw [htr'_eq]; exact hroles' }

/-! ## 4. `initGhostKg` Witness Extension and Top-Level `stepInvKg_alice_init` -/

private def initGhostKg (g : Ghost) (ts : Nat) (tVec : List.Vector (BitVec 8) initiateTapeLen) : Ghost :=
  { g with
    σ := updateFreshAt (updateFreshAt (updateFreshAt g.σ ts 32 (tVec.toList.take 32))
        (ts + 1) 32 (initiateKemCoins tVec).toList)
      (ts + 2) 32 ((tVec.toList.drop 160).take 32) }

private theorem ks_fresh_bob_bundle (ks : KeygenSetup) :
    ks.fresh 0 32 = keygenIkSec ks.coinsA ∧ ks.fresh 5 32 = keygenIkSec ks.coinsB ∧
    ks.fresh 10 32 = keygenSpkSec ks.coinsB ∧ ks.fresh 11 64 = keygenSpkNonce ks.coinsB ∧
    ks.fresh 16 64 = keygenLrKyberSeed ks.coinsB ∧ ks.fresh 17 64 = keygenLrKyberNonce ks.coinsB ∧
    (∀ idx, idx < ks.nB → ks.fresh (22 + 10 * idx) 32 = keygenOpkSec ks.coinsB idx ∧
      ks.fresh (26 + 10 * idx) 64 = keygenOtKyberSeed ks.coinsB idx ∧
      ks.fresh (27 + 10 * idx) 64 = keygenOtKyberNonce ks.coinsB idx) := by
  refine ⟨by simp [KeygenSetup.fresh], by simp [KeygenSetup.fresh], by simp [KeygenSetup.fresh],
    by simp [KeygenSetup.fresh], by simp [KeygenSetup.fresh], by simp [KeygenSetup.fresh], fun idx hidx => ?_⟩
  refine ⟨?_, ?_, ?_⟩ <;> (unfold KeygenSetup.fresh; dsimp only; repeat first
    | rw [ite_eq_right_iff.mpr fun h => by omega]
    | rw [ite_eq_left_iff.mpr fun h => by omega]; try (congr 1; omega))

private theorem step_aliceStart_ok_and_next_of_choice {ks : KeygenSetup} {tr : ExecTrace}
    (hwf : KeygenSetupWF ks) (hle : setupTraceN ks ≤ tr) {kpkChoice : Sum Unit Nat} {opkChoice : Option Nat}
    (hchoice : ValidBundleChoice ks.nB kpkChoice opkChoice) :
    let bh := initBundleHandlesKg kpkChoice opkChoice
    let pqpk := kpkTermKg kpkChoice
    let pqpkSig := kpkSigTermKg kpkChoice
    let opk : Option DY.Bytes := opkChoice.map fun oid => dhPk (randTerm (22 + 10 * (oid - 1)) 32)
    let o := aliceOut tr (randTerm 0 32) (dhPk (randTerm 5 32)) (dhPk (randTerm 10 32)) pqpk opk
    (Step.aliceStart ks.alice ks.bob 4 6 bh).ok tr = true ∧
    (Step.aliceStart ks.alice ks.bob 4 6 bh).next tr = aliceStartTrOfOut tr ks.alice ks.bob o ∧
    received tr ([bh.spk, bh.spkSig, bh.pqpk, bh.pqpkSig] ++ bh.opk.toList) =
      [dhPk (randTerm 10 32), sign (randTerm 5 32) (randTerm 11 64) (encodeEC (dhPk (randTerm 10 32))),
       pqpk, pqpkSig] ++ opk.toList := by
  intro bh pqpk pqpkSig opk o
  have hlay := setupTraceN_full_layout ks hwf
  have hid := at?_some_of_le hle hlay.st_ikA; have hreg := at?_some_of_le hle hlay.ev_ikB
  have hspk := at?_some_of_le hle hlay.net_spkB; have hspkSig := at?_some_of_le hle hlay.sig_spkB
  have hpq_both : (tr.at? bh.pqpk : Option DY.Network.ExecEntryT) = some (ini_NetE pqpk) ∧
      (tr.at? bh.pqpkSig : Option DY.Network.ExecEntryT) = some (ini_NetE pqpkSig) ∧
      DY.Signature.verify (DY.Signature.vk (randTerm 5 32)) (encodeKEM pqpk) pqpkSig = true := by
    cases kpkChoice with
    | inl u => cases u; exact ⟨at?_some_of_le hle hlay.net_lrB, at?_some_of_le hle hlay.sig_lrB, DY.Signature.verify_sign _ _ _⟩
    | inr kid =>
      have hbp := hlay.bob_pairs (kid - 2) (by obtain ⟨h1, h2⟩ := hchoice.1; omega)
      exact ⟨at?_some_of_le hle hbp.2.2.2.2.2.2.1, at?_some_of_le hle hbp.2.2.2.2.2.2.2, DY.Signature.verify_sign _ _ _⟩
  have hopk_both : NetOpt tr bh.opk opk ∧ (opk.all fun u => !x25519LowOrder u) = true ∧ received tr bh.opk.toList = opk.toList := by
    cases opkChoice with
    | none => exact ⟨trivial, rfl, rfl⟩
    | some oid =>
      have hnet := at?_some_of_le hle (hlay.bob_pairs (oid - 1) (by obtain ⟨h1, h2⟩ := hchoice.2; omega)).2.2.1
      refine ⟨hnet, by simp only [opk, Option.map_some, Option.all_some,
        Symbolic.Proofs.DyWP.ComposedWP.x25519LowOrder_dhPk]; rfl, ?_⟩
      unfold received; simp only [bh, initBundleHandlesKg, opk, Option.map_some, Option.toList_some,
        List.filterMap_cons, List.filterMap_nil, DY.Trace.getMessageSentAt_eq_1]; rw [hnet]
  have hruns := Symbolic.Swarm.CREF.Runs.aliceStart hid hreg hspk hspkSig hpq_both.1 hpq_both.2.1
    (DY.Signature.verify_sign _ _ _) hpq_both.2.2 hopk_both.1
    (Symbolic.Proofs.DyWP.ComposedWP.x25519LowOrder_dhPk _) hopk_both.2.1
  have hok : (Step.aliceStart ks.alice ks.bob 4 6 bh).ok tr = true := by
    unfold Step.ok Step.toInput; dsimp only
    rw [stepIn_ok DY.Libsignal.Composed.aliceStart.reachability (ks.alice, ks.bob, 4, 6, bh) tr]
    dsimp only [DY.Libsignal.Composed.aliceStart.reachability, make]; rw [hruns.1]; rfl
  refine ⟨hok, ?_, ?_⟩
  · obtain ⟨ikA', ikB', _, spk', _, pqpk', _, opk', _, hstA', hregB', hspk', _, hpq', _, hopk', hnext⟩ :=
      step_aliceStart_ok_inv hok
    unfold PQXDHStoredAt at hstA'; unfold NetMsgAt at hspk' hpq'
    have : ikA' = randTerm 0 32 := by rw [hid] at hstA'; cases hstA'; rfl
    have : ikB' = dhPk (randTerm 5 32) := by rw [DY.Trace.EventLoggedAt_eq_1, hreg] at hregB'; cases hregB'; rfl
    have : spk' = dhPk (randTerm 10 32) := by
      change (tr.at? 14 : Option DY.Network.ExecEntryT) = _ at hspk'; rw [hspk] at hspk'; cases hspk'; rfl
    have : pqpk' = pqpk := by rw [hpq_both.1] at hpq'; cases hpq'; rfl
    have : opk' = opk := by
      rcases hopk' with ⟨h1, h2⟩ | ⟨_, _, h1, h2, h3⟩
      · cases opkChoice <;> simp [bh, initBundleHandlesKg] at h1; exact h2
      · cases opkChoice with
        | none => simp [bh, initBundleHandlesKg] at h1
        | some _ =>
          unfold NetMsgAt at h3
          have hnet := hopk_both.1; simp only [bh, initBundleHandlesKg, opk, Option.map_some, NetOpt] at h1 hnet
          cases Option.some.inj h1; rw [hnet] at h3; cases h3; exact h2
    subst_vars; exact hnext
  unfold received at hopk_both ⊢; rw [List.filterMap_append, hopk_both.2.2]
  simp only [List.filterMap_cons, List.filterMap_nil, DY.Trace.getMessageSentAt_eq_1]
  have hspk_t : (tr.at? bh.spk : Option DY.Network.ExecEntryT) = some (ini_NetE (dhPk (randTerm 10 32))) := hspk
  have hsig_t : (tr.at? bh.spkSig : Option DY.Network.ExecEntryT) =
      some (ini_NetE (sign (randTerm 5 32) (randTerm 11 64) (encodeEC (dhPk (randTerm 10 32))))) := hspkSig
  rw [hspk_t, hsig_t, hpq_both.1, hpq_both.2.1]

private theorem explainsKeygen_snoc_aliceStart {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {kb : KeygenBoot Rel ks}
    {g : Ghost} {ss : List Step} {vis : List VisEntry} {evs : List CliEventKg}
    {c : CliCallKg} {peer : Address} {dir : String} {kpkChoice : Sum Unit Nat} {opkChoice : Option Nat}
    {b : PreKeyBundleFields} {tVec : List.Vector (BitVec 8) initiateTapeLen} (hwf : KeygenSetupWF ks)
    (hchoice : ValidBundleChoice ks.nB kpkChoice opkChoice) (hc_party : c.party = ks.alice)
    (hcmd : c.cmd = .init peer dir) (hcoins : c.coins = tVec.toList)
    (hb_eq : filesOf c.bundle = filesOf ((publicBundleOf b).files bundleDir))
    (hspk_b : b.spkPub.toList = pubBytes interp (keygenSpkSec ks.coinsB))
    (hspkSig_b : b.spkSig.toList = (realOpaqueSem interp).sign (keygenIkSec ks.coinsB)
      (keygenSpkNonce ks.coinsB) (ecKey (pubBytes interp (keygenSpkSec ks.coinsB))))
    (hkpk_b : KpkFieldsMatchKg interp ks b kpkChoice)
    (hopk_b : OpkFieldsMatchKg interp ks b opkChoice)
    (hE : ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g ss vis evs)
    (hnrc : ¬ ReadCollisionKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g ss evs) :
    let tr := runTraceN ks ss
    let s := Step.aliceStart ks.alice ks.bob 4 6 (initBundleHandlesKg kpkChoice opkChoice)
    let g' := initGhostKg g tr.length tVec
    let ev := runEventOfKg c (some (0, []))
    ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g'
      (ss ++ [s]) (vis ++ stepView s tr (runWrappedKg ev)) (evs ++ [.run ev]) ∧
    ¬ ReadCollisionKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g'
      (ss ++ [s]) (evs ++ [.run ev]) := by
  intro tr s g' ev
  let S := realOpaqueSem interp
  have hle_setup : setupTraceN ks ≤ tr := runSteps_le ss (setupTraceN ks)
  have hlen_setup : (setupTraceN ks).length ≤ tr.length := DY.Trace.length_le _ _ hle_setup
  have htr_lt := traceEntriesLt_of_reachable interp S g tr.length (modelRunWFN_reachable hE.2.2.2.1) (Nat.le_refl _)
  have hvis_lt := visStampsLt_of_matchesEventsAtKeygen (Nat.le_refl _) htr_lt hE.2.2.2.1.2.1
    hE.2.2.2.1.2.2.1 (Trace.le_refl _) hE.2.2.2.2
  have hsig_agree : ∀ i, i < tr.length → g.σ i = g'.σ i := fun i hi => by
    funext n; unfold g' initGhostKg updateFreshAt
    simp [show i ≠ tr.length by omega, show i ≠ tr.length + 1 by omega, show i ≠ tr.length + 2 by omega]
  have hga : GammaAgreeLt interp S g g' tr.length :=
    gammaAgreeLt_of_addr_sigma interp S rfl (fun i hi => (hsig_agree i hi).symm)
  have hga_rev : GammaAgreeLt interp S g' g tr.length :=
    gammaAgreeLt_rev_of_addr_sigma interp S rfl (fun i hi => (hsig_agree i hi).symm)
  have hgs' : GhostAndSemMatchKeygenSetup interp kyber1024KeyPair ks S g' :=
    ⟨fun p hp => by
      rw [← hsig_agree p.1 (Nat.lt_of_lt_of_le (lt_length_of_mem_setupRandomsAtN hp) hlen_setup)]
      exact hE.2.1.1 p hp,
     hE.2.1.2⟩
  obtain ⟨hs_ok, hs_next, hrecv_eq⟩ := step_aliceStart_ok_and_next_of_choice hwf hle_setup hchoice
  have hv_new_eq := stepView_aliceStart_of_next (wrapped := runWrappedKg ev) hs_ok hs_next
  have ht_len : tVec.toList.length = 192 := tVec.toList_length
  have hgwf' : GhostWFKeygen ks g' (vis ++ stepView s tr (runWrappedKg ev)) := by
    have hnew_cases : ∀ {v : VisEntry}, v ∈ stepView s tr (runWrappedKg ev) →
        v.kind = .recv ∨ (v.kind = .rng ∧ (v.terms = [randTerm tr.length 32] ∨
          v.terms = [randTerm (tr.length + 1) 32] ∨ v.terms = [randTerm (tr.length + 2) 32])) := by
      intro v hv_new; rw [hv_new_eq] at hv_new
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, List.mem_map, kyberCoinEntries, or_assoc] at hv_new
      rcases hv_new with rfl | rfl | ⟨_, _, rfl⟩ | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨rfl, Or.inl rfl⟩
      · exact Or.inr ⟨rfl, Or.inr (Or.inl rfl)⟩
      · exact Or.inr ⟨rfl, Or.inr (Or.inr rfl)⟩
    refine ⟨fun v hv hvk i n hn hmem => (List.mem_append.mp hv).elim
        (fun h => by rw [← hsig_agree i (lt_of_stampsLt_randTerm hn ((hvis_lt v h).1 _ hmem))]; exact hE.2.2.1.1 v h hvk i n hn hmem)
        (fun h => by
          rcases hnew_cases h with hk | ⟨_, ht | ht | ht⟩
          · rw [hk] at hvk; cases hvk
          all_goals rw [ht, List.mem_singleton] at hmem; rcases randTerm_inj hmem with ⟨rfl, rfl⟩
                    simp [g', initGhostKg, updateFreshAt, ht_len, List.Vector.toList_length]),
      hE.2.2.1.2.1,
      fun v hv hvk => (List.mem_append.mp hv).elim (fun h => hE.2.2.1.2.2 v h hvk)
        (fun h => by rcases hnew_cases h with hk | ⟨hk, _⟩ <;> (rw [hk] at hvk; cases hvk))⟩
  have hmw' : ModelRunWFN ks (ss ++ [s]) :=
    modelRunWFN_append_noLoad hE.2.2.2.1
      ⟨stepIn_preCond_of DY.Libsignal.Composed.aliceStart.reachability
        (ks.alice, ks.bob, 4, 6, initBundleHandlesKg kpkChoice opkChoice) tr trivial, trivial, trivial⟩
      (fun _ hx => by rcases List.mem_singleton.mp hx with rfl; rfl)
  have hlay := setupTraceN_full_layout ks hwf; have hfresh := ks_fresh_bob_bundle ks
  have hγ_setup : ∀ idx sz, sz ≠ 0 →
      (setupTraceN ks).at? idx = some (Symbolic.Proofs.Keygen.SlotEnv.RndEntry sz) →
      gamma interp (realOpaqueSem interp) g' (randTerm idx sz) = ks.fresh idx sz := fun idx sz hsz hat => by
    rw [gamma_randTerm_pos _ _ _ idx sz hsz, hgs'.1 (idx, sz) (mem_setupRandomsAtN_of_at? hat)]
  have hγ_5 : gamma interp (realOpaqueSem interp) g' (randTerm 5 32) = keygenIkSec ks.coinsB :=
    (hγ_setup 5 32 (by decide) hlay.rnd_ikB).trans hfresh.2.1
  have hγ_spk : gamma interp (realOpaqueSem interp) g' (dhPk (randTerm 10 32)) = b.spkPub.toList := by
    rw [gamma_dhPk_kg, hγ_setup 10 32 (by decide) hlay.rnd_spkB, hfresh.2.2.1, hspk_b]
  have hγ_spkSig : gamma interp (realOpaqueSem interp) g'
      (sign (randTerm 5 32) (randTerm 11 64) (encodeEC (dhPk (randTerm 10 32)))) = b.spkSig.toList := by
    rw [ini_gamma_sign, ini_gamma_encodeEC, hγ_5, hγ_setup 11 64 (by decide) hlay.rnd_spkNB,
      hfresh.2.2.2.1, hγ_spk, hspk_b, hspkSig_b]; rfl
  have hγ_kpk_pair : ∀ {t1 t2 : Nat} {seed nonce : HwBytes},
      gamma interp (realOpaqueSem interp) g' (randTerm t1 64) = seed →
      gamma interp (realOpaqueSem interp) g' (randTerm t2 64) = nonce →
      b.kpkPub.toList = S.kemPk seed →
      b.kpkSig.toList = S.sign (keygenIkSec ks.coinsB) nonce (kyberKey (S.kemPk seed)) →
      gamma interp (realOpaqueSem interp) g' (kemPk (randTerm t1 64)) = b.kpkPub.toList ∧
      gamma interp (realOpaqueSem interp) g'
        (sign (randTerm 5 32) (randTerm t2 64) (encodeKEM (kemPk (randTerm t1 64)))) = b.kpkSig.toList :=
    fun h1 h2 hp hs => ⟨by rw [gamma_kemPk_kg, h1, hp],
      by rw [ini_gamma_sign, ini_gamma_encodeKEM, gamma_kemPk_kg, hγ_5, h2, h1, hs]; rfl⟩
  have hγ_pq : gamma interp (realOpaqueSem interp) g' (kpkTermKg kpkChoice) = b.kpkPub.toList ∧
      gamma interp (realOpaqueSem interp) g' (kpkSigTermKg kpkChoice) = b.kpkSig.toList := by
    cases kpkChoice with
    | inl u =>
      cases u
      exact hγ_kpk_pair ((hγ_setup 16 64 (by decide) hlay.rnd_lrB).trans hfresh.2.2.2.2.1)
        ((hγ_setup 17 64 (by decide) hlay.rnd_lrNB).trans hfresh.2.2.2.2.2.1) hkpk_b.2.1 hkpk_b.2.2
    | inr kid =>
      obtain ⟨hk1, hk2, _, hkp, hks⟩ := hkpk_b
      have hbp := hlay.bob_pairs (kid - 2) (by omega); have hfr := hfresh.2.2.2.2.2.2 (kid - 2) (by omega)
      exact hγ_kpk_pair ((hγ_setup _ 64 (by decide) hbp.2.2.2.1).trans hfr.2.1)
        ((hγ_setup _ 64 (by decide) hbp.2.2.2.2.1).trans hfr.2.2) hkp hks
  have hrm : RunMatchesKeygen interp kyber1024KeyPair ks S g' tr s ev (stepView s tr (runWrappedKg ev))
      (finalInitIdsKg evs) (activeBobBaseKeyKg ks evs) := by
    let bh := initBundleHandlesKg kpkChoice opkChoice
    refine ⟨rfl, by simp [s, ev, runEventOfKg, Step.party?, hc_party], by simp [s, ev, runEventOfKg, FitsCmdKg, hcmd],
      rfl, hs_ok, ⟨[], rfl⟩, rfl,
      ⟨.recv, received tr ([bh.spk, bh.spkSig, bh.pqpk, bh.pqpkSig] ++ bh.opk.toList), .bundle, none⟩,
      (rngEntry (randTerm tr.length 32) :: kyberCoinEntries (randTerm (tr.length + 1) 32) ++
        [{ rngEntry (randTerm (tr.length + 2) 32) with anchor := some (tr.length + 5) }]),
      [], by rw [hv_new_eq, List.append_nil], ?_, ?_, by unfold OutputsMatchKeygen; simp [ev, runEventOfKg, hcmd],
      trivial, fun _ _ => trivial⟩
    · refine ⟨by simp [inputKindKg, ev, runEventOfKg, hcmd], ?_⟩
      dsimp only
      rw [show ev.input = bundleBlob (publicBundleOf b) by
            unfold ev runEventOfKg runInputKg
            rw [hcmd, hb_eq, DY.Libsignal.Composed.Refinement.Cli.parseBundleFiles_publicBundleOf b]; rfl,
          hrecv_eq]
      obtain ⟨_, hsp_sl, hss_sl, hkp_sl, hks_sl, hopk_sl⟩ := bundleBlob_publicBundleOf_all b
      have hcore : BundleSignedKeysMatchKg interp S g' (bundleBlob (publicBundleOf b))
          (dhPk (randTerm 10 32)) (sign (randTerm 5 32) (randTerm 11 64) (encodeEC (dhPk (randTerm 10 32))))
          (kpkTermKg kpkChoice) (kpkSigTermKg kpkChoice) :=
        ⟨bundleBlob_publicBundleOf_length b, by rw [hsp_sl, show gamma interp S g' _ = _ from hγ_spk]; rfl,
         by rw [hss_sl, show gamma interp S g' _ = _ from hγ_spkSig],
         by rw [hkp_sl, show gamma interp S g' _ = _ from hγ_pq.1]; rfl,
         by rw [hks_sl, show gamma interp S g' _ = _ from hγ_pq.2]⟩
      cases opkChoice with
      | none => rw [hopk_b] at hopk_sl; exact ⟨hcore, hopk_sl⟩
      | some oid =>
        obtain ⟨ho1, ho2, okVec, hopk_eq, hok_list⟩ := hopk_b; rw [hopk_eq] at hopk_sl
        have hγ_opk : gamma interp S g' (dhPk (randTerm (22 + 10 * (oid - 1)) 32)) = okVec.toList := by
          dsimp only [S]
          rw [gamma_dhPk_kg, hγ_setup _ 32 (by decide) (hlay.bob_pairs (oid - 1) (by omega)).1,
            (hfresh.2.2.2.2.2.2 (oid - 1) (by omega)).1, hok_list]
        exact ⟨hcore, hopk_sl.1, by rw [hopk_sl.2, hγ_opk]; rfl⟩
    · rw [show ev.coins = tVec.toList from hcoins]
      refine ⟨initiateDrawsOfCoins tVec.toList, initiateDrawsOfCoins_nonempty ht_len,
        by rw [initiateDrawsOfCoins_flatten ht_len], ?_⟩
      unfold initiateDrawsOfCoins; rw [List.append_assoc]; simp only [List.cons_append]
      change List.Forall₂ _ (tVec.toList.take 32 ::
          (((List.range 32).map fun j => (tVec.toList.drop (32 + 4 * j)).take 4) ++ [(tVec.toList.drop 160).take 32]))
        (rngEntry (randTerm tr.length 32) :: (kyberCoinEntries (randTerm (tr.length + 1) 32) ++
          [{ rngEntry (randTerm (tr.length + 2) 32) with anchor := some (tr.length + 5) }]))
      have happ_f2 : ∀ {α β : Type} {R : α → β → Prop} {l₁ l₂ r₁ r₂},
          List.Forall₂ R l₁ r₁ → List.Forall₂ R l₂ r₂ → List.Forall₂ R (l₁ ++ l₂) (r₁ ++ r₂) :=
        fun h1 h2 => by induction h1 with | nil => exact h2 | cons ha _ ih => exact .cons ha ih
      refine .cons ⟨rfl, by simp [rngEntry, gamma_randTerm_pos, g', initGhostKg, updateFreshAt]⟩
        (happ_f2 ?_ (.cons ⟨rfl, by simp [rngEntry, gamma_randTerm_pos, g', initGhostKg, updateFreshAt]⟩ .nil))
      unfold kyberCoinEntries; rw [List.forall₂_iff_get]; refine ⟨by simp, fun j hj1 _ => ?_⟩
      simp only [List.length_map, List.length_range] at hj1
      simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range]
      have hγ1 : gamma interp S g' (randTerm (tr.length + 1) 32) = (initiateKemCoins tVec).toList := by
        rw [gamma_randTerm_pos _ _ _ _ 32 (by decide)]; simp [g', initGhostKg, updateFreshAt]
      refine ⟨rfl, by simp [ht_len]; omega, randTerm (tr.length + 1) 32, rfl,
        by rw [hγ1]; exact List.Vector.toList_length _, ?_⟩
      rw [hγ1, List.head?_eq_getElem?, List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_zero,
        List.getElem?_eq_getElem (by omega)]
      unfold initiateKemCoins; simp only [List.Vector.toList_ofFn, List.getElem?_ofFn, hj1, ↓reduceDIte]
      exact congrArg some (List.Vector.get_eq_get_toList tVec ⟨32 + 4 * j, by unfold initiateTapeLen; omega⟩).symm
  have hm_pre' := matchesEventsAtKeygen_congr_of_stampsLt hga htr_lt hvis_lt hE.2.2.2.2
  have hnrc_pre' := readCollisionKeygen_congr_of_gammaAgree hga hga_rev hE.2.2.2.1 (Nat.le_refl _) htr_lt hnrc
  exact ⟨⟨hE.1, hgs', hgwf', hmw',
      by simpa only [List.nil_append] using matchesEventsAtKeygen_snoc_run1 (pre := []) (fun _ hx => nomatch hx) hm_pre' hrm⟩,
    by simpa using (not_readCollisionKeygen_snoc_run1 (pre := []) (m := s) hm_pre' hnrc_pre'
      (fun _ h => nomatch h) (fun h => by cases h) (fun h => h))⟩

/-- Preserves `SlotEnv.StepInvKg` across any guarded post-boot `init <peer> bundle` CLI call
(both exit-0 accepted and exit-≠0 rejected) for arbitrary `0 ≤ nA, nB ≤ 100` and arbitrary
`ValidAddressPair ks.aliceAddr ks.bobAddr`. -/
theorem stepInvKg_alice_init {Rel : Inputs → Option Outcome → Prop} {interp : ExternInterpretation}
    {ks : KeygenSetup} {kb : KeygenBoot Rel ks} {t : CliTurnKg} {evs : List CliEventKg} {accepted : List HwBytes}
    {c : CliCallKg} {peer : Address} {dir : String}
    {i : Inputs} {code : Nat} {out : HwBytes} {files : DirectorySnapshot}
    (hwf : KeygenSetupWF ks) (hcontracts : ExternContractsHoldKeygen interp)
    (hmatch : RealPrimsMatchKg interp) (hmod : KeygenRunMatchesModel Rel)
    (hpost : PostBootCliCorrectFor Rel) (hinv : StepInvKg interp ks kb t evs accepted)
    (hvc : ValidCallKeygen ks kb.rawDirB t c) (hcmd : c.cmd = .init peer dir)
    (hin : InputsForKg c (t.dirs c.party) i) (hrun : Rel i (some (.exited code out files))) :
    StepInvKg interp ks kb (t.after ks c code out files)
      (evs ++ [.run (runEventOfKg c (some (code, out)))]) accepted := by
  let W := realPEParams; let aA := ks.aliceAddr; let aB := ks.bobAddr
  obtain ⟨hcoins_len, _, hfiles_bnd, hbo, hvc_cmd⟩ := hvc
  rw [hcmd] at hcoins_len hvc_cmd
  obtain ⟨hc_party, hpeer_eq, hdir_eq, hstdin_eq, hrec_none, kpkChoice, opkChoice, hchoice, hbundle_eq⟩ := hvc_cmd
  obtain ⟨stA, hA_c, hmy_eq, hpr_eq, hpeer_v, hwf_stA, ⟨_, _, hklr_eq⟩, hdeq_A⟩ :=
    caller_ctx_of_pqDirInvFor hwf hinv.dirInv hfiles_bnd hbo (Or.inl hc_party)
  have hA : PartyInvFor interp realPEParams ks accepted ks.alice stA (t.dirs ks.alice) := hc_party ▸ hA_c
  have hstA_none : stA.session = none := by
    have hrec := partyInvFor_records_eq hwf hA; rw [hrec_none] at hrec
    cases hs : stA.session with | none => rfl | some _ => rw [hs] at hrec; cases hrec
  obtain ⟨b, hb_eq, hid_b, _, _, hspk_b, hspkSig_b, hkpk_b, hopk_b⟩ :=
    keygenBoot_bundleFromPublic_fields (kb := kb) hmod hcontracts hmatch hwf kpkChoice opkChoice hchoice
  let refBun := (publicBundleOf b).files bundleDir
  let cmdA : CryptoVerification.SignalSession.Cmd := .init (addrOfParty aA aB stA.party.other) bundleDir
  have hc_bundle_eq : filesOf c.bundle = filesOf refBun := hbundle_eq ▸ hb_eq
  obtain ⟨hreg_bfp, hhead_bfp, hbk_bfp⟩ := regularFileList_bundleFromPublic kb.rawDirB kpkChoice opkChoice
  have hreg_bundle : RegularFileList c.bundle := hbundle_eq ▸ hreg_bfp
  have hhead_bundle : ∀ f ∈ c.bundle, (Arm64.normalizePath f.1).head? = some bundleDir := fun f hf => by
    rw [hbundle_eq] at hf; obtain ⟨_, hnm⟩ := hhead_bfp f hf; rw [hnm]; rfl
  have hflat := LibsignalBinary.UntrustedSpecs.Cli.bundleFilesFlat_publicBundle b
  obtain ⟨hreg_pb, hpref_pb, _⟩ := regularFileList_of_bundleFilesFlat hflat
  have hhead_pb : ∀ f ∈ refBun, (Arm64.normalizePath f.1).head? = some bundleDir :=
    fun f hf => by obtain ⟨⟨_, hnp⟩, _⟩ := hflat f hf; rw [hnp]; rfl
  let tVec : List.Vector (BitVec 8) initiateTapeLen := ⟨c.coins, hcoins_len⟩
  have hcmd_A : c.cmd = cmdA := by
    rw [hcmd, hpeer_eq, hdir_eq]; dsimp only [cmdA, aA, aB]; rw [hpr_eq, hc_party]
  have hfs_twin := dirReadEquiv_and_isFsTwin_pqInputsFor_of_inputsForKg
    W aA aB (st := stA) (cmd := cmdA) (refExtra := refBun) (coins := tVec.toList) (stdin := [])
    hpeer_v hklr_eq hdeq_A hin hcmd_A
    (fun _ _ h => by rw [hcmd_A] at h; injection h with _ hd; exact hd.symm)
    hstdin_eq rfl hreg_pb hpref_pb hreg_bundle hc_bundle_eq (fun id => by rw [← hc_bundle_eq, hbundle_eq]; exact hbk_bfp id)
  have hodre := hpost.init aA aB hwf.2.1 dummyUnreachedPrimsKg stA b tVec
    i code out files hwf_stA hstA_none hfs_twin.2.1 hfs_twin.2.2.1 hfs_twin.2.2.2.1 hfs_twin.2.2.2.2 hrun
  cases hmod_res : pqInitModelFor dummyUnreachedPrimsKg W stA b tVec with
  | none => rw [hmod_res] at hodre; exact False.elim hodre
  | some res =>
    cases res with
    | none =>
      rw [hmod_res] at hodre; simp only [pqxdhExpectedOutcomeFor, CryptoVerification.SignalSession.observe, pqInitInputsFor] at hodre
      obtain ⟨_, hdeq_rej', hpub_rej'⟩ := scrubDir_after_reject W aA aB
        (st := stA) (cmd := cmdA) (refExtra := refBun) (coins := tVec.toList) (stdin := []) (c₁ := 1) hpeer_v hklr_eq
        hdeq_A hin hreg_pb hhead_pb hreg_bundle hhead_bundle hodre
      exact stepInvKg_rejected_run hwf (by have := hodre.1; omega) (Or.inl hc_party) hbo hdeq_rej' hpub_rej' hinv
    | some stOut =>
      rcases stOut with ⟨stA', out'⟩; rw [hmod_res] at hodre; unfold pqxdhExpectedOutcomeFor at hodre
      have hcode0 : code = 0 := hodre.1.symm; subst hcode0
      have hinit_ext : ∃ x gSess, initiateState dummyUnreachedPrimsKg W stA.party stA.me b tVec = some (x, gSess) ∧
          stA' = { stA with peerId := some ⟨⟨b.idPub⟩⟩, session := some (x, gSess) } ∧ out' = [] := by
        unfold pqInitModelFor pqInitModel at hmod_res
        cases ht : stA.trusts ⟨⟨b.idPub⟩⟩; · simp [ht] at hmod_res
        simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmod_res
        cases hi : initiateState dummyUnreachedPrimsKg W stA.party stA.me b tVec with
        | none => rw [hi] at hmod_res; cases hmod_res
        | some xg => rw [hi] at hmod_res; rcases Option.some.inj (Option.some.inj hmod_res) with ⟨rfl, rfl⟩; exact ⟨xg.1, xg.2, rfl, rfl, rfl⟩
      obtain ⟨x, gSess, hinit, hstA'_eq, hout'_nil⟩ := hinit_ext
      have hout0 : out = [] := hodre.2.1.symm.trans hout'_nil; subst hout0
      have hscrub := scrubDir_after_ok W aA aB (st := stA) (st' := stA') (cmd := cmdA) (refExtra := refBun)
        (coins := tVec.toList) (stdin := []) (expOut := []) (code := 0) (out := [])
        hpeer_v (by rw [hstA'_eq]) (by rw [hstA'_eq]; exact hklr_eq)
        (same_paths_of_session_update W aA aB stA stA' (by rw [hstA'_eq])
          (by rw [hstA'_eq]; dsimp only
              have ht : stA.trusts ⟨⟨b.idPub⟩⟩ = true := by unfold pqInitModelFor pqInitModel at hmod_res; cases h : stA.trusts ⟨⟨b.idPub⟩⟩ <;> simp [h] at hmod_res ⊢
              rw [hA.peerId_eq, peerId_eq_of_trusts hA.peerId_eq ht])
          (Or.inl hstA_none) (by rw [hstA'_eq]) (by rw [hstA'_eq]) (by rw [hstA'_eq]) (by rw [hstA'_eq]))
        hin hreg_pb hhead_pb hreg_bundle hhead_bundle
        (by simpa [hout'_nil, CryptoVerification.SignalSession.observe, pqInitInputsFor] using hodre)
      have hstA'_party : stA'.party = stA.party := by rw [hstA'_eq]
      have hA' := (partyInvFor_of_pqInitModel hA hmod_res
        (by simpa only [W, aA, aB, hstA'_party, hmy_eq, hpr_eq, hc_party] using hscrub.2.2.1)
        (hc_party ▸ hscrub.2.2.2)).2
      let t' := t.after ks c 0 [] files; let ev := runEventOfKg c (some (0, []))
      have ht'_dirs_other : ∀ p, p ≠ ks.alice → t'.dirs p = t.dirs p := fun p hpa => by simp [t', CliTurnKg.after, hc_party, hpa]
      have ht'_bobOff : t'.bobOff = t.bobOff := by
        have hnp : ¬ PreKeyNoMatchKg ks t c := fun h => by rcases h.2.1 with ⟨_, hr⟩; rw [hcmd] at hr; cases hr
        simp [t', CliTurnKg.after, hnp]
      have ht'_sent : t'.sent = t.sent := by simp [t', CliTurnKg.after, hcmd]
      have hA'_t' : PartyInvFor interp realPEParams ks accepted ks.alice stA' (t'.dirs ks.alice) := by simpa [t', CliTurnKg.after, hc_party] using hA'
      have hrec_A' : t'.records ks ks.alice = some (encodeRecordUnderExtras (fun _ => x) gSess) := by rw [partyInvFor_records_eq hwf hA'_t', hstA'_eq]; rfl
      have hrec_other : ∀ p, p ≠ ks.alice → t'.records ks p = t.records ks p := fun p hpa => by unfold CliTurnKg.records; rw [ht'_dirs_other p hpa]
      have hev_cmd : ev.cmd = .init peer dir := by simp [ev, runEventOfKg, hcmd]
      refine
        { dirInv := ⟨⟨stA', hA'_t'⟩, by rw [ht'_bobOff, ht'_dirs_other ks.bob hwf.1.symm]; exact hinv.dirInv.2.1,
            fun p hpa hpb => by rw [ht'_dirs_other p hpa]; exact hinv.dirInv.2.2 p hpa hpb⟩
          oooAll := fun p rec hr => by
            by_cases hpa : p = ks.alice
            · subst hpa; rw [hrec_A', Option.some.injEq] at hr; subst hr
              exact (canonical_and_ooo_of_initiateState (ks := ks) hmatch hinit).2.2.2.2
            · rw [hrec_other p hpa] at hr; exact hinv.oooAll p rec hr
          bobKyberNone := fun rr hr => hinv.bobKyberNone rr (by rwa [hrec_other ks.bob hwf.1.symm] at hr)
          bobActiveBk := by
            rw [hrec_other ks.bob hwf.1.symm, activeBobBaseKeyKg_snoc_run]
            simp only [nextBobBaseKeyKg, runEventOfKg, hcmd]; exact hinv.bobActiveBk
          sendsFit := sendsFitKg_snoc_run_nonSend (fun _ h => by rw [hev_cmd] at h; cases h) hinv.sendsFit
          sentMatch := by
            rw [ht'_sent, sentBodiesKg_append]
            simpa [sentBodiesKg, ev, runEventOfKg, hcmd] using hinv.sentMatch
          witness := let ⟨g, ss, vis, hE, hnrc⟩ := hinv.witness
            ⟨_, _, _, explainsKeygen_snoc_aliceStart (tVec := tVec) hwf hchoice hc_party hcmd rfl
              hc_bundle_eq hspk_b hspkSig_b hkpk_b hopk_b hE hnrc⟩
          clean := fun g ss vis hE hnrc => by
            let S := realOpaqueSem interp
            let γ := gamma interp S g
            obtain ⟨ss₁, pre, s, tail, vis₁, vis₂, rfl, rfl, hE₁, hnrc₁, hpre, htail, hrm⟩ :=
              matchesEventsKeygen_snoc_run1_split (ev := ev) (out := []) rfl hE hnrc
            have hi_pre := stepInvAtKg_of_appendsOnlyEnv
              (by unfold runTraceN; rw [runSteps_append]; exact appendsOnlyEnv_of_all_invisible pre _ hpre)
              rfl (hinv.clean g ss₁ vis₁ hE₁ hnrc₁)
            have hfits : FitsCmdKg s (.init peer dir) := by simpa [ev, runEventOfKg, hcmd] using hrm.2.2.1
            cases s with
            | aliceStart a b' idS regB bh =>
              have ha_eq : a = ks.alice := by
                have hp := hrm.2.1; simp only [Step.party?, ev, runEventOfKg, hc_party, Option.some.injEq] at hp; exact hp
              have hb'_eq : b' = ks.bob := hrm.2.2.2.1; subst ha_eq; subst hb'_eq
              let tr_pre := runTraceN ks (ss₁ ++ pre); have hs_ok := hrm.2.2.2.2.1
              obtain ⟨ikA, ikB, vkB, spk, spkSig, pqpk, pqpkSig, opk, honest,
                  hstA_tr, hregB_tr, hspk_tr, hspkSig_tr, hpq_tr, hpqSig_tr, hopk_tr, hnext_tr⟩ :=
                step_aliceStart_ok_inv hs_ok
              obtain ⟨h_ikA, _, _, _, h_regB⟩ := setupKeyProv_of_matchesEventsAtKeygen hwf.1
                (matchesEventsAtKeygen_append_invisible hpre hE₁.2.2.2.2)
              have hlay := setupTraceN_full_layout ks hwf
              have hikA_eq : ikA = randTerm 0 32 := h_ikA idS _ hstA_tr rfl
              have hikB_eq : ikB = dhPk (randTerm 5 32) :=
                h_regB regB ikB vkB honest ((DY.Trace.EventLoggedAt_eq_1 ..).mp hregB_tr)
              subst hikA_eq; subst hikB_eq
              have hreach_pre := runSteps_reachable (ss₁ ++ pre) hE.2.2.2.1.2.1
                ((stepsWF_append_iff (ss₁ ++ pre) _ _).mp (by simpa [List.append_assoc] using hE.2.2.2.1.2.2.1)).1
              have hfresh := ks_fresh_bob_bundle ks
              have hγ_ikA : γ (randTerm 0 32) = keygenIkSec ks.coinsA := by
                dsimp only [γ]; rw [gamma_randTerm_pos _ _ _ 0 32 (by decide), ghost_sigma_of_setup_rnd hE hlay.rnd_ikA, hfresh.1]
              have hγ_ikB : γ (dhPk (randTerm 5 32)) = pubBytes interp (keygenIkSec ks.coinsB) := by
                dsimp only [γ]; rw [gamma_dhPk_kg, gamma_randTerm_pos _ _ _ 5 32 (by decide), ghost_sigma_of_setup_rnd hE hlay.rnd_ikB, hfresh.2.1]
              have hvis₂_eq := hrm.2.2.2.2.2.2.1.trans (stepView_aliceStart_of_next hs_ok hnext_tr)
              obtain ⟨inp, drs, outs, hvis_split, hinp_m, hdrs_m, houts_m, _, _⟩ := hrm.2.2.2.2.2.2.2
              have houts_nil : outs = [] := by unfold OutputsMatchKeygen at houts_m; simpa [ev, runEventOfKg, hcmd] using houts_m
              subst houts_nil; rw [List.append_nil, hvis₂_eq] at hvis_split
              rcases List.cons.inj hvis_split with ⟨rfl, rfl⟩
              have hrecv_list : received tr_pre ([bh.spk, bh.spkSig, bh.pqpk, bh.pqpkSig] ++ bh.opk.toList) =
                  [spk, spkSig, pqpk, pqpkSig] ++ opk.toList := by
                unfold received; rw [List.filterMap_append]
                dsimp only [tr_pre]
                simp only [List.filterMap_cons, List.filterMap_nil, getMessageSentAt_of_netMsgAt hspk_tr,
                  getMessageSentAt_of_netMsgAt hspkSig_tr, getMessageSentAt_of_netMsgAt hpq_tr, getMessageSentAt_of_netMsgAt hpqSig_tr]
                congr 1
                rcases hopk_tr with ⟨hbh_n, hopk_n⟩ | ⟨_, _, hbh_s, hopk_s, hnet_u⟩
                · rw [hbh_n, hopk_n]; rfl
                · rw [hbh_s, hopk_s]; simp [getMessageSentAt_of_netMsgAt hnet_u]
              have hev_inp : ev.input = bundleBlob (publicBundleOf b) := by
                unfold ev runEventOfKg runInputKg
                rw [hcmd, hc_bundle_eq, DY.Libsignal.Composed.Refinement.Cli.parseBundleFiles_publicBundleOf b]; rfl
              have hbundle_m : PreKeyBundleLayoutMatchesKg interp S g (bundleBlob (publicBundleOf b))
                  ([spk, spkSig, pqpk, pqpkSig] ++ opk.toList) := by
                have hm := hinp_m.2; dsimp only at hm; rwa [hev_inp, hrecv_list] at hm
              obtain ⟨_, hsp_sl, _, hkp_sl, _, hopk_sl⟩ := bundleBlob_publicBundleOf_all b
              have hγ_bundle : γ spk = b.spkPub.toList ∧ γ pqpk = b.kpkPub.toList ∧
                  opk.map γ = b.opk.map (fun p => p.2.toList) := by
                have hcore_of : ∀ (hcore : BundleSignedKeysMatchKg interp S g (bundleBlob (publicBundleOf b)) spk spkSig pqpk pqpkSig),
                    γ spk = b.spkPub.toList ∧ γ pqpk = b.kpkPub.toList := fun ⟨_, hsm, _, hpm, _⟩ =>
                  ⟨by rw [hsp_sl] at hsm; exact (List.cons.inj hsm).2.symm, by rw [hkp_sl] at hpm; exact (List.cons.inj hpm).2.symm⟩
                cases hopk_eq : opk <;> cases hb_o : b.opk <;> rw [hopk_eq] at hbundle_m <;> rw [hb_o] at hopk_sl
                · simp only [Option.toList_none, List.append_nil] at hbundle_m
                  exact ⟨(hcore_of hbundle_m.1).1, (hcore_of hbundle_m.1).2, rfl⟩
                · simp only [Option.toList_none, List.append_nil, PreKeyBundleLayoutMatchesKg] at hbundle_m
                  dsimp only at hopk_sl; rw [hopk_sl.1] at hbundle_m; cases hbundle_m.2
                · simp only [Option.toList_some, PreKeyBundleLayoutMatchesKg] at hbundle_m
                  dsimp only at hopk_sl; rw [hopk_sl] at hbundle_m; cases hbundle_m.2.1
                · simp only [Option.toList_some] at hbundle_m; dsimp only at hopk_sl
                  have hm := hbundle_m.2.2; rw [hopk_sl.2] at hm
                  exact ⟨(hcore_of hbundle_m.1).1, (hcore_of hbundle_m.1).2,
                    by simp only [Option.map_some, Option.some.injEq]; exact (List.cons.inj hm).2.symm⟩
              have hdraws_pin := aliceStart_draws_pin (tVec := tVec)
                (by dsimp only [tr_pre]; change DrawsMatchKeygen _ _ _ _ _ _ c.coins; simpa [ev, runEventOfKg] using hdrs_m)
                (hE.2.2.1.1 (rngEntry (randTerm tr_pre.length 32))
                  (List.mem_append_right _ (by rw [hvis₂_eq]; simp [tr_pre])) rfl tr_pre.length 32 (by decide) (by simp [rngEntry]))
                (hE.2.2.1.1 { rngEntry (randTerm (tr_pre.length + 2) 32) with anchor := some (tr_pre.length + 5) }
                  (List.mem_append_right _ (by rw [hvis₂_eq]; simp [tr_pre])) rfl (tr_pre.length + 2) 32 (by decide) (by simp [rngEntry]))
              have hi_mid := stepInvAtKg_snoc_aliceStart (evs := evs) (ev := ev) (t := t) (t' := t')
                (ss_pre := ss₁ ++ pre) (idS := idS) (regB := regB) (bh := bh) (stA := stA) (dA := t.dirs ks.alice)
                (X := dummyUnreachedPrimsKg) (b := b) (tVec := tVec) (x := x) (gSess := gSess) (spk := spk)
                (pqpk := pqpk) (opk := opk) hwf hcontracts hmatch hreach_pre hA hid_b hspk_b hinit hev_cmd rfl
                hev_inp hrec_A' hrec_other (ht'_dirs_other ks.bob hwf.1.symm) ht'_bobOff ht'_sent hnext_tr
                hγ_ikA hγ_ikB hγ_bundle.1 hγ_bundle.2.1 hγ_bundle.2.2 hdraws_pin.1 hdraws_pin.2.1 hdraws_pin.2.2 hi_pre
              exact stepInvAtKg_of_appendsOnlyEnv (by
                rw [show ss₁ ++ pre ++ Step.aliceStart ks.alice ks.bob idS regB bh :: tail =
                    ((ss₁ ++ pre) ++ [Step.aliceStart ks.alice ks.bob idS regB bh]) ++ tail by simp [List.append_assoc]]
                conv_rhs => unfold runTraceN; rw [runSteps_append]
                exact appendsOnlyEnv_of_all_invisible tail _ htail) rfl hi_mid
            | _ => exact False.elim hfits }

end Symbolic.Proofs.Keygen.SlotInit
