/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import LibsignalBinary.UntrustedSpecs.Wire.ConsumeMessageKey
import LibsignalBinary.UntrustedSpecs.Wire.ProtoCodec
public import Symbolic.Proofs.Keygen.SlotEnv -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.HooksBridge -- proof-setup: allow-public-import
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.Bytes.AttackerKnowledge
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.EquationalTheory.Concat
import DyLeanLemmas.DY.EquationalTheory.DiffieHellman
import DyLeanLemmas.DY.EquationalTheory.KdfExtract
import DyLeanLemmas.DY.EquationalTheory.Literal
import DyLeanLemmas.DY.EquationalTheory.Sign
import DyLeanLemmas.DY.Trace.BaseAttackerKnowledge
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import Symbolic.Proofs.DyWP.CompStepWP
import Symbolic.Proofs.DyWP.GhostFrame
import Symbolic.Proofs.DyWP.StepWP
import Symbolic.Proofs.Keygen.SlotCommon
import Symbolic.Proofs.Refinement.TripleRatchet.WireCovered
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.Spqr
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.SymEnc
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.TrWireMsg
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.Trunc
import Symbolic.Proofs.Swarm.COMPOSED.CompRatchet
import Symbolic.Proofs.Swarm.CREF.CBadG2.StampsReach
import Symbolic.Proofs.Swarm.CREF.Cli.DirInvBridge
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.A2bSameOriginPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptNewRecSkipStepPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptNewRecStepPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptNewRecTieAPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptNewRecTieBExclPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptNewRecTieBRatchetPureA
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.DecCryptoAPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.DecCryptoBPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.OooRpkPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecRecvRkOkRatchetDHPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepCommonPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepNoRatchetPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepNoRatchetWAtHelpersPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepRatchetDHaPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepSpqrHonestPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvFreshLinkPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvFreshLinkPureA
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SendRetCoinsCliPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SendRetCoinsCliPureB
import Symbolic.Proofs.Swarm.CREF.RecvWire.FreshStepInit
import Symbolic.Proofs.Swarm.CREF.RecvWire.SkippedProvBPure
import Symbolic.Proofs.Swarm.CREF.RecvWire.SpinePeelPure
import Symbolic.Proofs.Swarm.CREF.TR.G1.CanonLocal
import Symbolic.Proofs.Swarm.CREF.TR.G1.G1RepPtAtomsTR
import Symbolic.Proofs.Swarm.CREF.TR.G1.HmacWireMemo
import Symbolic.Proofs.Swarm.CREF.TR.G1.NotOpaqueMac
import Symbolic.Proofs.Swarm.CREF.TR.G1.RkAkBobGuard
import Symbolic.Proofs.Swarm.CREF.TR.G1.RkAkRootTwin
import Symbolic.Proofs.Swarm.CREF.TR.G1.RkTwin
import Symbolic.Proofs.Swarm.CREF.TR.G1.ShapeAddr
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma
import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepMac
import Symbolic.Proofs.Swarm.CREF.TR.RecvFreshDecA
import Symbolic.Proofs.Swarm.CREF.TR.RecvFreshDecB1
import Symbolic.Proofs.Swarm.CREF.TR.RecvFreshStepBob
import Symbolic.Proofs.Swarm.CREF.TR.RecvRep

/-!
# Shared Direct-`ExplainsKeygen` Whisper `recv` Slot (`SlotRecvW`)

Proves the closed `realOpaqueSem` ↔ `realPEParams` SPQR receive bridge, three-branch
`tryDecryptFromRecord` decomposition (`.skipped`, `.existing`, `.ratchet`), representation
non-emptiness and byte-chain reselection, `runTraceN` G1 MAC-authenticity / attacker-known-seed
dichotomy, symbolic `Step.messageDecrypt` / `Step.messageDecryptSkipped` execution, and
universal `StepInvAtKg` preservation (`try_extend_signalMsg_witness_kg` and
`stepInvAtKg_of_signalMsg_decrypt_kg`) for arbitrary `0 ≤ nA, nB ≤ 100`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Keygen.SlotRecvW

open CryptoGames.HKDF (Salt bytesToKey32)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (
  ChainKey GhostState IdentityKey MessageKeyGenerator MessageType PublicKey
  RatchetState SessionState SignalMessage maxForwardJumps
)
open CryptoGames.LibsignalSession.Mut (exec)
open CryptoGames.LibsignalSession.RatchetState (advanceChain setReceiverChainKey)
open CryptoGames.LibsignalSessionApi (Session)
open CryptoGames.MLKEM (kyber1024KeyPair)
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.E2E (RecordExtras pqxdhSpqrSession)
open CryptoVerification.LibsignalProtoCodec (
  LoopsTo emptyProtoSignalMessage protoSignalCodec
)
open LibsignalBinary.UntrustedSpecs.Wire.ProtoCodec (loopsTo_nil)
open CryptoVerification.LibsignalSpqrV1 (length_hmacWith spqrV1)
open CryptoVerification.SignalSession (
  Address DirReadEquiv Inputs Outcome PqParty filesOf realCrypto realPEParams realPqxdhPrims
)
open DY (Bytes ExecTrace Participant Traceful)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed (ComposedEvent reachability)
open scoped DY.Libsignal.Composed
open DY.Libsignal.Composed.Refinement (
  Ghost OpaqueSymbolSemantics PreKeyFields Step StepsWF VisEntry bobOpkPk bobVis
  decVis ecKey encDraws encSendEntry exposures gamma gamma' lastSent litOf newIndices
  parsePreKeyWire pendingPreKey randTerm received receivedPlaintext recvSeed rngEntry
  runSteps sentBody sessionBaseKeys sessionHandshakeEvents sessionHasDecrypted stepView
)
open DY.Libsignal.Composed.Refinement.Cli (DirectorySnapshot addrOfPair peerOfPair)
open DY.Libsignal.Composed.Refinement.Keygen (
  ActiveBobBaseKeyMatchesKg BobCallAllowedKg BytesMatchEntryKeygen CliCallKg CliEventKg CliTurnKg
  DrawsMatchKeygen ExplainsKeygen FitsCmdKg GhostWFKeygen KeygenBoot KeygenSetup KeygenSetupWF
  MatchesEventsAtKeygen MatchesEventsKeygen MatchesSetupPeerKg
  ModelAcceptsTermAfterAttackerSendsKg ModelRunWFN NextEventCollidesKeygen OutputsMatchKeygen
  PathFaithfulAtKg PqFromHonestKg PreKeyNoMatchKg ReadCollisionKeygen ReadsFaithfullyKeygen
  RealPrimsMatchKg RecvBodyKg RecvCollisionOnKeygen ReselectCollisionOnKeygen ReselectsToKg
  RunMatchesKeygen SignalMsgAcceptedOnlyViaCollisionKg TrialCtxKg
  activeBobBaseKeyKg assumedInjectiveKg availableStatesKeygen bobDoneBaseKeysKg
  honestSaltsOfKeygen inputKindKg keygenIkSec keygenRegId ownKeysKeygen plaintextTermsKg
  realOpaqueSem recvRepresentationsOnKg runEventOfKg runTraceN runWrappedKg scrubDir sentBodyKg
  setupTraceN spqrHeadedKg storedRatchetKeysKeygen trialTermsKg whisperTrialsKeygen
)
open DY.Libsignal.HwEvents (RunEvent)
open DY.Libsignal.PQXDH (PQXDHEvent serializedIk)
open DY.Libsignal.PQXDH.Refinement (preKeyWire wirePrekeyTag)
open DY.Libsignal.Refinement (
  EncodingVariation ExternCryptoLawsHold FieldItem WireFields aesCbcDecryptSymbol
  canonicalVariation encodeField loopsTo_encodeField setField sha256CompressFunction trFields
  trItemEncode trWireBytes
)
open DY.Libsignal.Rust (ChainRec RecordRec recordBytes)
open DY.Libsignal.TripleRatchet (
  RecvChain SessionInfo TREvent TRSignalMsg TRState chainKeyAt computeMac
  consumeMessageKey findRecvChain isCurrentSnapshot kdfCk litByte logMessageKeyAndStore
  logSkippedKeys messageDecrypt_eq_inline messageVersion parseTrSignalMsg receiverKeyUsedB
  recvChainFor recvHalfStep setRecvChain skippedKeyUsedB trHonestWireMsg trMsgKeys
  x25519LowOrder
)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.TripleRatchet.TREvent (
  DHRatchet HonestDH MessageKey Received SkippedKeyStored SkippedKeyUsed
)
open DY.PersistentGlobalState (storeGlobalState_eq_1)
open DY.PersistentLocalState (getLocalState storeLocalState_eq_1)
open DY.ProtocolEvent (logEvent logEvent_eq_1)
open DY.ReachabilityConfig (make)
open DY.TraceEntryHas (proj)
open Proofs.libsignal.Hooks2 (cryptoOf')
open Proofs.libsignal.RngG.R3 (DecryptOkBranch decryptW_ok_branch ratchetStateOf)
open Proofs.libsignal.SR (interpW)
open Swarm.Phase0WholeFunctionBridge (
  receiverChainToChainRec sessionToRecordRec sessionToSessionRec
)
open Symbolic.Proofs.DyWP.CompStepWP (reachability_of_steps)
open Symbolic.Proofs.DyWP.MoveEntryWP (EntrySpec MoveHooks TracefulAt)
open Symbolic.Proofs.DyWP.GhostFrame (
  at?_non_net_runSteps_map_network explainsKeygen_of_agree_stampsLt
  filterMap_range_eq_of_suffix_none gammaAgreeLt_gamma gammaAgreeLt_of_addr_sigma
  gammaAgreeLt_rev_of_addr_sigma matchesEventsAtKeygen_append_invisible
  readCollisionKeygen_congr_of_gammaAgree recvCollisionOnKeygen_append_networks_iff
  recvCollisionOnKeygen_congr_of_gammaAgree recvRepresentationsOnKg_congr_of_traceEntriesLt
  stampsLt_bobDoneBaseKeysKg stampsLt_honestSaltsOfKeygen stateRel_congr_of_gammaAgree
  stateStampsLt_availableStatesKeygen step_network_next stepsWF_map_network
  trKeyShape_congr_of_gammaAgree visStampsLt_of_matchesEventsAtKeygen
)
open Symbolic.Proofs.DyWP.TraceWP (
  aliceKemLen32_of_matchesEventsKeygen append_length at?_append_length
  honestSkelUniq_of_good_runTraceN macKdfSafe_kg_trunc8_inv_strong
  mem_availableStatesKeygen_of_getLocalState mem_availableStatesKeygen_of_trStateStoredAt
  noCorruptReg_of_matchesEventsAtKeygen plaintextTermsKg_is_randTerm runSteps_reachable
  serIkRand32Ok_of_mem_availableStatesKeygen skippedKeySrcLt_runTraceN
  spineRkK_of_skippedKeyStored_runTraceN spineRkK_recvSeed_runTraceN
  spqrEmptyMsg_false_of_honest_trunc8 step_next_eq_move_next trunc8_not_mem_plaintextTermsKg
)
open Symbolic.Proofs.Keygen.SlotCommon (
  RcNodupLtKg SkInvKg assumedInjectiveKg_trunc8 cryptoOf'_interpOfParams_kg
  drawsMatch_singleton_randTerm_eq_kg eventLoggedAt_append_ne_tr exists_trWire_rep_with_pqTerm_kg
  exposures_not_send_kg fieldWF_bytes_zero fieldWF_varint_zero gamma_spqrRecv_realOpaqueSem
  interpW_interpOfParams_kg isCurrentSnapshot_unique_of_role_kg lastSent_encTr le_append_of_le
  modelRunWFN_snoc_stateLoad_of_current_kg preCond_of_stepIn_kg realPEParams_modelAgree
  spqrHeadedKg_litOf spqrHeadedKg_trunc8 stepInvAtKg_of_single_snapshot_step
  step_messageEncrypt_ok_inv trMsgKeys_attackerKnows
)
open Symbolic.Proofs.Keygen.SlotEnv (
  PartyInvFor SendsFitKg SkippedInstallByteFreshKg SteadyRecordCanonKg StepInvAtKg
  StepInvKg TrStE appendsOnlyEnv_of_all_invisible finalInitIdsKg finalInitIdsKg_snoc_run
  gamma_randTerm_pos lt_length_of_at?_some matchesEventsAtKeygen_snoc_run1
  matchesEventsKeygen_snoc_run1_split mem_bobDoneBaseKeysKg_of_sessionBaseKeys
  modelRunWFN_append_noLoad runSteps_append runSteps_le sentBodiesKg stepIn_ok
  stepIn_preCond_of stepInvAtKg_of_appendsOnlyEnv step_le_next stepsWF_append_iff
)
open Symbolic.Swarm.COMPOSED.CompRatchet (compScheduleInv_reachable)
open Symbolic.Swarm.COMPOSED.CompTrace (TRStateStoredAt getLocalState_tr_fst)
open Symbolic.Swarm.CREF.Cli (
  ModelHookBridge interpOfParams modelHookBridge_interpOfParams pureSpqrOf
  sessionToRecordRecPending spqrModelOf_interpOfParams
  tryDecryptFromRecord_eq_tryDecryptFromRecordW_of_bridge
)
open Symbolic.Swarm.CREF.CliPure.RpkCli (pinCoins)
open Symbolic.Swarm.CREF.CliPure.TR.CHistStep (RecRecvRkOk recRecvRkOk_of_stateRel)
open Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep (
  a2b_findRecvChain_trDhRatchetState_old_isSome a2b_findRecvChain_trDhRatchetState_self_isSome
  a2b_hsk'_decSkipped a2b_recvChain_eq_of_gamma attackerKnows_computeMac_tr
  compChainRootFrom1_depth_eq_of_shape_eq compSessionAt_same_sinfo_eq
  eventLoggedAt_append_non_tr_a2 eventLoggedAt_decTailTr_lt findRecvChain_setRecvChain_isSome
  gamma_computeMac_congr_wire gamma_trunc8_tr hsk'_decTailTr_of_new_exact_tr length_computeMac_tr
  nodup_and_lt_of_dhRatchetStep_tr nodup_and_lt_of_existing_tr
  not_consumed_of_skippedKeyStored_gt_rIdx_tr receiverKeyUsedB_append_non_tr_a2
  receiverKeyUsedB_append_trEntry_other_a2 receiverKeyUsedB_decTailTr
  receiverKeyUsedB_false_of_gt_rIdx_tr shape_chainKeyAt_inj' shape_kdfCk_snd_inj'
  skippedKeyUsedB_append_non_tr_a2 skippedKeyUsedB_append_trEntry_other_a2
  skippedKeyUsedB_decTailTr skippedKeyUsedB_of_ge_length_tr
  spqrRecv_zero_isSome_of_not_empty_of_initDir stateRel_and_consumeMessageKey_of_dhRatchetStep_tr
  stateRel_and_consumeMessageKey_of_existing_tr trKeyShape_setRecvChain_spqr
  trKeyShape_trDhRatchetState_recv_spqr x25519LowOrder_false_of_dhRatchetStep_ok_tr
)
open Symbolic.Swarm.CREF.TR.RecvDecStep (
  shape_concat_tr shape_trunc8_tr view?_trunc8_shape_eq_some_iff
)
open Symbolic.Swarm.CREF.CliPure.TR.SendRetCoins (stateRel_sessionToRecordRec_extract_TR)
open Symbolic.Swarm.CREF.SendWire (encMac encMsg)
open Symbolic.Swarm.CREF.TR (StateRel TRKeyShape serializedKey)
open Symbolic.Swarm.CREF.TR.FreshSigma (
  at?_eq_some_of_getLocalState_some traceEntriesLt_of_reachable
)
open Symbolic.Swarm.CREF.TR.G1 (
  gamma_eq_of_shape_eq gamma_kdfExtract_tr notSpqrHeaded parseTrSignalMsg_eq_some_inv
)
open Symbolic.Swarm.CREF.TR.G1.Spine (Good LoggedIkmRk SpineRkK)
open Symbolic.Swarm.CREF.TR.RecvDec (
  StEntry TREntry at?_append_non_entry at?_eq_none_of_le at?_stEntry_logSkippedKeysTr
  decRatchetPreTr decRatchetPreTr_length decSkippedTr decSkippedTr_length decTailTr
  decTailTr_length decryptSkipped_next_eq decrypt_next_noRatchet_eq decrypt_next_ratchet_eq
  ensureReceiverChain_run_noRatchet ensureReceiverChain_run_ratchet exposures_decNoRatchet
  exposures_decRatchet exposures_decSkippedTr getLocalState_snd isCurrentSnapshot_append_non_st
  logSkippedKeysTr logSkippedKeysTr_le logSkippedKeysTr_length logSkippedKeys_run
  newRandoms_decNoRatchet newRandoms_decRatchet newRandoms_decSkippedTr receiveMessage_run
  receiveSignalMsg_run receivedPlaintext_decRatchetPreTr receivedPlaintext_decSkippedTr
  receivedPlaintext_decTailTr trDhRatchetState verifyMacAndDecrypt_run
)
open Symbolic.Swarm.CREF.TR.RecvRep (
  gamma_concat gamma_litOf gamma_trWireMsg gamma_x25519KeyTerm knows_litOf knows_x25519KeyTerm
  length_litOf x25519KeyTerm
)

/-! ## 1. Closed `realOpaqueSem` ↔ `realPEParams` SPQR Recv & 3-Branch Decrypt Decomposition -/

theorem realPEParams_modelHookBridge {interp : ExternInterpretation}
    (hmatch : RealPrimsMatchKg interp) :
    ModelHookBridge (interpOfParams interp realPEParams) realPEParams :=
  modelHookBridge_interpOfParams (realPEParams_modelAgree hmatch)

private theorem tryDecryptFromRecord_realPEParams_branch {interp : ExternInterpretation}
    (hmatch : RealPrimsMatchKg interp) {expected : Option HwBytes} {msg : SignalMessage}
    {msgType : MessageType} {rc : BitVec 256} {st st' : SessionState HwBytes} {pt : HwBytes}
    (hok : SessionState.tryDecryptFromRecord realPEParams.C (pqxdhSpqrSession realPEParams)
      expected msg msgType rc st = (.ok pt, st')) :
    let i' := interpOfParams interp realPEParams
    ∃ (remIk : IdentityKey) (r2 : RatchetState) (mkGen : MessageKeyGenerator)
      (newPqrState : HwBytes) (pqrKey : Salt),
      st.version.toNat = msg.messageVersion.toNat ∧
      st.remoteIdentity = some remIk ∧
      (spqrV1 realCrypto.F realPqxdhPrims.K).recv st.pqRatchetState msg.pqRatchet =
        .ok (newPqrState, pqrKey) ∧
      (interpW i').dec (mkGen.generateKeys (cryptoOf' i').F pqrKey).cipherKey
        (mkGen.generateKeys (cryptoOf' i').F pqrKey).iv msg.ciphertext = some pt ∧
      st' = { st with
        rootKey := r2.rootKey, previousCounter := r2.previousCounter,
        senderChain := r2.senderChain, receiverChains := r2.receiverChains,
        pqRatchetState := newPqrState, pendingPreKey := false } ∧
      DecryptOkBranch (cryptoOf' i') (ratchetStateOf st) remIk st.localIdentity expected msg
        msgType rc pqrKey r2 mkGen := by
  let i' := interpOfParams interp realPEParams
  have hW := (tryDecryptFromRecord_eq_tryDecryptFromRecordW_of_bridge
    (realPEParams_modelHookBridge hmatch) expected msg msgType rc st).symm.trans hok
  obtain ⟨remIk, r2, mkGen, newPqrState, pqrKey, hVer, hRem, hSpqr, hDec, hSt', hBranch⟩ :=
    decryptW_ok_branch hW
  refine ⟨remIk, r2, mkGen, newPqrState, pqrKey, hVer, hRem, ?_, hDec, hSt', hBranch⟩
  rw [pureSpqrOf, spqrModelOf_interpOfParams (realPEParams_modelAgree hmatch)] at hSpqr
  exact hSpqr

/-! ## 2A. Trace Helpers & Wire-Term Address Freezing for Reselection -/

private theorem runSteps_map_network_length_kg (tr : ExecTrace) (ext : List Bytes) :
    (runSteps (ext.map .network) tr).length = tr.length + ext.length := by
  induction ext generalizing tr with
  | nil => simp [runSteps]
  | cons m ms ih =>
    simp only [List.map_cons, runSteps, List.length_cons]
    rw [ih, step_network_next, append_length]; omega

section G1Helpers
variable {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
  {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step}
  {evs : List CliEventKg} {vis : List VisEntry} {salts : List Bytes} {tr : ExecTrace}
  {b ptext : HwBytes} {parsed : SignalMessage} {t₀ : Bytes} {msg₀ : TRSignalMsg}
  {st₀ : TRState} {mkSeed k_own : Bytes} {ctx : TrialCtxKg}

private def freezeAddrItemRw (addr₀ : HwBytes) : FieldItem → FieldItem
  | .known t kp vp => if t = 6 then .extra 6 (.bytes addr₀) kp vp else .known t kp vp
  | it => it

private def freezeAddrVarRw (addr₀ pq : HwBytes) (v₀ : EncodingVariation) : EncodingVariation :=
  DY.Libsignal.TripleRatchet.Refinement.withSentinel
    { v₀ with fields := (trFields addr₀ v₀ pq).map (freezeAddrItemRw addr₀) }

private theorem trItemEncode_freezeAddrItemRw (addr₀ addr₁ pq : HwBytes) (v₀ : EncodingVariation)
    (fs : List FieldItem) (f : WireFields) (it : FieldItem) :
    trItemEncode addr₁ { v₀ with fields := fs } f pq (freezeAddrItemRw addr₀ it) =
      trItemEncode addr₀ v₀ f pq it := by
  cases it with
  | known t kp vp =>
    by_cases h6 : t = 6; · subst h6; rfl
    by_cases h5 : t = 5; · subst h5; rfl
    simp only [freezeAddrItemRw, trItemEncode, h5, h6, ↓reduceIte]
    exact DY.Libsignal.TripleRatchet.Refinement.encode_withFields v₀ fs f (.known t kp vp)
  | extra t x kp vp =>
    exact DY.Libsignal.TripleRatchet.Refinement.encode_withFields v₀ fs f (.extra t x kp vp)

private theorem trWireBytes_freezeAddrVarRw (addr₀ addr₁ pq : HwBytes) (v₀ : EncodingVariation)
    (f : WireFields) :
    trWireBytes addr₁ (freezeAddrVarRw addr₀ pq v₀) f pq = trWireBytes addr₀ v₀ f pq := by
  have hflat : ∀ (fs l : List FieldItem),
      (l.map (freezeAddrItemRw addr₀)).flatMap (trItemEncode addr₁ { v₀ with fields := fs } f pq) =
        l.flatMap (trItemEncode addr₀ v₀ f pq) := fun fs l => by
    induction l with
    | nil => rfl
    | cons it l ih => simp only [List.map_cons, List.flatMap_cons, trItemEncode_freezeAddrItemRw, ih]
  have hne : freezeAddrVarRw addr₀ pq v₀ ≠ canonicalVariation :=
    DY.Libsignal.TripleRatchet.Refinement.withSentinel_ne_canonical _
  unfold trWireBytes
  rw [show trFields addr₁ (freezeAddrVarRw addr₀ pq v₀) pq =
        .known 0 0 0 :: (trFields addr₀ v₀ pq).map (freezeAddrItemRw addr₀) by
      simp only [trFields, hne, ↓reduceIte]; rfl,
    show (freezeAddrVarRw addr₀ pq v₀).versionLowNibble = v₀.versionLowNibble from rfl,
    List.flatMap_cons,
    show trItemEncode addr₁ (freezeAddrVarRw addr₀ pq v₀) f pq (.known 0 0 0) = [] from rfl,
    List.nil_append]
  exact congrArg _ (hflat _ (trFields addr₀ v₀ pq))

private theorem parseTrSignalMsg_concat_inv (hparse₀ : parseTrSignalMsg t₀ = some msg₀) :
    ∃ (v₀ : UInt8) (pc₀ : UInt32) (ev₀ : EncodingVariation),
      t₀ = DY.Concat.concat msg₀.wire msg₀.mac ∧
      msg₀.mac.length = DY.Trunc.trunc8Length ∧
      msg₀.wire = DY.TrWire.trWireMsg v₀ msg₀.ratchetKey msg₀.counter pc₀
        msg₀.ciphertext msg₀.pqRatchet ev₀ ∧
      msg₀.version = v₀ % 16 := by
  obtain ⟨v₀, pc₀, ev₀, hwire₀, hver⟩ := parseTrSignalMsg_eq_some_inv hparse₀
  unfold parseTrSignalMsg at hparse₀
  simp only [Bind.bind, Option.bind_eq_some_iff, Pure.pure, Option.some.injEq] at hparse₀
  obtain ⟨⟨wire, mac⟩, hsp, _, _, hmsg⟩ := hparse₀
  subst hmsg; dsimp only at hwire₀ ⊢
  obtain ⟨hcat, hlen⟩ := Symbolic.Swarm.CREF.TR.G1.split_eq_some_concat_and_length_tr32 hsp
  have hcat_len : t₀.length = wire.length + mac.length := by rw [hcat, DY.Concat.length_concat]
  have hw_pos : wire.length > 0 := by
    rw [hwire₀]; simp only [DY.TrWire.trWireMsg]; grind [DY.TrWire.TrWireMsg.SubF.length]
  have htr8 : DY.Trunc.trunc8Length = 8 := rfl
  exact ⟨v₀, pc₀, ev₀, hcat, by rw [htr8] at hlen ⊢; omega, hwire₀, hver⟩

private theorem reselect_noCol_kg {body : HwBytes} {rk : Bytes}
    (hTryFrom : SignalMessage.tryFrom protoSignalCodec body = .ok parsed)
    (ht₀ : t₀ ∈ recvRepresentationsOnKg interp S g tr body)
    (hparse₀ : parseTrSignalMsg t₀ = some msg₀)
    (hNotCol : ¬ RecvCollisionOnKeygen interp ks S g tr vis salts t₀)
    (hNotResel : ¬ ReselectCollisionOnKeygen interp ks S g tr vis salts t₀)
    (hrk_mem : rk ∈ storedRatchetKeysKeygen ks tr msg₀)
    (hrk_gam : gamma interp S g rk = gamma interp S g msg₀.ratchetKey)
    (hrk_ak : rk.AttackerKnows tr) :
    ∃ (t₁ : Bytes) (msg₁ : TRSignalMsg),
      t₁ ∈ recvRepresentationsOnKg interp S g tr body ∧
      parseTrSignalMsg t₁ = some msg₁ ∧
      ReselectsToKg msg₀ msg₁ rk ∧
      ¬ RecvCollisionOnKeygen interp ks S g tr vis salts t₁ := by
  by_cases heq : rk = msg₀.ratchetKey
  · exact ⟨t₀, msg₀, ht₀, hparse₀, ⟨heq.symm, rfl, rfl, rfl, rfl⟩, hNotCol⟩
  · obtain ⟨v₀, pc₀, ev₀, ht₀_cat, hmac₀_len, hwire₀_eq, hver_raw⟩ :=
      parseTrSignalMsg_concat_inv hparse₀
    have hsplit_kn : msg₀.wire.AttackerKnows tr ∧ msg₀.mac.AttackerKnows tr := by
      have hsp := DY.Concat.attacker_knows_split t₀ msg₀.wire.length tr ht₀.1
      rwa [ht₀_cat, DY.Concat.split_concat] at hsp
    have hargs₀ := DY.TrWire.attacker_knows_trWireMsg_args v₀ msg₀.ratchetKey msg₀.counter pc₀
      msg₀.ciphertext msg₀.pqRatchet ev₀ tr (hwire₀_eq ▸ hsplit_kn.1)
    obtain ⟨hwire₀_take, hmac₀_drop, hns, htry₀⟩ := ht₀.2.2.2 msg₀ hparse₀
    obtain ⟨hct₀_gam, hrk₀_gam, hpq₀_gam, hctr₀_nat, hver₀_nat⟩ := htry₀ parsed hTryFrom
    let wire₁ := DY.TrWire.trWireMsg v₀ rk msg₀.counter pc₀ msg₀.ciphertext msg₀.pqRatchet
      (freezeAddrVarRw (g.addr msg₀.wire) (gamma interp S g msg₀.pqRatchet) ev₀)
    let t₁ := DY.Concat.concat wire₁ msg₀.mac
    let msg₁ : TRSignalMsg :=
      { wire := wire₁, mac := msg₀.mac, version := msg₀.version, ratchetKey := rk,
        counter := msg₀.counter, ciphertext := msg₀.ciphertext, pqRatchet := msg₀.pqRatchet }
    have ht₁_kn : t₁.AttackerKnows tr :=
      DY.Concat.attacker_knows_concat _ _ _
        (DY.TrWire.attacker_knows_trWireMsg _ _ _ _ _ _ _ _ hrk_ak hargs₀.2.1 hargs₀.2.2)
        hsplit_kn.2
    have hparse₁ : parseTrSignalMsg t₁ = some msg₁ := by
      unfold parseTrSignalMsg
      rw [show t₁.length - DY.Trunc.trunc8Length = wire₁.length by
        dsimp only [t₁]; rw [DY.Concat.length_concat, hmac₀_len]; omega]
      dsimp only [t₁]; rw [DY.Concat.split_concat]
      simp only [wire₁, msg₁, Bind.bind, Pure.pure, Option.bind_some,
        DY.TrWire.trWireMsgFields?_trWireMsg, ← hver_raw]
    have hwire₁_gam : gamma interp S g wire₁ = gamma interp S g msg₀.wire := by
      dsimp only [wire₁]; rw [hwire₀_eq, gamma_trWireMsg, gamma_trWireMsg, hrk_gam]
      exact trWireBytes_freezeAddrVarRw _ _ _ ev₀ _
    have ht₁_gam : gamma interp S g t₁ = body := by
      dsimp only [t₁]; rw [gamma_concat, hwire₁_gam, ← gamma_concat, ← ht₀_cat]; exact ht₀.2.1
    have ht₁_rep : t₁ ∈ recvRepresentationsOnKg interp S g tr body := by
      refine ⟨ht₁_kn, ht₁_gam, by rw [hparse₁]; rfl, fun msg' hmsg' => ?_⟩
      cases Option.some.inj (hparse₁.symm.trans hmsg')
      refine ⟨hwire₁_gam.trans hwire₀_take, hmac₀_drop, hns, fun m' hm' => ?_⟩
      cases Except.ok.inj (hTryFrom.symm.trans hm')
      exact ⟨hct₀_gam, hrk_gam.trans hrk₀_gam, hpq₀_gam, hctr₀_nat, hver₀_nat⟩
    by_contra hAll
    exact hNotResel ⟨msg₀, hparse₀, rk, hrk_mem, hrk_gam, heq,
      ⟨t₁, ht₀.2.1.symm ▸ ht₁_rep, msg₁, hparse₁, rfl, rfl, rfl, rfl, rfl⟩,
      fun t' ht' msg' hparse' hres' => by
        by_contra hnc'; exact hAll ⟨t', msg', ht₀.2.1 ▸ ht', hparse', hres', hnc'⟩⟩

/-! ## 2B. Unified G1 MAC-Authenticity & Attacker-Known-Seed Dichotomy (`runTraceN`) -/

private theorem gamma_kdfExtract_len32_kg (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (s k : Bytes) :
    (gamma interp S g (DY.KdfExtract.kdfExtract s k)).length = 32 := by
  rw [gamma_kdfExtract_tr, length_hmacWith]

private theorem gamma_computeMac_len8_kg (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (mk peer my wire : Bytes) :
    (gamma interp S g (computeMac mk peer my wire)).length = 8 := by
  unfold computeMac DY.Libsignal.TripleRatchet.hmac
  rw [gamma_trunc8_tr, List.length_take, gamma_kdfExtract_len32_kg]; rfl

private theorem eq_of_shape_eq_serializedIk_rand32
    (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) {u k : Bytes}
    {t : Nat} (hu : u = serializedIk k)
    (hsh : (gamma' interp S g u).shape =
      (gamma' interp S g (serializedIk (DY.DiffieHellman.dhPk (randTerm t 32)))).shape) :
    u = serializedIk (DY.DiffieHellman.dhPk (randTerm t 32)) := by
  rw [hu] at hsh ⊢
  unfold serializedIk DY.Libsignal.PQXDH.encodeEC at hsh ⊢
  rw [shape_concat_tr, shape_concat_tr] at hsh
  rw [Symbolic.Swarm.CREF.TR.G1.eq_dhPk_randTerm32_of_shape_eq interp S g t
    (Symbolic.Swarm.CREF.TR.G1.concat_injective hsh).2.symm]

private abbrev TrialCtxMatch (ks : KeygenSetup) (tr : ExecTrace) (st₀ : TRState)
    (msg₀ : TRSignalMsg) (mkSeed : Bytes) (ctx : TrialCtxKg) : Prop :=
  ctx.peerIk = st₀.peerIk ∧ ctx.myIk = st₀.myIk ∧
  ctx.ownSalts = ownKeysKeygen ks tr st₀ msg₀ ∧ ctx.seed? = some mkSeed

private theorem whisperTrialsKeygen_mem_of_recvSeed (interp : ExternInterpretation)
    (ks : KeygenSetup) (S : OpaqueSymbolSemantics) (g : Ghost) (tr : ExecTrace)
    (hst₀ : st₀ ∈ availableStatesKeygen ks tr) (hseed : recvSeed st₀ msg₀ = some mkSeed) :
    ∃ ctx ∈ whisperTrialsKeygen interp ks S g tr msg₀,
      TrialCtxMatch ks tr st₀ msg₀ mkSeed ctx := by
  unfold recvSeed at hseed; split at hseed; swap; · cases hseed
  rename_i hver; split at hseed; · cases hseed
  rename_i c fresh hrc
  obtain ⟨⟨s, c'⟩, hcmk, rfl⟩ := Option.map_eq_some_iff.mp hseed
  have hc_mem : c ∈ (st₀.toDRState.recv.filter fun c1 =>
          decide (gamma interp S g c1.ratchetKey = gamma interp S g msg₀.ratchetKey)) ++
      match findRecvChain st₀.recv msg₀.ratchetKey,
          recvHalfStep st₀.toDRState msg₀.ratchetKey with
      | none, some (_, c1) => [c1]
      | _, _ => [] := by
    unfold recvChainFor at hrc
    cases hfind : findRecvChain st₀.toDRState.recv msg₀.ratchetKey with
    | some c0 =>
      rw [show findRecvChain st₀.recv msg₀.ratchetKey = some c0 from hfind] at hrc
      cases Option.some.inj hrc
      refine List.mem_append_left _ (List.mem_filter.mpr
        ⟨List.mem_of_find?_eq_some hfind, decide_eq_true (congrArg _
          (by simpa [DY.Libsignal.TripleRatchet.TRState.toDRState] using List.find?_some hfind))⟩)
    | none =>
      rw [show findRecvChain st₀.recv msg₀.ratchetKey = none from hfind] at hrc
      by_cases hlow : DY.X25519.x25519LowOrder msg₀.ratchetKey = true
      · simp only [hlow, ↓reduceIte] at hrc; cases hrc
      · simp only [hlow, Bool.false_eq_true, ↓reduceIte] at hrc; cases Option.some.inj hrc
        exact List.mem_append_right _ (by simp [recvHalfStep, hlow])
  refine ⟨⟨st₀.peerIk, st₀.myIk,
    [c.chainKey, c'.chainKey] ++ DY.Libsignal.TripleRatchet.skippedSeeds c msg₀.counter,
    ownKeysKeygen ks tr st₀ msg₀, some s⟩, ?_, rfl, rfl, rfl, rfl⟩
  unfold whisperTrialsKeygen; simp only [hver, ↓reduceIte]
  exact List.mem_flatMap.mpr ⟨st₀, hst₀, List.mem_append_left _ (List.mem_map.mpr ⟨c, hc_mem, by rw [hcmk]⟩)⟩

private theorem whisperTrialsKeygen_mem_of_skippedKeyStored (interp : ExternInterpretation)
    (ks : KeygenSetup) (S : OpaqueSymbolSemantics) (g : Ghost) (tr : ExecTrace)
    {p₀ : Participant} {pk : Bytes} {rIdx srcIdx skIdx : Nat}
    (hver₀ : msg₀.version = messageVersion) (hst₀ : st₀ ∈ availableStatesKeygen ks tr)
    (hfind₀ : (findRecvChain st₀.toDRState.recv pk).isSome = true)
    (hlog : tr.EventLoggedAt
      (SkippedKeyStored (st₀.sessionInfo p₀) pk msg₀.counter mkSeed rIdx srcIdx) skIdx)
    (hγ_rk : gamma interp S g pk = gamma interp S g msg₀.ratchetKey) :
    ∃ ctx ∈ whisperTrialsKeygen interp ks S g tr msg₀,
      TrialCtxMatch ks tr st₀ msg₀ mkSeed ctx := by
  have hlog' := (DY.Trace.EventLoggedAt_eq_1 ..).mp hlog
  refine ⟨⟨st₀.peerIk, st₀.myIk, [], ownKeysKeygen ks tr st₀ msg₀, some mkSeed⟩, ?_, rfl, rfl, rfl, rfl⟩
  unfold whisperTrialsKeygen; simp only [hver₀, ↓reduceIte]
  refine List.mem_flatMap.mpr ⟨st₀, hst₀, List.mem_append_right _ (List.mem_filterMap.mpr
    ⟨skIdx, List.mem_range.mpr (lt_length_of_at?_some hlog'), ?_⟩)⟩
  rw [DY.Trace.getEventAt_eq_1, hlog']
  simp only [hfind₀, hγ_rk, and_self, ↓reduceIte, DY.Libsignal.TripleRatchet.DRState.sessionInfo]

private def AuthenticDecryptRepKg (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (tr : ExecTrace)
    (b ptext : HwBytes) (msg₀ : TRSignalMsg) (st₀ : TRState) (mkSeed : Bytes) : Prop :=
  ∃ (t' : Bytes) (msg' : TRSignalMsg) (ptTerm pqSalt : Bytes),
    t' ∈ recvRepresentationsOnKg interp S g tr b ∧ t'.AttackerKnows tr ∧
    pqSalt.AttackerKnows tr ∧ gamma interp S g t' = b ∧ parseTrSignalMsg t' = some msg' ∧
    msg'.version = msg₀.version ∧ msg'.ratchetKey = msg₀.ratchetKey ∧
    msg'.counter = msg₀.counter ∧
    gamma interp S g msg'.pqRatchet = gamma interp S g msg₀.pqRatchet ∧
    DY.Spqr.spqrEmptyMsg msg'.pqRatchet = false ∧
    msg'.mac = computeMac (trMsgKeys pqSalt mkSeed).macKey st₀.peerIk st₀.myIk msg'.wire ∧
    DY.SymEnc.symDec (trMsgKeys pqSalt mkSeed).cipherKey (trMsgKeys pqSalt mkSeed).iv
      msg'.ciphertext = some ptTerm ∧
    gamma interp S g ptTerm = ptext

private theorem recv_mac_authentic_or_seed_known_kg {b_p : Bool}
    (hEq : ExternCryptoLawsHold interp) (hgwf : GhostWFKeygen ks g vis)
    (hM : MatchesEventsKeygen interp kemKeyGen ks S g (setupTraceN ks) ss evs vis)
    (hreach : (runTraceN ks ss).Reachable reachability)
    (hTryFrom : SignalMessage.tryFrom protoSignalCodec b = .ok parsed)
    (ht₀ : t₀ ∈ recvRepresentationsOnKg interp S g (runTraceN ks ss) b)
    (hparse₀ : parseTrSignalMsg t₀ = some msg₀) (hver₀ : msg₀.version = messageVersion)
    (hNotCol : ¬ RecvCollisionOnKeygen interp ks S g (runTraceN ks ss) vis salts t₀)
    (hst₀ : st₀ ∈ availableStatesKeygen ks (runTraceN ks ss))
    (hctx : ctx ∈ whisperTrialsKeygen interp ks S g (runTraceN ks ss) msg₀)
    (hctx_m : TrialCtxMatch ks (runTraceN ks ss) st₀ msg₀ mkSeed ctx) (hk_own : k_own ∈ ctx.ownSalts)
    (hseed_kdf : ∃ ck₁ : Bytes, mkSeed = DY.KdfExtract.kdfExtract ck₁ (litByte 0x01))
    (hspine : SpineRkK (·.AttackerKnows (runTraceN ks ss)) (LoggedIkmRk (runTraceN ks ss))
      b_p mkSeed)
    (hgood : Good (runTraceN ks ss) mkSeed)
    (hMacBytes : b.drop (b.length - 8) =
      gamma interp S g (computeMac (trMsgKeys k_own mkSeed).macKey st₀.peerIk st₀.myIk msg₀.wire))
    (hDecOk : interp aesCbcDecryptSymbol [parsed.ciphertext,
      gamma interp S g (trMsgKeys k_own mkSeed).cipherKey,
      (gamma interp S g (trMsgKeys k_own mkSeed).iv).take 16] = some ptext) :
    let tr := runTraceN ks ss
    mkSeed.AttackerKnows tr ∨ AuthenticDecryptRepKg interp S g tr b ptext msg₀ st₀ mkSeed := by
  intro tr
  by_cases hSeedK : mkSeed.AttackerKnows tr
  · exact Or.inl hSeedK
  · right
    obtain ⟨hpeer, hmy, _, hseed_ctx⟩ := hctx_m
    have hKem32 := aliceKemLen32_of_matchesEventsKeygen hgwf hM
    have hnc := noCorruptReg_of_matchesEventsAtKeygen hM
    have hmac₀_gamma : gamma interp S g msg₀.mac = b.drop (b.length - 8) := (ht₀.2.2.2 msg₀ hparse₀).2.1
    have hmac₀_ns : spqrHeadedKg msg₀.mac = false := (ht₀.2.2.2 msg₀ hparse₀).2.2.1
    obtain ⟨salt₁, hsalt₁, hTriple⟩ : ∃ salt₁ ∈ salts,
        gamma interp S g (trMsgKeys salt₁ mkSeed).cipherKey =
          gamma interp S g (trMsgKeys k_own mkSeed).cipherKey ∧
        gamma interp S g (trMsgKeys salt₁ mkSeed).macKey =
          gamma interp S g (trMsgKeys k_own mkSeed).macKey ∧
        gamma interp S g (trMsgKeys salt₁ mkSeed).iv =
          gamma interp S g (trMsgKeys k_own mkSeed).iv := by
      by_contra hnone
      exact hNotCol (by
        unfold RecvCollisionOnKeygen; rw [hparse₀]
        exact .inr (.inl ⟨ctx, hctx, mkSeed, hseed_ctx, k_own, hk_own,
          by rw [hpeer, hmy, hmac₀_gamma, hMacBytes], hSeedK,
          fun salt hs heq => hnone ⟨salt, hs, congrArg Prod.fst heq,
            congrArg (fun x => x.2.1) heq, congrArg (fun x => x.2.2) heq⟩⟩))
    let rhsHmac := DY.Libsignal.TripleRatchet.hmac (trMsgKeys salt₁ mkSeed).macKey
      (DY.Concat.concat st₀.peerIk (DY.Concat.concat st₀.myIk msg₀.wire))
    let cmac := computeMac (trMsgKeys salt₁ mkSeed).macKey st₀.peerIk st₀.myIk msg₀.wire
    have hcmac_gamma : gamma interp S g cmac = gamma interp S g msg₀.mac := by
      rw [Symbolic.Swarm.CREF.TR.G1.gamma_computeMac_congr_macKey interp S g _ _ _ _ _ hTriple.2.1,
        ← hMacBytes, hmac₀_gamma]
    obtain ⟨mac', inp₀, hmac_eq, hmac'_kn, hmac'_gam, hmac'_ns, hsh_inp⟩ :
        ∃ mac' inp₀ : Bytes, mac' = DY.Trunc.trunc8 inp₀ ∧ mac'.AttackerKnows tr ∧
          gamma interp S g mac' = gamma interp S g msg₀.mac ∧ spqrHeadedKg mac' = false ∧
          (gamma' interp S g inp₀).shape = (gamma' interp S g rhsHmac).shape := by
      by_cases hcmac_ak : cmac.AttackerKnows tr
      · exact ⟨cmac, rhsHmac, rfl, hcmac_ak, hcmac_gamma, spqrHeadedKg_trunc8 rhsHmac, rfl⟩
      · have hcmac_in_new : (cmac, (gamma' interp S g cmac).shape, gamma interp S g cmac) ∈
            (t₀ :: (whisperTrialsKeygen interp ks S g tr msg₀).flatMap
              (trialTermsKg salts msg₀)).flatMap (fun t => (gamma' interp S g t).memo) :=
          List.mem_flatMap.mpr ⟨cmac, List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨ctx, hctx, by
              unfold trialTermsKg; rw [hseed_ctx, hpeer, hmy]
              exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨salt₁, hsalt₁,
                List.mem_append_left _ (by simp [cmac])⟩)⟩),
            Symbolic.Swarm.CREF.TR.G1.self_mem_memo_computeMac_tr interp S g _ _ _ _⟩
        have hmac₀_in_new : (msg₀.mac, (gamma' interp S g msg₀.mac).shape, gamma interp S g msg₀.mac) ∈
            (t₀ :: (whisperTrialsKeygen interp ks S g tr msg₀).flatMap
              (trialTermsKg salts msg₀)).flatMap (fun t => (gamma' interp S g t).memo) :=
          List.mem_flatMap.mpr ⟨t₀, List.mem_cons_self, by
            rw [Symbolic.Swarm.CREF.TR.G1.parseTrSignalMsg_eq_concat hparse₀]
            exact Symbolic.Swarm.CREF.TR.G1.Spine.memo_mem_of_concat_right interp S g _ _
              (Symbolic.Swarm.CREF.TR.G1.self_mem_memo_of_notSpqrHeaded interp S g msg₀.mac
                (fun hnil => by
                  have hlen8 := gamma_computeMac_len8_kg interp S g
                    (trMsgKeys salt₁ mkSeed).macKey st₀.peerIk st₀.myIk msg₀.wire
                  change (gamma interp S g cmac).length = 8 at hlen8
                  rw [hcmac_gamma, hnil] at hlen8; cases hlen8)
                (by unfold spqrHeadedKg at hmac₀_ns; unfold notSpqrHeaded
                    simpa only [Bool.or_eq_false_iff, Option.isSome_eq_false_iff, and_assoc] using hmac₀_ns)
                (Symbolic.Swarm.CREF.TR.G1.notOpaqueHeaded_mac_of_parseTrSignalMsg hparse₀))⟩
        have hShMac : (gamma' interp S g msg₀.mac).shape = (gamma' interp S g cmac).shape := by
          by_contra hne
          exact hNotCol (by
            unfold RecvCollisionOnKeygen; rw [hparse₀]
            exact .inl ⟨_, hmac₀_in_new, _, List.mem_append_right _ hcmac_in_new, hne,
              Or.inr (assumedInjectiveKg_trunc8 rhsHmac),
              fun _ => ⟨by rw [List.append_nil]; exact trunc8_not_mem_plaintextTermsKg hM rhsHmac,
                assumedInjectiveKg_trunc8 rhsHmac, hcmac_ak⟩,
              fun hpt => False.elim (trunc8_not_mem_plaintextTermsKg hM rhsHmac
                (by simpa only [cmac, computeMac, List.append_nil] using hpt)),
              hcmac_gamma.symm⟩)
        obtain ⟨inp₀, hmac_eq, hsh_inp⟩ :=
          (view?_trunc8_shape_eq_some_iff interp S g msg₀.mac (gamma' interp S g rhsHmac).shape).mp
            (by rw [hShMac]; unfold cmac computeMac; rw [shape_trunc8_tr]
                exact DY.BytesView.view_pack (SubF := DY.Trunc.Trunc8.SubF) _)
        exact ⟨msg₀.mac, inp₀, hmac_eq,
          Symbolic.Swarm.CREF.TR.G1.attackerKnows_mac_of_parseTrSignalMsg ht₀.1 hparse₀,
          rfl, hmac₀_ns, hsh_inp⟩
    have htrunc_ak : (DY.Trunc.trunc8 inp₀).AttackerKnows tr := hmac_eq ▸ hmac'_kn
    have hnot_inp : ¬ inp₀.AttackerKnows tr := fun hinp_ak => by
      obtain ⟨_, seed₀, _, hseed₀_ak, _, hseed₀_sh, hmemo₀⟩ :=
        Symbolic.Proofs.DyWP.TraceWP.hmac_wire_attackerKnows_inv_memo_of_kdf
          hreach hparse₀ hseed_kdf hinp_ak hsh_inp
      exact Symbolic.Swarm.CREF.TR.G1.Spine.false_of_oneSidedPeelAK interp S g hreach
        (Symbolic.Swarm.CREF.TR.G1.Spine.spineDown_good hreach)
        (fun h => Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.ikmHolesKemK_of_loggedIkmRk
          interp S g hreach hKem32 h)
        (Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.seedSepAK_good_of_reachable
          interp S g hreach hKem32 mac' mkSeed)
        (Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.spineRkK_and_ikmHolesK hspine)
        hgood hSeedK hseed₀_ak (fun e he => hmac_eq ▸
          Symbolic.Swarm.CREF.TR.G1.memo_mem_of_trunc8 interp S g inp₀ (hmemo₀ e he))
        (fun _ he => he) hseed₀_sh
    rcases macKdfSafe_kg_trunc8_inv_strong ks ss inp₀ hreach htrunc_ak with
      hinp_ak | ⟨pqSalt', seed', myIk', peerIk', a', ns', pn', m', pqMsg', t_s, st_s,
        hinp_eq, hpq_ak, ht'_ak, ha_eq, hst_s, hmyIk_s, hpeerIk_s, hseed_s⟩
    · exact absurd hinp_ak hnot_inp
    · have hempty_pq := spqrEmptyMsg_false_of_honest_trunc8 hreach
        (hinp_eq ▸ htrunc_ak) (hinp_eq ▸ hnot_inp)
      let ct_s := DY.SymEnc.symEnc (trMsgKeys pqSalt' seed').cipherKey
        (trMsgKeys pqSalt' seed').iv m'
      let wire_s := trHonestWireMsg (DY.DiffieHellman.dhPk a') ns' pn' ct_s pqMsg'
      have hmac_eq' : mac' = computeMac (trMsgKeys pqSalt' seed').macKey myIk' peerIk' wire_s := by
        unfold computeMac; rw [← hinp_eq]; exact hmac_eq
      obtain ⟨hpq_sh, hseed_sh, hmyIk_sh, hpeerIk_sh, hwire_sh⟩ :=
        Symbolic.Swarm.CREF.TR.G1.shape_inp_honest_inj interp S g (hinp_eq ▸ hsh_inp)
      obtain ⟨v₀, pc₀, ev₀, hwire₀_eq, _⟩ := parseTrSignalMsg_eq_some_inv hparse₀
      obtain ⟨_, _, hrk_sh, hctr_eq, _, hsh_ct, hsh_pq, _⟩ :=
        Symbolic.Swarm.CREF.TR.G1.trWireMsg_shape_eq_imp_addr_eq interp interp S S g g
          messageVersion (DY.DiffieHellman.dhPk a') ns' pn' ct_s pqMsg'
          DY.TrWire.canonicalVariation v₀ msg₀.ratchetKey msg₀.counter pc₀
          msg₀.ciphertext msg₀.pqRatchet ev₀ (hwire₀_eq ▸ hwire_sh)
      have hrk_eq : DY.DiffieHellman.dhPk a' = msg₀.ratchetKey := by
        rw [ha_eq] at hrk_sh ⊢
        exact Symbolic.Swarm.CREF.TR.G1.eq_dhPk_randTerm32_of_shape_eq interp S g t_s hrk_sh
      have hseed_eq : seed' = mkSeed := by
        rw [← hseed_s] at hseed_sh ⊢
        exact honestSkelUniq_of_good_runTraceN interp S g hreach hKem32 hst_s hgood hseed_sh
      obtain ⟨⟨t₁, hmy₀⟩, ⟨t₂, hpeer₀⟩, _, _⟩ :=
        serIkRand32Ok_of_mem_availableStatesKeygen hreach hnc hst₀
      obtain ⟨⟨ts1, hmy_s⟩, ⟨ts2, hpeer_s⟩, _, _⟩ :=
        serIkRand32Ok_of_mem_availableStatesKeygen hreach hnc hst_s
      have hmyIk_eq : myIk' = st₀.peerIk := by
        rw [hpeer₀] at hmyIk_sh ⊢
        exact eq_of_shape_eq_serializedIk_rand32 interp S g (hmyIk_s.symm.trans hmy_s) hmyIk_sh
      have hpeerIk_eq : peerIk' = st₀.myIk := by
        rw [hmy₀] at hpeerIk_sh ⊢
        exact eq_of_shape_eq_serializedIk_rand32 interp S g
          (hpeerIk_s.symm.trans hpeer_s) hpeerIk_sh
      let t' := DY.Concat.concat wire_s mac'
      let msg' : TRSignalMsg :=
        { wire := wire_s, mac := mac', version := messageVersion,
          ratchetKey := DY.DiffieHellman.dhPk a', counter := ns',
          ciphertext := ct_s, pqRatchet := pqMsg' }
      have ht'_kn : t'.AttackerKnows tr := by dsimp only [t']; rw [hmac_eq]; exact ht'_ak
      have hct_gam := gamma_eq_of_shape_eq interp S g ct_s msg₀.ciphertext hsh_ct
      have hpq_gam := gamma_eq_of_shape_eq interp S g pqMsg' msg₀.pqRatchet hsh_pq
      obtain ⟨hwire₀_take, hmac₀_drop, _, htry₀⟩ := ht₀.2.2.2 msg₀ hparse₀
      have hwire_take := (gamma_eq_of_shape_eq interp S g wire_s msg₀.wire hwire_sh).trans hwire₀_take
      have hmac'_drop := hmac'_gam.trans hmac₀_drop
      have ht'_gam : gamma interp S g t' = b := by
        dsimp only [t']; rw [Symbolic.Swarm.CREF.TR.gamma_concat, hwire_take, hmac'_drop, List.take_append_drop]
      have hparse' : parseTrSignalMsg t' = some msg' := by
        dsimp only [t', msg']; rw [hmac_eq']
        exact Symbolic.Swarm.CREF.TR.G1.parseTrSignalMsg_trHonestWireMsg_computeMac
          _ ns' pn' ct_s pqMsg' _ myIk' peerIk'
      have ht'_mem : t' ∈ recvRepresentationsOnKg interp S g tr b := by
        refine ⟨ht'_kn, ht'_gam, by rw [hparse']; rfl, fun msg1 hmsg1 => ?_⟩
        cases Option.some.inj (hparse'.symm.trans hmsg1)
        refine ⟨hwire_take, hmac'_drop, hmac'_ns, fun m1 hm1 => ?_⟩
        obtain ⟨hct_m, hrk_m, hpq_m, hctr_m, hver_m⟩ := htry₀ m1 hm1
        exact ⟨hct_gam.trans hct_m, (gamma_eq_of_shape_eq interp S g _ msg₀.ratchetKey hrk_sh).trans hrk_m,
          hpq_gam.trans hpq_m, by dsimp only [msg']; rw [hctr_eq, hctr_m],
          by dsimp only [msg']; rw [hver₀.symm, hver_m]⟩
      exact ⟨t', msg', m', pqSalt', ht'_mem, ht'_kn, hpq_ak, ht'_gam, hparse',
        hver₀.symm, hrk_eq, hctr_eq, hpq_gam, hempty_pq,
        by dsimp only [msg']; rw [← hseed_eq, ← hmyIk_eq, ← hpeerIk_eq]; exact hmac_eq',
        by dsimp only [msg', ct_s]; rw [← hseed_eq]; exact DY.SymEnc.symDec_symEnc _ _ _,
        Symbolic.Swarm.CREF.TR.G1.gamma_m_eq_ptext_of_decOk interp hEq S g
          (gamma_eq_of_shape_eq interp S g pqSalt' salt₁ hpq_sh)
          (gamma_eq_of_shape_eq interp S g seed' mkSeed hseed_sh)
          (hct_gam.trans (htry₀ parsed hTryFrom).1) (by rw [hTriple.1, hTriple.2.2]; exact hDecOk)⟩

/-! ### 2B-2. Honest `SendMsg` Extraction, Forged Wire Witness, and Unified G1 Decrypt Witness -/

private theorem tryFrom_trWireBytes_canonical_pqRatchet_kg {addr pq mac : HwBytes}
    {f : WireFields} {m : SignalMessage} (hc_lt : f.counter < 2 ^ 64)
    (hpc_lt : f.previousCounter < 2 ^ 64) (hmac : mac.length = 8)
    (hlen : (trWireBytes addr canonicalVariation f pq ++ mac).length < 2 ^ 64)
    (htry : SignalMessage.tryFrom protoSignalCodec
      (trWireBytes addr canonicalVariation f pq ++ mac) = .ok m) :
    m.pqRatchet = pq := by
  obtain ⟨p, hp, hm_pq⟩ : ∃ p : CryptoGames.LibsignalSession.ProtoSignalMessage,
      protoSignalCodec.decode (((trWireBytes addr canonicalVariation f pq ++ mac).take
        ((trWireBytes addr canonicalVariation f pq ++ mac).length - 8)).drop 1) = some p ∧
      m.pqRatchet = p.pqRatchet.getD [] := by
    simp only [SignalMessage.tryFrom, Bind.bind, Except.bind, Pure.pure, Except.pure,
      throw, throwThe, MonadExceptOf.throw] at htry
    iterate 3 (split at htry; · cases htry)
    split at htry; swap; · cases htry
    rename_i p hp; repeat (split at htry <;> try cases htry)
    exact ⟨p, hp, rfl⟩
  let body :=
    encodeField 1 0 0 (.bytes (0x05#8 :: f.ratchetKey)) ++
    (encodeField 2 0 0 (.varint f.counter) ++
    (encodeField 3 0 0 (.varint f.previousCounter) ++
    (encodeField 4 0 0 (.bytes f.ciphertext) ++
    ((if pq = [] then [] else encodeField 5 0 0 (.bytes pq)) ++
     (if addr = [] then [] else encodeField 6 0 0 (.bytes addr))))))
  have hdrop_eq : (trWireBytes addr canonicalVariation f pq).drop 1 = body := by
    rw [DY.Libsignal.Composed.Refinement.trWireBytes_canonical]
    simp [body, DY.Libsignal.Refinement.encodeWith, canonicalVariation,
      DY.TrWire.FieldItem.encode, DY.Libsignal.Refinement.knownValue?, List.append_assoc]
  rw [List.length_append, hmac, Nat.add_sub_cancel, List.take_left' rfl, hdrop_eq] at hp
  have hdrop_len : body.length < 2 ^ 64 := by
    rw [← hdrop_eq, List.length_drop]; simp only [List.length_append] at hlen; omega
  simp only [body, List.length_append] at hdrop_len
  have hle_b : ∀ tag (bs : HwBytes), bs.length ≤ (encodeField tag 0 0 (.bytes bs)).length :=
    fun _ _ => by simp only [encodeField, List.length_append]; omega
  have hopt_loop : ∀ {m0 r} {tag} {bs rest : HwBytes}, (tag = 5 ∨ tag = 6) →
      (if bs = [] then [] else encodeField tag 0 0 (.bytes bs)).length < 2 ^ 64 →
      LoopsTo (if bs = [] then m0 else setField m0 tag (.bytes bs)) rest r →
      LoopsTo m0 ((if bs = [] then [] else encodeField tag 0 0 (.bytes bs)) ++ rest) r := by
    intro m0 r tag bs rest ht hbl hn
    by_cases h0 : bs = []
    · simpa [h0] using hn
    · simp only [h0, ↓reduceIte] at hbl hn ⊢
      exact loopsTo_encodeField m0 r tag 0 0 (.bytes bs) rest
        (fieldWF_bytes_zero (by omega) (Nat.lt_of_le_of_lt (hle_b tag bs) hbl)) hn
  let m4 := setField (setField (setField (setField emptyProtoSignalMessage
    1 (.bytes (0x05#8 :: f.ratchetKey))) 2 (.varint f.counter))
    3 (.varint f.previousCounter)) 4 (.bytes f.ciphertext)
  let m5 := if pq = [] then m4 else setField m4 5 (.bytes pq)
  let m6 := if addr = [] then m5 else setField m5 6 (.bytes addr)
  have hdec_eq : protoSignalCodec.decode body = some m6 :=
    (loopsTo_encodeField _ m6 1 0 0 _ _ (fieldWF_bytes_zero (.inl rfl) (Nat.lt_of_le_of_lt (hle_b 1 _) (by omega)))
      (loopsTo_encodeField _ m6 2 0 0 _ _ (fieldWF_varint_zero (.inl rfl) hc_lt)
        (loopsTo_encodeField _ m6 3 0 0 _ _ (fieldWF_varint_zero (.inr rfl) hpc_lt)
          (loopsTo_encodeField _ m6 4 0 0 _ _ (fieldWF_bytes_zero (.inr (.inl rfl)) (Nat.lt_of_le_of_lt (hle_b 4 _) (by omega)))
            (hopt_loop (.inl rfl) (by omega)
              (by simpa only [List.append_nil] using hopt_loop (.inr rfl) (by omega) (loopsTo_nil m6))))))) _ (Nat.le_refl _)
  rw [hdec_eq] at hp; rw [hm_pq, ← Option.some.inj hp]
  dsimp only [m6, m5]; split_ifs <;> simp [m4, setField, emptyProtoSignalMessage, *]

private theorem encDraws_not_send_kg {rs : List (Bytes × Nat)} {v : VisEntry}
    (hv : v ∈ encDraws rs) (hk : v.kind = .send) : False := by
  cases rs with
  | nil => cases hv
  | cons _ _ =>
    simp only [encDraws, List.mem_cons, List.mem_map] at hv
    rcases hv with rfl | ⟨_, _, rfl⟩ <;> cases hk

private theorem sent_mem_honest_kg
    {initIds : Option DY.Libsignal.Composed.Refinement.Keygen.BundlePreKeyIdsKg}
    {bobBk : Option HwBytes} {tr0 : ExecTrace} {b_sent : HwBytes} (hsw : StepsWF ss tr0)
    (hM : MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr0 ss evs vis)
    (hfit : SendsFitKg evs) (hb : b_sent ∈ sentBodiesKg evs) :
    ∃ (me : Participant) (stateIdx : Nat) (st : TRState) (coinsLen ts : Nat),
      let w := encMsg st coinsLen ts
      TRStateStoredAt me st stateIdx (runSteps ss tr0) ∧
      w.AttackerKnows (runSteps ss tr0) ∧ gamma interp S g w = b_sent ∧
      b_sent.length < 2 ^ 64 := by
  induction hM with
  | nil _ => cases hb
  | clear _ ih => exact ih hsw (fun ev hm => hfit ev (List.mem_cons_of_mem _ hm)) hb
  | env _ _ _ ih =>
    rw [stepsWF_append_iff] at hsw
    simpa only [runSteps, runSteps_append] using
      ih hsw.2.2.2 (fun ev hm => hfit ev (List.mem_cons_of_mem _ hm)) hb
  | @run0 _ _ _ _ _ ev evs_rest _ _ hrej _ ih =>
    rw [stepsWF_append_iff] at hsw
    have hb_rest : b_sent ∈ sentBodiesKg evs_rest := by
      simp only [sentBodiesKg] at hb
      rcases hex : ev.exit with _ | ⟨_ | _, out⟩ <;> try (simpa [hex] using hb)
      exact absurd hex (hrej out)
    simpa only [runSteps_append] using ih hsw.2 (fun ev' hm => hfit ev' (List.mem_cons_of_mem _ hm)) hb_rest
  | @run1 _ _ tr_cur pre s ss_rest ev evs_rest _ _ _ hrm _ ih =>
    rw [stepsWF_append_iff] at hsw
    rcases List.mem_append.mp (by simpa only [sentBodiesKg] using hb) with hb_head | hb_rest
    · rcases hex : ev.exit with _ | ⟨_ | _, out⟩ <;> try (rw [hex] at hb_head; cases hb_head)
      cases hcmd : ev.cmd with
      | init _ _ | recv _ | keygen _ => rw [hex, hcmd] at hb_head; cases hb_head
      | send peer =>
        rw [hex, hcmd] at hb_head
        have hsb : sentBodyKg out = some b_sent := Option.mem_toList.mp hb_head
        have hout_len : out.length < 2 ^ 64 := hfit ev (List.mem_cons_self ..) peer out hcmd hex
        obtain ⟨_, _, hfits, _, hok_s, _, hvis_eq, inp, drs, outs, hvis_split, _, _, houts, _, _⟩ := hrm
        rw [hcmd] at hfits; simp only [OutputsMatchKeygen, hex, hcmd] at houts
        obtain ⟨v_out, rfl, hbm_out⟩ := houts
        have hv_mem : v_out ∈ stepView s (runSteps pre tr_cur) (runWrappedKg ev) := by
          rw [← hvis_eq, hvis_split]
          exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _))
        let tr_pre := runSteps pre tr_cur
        cases s with
        | messageEncryptAbort _ _ =>
          simp only [stepView, hok_s, ↓reduceIte, List.mem_append] at hv_mem
          exact False.elim (hv_mem.elim (fun h => encDraws_not_send_kg h hbm_out.1.symm)
            (fun h => exposures_not_send_kg h hbm_out.1.symm))
        | messageEncrypt me stateIdx coinsLen pqIdx =>
          obtain ⟨_, st, hst_get, _, hnext_eq⟩ := step_messageEncrypt_ok_inv hsw.2.2.1 hok_s
          let w := encMsg st coinsLen tr_pre.length
          have hlast : lastSent tr_pre ((Step.messageEncrypt me stateIdx coinsLen pqIdx).next tr_pre) = some w :=
            hnext_eq ▸ lastSent_encTr tr_pre me stateIdx coinsLen st
          have hv_in_send : v_out ∈ encSendEntry tr_pre
              ((Step.messageEncrypt me stateIdx coinsLen pqIdx).next tr_pre) stateIdx (runWrappedKg ev) := by
            simp only [stepView, hok_s, ↓reduceIte, List.mem_append] at hv_mem
            rcases hv_mem with (h1 | h2) | h3
            · exact absurd h1 (fun h => encDraws_not_send_kg h hbm_out.1.symm)
            · exact h2
            · exact absurd h3 (fun h => exposures_not_send_kg h hbm_out.1.symm)
          have hle_end : (Step.messageEncrypt me stateIdx coinsLen pqIdx).next tr_pre ≤
              runSteps (pre ++ Step.messageEncrypt me stateIdx coinsLen pqIdx :: ss_rest) tr_cur := by
            rw [runSteps_append]; exact runSteps_le ss_rest _
          have hst_end := Symbolic.Swarm.COMPOSED.CompTrace.at?_le_some
            (DY.Trace.le_trans _ _ _ (step_le_next _ _) hle_end) (at?_eq_some_of_getLocalState_some hst_get)
          have hw_ak : w.AttackerKnows _ := DY.Bytes.AttackerKnows_le w _ _ hle_end
            (hnext_eq ▸ DY.Bytes.AttackerKnows.prove_from_base _ _
              ((Symbolic.Swarm.COMPOSED.CompTrace.baseAttackerKnows_append_net _ w _).mpr (.inl rfl)))
          unfold encSendEntry at hv_in_send; rw [hlast] at hv_in_send
          cases hwr : runWrappedKg ev <;> cases hppk : pendingPreKey tr_pre stateIdx <;>
            simp only [hwr, hppk] at hv_in_send
          · simp only [List.mem_singleton] at hv_in_send; subst hv_in_send
            obtain ⟨t, ht_eq, hout_eq⟩ := hbm_out.2
            cases List.singleton_injective ht_eq; rw [hout_eq] at hsb hout_len
            simp only [sentBodyKg, ↓reduceIte, Option.some.injEq] at hsb
            exact ⟨me, stateIdx, st, coinsLen, tr_pre.length, hst_end, hw_ak, hsb,
              by rw [← hsb]; simp only [List.length_cons] at hout_len; omega⟩
          · cases hv_in_send
          · cases hv_in_send
          · rename_i ekct; rcases ekct with ⟨ek, ct⟩
            simp only [List.mem_singleton] at hv_in_send; subst hv_in_send
            obtain ⟨preKeyId, spkId, kpkId, _, hout_eq⟩ := hbm_out.2
            rw [hout_eq] at hsb hout_len
            have heq_b := Symbolic.Swarm.CREF.TR.SrHonestVer.preKeySend_sentBody_strip_srhv
              hout_len (hsb : sentBody (preKeyWire preKeyId spkId kpkId (keygenRegId ks.coinsA)
                (ecKey (DY.Libsignal.Composed.Refinement.pubBytes interp (keygenIkSec ks.coinsA)))
                (gamma interp S g ek) (gamma interp S g ct) (gamma interp S g w)) = some b_sent)
            refine ⟨me, stateIdx, st, coinsLen, tr_pre.length, hst_end, hw_ak, heq_b.symm, ?_⟩
            rw [heq_b]
            simp only [preKeyWire, DY.Libsignal.PQXDH.Refinement.PreKeyProto.encode,
              CryptoVerification.LibsignalProtoCodec.encodeBytesField,
              List.length_cons, List.length_append] at hout_len
            dsimp only [w] at hout_len ⊢; omega
        | _ => cases hfits
    · simpa only [runSteps, runSteps_append] using
        ih hsw.2.2.2 (fun ev' hm => hfit ev' (List.mem_cons_of_mem _ hm)) hb_rest

private theorem forged_decrypt_rep_of_seedKnown_kg (hEq : ExternCryptoLawsHold interp)
    (hsw : StepsWF ss (setupTraceN ks))
    (hM : MatchesEventsKeygen interp kemKeyGen ks S g (setupTraceN ks) ss evs vis)
    (hfit : SendsFitKg evs) (hHon : PqFromHonestKg (sentBodiesKg evs) b)
    (hTryFrom : SignalMessage.tryFrom protoSignalCodec b = .ok parsed)
    (ht₀ : t₀ ∈ recvRepresentationsOnKg interp S g (runTraceN ks ss) b)
    (hparse₀ : parseTrSignalMsg t₀ = some msg₀)
    (hPeerK : st₀.peerIk.AttackerKnows (runTraceN ks ss))
    (hMyK : st₀.myIk.AttackerKnows (runTraceN ks ss))
    (hMacBytes : b.drop (b.length - 8) =
      gamma interp S g (computeMac (trMsgKeys k_own mkSeed).macKey st₀.peerIk st₀.myIk msg₀.wire))
    (hDecOk : interp aesCbcDecryptSymbol [parsed.ciphertext,
      gamma interp S g (trMsgKeys k_own mkSeed).cipherKey,
      (gamma interp S g (trMsgKeys k_own mkSeed).iv).take 16] = some ptext)
    (hSeedK : mkSeed.AttackerKnows (runTraceN ks ss)) :
    AuthenticDecryptRepKg interp S g (runTraceN ks ss) b ptext msg₀ st₀ mkSeed := by
  let tr := runTraceN ks ss
  let pqSalt := litOf (gamma interp S g k_own)
  have hpqSalt_kn : pqSalt.AttackerKnows tr := knows_litOf _ tr
  obtain ⟨hck_gam, hmk_gam, hiv_gam⟩ :=
    Symbolic.Swarm.CREF.TR.G1.gamma_trMsgKeys_eq_of_gamma_eq interp S g
      (gamma_litOf interp S g (gamma interp S g k_own)) (rfl : gamma interp S g mkSeed = _)
  obtain ⟨hck_kn, hmk_kn, hiv_kn⟩ := trMsgKeys_attackerKnows hpqSalt_kn hSeedK
  obtain ⟨v₀, pc₀, ev₀, ht₀_cat, _, hwire₀_eq, _⟩ := parseTrSignalMsg_concat_inv hparse₀
  have hwire₀_kn : msg₀.wire.AttackerKnows tr := by
    have hsp := DY.Concat.attacker_knows_split t₀ msg₀.wire.length tr ht₀.1
    rw [ht₀_cat, DY.Concat.split_concat] at hsp; exact hsp.1
  have hrk_kn : msg₀.ratchetKey.AttackerKnows tr :=
    (DY.TrWire.attacker_knows_trWireMsg_args v₀ msg₀.ratchetKey msg₀.counter pc₀
      msg₀.ciphertext msg₀.pqRatchet ev₀ tr (hwire₀_eq ▸ hwire₀_kn)).1
  obtain ⟨hwire₀_take, _, _, htry₀⟩ := ht₀.2.2.2 msg₀ hparse₀
  obtain ⟨_, hrk₀_gam, hpq₀_gam, hctr₀_nat, hver₀_nat⟩ := htry₀ parsed hTryFrom
  let ptTerm := litOf ptext
  let ct' := DY.SymEnc.symEnc (trMsgKeys pqSalt mkSeed).cipherKey (trMsgKeys pqSalt mkSeed).iv ptTerm
  have hct'_gam : gamma interp S g ct' = parsed.ciphertext := by
    have hck_len : (gamma interp S g (trMsgKeys k_own mkSeed).cipherKey).length = 32 :=
      gamma_kdfExtract_len32_kg interp S g _ _
    have hiv_len : ((gamma interp S g (trMsgKeys k_own mkSeed).iv).take 16).length = 16 := by
      have h32 : (gamma interp S g (trMsgKeys k_own mkSeed).iv).length = 32 :=
        gamma_kdfExtract_len32_kg interp S g _ _
      rw [List.length_take, h32]; decide
    rw [Symbolic.Swarm.CREF.TR.G1.gamma_symEnc_tr, gamma_litOf, hck_gam, hiv_gam,
      hEq.aes_cbc_encrypt_of_decrypt _ _ _ _ hck_len hiv_len hDecOk, Option.getD_some]
  obtain ⟨b_sent, hb_sent, m_sent, hm_sent, hpq_eq⟩ := hHon parsed hTryFrom
  obtain ⟨_, _, st_s, coinsLen, ts, _, hw_knows, hw_gamma, hb_len⟩ :=
    sent_mem_honest_kg hsw hM hfit hb_sent
  let coins_s := randTerm (ts + 1) coinsLen
  let pq_honest := (({ st := st_s.spqr, coins := coins_s } : DY.Spqr.SendMsg.SubF Bytes).pack)
  let keys_s := trMsgKeys (DY.Spqr.spqrSend st_s.spqr coins_s).2.1 (kdfCk st_s.cks).2
  let ct_s := DY.SymEnc.symEnc keys_s.cipherKey keys_s.iv (randTerm ts 32)
  let wire_s := trHonestWireMsg (DY.DiffieHellman.dhPk st_s.dhs) st_s.ns st_s.pn ct_s pq_honest
  let mac_s := encMac st_s coinsLen ts
  have hpq_kn : pq_honest.AttackerKnows tr := by
    have hsp := DY.Concat.attacker_knows_split (DY.Concat.concat wire_s mac_s) wire_s.length _ hw_knows
    rw [DY.Concat.split_concat] at hsp
    exact (DY.TrWire.attacker_knows_trWireMsg_args _ _ _ _ _ _ _ _ hsp.1).2.2
  have hb_sent_eq : b_sent = trWireBytes (g.addr wire_s) canonicalVariation
      ⟨4, gamma interp S g (DY.DiffieHellman.dhPk st_s.dhs), st_s.ns.toNat, st_s.pn.toNat,
        gamma interp S g ct_s⟩ (gamma interp S g pq_honest) ++ gamma interp S g mac_s := by
    rw [← hw_gamma]; change gamma interp S g (DY.Concat.concat wire_s mac_s) = _
    rw [gamma_concat]; dsimp only [wire_s, trHonestWireMsg]
    rw [DY.Libsignal.Composed.Refinement.gamma_trWireMsg]; rfl
  rw [hb_sent_eq] at hm_sent hb_len
  have hpq_gam : gamma interp S g pq_honest = parsed.pqRatchet :=
    (tryFrom_trWireBytes_canonical_pqRatchet_kg (by dsimp only; have := st_s.ns.toNat_lt; omega)
      (by dsimp only; have := st_s.pn.toNat_lt; omega) (gamma_computeMac_len8_kg interp S g _ _ _ _)
      hb_len hm_sent).symm.trans hpq_eq
  obtain ⟨v, _, hwire_kn, hwire_take, _, _, hforged⟩ :=
    exists_trWire_rep_with_pqTerm_kg hTryFrom msg₀.ratchetKey ct' pq_honest
      hrk_kn (DY.SymEnc.attacker_knows_symEnc _ _ _ tr hck_kn hiv_kn (knows_litOf _ tr)) hpq_kn hrk₀_gam hct'_gam
  let wire' := DY.TrWire.trWireMsg (UInt8.ofBitVec parsed.messageVersion) msg₀.ratchetKey
    (UInt32.ofBitVec parsed.counter) (UInt32.ofBitVec parsed.previousCounter) ct' pq_honest v
  let mac' := computeMac (trMsgKeys pqSalt mkSeed).macKey st₀.peerIk st₀.myIk wire'
  have hmac'_gam : gamma interp S g mac' = b.drop (b.length - 8) := by
    rw [hMacBytes, gamma_computeMac_congr_wire interp S g _ _ _ wire' msg₀.wire
      (hwire_take.trans hwire₀_take.symm)]
    unfold computeMac DY.Libsignal.TripleRatchet.hmac
    rw [gamma_trunc8_tr, gamma_trunc8_tr, gamma_kdfExtract_tr, gamma_kdfExtract_tr, hmk_gam]
  obtain ⟨ht'_kn, ht'_gam, hparse', hver', hrk', hctr', hct', hpq', hmem_fn⟩ := hforged mac'
    (attackerKnows_computeMac_tr tr _ _ _ _ hmk_kn hPeerK hMyK hwire_kn)
    (length_computeMac_tr _ _ _ _) hmac'_gam (spqrHeadedKg_trunc8 _)
  have hnot_empty : DY.Spqr.spqrEmptyMsg pq_honest = false := by
    unfold DY.Spqr.spqrEmptyMsg
    rcases hbl : DY.Literal.bytesToLiteral pq_honest with _ | _
    · rfl
    · exact False.elim (DY.BytesView.pack_ne_pack_of_proj_none
        (hbl ▸ DY.Literal.literalToBytes_bytesToLiteral pq_honest))
  exact ⟨_, _, ptTerm, pqSalt, hmem_fn hpq_gam, ht'_kn, hpqSalt_kn, ht'_gam, hparse',
    UInt8.toNat_inj.mp (hver'.trans hver₀_nat.symm), hrk',
    UInt32.toNat_inj.mp (hctr'.trans hctr₀_nat.symm),
    by rw [hpq', hpq_gam, hpq₀_gam], by rw [hpq']; exact hnot_empty, rfl,
    by rw [hct']; exact DY.SymEnc.symDec_symEnc _ _ _, gamma_litOf interp S g ptext⟩

end G1Helpers

/-! ## 3. Symbolic Decrypt Execution, Stored-RK Knowledge, and Collision Split -/

/-! ### 3A. Decrypt Step Algebra and Snapshot Linearity -/

private abbrev VerifyTail (tr : ExecTrace) (pqIdx : Nat) (st : TRState) (msg : TRSignalMsg)
    (key pqSalt seed ptTerm : Bytes) : Prop :=
  ((tr.append (⟨key⟩ : DY.Network.ExecEntryT)).at? pqIdx : Option DY.Network.ExecEntryT) = some ⟨pqSalt⟩ ∧
  msg.mac = computeMac (trMsgKeys pqSalt seed).macKey st.peerIk st.myIk msg.wire ∧
  DY.SymEnc.symDec (trMsgKeys pqSalt seed).cipherKey (trMsgKeys pqSalt seed).iv msg.ciphertext = some ptTerm

section DecryptStepAndRrk
variable {tr tr₀ : ExecTrace} {me : Participant} {st st₀ : TRState} {msg : TRSignalMsg}
  {stateIdx msgIdx skIdx pqIdx : Nat} {spqrMsgIdx : UInt32}
  {t seed key pqSalt ptTerm spqr' : Bytes} {c c' : RecvChain}

private theorem sendMessage_run_kg (msg : Bytes) (tr : ExecTrace) :
    ((DY.Network.sendMessage msg).run tr).1 = some tr.length ∧
    ((DY.Network.sendMessage msg).run tr).2.val = tr.append (⟨msg⟩ : DY.Network.ExecEntryT) := by
  simp only [DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_mk, and_self]

private theorem logEvent_tr_run_kg (ev : TREvent) (tr : ExecTrace) :
    ((logEvent ev).run tr).1 = some () ∧
    ((logEvent ev).run tr).2.val = tr.append (⟨ev⟩ : TREntry) := by
  simp only [logEvent_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_bind,
    DY.Traceful.run_mk, DY.Traceful.run_pure, and_self]

private theorem send_recv_verify_tail_ok_kg {α : Type} {cont : Bytes → Bytes → Traceful α}
    (hvt : VerifyTail tr pqIdx st msg key pqSalt seed ptTerm)
    (hcont : ((cont pqSalt ptTerm).run (tr.append (⟨key⟩ : DY.Network.ExecEntryT))).1.isSome = true) :
    ((do
      let _ ← DY.Network.sendMessage key
      let pqSalt ← DY.Network.receiveMessage pqIdx
      let ptTerm ← DY.Libsignal.TripleRatchet.verifyMacAndDecrypt st msg pqSalt seed
      cont pqSalt ptTerm).run tr).1.isSome = true := by
  obtain ⟨hsm1, hsm2⟩ := sendMessage_run_kg key tr
  obtain ⟨hrm1, hrm2⟩ := receiveMessage_run hvt.1
  obtain ⟨hv1, hv2⟩ := verifyMacAndDecrypt_run (tr.append (⟨key⟩ : DY.Network.ExecEntryT)) hvt.2.1 hvt.2.2
  rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst, hsm1, hsm2]; dsimp only
  rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst, hrm1, hrm2]; dsimp only
  rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst, hv1, hv2]; exact hcont

private theorem logMsgKeyAndStore_ok_kg {st' : TRState} {ctr : UInt32} {rIdx : Nat} :
    ((logMessageKeyAndStore me (st.sessionInfo me) .receiver seed pqSalt ctr rIdx stateIdx st').run tr).1.isSome = true := by
  unfold logMessageKeyAndStore
  simp only [logEvent_eq_1, storeLocalState_eq_1, storeGlobalState_eq_1, DY.appendEntry_eq_1,
    DY.Traceful.run_bind, DY.Traceful.run_mk, DY.Traceful.run_pure, Option.isSome_some]

private theorem logSkipped_recv_mk_ok_kg {st' : TRState} {pk : Bytes} {ctr : UInt32}
    {rIdx count : Nat} {ck : Bytes} {idx : UInt32} :
    ((do
      logSkippedKeys (st.sessionInfo me) pk rIdx stateIdx ck idx count
      logEvent (Received me st.peer pk ctr ptTerm)
      logMessageKeyAndStore me (st.sessionInfo me) .receiver seed pqSalt ctr rIdx stateIdx st').run
        tr).1.isSome = true := by
  obtain ⟨hl1, hl2⟩ := logSkippedKeys_run (st.sessionInfo me) pk rIdx stateIdx ck idx count tr
  obtain ⟨hr1, hr2⟩ := logEvent_tr_run_kg (Received me st.peer pk ctr ptTerm) _
  rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst, hl1, hl2]; dsimp only
  rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst, hr1, hr2]; exact logMsgKeyAndStore_ok_kg

private theorem step_messageDecrypt_ok_of {tr_ens : ExecTrace} {st1 : TRState} {rat : Bool}
    (hst : ((getLocalState me stateIdx : Traceful TRState).run tr).1 = some st)
    (hmsg : tr.getMessageSentAt msgIdx = some t) (hparse : parseTrSignalMsg t = some msg)
    (hver : msg.version = messageVersion)
    (hen1 : ((DY.Libsignal.TripleRatchet.ensureReceiverChain st msg.ratchetKey).run tr).1 = some (st1, c, rat))
    (hen2 : ((DY.Libsignal.TripleRatchet.ensureReceiverChain st msg.ratchetKey).run tr).2.val = tr_ens)
    (hcons : consumeMessageKey c msg.counter = some (seed, c'))
    (hspqr : DY.Spqr.spqrRecv st1.spqr msg.pqRatchet spqrMsgIdx = some (spqr', key))
    (hvt : VerifyTail tr_ens pqIdx st1 msg key pqSalt seed ptTerm) :
    (Step.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).ok tr = true := by
  refine (stepIn_ok DY.Libsignal.TripleRatchet.messageDecrypt.reachability _ tr).trans ?_
  dsimp only [DY.Libsignal.TripleRatchet.messageDecrypt.reachability, make]
  rw [messageDecrypt_eq_inline]
  obtain ⟨hrcv1, hrcv2⟩ := receiveSignalMsg_run hmsg hparse hver
  rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst, hst, getLocalState_snd]; dsimp only
  rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst, hrcv1, hrcv2]; dsimp only
  rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst, hen1, hen2]; dsimp only
  rw [hcons]; dsimp only; rw [hspqr]; dsimp only
  refine send_recv_verify_tail_ok_kg hvt ?_
  cases rat with
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact logSkipped_recv_mk_ok_kg
  | true =>
    simp only [↓reduceIte]
    obtain ⟨hdh1, hdh2⟩ := logEvent_tr_run_kg
      (DHRatchet me st1.peer msg.ratchetKey (DY.DiffieHellman.dhPk st1.dhs)) _
    obtain ⟨hhd1, hhd2⟩ := logEvent_tr_run_kg (HonestDH (st1.sessionInfo me) st1.dhs (st1.rIdx - 2)) _
    rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst, hdh1, hdh2]; dsimp only
    rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst, hhd1, hhd2]; dsimp only
    exact logSkipped_recv_mk_ok_kg

private theorem step_decryptSkipped_all_kg {rIdx srcIdx : Nat}
    (hst : ((getLocalState me stateIdx : Traceful TRState).run tr).1 = some st)
    (hmsg : tr.getMessageSentAt msgIdx = some t) (hparse : parseTrSignalMsg t = some msg)
    (hver : msg.version = messageVersion)
    (hsk : (tr.at? skIdx : Option TREntry) =
      some ⟨SkippedKeyStored (st.sessionInfo me) msg.ratchetKey msg.counter seed rIdx srcIdx⟩)
    (hunused : skippedKeyUsedB tr skIdx = false)
    (hspqr : DY.Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx = some (spqr', key))
    (hvt : VerifyTail tr pqIdx st msg key pqSalt seed ptTerm)
    (hfind : (findRecvChain st.toDRState.recv msg.ratchetKey).isSome = true) :
    (Step.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).ok tr = true ∧
    (Step.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).next tr =
      decSkippedTr tr me stateIdx skIdx rIdx srcIdx st msg.ratchetKey seed key pqSalt ptTerm
        spqr' msg.counter ∧
    ∀ wrapped,
      stepView (.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx) tr wrapped =
        [⟨.recv, [t], if wrapped then .preKeyInner (sessionBaseKeys tr stateIdx) else .whisper, none⟩,
         ⟨.accept, [ptTerm], .single, none⟩] := by
  have hnext := (step_next_eq_move_next (s := .messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx
      spqrMsgIdx) rfl tr).trans
    (decryptSkipped_next_eq (wrapped := false)
      hst hmsg hparse hver hsk hunused hspqr hvt.1 hvt.2.1 hvt.2.2 hfind)
  have hok : (Step.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).ok tr = true := by
    refine (stepIn_ok DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability _ tr).trans ?_
    dsimp only [DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability, make]
    unfold DY.Libsignal.TripleRatchet.messageDecryptSkipped
    obtain ⟨hrcv1, hrcv2⟩ := receiveSignalMsg_run hmsg hparse hver
    rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst, hst, getLocalState_snd]; dsimp only
    rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst, hrcv1, hrcv2]; dsimp only
    rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst, DY.getEntry_eq_1, DY.Traceful.run_mk, hsk]; dsimp only
    simp only [_root_.guard, hfind, true_and, ↓reduceIte]
    rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst, DY.Traceful.run_pure]; dsimp only
    rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst, DY.Libsignal.TripleRatchet.guardTrace, DY.Traceful.run_mk]
    simp only [hunused, Bool.not_false, ↓reduceIte, hspqr]
    refine send_recv_verify_tail_ok_kg hvt ?_
    obtain ⟨hu1, hu2⟩ := logEvent_tr_run_kg (SkippedKeyUsed (st.sessionInfo me) skIdx) _
    obtain ⟨hr1, hr2⟩ := logEvent_tr_run_kg (Received me st.peer msg.ratchetKey msg.counter ptTerm) _
    rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst, hu1, hu2]; dsimp only
    rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst, hr1, hr2]; exact logMsgKeyAndStore_ok_kg
  refine ⟨hok, hnext, fun wrapped => ?_⟩
  unfold stepView decVis; simp only [hok, ↓reduceIte]
  rw [hnext, hmsg, newRandoms_decSkippedTr, receivedPlaintext_decSkippedTr, exposures_decSkippedTr]; rfl

private theorem step_decrypt_noRatchet_all_kg
    (hst : ((getLocalState me stateIdx : Traceful TRState).run tr).1 = some st)
    (hmsg : tr.getMessageSentAt msgIdx = some t) (hparse : parseTrSignalMsg t = some msg)
    (hver : msg.version = messageVersion) (hfind : findRecvChain st.recv msg.ratchetKey = some c)
    (hcons : consumeMessageKey c msg.counter = some (seed, c'))
    (hspqr : DY.Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx = some (spqr', key))
    (hvt : VerifyTail tr pqIdx st msg key pqSalt seed ptTerm) :
    (Step.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).ok tr = true ∧
    (Step.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).next tr =
      decTailTr (tr.append (⟨key⟩ : DY.Network.ExecEntryT))
        me stateIdx st c c' msg.ratchetKey seed pqSalt ptTerm spqr' msg.counter ∧
    ∀ wrapped,
      stepView (.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx) tr wrapped =
        [⟨.recv, [t], if wrapped then .preKeyInner (sessionBaseKeys tr stateIdx) else .whisper, none⟩,
         ⟨.accept, [ptTerm], .single, none⟩] := by
  have hnext := (step_next_eq_move_next (s := .messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx)
      rfl tr).trans
    (decrypt_next_noRatchet_eq (wrapped := false)
      hst hmsg hparse hver hfind hcons hspqr hvt.1 hvt.2.1 hvt.2.2)
  obtain ⟨hen1, hen2⟩ := ensureReceiverChain_run_noRatchet tr hfind
  have hok := step_messageDecrypt_ok_of hst hmsg hparse hver hen1 hen2 hcons hspqr hvt
  refine ⟨hok, hnext, fun wrapped => ?_⟩
  unfold stepView decVis; simp only [hok, ↓reduceIte]
  have hpre_pt : receivedPlaintext tr (tr.append (⟨key⟩ : DY.Network.ExecEntryT)) = none := by
    unfold receivedPlaintext newIndices
    rw [show (tr.append (⟨key⟩ : DY.Network.ExecEntryT)).length - tr.length = 1 by simp [append_length]]
    simp only [List.range'_succ, List.range'_zero, List.findSome?_cons, List.findSome?_nil]
    rw [DY.Trace.getEventAt_eq_1, at?_append_non_entry tr _ rfl, at?_eq_none_of_le tr (Nat.le_refl _)]
  rw [hnext, hmsg, newRandoms_decNoRatchet,
    receivedPlaintext_decTailTr (by simp [append_length]) hpre_pt, exposures_decNoRatchet]; rfl

private theorem step_decrypt_ratchet_all_kg
    (hst : ((getLocalState me stateIdx : Traceful TRState).run tr).1 = some st)
    (hmsg : tr.getMessageSentAt msgIdx = some t) (hparse : parseTrSignalMsg t = some msg)
    (hver : msg.version = messageVersion) (hfind : findRecvChain st.recv msg.ratchetKey = none)
    (hlow : x25519LowOrder msg.ratchetKey = false)
    (hcons : consumeMessageKey (trDhRatchetState st msg.ratchetKey tr.length).2 msg.counter =
      some (seed, c'))
    (hspqr : DY.Spqr.spqrRecv (trDhRatchetState st msg.ratchetKey tr.length).1.spqr
      msg.pqRatchet spqrMsgIdx = some (spqr', key))
    (hvt : VerifyTail (tr.append (⟨32⟩ : DY.Random.ExecEntryT)) pqIdx
      (trDhRatchetState st msg.ratchetKey tr.length).1 msg key pqSalt seed ptTerm) :
    let st1 := (trDhRatchetState st msg.ratchetKey tr.length).1
    let c := (trDhRatchetState st msg.ratchetKey tr.length).2
    (Step.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).ok tr = true ∧
    (Step.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).next tr =
      decTailTr (decRatchetPreTr tr me st1 msg.ratchetKey key)
        me stateIdx st1 c c' msg.ratchetKey seed pqSalt ptTerm spqr' msg.counter ∧
    ∀ wrapped,
      stepView (.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx) tr wrapped =
        [⟨.recv, [t], if wrapped then .preKeyInner (sessionBaseKeys tr stateIdx) else .whisper, none⟩,
         rngEntry (randTerm tr.length 32), ⟨.accept, [ptTerm], .single, none⟩] := by
  let st1 := (trDhRatchetState st msg.ratchetKey tr.length).1
  let c := (trDhRatchetState st msg.ratchetKey tr.length).2
  have hnext := (step_next_eq_move_next (s := .messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx)
      rfl tr).trans
    (decrypt_next_ratchet_eq (wrapped := false)
      hst hmsg hparse hver hfind hlow hcons hspqr hvt.1 hvt.2.1 hvt.2.2)
  obtain ⟨hen1, hen2⟩ := ensureReceiverChain_run_ratchet tr hfind hlow
  have hok := step_messageDecrypt_ok_of hst hmsg hparse hver hen1 hen2 hcons hspqr hvt
  refine ⟨hok, hnext, fun wrapped => ?_⟩
  unfold stepView decVis; simp only [hok, ↓reduceIte]
  rw [hnext, hmsg, newRandoms_decRatchet,
    receivedPlaintext_decTailTr (by simp [decRatchetPreTr_length])
      (receivedPlaintext_decRatchetPreTr _ _ _ _ _),
    exposures_decRatchet]; rfl

/-! ### 3B. Stored Receive-Chain Ratchet-Key Knowledge (`MoveEntryWP` + `CompStepWP`) -/

private theorem rrk_setRecvChain {tr : ExecTrace} {recv : List RecvChain} {c' : RecvChain}
    (hr : ∀ c ∈ recv, c.ratchetKey.AttackerKnows tr) (hc' : c'.ratchetKey.AttackerKnows tr) :
    ∀ c ∈ setRecvChain recv c', c.ratchetKey.AttackerKnows tr := fun _ hc => by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
  split_ifs; exact hc'; exact hr x hx

private theorem recvHalfStep_ratchetKey {st : DY.Libsignal.TripleRatchet.DRState}
    {pk rk1 : Bytes} {c : RecvChain} (h : recvHalfStep st pk = some (rk1, c)) :
    c.ratchetKey = pk := by
  unfold recvHalfStep at h; split at h; · cases h
  exact (congrArg (fun q => q.2.ratchetKey) (Option.some.inj h)).symm

private def recvRkSpec : EntrySpec where
  Bound _ := True
  PTR tr _ _ st := ∀ c ∈ st.recv, c.ratchetKey.AttackerKnows tr
  PPQ _ _ _ _ := True
  PEv _ _ _ := True
  bound_le _ h := h
  ptr_mono {_ _} hle {_ _ _} h c hc := DY.Bytes.AttackerKnows_le _ _ _ hle (h c hc)
  ppq_mono {_ _} _ {_ _ _} h := h
  pev_mono {_ _} _ {_ _} h := h

private theorem recvRkHooks : MoveHooks recvRkSpec where
  nonReg _ _ _ _ := trivial
  aliceStart tr a b idH regB bh :=
    TracefulAt.aliceStart_of (fun _ _ _ _ => trivial) a b idH regB bh
      fun _ _ _ _ _ _ _ _ _ _ hspk _ _ _ _ _ hle6 hle68 _ _ _ c hc => by
        rw [List.mem_singleton.mp hc]
        exact DY.Bytes.AttackerKnows_le _ _ _ (le_append_of_le (DY.Trace.le_trans _ _ _ hle6 hle68) _) hspk
  bobStart tr b a kh regA mh pqIdx spqrIdx :=
    TracefulAt.bobStart_of (fun _ _ _ _ => trivial) b a kh regA mh pqIdx spqrIdx
      fun _ _ _ _ _ _ msg _ c c' seed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpk _ _ _ _ _ hhalf hcm _ hle_bd hle_st _ _ x hx => by
        have hle := DY.Trace.le_trans _ _ _ (DY.Trace.append_le tr (⟨32⟩ : DY.Random.ExecEntryT))
          (DY.Trace.le_trans _ _ _ hle_bd hle_st)
        have hc_rk := recvHalfStep_ratchetKey hhalf
        refine rrk_setRecvChain
          (fun y hy => by rw [List.mem_singleton.mp (List.mem_of_mem_drop hy), hc_rk]
                          exact DY.Bytes.AttackerKnows_le _ _ _ (le_append_of_le hle _) hpk)
          (by rw [Symbolic.Swarm.CREF.CliPure.TR.RecRecvRkOkStart.consumeMessageKey_ratchetKey c c' msg.counter seed hcm,
            hc_rk]; exact DY.Bytes.AttackerKnows_le _ _ _ (le_append_of_le hle _) hpk) x hx
  encrypt _ _ _ _ _ _ _ hst hle _ c hc := DY.Bytes.AttackerKnows_le _ _ _ (le_append_of_le hle _) (hst c hc)
  noRatchet _ _ _ _ _ msg c c' seed _ _ _ _ hst hle hpk hfind hcm _ _ x hx :=
    rrk_setRecvChain (fun y hy => DY.Bytes.AttackerKnows_le _ _ _ (le_append_of_le hle _) (hst y hy))
      (by
        rw [Symbolic.Swarm.CREF.CliPure.TR.RecRecvRkOkStart.consumeMessageKey_ratchetKey c c' msg.counter seed hcm,
          beq_iff_eq.mp (List.find?_some (p := fun c : RecvChain => c.ratchetKey == msg.ratchetKey) hfind)]
        exact DY.Bytes.AttackerKnows_le _ _ _ (le_append_of_le hle _) hpk) x hx
  ratchet _ _ _ _ _ msg _ c c' seed _ _ _ _ hst hle hpk _ hhalf hcm _ _ x hx := by
    have hle0 := DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ (⟨32⟩ : DY.Random.ExecEntryT)) hle
    have hc_rk := recvHalfStep_ratchetKey hhalf
    refine rrk_setRecvChain (fun y hy => (List.mem_append.mp (List.mem_of_mem_drop hy)).elim
      (fun h => DY.Bytes.AttackerKnows_le _ _ _ (le_append_of_le hle0 _) (hst y h))
      (fun h => by rw [List.mem_singleton.mp h, hc_rk]; exact DY.Bytes.AttackerKnows_le _ _ _ (le_append_of_le hle0 _) hpk))
      (by rw [Symbolic.Swarm.CREF.CliPure.TR.RecRecvRkOkStart.consumeMessageKey_ratchetKey c c' msg.counter seed hcm, hc_rk]
          exact DY.Bytes.AttackerKnows_le _ _ _ (le_append_of_le hle0 _) hpk) x hx
  decryptSkipped _ _ _ _ _ _ _ _ _ _ hst hle _ _ c hc := DY.Bytes.AttackerKnows_le _ _ _ (le_append_of_le hle _) (hst c hc)

private theorem recvRk_attackerKnows_of_reachable (hreach : tr.Reachable reachability) :
    ∀ i (e : TrStE), (tr.at? i : Option TrStE) = some e →
      ∀ c ∈ e.st.state.recv, c.ratchetKey.AttackerKnows tr :=
  fun _ _ he => (reachability_of_steps recvRkSpec.TraceOk (EntrySpec.TraceOk.nil recvRkSpec)
    (fun _ _ => EntrySpec.TraceOk.append_inert rfl rfl rfl) (fun _ _ => EntrySpec.TraceOk.append_inert rfl rfl rfl)
    (fun _ _ => EntrySpec.TraceOk.append ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ _ => trivial⟩)
    (fun _ _ _ => EntrySpec.TraceOk.append ⟨fun _ h => (by cases h), fun _ _ => trivial, fun _ h => (by cases h)⟩)
    (fun _ _ _ _ => EntrySpec.TraceOk.append_inert rfl rfl rfl)
    (fun a b i r bh tr _ h => (recvRkHooks.aliceStart tr a b i r bh h trivial).1)
    (fun b a kh r mh pq sp tr _ h => (recvRkHooks.bobStart tr b a kh r mh pq sp h trivial).1)
    (fun me stH cL pq tr _ _ h => (recvRkHooks.messageEncrypt me stH cL pq h trivial).1)
    (fun me stH mH pq sp tr _ _ h => (recvRkHooks.messageDecrypt me stH mH pq sp h trivial).1)
    (fun me stH mH eH pq sp tr _ _ h => (recvRkHooks.messageDecryptSkipped me stH mH eH pq sp h trivial).1)
    hreach).at?_tr he |>.2

end DecryptStepAndRrk

/-! ### 3C. Concrete-to-Symbolic Witness Construction and Collision Split -/

private theorem tryFrom_serialized_kg {body : HwBytes} {m : SignalMessage}
    (htry : SignalMessage.tryFrom protoSignalCodec body = .ok m) : m.serialized = body := by
  simp only [SignalMessage.tryFrom, bind, Except.bind, Pure.pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at htry
  repeat (split at htry <;> try cases htry)
  rfl

private theorem gamma_mac_and_dec_of_branch_kg {interp : ExternInterpretation}
    (hmatch : RealPrimsMatchKg interp) {g : Ghost} {tr : ExecTrace} {st₀ : TRState}
    {s_old : Session HwBytes} {remIk : IdentityKey} {expected : Option HwBytes}
    {b pt newPqrState : HwBytes} {pqrKey : Salt} {parsed : SignalMessage}
    {mkGen : MessageKeyGenerator} {t₀ mkSeed : Bytes} {msg₀ : TRSignalMsg}
    (hrel : StateRel interp (realOpaqueSem interp) g st₀ (sessionToRecordRec s_old))
    (hks₀ : TRKeyShape interp (realOpaqueSem interp) g st₀)
    (hRem : s_old.state.remoteIdentity = some remIk)
    (hTryFrom : SignalMessage.tryFrom protoSignalCodec b = .ok parsed)
    (ht₀ : t₀ ∈ recvRepresentationsOnKg interp (realOpaqueSem interp) g tr b)
    (hparse₀ : parseTrSignalMsg t₀ = some msg₀)
    (hseed_eq : mkGen.seed = gamma interp (realOpaqueSem interp) g mkSeed)
    (hspqr_recv : (spqrV1 realCrypto.F realPqxdhPrims.K).recv s_old.state.pqRatchetState
      parsed.pqRatchet = .ok (newPqrState, pqrKey))
    (hMac : parsed.verifyMacWithAddresses (cryptoOf' (interpOfParams interp realPEParams)).F
      expected remIk s_old.state.localIdentity
      (mkGen.generateKeys (cryptoOf' (interpOfParams interp realPEParams)).F pqrKey).macKey = true)
    (hDec : (interpW (interpOfParams interp realPEParams)).dec
      (mkGen.generateKeys (cryptoOf' (interpOfParams interp realPEParams)).F pqrKey).cipherKey
      (mkGen.generateKeys (cryptoOf' (interpOfParams interp realPEParams)).F pqrKey).iv
      parsed.ciphertext = some pt) :
    let S := realOpaqueSem interp
    let k_own : Bytes := ({ st := st₀.spqr, msg := msg₀.pqRatchet } : DY.Spqr.RecvKey.SubF Bytes).pack
    s_old.state.pqRatchetState = gamma interp S g st₀.spqr ∧
    b.drop (b.length - 8) = gamma interp S g
      (computeMac (trMsgKeys k_own mkSeed).macKey st₀.peerIk st₀.myIk msg₀.wire) ∧
    interp aesCbcDecryptSymbol [parsed.ciphertext,
      gamma interp S g (trMsgKeys k_own mkSeed).cipherKey,
      (gamma interp S g (trMsgKeys k_own mkSeed).iv).take 16] = some pt := by
  let S := realOpaqueSem interp
  let k_own : Bytes := ({ st := st₀.spqr, msg := msg₀.pqRatchet } : DY.Spqr.RecvKey.SubF Bytes).pack
  obtain ⟨_, _, hspqr_pre, hloc_ser, ⟨rem0, hrem0, hrem_ser⟩, _⟩ :=
    stateRel_sessionToRecordRec_extract_TR interp S g st₀ s_old hrel
  cases Option.some.inj (hRem.symm.trans hrem0)
  have hfm := ht₀.2.2.2 msg₀ hparse₀
  have hk_own_gam := (gamma_spqrRecv_realOpaqueSem hmatch g st₀.spqr msg₀.pqRatchet
    s_old.state.pqRatchetState parsed.pqRatchet newPqrState pqrKey hspqr_pre.symm
    (hfm.2.2.2 parsed hTryFrom).2.2.1 hspqr_recv).2
  have hmkGen_eq : mkGen = ⟨gamma interp S g mkSeed, mkGen.counter⟩ := by
    cases mkGen; dsimp only at hseed_eq ⊢; rw [hseed_eq]
  obtain ⟨hck_eq, hmk_eq, hiv_eq, _⟩ :=
    Symbolic.Swarm.CREF.CliPure.TR.SendRetCoins.gamma_trMsgKeys_eq_generateKeys
      interp S g k_own mkSeed mkGen.counter pqrKey hk_own_gam
  have hF : (cryptoOf' (interpOfParams interp realPEParams)).F = sha256CompressFunction interp := by
    rw [cryptoOf'_interpOfParams_kg]; rfl
  refine ⟨hspqr_pre, ?_, ?_⟩
  · have hmac_ver := ((Bool.and_eq_true _ _).mp hMac).1
    rw [hF] at hmac_ver
    unfold SignalMessage.verifyMac CryptoGames.LibsignalSession.macLength at hmac_ver
    have hmac_eq := (beq_iff_eq.mp hmac_ver).symm
    rw [tryFrom_serialized_kg hTryFrom] at hmac_eq; rw [hmac_eq]
    exact Symbolic.Swarm.CREF.CliPure.TR.SendRetCoins.gamma_computeMac_tr interp S g
      (trMsgKeys k_own mkSeed).macKey st₀.peerIk st₀.myIk msg₀.wire remIk s_old.state.localIdentity
      (mkGen.generateKeys (sha256CompressFunction interp) pqrKey).macKey
      (hmkGen_eq ▸ hmk_eq) (hrem_ser.trans hks₀.peerIk_ser) (hloc_ser.trans hks₀.myIk_ser)
      (b.take (b.length - 8)) hfm.1.symm
  · rw [hF, interpW_interpOfParams_kg] at hDec
    dsimp only [interpW] at hDec
    rw [hmkGen_eq] at hDec; rwa [← hck_eq, ← hiv_eq]

private theorem append_networks_frame_kg (tr : ExecTrace) (ext : List Bytes) :
    (∀ stateIdx, sessionBaseKeys (runSteps (ext.map .network) tr) stateIdx =
      sessionBaseKeys tr stateIdx) ∧
    bobDoneBaseKeysKg (runSteps (ext.map .network) tr) = bobDoneBaseKeysKg tr ∧
    (∀ p idx, ((getLocalState p idx : Traceful TRState).run (runSteps (ext.map .network) tr)).1 =
      ((getLocalState p idx : Traceful TRState).run tr).1) ∧
    (∀ idx, isCurrentSnapshot tr idx = true →
      isCurrentSnapshot (runSteps (ext.map .network) tr) idx = true) ∧
    (∀ skIdx, skippedKeyUsedB (runSteps (ext.map .network) tr) skIdx =
      skippedKeyUsedB tr skIdx) := by
  have hcomp : ∀ i, (runSteps (ext.map .network) tr).getEventAt ComposedEvent i =
      tr.getEventAt ComposedEvent i := fun i => by
    simp only [DY.Trace.getEventAt_eq_1]
    rw [at?_non_net_runSteps_map_network (E := DY.ProtocolEvent.ExecEntryT ComposedEvent) (fun _ => rfl)]
  have hpq : ∀ i, (runSteps (ext.map .network) tr).getEventAt PQXDHEvent i =
      tr.getEventAt PQXDHEvent i := fun i => by
    simp only [DY.Trace.getEventAt_eq_1]
    rw [at?_non_net_runSteps_map_network (E := DY.ProtocolEvent.ExecEntryT PQXDHEvent) (fun _ => rfl)]
  have hfold : (∀ idx, isCurrentSnapshot tr idx = true →
      isCurrentSnapshot (runSteps (ext.map .network) tr) idx = true) ∧
      (∀ skIdx, skippedKeyUsedB (runSteps (ext.map .network) tr) skIdx = skippedKeyUsedB tr skIdx) := by
    clear hcomp hpq
    induction ext generalizing tr with
    | nil => exact ⟨fun _ h => h, fun _ => rfl⟩
    | cons m ms ih =>
      simp only [List.map_cons, runSteps, step_network_next]
      exact ⟨fun idx hc => (ih _).1 idx (by rw [isCurrentSnapshot_append_non_st tr _ rfl]; exact hc),
        fun skIdx => (ih _).2 skIdx |>.trans (skippedKeyUsedB_append_non_tr_a2 tr _ rfl skIdx)⟩
  refine ⟨fun stateIdx => ?_, ?_, fun p idx => by
      simp only [getLocalState_tr_fst, at?_non_net_runSteps_map_network (E := TrStE) (fun _ => rfl)],
    hfold.1, hfold.2⟩
  · unfold sessionBaseKeys DY.ExecTrace.getLocalStateAt
    rw [at?_non_net_runSteps_map_network (E := TrStE) (fun _ => rfl)]
    cases (tr.at? stateIdx : Option TrStE) with
    | none => rfl
    | some _ =>
      simp only [Option.map_some]; congr 1; unfold sessionHandshakeEvents
      rw [runSteps_map_network_length_kg]; simp only [hcomp, hpq]
      exact filterMap_range_eq_of_suffix_none (Nat.le_add_right tr.length ext.length)
        (fun _ _ => rfl) (fun j hj _ => by
          simp [DY.Trace.getEventAt_eq_1, at?_eq_none_of_le (E := DY.ProtocolEvent.ExecEntryT ComposedEvent) tr hj])
  · unfold bobDoneBaseKeysKg
    rw [runSteps_map_network_length_kg]; simp only [hpq]
    exact filterMap_range_eq_of_suffix_none (Nat.le_add_right tr.length ext.length)
      (fun _ _ => rfl) (fun j hj _ => by
        simp [DY.Trace.getEventAt_eq_1, at?_eq_none_of_le (E := DY.ProtocolEvent.ExecEntryT PQXDHEvent) tr hj])

private theorem two_networks_msg_at_kg (tr : ExecTrace) (t' pqSalt key : Bytes) :
    (runSteps ([t', pqSalt].map .network) tr).getMessageSentAt tr.length = some t' ∧
    (((runSteps ([t', pqSalt].map .network) tr).append (⟨key⟩ : DY.Network.ExecEntryT)).at?
      (tr.length + 1) : Option DY.Network.ExecEntryT) = some ⟨pqSalt⟩ ∧
    (((((runSteps ([t', pqSalt].map .network) tr).append (⟨32⟩ : DY.Random.ExecEntryT)).append
      (⟨key⟩ : DY.Network.ExecEntryT)).at? (tr.length + 1) :
      Option DY.Network.ExecEntryT)) = some ⟨pqSalt⟩ := by
  simp only [List.map_cons, List.map_nil, runSteps, step_network_next]
  have h1 : ((tr.append (⟨t'⟩ : DY.Network.ExecEntryT)).append
      (⟨pqSalt⟩ : DY.Network.ExecEntryT)).at? (tr.length + 1) =
      some (⟨pqSalt⟩ : DY.Network.ExecEntryT) := by
    rw [← append_length tr (⟨t'⟩ : DY.Network.ExecEntryT)]; exact at?_append_length _ _
  refine ⟨by rw [DY.Trace.getMessageSentAt_eq_1,
      Symbolic.Swarm.CREF.TR.RecvDec.at?_append_of_lt _ _ (by simp [append_length]), at?_append_length],
    by rwa [Symbolic.Swarm.CREF.TR.RecvDec.at?_append_of_lt _ _ (by simp [append_length])],
    by rw [Symbolic.Swarm.CREF.TR.RecvDec.at?_append_of_lt _ _ (by simp [append_length]),
      Symbolic.Swarm.CREF.TR.RecvDec.at?_append_of_lt _ _ (by simp [append_length])]; exact h1⟩

@[expose] def SignalMsgWrapSpecKg (interp : ExternInterpretation) (ks : KeygenSetup)
    (evs₁ : List CliEventKg) (ev : RunEvent) (body : HwBytes) (wrapped : Bool) : Prop :=
  (wrapped = false ∧ ev.input = wireWhisperTag :: body) ∨
  (wrapped = true ∧ ev.party = ks.bob ∧ ∃ p : PreKeyFields,
      parsePreKeyWire ev.input = some p ∧ p.message = body ∧
      ActiveBobBaseKeyMatchesKg (activeBobBaseKeyKg ks evs₁) p ∧
      p.identityKey.take 33 =
        ecKey (DY.Libsignal.Composed.Refinement.pubBytes interp (keygenIkSec ks.coinsA)))

private theorem signalMsgWrapSpecKg_runWrapped {interp : ExternInterpretation} {ks : KeygenSetup}
    {evs₁ : List CliEventKg} {ev : RunEvent} {peer : Address} {body : HwBytes} {wrapped : Bool}
    (hcmd : ev.cmd = .recv peer) (hwrap : SignalMsgWrapSpecKg interp ks evs₁ ev body wrapped) :
    runWrappedKg ev = wrapped := by
  unfold runWrappedKg; rw [hcmd]
  rcases hwrap with ⟨rfl, hin⟩ | ⟨rfl, _, p, hp, _, _, _⟩
  · simp [hin]
  · cases hin : ev.input with
    | nil => rw [hin] at hp; cases hp
    | cons tag rest =>
      rw [hin] at hp; unfold parsePreKeyWire at hp
      by_cases ht : tag = wirePrekeyTag
      · subst ht; rfl
      · simp [ht] at hp

private theorem signalMsgWrapSpecKg_recvBody {interp : ExternInterpretation} {ks : KeygenSetup}
    {evs₁ : List CliEventKg} {ev : RunEvent} {body : HwBytes} {wrapped : Bool}
    (hwrap : SignalMsgWrapSpecKg interp ks evs₁ ev body wrapped) :
    RecvBodyKg ev.input body := by
  rcases hwrap with ⟨_, hin⟩ | ⟨_, _, p, hp, hmsg, _, _⟩
  · rw [hin]; exact .inl ⟨rfl, rfl⟩
  · cases hin : ev.input <;> rw [hin] at hp
    · cases hp
    · exact .inr ⟨p, hp, hmsg.symm⟩

private theorem rk_and_recvCk_len_of_stateRel_kg {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {st : TRState} {s : Session HwBytes}
    (hrel : StateRel interp S g st (sessionToRecordRec s)) :
    (gamma interp S g st.rk).length = 32 ∧
    (∀ c ∈ st.recv, (gamma interp S g c.chainKey).length = 32) := by
  have hklen : ∀ k : BitVec 256, (keyToBytes32 k).length = 32 := fun _ => by simp [keyToBytes32]
  refine ⟨by
      have h1 := congrArg DY.Libsignal.Rust.SessionRec.rootKey hrel.2
      simp only [Symbolic.Swarm.CREF.TR.eraseSkipped, Symbolic.Swarm.CREF.TR.eraseUnmodelled,
        Symbolic.Swarm.CREF.TR.sessionOf, sessionToRecordRec, sessionToSessionRec] at h1
      rw [← h1]; exact hklen _,
    fun c hc => by
      have h1 := congrArg DY.Libsignal.Rust.SessionRec.receiverChains hrel.2
      simp only [Symbolic.Swarm.CREF.TR.eraseSkipped, Symbolic.Swarm.CREF.TR.eraseUnmodelled,
        Symbolic.Swarm.CREF.TR.sessionOf, sessionToRecordRec, sessionToSessionRec, List.map_map] at h1
      have hmem : (⟨serializedKey (gamma interp S g c.ratchetKey), [],
          some (c.index.toBitVec, gamma interp S g c.chainKey), []⟩ : ChainRec) ∈
          st.recv.map (fun c => (⟨serializedKey (gamma interp S g c.ratchetKey), [],
            some (c.index.toBitVec, gamma interp S g c.chainKey), []⟩ : ChainRec)) := List.mem_map.mpr ⟨c, hc, rfl⟩
      rw [← h1] at hmem
      obtain ⟨ch, _, hch⟩ := List.mem_map.mp hmem
      have hck_eq := congrArg ChainRec.chainKey hch
      dsimp only [Function.comp, receiverChainToChainRec] at hck_eq
      rcases hchk : ch.chainKey with _ | ck <;> rw [hchk] at hck_eq; · cases hck_eq
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hck_eq
      rw [← hck_eq.2]; exact hklen _⟩

private theorem pinCoins_some_eq_bytesToKey32_kg {coins : HwBytes} (hc : coins.length = 32) :
    pinCoins (some coins) = bytesToKey32 coins := by
  unfold pinCoins Symbolic.Swarm.CREF.CliPure.RpkCli.pureCoinsOf; dsimp only
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

private theorem recvCollision_iff_of_explains_agree {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {kb : KeygenBoot Rel ks}
    {S : OpaqueSymbolSemantics} {g g₁ : Ghost} {ss : List Step} {vis : List VisEntry}
    {evs : List CliEventKg} {t : Bytes}
    (hE : ExplainsKeygen interp kyber1024KeyPair ks kb S g ss vis evs)
    (haddr : g₁.addr = g.addr) (hσ : ∀ ts, ts < (runTraceN ks ss).length → g₁.σ ts = g.σ ts)
    (ht : t.AttackerKnows (runTraceN ks ss)) :
    RecvCollisionOnKeygen interp ks S g₁ (runTraceN ks ss) vis (honestSaltsOfKeygen ks ss) t ↔
    RecvCollisionOnKeygen interp ks S g (runTraceN ks ss) vis (honestSaltsOfKeygen ks ss) t := by
  have hreach := runSteps_reachable ss hE.2.2.2.1.2.1 hE.2.2.2.1.2.2.1
  have htr := traceEntriesLt_of_reachable interp S g (runTraceN ks ss).length hreach (Nat.le_refl _)
  exact recvCollisionOnKeygen_congr_of_gammaAgree
    (gammaAgreeLt_of_addr_sigma interp S haddr hσ) hreach (Nat.le_refl _) htr
    (visStampsLt_of_matchesEventsAtKeygen (Nat.le_refl _) htr hE.2.2.2.1.2.1
      hE.2.2.2.1.2.2.1 (DY.Trace.le_refl _) hE.2.2.2.2)
    (stampsLt_honestSaltsOfKeygen htr)
    (Symbolic.Swarm.CREF.TR.FreshSigma.attackerKnows_stampsLt htr.1 ht)

private theorem bob_ek_of_recInv_kg {interp : ExternInterpretation} {ks : KeygenSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step} {t : CliTurnKg}
    {evs₁ : List CliEventKg} {accepted : List HwBytes} {party : Participant}
    {s_old : Session HwBytes} {st₀ : TRState} {stateIdx : Nat} {p : PreKeyFields}
    (hi : StepInvAtKg interp ks S g ss t evs₁ accepted)
    (hbobBk : ∀ rr : RecordRec, t.records ks ks.bob = some (recordBytes rr) →
      activeBobBaseKeyKg ks evs₁ = some rr.current.aliceBaseKey)
    (hrec_old : t.records ks party = some (recordBytes (sessionToRecordRecPending s_old)))
    (hbob : party = ks.bob)
    (hst₀ : ((getLocalState party stateIdx : Traceful TRState).run (runTraceN ks ss)).1 = some st₀)
    (hcurr₀ : isCurrentSnapshot (runTraceN ks ss) stateIdx = true)
    (hact : ActiveBobBaseKeyMatchesKg (activeBobBaseKeyKg ks evs₁) p) :
    ∃ ek ∈ sessionBaseKeys (runTraceN ks ss) stateIdx,
      ecKey (gamma interp S g ek) = p.baseKey.take 33 := by
  have hrecB : t.records ks ks.bob = some (recordBytes (sessionToRecordRecPending s_old)) :=
    hbob ▸ hrec_old
  obtain ⟨ek, hek_mem, hek_eq⟩ := hi.bobBaseKey _ hrecB stateIdx st₀ (hbob ▸ hst₀) hcurr₀
  rw [hbobBk _ hrecB] at hact
  exact ⟨ek, hek_mem, hek_eq.symm.trans (Option.some.inj hact.1)⟩

private theorem modelAccepts_of_decryptOkBranch_kg {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} (hmatch : RealPrimsMatchKg interp)
    (hEq : ExternCryptoLawsHold interp) {ks : KeygenSetup} {kb : KeygenBoot Rel ks}
    {t : CliTurnKg} {evs₁ : List CliEventKg} {accepted : List HwBytes} {g : Ghost}
    {ss : List Step} {vis : List VisEntry} {ev : RunEvent} {peer : Address}
    {body out : HwBytes} {wrapped : Bool} {s_old : Session HwBytes} {s' : SessionState HwBytes}
    {parsed : SignalMessage} {msgType : MessageType} {expected : Option HwBytes} {t₀ : Bytes}
    (hE : ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g ss vis evs₁)
    (hi : StepInvAtKg interp ks (realOpaqueSem interp) g ss t evs₁ accepted)
    (hfit : SendsFitKg evs₁) (hsent : t.sent = sentBodiesKg evs₁)
    (hbobBk : (t.records ks ks.bob = none → activeBobBaseKeyKg ks evs₁ = none) ∧
      (∀ rr : RecordRec, t.records ks ks.bob = some (recordBytes rr) →
        activeBobBaseKeyKg ks evs₁ = some rr.current.aliceBaseKey))
    (hcmd : ev.cmd = .recv peer) (hex : ev.exit = some (0, out)) (hcoins : ev.coins.length = 32)
    (hwrap : SignalMsgWrapSpecKg interp ks evs₁ ev body wrapped)
    (hHon : PqFromHonestKg t.sent body)
    (hrec_old : t.records ks ev.party = some (recordBytes (sessionToRecordRecPending s_old)))
    (hTryFrom : SignalMessage.tryFrom protoSignalCodec body = .ok parsed)
    (hdec : SessionState.tryDecryptFromRecord realPEParams.C (pqxdhSpqrSession realPEParams)
      expected parsed msgType (bytesToKey32 ev.coins) s_old.state = (.ok out, s'))
    (ht₀ : t₀ ∈ recvRepresentationsOnKg interp (realOpaqueSem interp) g (runTraceN ks ss) body)
    (hNotCol : ¬ RecvCollisionOnKeygen interp ks (realOpaqueSem interp) g (runTraceN ks ss)
      vis (honestSaltsOfKeygen ks ss) t₀)
    (hNotResel : ¬ ReselectCollisionOnKeygen interp ks (realOpaqueSem interp) g (runTraceN ks ss)
      vis (honestSaltsOfKeygen ks ss) t₀) :
    ∃ t' ∈ recvRepresentationsOnKg interp (realOpaqueSem interp) g (runTraceN ks ss) body,
      ModelAcceptsTermAfterAttackerSendsKg interp kyber1024KeyPair ks kb
        (realOpaqueSem interp) g ss evs₁ ev t' := by
  let S := realOpaqueSem interp
  let tr := runTraceN ks ss
  let salts := honestSaltsOfKeygen ks ss
  let F := (cryptoOf' (interpOfParams interp realPEParams)).F
  have hF : F = sha256CompressFunction interp := by dsimp only [F]; rw [cryptoOf'_interpOfParams_kg]; rfl
  have hreach : tr.Reachable reachability := runSteps_reachable ss hE.2.2.2.1.2.1 hE.2.2.2.1.2.2.1
  have hnc := noCorruptReg_of_matchesEventsAtKeygen hE.2.2.2.2
  have hHon_evs : PqFromHonestKg (sentBodiesKg evs₁) body := hsent ▸ hHon
  obtain ⟨hp_ab, rr, st₀, stateIdx, hrr_or, hst₀_get, hcurr₀, hrel_rr, hsk_inv₀, hks₀, hnodup₀⟩ :=
    hi.recInv ev.party _ hrec_old
  obtain ⟨hrel₀, hrc_eq_rr⟩ := Symbolic.Proofs.DyWP.StepWP.recInv_extract_stateRel
    (hrr_or.imp Eq.symm fun ⟨r, h, hr⟩ => ⟨r, h.symm, hr⟩) hrel_rr
  obtain ⟨hrk_len₀, hck_len₀⟩ := rk_and_recvCk_len_of_stateRel_kg hrel₀
  have hst₀_at : TRStateStoredAt ev.party st₀ stateIdx tr := at?_eq_some_of_getLocalState_some hst₀_get
  have hst₀_avail : st₀ ∈ availableStatesKeygen ks tr :=
    mem_availableStatesKeygen_of_trStateStoredAt ks ss hst₀_at
  have hrk_recv_len₀ := hi.chist.1 st₀ hst₀_avail
  have hnodup_st₀ : (st₀.recv.map RecvChain.ratchetKey).Nodup :=
    List.Nodup.of_map (gamma interp S g) (by dsimp only [S]; rw [List.map_map]; exact hi.chist.2.2.2 st₀ hst₀_avail)
  obtain ⟨msg₀, hparse₀⟩ := Option.isSome_iff_exists.mp ht₀.2.2.1
  obtain ⟨remIk, r2, mkGen, newPqrState, pqrKey, hVer, hRem, hSpqr, hDec, _, hBranch⟩ :=
    tryDecryptFromRecord_realPEParams_branch hmatch hdec
  have hver₀ : msg₀.version = messageVersion := by
    have h1 := ((ht₀.2.2.2 msg₀ hparse₀).2.2.2 parsed hTryFrom).2.2.2.2
    have h2 : s_old.state.version.toNat = 4 := by
      simp [CryptoGames.LibsignalSession.SessionState.version,
        (stateRel_sessionToRecordRec_extract_TR interp S g st₀ s_old hrel₀).1]
    exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by simpa [messageVersion] using (by omega : msg₀.version.toNat = 4)))
  have hctr₀ : msg₀.counter = UInt32.ofBitVec parsed.counter :=
    UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq
      (by simpa using ((ht₀.2.2.2 msg₀ hparse₀).2.2.2 parsed hTryFrom).2.2.2.1))
  have hassemble : ∀ (g₁ : Ghost) (t' ptTerm pqSalt : Bytes) (skIdx? rng? : Option Nat),
      let m : Step := match skIdx? with
        | none => .messageDecrypt ev.party stateIdx tr.length (tr.length + 1) 0
        | some skIdx => .messageDecryptSkipped ev.party stateIdx tr.length skIdx (tr.length + 1) 0
      g₁.addr = g.addr → (∀ ts n, ts < tr.length → g₁.σ ts n = g.σ ts n) →
      t' ∈ recvRepresentationsOnKg interp S g₁ tr body → pqSalt.AttackerKnows tr →
      gamma interp S g₁ ptTerm = out →
      m.ok (runSteps ([t', pqSalt].map .network) tr) = true →
      (∀ rngIdx, rng? = some rngIdx → g₁.σ rngIdx 32 = ev.coins) →
      stepView m (runSteps ([t', pqSalt].map .network) tr) wrapped =
        ⟨.recv, [t'], if wrapped then .preKeyInner (sessionBaseKeys
            (runSteps ([t', pqSalt].map .network) tr) stateIdx) else .whisper, none⟩ ::
          ((rng?.map fun rngIdx => rngEntry (randTerm rngIdx 32)).toList ++
            [⟨.accept, [ptTerm], .single, none⟩]) →
      ∃ t_ret ∈ recvRepresentationsOnKg interp S g tr body,
        ModelAcceptsTermAfterAttackerSendsKg interp kyber1024KeyPair ks kb S g ss evs₁ ev t_ret := by
    intro g₁ t' ptTerm pqSalt skIdx? rng? m haddr₁ hσ₁ ht'_rep₁ hpqSalt_kn hpt_gam₁
      hok hrng_eq hview
    have hσ₁'' : ∀ ts, ts < tr.length → g₁.σ ts = g.σ ts := fun ts hlt => funext (hσ₁ ts · hlt)
    have htr_lt_g := traceEntriesLt_of_reachable interp S g tr.length hreach (Nat.le_refl _)
    have ht'_rep_g := (recvRepresentationsOnKg_congr_of_traceEntriesLt
      (gammaAgreeLt_of_addr_sigma interp S haddr₁ hσ₁'') htr_lt_g).mp ht'_rep₁
    have hE₁ := explainsKeygen_of_agree_stampsLt hE (Nat.le_refl _) haddr₁ hσ₁''
    let ext : List Bytes := [t', pqSalt]
    let pre : List Step := ext.map .network
    let tr_ext := runSteps pre tr
    have hpre_inv : ∀ x ∈ pre, x.cls = .invisible := fun _ hx => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; rfl
    have hpre_wf : StepsWF pre tr := stepsWF_map_network ext tr fun x hx => by
      simp only [ext, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> [exact ht'_rep₁.1; exact hpqSalt_kn]
    have hcurr_ext := (append_networks_frame_kg tr ext).2.2.2.1 stateIdx hcurr₀
    have hcls : m.cls = .party ∧ m.party? = some ev.party ∧ FitsCmdKg m ev.cmd ∧
        MatchesSetupPeerKg ks m ∧ m.decryptMsgIdx? = some tr.length ∧
        m.PreCond tr_ext ∧ m.LocalOk tr_ext ∧ m.stateLoad? = some (ev.party, stateIdx, true) := by
      dsimp only [m]; cases skIdx? <;>
        exact ⟨rfl, rfl, by simp [hcmd, FitsCmdKg], trivial, rfl,
          stepIn_preCond_of _ _ _ hcurr_ext, trivial, rfl⟩
    have hmwf' : ModelRunWFN ks (ss ++ pre ++ [m]) :=
      modelRunWFN_snoc_stateLoad_of_current_kg
        (modelRunWFN_append_noLoad hE₁.2.2.2.1 hpre_wf fun _ hx => by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; rfl)
        (by dsimp only [runTraceN, pre, ext]; rw [runSteps_append]; exact hcls.2.2.2.2.2.1)
        (by dsimp only [runTraceN, pre, ext]; rw [runSteps_append]; exact hcls.2.2.2.2.2.2.1)
        hcls.2.2.2.2.2.2.2 (by dsimp only [runTraceN, pre, ext]; rw [runSteps_append]; exact hcurr_ext)
    let inp : VisEntry :=
      ⟨.recv, [t'], if wrapped then .preKeyInner (sessionBaseKeys tr_ext stateIdx) else .whisper, none⟩
    let drs : List VisEntry := (rng?.map fun r => rngEntry (randTerm r 32)).toList
    let outs : List VisEntry := [⟨.accept, [ptTerm], .single, none⟩]
    let v : List VisEntry := inp :: (drs ++ outs)
    have hv_eq : stepView m tr_ext (runWrappedKg ev) = v := by
      rw [signalMsgWrapSpecKg_runWrapped hcmd hwrap, hview]
    have hv_cases : ∀ e ∈ v, e = inp ∨ (∃ r, rng? = some r ∧ e = rngEntry (randTerm r 32)) ∨
        e = ⟨.accept, [ptTerm], .single, none⟩ := fun e he => by
      cases rng? <;> simp only [v, drs, outs, Option.map_none, Option.map_some, Option.toList_none,
        Option.toList_some, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at he
      · exact he.imp_right Or.inr
      · rcases he with rfl | rfl | rfl <;> simp
    have hgwf' : GhostWFKeygen ks g₁ (vis ++ v) := by
      refine ⟨fun e he hk ts n hn hm => (List.mem_append.mp he).elim (hE₁.2.2.1.1 e · hk ts n hn hm) (fun h => by
          rcases hv_cases e h with rfl | ⟨r, hr, rfl⟩ | rfl <;> try cases hk
          have hv := congrArg (DY.Bytes.view? (SubF := DY.Random.Random)) (List.mem_singleton.mp hm)
          simp only [randTerm, DY.BytesView.view_pack, Option.some.injEq, DY.Random.Random.mk.injEq] at hv
          rcases hv with ⟨rfl, rfl⟩; rw [hrng_eq ts hr]; exact hcoins),
        hE₁.2.2.1.2.1,
        fun e he hk => (List.mem_append.mp he).elim (hE₁.2.2.1.2.2 e · hk) fun h => by
          rcases hv_cases e h with rfl | ⟨_, _, rfl⟩ | rfl <;> cases hk⟩
    have hbob_ek : ∀ (hbob : ev.party = ks.bob) (p : PreKeyFields),
        ActiveBobBaseKeyMatchesKg (activeBobBaseKeyKg ks evs₁) p →
        ∃ ek ∈ sessionBaseKeys tr stateIdx, ecKey (gamma interp S g₁ ek) = p.baseKey.take 33 :=
      fun hbob p hact => by
        obtain ⟨ek, hek_mem, hek_eq⟩ := bob_ek_of_recInv_kg hi hbobBk.2 hrec_old hbob hst₀_get hcurr₀ hact
        have hek_st := stampsLt_bobDoneBaseKeysKg htr_lt_g (mem_bobDoneBaseKeysKg_of_sessionBaseKeys hek_mem)
        exact ⟨ek, hek_mem, by
          rw [gammaAgreeLt_gamma (gammaAgreeLt_of_addr_sigma interp S haddr₁ hσ₁'') hek_st, hek_eq]⟩
    have hinp_bm : BytesMatchEntryKeygen interp kyber1024KeyPair ks S g₁ (inputKindKg ev) ev.input inp := by
      unfold BytesMatchEntryKeygen inputKindKg; rw [hcmd]
      rcases hwrap with ⟨rfl, hin⟩ | ⟨rfl, hbob, p, hp, hmsg, hact, hik⟩
      · exact ⟨rfl, ⟨t', rfl, by rw [hin, ht'_rep₁.2.1]⟩⟩
      · obtain ⟨ek, hek_mem, hek_eq⟩ := hbob_ek hbob p hact
        exact ⟨rfl, ⟨t', p, rfl, hp, hact.2, hik,
          ⟨ek, by rw [(append_networks_frame_kg tr ext).1]; exact hek_mem, hek_eq.symm⟩,
          hmsg.trans ht'_rep₁.2.1.symm⟩⟩
    have hdraws : DrawsMatchKeygen interp kyber1024KeyPair ks S g₁ drs ev.coins := by
      cases rng? with
      | none => exact ⟨[], (fun _ h => nomatch h), List.nil_prefix, .nil⟩
      | some rngIdx =>
        refine ⟨[ev.coins], (fun x hx hnil => by cases List.mem_singleton.mp hx; rw [hnil] at hcoins; cases hcoins),
          (by simp), .cons ⟨rfl, by
            simp only [rngEntry, List.map_cons, List.map_nil, List.cons.injEq, and_true]
            rw [gamma_randTerm_pos interp S g₁ rngIdx 32 (by omega), hrng_eq rngIdx rfl]⟩ .nil⟩
    have houts : OutputsMatchKeygen interp kyber1024KeyPair ks S g₁ ev outs (finalInitIdsKg evs₁) := by
      unfold OutputsMatchKeygen; rw [hex, hcmd]
      exact ⟨⟨.accept, [ptTerm], .single, none⟩, rfl, ⟨rfl, by simp [hpt_gam₁]⟩⟩
    have hreads : ReadsFaithfullyKeygen interp ks S g₁ tr_ext inp ev.input := by
      have ht'_ext : t' ∈ recvRepresentationsOnKg interp S g₁ tr_ext body :=
        ⟨DY.Bytes.AttackerKnows_le _ _ _ (runSteps_le (ext.map .network) tr) ht'_rep₁.1, ht'_rep₁.2⟩
      unfold ReadsFaithfullyKeygen
      rcases hwrap with ⟨rfl, hin⟩ | ⟨rfl, _, p, hp, hmsg, _, _⟩
      · simpa only [inp, hin, Bool.false_eq_true, ↓reduceIte] using ht'_ext
      · dsimp only [inp, ↓reduceIte]; intro p' hp'
        cases Option.some.inj (hp.symm.trans hp'); rwa [hmsg]
    have hpath : PathFaithfulAtKg interp ks S g₁ tr_ext (activeBobBaseKeyKg ks evs₁) m ev.input := by
      intro p' hp'
      rcases hwrap with ⟨rfl, hin⟩ | ⟨rfl, hbob, p, hp, _, hact, _⟩
      · rw [hin] at hp'; unfold parsePreKeyWire at hp'; simp [wireWhisperTag, wirePrekeyTag] at hp'
      · have hp_eq := Option.some.inj (hp'.symm.trans hp); subst p'
        obtain ⟨ek, hek_mem, hek_eq⟩ := hbob_ek hbob p hact
        cases skIdx? <;> exact ⟨hact, ek, (by rw [(append_networks_frame_kg tr ext).2.1]; exact mem_bobDoneBaseKeysKg_of_sessionBaseKeys hek_mem), hek_eq⟩
    have hrm : RunMatchesKeygen interp kyber1024KeyPair ks S g₁ tr_ext m ev v
        (finalInitIdsKg evs₁) (activeBobBaseKeyKg ks evs₁) :=
      ⟨hcls.1, hcls.2.1, hcls.2.2.1, hcls.2.2.2.1, hok, ⟨out, hex⟩, hv_eq.symm, inp, drs, outs, rfl,
        hinp_bm, hdraws, houts, hreads, hpath⟩
    have hM' : MatchesEventsKeygen interp kyber1024KeyPair ks S g₁
        (setupTraceN ks) (ss ++ pre ++ [m]) (evs₁ ++ [.run ev]) (vis ++ v) := by
      simpa only [List.append_assoc] using matchesEventsAtKeygen_snoc_run1 hpre_inv hE₁.2.2.2.2
        (by simpa only [finalInitIdsKg, activeBobBaseKeyKg, tr_ext, tr, runTraceN] using hrm)
    exact ⟨t', ht'_rep_g, ext, m, tr.length, g₁, vis ++ v,
      fun x hx => by rcases List.mem_cons.mp hx with rfl | hx
                     · exact ht'_rep₁.1
                     · rw [List.mem_singleton.mp hx]; exact hpqSalt_kn,
      hcls.2.2.2.2.1, haddr₁, hσ₁'', by rw [runTraceN, runSteps_append]; exact (two_networks_msg_at_kg tr t' pqSalt t').1,
      ⟨hE₁.1, hE₁.2.1, hgwf', hmwf', hM'⟩⟩
  have hwit : ∀ (g₁ : Ghost) (t₁ : Bytes) (msg₁ : TRSignalMsg) (mkSeed : Bytes)
      (ctx : TrialCtxKg) {b_p : Bool},
      ExplainsKeygen interp kyber1024KeyPair ks kb S g₁ ss vis evs₁ →
      StateRel interp S g₁ st₀ (sessionToRecordRec s_old) → TRKeyShape interp S g₁ st₀ →
      t₁ ∈ recvRepresentationsOnKg interp S g₁ tr body → parseTrSignalMsg t₁ = some msg₁ →
      msg₁.version = messageVersion → ¬ RecvCollisionOnKeygen interp ks S g₁ tr vis salts t₁ →
      ctx ∈ whisperTrialsKeygen interp ks S g₁ tr msg₁ → TrialCtxMatch ks tr st₀ msg₁ mkSeed ctx →
      mkGen.seed = gamma interp S g₁ mkSeed →
      parsed.verifyMacWithAddresses F expected remIk s_old.state.localIdentity
        (mkGen.generateKeys F pqrKey).macKey = true →
      (∃ ck₁ : Bytes, mkSeed = DY.KdfExtract.kdfExtract ck₁ (litByte 0x01)) →
      SpineRkK (·.AttackerKnows tr) (LoggedIkmRk tr) b_p mkSeed → Good tr mkSeed →
      ∃ (t' : Bytes) (msg' : TRSignalMsg) (ptTerm pqSalt spqr' key : Bytes),
        t' ∈ recvRepresentationsOnKg interp S g₁ tr body ∧ pqSalt.AttackerKnows tr ∧
        parseTrSignalMsg t' = some msg' ∧ msg'.version = msg₁.version ∧
        msg'.ratchetKey = msg₁.ratchetKey ∧ msg'.counter = msg₁.counter ∧
        DY.Spqr.spqrRecv st₀.spqr msg'.pqRatchet 0 = some (spqr', key) ∧
        msg'.mac = computeMac (trMsgKeys pqSalt mkSeed).macKey st₀.peerIk st₀.myIk msg'.wire ∧
        DY.SymEnc.symDec (trMsgKeys pqSalt mkSeed).cipherKey (trMsgKeys pqSalt mkSeed).iv
          msg'.ciphertext = some ptTerm ∧
        gamma interp S g₁ ptTerm = out := fun g₁ t₁ msg₁ mkSeed ctx {_} hE₁ hrel₁ hks₁ ht₁ hp₁
      hv₁ hnc₁ hctx hctx_m hseed_mk hMac hkdf hsp hgd => by
    let k_own : Bytes := ({ st := st₀.spqr, msg := msg₁.pqRatchet } : DY.Spqr.RecvKey.SubF Bytes).pack
    have hk_own : k_own ∈ ctx.ownSalts := by
      rw [hctx_m.2.2.1]; exact List.mem_map.mpr ⟨st₀, List.mem_filter.mpr ⟨hst₀_avail, beq_self_eq_true _⟩, rfl⟩
    obtain ⟨_, hMacBytes, hDecOk⟩ :=
      gamma_mac_and_dec_of_branch_kg hmatch hrel₁ hks₁ hRem hTryFrom ht₁ hp₁ hseed_mk hSpqr hMac hDec
    have hik_ok := serIkRand32Ok_of_mem_availableStatesKeygen hreach
      (noCorruptReg_of_matchesEventsAtKeygen hE₁.2.2.2.2) hst₀_avail
    obtain ⟨t', msg', ptTerm, pqSalt, ht'_mem, _, hpqSalt_kn, _, hparse',
      hver', hrk', hctr', _, hempty', hmac', hdec', hpt_gam⟩ :=
      (recv_mac_authentic_or_seed_known_kg hEq hE₁.2.2.1 hE₁.2.2.2.2 hreach hTryFrom ht₁ hp₁ hv₁
        hnc₁ hst₀_avail hctx hctx_m hk_own hkdf hsp hgd hMacBytes hDecOk).elim
        (forged_decrypt_rep_of_seedKnown_kg hEq hE₁.2.2.2.1.2.2.1 hE₁.2.2.2.2 hfit hHon_evs
          hTryFrom ht₁ hp₁ hik_ok.2.2.2 hik_ok.2.2.1 hMacBytes hDecOk) id
    obtain ⟨spqr', key, hstep⟩ := spqrRecv_zero_isSome_of_not_empty_of_initDir hempty'
      (Symbolic.Proofs.DyWP.TraceWP.spqrInitDirOK_of_getLocalState_runTraceN ks ss hst₀_get)
    exact ⟨t', msg', ptTerm, pqSalt, spqr', key, ht'_mem, hpqSalt_kn,
      hparse', hver', hrk', hctr', hstep, hmac', hdec', hpt_gam⟩
  cases hBranch with
  | skipped ck hFind hLt hTake hMac =>
    obtain ⟨_, ch, _, _, hch, hsrk, _, _, hmk_ctr, hmk_mem, _, _⟩ :=
      Proofs.libsignal.RngG.CliPure.R3.takeSkippedKey_ok_some_inv hTake
    let c_k := receiverChainToChainRec ch
    have hmk_pair : (parsed.counter, mkGen.seed) ∈ c_k.messageKeys := by
      have h := List.mem_map_of_mem (f := fun mk : MessageKeyGenerator => (mk.counter, mk.seed)) hmk_mem
      rwa [hmk_ctr] at h
    obtain ⟨pk, rIdx, srcIdx, skIdx, mkSeed, hlog, hsu_b, _, hseed_eq, hpk_ser, hfind_pk⟩ :=
      hsk_inv₀ c_k (hrc_eq_rr ▸ List.mem_map_of_mem (List.mem_of_getElem? hch)) _ hmk_pair
    have hlog_at : (tr.at? skIdx : Option TREntry) =
        some ⟨SkippedKeyStored (st₀.sessionInfo ev.party) pk (UInt32.ofBitVec parsed.counter)
          mkSeed rIdx srcIdx⟩ := (DY.Trace.EventLoggedAt_eq_1 ..).mp hlog
    have hγ_pk : gamma interp S g pk = gamma interp S g msg₀.ratchetKey := by
      have hser : ecKey (gamma interp S g pk) = parsed.senderRatchetKey.serialize :=
        hpk_ser.symm.trans (congrArg PublicKey.serialize hsrk)
      unfold ecKey PublicKey.serialize at hser
      exact (List.cons.inj hser).2.trans ((ht₀.2.2.2 msg₀ hparse₀).2.2.2 parsed hTryFrom).2.1.symm
    have hpk_stored : pk ∈ storedRatchetKeysKeygen ks tr msg₀ := by
      refine List.mem_append_right _ (List.mem_filterMap.mpr
        ⟨skIdx, List.mem_range.mpr (lt_length_of_at?_some hlog_at), ?_⟩)
      rw [DY.Trace.getEventAt_eq_1, hctr₀, hlog_at]
      have hany : (availableStatesKeygen ks tr).any
          (fun st => (findRecvChain st.toDRState.recv pk).isSome) = true :=
        List.any_eq_true.mpr ⟨st₀, hst₀_avail, hfind_pk⟩
      simp [hany]
    obtain ⟨t₁, msg₁, ht₁_rep, hparse₁, hres₁, hNotCol₁⟩ := reselect_noCol_kg hTryFrom ht₀ hparse₀
      hNotCol hNotResel hpk_stored hγ_pk
      (Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.pk_attackerKnows_of_skippedKeyStored hreach hlog)
    have hver₁ : msg₁.version = messageVersion := hres₁.2.1.trans hver₀
    have hctr₁ : msg₁.counter = UInt32.ofBitVec parsed.counter := hres₁.2.2.1.trans hctr₀
    obtain ⟨ctx, hctx_mem, hctx_m⟩ :=
      whisperTrialsKeygen_mem_of_skippedKeyStored interp ks S g tr hver₁ hst₀_avail hfind_pk
        (hctr₁ ▸ hlog) (by rw [hres₁.1])
    obtain ⟨t', msg', ptTerm, pqSalt, _, key, ht'_rep, hpqSalt_kn, hparse', hver', hrk', hctr',
        hspqr_step, hmac', hdec', hpt_gam⟩ :=
      hwit g t₁ msg₁ mkSeed ctx hE hrel₀ hks₀ ht₁_rep hparse₁ hver₁ hNotCol₁ hctx_mem hctx_m
        hseed_eq.symm hMac
        (Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.exists_kdfCk_of_skippedKeyStored hreach hlog)
        (spineRkK_of_skippedKeyStored_runTraceN hnc hreach hlog)
        (Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.good_of_skippedKeyStored hreach hlog)
    have hfr := append_networks_frame_kg tr [t', pqSalt]
    have h2 := two_networks_msg_at_kg tr t' pqSalt key
    have hstep := step_decryptSkipped_all_kg (by rw [hfr.2.2.1]; exact hst₀_get) h2.1 hparse' (hver'.trans hver₁)
      (by rw [at?_non_net_runSteps_map_network (E := TREntry) (fun _ => rfl), hrk', hres₁.1, hctr', hctr₁]; exact hlog_at)
      (by rw [hfr.2.2.2.2]; simpa using hsu_b) hspqr_step ⟨h2.2.1, hmac', hdec'⟩ (by rw [hrk', hres₁.1]; exact hfind_pk)
    exact hassemble g t' ptTerm pqSalt (some skIdx) none
      rfl (fun _ _ _ => rfl) ht'_rep hpqSalt_kn hpt_gam hstep.1 (fun _ h => by cases h) (hstep.2.2 wrapped)
  | existing ck ck_adv ck_next r_adv hFind hNotLt hJump hAdv hNext hSet hMkGen hMac =>
    rw [show (cryptoOf' (interpOfParams interp realPEParams)).F = sha256CompressFunction interp from hF]
      at hAdv hNext hMkGen
    obtain ⟨_, _, c, _, mkSeed, c', _, hc_at, hfind_c, _, htheir_c, _, _, hcons_c, hseed_eq,
        _, _, _, _, _, _⟩ := stateRel_and_consumeMessageKey_of_existing_tr interp S g hrel₀
      hnodup_st₀ hck_len₀ (spqr' := st₀.spqr) rfl hFind hNotLt hJump hAdv hNext hSet
    have hc_mem : c ∈ st₀.recv := List.mem_of_getElem? hc_at
    have hγ_rk : gamma interp S g c.ratchetKey = gamma interp S g msg₀.ratchetKey := by
      have h1 : parsed.senderRatchetKey.bytes.toList = gamma interp S g c.ratchetKey := by
        rw [htheir_c]; exact Proofs.libsignal.RngG.CliPure.DecCrypto.vec32_toList_of_length_eq_32 _ (hrk_recv_len₀ c hc_mem)
      exact h1.symm.trans ((ht₀.2.2.2 msg₀ hparse₀).2.2.2 parsed hTryFrom).2.1.symm
    have hrk_stored : c.ratchetKey ∈ storedRatchetKeysKeygen ks tr msg₀ :=
      List.mem_append_left _ (List.mem_flatMap.mpr ⟨st₀, hst₀_avail, List.mem_map_of_mem hc_mem⟩)
    have hrk_ak := recvRk_attackerKnows_of_reachable hreach stateIdx ⟨⟨ev.party, st₀⟩⟩ hst₀_at c hc_mem
    obtain ⟨t₁, msg₁, ht₁_rep, hparse₁, hres₁, hNotCol₁⟩ :=
      reselect_noCol_kg hTryFrom ht₀ hparse₀ hNotCol hNotResel hrk_stored hγ_rk hrk_ak
    have hver₁ : msg₁.version = messageVersion := hres₁.2.1.trans hver₀
    have hctr₁ : msg₁.counter = UInt32.ofBitVec parsed.counter := hres₁.2.2.1.trans hctr₀
    have hrecvSeed : recvSeed st₀ msg₁ = some mkSeed := by
      unfold recvSeed; simp only [hver₁, ↓reduceIte]; unfold recvChainFor
      rw [hres₁.1, hfind_c]; dsimp only; rw [hctr₁, hcons_c]; rfl
    obtain ⟨ctx, hctx_mem, hctx_m⟩ :=
      whisperTrialsKeygen_mem_of_recvSeed interp ks S g tr hst₀_avail hrecvSeed
    obtain ⟨t', msg', ptTerm, pqSalt, _, key, ht'_rep, hpqSalt_kn, hparse', hver', hrk', hctr',
        hspqr_step, hmac', hdec', hpt_gam⟩ :=
      hwit g t₁ msg₁ mkSeed ctx hE hrel₀ hks₀ ht₁_rep hparse₁ hver₁ hNotCol₁ hctx_mem hctx_m
        (hMkGen ▸ hseed_eq) hMac
        ⟨_, (Symbolic.Swarm.CREF.TR.G1.consumeMessageKey_eq_spine hcons_c).1⟩
        (spineRkK_recvSeed_runTraceN hnc hst₀_avail (hres₁.1.symm ▸ hrk_ak) hrecvSeed)
        (Symbolic.Swarm.CREF.TR.G1.Spine.good_of_recvSeed
          (Symbolic.Swarm.CREF.TR.G1.Spine.recvLinkStored_of_reachable hreach) hst₀_at hrecvSeed)
    have hfr := append_networks_frame_kg tr [t', pqSalt]
    have h2 := two_networks_msg_at_kg tr t' pqSalt key
    have hstep := step_decrypt_noRatchet_all_kg (by rw [hfr.2.2.1]; exact hst₀_get) h2.1 hparse' (hver'.trans hver₁)
      (by rw [hrk', hres₁.1]; exact hfind_c) (by rw [hctr', hctr₁]; exact hcons_c)
      hspqr_step ⟨h2.2.1, hmac', hdec'⟩
    exact hassemble g t' ptTerm pqSalt none none
      rfl (fun _ _ _ => rfl) ht'_rep hpqSalt_kn hpt_gam hstep.1 (fun _ h => by cases h) (hstep.2.2 wrapped)
  | ratchet ck_r ck_adv ck_next r1 r_adv hFindNone hStep hNotLt hJump hAdv hNext hSet hMkGen hMac =>
    let rngIdx : Nat := tr.length + 2
    let g₁ : Ghost := { g with σ := fun ts n => if ts = rngIdx ∧ n = 32 then ev.coins else g.σ ts n }
    have hσ₁ : ∀ ts n, ts < tr.length → g₁.σ ts n = g.σ ts n := fun ts n hlt => by
      dsimp only [g₁]; rw [ite_eq_right]; intro h; omega
    have hσ₁'' : ∀ ts, ts < tr.length → g₁.σ ts = g.σ ts := fun ts hlt => funext (hσ₁ ts · hlt)
    have hrng₁ : g₁.σ rngIdx 32 = ev.coins := by simp [g₁]
    have hE₁ := explainsKeygen_of_agree_stampsLt hE (Nat.le_refl _) (rfl : g₁.addr = g.addr) hσ₁''
    have htr_lt := traceEntriesLt_of_reachable interp S g tr.length hreach (Nat.le_refl _)
    have hst₀_sl := stateStampsLt_availableStatesKeygen htr_lt hst₀_avail
    have hga_rev := gammaAgreeLt_of_addr_sigma interp S (g := g) (g₁ := g₁) rfl hσ₁''
    have hrel₁ := stateRel_congr_of_gammaAgree hga_rev hst₀_sl hrel₀
    have hks₁ := trKeyShape_congr_of_gammaAgree hga_rev hst₀_sl hks₀
    obtain ⟨hrk_len₁, hck_len₁⟩ := rk_and_recvCk_len_of_stateRel_kg hrel₁
    have ht₀_rep₁ := (recvRepresentationsOnKg_congr_of_traceEntriesLt hga_rev htr_lt).mpr ht₀
    have hNotCol₁ : ¬ RecvCollisionOnKeygen interp ks S g₁ tr vis salts t₀ := by
      rwa [recvCollision_iff_of_explains_agree hE (rfl : g₁.addr = g.addr) hσ₁'' ht₀.1]
    have hpk_gam₁ : gamma interp S g₁ msg₀.ratchetKey = parsed.senderRatchetKey.bytes.toList :=
      ((ht₀_rep₁.2.2.2 msg₀ hparse₀).2.2.2 parsed hTryFrom).2.1
    have hStep' : exec (CryptoGames.LibsignalSession.RatchetState.dhRatchetStep (cryptoOf' interp)
        parsed.senderRatchetKey (pinCoins (some ev.coins)))
        (ratchetStateOf s_old.state) = (.ok ck_r, r1) := by
      rw [pinCoins_some_eq_bytesToKey32_kg hcoins, ← cryptoOf'_interpOfParams_kg interp realPEParams]
      exact hStep
    rw [show (cryptoOf' (interpOfParams interp realPEParams)).F = sha256CompressFunction interp from hF]
      at hAdv hNext hMkGen
    obtain ⟨hfind_none, _, mkSeed, c', hcons_r, hseed_eq, _, _, _, _, _, _, _, _⟩ :=
      stateRel_and_consumeMessageKey_of_dhRatchetStep_tr interp S g₁ hEq (fun _ b => b) (fun _ b => b)
        hrel₁ hrk_len₁ hks₁.dhs_len hck_len₁
        (Proofs.libsignal.RngG.CliPure.R3.publicKey_eq_vec32_of_toList_eq hpk_gam₁.symm).1
        (hpk_gam₁ ▸ parsed.senderRatchetKey.bytes.2) hrng₁ hcoins (spqr' := st₀.spqr) rfl
        hFindNone hStep' hNotLt (by
          obtain ⟨_, _, _, _, _, _, _, hr1_eq⟩ := Proofs.libsignal.RngG.R3.dhRatchetStep_ok_inv hStep
          simpa [hr1_eq, ratchetStateOf] using hJump) hAdv hNext hSet
    have hlow := x25519LowOrder_false_of_dhRatchetStep_ok_tr interp S g₁ hEq
      (fun _ b => b) (fun _ b => b) hpk_gam₁.symm hStep'
    have hrecvSeed : recvSeed st₀ msg₀ = some mkSeed := by
      unfold recvSeed; simp only [hver₀, ↓reduceIte]; unfold recvChainFor
      rw [hfind_none]; simp only [hlow, Bool.false_eq_true, ↓reduceIte]
      rw [hctr₀]; exact congrArg (Option.map Prod.fst) hcons_r
    obtain ⟨ctx, hctx_mem, hctx_m⟩ :=
      whisperTrialsKeygen_mem_of_recvSeed interp ks S g₁ tr hst₀_avail hrecvSeed
    obtain ⟨t', msg', ptTerm, pqSalt, _, key, ht'_rep₁, hpqSalt_kn, hparse', hver', hrk', hctr',
        hspqr_step, hmac', hdec', hpt_gam₁⟩ :=
      hwit g₁ t₀ msg₀ mkSeed ctx hE₁ hrel₁ hks₁ ht₀_rep₁ hparse₀ hver₀ hNotCol₁ hctx_mem hctx_m
        (hMkGen ▸ hseed_eq) hMac
        ⟨_, (Symbolic.Swarm.CREF.TR.G1.consumeMessageKey_eq_spine hcons_r).1⟩
        (spineRkK_recvSeed_runTraceN hnc hst₀_avail
          (Symbolic.Swarm.CREF.TR.attackerKnows_ratchetKey_and_wire_of_parseTrSignalMsg ht₀.1 hparse₀).1
          hrecvSeed)
        (Symbolic.Swarm.CREF.TR.G1.Spine.good_of_recvSeed
          (Symbolic.Swarm.CREF.TR.G1.Spine.recvLinkStored_of_reachable hreach) hst₀_at hrecvSeed)
    have htr_ext_len : (runSteps ([t', pqSalt].map .network) tr).length = rngIdx := by
      simpa [rngIdx] using runSteps_map_network_length_kg tr [t', pqSalt]
    have hstep := step_decrypt_ratchet_all_kg (by rw [(append_networks_frame_kg tr [t', pqSalt]).2.2.1]; exact hst₀_get)
      (two_networks_msg_at_kg tr t' pqSalt key).1 hparse' (hver'.trans hver₀)
      (hrk' ▸ hfind_none) (hrk' ▸ hlow) (by rw [htr_ext_len, hrk', hctr', hctr₀]; exact hcons_r)
      hspqr_step ⟨(two_networks_msg_at_kg tr t' pqSalt key).2.2, hmac', hdec'⟩
    exact hassemble g₁ t' ptTerm pqSalt none (some rngIdx)
      rfl hσ₁ ht'_rep₁ hpqSalt_kn hpt_gam₁ hstep.1 (fun r hr => by cases Option.some.inj hr; exact hrng₁)
      (by have h := hstep.2.2 wrapped; rw [htr_ext_len] at h; simpa using h)

theorem try_extend_signalMsg_witness_kg {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} (hmatch : RealPrimsMatchKg interp)
    (hEq : ExternCryptoLawsHold interp) {ks : KeygenSetup} {kb : KeygenBoot Rel ks}
    {t : CliTurnKg} {evs₁ : List CliEventKg} {accepted : List HwBytes} {ev : RunEvent}
    {peer : Address} {body out : HwBytes} {wrapped : Bool} {s_old : Session HwBytes}
    {s' : SessionState HwBytes} {parsed : SignalMessage} {msgType : MessageType}
    {expected : Option HwBytes} (hinv : StepInvKg interp ks kb t evs₁ accepted)
    (hcmd : ev.cmd = .recv peer) (hex : ev.exit = some (0, out)) (hcoins : ev.coins.length = 32)
    (hwrap : SignalMsgWrapSpecKg interp ks evs₁ ev body wrapped)
    (hHon : PqFromHonestKg t.sent body)
    (hrec_old : t.records ks ev.party = some (recordBytes (sessionToRecordRecPending s_old)))
    (hTryFrom : SignalMessage.tryFrom protoSignalCodec body = .ok parsed)
    (hdec : SessionState.tryDecryptFromRecord realPEParams.C (pqxdhSpqrSession realPEParams)
      expected parsed msgType (bytesToKey32 ev.coins) s_old.state = (.ok out, s')) :
    (∃ g ss vis, ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g ss vis
        (evs₁ ++ [.run ev]) ∧
      ¬ ReadCollisionKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g ss
        (evs₁ ++ [.run ev])) ∨
    (∃ g ss vis, ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g ss vis evs₁ ∧
      NextEventCollidesKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g ss vis evs₁ ev) := by
  let S := realOpaqueSem interp
  by_cases hExt : ∃ g ss vis, ExplainsKeygen interp kyber1024KeyPair ks kb S g ss vis
      (evs₁ ++ [.run ev]) ∧ ¬ ReadCollisionKeygen interp kyber1024KeyPair ks S g ss (evs₁ ++ [.run ev])
  · exact Or.inl hExt
  · right
    obtain ⟨g0, ss0, vis0, hE0, hnrc0⟩ := hinv.witness
    refine ⟨g0, ss0, vis0, hE0, ?_⟩
    have hSigOnly : SignalMsgAcceptedOnlyViaCollisionKg interp kyber1024KeyPair ks kb S g0 ss0 evs₁ ev body := by
      refine ⟨by
          obtain ⟨_, _, _, _, hmac_len, _, hbuild⟩ := exists_trWire_rep_with_pqTerm_kg (tr := runTraceN ks ss0)
            hTryFrom (x25519KeyTerm parsed.senderRatchetKey.bytes.toList)
            (litOf parsed.ciphertext) (litOf parsed.pqRatchet)
            (knows_x25519KeyTerm _ _) (knows_litOf _ _) (knows_litOf _ _)
            (gamma_x25519KeyTerm interp S g0 _ parsed.senderRatchetKey.bytes.2) (gamma_litOf interp S g0 _)
          exact ⟨_, (hbuild (litOf (body.drop (body.length - 8))) (knows_litOf _ _)
            (by rw [length_litOf]; exact hmac_len) (gamma_litOf interp S g0 _)
            (spqrHeadedKg_litOf _)).2.2.2.2.2.2.2.2 (gamma_litOf interp S g0 _)⟩,
        fun g' ss' vis' hE' hnrc' => ?_⟩
      by_cases hAllCol : ∀ t0 ∈ recvRepresentationsOnKg interp S g' (runTraceN ks ss') body,
          RecvCollisionOnKeygen interp ks S g' (runTraceN ks ss') vis' (honestSaltsOfKeygen ks ss') t0 ∨
          ReselectCollisionOnKeygen interp ks S g' (runTraceN ks ss') vis' (honestSaltsOfKeygen ks ss') t0
      · exact Or.inl hAllCol
      · right
        push Not at hAllCol
        obtain ⟨t0, ht0_rep, hnc0, hnrs0⟩ := hAllCol
        refine ⟨modelAccepts_of_decryptOkBranch_kg hmatch hEq hE' (hinv.clean g' ss' vis' hE' hnrc')
          hinv.sendsFit hinv.sentMatch hinv.bobActiveBk hcmd hex hcoins hwrap hHon hrec_old
          hTryFrom hdec ht0_rep hnc0 hnrs0, fun t_acc ht_acc hacc => ?_⟩
        obtain ⟨ext, m, msgIdx, g₁, vis₁, hext_kn, hdmsg, haddr₁, hσ₁, hmsg_at, hE₁⟩ := hacc
        have hrc₁ : ReadCollisionKeygen interp kyber1024KeyPair ks S g₁
            (ss' ++ ext.map .network ++ [m]) (evs₁ ++ [.run ev]) := by
          by_contra hnrc₁; exact hExt ⟨g₁, ss' ++ ext.map .network ++ [m], vis₁, hE₁, hnrc₁⟩
        have hreach' := runSteps_reachable ss' hE'.2.2.2.1.2.1 hE'.2.2.2.1.2.2.1
        have htr' := traceEntriesLt_of_reachable interp S g' _ hreach' (Nat.le_refl _)
        have hE'₁ := explainsKeygen_of_agree_stampsLt hE' (Nat.le_refl _) haddr₁ hσ₁
        have hnrc'₁ := readCollisionKeygen_congr_of_gammaAgree
          (gammaAgreeLt_of_addr_sigma interp S haddr₁ hσ₁)
          (gammaAgreeLt_rev_of_addr_sigma interp S haddr₁ hσ₁) hE'.2.2.2.1 (Nat.le_refl _) htr' hnrc'
        by_contra hnc_acc
        have hnc_acc₁ : ¬ RecvCollisionOnKeygen interp ks S g₁ (runTraceN ks ss') vis'
            (honestSaltsOfKeygen ks ss') t_acc := by
          rwa [recvCollision_iff_of_explains_agree hE' haddr₁ hσ₁ ht_acc.1]
        have hnc_ext : ¬ RecvCollisionOnKeygen interp ks S g₁ (runTraceN ks (ss' ++ ext.map .network)) vis'
            (honestSaltsOfKeygen ks ss') t_acc := by
          rw [runTraceN, runSteps_append]
          exact (recvCollisionOnKeygen_append_networks_iff (tr := runTraceN ks ss') hext_kn).not.mpr hnc_acc₁
        cases m <;> simp [Step.decryptMsgIdx?] at hdmsg <;> subst hdmsg
        all_goals
          apply Symbolic.Proofs.DyWP.GhostFrame.not_readCollisionKeygen_snoc_run1
            hE'₁.2.2.2.2 hnrc'₁ (fun _ hx => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; rfl)
            (by simp [Step.cls]) ?_ hrc₁
          rintro ⟨_, t, _, ht_at, hrc⟩
          cases Option.some.inj (hmsg_at.symm.trans ht_at); exact hnc_ext hrc
    unfold NextEventCollidesKeygen; rw [hcmd]; refine ⟨⟨out, hex⟩, ?_⟩
    rcases hwrap with ⟨_, hin⟩ | ⟨_, hbob, p, hp, hmsg, hact, hik⟩
    · rw [hin]; exact Or.inl ⟨rfl, hSigOnly⟩
    · cases hin : ev.input with
      | nil => rw [hin] at hp; cases hp
      | cons _ _ =>
        rw [hin] at hp; refine Or.inr ⟨p, hp, Or.inl ⟨hact, ?_, hik, hmsg ▸ hSigOnly⟩⟩
        have hi0 := hinv.clean g0 ss0 vis0 hE0 hnrc0
        obtain ⟨_, _, st₀, stateIdx, _, hst₀_get, hcurr₀, _⟩ := hi0.recInv ev.party _ hrec_old
        obtain ⟨ek, hek_mem, hek_eq⟩ := bob_ek_of_recInv_kg hi0 hinv.bobActiveBk.2 hrec_old hbob hst₀_get hcurr₀ hact
        exact ⟨ek, mem_bobDoneBaseKeysKg_of_sessionBaseKeys hek_mem, hek_eq.symm⟩

/-! ## 4. Universal `StepInvAtKg` Preservation Across Symbolic Decrypt Steps -/

section DecInvHelpers
variable {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
  {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace}
  {me : Participant} {stateIdx msgIdx skIdx pqIdx : Nat} {spqrMsgIdx : UInt32}

private def SeedAtCounterOfSessionKg (tr : ExecTrace) (s : SessionInfo) (n : UInt32) (r : Nat)
    (seed : Bytes) : Prop :=
  1 ≤ r ∧ ∃ d ikm dh₁ ck₀, Symbolic.Swarm.COMPOSED.CompRatchet.CompSessionAt tr s d ikm dh₁ ∧
    Symbolic.Swarm.COMPOSED.CompRatchet.CompChainRootFrom1 dh₁ ikm (r - 1) ck₀ ∧
    seed = (kdfCk (chainKeyAt ck₀ n.toNat)).2

private theorem seedAtCounter_of_skippedKeyStored_kg (hreach : tr.Reachable reachability)
    {s : SessionInfo} {pk seed : Bytes} {n : UInt32} {rIdx srcIdx : Nat}
    (hsk : tr.EventLoggedAt (SkippedKeyStored s pk n seed rIdx srcIdx) skIdx) :
    SeedAtCounterOfSessionKg tr s n rIdx seed := by
  obtain ⟨hpos, _, d, ikm, dh₁, ck₀, hsess, hroot, hseed⟩ :=
    (compScheduleInv_reachable hreach).eventOK _ ⟨skIdx, hsk⟩
  exact ⟨hpos, d, ikm, dh₁, ck₀, hsess, hroot, hseed⟩

private theorem seedAtCounter_of_recvChain_kg (hreach : tr.Reachable reachability)
    {p : Participant} {st : TRState} {c c' : RecvChain} {n : UInt32} {seed : Bytes}
    (hst : ((getLocalState p stateIdx : Traceful TRState).run tr).1 = some st)
    (hc : c ∈ st.recv) (hcons : consumeMessageKey c n = some (seed, c')) :
    SeedAtCounterOfSessionKg tr (st.sessionInfo p) n c.rIdx seed := by
  obtain ⟨_, _, _, ⟨d, ikm, dh₁, hsess, _, _, hrecv⟩, _⟩ :=
    (compScheduleInv_reachable hreach).stateOK p st stateIdx (at?_eq_some_of_getLocalState_some hst)
  obtain ⟨_, _, _, _, _, ck₀, hroot, _, hseed, _⟩ :=
    Symbolic.Swarm.COMPOSED.CompRatchet.consumeMessageKey_compSchedule (hrecv c hc) hcons
  exact ⟨(hrecv c hc).1, d, ikm, dh₁, ck₀, hsess, hroot, hseed⟩

private theorem receiveMessage_at?_inv_kg {idx : Nat} {m : Bytes}
    (h : ((DY.Network.receiveMessage idx).run tr).1 = some m) :
    (tr.at? idx : Option DY.Network.ExecEntryT) = some ⟨m⟩ := by
  rw [DY.Network.receiveMessage_eq_1, Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst,
    DY.getEntry_eq_1, DY.Traceful.run_mk] at h
  rcases hat : (tr.at? idx : Option DY.Network.ExecEntryT) with _ | ⟨m'⟩ <;> rw [hat] at h
  · cases h
  · simp only [DY.Traceful.run_pure, Option.some.injEq] at h; subst h; rfl

private theorem receiveSignalMsg_ok_inv_kg {msg : TRSignalMsg}
    (hrmsg : ((DY.Libsignal.TripleRatchet.receiveSignalMsg msgIdx).run tr).1 = some msg) :
    ∃ t, tr.getMessageSentAt msgIdx = some t ∧ parseTrSignalMsg t = some msg ∧
      msg.version = messageVersion := by
  unfold DY.Libsignal.TripleRatchet.receiveSignalMsg at hrmsg
  rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst,
    (Symbolic.Swarm.COMPOSED.CompTrace.Preserves.receiveMessage (Inv := (· = tr)) msgIdx) tr rfl] at hrmsg
  rcases hnet : ((DY.Network.receiveMessage msgIdx).run tr).1 with _ | t <;> simp only [hnet] at hrmsg; · cases hrmsg
  rcases hp : parseTrSignalMsg t with _ | msg' <;> simp only [hp, DY.Traceful.run_failure] at hrmsg; · cases hrmsg
  rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst] at hrmsg
  by_cases hv : msg'.version = messageVersion
  · simp only [_root_.guard, hv, ↓reduceIte, DY.Traceful.run_pure, Option.some.injEq] at hrmsg; subst hrmsg
    exact ⟨t, by rw [DY.Trace.getMessageSentAt_eq_1, receiveMessage_at?_inv_kg hnet], hp, hv⟩
  · simp only [_root_.guard, hv, ↓reduceIte, DY.Traceful.run_failure] at hrmsg; cases hrmsg

private theorem send_recv_verify_ok_inv_kg {α : Type} {st : TRState} {msg : TRSignalMsg}
    {key seed : Bytes} {cont : Bytes → Bytes → Traceful α}
    (hok : ((do
      let _ ← DY.Network.sendMessage key
      let pqSalt ← DY.Network.receiveMessage pqIdx
      let ptTerm ← DY.Libsignal.TripleRatchet.verifyMacAndDecrypt st msg pqSalt seed
      cont pqSalt ptTerm).run tr).1.isSome = true) :
    ∃ pqSalt ptTerm, VerifyTail tr pqIdx st msg key pqSalt seed ptTerm := by
  let tr_k := tr.append (⟨key⟩ : DY.Network.ExecEntryT)
  obtain ⟨hsm1, hsm2⟩ := sendMessage_run_kg key tr
  rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst, hsm1, hsm2] at hok; dsimp only at hok
  rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst,
    (Symbolic.Swarm.COMPOSED.CompTrace.Preserves.receiveMessage (Inv := (· = tr_k)) pqIdx) tr_k rfl] at hok
  rcases hpq : ((DY.Network.receiveMessage pqIdx).run tr_k).1 with _ | pqSalt <;> rw [hpq] at hok; · cases hok
  dsimp only at hok
  rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst,
    (Symbolic.Swarm.COMPOSED.CompTrace.Preserves.verifyMacAndDecrypt (Inv := (· = tr_k))
      st msg pqSalt seed) tr_k rfl] at hok
  rcases hvm : ((DY.Libsignal.TripleRatchet.verifyMacAndDecrypt st msg pqSalt seed).run tr_k).1 with _ | ptTerm <;>
    rw [hvm] at hok; · cases hok
  unfold DY.Libsignal.TripleRatchet.verifyMacAndDecrypt at hvm
  rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst] at hvm
  by_cases hm : msg.mac = computeMac (trMsgKeys pqSalt seed).macKey st.peerIk st.myIk msg.wire
  · simp only [_root_.guard, hm, ↓reduceIte, DY.Traceful.run_pure, liftM, monadLift,
      MonadLift.monadLift, DY.Traceful.run_mk] at hvm
    exact ⟨pqSalt, ptTerm, receiveMessage_at?_inv_kg hpq, hm, hvm⟩
  · simp only [_root_.guard, hm, ↓reduceIte, DY.Traceful.run_failure] at hvm; cases hvm

private theorem decrypt_prefix_inv_kg {α : Type} {cont : TRState → TRSignalMsg → Traceful α}
    (hok : ((do
      let st ← (getLocalState me stateIdx : Traceful TRState)
      let msg ← DY.Libsignal.TripleRatchet.receiveSignalMsg msgIdx
      cont st msg).run tr).1.isSome = true) :
    ∃ st t msg, ((getLocalState me stateIdx : Traceful TRState).run tr).1 = some st ∧
      tr.getMessageSentAt msgIdx = some t ∧ parseTrSignalMsg t = some msg ∧
      msg.version = messageVersion ∧ ((cont st msg).run tr).1.isSome = true := by
  rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst, getLocalState_snd] at hok
  rcases hst : ((getLocalState me stateIdx : Traceful TRState).run tr).1 with _ | st <;> simp only [hst] at hok; · cases hok
  rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst,
    (Symbolic.Swarm.COMPOSED.CompTrace.Preserves.receiveSignalMsg (Inv := (· = tr)) msgIdx) tr rfl] at hok
  rcases hrmsg : ((DY.Libsignal.TripleRatchet.receiveSignalMsg msgIdx).run tr).1 with _ | msg <;>
    simp only [hrmsg] at hok; · cases hok
  obtain ⟨t, ht, hp, hv⟩ := receiveSignalMsg_ok_inv_kg hrmsg
  exact ⟨st, t, msg, rfl, ht, hp, hv, hok⟩

end DecInvHelpers

private theorem at?_non_tr_logSkippedKeysTr_kg {E : Type} [DY.ExecTraceTypes.Has E]
    (hnone : ∀ ev : TREvent, (proj (DY.TraceEntryHas.inj (⟨ev⟩ : TREntry) : ExecTrace.Entry) :
      Option E) = none) (s : SessionInfo) (pk : Bytes) (rIdx srcIdx : Nat) :
    ∀ (k : Nat) (ck : Bytes) (n : UInt32) (tr : ExecTrace) (i : Nat),
      ((logSkippedKeysTr s pk rIdx srcIdx ck n k tr).at? i : Option E) = (tr.at? i : Option E)
  | 0, _, _, _, _ => rfl
  | k + 1, ck, n, tr, i => by
    unfold logSkippedKeysTr
    rw [at?_non_tr_logSkippedKeysTr_kg hnone s pk rIdx srcIdx k, at?_append_non_entry _ _ (hnone _)]

private theorem decTailTr_eq_kg (tr_pre : ExecTrace) (me : Participant) (stateIdx : Nat)
    (st1 : TRState) (c c' : RecvChain) (pk seed pqSalt ptTerm spqr' : Bytes) (n : UInt32) :
    decTailTr tr_pre me stateIdx st1 c c' pk seed pqSalt ptTerm spqr' n =
      Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.decTailTr
        tr_pre me stateIdx st1 c c' pk seed pqSalt ptTerm spqr' n := by
  have hlog : ∀ (s : SessionInfo) (pk : Bytes) (rIdx srcIdx : Nat) (ck : Bytes) (n : UInt32)
      (k : Nat) (tr : ExecTrace),
      logSkippedKeysTr s pk rIdx srcIdx ck n k tr =
        Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.logSkippedKeysTr s pk rIdx srcIdx ck n k tr := by
    intro s pk rIdx srcIdx ck n k
    induction k generalizing ck n with
    | zero => intro _; rfl
    | succ k ih => intro tr; exact ih _ _ _
  unfold decTailTr Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.decTailTr
  dsimp only; rw [hlog]

private structure DecStepCtxKg (interp : ExternInterpretation) (ks : KeygenSetup) (g : Ghost)
    (ss_pre : List Step) (t : CliTurnKg) (evs₁ : List CliEventKg) (accepted : List HwBytes)
    (c : CliCallKg) (peer : Address) (out : HwBytes) (files : DirectorySnapshot)
    (stB_pre : PqParty) (peerId' : Option IdentityKey) (x : RecordExtras)
    (g' : GhostState HwBytes) (s_old s_new : Session HwBytes) (st₀ : TRState)
    (stateIdx : Nat) : Prop where
  hwf : KeygenSetupWF ks
  hcmd : c.cmd = .recv peer
  hbo : BobCallAllowedKg ks t c
  hnot_nm : ¬ PreKeyNoMatchKg ks t c
  hP_bob : c.party = ks.bob →
    PartyInvFor interp realPEParams ks accepted ks.bob stB_pre (t.dirs ks.bob)
  hdeq_bob : c.party = ks.bob → DirReadEquiv (scrubDir files)
    (filesOf (Symbolic.Proofs.Keygen.PqPartyInvN.encodeDirForAddrs realPEParams
      (addrOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob)
      (peerOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob)
      { stB_pre with peerId := peerId', session := some (x, g') }))
  hi : StepInvAtKg interp ks (realOpaqueSem interp) g ss_pre t evs₁ accepted
  hparty_ab : c.party = ks.alice ∨ c.party = ks.bob
  hrec_old : t.records ks c.party = some (recordBytes (sessionToRecordRecPending s_old))
  hrec_new : (t.after ks c 0 out files).records ks c.party = some (recordBytes (sessionToRecordRec s_new))
  hrec_other : ∀ q, q ≠ c.party → (t.after ks c 0 out files).records ks q = t.records ks q
  hsteady_new : (recordBytes (sessionToRecordRec s_new)).length < 2 ^ 32 - 2 ^ 20 →
    SteadyRecordCanonKg (recordBytes (sessionToRecordRec s_new))
  hst_old : ((getLocalState c.party stateIdx : Traceful TRState).run (runTraceN ks ss_pre)).1 = some st₀
  hcurr_old : isCurrentSnapshot (runTraceN ks ss_pre) stateIdx = true
  hrel₀ : StateRel interp (realOpaqueSem interp) g st₀ (sessionToRecordRec s_old)
  hsk_inv₀ : SkInvKg interp g (runTraceN ks ss_pre) c.party st₀ (sessionToRecordRec s_old)
  hks₀ : TRKeyShape interp (realOpaqueSem interp) g st₀
  hnd₀ : RcNodupLtKg (sessionToRecordRec s_old)
  hreach : (runTraceN ks ss_pre).Reachable reachability
  hF : Symbolic.Swarm.CREF.TR.TRRecvCountersFresh (runTraceN ks ss_pre) c.party st₀
  hRel_tr : Symbolic.Swarm.CREF.TR.TRSkippedRIdxChainRel (runTraceN ks ss_pre) c.party st₀

private theorem false_of_findNone_and_recv_mem_kg {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {st₀ : TRState} {s_old : Session HwBytes}
    {their : PublicKey} {c_r : RecvChain}
    (hrel₀ : StateRel interp S g st₀ (sessionToRecordRec s_old))
    (hFindNone : (ratchetStateOf s_old.state).findReceiverChainKey their = .ok none)
    (hc_mem : c_r ∈ st₀.recv) (hγ : gamma interp S g c_r.ratchetKey = their.bytes.toList) :
    False := by
  have hmem : serializedKey (gamma interp S g c_r.ratchetKey) ∈
      (sessionToRecordRec s_old).current.receiverChains.map ChainRec.senderRatchetKey := by
    rw [Symbolic.Swarm.CREF.TR.RecvHistStep.map_senderRatchetKey_of_stateRel hrel₀, List.map_map]
    exact List.mem_map_of_mem (f := serializedKey ∘ fun c : RecvChain => gamma interp S g c.ratchetKey) hc_mem
  simp only [sessionToRecordRec, sessionToSessionRec, List.map_map, List.mem_map] at hmem
  obtain ⟨rc_f, hrc_f, hsrk_f⟩ := hmem
  have hpk : rc_f.senderRatchetKey = their := by
    rcases rc_f with ⟨⟨⟨l₁, hl₁⟩⟩, _, _⟩; rcases their with ⟨⟨l₂, hl₂⟩⟩
    have h2 : l₁ = l₂ :=
      (by simpa [Function.comp_def, receiverChainToChainRec, PublicKey.serialize,
        serializedKey, ecKey, hγ] using hsrk_f :
        CryptoGames.LibsignalSession.djbType = 0x05#8 ∧ l₁ = l₂).2
    subst h2; rfl
  have hnone := Proofs.libsignal.RngG.CliPure.R3.findReceiverChainKey_ok_none _ their hFindNone
  unfold CryptoGames.LibsignalSession.RatchetState.findReceiverChainIndex at hnone
  have hsome : ((ratchetStateOf s_old.state).receiverChains.findIdx? (·.senderRatchetKey == their)).isSome = true := by
    rw [List.findIdx?_isSome, List.any_eq_true]; exact ⟨rc_f, hrc_f, by simp [hpk]⟩
  rw [hnone] at hsome; cases hsome

section DecStepInv
variable {interp : ExternInterpretation} {ks : KeygenSetup} {g : Ghost}
  {ss_pre : List Step} {s_step : Step} {t : CliTurnKg} {evs₁ : List CliEventKg}
  {accepted : List HwBytes} {c : CliCallKg} {peer : Address} {out : HwBytes}
  {files : DirectorySnapshot} {stB_pre : PqParty} {peerId' : Option IdentityKey}
  {x : RecordExtras} {g' : GhostState HwBytes} {s_old s_new : Session HwBytes}
  {st₀ : TRState} {stateIdx : Nat}

private theorem stepInvAtKg_of_dec_step_kg {st' : TRState} {k : Nat}
    (ctx : DecStepCtxKg interp ks g ss_pre t evs₁ accepted c peer out files stB_pre peerId' x g' s_old s_new st₀ stateIdx)
    (habk_eq : s_new.aliceBaseKey = s_old.aliceBaseKey)
    (hle : runTraceN ks ss_pre ≤ runTraceN ks (ss_pre ++ [s_step]))
    (hT_len : (runTraceN ks (ss_pre ++ [s_step])).length = k + 1)
    (htr_le_k : (runTraceN ks ss_pre).length ≤ k)
    (hnon_pq : ∀ i, ((runTraceN ks (ss_pre ++ [s_step])).at? i :
      Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) =
      ((runTraceN ks ss_pre).at? i : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)))
    (hnon_comp : ∀ i, ((runTraceN ks (ss_pre ++ [s_step])).at? i :
      Option (DY.ProtocolEvent.ExecEntryT ComposedEvent)) =
      ((runTraceN ks ss_pre).at? i : Option (DY.ProtocolEvent.ExecEntryT ComposedEvent)))
    (hst_lt : ∀ i, i < k → ((runTraceN ks (ss_pre ++ [s_step])).at? i : Option StEntry) =
      ((runTraceN ks ss_pre).at? i : Option StEntry))
    (hst_k : ((runTraceN ks (ss_pre ++ [s_step])).at? k : Option StEntry) = some ⟨⟨c.party, st'⟩⟩)
    (hsinfo : st'.sessionInfo c.party = st₀.sessionInfo c.party) (hinit : st'.initiator = st₀.initiator)
    (hns_le : st'.ns.toNat ≤ st₀.ns.toNat)
    (hmk_ev : ∃ i_mk seed' pqSalt' n' rIdx' pIdx', i_mk < k ∧
      (runTraceN ks (ss_pre ++ [s_step])).EventLoggedAt
        (MessageKey (st'.sessionInfo c.party) .receiver seed' pqSalt' n' rIdx' pIdx') i_mk)
    (hrel' : StateRel interp (realOpaqueSem interp) g st' (sessionToRecordRec s_new))
    (hsk_new' : SkInvKg interp g (runTraceN ks (ss_pre ++ [s_step])) c.party st' (sessionToRecordRec s_new))
    (hks' : TRKeyShape interp (realOpaqueSem interp) g st')
    (hnd' : RcNodupLtKg (sessionToRecordRec s_new))
    (hsk_other : ∀ {q : Participant} {st_q : TRState} {pk_q seed_q : Bytes} {n_q : UInt32}
      {rIdx_q srcIdx_q skIdx_q : Nat}, q ≠ c.party →
      (runTraceN ks ss_pre).EventLoggedAt
        (SkippedKeyStored (st_q.sessionInfo q) pk_q n_q seed_q rIdx_q srcIdx_q) skIdx_q →
      !skippedKeyUsedB (runTraceN ks ss_pre) skIdx_q →
      !receiverKeyUsedB (runTraceN ks ss_pre) (st_q.sessionInfo q) seed_q n_q rIdx_q →
      !skippedKeyUsedB (runTraceN ks (ss_pre ++ [s_step])) skIdx_q ∧
      !receiverKeyUsedB (runTraceN ks (ss_pre ++ [s_step])) (st_q.sessionInfo q) seed_q n_q rIdx_q)
    (hok' : RecRecvRkOk (sessionToRecordRec s_new))
    (hbf' : SkippedInstallByteFreshKg interp (realOpaqueSem interp) g (runTraceN ks (ss_pre ++ [s_step]))) :
    StepInvAtKg interp ks (realOpaqueSem interp) g (ss_pre ++ [s_step])
      (t.after ks c 0 out files) (evs₁ ++ [.run (runEventOfKg c (some (0, out)))]) accepted := by
  have hsent_eq : (t.after ks c 0 out files).sent = t.sent := by
    simp [DY.Libsignal.Composed.Refinement.Keygen.CliTurnKg.after, ctx.hcmd]
  refine stepInvAtKg_of_single_snapshot_step ctx.hwf ctx.hbo ctx.hnot_nm ctx.hP_bob ctx.hdeq_bob
    ctx.hi ctx.hparty_ab ctx.hrec_old ctx.hrec_new ctx.hrec_other
    (by rw [finalInitIdsKg_snoc_run]; simp [Symbolic.Proofs.Keygen.SlotEnv.nextBundleIdsOfEventKg,
          DY.Libsignal.Composed.Refinement.Keygen.nextBundleIdsKg, runEventOfKg, ctx.hcmd])
    (by simpa [sessionToRecordRec, sessionToRecordRecPending, sessionToSessionRec] using habk_eq)
    hle htr_le_k hnon_pq hnon_comp
    (fun i hi => by
      by_cases hlt : i < k
      · exact hst_lt i hlt
      · rw [at?_eq_none_of_le _ (by omega), at?_eq_none_of_le _ (by omega)])
    hst_k ctx.hst_old ctx.hcurr_old hsinfo hinit hrel' hsk_new' hks' hnd' hsk_other
    (fun hroles' hget_k hcurr_k => Or.inl ⟨ctx.hsteady_new, fun st_q idx_q hget_q hcur_q => by
      obtain ⟨hidx_eq, _⟩ := isCurrentSnapshot_unique_of_role_kg hroles' hget_q hget_k hcur_q hcurr_k
      rw [hidx_eq]
      obtain ⟨i_mk, seed', pqSalt', n', rIdx', pIdx', hi_lt, hmk⟩ := hmk_ev
      unfold pendingPreKey DY.ExecTrace.getLocalStateAt; rw [hst_k]; simp only [Option.map_some]
      have hsd : sessionHasDecrypted (runTraceN ks (ss_pre ++ [s_step])) (st'.sessionInfo c.party) k = true :=
        List.any_eq_true.mpr ⟨i_mk, List.mem_range.mpr hi_lt, by
          rw [DY.Trace.getEventAt_eq_1, (DY.Trace.EventLoggedAt_eq_1 ..).mp hmk]; simp⟩
      rw [hsd]; rfl⟩)
    (by rw [hsent_eq]; exact Nat.le_trans hns_le (ctx.hi.nsBound c.party stateIdx st₀ ctx.hst_old))
    (by rw [hsent_eq])
    (Symbolic.Swarm.CREF.CliPure.TR.CHistStep.recvRk_lens_notLow_of_stateRel hrel' hok')
    (Symbolic.Swarm.CREF.TR.RecvHistStep.recvRk_nodup_of_stateRel hrel' hnd'.1) hbf'

private theorem stepInvAtKg_decTailTr_kg {st1 : TRState} {c_c c' : RecvChain}
    {pkL seed pqSalt ptTerm spqr' : Bytes} {ctr : UInt32} {tr_pre : ExecTrace}
    (ctx : DecStepCtxKg interp ks g ss_pre t evs₁ accepted c peer out files stB_pre peerId' x g' s_old s_new st₀ stateIdx)
    (habk_eq : s_new.aliceBaseKey = s_old.aliceBaseKey)
    (hT_eq : runTraceN ks (ss_pre ++ [s_step]) =
      decTailTr tr_pre c.party stateIdx st1 c_c c' pkL seed pqSalt ptTerm spqr' ctr)
    (hsinfo1 : st1.sessionInfo c.party = st₀.sessionInfo c.party) (hinit1 : st1.initiator = st₀.initiator)
    (hns_le : st1.ns.toNat ≤ st₀.ns.toNat) (hle_pre : runTraceN ks ss_pre ≤ tr_pre)
    (hnon_pq_pre : ∀ i, (tr_pre.at? i : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) =
      ((runTraceN ks ss_pre).at? i : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)))
    (hnon_comp_pre : ∀ i, (tr_pre.at? i : Option (DY.ProtocolEvent.ExecEntryT ComposedEvent)) =
      ((runTraceN ks ss_pre).at? i : Option (DY.ProtocolEvent.ExecEntryT ComposedEvent)))
    (hst_pre : ∀ i, (tr_pre.at? i : Option StEntry) = ((runTraceN ks ss_pre).at? i : Option StEntry))
    (hsu_pre : ∀ idx, skippedKeyUsedB tr_pre idx = skippedKeyUsedB (runTraceN ks ss_pre) idx)
    (hru_pre : ∀ s0 sd n0 r0, receiverKeyUsedB tr_pre s0 sd n0 r0 =
      receiverKeyUsedB (runTraceN ks ss_pre) s0 sd n0 r0)
    (hlog_pre_back : ∀ s0 pk0 n0 seed0 rIdx0 src0 i0,
      tr_pre.EventLoggedAt (SkippedKeyStored s0 pk0 n0 seed0 rIdx0 src0) i0 →
      (runTraceN ks ss_pre).EventLoggedAt (SkippedKeyStored s0 pk0 n0 seed0 rIdx0 src0) i0)
    (hnew_bf : ∀ c0, recvChainFor st₀.toDRState pkL = some (c0, true) → ∀ c_m ∈ st₀.recv,
      gamma interp (realOpaqueSem interp) g c_m.ratchetKey ≠ gamma interp (realOpaqueSem interp) g pkL)
    (hrel' : StateRel interp (realOpaqueSem interp) g
      { st1 with recv := setRecvChain st1.recv c', spqr := spqr' } (sessionToRecordRec s_new))
    (hsk_new' : SkInvKg interp g (runTraceN ks (ss_pre ++ [s_step])) c.party
      { st1 with recv := setRecvChain st1.recv c', spqr := spqr' } (sessionToRecordRec s_new))
    (hks' : TRKeyShape interp (realOpaqueSem interp) g
      { st1 with recv := setRecvChain st1.recv c', spqr := spqr' })
    (hnd' : RcNodupLtKg (sessionToRecordRec s_new))
    (hok' : RecRecvRkOk (sessionToRecordRec s_new)) :
    StepInvAtKg interp ks (realOpaqueSem interp) g (ss_pre ++ [s_step])
      (t.after ks c 0 out files) (evs₁ ++ [.run (runEventOfKg c (some (0, out)))]) accepted := by
  let S := realOpaqueSem interp
  let tr₁ := runTraceN ks ss_pre
  let T := runTraceN ks (ss_pre ++ [s_step])
  let st' : TRState := { st1 with recv := setRecvChain st1.recv c', spqr := spqr' }
  let jCount := ctr.toNat - c_c.index.toNat
  let tr_log := logSkippedKeysTr (st1.sessionInfo c.party) pkL c_c.rIdx stateIdx
    c_c.chainKey c_c.index jCount tr_pre
  let k := tr_log.length + 2
  have hle_log := logSkippedKeysTr_le (st1.sessionInfo c.party) pkL c_c.rIdx stateIdx
    c_c.chainKey c_c.index jCount tr_pre
  have htr_le_k : tr₁.length ≤ k := by
    have := DY.Trace.length_le tr₁ tr_log (DY.Trace.le_trans _ _ _ hle_pre hle_log); dsimp only [k]; omega
  have hst_lt : ∀ i, i < k → (T.at? i : Option StEntry) = (tr₁.at? i : Option StEntry) := fun i hi_lt => by
    dsimp only [T]; rw [hT_eq]; unfold decTailTr; dsimp only
    rw [Symbolic.Swarm.CREF.TR.RecvDec.at?_append_of_lt _ _
        (by simp only [append_length]; exact hi_lt),
      at?_append_non_entry _ _ rfl, at?_append_non_entry _ _ rfl, at?_stEntry_logSkippedKeysTr, hst_pre]
  refine stepInvAtKg_of_dec_step_kg (st' := st') (k := k) ctx habk_eq
    (by rw [hT_eq]; unfold decTailTr; dsimp only
        exact le_append_of_le (le_append_of_le (le_append_of_le (DY.Trace.le_trans _ _ _ hle_pre hle_log) _) _) _)
    (by dsimp only [k]; rw [hT_eq, decTailTr_length]; dsimp only [tr_log, jCount]; rw [logSkippedKeysTr_length])
    htr_le_k
    (fun i => by rw [hT_eq]; unfold decTailTr; dsimp only
                 rw [at?_append_non_entry _ _ rfl, at?_append_non_entry _ _ rfl, at?_append_non_entry _ _ rfl,
                   at?_non_tr_logSkippedKeysTr_kg (fun _ => rfl), hnon_pq_pre])
    (fun i => by rw [hT_eq]; unfold decTailTr; dsimp only
                 rw [at?_append_non_entry _ _ rfl, at?_append_non_entry _ _ rfl, at?_append_non_entry _ _ rfl,
                   at?_non_tr_logSkippedKeysTr_kg (fun _ => rfl), hnon_comp_pre])
    hst_lt
    (by rw [hT_eq]; unfold decTailTr; dsimp only
        rw [show k = ((tr_log.append (⟨Received c.party st1.peer pkL ctr ptTerm⟩ : TREntry)).append
          (⟨MessageKey (st1.sessionInfo c.party) .receiver seed pqSalt ctr c_c.rIdx stateIdx⟩ : TREntry)).length by
          simp only [append_length, k]]
        exact at?_append_length _ _)
    hsinfo1 hinit1 hns_le
    ⟨tr_log.length + 1, seed, pqSalt, ctr, c_c.rIdx, stateIdx, by dsimp only [k]; omega, by
      rw [hT_eq, DY.Trace.EventLoggedAt_eq_1]; unfold decTailTr; dsimp only
      rw [at?_append_non_entry _ _ rfl,
        show tr_log.length + 1 = (tr_log.append (⟨Received c.party st1.peer pkL ctr ptTerm⟩ : TREntry)).length by
          simp only [append_length]]
      exact at?_append_length _ _⟩
    hrel' hsk_new' hks' hnd'
    (fun {q st_q pk_q seed_q n_q rIdx_q srcIdx_q skIdx_q} hq_ne _ hsu_q hru_q => by
      have hsinfo_ne : st1.sessionInfo c.party ≠ st_q.sessionInfo q :=
        fun heq => hq_ne (congrArg SessionInfo.me heq).symm
      rw [hT_eq, decTailTr_eq_kg, skippedKeyUsedB_decTailTr, hsu_pre,
        receiverKeyUsedB_decTailTr, hru_pre]
      simp only [hsinfo_ne, false_and, decide_false, Bool.or_false]; exact ⟨hsu_q, hru_q⟩)
    hok'
    (fun s0 pk0 n0 seed0 rIdx0 src0 i0 p0 st0 c0 hlog0 hst0 hrc0 c_m hc_m => by
      have hlog_log : tr_log.EventLoggedAt (SkippedKeyStored s0 pk0 n0 seed0 rIdx0 src0) i0 := by
        rw [hT_eq] at hlog0; unfold decTailTr at hlog0; dsimp only at hlog0
        rw [eventLoggedAt_append_non_tr_a2 _ _ rfl] at hlog0
        exact eventLoggedAt_append_ne_tr (fun h => by cases h)
          (eventLoggedAt_append_ne_tr (fun h => by cases h) hlog0)
      rcases (Symbolic.Swarm.CREF.TR.eventLoggedAt_logSkippedKeysTr_iff
          (st1.sessionInfo c.party) pkL c_c.rIdx stateIdx c_c.chainKey c_c.index jCount tr_pre _ i0).mp hlog_log with
          hpre_log | ⟨_, _, _, heq_ev⟩
      · have hlog1 := hlog_pre_back _ _ _ _ _ _ _ hpre_log
        have hst1 : (tr₁.at? src0 : Option StEntry) = some ⟨⟨p0, st0⟩⟩ := by
          rwa [hst_lt src0 (Nat.lt_of_lt_of_le (skippedKeySrcLt_runTraceN ks ss_pre _ _ _ _ _ _ _ hlog1) htr_le_k)] at hst0
        exact ctx.hi.chist.2.2.1 s0 pk0 n0 seed0 rIdx0 src0 i0 p0 st0 c0 hlog1 hst1 hrc0 c_m hc_m
      · injection heq_ev with _ hpk0 _ _ _ hsrc0; subst pk0; subst src0
        have hat_old := at?_eq_some_of_getLocalState_some ctx.hst_old
        rw [hst_lt stateIdx (Nat.lt_of_lt_of_le (lt_length_of_at?_some hat_old) htr_le_k), hat_old] at hst0
        cases Option.some.inj hst0; exact hnew_bf c0 hrc0 c_m hc_m)

private theorem extract_recv_parsed_kg (hmatch : RealPrimsMatchKg interp) {tr_pre : ExecTrace}
    {ev : RunEvent} {body : HwBytes} {wrapped : Bool} {parsed : SignalMessage} {inp : VisEntry}
    {t_s spqr_s' key_s : Bytes} {msg_s : TRSignalMsg} {spqrMsgIdx : UInt32}
    {newPqrState : HwBytes} {pqrKey : Salt}
    (hwrap : SignalMsgWrapSpecKg interp ks evs₁ ev body wrapped)
    (hrf_inp : ReadsFaithfullyKeygen interp ks (realOpaqueSem interp) g tr_pre inp ev.input)
    (hinp_eq : inp = ⟨.recv, [t_s], if wrapped then .preKeyInner (sessionBaseKeys tr_pre stateIdx)
      else .whisper, none⟩)
    (hrel₀ : StateRel interp (realOpaqueSem interp) g st₀ (sessionToRecordRec s_old))
    (hTryFrom : SignalMessage.tryFrom protoSignalCodec body = .ok parsed)
    (hparse_s : parseTrSignalMsg t_s = some msg_s)
    (hspqr_s : DY.Spqr.spqrRecv st₀.spqr msg_s.pqRatchet spqrMsgIdx = some (spqr_s', key_s))
    (hSpqr : (spqrV1 realCrypto.F realPqxdhPrims.K).recv s_old.state.pqRatchetState
      parsed.pqRatchet = .ok (newPqrState, pqrKey)) :
    let S := realOpaqueSem interp
    t_s ∈ recvRepresentationsOnKg interp S g tr_pre body ∧
    msg_s.counter = UInt32.ofBitVec parsed.counter ∧
    parsed.senderRatchetKey.bytes.toList = gamma interp S g msg_s.ratchetKey ∧
    gamma interp S g spqr_s' = newPqrState := by
  let S := realOpaqueSem interp
  have ht_rep : t_s ∈ recvRepresentationsOnKg interp S g tr_pre body := by
    rw [hinp_eq] at hrf_inp
    rcases hwrap with ⟨rfl, hin⟩ | ⟨rfl, _, p, hp, hmsg, _, _⟩
    · simp only [Bool.false_eq_true, ↓reduceIte] at hrf_inp; rwa [hin] at hrf_inp
    · simp only [↓reduceIte] at hrf_inp; exact hmsg ▸ hrf_inp p hp
  have hf := (ht_rep.2.2.2 msg_s hparse_s).2.2.2 parsed hTryFrom
  have hspqr_gam : gamma interp S g spqr_s' = newPqrState := by
    have hst_pack := DY.Spqr.spqrRecv_state st₀.spqr msg_s.pqRatchet spqrMsgIdx (spqr_s', key_s) hspqr_s
    dsimp only at hst_pack; rw [hst_pack]
    exact (gamma_spqrRecv_realOpaqueSem hmatch g st₀.spqr msg_s.pqRatchet
      s_old.state.pqRatchetState parsed.pqRatchet newPqrState pqrKey
      (stateRel_sessionToRecordRec_extract_TR interp S g st₀ s_old hrel₀).2.2.1.symm
      hf.2.2.1 hSpqr).1
  exact ⟨ht_rep, UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by simpa using hf.2.2.2.1)),
    hf.2.1.symm, hspqr_gam⟩

private theorem rIdx_eq_of_branch_trial_kg (hmatch : RealPrimsMatchKg interp)
    {vis₁ : List VisEntry} {c_party : Participant} {parsed : SignalMessage} {body : HwBytes}
    {remIk : IdentityKey} {expected : Option HwBytes} {mkGen : MessageKeyGenerator}
    {newPqrState : HwBytes} {pqrKey : Salt} {t_s seed_c seed_s pqSalt_s : Bytes}
    {msg_s : TRSignalMsg} {rIdx_c rIdx_s : Nat} {ctx_c ctx_s : TrialCtxKg}
    (hm_pre : MatchesEventsAtKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g none none
      (setupTraceN ks) ss_pre evs₁ vis₁)
    (hst₀_avail : st₀ ∈ availableStatesKeygen ks (runTraceN ks ss_pre))
    (hrel₀ : StateRel interp (realOpaqueSem interp) g st₀ (sessionToRecordRec s_old))
    (hks₀ : TRKeyShape interp (realOpaqueSem interp) g st₀)
    (hRem : s_old.state.remoteIdentity = some remIk)
    (hTryFrom : SignalMessage.tryFrom protoSignalCodec body = .ok parsed)
    (ht_rep : t_s ∈ recvRepresentationsOnKg interp (realOpaqueSem interp) g (runTraceN ks ss_pre) body)
    (hparse_s : parseTrSignalMsg t_s = some msg_s)
    (hSpqr : (spqrV1 realCrypto.F realPqxdhPrims.K).recv s_old.state.pqRatchetState
      parsed.pqRatchet = .ok (newPqrState, pqrKey))
    (hDec : (interpW (interpOfParams interp realPEParams)).dec
      (mkGen.generateKeys (cryptoOf' (interpOfParams interp realPEParams)).F pqrKey).cipherKey
      (mkGen.generateKeys (cryptoOf' (interpOfParams interp realPEParams)).F pqrKey).iv
      parsed.ciphertext = some out)
    (hMac : parsed.verifyMacWithAddresses (cryptoOf' (interpOfParams interp realPEParams)).F
      expected remIk s_old.state.localIdentity
      (mkGen.generateKeys (cryptoOf' (interpOfParams interp realPEParams)).F pqrKey).macKey = true)
    (hnc_t : ¬ RecvCollisionOnKeygen interp ks (realOpaqueSem interp) g (runTraceN ks ss_pre)
      vis₁ (honestSaltsOfKeygen ks ss_pre) t_s)
    (hctx_c : ctx_c ∈ whisperTrialsKeygen interp ks (realOpaqueSem interp) g (runTraceN ks ss_pre) msg_s)
    (hctx_c_m : TrialCtxMatch ks (runTraceN ks ss_pre) st₀ msg_s seed_c ctx_c)
    (hseed_c_gam : mkGen.seed = gamma interp (realOpaqueSem interp) g seed_c)
    (hseed_c_at : SeedAtCounterOfSessionKg (runTraceN ks ss_pre) (st₀.sessionInfo c_party)
      msg_s.counter rIdx_c seed_c)
    (hctx_s : ctx_s ∈ whisperTrialsKeygen interp ks (realOpaqueSem interp) g (runTraceN ks ss_pre) msg_s)
    (hctx_s_seed : ctx_s.seed? = some seed_s)
    (hmac_s : msg_s.mac = computeMac (trMsgKeys pqSalt_s seed_s).macKey st₀.peerIk st₀.myIk msg_s.wire)
    (hseed_s_at : SeedAtCounterOfSessionKg (runTraceN ks ss_pre) (st₀.sessionInfo c_party)
      msg_s.counter rIdx_s seed_s) :
    rIdx_c = rIdx_s := by
  obtain ⟨hctx_c_peer, hctx_c_my, hctx_c_own, hctx_c_seed⟩ := hctx_c_m
  let S := realOpaqueSem interp
  let tr := runTraceN ks ss_pre
  let salts := honestSaltsOfKeygen ks ss_pre
  obtain ⟨_, hMacBytes, _⟩ := gamma_mac_and_dec_of_branch_kg hmatch hrel₀ hks₀ hRem hTryFrom
    ht_rep hparse_s hseed_c_gam hSpqr hMac hDec
  let k_own : Bytes := ({ st := st₀.spqr, msg := msg_s.pqRatchet } : DY.Spqr.RecvKey.SubF Bytes).pack
  have hk_own_mem : k_own ∈ ctx_c.ownSalts := by
    rw [hctx_c_own]; exact List.mem_map.mpr ⟨st₀, List.mem_filter.mpr ⟨hst₀_avail, beq_self_eq_true _⟩, rfl⟩
  have hmac_c : gamma interp S g (computeMac (trMsgKeys k_own seed_c).macKey ctx_c.peerIk ctx_c.myIk msg_s.wire) =
      gamma interp S g msg_s.mac := by
    rw [hctx_c_peer, hctx_c_my, ← hMacBytes, (ht_rep.2.2.2 msg_s hparse_s).2.1]
  obtain ⟨hpos_c, _, _, _, ck_c0, hs_c, hr_c, hsd_c⟩ := hseed_c_at
  obtain ⟨hpos_s, _, _, _, ck_s0, hs_s, hr_s, hsd_s⟩ := hseed_s_at
  obtain ⟨rfl, rfl⟩ := compSessionAt_same_sinfo_eq hs_c hs_s
  let ck_c := chainKeyAt ck_c0 msg_s.counter.toNat
  let ck_s := chainKeyAt ck_s0 msg_s.counter.toNat
  have hsh_eq : (gamma' interp S g (kdfCk ck_c).2).shape = (gamma' interp S g (kdfCk ck_s).2).shape := by
    rw [hsd_c] at hctx_c_seed hmac_c; rw [hsd_s] at hctx_s_seed hmac_s
    unfold RecvCollisionOnKeygen at hnc_t; rw [hparse_s] at hnc_t; dsimp only at hnc_t
    have hγ_eq : gamma interp S g (kdfCk ck_c).2 = gamma interp S g (kdfCk ck_s).2 := by
      by_contra hne
      exact hnc_t (.inr (.inr ⟨ctx_c, hctx_c, _, hctx_c_seed, k_own, hk_own_mem, hmac_c,
        ctx_s, hctx_s, _, hctx_s_seed, hne, .inr ⟨st₀.peerIk, st₀.myIk, pqSalt_s, msg_s.wire, hmac_s, rfl⟩⟩))
    by_contra hsh_ne
    have hself : ∀ ck : Bytes, ((kdfCk ck).2, (gamma' interp S g (kdfCk ck).2).shape,
        gamma interp S g (kdfCk ck).2) ∈ (gamma' interp S g (kdfCk ck).2).memo := fun ck => by
      have hpack : (kdfCk ck).2 = ({ salt := ck, ikm := litByte 0x01 } : DY.KdfExtract.KdfExtract.SubF Bytes).pack := rfl
      refine Symbolic.Swarm.CREF.TR.G1.self_mem_memo_of_notSpqrHeaded interp S g _
        (fun hnil => by
          have hlen := gamma_kdfExtract_len32_kg interp S g ck (litByte 0x01)
          change (gamma interp S g (kdfCk ck).2).length = 32 at hlen; rw [hnil] at hlen; cases hlen)
        (by unfold notSpqrHeaded; rw [hpack]; simp only [DY.Bytes.view?_pack_cross]; repeat (first | exact rfl | constructor))
        (by unfold Symbolic.Swarm.CREF.TR.G1.notOpaqueHeaded; rw [hpack]
            simp only [DY.Bytes.view?_pack_cross]; repeat (first | exact rfl | constructor))
    have hmemo_mac : ∀ salt seed peer my wire {e}, e ∈ (gamma' interp S g seed).memo →
        e ∈ (gamma' interp S g (computeMac (trMsgKeys salt seed).macKey peer my wire)).memo := fun _ _ _ _ _ _ he =>
      Symbolic.Swarm.CREF.TR.G1.memo_mem_of_trunc8 interp S g _
        (Symbolic.Swarm.CREF.TR.G1.Spine.memo_mem_of_kdfExtract_left interp S g _ _
          (Symbolic.Swarm.CREF.TR.G1.Spine.memo_mem_of_kdfExtract_left interp S g _ _
            (Symbolic.Swarm.CREF.TR.G1.Spine.memo_mem_of_kdfExtract_right interp S g _ _ he)))
    have hnot_pt : ∀ ck : Bytes, (kdfCk ck).2 ∉ plaintextTermsKg vis₁ := fun ck hmem =>
      let ⟨_, _, heq⟩ := plaintextTermsKg_is_randTerm hm_pre _ hmem
      DY.BytesView.pack_ne_pack_of_proj_none heq
    have hx1 : ((kdfCk ck_c).2, (gamma' interp S g (kdfCk ck_c).2).shape, gamma interp S g (kdfCk ck_c).2) ∈
        (t_s :: (whisperTrialsKeygen interp ks S g tr msg_s).flatMap (trialTermsKg salts msg_s)).flatMap
          (fun u => (gamma' interp S g u).memo) :=
      List.mem_flatMap.mpr ⟨_, List.mem_cons_of_mem t_s (List.mem_flatMap.mpr ⟨ctx_c, hctx_c, by
          unfold trialTermsKg; rw [hctx_c_seed]
          exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨DY.Spqr.zeroKey, List.mem_cons_self,
            List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))⟩)⟩),
        hmemo_mac _ _ _ _ _ (hself ck_c)⟩
    have hx2 : ((kdfCk ck_s).2, (gamma' interp S g (kdfCk ck_s).2).shape, gamma interp S g (kdfCk ck_s).2) ∈
        (t_s :: (whisperTrialsKeygen interp ks S g tr msg_s).flatMap (trialTermsKg salts msg_s)).flatMap
          (fun u => (gamma' interp S g u).memo) :=
      List.mem_flatMap.mpr ⟨t_s, List.mem_cons_self, by
        rw [Symbolic.Swarm.CREF.TR.G1.parseTrSignalMsg_eq_concat hparse_s, hmac_s]
        exact Symbolic.Swarm.CREF.TR.G1.Spine.memo_mem_of_concat_right interp S g _ _ (hmemo_mac _ _ _ _ _ (hself ck_s))⟩
    exact hnc_t (.inl ⟨_, hx1, _, List.mem_append_right _ hx2, hsh_ne,
      .inl (by unfold assumedInjectiveKg; dsimp only
               rw [show (kdfCk ck_c).2.view? DY.KdfExtract.KdfExtract.SubF = some { salt := ck_c, ikm := litByte 0x01 } from
                 DY.BytesView.view_pack (SubF := DY.KdfExtract.KdfExtract.SubF) { salt := ck_c, ikm := litByte 0x01 }]
               simp),
      fun hpt => False.elim (hnot_pt ck_c (by simpa [List.append_nil] using hpt)),
      fun hpt => False.elim (hnot_pt ck_s (by simpa [List.append_nil] using hpt)), hγ_eq⟩)
  have hm := compChainRootFrom1_depth_eq_of_shape_eq interp S g hr_c hr_s
    (shape_chainKeyAt_inj' interp S g msg_s.counter.toNat (shape_kdfCk_snd_inj' interp S g hsh_eq))
  omega

private theorem messageDecryptSkipped_ok_inv_kg {tr : ExecTrace} {me : Participant}
    {stateIdx msgIdx skIdx pqIdx : Nat} {spqrMsgIdx : UInt32}
    (hok : (Step.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).ok tr = true) :
    ∃ (st : TRState) (t : Bytes) (msg : TRSignalMsg) (seed : Bytes) (rIdx srcIdx : Nat)
      (spqr' key pqSalt ptTerm : Bytes),
      ((getLocalState me stateIdx : Traceful TRState).run tr).1 = some st ∧
      tr.getMessageSentAt msgIdx = some t ∧ parseTrSignalMsg t = some msg ∧
      msg.version = messageVersion ∧
      (tr.at? skIdx : Option TREntry) =
        some ⟨SkippedKeyStored (st.sessionInfo me) msg.ratchetKey msg.counter seed rIdx srcIdx⟩ ∧
      (findRecvChain st.recv msg.ratchetKey).isSome = true ∧
      skippedKeyUsedB tr skIdx = false ∧
      DY.Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx = some (spqr', key) ∧
      VerifyTail tr pqIdx st msg key pqSalt seed ptTerm := by
  have hok' := (stepIn_ok DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability _ tr).symm.trans hok
  dsimp only [DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability, make] at hok'
  unfold DY.Libsignal.TripleRatchet.messageDecryptSkipped at hok'
  obtain ⟨st, t, msg, hst, ht, hp, hv, hok'⟩ := decrypt_prefix_inv_kg hok'
  rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst, DY.getEntry_eq_1, DY.Traceful.run_mk] at hok'
  rcases hsk : (tr.at? skIdx : Option TREntry) with _ | ⟨⟨ev_sk⟩⟩ <;> rw [hsk] at hok'; · cases hok'
  cases ev_sk with
  | SkippedKeyStored s_sk pk_sk n_sk seed rIdx srcIdx =>
    dsimp only at hok'
    by_cases hg : s_sk = st.sessionInfo me ∧ pk_sk = msg.ratchetKey ∧
        n_sk = msg.counter ∧ (findRecvChain st.toDRState.recv pk_sk).isSome = true
    · rcases hg with ⟨rfl, rfl, rfl, hfind⟩
      simp only [_root_.guard, hfind, and_self, ↓reduceIte, DY.Traceful.run_bind,
        DY.Traceful.run_pure, DY.Libsignal.TripleRatchet.guardTrace, DY.Traceful.run_mk] at hok'
      cases hunused : skippedKeyUsedB tr skIdx <;> simp only [hunused, Bool.not_false, ↓reduceIte] at hok'
      · rcases hspqr : DY.Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx with _ | ⟨spqr', key⟩ <;>
          simp only [hspqr, DY.Traceful.run_failure] at hok'; · cases hok'
        obtain ⟨pqSalt, ptTerm, hvt⟩ := send_recv_verify_ok_inv_kg hok'
        rw [DY.Traceful.run_pure, DY.Traceful.run_mk] at hvt
        exact ⟨st, t, msg, seed, rIdx, srcIdx, spqr', key, pqSalt, ptTerm, hst, ht, hp, hv, rfl, hfind, rfl, hspqr, hvt⟩
      · simp at hok'
    · simp only [_root_.guard, hg, ↓reduceIte, Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst,
        DY.Traceful.run_failure] at hok'; cases hok'
  | _ => simp [DY.Traceful.run_failure] at hok'

private theorem messageDecrypt_ok_inv_kg {tr : ExecTrace} {me : Participant}
    {stateIdx msgIdx pqIdx : Nat} {spqrMsgIdx : UInt32}
    (hok : (Step.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).ok tr = true) :
    ∃ (st : TRState) (t : Bytes) (msg : TRSignalMsg),
      ((getLocalState me stateIdx : Traceful TRState).run tr).1 = some st ∧
      tr.getMessageSentAt msgIdx = some t ∧ parseTrSignalMsg t = some msg ∧
      msg.version = messageVersion ∧
      ((∃ c seed c' spqr' key pqSalt ptTerm,
          findRecvChain st.recv msg.ratchetKey = some c ∧
          consumeMessageKey c msg.counter = some (seed, c') ∧
          DY.Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx = some (spqr', key) ∧
          VerifyTail tr pqIdx st msg key pqSalt seed ptTerm) ∨
       (∃ seed c' spqr' key pqSalt ptTerm,
          findRecvChain st.recv msg.ratchetKey = none ∧
          x25519LowOrder msg.ratchetKey = false ∧
          consumeMessageKey (trDhRatchetState st msg.ratchetKey tr.length).2 msg.counter = some (seed, c') ∧
          DY.Spqr.spqrRecv (trDhRatchetState st msg.ratchetKey tr.length).1.spqr
            msg.pqRatchet spqrMsgIdx = some (spqr', key) ∧
          VerifyTail (tr.append (⟨32⟩ : DY.Random.ExecEntryT)) pqIdx
            (trDhRatchetState st msg.ratchetKey tr.length).1 msg key pqSalt seed ptTerm)) := by
  have hok' := (stepIn_ok DY.Libsignal.TripleRatchet.messageDecrypt.reachability _ tr).symm.trans hok
  dsimp only [DY.Libsignal.TripleRatchet.messageDecrypt.reachability, make] at hok'
  rw [messageDecrypt_eq_inline] at hok'; dsimp only at hok'
  obtain ⟨st, t, msg, hst, ht, hp, hv, hok'⟩ := decrypt_prefix_inv_kg hok'
  refine ⟨st, t, msg, hst, ht, hp, hv, ?_⟩
  rcases h_ens : (DY.Libsignal.TripleRatchet.ensureReceiverChain st msg.ratchetKey).run tr with
    ⟨_ | ⟨st1, c1, isR⟩, tr_e⟩
  · rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst, h_ens] at hok'; cases hok'
  rw [Symbolic.Swarm.CREF.TR.RecvDec.run_bind_fst, h_ens] at hok'; dsimp only at hok'
  rcases hc : consumeMessageKey c1 msg.counter with _ | ⟨seed, c'⟩ <;>
    simp only [hc, DY.Traceful.run_failure] at hok'; · cases hok'
  rcases hs : DY.Spqr.spqrRecv st1.spqr msg.pqRatchet spqrMsgIdx with _ | ⟨spqr', key⟩ <;>
    simp only [hs, DY.Traceful.run_failure] at hok'; · cases hok'
  obtain ⟨pqSalt, ptTerm, hvt⟩ := send_recv_verify_ok_inv_kg hok'
  rcases hfind : findRecvChain st.recv msg.ratchetKey with _ | c
  · cases hlow : x25519LowOrder msg.ratchetKey with
    | true =>
      have hfail : ((DY.Libsignal.TripleRatchet.ensureReceiverChain st msg.ratchetKey).run tr).1 = none := by
        rw [DY.Libsignal.TripleRatchet.ensureReceiverChain_eq_recvChainFor]
        unfold recvChainFor DY.Libsignal.TripleRatchet.TRState.toDRState
        simp only [hfind, hlow, ↓reduceIte, DY.Traceful.run_failure]
      rw [h_ens] at hfail; cases hfail
    | false =>
      obtain ⟨h1, h2⟩ := ensureReceiverChain_run_ratchet tr hfind hlow
      rw [h_ens] at h1 h2; dsimp only at h1 h2
      rcases Option.some.inj h1 with ⟨rfl, rfl, rfl⟩; rw [h2] at hvt
      exact .inr ⟨seed, c', spqr', key, pqSalt, ptTerm, rfl, rfl, hc, hs, hvt⟩
  · obtain ⟨h1, h2⟩ := ensureReceiverChain_run_noRatchet tr hfind
    rw [h_ens] at h1 h2; dsimp only at h1 h2
    rcases Option.some.inj h1 with ⟨rfl, rfl, rfl⟩; rw [h2] at hvt
    exact .inl ⟨c1, seed, c', spqr', key, pqSalt, ptTerm, rfl, hc, hs, hvt⟩

private theorem decRatchetPreTr_frame_kg (tr : ExecTrace) (me : Participant) (st1 : TRState)
    (pk key : Bytes) :
    let tr_rpre := decRatchetPreTr tr me st1 pk key
    tr ≤ tr_rpre ∧
    (∀ i, (tr_rpre.at? i : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) =
      (tr.at? i : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent))) ∧
    (∀ i, (tr_rpre.at? i : Option (DY.ProtocolEvent.ExecEntryT ComposedEvent)) =
      (tr.at? i : Option (DY.ProtocolEvent.ExecEntryT ComposedEvent))) ∧
    (∀ i, (tr_rpre.at? i : Option StEntry) = (tr.at? i : Option StEntry)) ∧
    (∀ skIdx, skippedKeyUsedB tr_rpre skIdx = skippedKeyUsedB tr skIdx) ∧
    (∀ s' seed' cnt' rIdx',
      receiverKeyUsedB tr_rpre s' seed' cnt' rIdx' = receiverKeyUsedB tr s' seed' cnt' rIdx') ∧
    (∀ i, i < tr.length → (tr_rpre.at? i : Option TREntry) = (tr.at? i : Option TREntry)) := by
  refine ⟨by unfold decRatchetPreTr; exact le_append_of_le (le_append_of_le (le_append_of_le (DY.Trace.append_le _ _) _) _) _,
    fun _ => by unfold decRatchetPreTr; repeat rw [at?_append_non_entry _ _ rfl],
    fun _ => by unfold decRatchetPreTr; repeat rw [at?_append_non_entry _ _ rfl],
    fun _ => by unfold decRatchetPreTr; repeat rw [at?_append_non_entry _ _ rfl],
    fun _ => by
      unfold decRatchetPreTr
      rw [skippedKeyUsedB_append_trEntry_other_a2 _ _ (fun _ _ h => by cases h),
        skippedKeyUsedB_append_trEntry_other_a2 _ _ (fun _ _ h => by cases h),
        skippedKeyUsedB_append_non_tr_a2 _ _ rfl, skippedKeyUsedB_append_non_tr_a2 _ _ rfl],
    fun _ _ _ _ => by
      unfold decRatchetPreTr
      rw [receiverKeyUsedB_append_trEntry_other_a2 _ _ (fun _ _ _ _ _ _ h => by cases h),
        receiverKeyUsedB_append_trEntry_other_a2 _ _ (fun _ _ _ _ _ _ h => by cases h),
        receiverKeyUsedB_append_non_tr_a2 _ _ rfl, receiverKeyUsedB_append_non_tr_a2 _ _ rfl],
    fun i hlt => by
      unfold decRatchetPreTr
      rw [Symbolic.Swarm.CREF.TR.RecvDec.at?_append_of_lt _ _ (by simp only [append_length]; omega),
        Symbolic.Swarm.CREF.TR.RecvDec.at?_append_of_lt _ _ (by simp only [append_length]; omega),
        at?_append_non_entry _ _ rfl, at?_append_non_entry _ _ rfl]⟩

private abbrev SkEntryKg (interp : ExternInterpretation) (g : Ghost) (T : ExecTrace)
    (p : Participant) (st' : TRState) (c_k : ChainRec) (k_m : BitVec 32 × HwBytes) : Prop :=
  ∃ pk rIdx srcIdx skIdx seed,
    T.EventLoggedAt (SkippedKeyStored (st'.sessionInfo p) pk (UInt32.ofBitVec k_m.1) seed rIdx srcIdx) skIdx ∧
    !skippedKeyUsedB T skIdx ∧ !receiverKeyUsedB T (st'.sessionInfo p) seed (UInt32.ofBitVec k_m.1) rIdx ∧
    gamma interp (realOpaqueSem interp) g seed = k_m.2 ∧
    c_k.senderRatchetKey = serializedKey (gamma interp (realOpaqueSem interp) g pk) ∧
    (findRecvChain st'.recv pk).isSome = true

private theorem skInv_decTailTr_old_kg {tr_pre tr_base : ExecTrace} {p : Participant}
    {st1 : TRState} {c_b c' : RecvChain} {pkL seed_s pqSalt_s ptTerm_s spqr_s' pk_k seed_k : Bytes}
    {ctr : UInt32} {rIdx_k srcIdx_k skIdx_k : Nat} {c_k : ChainRec} {k_m : BitVec 32 × HwBytes}
    (hlog : tr_base.EventLoggedAt
      (SkippedKeyStored (st1.sessionInfo p) pk_k (UInt32.ofBitVec k_m.1) seed_k rIdx_k srcIdx_k) skIdx_k)
    (hsu_eq : skippedKeyUsedB tr_base skIdx_k = skippedKeyUsedB tr_pre skIdx_k)
    (hru_eq : receiverKeyUsedB tr_base (st1.sessionInfo p) seed_k (UInt32.ofBitVec k_m.1) rIdx_k =
      receiverKeyUsedB tr_pre (st1.sessionInfo p) seed_k (UInt32.ofBitVec k_m.1) rIdx_k)
    (hsu : !skippedKeyUsedB tr_pre skIdx_k = true)
    (hru : !receiverKeyUsedB tr_pre (st1.sessionInfo p) seed_k (UInt32.ofBitVec k_m.1) rIdx_k = true)
    (hgam : gamma interp (realOpaqueSem interp) g seed_k = k_m.2)
    (hlink : c_k.senderRatchetKey = serializedKey (gamma interp (realOpaqueSem interp) g pk_k))
    (hne_cnt : ¬ (seed_s = seed_k ∧ ctr = UInt32.ofBitVec k_m.1 ∧ c_b.rIdx = rIdx_k))
    (hfind' : (findRecvChain (setRecvChain st1.recv c') pk_k).isSome = true) :
    SkEntryKg interp g
      (Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.decTailTr tr_base p stateIdx st1 c_b c'
        pkL seed_s pqSalt_s ptTerm_s spqr_s' ctr)
      p { st1 with recv := setRecvChain st1.recv c', spqr := spqr_s' } c_k k_m := by
  have hlt := lt_length_of_at?_some ((DY.Trace.EventLoggedAt_eq_1 ..).mp hlog)
  refine ⟨pk_k, rIdx_k, srcIdx_k, skIdx_k, seed_k, ?_, ?_, ?_, hgam, hlink, hfind'⟩
  · rwa [eventLoggedAt_decTailTr_lt _ _ _ _ _ _ _ _ _ _ _ _ hlt]
  · rw [skippedKeyUsedB_decTailTr, hsu_eq]; exact hsu
  · rw [receiverKeyUsedB_decTailTr,
      show ({ st1 with recv := setRecvChain st1.recv c', spqr := spqr_s' } : TRState).sessionInfo p =
        st1.sessionInfo p from rfl, hru_eq]
    rw [show decide (st1.sessionInfo p = st1.sessionInfo p ∧ seed_s = seed_k ∧
      ctr = UInt32.ofBitVec k_m.1 ∧ c_b.rIdx = rIdx_k) = false from
      decide_eq_false (fun ⟨_, h1, h2, h3⟩ => hne_cnt ⟨h1, h2, h3⟩), Bool.or_false]; exact hru

private theorem skInv_decTailTr_new_kg {tr_pre tr_base : ExecTrace} {p : Participant} {j : Nat}
    {st1 : TRState} {c_b c' : RecvChain} {pkL seed_s pqSalt_s ptTerm_s spqr_s' : Bytes}
    {ctr : UInt32} {c_k : ChainRec} {k_m : BitVec 32 × HwBytes}
    (hreach_pre : tr_pre.Reachable reachability) (hlen_ge : tr_pre.length ≤ tr_base.length)
    (hsu_eq : skippedKeyUsedB tr_base (tr_base.length + j) = skippedKeyUsedB tr_pre (tr_base.length + j))
    (hru_eq : receiverKeyUsedB tr_base (st1.sessionInfo p) (kdfCk (chainKeyAt c_b.chainKey j)).2
      (UInt32.ofBitVec k_m.1) c_b.rIdx = false)
    (hjLt : j < ctr.toNat - c_b.index.toNat) (hjU32 : UInt32.ofBitVec k_m.1 = c_b.index + UInt32.ofNat j)
    (hjNe : UInt32.ofBitVec k_m.1 ≠ ctr)
    (hjSeed : k_m.2 = gamma interp (realOpaqueSem interp) g (kdfCk (chainKeyAt c_b.chainKey j)).2)
    (hlinkNew : c_k.senderRatchetKey = serializedKey (gamma interp (realOpaqueSem interp) g pkL))
    (hfind' : (findRecvChain (setRecvChain st1.recv c') pkL).isSome = true) :
    SkEntryKg interp g
      (Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.decTailTr tr_base p stateIdx st1 c_b c'
        pkL seed_s pqSalt_s ptTerm_s spqr_s' ctr)
      p { st1 with recv := setRecvChain st1.recv c', spqr := spqr_s' } c_k k_m := by
  refine ⟨pkL, c_b.rIdx, stateIdx, tr_base.length + j, (kdfCk (chainKeyAt c_b.chainKey j)).2,
    hjU32 ▸ hsk'_decTailTr_of_new_exact_tr tr_base p stateIdx st1 c_b c' pkL seed_s
      pqSalt_s ptTerm_s spqr_s' ctr hjLt, ?_, ?_, hjSeed.symm, hlinkNew, hfind'⟩
  · rw [skippedKeyUsedB_decTailTr, hsu_eq, skippedKeyUsedB_of_ge_length_tr hreach_pre (by omega)]; rfl
  · rw [receiverKeyUsedB_decTailTr,
      show ({ st1 with recv := setRecvChain st1.recv c', spqr := spqr_s' } : TRState).sessionInfo p =
        st1.sessionInfo p from rfl]
    simp only [show ¬ (ctr = UInt32.ofBitVec k_m.1) from fun h => hjNe h.symm,
      false_and, and_false, decide_false, Bool.or_false, hru_eq]; rfl

end DecStepInv

theorem stepInvAtKg_of_signalMsg_decrypt_kg {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} (hmatch : RealPrimsMatchKg interp)
    (hEq : ExternCryptoLawsHold interp) {ks : KeygenSetup} (hwf : KeygenSetupWF ks)
    {kb : KeygenBoot Rel ks} {t : CliTurnKg} {evs₁ : List CliEventKg} {accepted : List HwBytes}
    {c : CliCallKg} {peer : Address} {body out : HwBytes} {files : DirectorySnapshot}
    {wrapped : Bool} {stB_pre : PqParty} {peerId' : Option IdentityKey} {x : RecordExtras}
    {g' : GhostState HwBytes} {s_old s_new : Session HwBytes} {s' : SessionState HwBytes}
    {parsed : SignalMessage} {msgType : MessageType} {expected : Option HwBytes}
    (hinv : StepInvKg interp ks kb t evs₁ accepted) (hcmd : c.cmd = .recv peer)
    (hcoins : c.coins.length = 32) (hbo : BobCallAllowedKg ks t c)
    (hnot_nm : ¬ PreKeyNoMatchKg ks t c)
    (hP_bob : c.party = ks.bob →
      PartyInvFor interp realPEParams ks accepted ks.bob stB_pre (t.dirs ks.bob))
    (hdeq_bob : c.party = ks.bob → DirReadEquiv (scrubDir files)
      (filesOf (Symbolic.Proofs.Keygen.PqPartyInvN.encodeDirForAddrs realPEParams
        (addrOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob)
        (peerOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob)
        { stB_pre with peerId := peerId', session := some (x, g') })))
    (hwrap : SignalMsgWrapSpecKg interp ks evs₁ (runEventOfKg c (some (0, out))) body wrapped)
    (hrec_old : t.records ks c.party = some (recordBytes (sessionToRecordRecPending s_old)))
    (hrec_new : (t.after ks c 0 out files).records ks c.party = some (recordBytes (sessionToRecordRec s_new)))
    (hrec_other : ∀ q, q ≠ c.party → (t.after ks c 0 out files).records ks q = t.records ks q)
    (hsteady_new : (recordBytes (sessionToRecordRec s_new)).length < 2 ^ 32 - 2 ^ 20 →
      SteadyRecordCanonKg (recordBytes (sessionToRecordRec s_new)))
    (hs_new_state : s_new = { s_old with state := s', pendingPreKey := none, pendingKyberPreKey := none })
    (hTryFrom : SignalMessage.tryFrom protoSignalCodec body = .ok parsed)
    (hdec : SessionState.tryDecryptFromRecord realPEParams.C (pqxdhSpqrSession realPEParams)
      expected parsed msgType (bytesToKey32 c.coins) s_old.state = (.ok out, s'))
    {g : Ghost} {ss : List Step} {vis : List VisEntry}
    (hE : ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g ss vis
      (evs₁ ++ [.run (runEventOfKg c (some (0, out)))]))
    (hnrc : ¬ ReadCollisionKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g ss
      (evs₁ ++ [.run (runEventOfKg c (some (0, out)))])) :
    StepInvAtKg interp ks (realOpaqueSem interp) g ss
      (t.after ks c 0 out files) (evs₁ ++ [.run (runEventOfKg c (some (0, out)))]) accepted := by
  let S := realOpaqueSem interp
  let F := (cryptoOf' (interpOfParams interp realPEParams)).F
  let ev := runEventOfKg c (some (0, out))
  obtain ⟨ss₁, pre, s_step, tail, vis₁, vis₂, rfl, rfl, hE₁, hnrc₁, hpre, htail, hrm⟩ :=
    matchesEventsKeygen_snoc_run1_split (out := out) rfl hE hnrc
  have hi_pre := stepInvAtKg_of_appendsOnlyEnv
    (by unfold runTraceN; rw [runSteps_append]; exact appendsOnlyEnv_of_all_invisible pre _ hpre)
    rfl (hinv.clean g ss₁ vis₁ hE₁ hnrc₁)
  let tr_pre := runTraceN ks (ss₁ ++ pre)
  have hm_pre := matchesEventsAtKeygen_append_invisible hpre hE₁.2.2.2.2
  obtain ⟨hpre_wf, hs_wf⟩ := (stepsWF_append_iff (ss₁ ++ pre) (s_step :: tail) (setupTraceN ks)).mp
    (by simpa [List.append_assoc] using hE.2.2.2.1.2.2.1)
  have hrf_pre := (Symbolic.Proofs.DyWP.TraceWP.trRecvFreshAllKg_of_matchesEventsAtKeygen hm_pre
    hE.2.2.2.1.2.1 hpre_wf
    (fun q idx st _ hget _ => False.elim (Symbolic.Proofs.DyWP.TraceWP.noTRStored_setupTraceN ks q st idx
      (at?_eq_some_of_getLocalState_some hget)))
    (Symbolic.Proofs.DyWP.TraceWP.traceStatesP_setupTraceN ks)).1
  have hreach_pre : tr_pre.Reachable reachability := runSteps_reachable (ss₁ ++ pre) hE.2.2.2.1.2.1 hpre_wf
  have hs_preCond : s_step.PreCond tr_pre := hs_wf.1
  obtain ⟨_, hparty_s, hfits, _, hok_s, _, hvis_eq, inp, drs, outs, hvis_split, hbm_inp, hdm, hom, hrf_inp, hpf⟩ := hrm
  have hrw_eq := signalMsgWrapSpecKg_runWrapped (peer := peer) (by simp [runEventOfKg, hcmd]) hwrap
  have hrb_ev := signalMsgWrapSpecKg_recvBody hwrap
  have hnot_col_at : ∀ (msgIdx : Nat) (t_msg : Bytes),
      ((∃ me stIdx pqIdx spqrIdx, s_step = .messageDecrypt me stIdx msgIdx pqIdx spqrIdx) ∨
       (∃ me stIdx skIdx pqIdx spqrIdx, s_step = .messageDecryptSkipped me stIdx msgIdx skIdx pqIdx spqrIdx)) →
      tr_pre.getMessageSentAt msgIdx = some t_msg →
      ¬ RecvCollisionOnKeygen interp ks S g tr_pre vis₁ (honestSaltsOfKeygen ks (ss₁ ++ pre)) t_msg :=
    fun msgIdx t_msg hs_dec ht_at hcol => hnrc ⟨evs₁, ev, [], ss₁ ++ pre, tail, s_step, vis₁, out,
      rfl, by simp [List.append_assoc], ⟨peer, by simp [ev, runEventOfKg, hcmd]⟩, rfl, hm_pre, by
        rcases hs_dec with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;> exact ⟨body, t_msg, hrb_ev, ht_at, hcol⟩⟩
  obtain ⟨hparty_ab, _, st₀, stateIdx₀, hrr_or, hst₀_get, hcurr₀, hrel_rr₀, hsk_inv₀_rr, hks₀, hnd₀_rr⟩ :=
    hi_pre.recInv c.party _ hrec_old
  obtain ⟨hrel₀, hrc_eq_rr⟩ := Symbolic.Proofs.DyWP.StepWP.recInv_extract_stateRel
    (hrr_or.imp Eq.symm fun ⟨r, h, hr⟩ => ⟨r, h.symm, hr⟩) hrel_rr₀
  have hsk_inv₀ : SkInvKg interp g tr_pre c.party st₀ (sessionToRecordRec s_old) := by
    unfold SkInvKg; rwa [← hrc_eq_rr]
  have hnd₀ : RcNodupLtKg (sessionToRecordRec s_old) := by
    unfold RcNodupLtKg; rwa [← hrc_eq_rr]
  obtain ⟨hF_pre, hRel_pre⟩ := hrf_pre c.party stateIdx₀ st₀ hparty_ab hst₀_get hcurr₀
  have hst₀_avail := mem_availableStatesKeygen_of_getLocalState hst₀_get
  have hnodup_st₀ : (st₀.recv.map RecvChain.ratchetKey).Nodup :=
    List.Nodup.of_map (gamma interp S g) (by rw [List.map_map]; exact hi_pre.chist.2.2.2 st₀ hst₀_avail)
  obtain ⟨remIk, r2, mkGen, newPqrState, pqrKey, _, hRem, hSpqr, hDec, hSt', hBranch⟩ :=
    tryDecryptFromRecord_realPEParams_branch hmatch hdec
  have hs_new_eq : s_new = { s_old with
      state := { s_old.state with
        rootKey := r2.rootKey, previousCounter := r2.previousCounter, senderChain := r2.senderChain,
        receiverChains := r2.receiverChains, pqRatchetState := newPqrState, pendingPreKey := false }
      pendingPreKey := none, pendingKyberPreKey := none } := by rw [hs_new_state, hSt']
  have hctx : DecStepCtxKg interp ks g (ss₁ ++ pre) t evs₁ accepted c peer out files stB_pre peerId'
      x g' s_old s_new st₀ stateIdx₀ :=
    ⟨hwf, hcmd, hbo, hnot_nm, hP_bob, hdeq_bob, hi_pre, hparty_ab, hrec_old, hrec_new, hrec_other,
      hsteady_new, hst₀_get, hcurr₀, hrel₀, hsk_inv₀, hks₀, hnd₀, hreach_pre, hF_pre, hRel_pre⟩
  let SymEv (msg_s : TRSignalMsg) (rIdx_s : Nat) : Prop :=
    ∃ t_s seed_s pqSalt_s ctx_s,
      t_s ∈ recvRepresentationsOnKg interp S g tr_pre body ∧
      parseTrSignalMsg t_s = some msg_s ∧ msg_s.version = messageVersion ∧
      msg_s.counter = UInt32.ofBitVec parsed.counter ∧
      parsed.senderRatchetKey.bytes.toList = gamma interp S g msg_s.ratchetKey ∧
      ¬ RecvCollisionOnKeygen interp ks S g tr_pre vis₁ (honestSaltsOfKeygen ks (ss₁ ++ pre)) t_s ∧
      ctx_s ∈ whisperTrialsKeygen interp ks S g tr_pre msg_s ∧ ctx_s.seed? = some seed_s ∧
      msg_s.mac = computeMac (trMsgKeys pqSalt_s seed_s).macKey st₀.peerIk st₀.myIk msg_s.wire ∧
      SeedAtCounterOfSessionKg tr_pre (st₀.sessionInfo c.party) msg_s.counter rIdx_s seed_s
  have hskip_rIdx : ∀ {msg_s : TRSignalMsg} {rIdx_s : Nat}, SymEv msg_s rIdx_s →
      exec (CryptoGames.LibsignalSession.RatchetState.takeSkippedKey parsed.senderRatchetKey parsed.counter)
        (ratchetStateOf s_old.state) = (.ok (some mkGen), r2) →
      parsed.verifyMacWithAddresses F expected remIk s_old.state.localIdentity
        (mkGen.generateKeys F pqrKey).macKey = true →
      ∃ pk_k rIdx_k srcIdx_k skIdx_k seed_k,
        tr_pre.EventLoggedAt (SkippedKeyStored (st₀.sessionInfo c.party) pk_k
          (UInt32.ofBitVec parsed.counter) seed_k rIdx_k srcIdx_k) skIdx_k ∧
        serializedKey (gamma interp S g pk_k) = parsed.senderRatchetKey.serialize ∧
        rIdx_k = rIdx_s := by
    rintro msg_s rIdx_s ⟨t_s, seed_s, pqSalt_s, ctx_s, ht_rep, hparse_s, hver_s, hctr_eq, hrk_gam,
      hnc_t, hctx_s, hctx_s_seed, hmac_s, hseed_s_at⟩ hTake hMac
    obtain ⟨_, ch, _, _, hch, hsrk_ch, _, _, hmk_ctr, hmk_mem, _, _⟩ :=
      Proofs.libsignal.RngG.CliPure.R3.takeSkippedKey_ok_some_inv hTake
    let c_ch := receiverChainToChainRec ch
    have hkm_mem : (parsed.counter, mkGen.seed) ∈ c_ch.messageKeys := by
      have h := List.mem_map_of_mem (f := fun m : MessageKeyGenerator => (m.counter, m.seed)) hmk_mem
      rwa [hmk_ctr] at h
    obtain ⟨pk_k, rIdx_k, srcIdx_k, skIdx_k, seed_k, hlog_k, _, _, hseed_k_gam, hpk_k_ser, hfind_k⟩ :=
      hsk_inv₀ c_ch (List.mem_map_of_mem (List.mem_of_getElem? hch)) _ hkm_mem
    have hser_pk_k : serializedKey (gamma interp S g pk_k) = parsed.senderRatchetKey.serialize :=
      hpk_k_ser.symm.trans (congrArg PublicKey.serialize hsrk_ch)
    have hγ_pk_k : gamma interp S g pk_k = gamma interp S g msg_s.ratchetKey := by
      simpa [serializedKey, ecKey, PublicKey.serialize, CryptoGames.LibsignalSession.djbType, hrk_gam] using hser_pk_k
    obtain ⟨ctx_c, hctx_c, hctx_c_m⟩ :=
      whisperTrialsKeygen_mem_of_skippedKeyStored interp ks S g tr_pre hver_s hst₀_avail hfind_k
        (hctr_eq ▸ hlog_k) hγ_pk_k
    exact ⟨pk_k, rIdx_k, srcIdx_k, skIdx_k, seed_k, hlog_k, hser_pk_k,
      rIdx_eq_of_branch_trial_kg hmatch hm_pre hst₀_avail hrel₀ hks₀ hRem hTryFrom ht_rep hparse_s
        hSpqr hDec hMac hnc_t hctx_c hctx_c_m hseed_k_gam.symm
        (seedAtCounter_of_skippedKeyStored_kg hreach_pre (hctr_eq ▸ hlog_k))
        hctx_s hctx_s_seed hmac_s hseed_s_at⟩
  have hexist_rIdx : ∀ {spqr_s' : Bytes} {msg_s : TRSignalMsg} {rIdx_s : Nat}
      {ck ck_adv ck_next : ChainKey} {r_adv : RatchetState}, SymEv msg_s rIdx_s →
      gamma interp S g spqr_s' = newPqrState →
      (ratchetStateOf s_old.state).findReceiverChainKey parsed.senderRatchetKey = .ok (some ck) →
      ¬ (parsed.counter < ck.index) →
      (parsed.counter - ck.index).toNat ≤ (ratchetStateOf s_old.state).maxForwardJumps →
      exec (advanceChain F parsed.senderRatchetKey parsed.counter (parsed.counter - ck.index).toNat ck)
        (ratchetStateOf s_old.state) = (.ok ck_adv, r_adv) →
      ck_adv.nextChainKey F = .ok ck_next →
      exec (setReceiverChainKey parsed.senderRatchetKey ck_next) r_adv = (.ok (), r2) →
      mkGen = ck_adv.messageKeys F →
      parsed.verifyMacWithAddresses F expected remIk s_old.state.localIdentity
        (mkGen.generateKeys F pqrKey).macKey = true →
      ∃ c_c ∈ st₀.recv, ∃ seed_c c_c', consumeMessageKey c_c msg_s.counter = some (seed_c, c_c') ∧
        c_c.rIdx = rIdx_s := by
    rintro spqr_s' msg_s rIdx_s ck ck_adv ck_next r_adv ⟨t_s, seed_s, pqSalt_s, ctx_s, ht_rep, hparse_s,
      hver_s, hctr_eq, hrk_gam, hnc_t, hctx_s, hctx_s_seed, hmac_s, hseed_s_at⟩
      hspqr_gam hFind hNotLt hJump hAdv hNext hSet hMkGen hMac
    obtain ⟨_, _, c_c, _, seed_c, c_c', _, hc_c_get, _, _, htheir_c, _, _, hcons_c, hmk_seed,
        _, _, _, _, _, _⟩ := stateRel_and_consumeMessageKey_of_existing_tr interp S g hrel₀
      hnodup_st₀ (rk_and_recvCk_len_of_stateRel_kg hrel₀).2 hspqr_gam hFind hNotLt hJump hAdv hNext hSet
    have hc_c_mem : c_c ∈ st₀.recv := List.mem_of_getElem? hc_c_get
    have hγ_c_rk : gamma interp S g c_c.ratchetKey = gamma interp S g msg_s.ratchetKey := by
      have h1 : parsed.senderRatchetKey.bytes.toList = gamma interp S g c_c.ratchetKey := by
        rw [htheir_c]; exact Proofs.libsignal.RngG.CliPure.DecCrypto.vec32_toList_of_length_eq_32 _
          (hi_pre.chist.1 st₀ hst₀_avail c_c hc_c_mem)
      exact h1.symm.trans hrk_gam
    let ctx_c : TrialCtxKg :=
      ⟨st₀.peerIk, st₀.myIk,
        [c_c.chainKey, c_c'.chainKey] ++ DY.Libsignal.TripleRatchet.skippedSeeds c_c msg_s.counter,
        ownKeysKeygen ks tr_pre st₀ msg_s, some seed_c⟩
    have hcons_c' : consumeMessageKey c_c msg_s.counter = some (seed_c, c_c') := hctr_eq ▸ hcons_c
    have hctx_c : ctx_c ∈ whisperTrialsKeygen interp ks S g tr_pre msg_s := by
      unfold whisperTrialsKeygen; simp only [hver_s, ↓reduceIte]
      exact List.mem_flatMap.mpr ⟨st₀, hst₀_avail, List.mem_append_left _ (List.mem_map.mpr
        ⟨c_c, List.mem_append_left _ (List.mem_filter.mpr ⟨hc_c_mem, decide_eq_true hγ_c_rk⟩),
          by dsimp only [ctx_c]; rw [hcons_c']⟩)⟩
    exact ⟨c_c, hc_c_mem, seed_c, c_c', hctr_eq ▸ hcons_c,
      rIdx_eq_of_branch_trial_kg hmatch hm_pre hst₀_avail hrel₀ hks₀ hRem hTryFrom ht_rep hparse_s
        hSpqr hDec hMac hnc_t hctx_c ⟨rfl, rfl, rfl, rfl⟩ (hMkGen ▸ hmk_seed)
        (seedAtCounter_of_recvChain_kg hreach_pre hst₀_get hc_c_mem (hctr_eq ▸ hcons_c))
        hctx_s hctx_s_seed hmac_s hseed_s_at⟩
  let hch_st₀ := fun c_m hc_m =>
    And.intro (hi_pre.chist.1 st₀ hst₀_avail c_m hc_m) (hi_pre.chist.2.1 st₀ hst₀_avail c_m hc_m)
  have hcontra_skip_exist : ∀ {c_c : RecvChain} {pk_k seed_k : Bytes} {n : UInt32}
      {srcIdx_k skIdx_k : Nat} {res}, c_c ∈ st₀.recv →
      tr_pre.EventLoggedAt (SkippedKeyStored (st₀.sessionInfo c.party) pk_k n seed_k c_c.rIdx srcIdx_k) skIdx_k →
      consumeMessageKey c_c n = some res → False := fun {c_c pk_k seed_k n srcIdx_k skIdx_k _} hc hlog hcons => by
    have hlt := (hF_pre.1 c_c hc).2 pk_k n seed_k srcIdx_k skIdx_k hlog
    unfold consumeMessageKey at hcons; simp only [hlt, ↓reduceIte] at hcons; cases hcons
  have hstep_post : StepInvAtKg interp ks S g (ss₁ ++ pre ++ [s_step])
      (t.after ks c 0 out files) (evs₁ ++ [.run ev]) accepted := by
    have hcmd_ev : ev.cmd = .recv peer := by simp [ev, runEventOfKg, hcmd]
    rw [hcmd_ev] at hfits
    cases hs_case : s_step with
    | bobStart b a kh regA mh pqIdx spqrIdx =>
      exfalso; subst hs_case
      rcases hwrap with ⟨_, hin⟩ | ⟨_, _, p, hp, _, hact, _⟩
      · have hvis_b : vis₂ = bobVis tr_pre
            ((Step.bobStart b a kh regA mh pqIdx spqrIdx).next tr_pre) mh (bobOpkPk b kh tr_pre) ++
            exposures tr_pre ((Step.bobStart b a kh regA mh pqIdx spqrIdx).next tr_pre) := by
          rw [hvis_eq]; unfold stepView; simp only [hok_s, ↓reduceIte]; rfl
        rw [hvis_split, bobVis, List.cons_append] at hvis_b
        rw [(List.cons.inj hvis_b).1, hin] at hbm_inp
        have hppw : parsePreKeyWire (wireWhisperTag :: body) = none := by
          unfold parsePreKeyWire; simp [wirePrekeyTag, wireWhisperTag]
        have hbm2 := hbm_inp.2
        rcases hts : received tr_pre [mh.ek, mh.ct, mh.msg] ++ (bobOpkPk b kh tr_pre).toList with
          _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> rw [hts] at hbm2
        all_goals first | exact hbm2 | (obtain ⟨p0, hp0, _⟩ := hbm2.1; rw [hppw] at hp0; cases hp0)
      · exact (hpf p hp).1 hact
    | messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx =>
      subst hs_case
      have hme : me = c.party := by simpa [Step.party?, runEventOfKg] using hparty_s
      subst hme
      obtain ⟨st_s, t_s, msg_s, seed_s, rIdx_s, srcIdx_s, spqr_s', key_s, pqSalt_s, ptTerm_s,
        hst_s, ht_at, hparse_s, hver_s, hsk_s, hfind_s, hunused_s, hspqr_s, hvt_s⟩ :=
        messageDecryptSkipped_ok_inv_kg hok_s
      obtain ⟨rfl, rfl⟩ := isCurrentSnapshot_unique_of_role_kg hi_pre.roles hst₀_get hst_s hcurr₀
        (preCond_of_stepIn_kg DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability _ tr_pre hs_preCond)
      obtain ⟨_, hnext_s, hview_s⟩ := step_decryptSkipped_all_kg hst_s ht_at hparse_s hver_s hsk_s
        hunused_s hspqr_s hvt_s hfind_s
      rw [hrw_eq, hview_s wrapped, hvis_split] at hvis_eq
      obtain ⟨ht_rep, hctr_eq, hrk_gam, hspqr_gam⟩ :=
        extract_recv_parsed_kg hmatch hwrap hrf_inp (List.cons.inj hvis_eq).1 hrel₀ hTryFrom hparse_s hspqr_s hSpqr
      have hnc_t := hnot_col_at msgIdx t_s (.inr ⟨c.party, stateIdx₀, skIdx, pqIdx, spqrMsgIdx, rfl⟩) ht_at
      have hlog_s : tr_pre.EventLoggedAt (SkippedKeyStored (st₀.sessionInfo c.party) msg_s.ratchetKey
          msg_s.counter seed_s rIdx_s srcIdx_s) skIdx := (DY.Trace.EventLoggedAt_eq_1 ..).mpr hsk_s
      obtain ⟨ctx_s, hctx_s, _, _, _, hctx_s_seed⟩ :=
        whisperTrialsKeygen_mem_of_skippedKeyStored interp ks S g tr_pre hver_s hst₀_avail hfind_s hlog_s rfl
      have hsym : SymEv msg_s rIdx_s := ⟨t_s, seed_s, pqSalt_s, ctx_s, ht_rep, hparse_s, hver_s,
        hctr_eq, hrk_gam, hnc_t, hctx_s, hctx_s_seed, hvt_s.2.1, seedAtCounter_of_skippedKeyStored_kg hreach_pre hlog_s⟩
      cases hBranch with
      | skipped _ _ _ hTake hMac =>
        obtain ⟨pk_k, _, _, _, _, hlog_k, hser_pk_k, hrIdx_eq⟩ := hskip_rIdx hsym hTake hMac
        have hpk_eq := hRel_pre.1 _ _ _ _ _ _ _ _ _ _ _ (hrIdx_eq ▸ hctr_eq ▸ hlog_k) hlog_s
        have hT_eq : runTraceN ks (ss₁ ++ pre ++ [Step.messageDecryptSkipped c.party stateIdx₀ msgIdx skIdx pqIdx spqrMsgIdx]) =
            decSkippedTr tr_pre c.party stateIdx₀ skIdx rIdx_s srcIdx_s st₀ msg_s.ratchetKey seed_s
              key_s pqSalt_s ptTerm_s spqr_s' msg_s.counter := by
          rw [runTraceN, runSteps_append]; exact hnext_s
        let T := runTraceN ks (ss₁ ++ pre ++ [Step.messageDecryptSkipped c.party stateIdx₀ msgIdx skIdx pqIdx spqrMsgIdx])
        let st' : TRState := { st₀ with spqr := spqr_s' }
        let k := tr_pre.length + 4
        have hst_lt : ∀ i, i < k → (T.at? i : Option StEntry) = (tr_pre.at? i : Option StEntry) := fun i hi_lt => by
          dsimp only [T]; rw [hT_eq]; unfold decSkippedTr; dsimp only
          rw [Symbolic.Swarm.CREF.TR.RecvDec.at?_append_of_lt _ _ (by simp only [append_length]; exact hi_lt)]
          repeat rw [at?_append_non_entry _ _ rfl]
        have hrel' : StateRel interp S g st' (sessionToRecordRec s_new) :=
          hs_new_eq ▸ (Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure.stateRel_of_takeSkippedKey_tr_g1
            interp S g hrel₀ hTake hspqr_gam).2
        have hsk_new' : SkInvKg interp g T c.party st' (sessionToRecordRec s_new) := by
          obtain ⟨ci, ch, idx, _, hch, hsrk_ch, _, hmk_at, hmk_ctr, _, hr2, _⟩ :=
            Proofs.libsignal.RngG.CliPure.R3.takeSkippedKey_ok_some_inv hTake
          intro c_k hc_k k_m hk_m
          rw [hs_new_eq] at hc_k
          simp only [sessionToRecordRec, sessionToSessionRec, hr2, ratchetStateOf, List.mem_map] at hc_k
          obtain ⟨rc, hrc_mem, rfl⟩ := hc_k
          have hch_len : ci < s_old.state.receiverChains.length := (List.getElem?_eq_some_iff.mp hch).1
          have ⟨c_old, hc_old_mem, hsrk_eq, hk_old_mem, hne_pair⟩ :
              ∃ c_old ∈ (sessionToRecordRec s_old).current.receiverChains,
                c_old.senderRatchetKey = (receiverChainToChainRec rc).senderRatchetKey ∧
                k_m ∈ c_old.messageKeys ∧
                ¬ ((receiverChainToChainRec rc).senderRatchetKey = parsed.senderRatchetKey.serialize ∧
                  k_m.1 = parsed.counter) := by
            obtain ⟨j, hj_len, hj_eq⟩ := List.getElem_of_mem hrc_mem
            rw [List.length_set] at hj_len
            by_cases hji : j = ci
            · subst hji; rw [List.getElem_set_self] at hj_eq; subst hj_eq
              refine ⟨receiverChainToChainRec ch, List.mem_map_of_mem (List.mem_of_getElem? hch), rfl, ?_, ?_⟩
              · obtain ⟨mk0, hmk0, rfl⟩ := List.mem_map.mp hk_m
                exact List.mem_map.mpr ⟨mk0, List.mem_of_mem_eraseIdx hmk0, rfl⟩
              · rintro ⟨_, hk_ctr⟩
                obtain ⟨mk0, hmk0, hkm_eq⟩ := List.mem_map.mp hk_m
                have hnd_mk : (ch.messageKeys.map MessageKeyGenerator.counter).Nodup := by
                  simpa [receiverChainToChainRec, List.map_map, Function.comp_def] using
                    hnd₀.2.1 _ (List.mem_map_of_mem (List.mem_of_getElem? hch))
                obtain ⟨hidx_lt, hidx_eq⟩ := List.getElem?_eq_some_iff.mp hmk_at
                obtain ⟨j', hj'_lt, hj'_eq⟩ := List.getElem_of_mem hmk0
                rw [List.length_eraseIdx_of_lt hidx_lt] at hj'_lt
                rw [List.getElem_eraseIdx] at hj'_eq
                have hjeq := (List.Nodup.getElem_inj_iff hnd_mk
                  (i := if j' < idx then j' else j' + 1) (j := idx)
                  (hi := by rw [List.length_map]; split_ifs <;> omega)
                  (hj := by rw [List.length_map]; exact hidx_lt)).mp
                  (by simp only [List.getElem_map]; split_ifs at hj'_eq ⊢ <;>
                        (rw [hj'_eq, hidx_eq, hmk_ctr]; exact (congrArg Prod.fst hkm_eq).trans hk_ctr))
                split_ifs at hjeq <;> omega
            · rw [List.getElem_set_ne (Ne.symm hji)] at hj_eq
              refine ⟨receiverChainToChainRec rc, List.mem_map_of_mem (hj_eq ▸ List.getElem_mem hj_len), rfl, hk_m, ?_⟩
              rintro ⟨hsrk_rc, _⟩
              have hnd_srk : (s_old.state.receiverChains.map (·.senderRatchetKey.serialize)).Nodup := by
                simpa [sessionToRecordRec, sessionToSessionRec, receiverChainToChainRec,
                  Function.comp_def, List.map_map] using hnd₀.1
              exact hji ((List.Nodup.getElem_inj_iff hnd_srk (i := j) (j := ci)
                (hi := by rw [List.length_map]; exact hj_len)
                (hj := by rw [List.length_map]; exact hch_len)).mp
                (by have hci : s_old.state.receiverChains[ci] = ch := (List.getElem?_eq_some_iff.mp hch).2
                    simp only [List.getElem_map, hj_eq, hci]
                    exact hsrk_rc.trans (congrArg PublicKey.serialize hsrk_ch).symm))
          obtain ⟨pk_k', rIdx_k, srcIdx_k, skIdx_k, seed_k, hlog, hsu, hru, hgam, hsrk, hfind⟩ :=
            hsk_inv₀ c_old hc_old_mem k_m hk_old_mem
          have hne_triple : ¬ (seed_s = seed_k ∧ msg_s.counter = UInt32.ofBitVec k_m.1 ∧ rIdx_s = rIdx_k) := by
            rintro ⟨_, hctr_k, hrIdx_k⟩
            refine hne_pair ⟨?_, (congrArg UInt32.toBitVec (hctr_eq.symm.trans hctr_k)).symm⟩
            have hpk_eq' := hRel_pre.1 _ _ _ _ _ _ _ _ _ _ _ hlog_s (hrIdx_k ▸ hlog)
            rw [← hsrk_eq, hsrk, ← hpk_eq', ← hpk_eq, hser_pk_k]
          have hres := a2b_hsk'_decSkipped (stateIdx := stateIdx₀) (key := key_s) (pqSalt := pqSalt_s)
            (ptTerm := ptTerm_s) (spqr' := spqr_s') hsk_s hlog hsu hru hgam (hsrk_eq.symm.trans hsrk) hfind hne_triple
          dsimp only [T]; rw [hT_eq]
          exact ⟨pk_k', rIdx_k, srcIdx_k, skIdx_k, seed_k, hres.1, hres.2.1, hres.2.2.1,
            hres.2.2.2.1, hres.2.2.2.2.1, hres.2.2.2.2.2⟩
        refine stepInvAtKg_of_dec_step_kg (st' := st') (k := k) hctx (by rw [hs_new_eq])
          (by rw [hT_eq]; unfold decSkippedTr; dsimp only
              exact le_append_of_le (le_append_of_le (le_append_of_le (le_append_of_le (DY.Trace.append_le _ _) _) _) _) _)
          (by dsimp only [k]; rw [hT_eq, decSkippedTr_length]) (by dsimp only [k, tr_pre]; omega)
          (fun _ => by rw [hT_eq]; unfold decSkippedTr; dsimp only; repeat rw [at?_append_non_entry _ _ rfl])
          (fun _ => by rw [hT_eq]; unfold decSkippedTr; dsimp only; repeat rw [at?_append_non_entry _ _ rfl])
          hst_lt
          (by rw [hT_eq]; unfold decSkippedTr; dsimp only
              convert at?_append_length _ (⟨⟨c.party, st'⟩⟩ : StEntry) using 2
              simp only [append_length, k])
          rfl rfl (Nat.le_refl _)
          ⟨tr_pre.length + 3, seed_s, pqSalt_s, msg_s.counter, rIdx_s, stateIdx₀, by dsimp only [k]; omega, by
            rw [hT_eq, DY.Trace.EventLoggedAt_eq_1]; unfold decSkippedTr; dsimp only
            rw [at?_append_non_entry _ _ rfl]
            convert at?_append_length _
              (⟨MessageKey (st₀.sessionInfo c.party) .receiver seed_s pqSalt_s msg_s.counter rIdx_s stateIdx₀⟩ : TREntry)
              using 2
            simp only [append_length]⟩
          hrel' hsk_new'
          ((Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure.trKeyShape_with_spqr_g1 interp S g st₀ spqr_s').mpr hks₀)
          (hs_new_eq ▸ Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure.nodup_and_lt_of_takeSkippedKey_tr_g1
            (newPqrState := newPqrState) hTake hnd₀)
          (fun {q st_q pk_q seed_q n_q rIdx_q srcIdx_q skIdx_q} hq_ne hlog_q hsu_q hru_q => by
            have hsinfo_ne : st₀.sessionInfo c.party ≠ st_q.sessionInfo q :=
              fun heq => hq_ne (congrArg SessionInfo.me heq).symm
            have hsk_ne : skIdx ≠ skIdx_q := fun heq => by
              subst heq; rw [DY.Trace.EventLoggedAt_eq_1, hsk_s] at hlog_q
              have h1 := Option.some.inj hlog_q
              injection h1 with hev; injection hev with hs; exact hsinfo_ne hs
            rw [hT_eq, Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure.skippedKeyUsedB_decSkippedTr_g1,
              Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure.receiverKeyUsedB_decSkippedTr_g1]
            simp only [beq_false_of_ne hsk_ne, hsinfo_ne, false_and, decide_false, Bool.or_false]
            exact ⟨hsu_q, hru_q⟩)
          (recRecvRkOk_of_stateRel hrel' hch_st₀)
          (fun s0 pk0 n0 seed0 rIdx0 src0 i0 p0 st0 c0 hlog0 hst0 hrc0 c_m hc_m => by
            have hlog1 : tr_pre.EventLoggedAt (SkippedKeyStored s0 pk0 n0 seed0 rIdx0 src0) i0 := by
              rw [hT_eq] at hlog0; unfold decSkippedTr at hlog0; dsimp only at hlog0
              rw [eventLoggedAt_append_non_tr_a2 _ _ rfl] at hlog0
              have h1 := eventLoggedAt_append_ne_tr (fun h => by cases h)
                (eventLoggedAt_append_ne_tr (fun h => by cases h)
                  (eventLoggedAt_append_ne_tr (fun h => by cases h) hlog0))
              rwa [eventLoggedAt_append_non_tr_a2 _ _ rfl] at h1
            have hst1 : (tr_pre.at? src0 : Option StEntry) = some ⟨⟨p0, st0⟩⟩ := by
              rwa [hst_lt src0 (by have := skippedKeySrcLt_runTraceN ks (ss₁ ++ pre) _ _ _ _ _ _ _ hlog1; dsimp only [k, tr_pre] at this ⊢; omega)] at hst0
            exact hi_pre.chist.2.2.1 s0 pk0 n0 seed0 rIdx0 src0 i0 p0 st0 c0 hlog1 hst1 hrc0 c_m hc_m)
      | existing ck ck_adv ck_next r_adv hFind hNotLt hJump hAdv hNext hSet hMkGen hMac =>
        obtain ⟨c_c, hc_c_mem, _, _, hcons_c, hrIdx_eq⟩ :=
          hexist_rIdx hsym hspqr_gam hFind hNotLt hJump hAdv hNext hSet hMkGen hMac
        exact False.elim (hcontra_skip_exist hc_c_mem (hrIdx_eq ▸ hlog_s) hcons_c)
      | ratchet _ _ _ _ _ hFindNone _ _ _ _ _ _ _ _ =>
        obtain ⟨c_f, hc_f_mem, hc_f_rk⟩ := List.find?_isSome.mp hfind_s
        exact False.elim (false_of_findNone_and_recv_mem_kg hrel₀ hFindNone hc_f_mem ((beq_iff_eq.mp hc_f_rk) ▸ hrk_gam.symm))
    | messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx =>
      subst hs_case
      have hme : me = c.party := by simpa [Step.party?, runEventOfKg] using hparty_s
      subst hme
      obtain ⟨st_s, t_s, msg_s, hst_s, ht_at, hparse_s, hver_s, hdec_cases⟩ :=
        messageDecrypt_ok_inv_kg hok_s
      obtain ⟨rfl, rfl⟩ := isCurrentSnapshot_unique_of_role_kg hi_pre.roles hst₀_get hst_s hcurr₀
        (preCond_of_stepIn_kg DY.Libsignal.TripleRatchet.messageDecrypt.reachability _ tr_pre hs_preCond)
      have hnc_t := hnot_col_at msgIdx t_s (.inl ⟨c.party, stateIdx₀, pqIdx, spqrMsgIdx, rfl⟩) ht_at
      rcases hdec_cases with
        ⟨c_s, seed_s, c', spqr_s', key_s, pqSalt_s, ptTerm_s, hfind_s, hcons_s, hspqr_s, hvt_s⟩ |
        ⟨seed_s, c', spqr_s', key_s, pqSalt_s, ptTerm_s, hfind_s, hlow_s, hcons_s, hspqr_s, hvt_s⟩
      · obtain ⟨_, hnext_s, hview_s⟩ := step_decrypt_noRatchet_all_kg hst_s ht_at hparse_s hver_s
          hfind_s hcons_s hspqr_s hvt_s
        rw [hrw_eq, hview_s wrapped, hvis_split] at hvis_eq
        obtain ⟨ht_rep, hctr_eq, hrk_gam, hspqr_gam⟩ :=
          extract_recv_parsed_kg hmatch hwrap hrf_inp (List.cons.inj hvis_eq).1 hrel₀ hTryFrom hparse_s hspqr_s hSpqr
        have hc_s_mem : c_s ∈ st₀.recv := List.mem_of_find?_eq_some hfind_s
        have hrecvSeed_s : recvSeed st₀ msg_s = some seed_s := by
          unfold recvSeed; simp only [hver_s, ↓reduceIte]; unfold recvChainFor; rw [hfind_s]
          exact congrArg (Option.map Prod.fst) hcons_s
        obtain ⟨ctx_s, hctx_s, _, _, _, hctx_s_seed⟩ :=
          whisperTrialsKeygen_mem_of_recvSeed interp ks S g tr_pre hst₀_avail hrecvSeed_s
        have hsym : SymEv msg_s c_s.rIdx := ⟨t_s, seed_s, pqSalt_s, ctx_s, ht_rep, hparse_s, hver_s,
          hctr_eq, hrk_gam, hnc_t, hctx_s, hctx_s_seed, hvt_s.2.1,
          seedAtCounter_of_recvChain_kg hreach_pre hst_s hc_s_mem hcons_s⟩
        cases hBranch with
        | existing ck ck_adv ck_next r_adv hFind hNotLt hJump hAdv hNext hSet _ _ =>
          let tr_key := tr_pre.append (⟨key_s⟩ : DY.Network.ExecEntryT)
          have hT_eq : runTraceN ks (ss₁ ++ pre ++ [Step.messageDecrypt c.party stateIdx₀ msgIdx pqIdx spqrMsgIdx]) =
              decTailTr tr_key c.party stateIdx₀ st₀ c_s c' msg_s.ratchetKey seed_s
                pqSalt_s ptTerm_s spqr_s' msg_s.counter := by
            rw [runTraceN, runSteps_append]; exact hnext_s
          let T := runTraceN ks (ss₁ ++ pre ++ [Step.messageDecrypt c.party stateIdx₀ msgIdx pqIdx spqrMsgIdx])
          let st' : TRState := { st₀ with recv := setRecvChain st₀.recv c', spqr := spqr_s' }
          obtain ⟨ci, ch, c_c, mks', seed_c, c_c', hch, hc_c_get, _, hsrk_c, htheir_c, _, _,
              hcons_c, _, _, _, _, hR2Eq, hrel_ex, hMksSub⟩ :=
            stateRel_and_consumeMessageKey_of_existing_tr interp S g hrel₀ hnodup_st₀
              (rk_and_recvCk_len_of_stateRel_kg hrel₀).2 hspqr_gam hFind hNotLt hJump hAdv hNext hSet
          have hc_s_rk : c_s.ratchetKey = msg_s.ratchetKey :=
            beq_iff_eq.mp (List.find?_some (p := fun (c : RecvChain) => c.ratchetKey == msg_s.ratchetKey) hfind_s)
          have hc_c_mem : c_c ∈ st₀.recv := List.mem_of_getElem? hc_c_get
          have hc_eq : c_c = c_s := a2b_recvChain_eq_of_gamma hrel₀ hnd₀.1 hc_c_mem hc_s_mem (by
            have h1 : parsed.senderRatchetKey.bytes.toList = gamma interp S g c_c.ratchetKey := by
              rw [htheir_c]; exact Proofs.libsignal.RngG.CliPure.DecCrypto.vec32_toList_of_length_eq_32 _
                (hch_st₀ c_c hc_c_mem).1
            rw [← h1, hrk_gam, hc_s_rk])
          subst c_c; cases Option.some.inj ((hctr_eq ▸ hcons_c).symm.trans hcons_s)
          have hrel' : StateRel interp S g st' (sessionToRecordRec s_new) := by
            convert hrel_ex using 1; rw [hs_new_eq, hR2Eq]; rfl
          have hsk_new' : SkInvKg interp g T c.party st' (sessionToRecordRec s_new) := by
            intro c_k hc_k k_m hk_m
            have hIdxLe : c_s.index ≤ msg_s.counter := by
              unfold consumeMessageKey at hcons_s
              split_ifs at hcons_s with hlt; rw [UInt32.le_iff_toNat_le]; rw [UInt32.lt_iff_toNat_lt] at hlt; omega
            have hSub : (∃ c_old ∈ (sessionToRecordRec s_old).current.receiverChains,
                c_old.senderRatchetKey = c_k.senderRatchetKey ∧ k_m ∈ c_old.messageKeys) ∨
                (c_k.senderRatchetKey = serializedKey (gamma interp S g msg_s.ratchetKey) ∧
                  ∃ j < msg_s.counter.toNat - c_s.index.toNat, UInt32.ofBitVec k_m.1 = c_s.index + UInt32.ofNat j ∧
                    UInt32.ofBitVec k_m.1 ≠ msg_s.counter ∧
                    k_m.2 = gamma interp S g (kdfCk (chainKeyAt c_s.chainKey j)).2) := by
              rw [hs_new_eq] at hc_k
              simp only [sessionToRecordRec, sessionToSessionRec, hR2Eq, ratchetStateOf, List.mem_map] at hc_k
              obtain ⟨rc, hrc_mem, rfl⟩ := hc_k
              rcases LibsignalBinary.UntrustedSpecs.Wire.ConsumeMessageKey.mem_set_or s_old.state.receiverChains ci
                  { ch with chainKey := some ck_next, messageKeys := mks' } rc hrc_mem with rfl | hrc_old
              · obtain ⟨mk0, hmk0, rfl⟩ := List.mem_map.mp hk_m
                rcases hMksSub mk0 hmk0 with hold_mk | ⟨j, hjLt, _, hjU32, hjNe, hjSeed, _⟩
                · exact Or.inl ⟨receiverChainToChainRec ch, List.mem_map_of_mem (List.mem_of_getElem? hch), rfl,
                    List.mem_map_of_mem (f := fun m : MessageKeyGenerator => (m.counter, m.seed)) hold_mk⟩
                · exact Or.inr ⟨by show ch.senderRatchetKey.serialize = _; rw [hsrk_c, PublicKey.serialize, hrk_gam]; rfl,
                    j, hctr_eq ▸ hjLt, hjU32, hctr_eq ▸ hjNe, hjSeed⟩
              · exact Or.inl ⟨receiverChainToChainRec rc, List.mem_map_of_mem hrc_old, rfl, hk_m⟩
            dsimp only [T]; rw [hT_eq, decTailTr_eq_kg]
            rcases hSub with ⟨c_old, hc_old, hsrkEq, hk_old⟩ | ⟨hlinkNew, j, hjLt, hjU32, hjNe, hjSeed⟩
            · obtain ⟨pk_k, rIdx_k, srcIdx_k, skIdx_k, seed_k, hlog, hsu, hru, hgam, hlink, hfind_k⟩ :=
                hsk_inv₀ c_old hc_old k_m hk_old
              exact skInv_decTailTr_old_kg (st1 := st₀)
                ((eventLoggedAt_append_non_tr_a2 tr_pre (⟨key_s⟩ : DY.Network.ExecEntryT) rfl ..).mpr hlog)
                (skippedKeyUsedB_append_non_tr_a2 _ _ rfl _) (receiverKeyUsedB_append_non_tr_a2 _ _ rfl ..)
                hsu hru hgam (hsrkEq.symm.trans hlink)
                (Symbolic.Swarm.CREF.CliPure.TR.not_consumed_of_skippedKeyStored_tr (seed := seed_s) hF_pre hc_s_mem hIdxLe hlog)
                (by rw [findRecvChain_setRecvChain_isSome]; exact hfind_k)
            · have hge_idx : c_s.index ≤ UInt32.ofBitVec k_m.1 := by
                have := msg_s.counter.toNat_lt; have := c_s.index.toNat_lt; have := UInt32.le_iff_toNat_le.mp hIdxLe
                rw [hjU32, UInt32.le_iff_toNat_le, UInt32.toNat_add, UInt32.toNat_ofNat',
                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
              exact skInv_decTailTr_new_kg (st1 := st₀) hreach_pre (by simp [tr_key, append_length])
                (skippedKeyUsedB_append_non_tr_a2 _ _ rfl _)
                (by rw [receiverKeyUsedB_append_non_tr_a2 tr_pre (⟨key_s⟩ : DY.Network.ExecEntryT) rfl]
                    exact Symbolic.Swarm.CREF.CliPure.TR.receiverKeyUsedB_false_of_ge_tr
                      (hF_pre : Symbolic.Swarm.CREF.TR.TRRecvCountersFresh tr_pre c.party st₀) hc_s_mem _ hge_idx)
                hjLt hjU32 hjNe hjSeed hlinkNew
                (by rw [findRecvChain_setRecvChain_isSome]; exact List.find?_isSome.mpr ⟨c_s, hc_s_mem, beq_iff_eq.mpr hc_s_rk⟩)
          exact stepInvAtKg_decTailTr_kg hctx (by rw [hs_new_eq]) hT_eq rfl rfl (Nat.le_refl _)
            (DY.Trace.append_le _ _) (fun i => at?_append_non_entry _ _ rfl i)
            (fun i => at?_append_non_entry _ _ rfl i) (fun i => at?_append_non_entry _ _ rfl i)
            (fun idx => skippedKeyUsedB_append_non_tr_a2 _ _ rfl idx)
            (fun s0 sd n0 r0 => receiverKeyUsedB_append_non_tr_a2 _ _ rfl s0 sd n0 r0)
            (fun _ _ _ _ _ _ _ h => by rwa [eventLoggedAt_append_non_tr_a2 _ _ rfl] at h)
            (fun _ hrc0 => by rw [Symbolic.Swarm.CREF.CliPure.TR.recvChainFor_eq_some_false_of_findRecvChain_some hfind_s] at hrc0; cases hrc0)
            hrel' hsk_new' (trKeyShape_setRecvChain_spqr hks₀ c' spqr_s')
            (nodup_and_lt_of_existing_tr hFind hNotLt hAdv hNext hSet (by rw [hs_new_eq]) hnd₀)
            (recRecvRkOk_of_stateRel hrel' fun c_r hc_r => by
              rcases Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.mem_setRecvChain_tr hc_r with hc_eq | hold
              · rw [hc_eq, Symbolic.Swarm.CREF.CliPure.TR.RecRecvRkOkStart.consumeMessageKey_ratchetKey c_s c' msg_s.counter seed_s hcons_s]
                exact hch_st₀ c_s hc_s_mem
              · exact hch_st₀ c_r hold)
        | skipped _ _ _ hTake hMac =>
          obtain ⟨_, _, _, _, _, hlog_k, _, hrIdx_eq⟩ := hskip_rIdx hsym hTake hMac
          exact False.elim (hcontra_skip_exist hc_s_mem (hrIdx_eq ▸ hctr_eq ▸ hlog_k) hcons_s)
        | ratchet _ _ _ _ _ hFindNone _ _ _ _ _ _ _ _ =>
          exact False.elim (false_of_findNone_and_recv_mem_kg hrel₀ hFindNone hc_s_mem
            ((beq_iff_eq.mp (List.find?_some (p := fun (c : RecvChain) => c.ratchetKey == msg_s.ratchetKey) hfind_s)) ▸ hrk_gam.symm))
      · obtain ⟨_, hnext_s, hview_s⟩ := step_decrypt_ratchet_all_kg hst_s ht_at hparse_s hver_s
          hfind_s hlow_s hcons_s hspqr_s hvt_s
        rw [hrw_eq, hview_s wrapped, hvis_split] at hvis_eq
        have htail_vis := (List.cons.inj hvis_eq).2
        have hdrs_eq : drs = [rngEntry (randTerm tr_pre.length 32)] := by
          unfold OutputsMatchKeygen at hom; simp only [runEventOfKg, hcmd] at hom
          obtain ⟨_, hv_acc, _⟩ := hom; rw [hv_acc] at htail_vis
          rcases drs with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp at htail_vis
          exact congrArg List.singleton htail_vis.1
        have hrng_eq : g.σ tr_pre.length 32 = c.coins :=
          (drawsMatch_singleton_randTerm_eq_kg (by decide) hE.2.2.1
            (by rw [hvis_split, hdrs_eq]
                exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ List.mem_cons_self)))
            (hdrs_eq ▸ hdm)).1.trans (List.take_of_length_le (Nat.le_of_eq hcoins))
        obtain ⟨ht_rep, hctr_eq, hrk_gam, hspqr_gam⟩ :=
          extract_recv_parsed_kg hmatch hwrap hrf_inp (List.cons.inj hvis_eq).1 hrel₀ hTryFrom hparse_s hspqr_s hSpqr
        have hrecvSeed_s : recvSeed st₀ msg_s = some seed_s := by
          unfold recvSeed; simp only [hver_s, ↓reduceIte]; unfold recvChainFor; rw [hfind_s]
          simp only [hlow_s, Bool.false_eq_true, ↓reduceIte]; exact congrArg (Option.map Prod.fst) hcons_s
        obtain ⟨ctx_s, hctx_s, _, _, _, hctx_s_seed⟩ :=
          whisperTrialsKeygen_mem_of_recvSeed interp ks S g tr_pre hst₀_avail hrecvSeed_s
        have hseed_s_at : SeedAtCounterOfSessionKg tr_pre (st₀.sessionInfo c.party)
            msg_s.counter (st₀.rIdx + 2) seed_s := by
          obtain ⟨hpos, _, _, ⟨d, ikm, dh₁, hsess, hrk, _, _⟩, _⟩ :=
            (compScheduleInv_reachable hreach_pre).stateOK c.party st₀ stateIdx₀
              (at?_eq_some_of_getLocalState_some hst_s)
          have hroot : Symbolic.Swarm.COMPOSED.CompRatchet.CompChainRootFrom1 dh₁ ikm (st₀.rIdx + 2 - 1)
              (DY.Libsignal.TripleRatchet.createChain st₀.rk msg_s.ratchetKey st₀.dhs).2 := by
            rw [show st₀.rIdx + 2 - 1 = (st₀.rIdx - 1) + 2 by omega]
            exact ⟨st₀.rk, msg_s.ratchetKey, st₀.dhs, by rwa [show st₀.rIdx - 1 + 1 = st₀.rIdx by omega], rfl⟩
          have hsd := ((Symbolic.Swarm.CREF.TR.consumeMessageKey_eq_some_iff_rfb1 _ msg_s.counter seed_s c').mp hcons_s).2.2.2.1
          exact ⟨by omega, d, ikm, dh₁, _, hsess, hroot, by simpa [trDhRatchetState] using hsd⟩
        have hsym : SymEv msg_s (st₀.rIdx + 2) := ⟨t_s, seed_s, pqSalt_s, ctx_s, ht_rep, hparse_s, hver_s,
          hctr_eq, hrk_gam, hnc_t, hctx_s, hctx_s_seed, hvt_s.2.1, hseed_s_at⟩
        cases hBranch with
        | ratchet ck_r ck_adv ck_next r1 r_adv hFindNone hDh hNotLt hJump hAdv hNext hSet _ _ =>
          obtain ⟨_, _, _, _, _, _, _, hr1_eq⟩ := Proofs.libsignal.RngG.R3.dhRatchetStep_ok_inv hDh
          have hmfj : r1.maxForwardJumps = maxForwardJumps := by rw [hr1_eq]; rfl
          let st1 := (trDhRatchetState st₀ msg_s.ratchetKey tr_pre.length).1
          let c_r := (trDhRatchetState st₀ msg_s.ratchetKey tr_pre.length).2
          let tr_rpre := decRatchetPreTr tr_pre c.party st1 msg_s.ratchetKey key_s
          have hT_eq : runTraceN ks (ss₁ ++ pre ++ [Step.messageDecrypt c.party stateIdx₀ msgIdx pqIdx spqrMsgIdx]) =
              decTailTr tr_rpre c.party stateIdx₀ st1 c_r c' msg_s.ratchetKey seed_s
                pqSalt_s ptTerm_s spqr_s' msg_s.counter := by
            rw [runTraceN, runSteps_append]; exact hnext_s
          let T := runTraceN ks (ss₁ ++ pre ++ [Step.messageDecrypt c.party stateIdx₀ msgIdx pqIdx spqrMsgIdx])
          let st' : TRState := { st1 with recv := setRecvChain st1.recv c', spqr := spqr_s' }
          obtain ⟨hrk_len₀, hck_len₀⟩ := rk_and_recvCk_len_of_stateRel_kg hrel₀
          have hDh' : exec (CryptoGames.LibsignalSession.RatchetState.dhRatchetStep (cryptoOf' interp)
              parsed.senderRatchetKey (pinCoins (some c.coins))) (ratchetStateOf s_old.state) = (.ok ck_r, r1) := by
            rw [pinCoins_some_eq_bytesToKey32_kg hcoins]; exact hDh
          obtain ⟨_, mks', seed_c, c_c', hcons_c, _, _, _, _, _, _, hR2Eq, hrel_dh, hR2Mem, hMksSub⟩ :=
            stateRel_and_consumeMessageKey_of_dhRatchetStep_tr interp S g hEq
              (E := fun _ b => b) (D := fun _ b => b) hrel₀ hrk_len₀ hks₀.1 hck_len₀
              (Proofs.libsignal.RngG.CliPure.R3.publicKey_eq_vec32_of_toList_eq hrk_gam).1
              (hrk_gam ▸ parsed.senderRatchetKey.bytes.2)
              hrng_eq hcoins hspqr_gam hFindNone hDh' hNotLt (hmfj ▸ hJump) hAdv hNext hSet
          cases Option.some.inj ((hctr_eq ▸ hcons_c).symm.trans hcons_s)
          have hrel' : StateRel interp S g st' (sessionToRecordRec s_new) := hs_new_eq ▸ hrel_dh
          have hlen_pre := decRatchetPreTr_length tr_pre c.party st1 msg_s.ratchetKey key_s
          obtain ⟨hle_rpre, hnpq_rpre, hncomp_rpre, hst_rpre, hfr1, hfr2, hat_rpre⟩ :=
            decRatchetPreTr_frame_kg tr_pre c.party st1 msg_s.ratchetKey key_s
          have hR1Rc : r1.receiverChains = CryptoGames.LibsignalSession.RatchetState.evictReceiverChains
              (s_old.state.receiverChains ++ [⟨parsed.senderRatchetKey, some ck_r, []⟩]) := by
            rw [hr1_eq]; rfl
          have hsk_new' : SkInvKg interp g T c.party st' (sessionToRecordRec s_new) := by
            intro c_k hc_k k_m hk_m
            have hgt_rIdx : st₀.rIdx < c_r.rIdx := by change st₀.rIdx < st₀.rIdx + 2; omega
            dsimp only [T]; rw [hT_eq, decTailTr_eq_kg]; rw [hs_new_eq] at hc_k
            simp only [sessionToRecordRec, sessionToSessionRec, hR2Eq, List.mem_map] at hc_k
            obtain ⟨rc', hrc', rfl⟩ := hc_k
            obtain ⟨mk, hmk, rfl⟩ := List.mem_map.mp hk_m
            rcases LibsignalBinary.UntrustedSpecs.Wire.ConsumeMessageKey.mem_set_or r1.receiverChains
                (r1.receiverChains.length - 1) ⟨parsed.senderRatchetKey, some ck_next, mks'⟩ rc' hrc' with rfl | hrc_r1
            · obtain ⟨j, hjLt, _, hjU32, hjNe, hjSeed, _⟩ := hMksSub mk hmk
              exact skInv_decTailTr_new_kg (st1 := st1) (k_m := (mk.counter, mk.seed)) hreach_pre
                (by rw [hlen_pre]; omega) (hfr1 _)
                (by rw [show st1.sessionInfo c.party = st₀.sessionInfo c.party from rfl, hfr2]
                    exact receiverKeyUsedB_false_of_gt_rIdx_tr
                      (hF_pre : Symbolic.Swarm.CREF.TR.TRRecvCountersFresh tr_pre c.party st₀) hgt_rIdx _ _)
                (hctr_eq ▸ hjLt) hjU32 (hctr_eq ▸ hjNe) hjSeed
                (by show parsed.senderRatchetKey.serialize = _; rw [PublicKey.serialize, hrk_gam]; rfl)
                (a2b_findRecvChain_trDhRatchetState_self_isSome st₀ msg_s.ratchetKey tr_pre.length c' spqr_s')
            · rw [hR1Rc] at hrc_r1
              have hne_new : rc' ≠ ⟨parsed.senderRatchetKey, some ck_r, []⟩ := fun h => by subst h; cases hmk
              rcases List.mem_append.mp (List.mem_of_mem_drop hrc_r1) with hrc_old | hrc_s
              · obtain ⟨pk_k, rIdx_k, srcIdx_k, skIdx_k, seed_k, hlog, hsu, hru, hgam, hlink, hfind_old⟩ :=
                  hsk_inv₀ _ (List.mem_map_of_mem hrc_old) _ (List.mem_map.mpr ⟨mk, hmk, rfl⟩)
                exact skInv_decTailTr_old_kg (st1 := st1) (k_m := (mk.counter, mk.seed))
                  (by rw [DY.Trace.EventLoggedAt_eq_1,
                        hat_rpre _ (lt_length_of_at?_some ((DY.Trace.EventLoggedAt_eq_1 ..).mp hlog))]
                      exact (DY.Trace.EventLoggedAt_eq_1 ..).mp hlog)
                  (hfr1 _) (hfr2 ..) hsu hru hgam hlink
                  (not_consumed_of_skippedKeyStored_gt_rIdx_tr (n := msg_s.counter) (seed := seed_s) hF_pre hgt_rIdx hlog)
                  (a2b_findRecvChain_trDhRatchetState_old_isSome (spqr' := spqr_s') hrel₀ hnd₀.1 hrc_r1 hne_new hlink hfind_old)
              · exact absurd (List.mem_singleton.mp hrc_s) hne_new
          have hok' : RecRecvRkOk (sessionToRecordRec s_new) := by
            refine Symbolic.Swarm.CREF.CliPure.TR.CHistStep.recRecvRkOk_of_subset_or_dhRatchetStep interp hEq
              (E := fun _ b => b) (D := fun _ b => b) (recRecvRkOk_of_stateRel hrel₀ hch_st₀) hDh' fun k_s hk_s => ?_
            rw [hs_new_eq] at hk_s
            simp only [sessionToRecordRec, sessionToSessionRec, List.mem_map] at hk_s
            obtain ⟨_, ⟨rc', hrc', rfl⟩, rfl⟩ := hk_s
            exact (hR2Mem rc' hrc').imp (fun hold => by
              simp only [sessionToRecordRec, sessionToSessionRec, List.mem_map]; exact ⟨_, ⟨rc', hold, rfl⟩, rfl⟩)
              (fun h => by subst h; rfl)
          exact stepInvAtKg_decTailTr_kg hctx (by rw [hs_new_eq]) hT_eq rfl rfl (Nat.zero_le _)
            hle_rpre hnpq_rpre hncomp_rpre hst_rpre hfr1 hfr2
            (fun _ _ _ _ _ _ _ h => Symbolic.Swarm.CREF.TR.eventLoggedAt_decRatchetPreTr_skippedKeyStored_rfb1 h)
            (fun _ _ c_m hc_m hγ_eq => false_of_findNone_and_recv_mem_kg hrel₀ hFindNone hc_m (hγ_eq.trans hrk_gam.symm))
            hrel' hsk_new' (trKeyShape_trDhRatchetState_recv_spqr interp S g hks₀ (hrng_eq ▸ hcoins))
            (nodup_and_lt_of_dhRatchetStep_tr hFindNone hDh' hNotLt hAdv hNext hSet (by rw [hs_new_eq]) hnd₀) hok'
        | skipped _ _ _ hTake hMac =>
          obtain ⟨pk_k, rIdx_k, srcIdx_k, skIdx_k, seed_k, hlog_k, _, hrIdx_eq⟩ := hskip_rIdx hsym hTake hMac
          have := hF_pre.2.2.1 pk_k (UInt32.ofBitVec parsed.counter) seed_k rIdx_k srcIdx_k skIdx_k hlog_k; omega
        | existing ck ck_adv ck_next r_adv hFind hNotLt hJump hAdv hNext hSet hMkGen hMac =>
          obtain ⟨c_c, hc_c_mem, _, _, _, hrIdx_eq⟩ :=
            hexist_rIdx hsym hspqr_gam hFind hNotLt hJump hAdv hNext hSet hMkGen hMac
          have := hF_pre.2.2.2.1 c_c hc_c_mem; omega
    | _ => exact False.elim (by rw [hs_case] at hfits; exact hfits)
  exact stepInvAtKg_of_appendsOnlyEnv (by
    have h1 : runTraceN ks (ss₁ ++ pre ++ s_step :: tail) =
        runSteps tail (runTraceN ks (ss₁ ++ pre ++ [s_step])) := by
      rw [runTraceN, show ss₁ ++ pre ++ s_step :: tail = (ss₁ ++ pre ++ [s_step]) ++ tail by
        simp [List.append_assoc], runSteps_append]; rfl
    rw [h1]; exact appendsOnlyEnv_of_all_invisible tail _ htail) rfl hstep_post

end Symbolic.Proofs.Keygen.SlotRecvW
