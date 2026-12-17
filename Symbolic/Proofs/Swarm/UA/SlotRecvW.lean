/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.UA.Core.VariantDefs
public import Symbolic.Proofs.Swarm.UA.Defs
import DY.Actions.Network
import DY.Actions.ProtocolEvent
import DY.Trace.Basic
import DY.Trace.Manipulation
import DY.Trace.Monad
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.Monad
import LibsignalBinary.Specifications.SignalSession.Run
import LibsignalBinary.UntrustedSpecs.Cli.AddressParams
import Symbolic.Proofs.Refinement.Composed.Cli.LeakRecordsCompat
import Symbolic.Proofs.Refinement.Composed.Cli.Model
import Symbolic.Proofs.Refinement.Composed.Cli.ParD3RpkSlot
import Symbolic.Proofs.Refinement.Composed.Cli.SDet.CodecInj
import Symbolic.Proofs.RngG.R3Canon
import Symbolic.Proofs.SpecLemmas.Refinement.Composed.ModelTraces
import Symbolic.Proofs.Swarm.COMPOSED.CompPresTRExp
import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
import Symbolic.Proofs.Swarm.CREF.Cli.DirStepAux
import Symbolic.Proofs.Swarm.CREF.Cli.DirStepBridge
import Symbolic.Proofs.Swarm.CREF.Cli.ModelRel
import Symbolic.Proofs.Swarm.CREF.Cli.RecordBridge
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SessionPrimsPure -- shake: keep
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.RecvPrekeyPromReject
import Symbolic.Proofs.Swarm.CREF.Cli.TopSlotsSend
import Symbolic.Proofs.Swarm.CREF.Cli.World.TurnPure
import Symbolic.Proofs.Swarm.CREF.ModelSplit
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.RecvWire.AcceptNewRecTieSeedShapePure
import Symbolic.Proofs.Swarm.CREF.RecvWire.By2Pure
import Symbolic.Proofs.Swarm.CREF.RecvWire.By2SupplyA
import Symbolic.Proofs.Swarm.CREF.RecvWire.RcvByPure
import Symbolic.Proofs.Swarm.CREF.RecvWire.SkippedProvBPure
import Symbolic.Proofs.Swarm.CREF.RecvWire.SlotG2Pure
import Symbolic.Proofs.Swarm.CREF.RecvWire.SpinePeelPure
import Symbolic.Proofs.Swarm.CREF.RoleSnapshots
import Symbolic.Proofs.Swarm.CREF.CBadReadableBridge
import Symbolic.Proofs.Swarm.CREF.TR.PureCanon
import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepSkippedG1LeavesPure
import Symbolic.Proofs.Swarm.CREF.TR.RecvDec
import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepSkippedProvTRHelpers
import Symbolic.Proofs.Swarm.CREF.TR.RecvRep
import Symbolic.Proofs.Swarm.CREF.TR.SendRetCoinsCliPureA
import Symbolic.Proofs.Swarm.CREF.Xpl.InvCommon
import Symbolic.Proofs.Swarm.Coinsplit.Lift.Defs
import Symbolic.Proofs.Swarm.Coinsplit.Lift.SlotCommonBase
import Symbolic.Proofs.Swarm.Coinsplit.Probe.P3SuffixExcuses
import Symbolic.Proofs.Swarm.SharedHelpers
import Symbolic.Proofs.Swarm.SharedTactics
import Symbolic.Proofs.Swarm.TRREF.GrowthRecvPure.BranchesBPure
import Symbolic.Proofs.Swarm.TRREF.SpqrSemOf
import Symbolic.Proofs.Swarm.UA.BI.Step
import Symbolic.Proofs.Swarm.UA.Base
import Symbolic.Proofs.Swarm.UA.PendingPreKey
import Symbolic.Proofs.Swarm.UA.SlotInitTransfer
import Symbolic.Proofs.Swarm.UA.SlotRpkPromAux
import Symbolic.Proofs.Swarm.UA.XlateSteps

/-!
# Whisper Receive Slot Refinement

Proves `slot_recvw_ua_ofM` (parameterized by `UAMode`) and its classical instantiation
`slot_recvw_ua_of : XlateInvSpec -> XlateExcWSpec -> UASlotRecvWSpec`, advancing
`PqTurnSim1A` and `UAInvM`/`UAInv` across whisper-tagged `recv` CLI calls.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Swarm.UA.SlotRecvW

cref_hide_foreign_instances
cref_open

open CryptoProofLib.Refinement (ExternInterpretation)
open _root_.DY.Libsignal.Rust (RecordRec)
open _root_.DY.Libsignal.TripleRatchet (TRState TREvent isCurrentSnapshot)
open _root_.DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open _root_.DY.Libsignal.Composed.Refinement.Cli
open _root_.DY.Libsignal.Composed.Refinement.Cli.ParD3
open _root_.DY.Libsignal.Refinement (ExternCryptoLawsHold)
open CryptoGames (Party)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (Crypto GhostState IdentityKey SessionState SignalMessage Spqr
  maxReceiverChains)
open CryptoGames.LibsignalSessionApi (Api Session liftProtocol storeCall)
open CryptoVerification.E2E (PEParams RecordExtras encodeRecordUnderExtras pqxdhSessionParams
  pqxdhSpqrSession wireWhisper)
open CryptoVerification.E2E.Bin (Role evalOpen storedSession inMemAnswers)
open CryptoVerification.E2E.Pqxdh.WireEntries.SymP3 (RecvWireGhost)
open CryptoVerification.E2E.Record (encodeRecord)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.SignalSession (Address Cmd PqParty PqxdhPartyInSpecDomain encodeDir filesOf
  partyAddress pqRecvInputs pqRecvWhisperModel)
open LibsignalBinary.UntrustedSpecs.Cli (pqxdhSessionParamsFor pqRecvWhisperModelFor
  pqxdhSessionDecryptModelFor)
open Proofs.libsignal.Hooks2 (cryptoOf')
open Proofs.libsignal.SR (AesW interpW messageDecryptSignalW)
open Symbolic.Swarm.COMPOSED.CompTrace (TRStEntry at?_le_some at?_append_here)
open Symbolic.Swarm.CREF (CHistBy COpkRelC CleanBy DecryptBy InvisibleNoEffect
  MovesFrom PureCRecRel PureCRel RoleSnapshots SemReady SpqrOooBounded XplBlock
  bks_getEventAt_of_le bks_lt_length_of_at? bks_stored_of_getLocalState
  compSemOf compSemOf_ready isCurrentSnapshot_false_of_later pureTrSlots roleSnapshots_decrypt
  roleSnapshots_decryptSkipped roleSnapshots_of_movesFrom_invisibleNoEffect
  trRecvFreshAll_of_matchedPrefix xpl_bobStart_not_whisper)
open Symbolic.Swarm.CREF.Cli (ModelHookBridge PqBobInv PqPartyInv caller_pqPartyInv_of_allowed
  encodeRecordX_clearPending_eq_storedSession encodeRecordX_eq_encodeRecord_pqSession
  exited_eq_pqObserve_iff externContractsHoldCli_interpOfParams inputsEquiv_pqRecvInputs
  interpOfParams keyToBytes32_bytesToKey32 modelHookBridge_interpOfParams
  opkUsed_eq_of_pqBobInv_oneTime_eq peerOf_eq_addrE_other pqDirInv_after_accept_same
  pqDirInv_after_reject pqPartyInv_of_pqRecvWhisperModel pqSession pqSession_aliceBaseKey
  pqSession_pendingKyberPreKey pqSession_pendingPreKey pureBinCanonSession_of_deserializeScopeP_Q_any
  reachPqInvPure_of_wfPqFor recordScopeP_of_encodeRecordX_length records_of_pqPartyInv
  scrub_filesOf_pqInputs_accept scrub_filesOf_pqInputs_reject
  tryDecryptFromRecord_eq_tryDecryptFromRecordW_of_bridge wfPq_of_pqPartyInv)
open Symbolic.Swarm.CREF.CliPure (leakRecords_party_eq_of_cliNextCall pureCRecRelH_single)
open Symbolic.Swarm.CREF.CliPure.PureXplQuiet (quiet_cHist quiet_pureCRecRel quiet_trNsBound)
open Symbolic.Swarm.CREF.CliPure.TR.PureRecvEval (pureDrawsCoins pureSerializeRole
  tryDecryptFromRecordW_coins_irrel_of_pureDrawsCoins_false pureEvalRecvWireWithCoinsW
  trRecordCanon_of_pureWireRecCanon_pqInj)
open Symbolic.Swarm.CREF.CliPure.TR.RecvDecStepAt (RecvAtFacts NoRatchetPkDispatchAtSt)
open Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure
  (recordBytes_sessionToRecordRecPending_of_canonical_Q)
open Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure (PureRcvAcceptCall
  SkippedPkDispatchAtKPure TRRecordCanonPend a2b_hrkAlias a2b_modelRun_pre
  a2b_quietPost a2b_quietPre ooo_of_trRecordCanonPend rcvAccBlk rcvHist_quietPost rcvHist_quietPre
  rcvHist_snoc_of_parts rcvHist_store_of_inv rcv_abs_of_matchedPrefix rcv_abs_of_xplBlock
  rcv_accBlk_has_accept rcv_accept_pureCRel_of_parts rcv_bkaOK_of_pureAccept
  rcv_canonPend_of_pureCRel rcv_cleanBy_reject rcv_currentRead_of_clean_pure rcv_hPkDNR_of_reselect
  rcv_hcross_pure rcv_hfresh_of_cleanBy rcv_honestSkelUniq_of_matchedPrefix rcv_hshapeEq_pure
  rcv_not_recvCollision_of_clean rcv_oooOK_of_pureAccept
  rcv_recRecvRkOk_of_pureAccept rcv_recordBytes_ne_nil₂ rcv_skippedInstallByteFresh_step₂
  rcv_skippedNotJunkSeedProvAt_of_notLowAll rcv_state_ne_nil_of_pureAccept
  recvWireStepWitness_of_acceptCallBy₂K
  skippedFreshAliasExclB_of_reach skipped_pk_dispatch_atK' slot_reselect_pure)
open Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure (evalRecvWireWithCoinsW_branch_cases
  purePinCoins recvWireMissFact)
open Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure (a2b_recvAtFacts_of_quietPre
  a2b_runFacts_of_cHistBy a2b_skStepSeedEq_of_shapeRes a2b_tie_decrypt a2b_tie_decryptSkipped
  pureTrSlotsPend trRecordStateInv_pend_of_aliceInitPending)
open Symbolic.Swarm.CREF.TR (PureTRRecordStateInv TRNsBound sentBodies normPending normPendingS)
open Symbolic.Swarm.CREF.TR.G1 (G1cAttackerBuiltSeedExcl' InstallWitnessTR)
open Symbolic.Swarm.CREF.TR.Pure (PureRecordRepr slots_SessionScopeP slots_RecordCanonical_Q
  slots_NonEmptyV1Q slots_DeserializeScopeP_Q slots_RecordInScopeP WireRecCanon TRRecordCanon)
open Symbolic.Swarm.TRREF.GrowthRecordPure (pureSpqr drCaps_of_pureBinCanonSession
  pq_length_le_encodeRecord_pure encodeRecord_storedSession_decryptW_lt_pure
  spqrOooBounded_storedSession_decryptW_pure)
open Symbolic.Swarm.TRREF.SpqrSemOf (spqrModelOf)
open Symbolic.Swarm.CREF.TR.RecvDecStep (installWitnessTR_of_reachable)
open Symbolic.Swarm.Coinsplit.Lift (BinarySessionDecryptOk CliLiveAtCli explainsCli_toClean)
open Symbolic.Proofs.Swarm.Coinsplit.Lift.SlotCommonBase (exit1_cliLiveAtCli
  session_cut_tau2_eq_mid)
open Symbolic.Proofs.Swarm.UA.Defs (UASlotRecvWSpec XlateInvSpec XlateExcWSpec flatEvents
  AliceRecordPendingInSession AliceNotPendingOn UAMode ExplainsM ReadCollisionCliM
  ModelAcceptsTermAfterAttackerSendsM SignalMsgAcceptedOnlyViaCollisionM
  CollisionAfterExplainedPrefixM UASlotRecvWSpecM XlateInvSpecM XlateExcWSpecM)
open Symbolic.Proofs.Swarm.UA.Core.VariantDefs (matchesEventsAtM_cases explainsM_iff
  explainsM_snoc_rejected collisionAfterM_iff nextEventCollidesM_iff collisionAtCliM_append)
open Symbolic.Proofs.Swarm.UA.Base (runSteps_append)
open Symbolic.Proofs.Swarm.UA.BI.Step (stepIn_next stepIn_ok)
open Symbolic.Proofs.Swarm.UA.SlotInitTransfer (runSteps_le)
open Symbolic.Proofs.Swarm.UA.SlotRpkPromAux (schedFits_recv_call
  clean_accept_of_not_signalMsgExcM)
open Symbolic.Proofs.Swarm.UA.XlateSteps (recvRepresentations_eq recvCollision_iff
  reselectCollision_iff)

/-! ## Whisper Turn and Leak-Record Helpers -/

private theorem not_preKeyNoMatch_of_recvWhisper {r : ProtocolSetup} {t : CliTurn} {c : CliCall}
    {body : HwBytes} (hstdin : c.stdin = wireWhisperTag :: body) :
    ¬ PreKeyNoMatch r t c := by
  rintro ⟨_, _, hnw, _⟩
  exact hnw (by simp [hstdin])

private theorem after_leakRecords_of_recvWhisper_ok {interp : ExternInterpretation}
    {r : ProtocolSetup} {t : CliTurn} {c : CliCall} {body out : HwBytes}
    {files : DirectorySnapshot} (hnext : ValidCall interp r t c)
    (hstdin : c.stdin = wireWhisperTag :: body) :
    (t.after r c 0 out files).leakRecords r =
      fun q => if q = c.party then (t.after r c 0 out files).records r c.party
        else t.leakRecords r q := by
  funext q; unfold CliTurn.leakRecords
  rw [show (t.after r c 0 out files).bobOff = t.bobOff by
    simp [CliTurn.after, not_preKeyNoMatch_of_recvWhisper hstdin]]
  by_cases hqc : q = c.party
  · subst hqc; simp only [↓reduceIte]; split
    · rename_i h; exact absurd h.2 (hnext.2.2.2.1 h.1)
    · rfl
  · simp [CliTurn.records, CliTurn.after, hqc]

private theorem after_leakRecords_of_recvWhisper_fail {r : ProtocolSetup} {t : CliTurn}
    {c : CliCall} {body out : HwBytes} {code : Nat} {files : DirectorySnapshot}
    (hstdin : c.stdin = wireWhisperTag :: body)
    (hrec_eq : (t.after r c code out files).records r c.party = t.records r c.party) :
    (t.after r c code out files).leakRecords r = t.leakRecords r := by
  funext q; unfold CliTurn.leakRecords
  rw [show (t.after r c code out files).bobOff = t.bobOff by
    simp [CliTurn.after, not_preKeyNoMatch_of_recvWhisper hstdin]]
  by_cases hqc : q = c.party
  · subst hqc; rw [hrec_eq]
  · simp [CliTurn.records, CliTurn.after, hqc]

/-! ## Accepting Whisper `recv` Cut Helpers -/

private theorem mkPkDispatch {interp' : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool}
    {records : Participant → Option HwBytes} {sent accepted : List HwBytes}
    {g : Ghost} {ms : List Move} {τ : List MachineEvent}
    (hext' : ExternContractsHoldCli interp') (hwf : ProtocolSetupWF r)
    (hS : S = compSemOf interp' r) (hc : CleanBy interp' r S who ok g ms τ)
    (hrel : PureCRel interp' r S who ok records sent accepted τ) :
    NoRatchetPkDispatchAtSt interp' r S g ms τ ∧
      SkippedPkDispatchAtKPure interp' r S g ms τ := by
  have hRes := slot_reselect_pure interp' hwf hS g ms hc
  exact ⟨rcv_hPkDNR_of_reselect hext'.1 hwf hc
      (rcv_honestSkelUniq_of_matchedPrefix hc.matched)
      (rcv_abs_of_matchedPrefix hc.matched) hRes,
    skipped_pk_dispatch_atK' hext' hwf hc
      (rcv_skippedNotJunkSeedProvAt_of_notLowAll hc.matched.2.1.2.2.1.1 (hrel.hist hc).2.1)
      hRes (hrel.hist hc).2.2.1
      (skippedFreshAliasExclB_of_reach interp' hc.matched.2.1.2.2.1.1)⟩

private theorem pureCRel_and_opk_accept_whisper_noCol
    {interpretation : ExternInterpretation} (hExt : ExternContractsHoldCli interpretation)
    {r : ProtocolSetup} (hwf : ProtocolSetupWF r)
    {S : OpaqueSymbolSemantics} (hSeq : S = compSemOf interpretation r)
    {who : List Participant} {ok : Nat → Bool} {j : Nat} {p : Participant}
    {records : Participant → Option HwBytes} {sent accepted : List HwBytes} {opkUsed : Bool}
    {acc mid : List MachineEvent} {rec body : HwBytes} {sm : StateAndMessage}
    (hC : PureRcvAcceptCall interpretation r S who ok j p records sent accepted opkUsed
      acc mid rec body sm) :
    PureCRel interpretation r S who ok (fun q => if q = p then some sm.state else records q)
        sent accepted (acc ++ rcvAccBlk body mid sm) ∧
      COpkRelC interpretation r S who ok opkUsed (acc ++ rcvAccBlk body mid sm) := by
  have hcanon_r0 := hC.hcanon_out
  obtain ⟨g_rw, coins, _, hwire, hcanon_q, hmid_cases, _, heval_u⟩ := hC.heval
  obtain ⟨m_ev, newPqrState, pqrKey, htry, hrecv_spqr, hbr⟩ :=
    evalRecvWireWithCoinsW_branch_cases interpretation body mid sm g_rw coins hwire hmid_cases
      heval_u
  have htie_step : ∀ {g ms₀ pre m post}
      (hc : CleanBy interpretation r S who ok g (ms₀ ++ (pre ++ m :: post))
        (acc ++ rcvAccBlk body mid sm))
      (hB : XplBlock interpretation r S who g ms₀ (pre ++ m :: post) acc
        (rcvAccBlk body mid sm))
      (hpre : MovesFrom InvisibleNoEffect (runTraceMoves r ms₀) pre)
      (hm : DecryptBy p m)
      (hpost : MovesFrom InvisibleNoEffect (m.next (runMoves pre (runTraceMoves r ms₀)).1) post)
      (hch₀ : CHistBy interpretation r S g ms₀)
      (hrr₀ : PureCRecRel interpretation r S g ms₀ p rec)
      (hns₀ : TRNsBound r ms₀ sent),
      PureTRRecordStateInv interpretation r S (pureTrSlots r) g
          (ms₀ ++ pre ++ [m]) (fun q => if q = p then some sm.state else none) ∧
        TRNsBound r (ms₀ ++ pre ++ [m]) sent :=
    fun {g ms₀ pre m post} hc hB hpre hm hpost hch₀ hrr₀ hns₀ => by
    have hc₀ := clean_prefix hB.pre.2.2.2.2.2.length_eq hc
    have hfresh₀ := trRecvFreshAll_of_matchedPrefix interpretation hc₀.matched
    have hseed₀ := a2b_skStepSeedEq_of_shapeRes interpretation hExt.1 r hwf S hSeq _ (_ ++ pre) acc
      hB.1.1 (a2b_modelRun_pre hB) (a2b_recvAtFacts_of_quietPre hpre hch₀.1 hfresh₀)
      (rcv_hcross_pure interpretation) (rcv_hshapeEq_pure interpretation hB)
      (a2b_hrkAlias r S _ _ pre _ post acc (rcvAccBlk body mid sm) hB hpre hch₀ hfresh₀)
    have hF := a2b_runFacts_of_cHistBy hpre hch₀ hfresh₀
      (rcv_abs_of_xplBlock interpretation hc.matched hB) hseed₀
    have hcurR := rcv_currentRead_of_clean_pure interpretation hc hB hpre hpost
    have hrel_pre := quiet_pureCRecRel (a2b_quietPre hpre) hrr₀
    have hns_pre := quiet_trNsBound (a2b_quietPre hpre) hns₀
    cases m
    case decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped =>
      have hme : me = p := hm; subst hme
      exact a2b_tie_decrypt interpretation hExt.1 r hwf S hSeq _ _ pre post acc mid sent me
        stateIdx msgIdx pqIdx spqrMsgIdx wrapped rec body sm hB hpre hpost hcurR hrel_pre hns_pre
        hF g_rw coins m_ev newPqrState pqrKey hC.hstate_lt hcanon_r0 hwire hcanon_q heval_u htry
        hrecv_spqr hbr
    case decryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx wrapped =>
      have hme : me = p := hm; subst hme
      exact a2b_tie_decryptSkipped interpretation hExt.1 r S hSeq _ _ pre post acc mid sent me
        stateIdx msgIdx skIdx pqIdx spqrMsgIdx wrapped rec body sm hB hpre hpost
        (fun _ ht => rcv_not_recvCollision_of_clean interpretation hc hB hpre hC.hmid ht) hcurR
        hrel_pre hns_pre hF g_rw coins m_ev newPqrState pqrKey hC.hstate_lt hcanon_r0 hwire hcanon_q
        heval_u htry hrecv_spqr hbr
    all_goals exact hm.elim
  refine rcv_accept_pureCRel_of_parts interpretation hwf hC.hrel hC.hopk hC.hwho hC.hj hC.hp hC.hrec
    hC.hss hC.hmid (rcv_oooOK_of_pureAccept interpretation hC)
    (rcv_bkaOK_of_pureAccept interpretation hC)
    (fun g ms₀ δ hc hB h1 hch₀ hrr₀ hns₀ => ?_)
    (fun g ms₀ δ hc hB h1 ⟨hch₀, hrole₀⟩ hrr₀ hns₀ _ => ?_)
  · obtain ⟨pre, m, post, rfl, hpre, hstep, hpost⟩ := h1
    obtain ⟨hrsi, hns'⟩ := htie_step hc hB hpre (hstep.2.2 (rcv_accBlk_has_accept body mid sm))
      hpost hch₀ hrr₀ hns₀
    have hq' := a2b_quietPost hpost
    exact ⟨rcv_state_ne_nil_of_pureAccept interpretation hC,
      quiet_pureCRecRel hq' (Or.inl hrsi), quiet_trNsBound hq' hns'⟩
  · obtain ⟨pre, m, post, rfl, hpre, hstep, hpost⟩ := h1
    have hrun_pre : (runMoves pre (runTraceMoves r ms₀)).1 = runTraceMoves r (ms₀ ++ pre) :=
      (Symbolic.Swarm.CREF.TR.runTrace_append r ms₀ pre).symm
    have hm : DecryptBy p m := hstep.2.2 (rcv_accBlk_has_accept body mid sm)
    obtain ⟨hrsi, _⟩ := htie_step hc hB hpre hm hpost ⟨hch₀, hrole₀⟩ hrr₀ hns₀
    have hrole_pre : RoleSnapshots r (runTraceMoves r (ms₀ ++ pre)) := by
      rw [Symbolic.Swarm.CREF.TR.runTrace_append]
      exact roleSnapshots_of_movesFrom_invisibleNoEffect hpre hrole₀
    have hrole_m : RoleSnapshots r (runTraceMoves r (ms₀ ++ pre ++ [m])) := by
      rw [Symbolic.Swarm.CREF.TR.runTrace_snoc]
      cases m with
      | decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped =>
        exact roleSnapshots_decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped hrole_pre
      | decryptSkipped me stateIdx msgIdx k pqIdx spqrMsgIdx wrapped =>
        exact roleSnapshots_decryptSkipped me stateIdx msgIdx k pqIdx spqrMsgIdx wrapped hrole_pre
      | _ => nomatch hm
    have hstore := rcvHist_store_of_inv hrsi
      (fun st₁ st₂ i₁ i₂ h₁ h₂ => by rw [hrole_m p st₁ i₁ h₁, hrole_m p st₂ i₂ h₂])
      (rcv_recRecvRkOk_of_pureAccept interpretation hExt.1 hC hch₀ hrr₀)
    have hpost' : MovesFrom InvisibleNoEffect (m.next (runTraceMoves r (ms₀ ++ pre))) post := by
      rwa [← hrun_pre]
    exact quiet_cHist (rcvHist_quietPost hpost')
      (rcvHist_snoc_of_parts hm (quiet_cHist (rcvHist_quietPre hpre) hch₀)
        (rcv_skippedInstallByteFresh_step₂ interpretation hC hB hpre hm hpost
          (rcv_currentRead_of_clean_pure interpretation hc hB hpre hpost)
          (quiet_pureCRecRel (a2b_quietPre hpre) hrr₀) hrole_pre)
        hstore)

private theorem messageDecryptSignalW_inMem_ok {Addr PQC : Type}
    (C : Crypto) (W_aes : AesW) (spqr : Spqr HwBytes PQC)
    (ser : Addr → Addr → Option (List (BitVec 8)))
    (sess : Session HwBytes) (ciphertext : SignalMessage) (remote loc : Addr) (coins : BitVec 256)
    {pt : List (BitVec 8)} {s' : SessionState HwBytes} {k : IdentityKey}
    (hdec : Proofs.libsignal.SR.SessionState.tryDecryptFromRecordW C W_aes spqr (ser remote loc)
      ciphertext .whisper coins sess.state = (.ok pt, s'))
    (hrem : s'.remoteIdentity = some k) :
    messageDecryptSignalW C W_aes spqr ser (inMemAnswers sess) ciphertext remote loc coins =
      (.ok pt, [.loadSession remote, .isTrustedIdentity remote k .receiving,
        .saveIdentity remote k, .storeSession remote
          { currentSession := some
              { sess with state := s', pendingPreKey := none, pendingKyberPreKey := none } }]) := by
  simp [messageDecryptSignalW, inMemAnswers,
    Proofs.libsignal.SR.SessionRecord.tryDecryptFromRecordW, hdec, hrem, Api.run, storeCall,
    liftProtocol, modify, modifyGet, MonadStateOf.modifyGet, ExceptT.run, StateT.run, bind,
    ExceptT.bind, ExceptT.mk, ExceptT.lift, ExceptT.bindCont, StateT.bind, pure, ExceptT.pure,
    StateT.pure, StateT.modifyGet, monadLift, MonadLift.monadLift, MonadLiftT.monadLift,
    StateT.map, Functor.map]

private theorem pqRecvWhisper_accept_eval
    {interp : ExternInterpretation} {W : PEParams}
    {r : ProtocolSetup} {who : List Participant} {ok : Nat → Bool}
    {p : Participant} {st st' : PqParty} {pt : HwBytes}
    {records : Participant → Option HwBytes} {sent accepted : List HwBytes}
    {acc_hw : List MachineEvent} {body : HwBytes}
    {x : RecordExtras} {g_sess : GhostState HwBytes} {msg : SignalMessage}
    (rc : BitVec 256) (hbridge : ModelHookBridge interp W)
    (hpartyTag : st.party = (if p = r.alice then Party.A else Party.B))
    (hwfSt : PqxdhPartyInSpecDomain W st)
    (hrecSync : records p = st.session.map (fun xg => encodeRecordUnderExtras (fun _ => xg.1) xg.2))
    (hclean : ∃ g ms, Clean interp r (compSemOf interp r) who ok g ms acc_hw)
    (hrel : PureCRel interp r (compSemOf interp r) who ok records sent accepted acc_hw)
    (hsess : st.session = some (x, g_sess))
    (htry : SignalMessage.tryFrom protoSignalCodec body = .ok msg)
    (hacc : pqRecvWhisperModel W st body rc = some (some (st', pt))) :
    let sx := pqSession x g_sess
    let rec_in := encodeRecordUnderExtras (fun _ => x) g_sess
    let mid : List MachineEvent := if pureDrawsCoins (cryptoOf' interp) sx.state msg.senderRatchetKey then
      [.rng (keyToBytes32 rc)] else []
    ∃ (s' : SessionState HwBytes) (k : IdentityKey),
      let rec_out := encodeRecordUnderExtras (fun _ => x) { g_sess with session := s' }
      st' = { st with peerId := some k, session := some (x, { g_sess with session := s' }) } ∧
      records p = some rec_in ∧ rec_in ≠ [] ∧ SingleSession rec_in ∧ TRRecordCanonPend rec_in ∧
      (∃ rr : RecordRec, rec_in = recordBytes rr ∧ rr.current.sessionVersion = 4#32) ∧
      rec_in.length < 2 ^ 31 ∧ rec_out.length < 2 ^ 32 ∧ WireRecCanon rec_out ∧
      (rec_out.length < 2 ^ 32 - 2 ^ 20 → TRRecordCanon r p rec_out) ∧
      (∃ (g_rw : RecvWireGhost) (coins_eff : BitVec 256),
        g_rw.who = (if p = r.alice then 0 else 1) ∧ g_rw.wireBytes = wireWhisperTag :: body ∧
        slots_RecordCanonical_Q slots_NonEmptyV1Q rec_in g_rw.sess ∧
        ((coins_eff = 0#256 ∧ mid = [] ∧
            recvWireMissFact (cryptoOf' interp) (interpW interp) (spqrModelOf interp) g_rw) ∨
          (∃ rngBytes : HwBytes, mid = [.rng rngBytes] ∧ rngBytes.length = 32 ∧
            coins_eff = purePinCoins (some rngBytes) ∧
            (∀ m0, SignalMessage.tryFrom protoSignalCodec body = .ok m0 →
              pureDrawsCoins (cryptoOf' interp) g_rw.sess.state m0.senderRatchetKey = true))) ∧
        (∀ m0, SignalMessage.tryFrom protoSignalCodec body = .ok m0 →
            Symbolic.Swarm.CREF.CliPure.TR.PureRecvEval.PureDecryptCoinsOk (cryptoOf' interp)
            g_rw.sess.state m0.senderRatchetKey coins_eff) ∧
        pureEvalRecvWireWithCoinsW (cryptoOf' interp) (interpW interp) (spqrModelOf interp)
          g_rw coins_eff = some (rec_out, pt)) := by
  intro sx rec_in mid
  change pqRecvWhisperModelFor W (partyAddress .A) (partyAddress .B) st body rc =
    some (some (st', pt)) at hacc
  unfold pqRecvWhisperModelFor pqxdhSessionDecryptModelFor at hacc
  rw [hsess, htry] at hacc; dsimp only at hacc
  rcases hdec : SessionState.tryDecryptFromRecord W.C (pqxdhSpqrSession W)
      ((pqxdhSessionParamsFor W (partyAddress .A) (partyAddress .B)).expectedAddrs g_sess.party)
      msg .whisper rc g_sess.session with ⟨e | pt0, s'⟩
  · cases e <;> simp [hdec] at hacc
  rw [hdec] at hacc; dsimp only at hacc
  rcases hrem_s' : s'.remoteIdentity with _ | k; · simp [hrem_s'] at hacc
  rw [hrem_s'] at hacc; dsimp only at hacc
  split_ifs at hacc; · simp at hacc
  simp only [Option.some.injEq, Prod.mk.injEq] at hacc
  rcases hacc with ⟨hst', hpt0⟩; subst pt0
  have hrec_p : records p = some rec_in := by rw [hrecSync, hsess]; rfl
  obtain ⟨⟨_, hseeds, hrcLe, _, _, hrep, _, hts, _, habk, hkyb⟩, hg_party, hlen31⟩ :=
    reachPqInvPure_of_wfPqFor
      (LibsignalBinary.UntrustedSpecs.Cli.pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr hwfSt)
      hsess
  have hscopeP : slots_RecordInScopeP ⟨some sx⟩ := fun s hs => by
    cases Option.some.inj hs
    refine ⟨hseeds, by dsimp [sx, pqSession]; unfold maxReceiverChains at hrcLe; omega, fun k hk => ?_⟩
    simp only [sx, pqSession_pendingKyberPreKey] at hk
    split at hk; · have := hkyb k hk; omega
    · cases hk
  have hrecRepr : PureRecordRepr ⟨some sx⟩ := fun s hs => by
    cases Option.some.inj hs
    refine ⟨hrep.1, hrep.2, ?_, by simp only [sx, pqSession_aliceBaseKey]; omega⟩
    dsimp [Session.Wf, sx, pqSession]; cases g_sess.session.pendingPreKey <;> rfl
  have hsessScopeP : slots_SessionScopeP sx :=
    ⟨hrcLe,
     (fun p hp => by
       simp only [sx, pqSession_pendingPreKey] at hp; split at hp
       · cases Option.some.inj hp; exact hts
       · cases hp),
     (fun k hk => by
       simp only [sx, pqSession_pendingKyberPreKey] at hk; split at hk
       · exact hkyb k hk
       · cases hk),
     Or.inr (by simpa only [sx, pqSession_aliceBaseKey] using habk)⟩
  have hdeser : slots_DeserializeScopeP_Q slots_NonEmptyV1Q ⟨some sx⟩ :=
    ⟨⟨hscopeP, recordScopeP_of_encodeRecordX_length x g_sess (by omega), hrecRepr⟩,
      sx, rfl, hsessScopeP⟩
  have henc := encodeRecordX_eq_encodeRecord_pqSession x g_sess
  have hrcq_sx : slots_RecordCanonical_Q slots_NonEmptyV1Q rec_in sx :=
    ⟨henc, hdeser, pureBinCanonSession_of_deserializeScopeP_Q_any hdeser⟩
  have hss : SingleSession rec_in :=
    ⟨Symbolic.Swarm.CREF.Cli.sessionToRecordRecPending sx,
      by rw [show rec_in = encodeRecordUnderExtras (fun _ => x) g_sess from rfl, henc,
        ← Symbolic.Swarm.CREF.Cli.recordBytes_sessionToRecordRecPending_of_encodeRecord_lt sx (by rw [← henc]; omega)], rfl⟩
  have ⟨hcanonP, ⟨rr, hrr, hvr⟩⟩ := rcv_canonPend_of_pureCRel interp hclean hrel hrec_p hss
    (by dsimp [rec_in]; omega)
  have hrec_ne : rec_in ≠ [] := hrr ▸ rcv_recordBytes_ne_nil₂ rr
  let who_bv : BitVec 32 := if p = r.alice then 0#32 else 1#32
  have hparty_eq : g_sess.party = (if p = r.alice then Party.A else Party.B) :=
    hg_party.trans hpartyTag
  let role : Role := Role.ofParty g_sess.party
  have hrole_who : Role.ofWho who_bv = some role := by
    by_cases hp : p = r.alice <;> simp [who_bv, role, hparty_eq, hp, Role.ofWho, Role.ofParty]
  have haddr_eq : pureSerializeRole role.peer role =
      (pqxdhSessionParams W).expectedAddrs g_sess.party := by
    dsimp only [role]; cases g_sess.party <;> rfl
  have hspqr_def : Symbolic.Swarm.CREF.Cli.pureSpqrOf interp = pureSpqr (spqrModelOf interp) := rfl
  have hdecW_rc : Proofs.libsignal.SR.SessionState.tryDecryptFromRecordW (cryptoOf' interp)
      (interpW interp) (pureSpqr (spqrModelOf interp))
      (pureSerializeRole role.peer role) msg .whisper rc sx.state = (.ok pt, s') := by
    rw [haddr_eq, ← hspqr_def, ← tryDecryptFromRecord_eq_tryDecryptFromRecordW_of_bridge hbridge]
    exact hdec
  obtain ⟨_, hRemEq, hPpkFalse, _, _, _, _, _⟩ :=
    Proofs.libsignal.RngG.R3.tryDecryptFromRecordW_ok_state_props hdecW_rc
  have hrem_sx : sx.state.remoteIdentity.isSome = true := by rw [← hRemEq, hrem_s']; rfl
  let g_rw : RecvWireGhost :=
    { who := who_bv, aPtr := 1#64, meBytes := [], stateBytes := rec_in
      sess := sx, wirePtr := 0#64, wireBytes := wireWhisperTag :: body, cur := 0#64
      rest := keyToBytes32 rc, tlsInit := none }
  have hwho_grw : g_rw.who = (if p = r.alice then 0 else 1) := by
    by_cases hp : p = r.alice <;> simp [g_rw, who_bv, hp]
  have hpost : ∀ (coins_eff : BitVec 256),
      Proofs.libsignal.SR.SessionState.tryDecryptFromRecordW (cryptoOf' interp)
        (interpW interp) (pureSpqr (spqrModelOf interp))
        (pureSerializeRole role.peer role) msg .whisper coins_eff sx.state = (.ok pt, s') →
      let rec_out := encodeRecordUnderExtras (fun _ => x) { g_sess with session := s' }
      rec_out.length < 2 ^ 32 ∧ WireRecCanon rec_out ∧
      (rec_out.length < 2 ^ 32 - 2 ^ 20 → TRRecordCanon r p rec_out) ∧
      pureEvalRecvWireWithCoinsW (cryptoOf' interp) (interpW interp) (spqrModelOf interp)
        g_rw coins_eff = some (rec_out, pt) := by
    intro coins_eff hdec_eff rec_out
    have hmd_eq := messageDecryptSignalW_inMem_ok (cryptoOf' interp) (interpW interp)
      (pureSpqr (spqrModelOf interp)) pureSerializeRole sx msg role.peer role coins_eff hdec_eff hrem_s'
    set sess_out := storedSession sx (messageDecryptSignalW (cryptoOf' interp) (interpW interp)
      (pureSpqr (spqrModelOf interp)) pureSerializeRole (inMemAnswers sx) msg
      role.peer role coins_eff).2
    have hstored_eq : sess_out =
        { sx with state := s', pendingPreKey := none, pendingKyberPreKey := none } := by
      simp [sess_out, hmd_eq, storedSession]
    have hrec_out_eq : rec_out = encodeRecord ⟨some sess_out⟩ := by
      rw [hstored_eq]; exact encodeRecordX_clearPending_eq_storedSession x g_sess s' hPpkFalse
    obtain ⟨hooo_in, hpqlen_in⟩ := ooo_of_trRecordCanonPend hcanonP hrcq_sx
    have henc_sx_lt : (encodeRecord ⟨some sx⟩).length < 2 ^ 32 - 2 ^ 20 := by
      rw [← encodeRecordX_eq_encodeRecord_pqSession x g_sess]; omega
    have hlen32_out : rec_out.length < 2 ^ 32 := by
      rw [hrec_out_eq]
      exact encodeRecord_storedSession_decryptW_lt_pure (cryptoOf' interp) (interpW interp) interp
        pureSerializeRole msg role.peer role coins_eff sx
        (drCaps_of_pureBinCanonSession hrcq_sx.2.2) hooo_in henc_sx_lt
    have hpq'_lt : slots_NonEmptyV1Q s'.pqRatchetState := by
      have hle := pq_length_le_encodeRecord_pure
        { sx with state := s', pendingPreKey := none, pendingKyberPreKey := none }
      have hlt : (encodeRecord ⟨some sess_out⟩).length < 2 ^ 32 := hrec_out_eq ▸ hlen32_out
      rw [hstored_eq] at hlt; change s'.pqRatchetState.length < 2 ^ 32; dsimp at hle; omega
    obtain ⟨_, _, _, hSeeds, hLt32, hLeMax, hSessRepr, _⟩ :=
      Proofs.libsignal.RngG.R3.tryDecryptFromRecordW_ok_state_props hdec_eff
    obtain ⟨hSeeds0, hLt32_0, _⟩ := hscopeP sx rfl
    obtain ⟨hMk0, hClamp0, _, hAliceLt0⟩ := hrecRepr sx rfl
    have hRep' := hSessRepr ⟨hMk0, hClamp0⟩
    have hscopeP' : slots_RecordInScopeP ⟨some sess_out⟩ := fun s hs => by
      cases Option.some.inj hs; rw [hstored_eq]
      exact ⟨hSeeds hSeeds0, hLt32 hLt32_0, fun _ hk => by simp at hk⟩
    have hdeserP' : slots_DeserializeScopeP_Q slots_NonEmptyV1Q ⟨some sess_out⟩ :=
      ⟨⟨hscopeP', fun s hs => by cases Option.some.inj hs; rw [hstored_eq]; exact hpq'_lt,
        fun s hs => by cases Option.some.inj hs; rw [hstored_eq]; exact ⟨hRep'.1, hRep'.2, hPpkFalse, hAliceLt0⟩⟩,
        sess_out, rfl, by
          rw [hstored_eq]
          exact ⟨hLeMax hsessScopeP.1, fun _ hp => by simp at hp, fun _ hk => by simp at hk, hsessScopeP.2.2.2⟩⟩
    have hwrc : WireRecCanon rec_out :=
      ⟨sess_out, ⟨hrec_out_eq, hdeserP', pureBinCanonSession_of_deserializeScopeP_Q_any hdeserP'⟩,
        hscopeP', fun s hs => by injection hs with hs'; subst hs'; rw [hstored_eq]; exact hpq'_lt,
        by rw [hstored_eq]; dsimp; rw [hrem_s']; rfl, by omega, by rw [hstored_eq]⟩
    have hooo_stored : SpqrOooBounded sess_out.state.pqRatchetState :=
      spqrOooBounded_storedSession_decryptW_pure (cryptoOf' interp) (interpW interp) interp
        pureSerializeRole msg role.peer role coins_eff sx hooo_in hpqlen_in
    have heval : pureEvalRecvWireWithCoinsW (cryptoOf' interp) (interpW interp)
        (spqrModelOf interp) g_rw coins_eff = some (rec_out, pt) := by
      have hopen : evalOpen who_bv sx = some (role, sx) := by simp [evalOpen, hrole_who]
      simp only [pureEvalRecvWireWithCoinsW, g_rw, wireWhisperTag, htry, hopen]
      rw [hmd_eq]; dsimp only; rw [hrec_out_eq, hstored_eq]; rfl
    exact ⟨hlen32_out, hwrc, trRecordCanon_of_pureWireRecCanon_pqInj r p hwrc hrec_out_eq hooo_stored,
      heval⟩
  refine ⟨s', k, hst'.symm, hrec_p, hrec_ne, hss, hcanonP, ⟨rr, hrr, hvr⟩, hlen31, ?_⟩
  by_cases hdraws : pureDrawsCoins (cryptoOf' interp) sx.state msg.senderRatchetKey = true
  · have hcoins_rc : Symbolic.Swarm.CREF.CliPure.TR.PureRecvEval.pureCoinsOf (keyToBytes32 rc) = rc := by
      unfold Symbolic.Swarm.CREF.CliPure.TR.PureRecvEval.pureCoinsOf
        Symbolic.Swarm.CREF.CliPure.RpkCli.pureCoinsOf
      rw [List.take_append_of_le_length (by simp [keyToBytes32]),
        List.take_of_length_le (by simp [keyToBytes32])]
      exact DY.Libsignal.Composed.Refinement.Cli.SDet.bytesToKey32_keyToBytes32 rc
    obtain ⟨hlen32_out, hwrc, htrCanon, heval⟩ := hpost rc hdecW_rc
    exact ⟨hlen32_out, hwrc, htrCanon, g_rw, rc, hwho_grw, rfl, hrcq_sx,
      Or.inr ⟨keyToBytes32 rc, by simp [mid, hdraws], by simp [keyToBytes32],
        hcoins_rc.symm, fun _ hm0 => by rw [htry] at hm0; cases hm0; exact hdraws⟩,
      fun _ hm0 => by
        rw [htry] at hm0; cases hm0; rw [← hcoins_rc]
        exact Symbolic.Swarm.CREF.CliPure.TR.PureRecvEval.pureDecryptCoinsOk_of_draws_true
          hdraws (by simp [keyToBytes32]), heval⟩
  · have hdraws_f : pureDrawsCoins (cryptoOf' interp) sx.state msg.senderRatchetKey = false :=
      Bool.eq_false_iff.mpr hdraws
    have hdecW_zero : Proofs.libsignal.SR.SessionState.tryDecryptFromRecordW (cryptoOf' interp)
        (interpW interp) (pureSpqr (spqrModelOf interp))
        (pureSerializeRole role.peer role) msg .whisper 0#256 sx.state = (.ok pt, s') := by
      rwa [← tryDecryptFromRecordW_coins_irrel_of_pureDrawsCoins_false (cryptoOf' interp)
        (interpW interp) (pureSpqr (spqrModelOf interp)) _ msg .whisper rc 0#256 sx.state
        hrem_sx hdraws_f]
    obtain ⟨hlen32_out, hwrc, htrCanon, heval⟩ := hpost 0#256 hdecW_zero
    exact ⟨hlen32_out, hwrc, htrCanon, g_rw, 0#256, hwho_grw, rfl, hrcq_sx,
      Or.inl ⟨rfl, by simp [mid, hdraws], fun _ _ b0 m0 hw0 hp0 _ => by
        change wireWhisperTag :: body = wireWhisperTag :: b0 at hw0
        injection hw0 with _ hb0; subst hb0; rw [htry] at hp0; cases hp0; exact hdraws_f⟩,
      fun _ hm0 => by
        rw [htry] at hm0; cases hm0
        exact Symbolic.Swarm.CREF.CliPure.TR.PureRecvEval.pureDecryptCoinsOk_of_draws_false
          hdraws_f, heval⟩

private theorem whisper_cut_tau2_eq_mid
    {interp : ExternInterpretation} {P : PEParams} {r : ProtocolSetup}
    {who : List Participant} {ok : Nat → Bool}
    {records : Participant → Option HwBytes} {sent accepted : List HwBytes}
    {τ'_pre τ₂ : List MachineEvent} {me : Participant}
    {st st' : PqParty} {d_me : DirectorySnapshot} {x : RecordExtras}
    {g_sess : GhostState HwBytes} {body out : HwBytes} {inner : SignalMessage}
    {rc : BitVec 256} {g' : Ghost} {ms'_pre δ : List Move}
    (hext : ExternContractsHoldCli interp) (hagree : ModelAgree interp P)
    (hwf : ProtocolSetupWF r) (hwho : who[(callStarts τ'_pre).length]? = some me)
    (hrel_pre : PureCRel (interpOfParams interp P) r (compSemOf (interpOfParams interp P) r)
      who ok records sent accepted τ'_pre)
    (hc_ext : Clean (interpOfParams interp P) r (compSemOf (interpOfParams interp P) r)
      who ok g' (ms'_pre ++ δ) (τ'_pre ++ (.recv (wireWhisperTag :: body) :: τ₂)))
    (hB_blk : XplBlock (interpOfParams interp P) r (compSemOf (interpOfParams interp P) r)
      who g' ms'_pre δ τ'_pre (.recv (wireWhisperTag :: body) :: τ₂))
    (hrng_cli : RngLengthsFaithfulCli (interpOfParams interp P) r
      (compSemOf (interpOfParams interp P) r) g' (ms'_pre ++ δ))
    (hcs₂ : CoinSplit [.rng (keyToBytes32 rc), .accept out] τ₂)
    (hbin : BinarySessionDecryptOk (interpOfParams interp P) P r accepted sent records me st st'
      d_me x g_sess (wireWhisperTag :: body) body out inner rc) :
    τ₂ = (if pureDrawsCoins (cryptoOf' (interpOfParams interp P)) (pqSession x g_sess).state
        inner.senderRatchetKey then [.rng (keyToBytes32 rc)] else []) ++ [.accept out] := by
  let interp' := interpOfParams interp P
  refine session_cut_tau2_eq_mid hext hagree hwf hwho hrel_pre hc_ext hB_blk hrng_cli
    hcs₂ hbin (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm_vis => xpl_bobStart_not_whisper hm_vis) ?_
  intro pre post m mid_ev t_rep hmid_or hδ hτ₂ hpre hpost hm_dec hrcv_term
  subst hδ; subst hτ₂
  let sm : StateAndMessage := ⟨[], out⟩
  have hcur := rcv_currentRead_of_clean_pure interp' (sm := sm) hc_ext hB_blk hpre hpost
  refine ⟨?_, rcv_not_recvCollision_of_clean interp' (sm := sm) hc_ext hB_blk hpre
    (hmid_or.imp id fun h => ⟨keyToBytes32 rc, by simp [keyToBytes32], h⟩) hrcv_term⟩
  rcases hm_dec with ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ <;>
    exact hcur.2 t_rep hrcv_term

/-! ## Pending Session Preservation for Whisper Receive -/

private def EndsWithLogMKStore (me : Participant) {α : Type} (x : Traceful α) : Prop :=
  ∀ tr : ExecTrace, (x.run tr).1.isSome = true →
    ∃ (tr₁ : ExecTrace) (st_new : TRState) (seed pqSalt : _root_.DY.Bytes)
      (n : UInt32) (rIdx par : Nat),
      (x.run tr).2.val =
        (tr₁.append (⟨TREvent.MessageKey (st_new.sessionInfo me) .receiver seed pqSalt n rIdx par⟩ :
          _root_.DY.ProtocolEvent.ExecEntryT TREvent)).append (⟨⟨me, st_new⟩⟩ : TRStEntry)

private theorem endsWith_failure {me : Participant} {α : Type} :
    EndsWithLogMKStore me (failure : Traceful α) := fun _ hok => by
  simp [_root_.DY.Traceful.run_failure] at hok

private theorem endsWith_bind {me : Participant} {α β : Type} (x : Traceful α)
    {f : α → Traceful β} (hf : ∀ a, EndsWithLogMKStore me (f a)) :
    EndsWithLogMKStore me (x >>= f) := by
  intro tr hok
  rw [Symbolic.Swarm.COMPOSED.CompTrace.run_bind_snd]
  rw [_root_.DY.Traceful.run_bind] at hok
  rcases hx : x.run tr with ⟨_ | a, tr'⟩
  · simp [hx] at hok
  · rw [hx] at hok
    exact hf a tr'.val (by rcases hfa : (f a).run tr'.val with ⟨_ | _, _⟩ <;> simp [hfa] at hok ⊢)

private theorem endsWith_guard {me : Participant} {β : Type} (P : Prop) [Decidable P]
    {f : Unit → Traceful β} (hf : P → EndsWithLogMKStore me (f ())) :
    EndsWithLogMKStore me ((_root_.guard P : Traceful Unit) >>= f) := fun tr hok => by
  unfold _root_.guard at hok ⊢
  by_cases hP : P
  · simp only [hP, ↓reduceIte] at hok ⊢; exact endsWith_bind (pure ()) (fun _ => hf hP) tr hok
  · simp only [hP, ↓reduceIte, _root_.DY.Traceful.run_bind, _root_.DY.Traceful.run_failure] at hok; cases hok

private theorem endsWith_leaf {me : Participant}
    {s : _root_.DY.Libsignal.TripleRatchet.SessionInfo}
    {seed pqSalt : _root_.DY.Bytes} {n : UInt32} {rIdx par : Nat} {st_new : TRState}
    (hs : s = st_new.sessionInfo me) :
    EndsWithLogMKStore me (_root_.DY.Libsignal.TripleRatchet.logMessageKeyAndStore
      me s .receiver seed pqSalt n rIdx par st_new) := fun tr _ =>
  hs ▸ ⟨tr, st_new, seed, pqSalt, n, rIdx, par,
    Symbolic.Swarm.COMPOSED.CompPresTRExp.run_logMessageKeyAndStore_snd _ _ _ _ _ _ _ _ _ _⟩

private theorem decrypt_ok_ends_with_logMKStore {s : Step} {me : Participant} {tr : ExecTrace}
    (hs : (∃ stateIdx msgIdx pqIdx spqrMsgIdx,
        s = .messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx) ∨
      (∃ stateIdx msgIdx skIdx pqIdx spqrMsgIdx,
        s = .messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx))
    (hok : s.ok tr = true) :
    ∃ (tr₁ : ExecTrace) (st_new : TRState) (seed pqSalt : _root_.DY.Bytes)
      (n : UInt32) (rIdx par : Nat),
      s.next tr =
        (tr₁.append (⟨TREvent.MessageKey (st_new.sessionInfo me) .receiver seed pqSalt n rIdx par⟩ :
          _root_.DY.ProtocolEvent.ExecEntryT TREvent)).append (⟨⟨me, st_new⟩⟩ : TRStEntry) := by
  rcases hs with ⟨stateIdx, msgIdx, pqIdx, spqrMsgIdx, rfl⟩ |
    ⟨stateIdx, msgIdx, skIdx, pqIdx, spqrMsgIdx, rfl⟩
  · dsimp only [Step.next, Step.ok, Step.toInput] at hok ⊢
    rw [stepIn_next _root_.DY.Libsignal.TripleRatchet.messageDecrypt.reachability
      (me, stateIdx, msgIdx, pqIdx, spqrMsgIdx) tr]
    rw [stepIn_ok _root_.DY.Libsignal.TripleRatchet.messageDecrypt.reachability
      (me, stateIdx, msgIdx, pqIdx, spqrMsgIdx) tr] at hok
    dsimp only [_root_.DY.Libsignal.TripleRatchet.messageDecrypt.reachability] at hok ⊢
    sym_zeta_simp [_root_.DY.Libsignal.TripleRatchet.messageDecrypt_eq_inline] at hok ⊢
    refine (endsWith_bind _ fun _ => endsWith_bind _ fun _ =>
      endsWith_bind _ fun ⟨_, _, _⟩ => ?_) tr hok
    dsimp only
    repeat (first
      | exact endsWith_leaf rfl | exact endsWith_failure
      | (refine endsWith_bind _ fun _ => ?_) | split)
  · dsimp only [Step.next, Step.ok, Step.toInput] at hok ⊢
    rw [stepIn_next _root_.DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability
      (me, stateIdx, msgIdx, skIdx, pqIdx, spqrMsgIdx) tr]
    rw [stepIn_ok _root_.DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability
      (me, stateIdx, msgIdx, skIdx, pqIdx, spqrMsgIdx) tr] at hok
    dsimp only [_root_.DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability] at hok ⊢
    unfold _root_.DY.Libsignal.TripleRatchet.messageDecryptSkipped at hok ⊢
    refine (endsWith_bind _ fun _ => endsWith_bind _ fun _ => endsWith_bind _ fun _ => ?_) tr hok
    split
    · refine endsWith_guard _ fun hg => endsWith_bind _ fun _ => ?_
      split
      · repeat (first | exact endsWith_leaf hg.1 | (refine endsWith_bind _ fun _ => ?_))
      · exact endsWith_failure
    · exact endsWith_failure

private theorem aliceNotPendingOn_of_logMKStore {r : ProtocolSetup} {tr₁ : ExecTrace}
    {st_new : TRState} {seed pqSalt : _root_.DY.Bytes} {n : UInt32} {rIdx par : Nat}
    (hrole : RoleSnapshots r
      ((tr₁.append (⟨TREvent.MessageKey (st_new.sessionInfo r.alice) .receiver seed pqSalt n rIdx
        par⟩ : _root_.DY.ProtocolEvent.ExecEntryT TREvent)).append (⟨⟨r.alice, st_new⟩⟩ : TRStEntry))) :
    AliceNotPendingOn r.alice
      ((tr₁.append (⟨TREvent.MessageKey (st_new.sessionInfo r.alice) .receiver seed pqSalt n rIdx
        par⟩ : _root_.DY.ProtocolEvent.ExecEntryT TREvent)).append (⟨⟨r.alice, st_new⟩⟩ : TRStEntry)) := by
  let tr_ev := tr₁.append
    (⟨TREvent.MessageKey (st_new.sessionInfo r.alice) .receiver seed pqSalt n rIdx par⟩ :
      _root_.DY.ProtocolEvent.ExecEntryT TREvent)
  let tr_post := tr_ev.append (⟨⟨r.alice, st_new⟩⟩ : TRStEntry)
  change AliceNotPendingOn r.alice tr_post
  have hlen_ev : tr_ev.length = tr₁.length + 1 := by
    simp only [tr_ev, DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  have hat_last : (tr_post.at? (tr₁.length + 1) : Option TRStEntry) = some ⟨⟨r.alice, st_new⟩⟩ := by
    rw [← hlen_ev]; exact at?_append_here tr_ev (⟨⟨r.alice, st_new⟩⟩ : TRStEntry)
  intro k st_k hst_k hcur_k
  have hat_k : (tr_post.at? k : Option TRStEntry) = some ⟨⟨r.alice, st_k⟩⟩ :=
    bks_stored_of_getLocalState hst_k
  have hk_lt : k < tr_post.length := bks_lt_length_of_at? hat_k
  have hlen_post : tr_post.length = tr₁.length + 2 := by
    simp only [tr_post, DY.Trace.append_eq_1, DY.Trace.length_eq_2, hlen_ev]
  by_cases hk : k < tr₁.length + 1
  · have hfalse := isCurrentSnapshot_false_of_later hat_k hat_last hk
      (by rw [hrole r.alice st_new (tr₁.length + 1) hat_last, hrole r.alice st_k k hat_k])
    rw [hfalse] at hcur_k; cases hcur_k
  · have hk_eq : k = tr₁.length + 1 := by omega
    subst hk_eq
    have hst_eq : st_k = st_new := by
      rw [hat_last] at hat_k; injection hat_k with h1
      exact (congrArg (fun x => x.st.state) h1).symm
    subst st_k
    unfold pendingPreKey DY.ExecTrace.getLocalStateAt
    rw [hat_last, Option.map_some]; dsimp only
    have hdec : sessionHasDecrypted tr_post (st_new.sessionInfo r.alice) (tr₁.length + 1) = true := by
      unfold sessionHasDecrypted
      rw [List.any_eq_true]
      refine ⟨tr₁.length, List.mem_range.mpr (Nat.lt_succ_self _), ?_⟩
      rw [bks_getEventAt_of_le TREvent (Trace.append_le _ _) (by omega), DY.Trace.getEventAt_eq_1,
        show (tr_ev.at? tr₁.length : Option (_root_.DY.ProtocolEvent.ExecEntryT TREvent)) =
          some ⟨TREvent.MessageKey (st_new.sessionInfo r.alice) .receiver seed pqSalt n rIdx par⟩
          from at?_append_here tr₁ _]
      simp
    rw [hdec]; rfl

private theorem aliceRecordPendingInSession_of_alice_canonM {mode : UAMode}
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ss : List Step} {vis : List VisEntry} {evs_pre : List CliEvent} {ev : RunEvent}
    {peer : Address} {out body : HwBytes} {records : Participant → Option HwBytes}
    {rec_out : HwBytes} {initIds : Option BundlePreKeyIds}
    (hwf : ProtocolSetupWF r) (hcmd : ev.cmd = .recv peer) (hp : ev.party = r.alice)
    (hexit : ev.exit = some (0, out)) (hinp : ev.input = wireWhisperTag :: body)
    (hex : ExplainsM mode interp r S g ss vis (evs_pre ++ [.run ev]))
    (hrole : RoleSnapshots r (runTrace r ss))
    (hrec : records r.alice = some rec_out) (hwrc : WireRecCanon rec_out) :
    AliceRecordPendingInSession interp r S g (runTrace r ss) records initIds := by
  refine PendingPreKey.aliceRecordPendingInSession_of_not_pending ?_ ?_
  · intro rec sess hrec' hrc
    rw [hrec] at hrec'; injection hrec' with hrec_eq; subst hrec_eq
    obtain ⟨sess₀, hc₀, _, _, _, _, hppk₀⟩ := hwrc
    have hnorm : normPending (Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.sessionToRecordRecPending sess) =
        normPending (Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.sessionToRecordRecPending sess₀) :=
      Symbolic.Swarm.CREF.TR.recordBytes_injective (by
        rw [recordBytes_sessionToRecordRecPending_of_canonical_Q hrc,
          recordBytes_sessionToRecordRecPending_of_canonical_Q hc₀, ← hrc.1, ← hc₀.1])
    have hp_eq := congrArg (fun x => x.current.pendingPreKey) hnorm
    dsimp only [normPending, normPendingS,
      Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.sessionToRecordRecPending] at hp_eq
    cases hpp : sess.pendingPreKey
    · rfl
    · rw [hpp, hppk₀] at hp_eq; cases hp_eq
  · obtain ⟨_, _, hrun, hm⟩ := (explainsM_iff (m := mode)).mp hex
    obtain ⟨ss₁, ss₂, _, _, rfl, rfl, _, hm₂⟩ :=
      PendingPreKey.matchesEventsM_split [.run ev] evs_pre hm
    have hno_start := PendingPreKey.matchesEventsM_noStart_alice hwf hm₂ fun ev₀ hmem => by
      simp only [List.mem_singleton, CliEvent.run.injEq] at hmem; subst hmem
      exact ⟨fun _ _ h => by simp [hcmd] at h, fun _ _ _ => by simp [hinp]⟩
    rcases matchesEventsAtM_cases hm₂ with
      ⟨hE, _, _⟩ | ⟨pre, s, tail, _, _, _, _, hss2, hE, _, _, hrm, htail⟩ |
      ⟨_, _, _, _, _, hE, _, hrej, _⟩ | ⟨_, _, _, _, _, _, _, _, hE, _, _, _, _⟩
    · cases hE
    · subst hss2; injection hE with hev hevs_rem; injection hev with hev'; subst hev' hevs_rem
      obtain ⟨_, hparty, hfits, _, hok, _⟩ := hrm
      rw [hp] at hparty; rw [hcmd] at hfits
      have hs_no := hno_start s (by simp)
      have hs_dec : (∃ stateIdx msgIdx pqIdx spqrMsgIdx,
            s = .messageDecrypt r.alice stateIdx msgIdx pqIdx spqrMsgIdx) ∨
          (∃ stateIdx msgIdx skIdx pqIdx spqrMsgIdx,
            s = .messageDecryptSkipped r.alice stateIdx msgIdx skIdx pqIdx spqrMsgIdx) := by
        cases s with
        | bobStart _ a kh regA mh pqIdx spqrIdx =>
          simp only [Step.party?, Option.some.injEq] at hparty; subst hparty
          exact absurd rfl (hs_no.2 a kh regA mh pqIdx spqrIdx)
        | messageDecrypt _ stateIdx msgIdx pqIdx spqrMsgIdx =>
          simp only [Step.party?, Option.some.injEq] at hparty; subst hparty
          exact Or.inl ⟨stateIdx, msgIdx, pqIdx, spqrMsgIdx, rfl⟩
        | messageDecryptSkipped _ stateIdx msgIdx skIdx pqIdx spqrMsgIdx =>
          simp only [Step.party?, Option.some.injEq] at hparty; subst hparty
          exact Or.inr ⟨stateIdx, msgIdx, skIdx, pqIdx, spqrMsgIdx, rfl⟩
        | _ => cases hfits
      obtain ⟨_, _, _, _, _, _, _, hs_next⟩ := decrypt_ok_ends_with_logMKStore hs_dec hok
      have hss_assoc : ss₁ ++ (pre ++ s :: tail) = (ss₁ ++ pre ++ [s]) ++ tail := by
        simp [List.append_assoc]
      have htr_post_eq : runTrace r (ss₁ ++ pre ++ [s]) =
          s.next (runSteps pre (runSteps ss₁ (setupTrace r))) := by
        simp [runTrace, runSteps_append, runSteps]
      have hle_tail : s.next (runSteps pre (runSteps ss₁ (setupTrace r))) ≤
          runTrace r (ss₁ ++ (pre ++ s :: tail)) := by
        rw [hss_assoc, Base.runTrace_append, htr_post_eq]; exact runSteps_le tail _
      have hnp_post : AliceNotPendingOn r.alice (runTrace r (ss₁ ++ pre ++ [s])) := by
        rw [htr_post_eq, hs_next]
        exact aliceNotPendingOn_of_logMKStore
          (hs_next ▸ fun p st i hat => hrole p st i (at?_le_some hle_tail hat))
      rw [hss_assoc]
      exact PendingPreKey.aliceNotPendingOn_of_matchesEventsM
        hwf (hss_assoc ▸ hrun) (htr_post_eq ▸ htail) (fun _ h => by cases h) hnp_post
    · injection hE with hev _; injection hev with hev'; subst hev'; exact absurd hexit (hrej out)
    · cases hE

private theorem aliceRecordPendingInSession_whisper_same_recordM {mode : UAMode}
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {evs_pre : List CliEvent} {ev : RunEvent} {peer : Address}
    {records₁ records₂ : Participant → Option HwBytes}
    (hwf : ProtocolSetupWF r) (hcmd : ev.cmd = .recv peer)
    (hno_alice_acc : ev.party = r.alice → ∀ out, ev.exit ≠ some (0, out))
    (hrec_eq : records₂ r.alice = records₁ r.alice)
    (hap_pre : ∀ g ss vis, ExplainsM mode interp r S g ss vis evs_pre →
      ¬ ReadCollisionCliM mode interp r S g ss evs_pre →
      AliceRecordPendingInSession interp r S g (runTrace r ss) records₁ (activeBundleIds evs_pre)) :
    ∀ g ss vis, ExplainsM mode interp r S g ss vis (evs_pre ++ [.run ev]) →
      ¬ ReadCollisionCliM mode interp r S g ss (evs_pre ++ [.run ev]) →
      AliceRecordPendingInSession interp r S g (runTrace r ss) records₂
        (activeBundleIds (evs_pre ++ [.run ev])) := fun g ss vis hex hnrc =>
  PendingPreKey.aliceRecordPendingInSession_of_explainsM_append hwf hex hnrc
    (fun ev₀ hmem => by
      simp only [List.mem_singleton, CliEvent.run.injEq] at hmem; subst hmem
      exact ⟨fun _ _ h => by simp [hcmd] at h, fun ha _ out _ => hno_alice_acc ha out⟩)
    hrec_eq (fun ss₁ vis₁ => hap_pre g ss₁ vis₁)

/-! ## Whisper Receive Slot Specification -/

/-- Proves `UASlotRecvWSpecM mode` from `XlateInvSpecM mode` and `XlateExcWSpecM mode`. -/
theorem slot_recvw_ua_ofM {mode : UAMode} (hInv : XlateInvSpecM mode)
    (hExcW : XlateExcWSpecM mode) : UASlotRecvWSpecM mode := by
  intro interp P r hext hagree hwf t t_clean c i body code out files accepted evs_pre
    hsim hp hcmd hbun hcoins hstdin hbody_lt hfb hbca hrec_ne hpq hin hRel
  let interp' := interpOfParams interp P
  let S := compSemOf interp' r
  let c1 := toCliCallNone c
  have hS : SemReady interp' r S := compSemOf_ready interp' r hwf
  have hext' : ExternContractsHoldCli interp' := externContractsHoldCli_interpOfParams P hext
  have hb' : ModelHookBridge interp' P := modelHookBridge_interpOfParams hagree
  obtain ⟨hd_eq, hrec_eq, hbca1⟩ := clean_dirs_caller_eq hwf hsim hbca hp
  have hrec_ne1 : t_clean.records r c1.party ≠ none := by
    change t_clean.records r c.party ≠ none; rwa [hrec_eq]
  have hsb1 : StdinBounded c1 := by
    unfold StdinBounded; simp only [c1, toCliCallNone, hcmd, hstdin]
    refine ⟨fun _ hb₀ => (List.cons.inj hb₀).2 ▸ hbody_lt, fun hnw => absurd (by simp) hnw,
      fun _ hq => ?_, fun _ _ _ _ _ _ _ _ _ _ _ hpw => ?_⟩
    · simp [parsePreKeyWire, wireWhisperTag, _root_.DY.Libsignal.PQXDH.Refinement.wirePrekeyTag] at hq
    · unfold preKeyWire at hpw; exact absurd (List.cons.inj hpw).1 (by decide)
  have hnext1 : ValidCall interp' r t_clean c1 := by
    refine ⟨by simpa [c1, toCliCallNone, hcmd, coinsLen] using hcoins, hsb1, hd_eq.symm ▸ hfb,
      hbca1, ?_⟩
    dsimp only [c1, toCliCallNone]; rw [hcmd]
    exact ⟨hp, rfl, rfl, Or.inl ⟨hrec_ne1, body, hstdin, hsim.sent_eq.symm ▸ hpq⟩⟩
  have hin1 : InputsFor c1 (t_clean.dirs c1.party) i := hd_eq.symm ▸ inputsFor_toCliCallNone hbun hin
  obtain ⟨hparty_case, st, hinvP⟩ := caller_pqPartyInv_of_allowed hsim.dirInv hbca1 hp
  have hwf_st := wfPq_of_pqPartyInv hinvP (hd_eq.symm ▸ hfb)
  have hrec_st : t_clean.records r c1.party =
      (st.session.map fun (x, g) => encodeRecordUnderExtras (fun _ => x) g) := by
    simpa using records_of_pqPartyInv hinvP
  let rc := CryptoGames.HKDF.bytesToKey32 c1.coins
  have hcoins_rc : c1.coins = keyToBytes32 rc := (keyToBytes32_bytesToKey32 hcoins).symm
  have hcmd_st : c1.cmd = .recv (partyAddress st.party.other) := by
    change c.cmd = .recv (partyAddress st.party.other)
    rw [hcmd, peerOf_eq_addrE_other]
    exact congrArg (fun p => Cmd.recv (partyAddress p.other)) hinvP.party_eq.symm
  have hi' : InputsFor c1 (filesOf (encodeDir P st)) i := by rwa [hinvP.dir_eq] at hin1
  have heq_in : InputsEquiv i (pqRecvInputs P st (wireWhisper :: body) rc) :=
    (show c1.stdin = wireWhisper :: body from hstdin) ▸
      inputsEquiv_pqRecvInputs hi' hcmd_st rfl hcoins_rc
  have hobs_eq := (PqModelRel.exited_iff.mp hRel).recvWhisper st body rc hwf_st hbody_lt heq_in
  have hn3 : ¬ PreKeyNoMatch r t c := not_preKeyNoMatch_of_recvWhisper hstdin
  have hn1 : ¬ PreKeyNoMatch r t_clean c1 := not_preKeyNoMatch_of_recvWhisper (c := c1) hstdin
  rcases exited_eq_pqObserve_iff.mp hobs_eq with
      ⟨_, rfl, rfl, rfl⟩ | ⟨st', _, hmod, rfl, rfl, rfl⟩
  · let files_rej := filesOf (pqRecvInputs P st (wireWhisper :: body) rc).files
    let t_clean' := t_clean.after r c1 1 [] files_rej
    have hscr : scrub files_rej = t_clean.dirs c1.party := by
      rw [hinvP.dir_eq]
      exact scrub_filesOf_pqInputs_reject P st _ [] _ _
        (fun _ h => nomatch h) (fun _ h => nomatch h)
    have hDir' := pqDirInv_after_reject (out := []) hsim.dirInv hscr
    have hdirs_eq : ∀ q, (t_clean.after r c1 1 [] files_rej).dirs q = t_clean.dirs q := fun q => by
      by_cases hq : q = c1.party <;> simp [CliTurn.after, hq, hscr]
    have hlr_fail : t_clean'.leakRecords r = t_clean.leakRecords r :=
      after_leakRecords_of_recvWhisper_fail hstdin (by simp [CliTurn.records, hdirs_eq])
    have hblk_eq : cliEntryEvents c ++ cliExitEvents c 1 [] =
        [.recv (wireWhisperTag :: body), .rng c.coins] := by
      simp [cliEntryEvents, cliExitEvents, hcmd, hstdin]
    refine ⟨t_clean', accepted, pqTurnSim1A_caller_after hwf hsim hbca hp hn3 hn1 hDir',
      fun who ok hfit hinv_pre => ?_⟩
    let ev := runEventOf c (some (1, []))
    let evs := evs_pre ++ [.run ev]
    rcases hinv_pre with hcol_pre | ⟨hlive_pre, hap_pre, ⟨g₀, ss₀, vis₀, hex₀, hnrc₀⟩⟩
    · exact Or.inl (collisionAtCliM_append [.run ev] hcol_pre)
    · by_cases hcol : CollisionAfterExplainedPrefixM mode interp' r S evs
      · exact Or.inl hcol
      · obtain ⟨_, _, hok_pre, hflat_eq⟩ := schedFits_recv_call hcmd hfit
        have hlive' : CliLiveAtCli interp' r S who ok t_clean' accepted (flatEvents evs) := by
          rw [hflat_eq]
          exact exit1_cliLiveAtCli hwf hlive_pre hblk_eq (Or.inl ⟨wireWhisperTag :: body, rfl⟩)
            (by simpa using hok_pre) hlr_fail
            (by simp [t_clean', CliTurn.after, c1, toCliCallNone, hcmd])
            (by simp [t_clean', CliTurn.opkUsed, hdirs_eq])
            fun τ₀ g₀ ms₀ hex₀ hnrc₀ _ hok₀ =>
              ⟨g₀, ms₀, [.reject []], Or.inl rfl, fun _ _ _ => rfl,
                rcv_cleanBy_reject interp' (explainsCli_toClean hex₀ hnrc₀)
                  (ds := []) (body := body) hok₀⟩
        have hrej : RunRejected ev := fun _ h => by simp [ev, runEventOf] at h
        exact Or.inr ⟨hlive',
          aliceRecordPendingInSession_whisper_same_recordM (peer := peerOf r c.party) hwf
            (by simp [runEventOf, hcmd]) (fun _ => hrej) (congrFun hlr_fail r.alice) hap_pre,
          g₀, ss₀, vis₀, explainsM_snoc_rejected hrej hex₀,
          SlotRpkPromAux.not_readCollisionCliM_snoc_rejected hrej hnrc₀⟩
  · let files_acc := filesOf ((pqRecvInputs P st (wireWhisper :: body) rc).files ++ encodeDir P st')
    let t_clean' := t_clean.after r c1 0 out files_acc
    obtain ⟨hst', hsub⟩ := pqPartyInv_of_pqRecvWhisperModel hinvP hwf_st hmod
    have hscr : scrub files_acc = filesOf (encodeDir P st') :=
      scrub_filesOf_pqInputs_accept P st st' _ [] _ _
        (fun _ h => nomatch h) (fun _ h => nomatch h) hsub
    have hDir' := pqDirInv_after_accept_same (out := out) hwf.1 hsim.dirInv hparty_case hn1 hscr hst'
    have hst'_after : PqPartyInv interp' P r accepted c1.party st' (t_clean'.dirs c1.party) := by
      simpa [t_clean', CliTurn.after, hscr] using hst'
    have hrec_after : t_clean'.records r c1.party =
        (st'.session.map fun (x', g') => encodeRecordUnderExtras (fun _ => x') g') := by
      simpa using records_of_pqPartyInv hst'_after
    refine ⟨t_clean', accepted, pqTurnSim1A_caller_after hwf hsim hbca hp hn3 hn1 hDir',
      fun who ok hfit hinv_pre => ?_⟩
    let ev := runEventOf c (some (0, out))
    let evs := evs_pre ++ [.run ev]
    rcases hinv_pre with hcol_pre | ⟨hlive_pre, hap_pre, ⟨g₀, ss₀, vis₀, hex₀, hnrc₀⟩⟩
    · exact Or.inl (collisionAtCliM_append [.run ev] hcol_pre)
    · by_cases hcol : CollisionAfterExplainedPrefixM mode interp' r S evs
      · exact Or.inl hcol
      · obtain ⟨hfit_pre, hwho_pre, hok_pre, hflat_eq⟩ := schedFits_recv_call hcmd hfit
        simp only [decide_true] at hok_pre
        have hmod_copy := hmod; unfold pqRecvWhisperModel at hmod_copy
        rcases hsess_st : st.session with _ | ⟨x_st, g_sess_st⟩
        · simp [hsess_st] at hmod_copy
        rw [hsess_st] at hmod_copy
        cases htry_body : SignalMessage.tryFrom protoSignalCodec body with
        | error _ => simp [htry_body] at hmod_copy
        | ok inner =>
          obtain ⟨τ₀, ms₀, hex₀_cli, hnrc₀_cli, htr₀, _, _, _⟩ :=
            hInv hwf hS hfit_pre hex₀ hnrc₀
          have hc₀ := explainsCli_toClean hex₀_cli hnrc₀_cli
          obtain ⟨hrel₀, hopk₀⟩ := hlive_pre.cutRel τ₀ ⟨g₀, ms₀, hex₀_cli, hnrc₀_cli⟩
          have hrec_sync : t_clean.leakRecords r c.party =
              st.session.map (fun xg => encodeRecordUnderExtras (fun _ => xg.1) xg.2) := by
            change t_clean.leakRecords r c1.party = _
            rw [leakRecords_party_eq_of_cliNextCall hnext1, hrec_st]
          have hpq_clean : PqFromHonest t_clean.sent body := hsim.sent_eq.symm ▸ hpq
          let mid₀ : List MachineEvent := if pureDrawsCoins (cryptoOf' interp') (pqSession x_st g_sess_st).state
              inner.senderRatchetKey then [.rng (keyToBytes32 rc)] else []
          have hmid_cases : mid₀ = [] ∨ mid₀ = [.rng (keyToBytes32 rc)] := by
            dsimp only [mid₀]
            cases pureDrawsCoins (cryptoOf' interp') (pqSession x_st g_sess_st).state
              inner.senderRatchetKey <;> simp
          obtain ⟨s', _, hst'_eval, hrec_p, hrec_ne_in, hss, hcanonP, hrec4, hlen31, hlen32_out,
            hwrc, htrCanon, heval_pack⟩ := pqRecvWhisper_accept_eval rc hb' hinvP.party_eq hwf_st
              hrec_sync ⟨g₀, ms₀, hc₀⟩ hrel₀ hsess_st htry_body hmod
          let rec_in := encodeRecordUnderExtras (fun _ => x_st) g_sess_st
          let rec_out := encodeRecordUnderExtras (fun _ => x_st) { g_sess_st with session := s' }
          let sm : StateAndMessage := ⟨rec_out, out⟩
          have hmid_pure : mid₀ = [] ∨ ∃ rb : HwBytes, rb.length = 32 ∧ mid₀ = [.rng rb] :=
            hmid_cases.imp id fun h => ⟨keyToBytes32 rc, by simp [keyToBytes32], h⟩
          have hstate_lt64 : sm.state.length < 2 ^ 64 := by
            dsimp [sm, rec_out] at hlen32_out ⊢; omega
          let mkC : ∀ {τ_c g_c ms_c}, Clean interp' r S who ok g_c ms_c τ_c →
              PureCRel interp' r S who ok (t_clean.leakRecords r) t_clean.sent accepted τ_c →
              COpkRelC interp' r S who ok (t_clean.opkUsed r) τ_c →
              who[(callStarts τ_c).length]? = some c.party →
              PureRcvAcceptCall interp' r S who ok (callStarts τ_c).length c.party
                (t_clean.leakRecords r) t_clean.sent accepted (t_clean.opkUsed r)
                τ_c mid₀ rec_in body sm := fun hc_c hrel_c hopk_c hwho_c =>
            { hclean₀ := ⟨_, _, hc_c⟩, hrel := hrel_c, hopk := hopk_c, hwho := hwho_c, hj := rfl
              hp := hp, hrec := hrec_p, hne := hrec_ne_in, hss := hss
              hlen := by dsimp [rec_in] at hlen31 ⊢; omega
              hpq := hpq_clean, hcanonP := hcanonP, hrec4 := hrec4, hmid := hmid_pure
              hstate_lt := hstate_lt64, hwc := hwrc, hcanon_out := htrCanon, heval := heval_pack }
          have hbin : BinarySessionDecryptOk interp' P r accepted t_clean.sent
              (t_clean.leakRecords r) c.party st st' (t_clean.dirs c.party) x_st g_sess_st
              (wireWhisperTag :: body) body out inner rc :=
            ⟨hp, hinvP, hwf_st, hsess_st, hrec_p, by dsimp [rec_in] at hlen31; omega,
              hpq_clean, htry_body, Or.inl ⟨rfl, hmod⟩⟩
          have hev_cmd : ev.cmd = .recv (peerOf r c.party) := hcmd
          have hev_in : ev.input = wireWhisperTag :: body := by
            simp [ev, runEventOf, runInput, hcmd, hstdin]
          obtain ⟨t₀, ht₀_mv⟩ :=
            Symbolic.Swarm.CREF.TR.RecvRep.recvRepresentations_nonempty_of_tryFrom
              interp' r S g₀ ms₀ body inner htry_body
          have ht₀_on : t₀ ∈ recvRepresentationsOn interp' S g₀ (runTrace r ss₀) body :=
            recvRepresentations_eq htr₀ body ▸ ht₀_mv
          have hblk_eq : cliEntryEvents c ++ cliExitEvents c 0 out =
              [.recv (wireWhisperTag :: body), .rng (keyToBytes32 rc), .accept out] := by
            simp [cliEntryEvents, cliExitEvents, hcmd, hstdin, show c.coins = keyToBytes32 rc from hcoins_rc]
          have hlr' : t_clean'.leakRecords r =
              fun q => if q = c.party then some sm.state else t_clean.leakRecords r q := by
            rw [after_leakRecords_of_recvWhisper_ok hnext1 hstdin, hrec_after]
            funext q; simp [hst'_eval, sm, rec_out, c1, toCliCallNone]
          have hnot_exc : ¬ SignalMsgAcceptedOnlyViaCollisionMoves interp' r S who ok g₀ ms₀
              (flatEvents evs_pre) (.recv (wireWhisperTag :: body))
              [.rng (keyToBytes32 rc), .accept out] body := by
            have h0 := hExcW hwf hS hfit hlive_pre hex₀ hnrc₀ hev_cmd rfl hcoins
              ⟨t₀, ht₀_on⟩ (Or.inl ⟨body, hev_in, rfl⟩) hcol τ₀ g₀ ms₀ hex₀_cli hnrc₀_cli
            simpa [ev, runEventOf, runInput, hcmd, hev_in, hstdin,
              show c.coins = keyToBytes32 rc from hcoins_rc] using h0
          have hnexc : ¬ SignalMsgAcceptedOnlyViaCollisionM mode interp' r S g₀ ss₀
              evs_pre ev body := by
            intro hexc; apply hcol
            refine (collisionAfterM_iff (m := mode)).mpr
              ⟨evs_pre, ev, [], g₀, ss₀, vis₀, rfl, hex₀, ?_⟩
            rw [nextEventCollidesM_iff, hev_cmd, hev_in]
            exact ⟨⟨out, rfl⟩, Or.inl ⟨rfl, hexc⟩⟩
          have hpk_hdr : ∀ pf, parsePreKeyWire (wireWhisperTag :: body) = some pf →
              pf.version = 4 ∧ pf.identityKey.take 33 = ecKey (pubBytes interp' (secretBytes r 0)) :=
            fun _ hp => by
              simp [parsePreKeyWire, wireWhisperTag,
                _root_.DY.Libsignal.PQXDH.Refinement.wirePrekeyTag] at hp
          obtain ⟨hlive_flat, hex_post_clean⟩ := SlotRpkPromAux.recv_accept_live_and_cleanM
            rfl rfl hext hagree hwf hS hInv hfit_pre hlive_pre hwho_pre hok_pre rfl hcmd hstdin
            hcoins hcoins_rc rfl hblk_eq hbin ht₀_mv ht₀_on hnot_exc hnexc hpk_hdr
            (fun τ_c g_c ms_c t_c hc_c hrel_c hopk_c hwho_c ht_c hnc_c hnrs_c _ =>
              let ⟨hPkDNR_c, hPkDSk_c⟩ := mkPkDispatch hext' hwf rfl hc_c hrel_c
              let ⟨g₁, sIdx, spIdx, pqSalt, t_m, m_step, hfr, ht_m, hpq_kn, _, hm_step, hmp₁⟩ :=
                recvWireStepWitness_of_acceptCallBy₂K hext' hwf rfl
                  (mkC hc_c hrel_c hopk_c hwho_c) g_c ms_c t_c hc_c ht_c hnc_c hnrs_c
                  (rcv_hfresh_of_cleanBy interp' hc_c) hPkDNR_c hPkDSk_c
                  (rcv_abs_of_matchedPrefix hc_c.matched)
              ⟨g₁, sIdx, spIdx, pqSalt, t_m, m_step, hfr, ht_m, hpq_kn, hm_step,
                Or.inl ⟨rfl, rfl, rfl⟩, ⟨hmp₁.1, hmp₁.2.1, hmp₁.2.2.2.2.2⟩⟩)
            (fun τ'_pre _ _ _ _ hwho_τ' hrel'_pre _ _ hc_ext' hB_blk hrng hcs₂ =>
              whisper_cut_tau2_eq_mid hext hagree hwf hwho_τ' hrel'_pre hc_ext' hB_blk
                hrng hcs₂ hbin)
            (fun τ'_pre _ _ hwho_τ' hc'_pre hrel'_pre hopk'_pre => by
              have hsent' : t_clean'.sent = t_clean.sent := by
                simp [t_clean', CliTurn.after, hcmd, c1, toCliCallNone]
              have hopk' : t_clean'.opkUsed r = t_clean.opkUsed r := by
                rcases hparty_case with hpA | ⟨hpB, hbo⟩
                · have hba : r.bob ≠ c1.party := hpA ▸ hwf.1.symm
                  simp [t_clean', CliTurn.opkUsed, CliTurn.after, hba]
                · have hbo' : t_clean'.bobOff = false := by simp [t_clean', CliTurn.after, hbo, hn1]
                  have hB_pre : PqBobInv interp' P r accepted t_clean.bobOff st
                      (t_clean.dirs r.bob) := by unfold PqBobInv; rw [hbo]; exact hpB ▸ hinvP
                  have hB_post : PqBobInv interp' P r accepted t_clean'.bobOff st'
                      (t_clean'.dirs r.bob) := by
                    unfold PqBobInv; rw [hbo']
                    simpa [t_clean', CliTurn.after, hpB, hscr, c1] using (hpB ▸ hst')
                  exact opkUsed_eq_of_pqBobInv_oneTime_eq hwf.1 hB_post hB_pre (by rw [hst'_eval])
              rw [hlr', hsent', hopk']
              exact pureCRel_and_opk_accept_whisper_noCol hext' hwf rfl
                (mkC hc'_pre hrel'_pre hopk'_pre hwho_τ'))
          have hlive' : CliLiveAtCli interp' r S who ok t_clean' accepted (flatEvents evs) :=
            hflat_eq ▸ hlive_flat
          have hap_post : ∀ g ss vis, ExplainsM mode interp' r S g ss vis evs →
              ¬ ReadCollisionCliM mode interp' r S g ss evs →
              AliceRecordPendingInSession interp' r S g (runTrace r ss) (t_clean'.leakRecords r)
                (activeBundleIds evs) := by
            rcases hp with hp_alice | hp_bob
            · have hrec_alice_out : t_clean'.leakRecords r r.alice = some rec_out := by
                rw [hlr']; simp [hp_alice, sm]
              intro g ss vis hex_post hnrc_post
              obtain ⟨τ_post, ms_post, hex_post_cli, hnrc_post_cli, htr_post, _, _, _⟩ :=
                hInv hwf hS hfit hex_post hnrc_post
              have hrole_post : RoleSnapshots r (runTrace r ss) :=
                htr_post ▸ ((hlive'.cutRel τ_post ⟨g, ms_post, hex_post_cli, hnrc_post_cli⟩).1.clean
                  g ms_post (explainsCli_toClean hex_post_cli hnrc_post_cli)).1.2.2.2
              exact aliceRecordPendingInSession_of_alice_canonM
                hwf hev_cmd hp_alice rfl hev_in hex_post hrole_post hrec_alice_out hwrc
            · exact aliceRecordPendingInSession_whisper_same_recordM hwf hev_cmd
                (fun ha _ => absurd (ha.symm.trans hp_bob) hwf.1)
                (by rw [hlr']; simp [hp_bob, hwf.1]) hap_pre
          exact Or.inr ⟨hlive', hap_post, hex_post_clean⟩

/-- `UASlotRecvWSpec` parameterized over `XlateInvSpec` and `XlateExcWSpec`. -/
theorem slot_recvw_ua_of (hInv : XlateInvSpec) (hExcW : XlateExcWSpec) : UASlotRecvWSpec :=
  slot_recvw_ua_ofM (mode := .classical) hInv hExcW

end Symbolic.Proofs.Swarm.UA.SlotRecvW
