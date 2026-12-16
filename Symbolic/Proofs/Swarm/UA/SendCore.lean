/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.UA.Core.VariantDefs
public import Symbolic.Proofs.Swarm.UA.Defs
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import Symbolic.Proofs.Swarm.COMPOSED.CompInv
import Symbolic.Proofs.Swarm.CREF.CBadG2.Stamps
import Symbolic.Proofs.Swarm.CREF.Cli.DirStepAux
import Symbolic.Proofs.Swarm.CREF.Cli.DirStepBridge
import Symbolic.Proofs.Swarm.CREF.Cli.ModelRel
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.SendCoinsBridge
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.SendEvalBridge
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.SendRecordInj
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.SendRetBridge
import Symbolic.Proofs.Swarm.CREF.Cli.TopDispatch
import Symbolic.Proofs.Swarm.CREF.Cli.TopSlotsSend
import Symbolic.Proofs.Swarm.CREF.Cli.World.TurnPure
import Symbolic.Proofs.Swarm.CREF.SendWire.GhostInvariance
import Symbolic.Proofs.Swarm.CREF.SendWire.ModelSteps
import Symbolic.Proofs.Swarm.CREF.SendWire.RecvSimV3SendPure
import Symbolic.Proofs.Swarm.CREF.SendWire.PendingPure
import Symbolic.Proofs.Swarm.CREF.SendWire.WhisperPure
import Symbolic.Proofs.Swarm.CREF.SendWire.WhisperPureA
import Symbolic.Proofs.Swarm.CREF.StateFaithfulMoves
import Symbolic.Proofs.Swarm.CREF.TR.FreshSigmaReach
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma
import Symbolic.Proofs.Swarm.CREF.TR.SendRetCoinsCliPureB
import Symbolic.Proofs.Swarm.Coinsplit.Lift.L08SlotSendCli
import Symbolic.Proofs.Swarm.UA.Base
import Symbolic.Proofs.Swarm.UA.PendingPreKey
import Symbolic.Proofs.Swarm.UA.SlotInitTransfer
import Symbolic.Proofs.Swarm.UA.SlotRpkPromAux

/-!
# `send` Slot Invariant Preservation

Proves `slot_send_of_xlateM` and `slot_send_of_xlate : XlateInvSpec → UASlotSendSpec`, advancing
`PqTurnSim1A` and `UAInvM`/`UAInv` across failed `send` calls (`code = 1`), whisper `send` calls
(`pendingPreKey = false`), and pending-prekey `send` calls (`pendingPreKey = true`).
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Swarm.UA.SendCore

open CryptoProofLib.Refinement (ExternInterpretation)
open _root_.DY (Bytes ExecTrace Participant Traceful)
open _root_.DY.Libsignal (HwBytes)
open _root_.DY.Libsignal.HwEvents (CliEvent MachineEvent RunEvent)
open _root_.DY.Libsignal.Composed.Refinement
  (ProtocolSetup ProtocolSetupWF OpaqueSymbolSemantics RunRejected SendMatches runTrace
   activeBundleIds ecKey kyberKey pubBytes secretBytes gamma callStarts pendingPreKey
   Ghost GhostWF GhostAndSemMatchSetup Step VisEntry RunMatches DrawsMatch OutputsMatch
   StepsStateFaithful ModelRunWF stepView encDraws encSendEntry lastSent rngEntry randTerm
   runWrapped inputKind setupTrace)
open _root_.DY.Libsignal.Composed.Refinement.Cli
  (CliCall CliTurn DirectorySnapshot PqModelRel PreKeyNoMatch runEventOf runInput peerOf
   FilesBounded InputsFor ModelAgree ExternContractsHoldCli ValidCall coinsLen StdinBounded scrub
   aliceUuid bobUuid serializeAddresses)
open _root_.DY.Libsignal.Composed.Refinement.Cli.ParD3
  (PqTurnSim1A pqTurnSim1A_caller_after toCliCallNone inputsFor_toCliCallNone clean_dirs_caller_eq)
open _root_.DY.Libsignal.TripleRatchet (TRState TRSignalMsg isCurrentSnapshot parseTrSignalMsg)
open _root_.DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open CryptoGames.LibsignalSession (SignalMessage)
open CryptoVerification.E2E (PEParams RecordExtras encodeRecordUnderExtras pqxdhSessionParams)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.SignalSession
  (Address PqParty PqxdhPartyInSpecDomain partyAddress filesOf encodeDir pqSendInputs pqSendModel
   Inputs Outcome pqxdhExpectedOutcome observe)
open Proofs.libsignal.Hooks2 (cryptoOf' cryptoOf'_F)
open Proofs.libsignal.SR (interpW)
open Symbolic.Proofs.Swarm.UA.Core.VariantDefs (explainsM_iff collisionAtCliM_append
  explainsM_snoc_rejected)
open Symbolic.Proofs.Swarm.UA.Defs (UASlotSendSpec XlateInvSpec SchedFits callsOf flatEvents
  failedSend UAMode CollisionAfterExplainedPrefixM UASlotSendSpecM XlateInvSpecM
  ExplainsM MatchesEventsM ReadCollisionCliM)
open Symbolic.Proofs.Swarm.UA.SlotInitTransfer
  (runSteps_le runSteps_reachable stepsWF_append_iff matchesEventsM_snoc_run1
   matchesEventsM_visStampsLt ghostWF_transfer matchesEventsM_transfer
   matchesEventsM_of_gammaAgree pendingPreKey_stampsLt
   not_readCollisionCliM_snoc_noDecrypt not_readCollisionCliM_of_gammaAgree_noDecrypt)
open Symbolic.Swarm.CREF (compSemOf compSemOf_ready SemReady CBadSigmaFrame
  cBadSigmaFrame_updateFreshAt cbadG2_fst_lt_of_mem_setupRandomsAt)
open Symbolic.Swarm.CREF.Grow (SpqrOooBounded)
open Symbolic.Swarm.TRREF.SpqrSemOf (spqrModelOf)
open Symbolic.Swarm.CREF.Cli
  (interpOfParams externContractsHoldCli_interpOfParams modelHookBridge_interpOfParams
   pqDispatch_send_party partyOf_alice peerOf_eq_addrE_other inputsEquiv_pqSendInputs
   scrub_filesOf_pqInputs_accept scrub_filesOf_pqInputs_reject pqPartyInv_of_pqSendModel PqPartyInv
   pqDirInv_after_reject records_of_pqPartyInv reachPqInvPure_of_wfPq recordCanonical_Q_of_wfPq
   pqSendModel_some_session_oneTime pqSession)
open Symbolic.Swarm.CREF.Cli.Slots
  (singleSession_encodeRecordX_of_wfPq recPending_iff_pureRecPending recPending_encodeRecordX_iff
   sndPendingRetOut_of_pqSendModel sndWhisperRetOut_of_pqSendModel recordCanonical_Q_inj
   sendMidOf sendCoinsOf sendMidOf_cases trSendDrawSizeOf_cases)
open Symbolic.Swarm.CREF.CliPure (leakRecords_party_eq_of_cliNextCall
  leakRecords_eq_records_of_bobOff_false)
open Symbolic.Swarm.CREF.CliPure.SndPure
  (PureRecPending not_alice_and_aliceInitPending_of_not_recPending snd_ret_eval_clause
   snd_stateRel_keyShape_sendGhost pureCRel_trRecordStateInv
   recPending_imp_alice_pending_of_recRel pendingRecordCanon_of_aliceInitPending
   pqStateOf_of_canonical_Q_pend ns_ne_u32Max_of_trNsBound gamma_sendPendingGhost_of_stampsLt
   psm_field_lengths_lt_of_wire_lt innerMsg_serialized_eq_gamma_encMsg
   preKeySignalMessage_serialized_eq_preKeyWire sendMatches_of_preKeyWire_comp
   recordCanonical_of_sendPending_step)
open Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure
  (pureEvalSendWire_some_send_isSome pureEvalSendWire_exec_pending)
open Symbolic.Swarm.CREF.CliPure.TR (spqrInitA2BKdf_of_getLocalState)
open Symbolic.Swarm.CREF.AliceIk (alice_myIk_of_getLocalState)
open Symbolic.Swarm.CREF.TR (gamma_serializedIk gamma_setupPublic_0_2_6)
open Symbolic.Swarm.COMPOSED.CompTrace (mkRand_inj)
open Symbolic.Swarm.CREF.SendWire
  (setSendAddr encTr encMsg encWire sendGhost sendPendingGhost pqHarnessAddrBytes
   matchedPrefix_sendPendingGhost at?_append_eq_some
   isFreshSendWire_eq_false_of_stampsLt_w gamma'_setSendAddr_of_stampsLt
   gamma'_setSendAddr_rev_of_stampsLt run_bind_pure_val encrypt_ok_of_some encrypt_next_of_some
   encTr_length exposures_encTr newRandoms_encTr sendGhost_addr_encWire gamma_sendGhost_pt
   gamma_sendGhost_coins sendPendingGhost_addr_encWire gamma_sendPendingGhost_pt
   gamma_sendPendingGhost_coins)
open Symbolic.Swarm.CREF.TR.FreshSigma
  (traceEntriesLt_at?_st traceEntriesLt_of_reachable at?_eq_some_of_getLocalState_some
   stampsLt_dhPk_pack updateFreshAt updateFreshAt_self stampsLt_parseTrSignalMsg)
open Symbolic.Swarm.Coinsplit.Lift (explainsCli_toClean CliLiveAtCli)
open Symbolic.Swarm.Coinsplit.Lift.L08 (postSend_not_pending_of_model after_leakRecords_of_send_ok
  after_leakRecords_of_send_fail slot_send_ok_cli_live)
open _root_.DY.PersistentLocalState (getLocalState)
open _root_.DY.Libsignal.Refinement (sha256CompressFunction)
open Symbolic.Proofs.Swarm.UA.PendingPreKey (aliceRecordPendingInSession_of_not_pending
  aliceNotPendingOn_of_explainsM_append aliceRecordPendingInSession_of_explainsM_append
  pendingPreKey_eq_none_of_initiator_false handshakeSessionValid_reachable modelRunWF_reachable
  alicePendingKeysOn_of_explainsM_append)

attribute [local instance 2000]
  _root_.DY.Libsignal.Composed.instBytesFunctor_symbolic _root_.DY.Libsignal.Composed.instBytesLength_symbolic
  _root_.DY.Libsignal.Composed.instAttackerKnowledge_symbolic _root_.DY.Libsignal.Composed.instExecTraceTypes_symbolic
  _root_.DY.Libsignal.Composed.instBaseAttackerKnowledge_symbolic _root_.DY.Libsignal.Composed.instHasExecBytes
  _root_.DY.Libsignal.Composed.instHasExecEntryT _root_.DY.Libsignal.Composed.instHasExecEntryTBaseAttackerKnowledge
  _root_.DY.Libsignal.Composed.instHasExecTrace _root_.DY.Libsignal.Composed.instHasSubF
  _root_.DY.Libsignal.Composed.instHasSubFAttackerKnowledge _root_.DY.Libsignal.Composed.instHasSubFLength
  _root_.DY.Libsignal.Composed.HasExecBytes.toPQXDHExecBytes _root_.DY.Libsignal.Composed.toTripleRatchet
  _root_.DY.Libsignal.Composed.toPQXDHSpqr

/-! ## Step and Ghost Transfer for `Step.messageEncrypt` -/

private def sendSigGhost (g : Ghost) (ts : Nat) (pt coins : HwBytes) : Ghost :=
  { g with σ := updateFreshAt (updateFreshAt g.σ ts 32 pt) (ts + 1) coins.length coins }

private abbrev sendEncGhost (g : Ghost) (ts : Nat) (pt coins addr : HwBytes) : Ghost :=
  setSendAddr (sendSigGhost g ts pt coins) ts addr

private theorem messageEncrypt_ok_of_some {me : Participant} {stateIdx coinsLen : Nat}
    {tr : ExecTrace} {st : TRState}
    (hst : ((getLocalState me stateIdx : Traceful TRState).run tr).1 = some st)
    (hns : st.ns ≠ _root_.DY.Libsignal.TripleRatchet.u32Max) :
    (Step.messageEncrypt me stateIdx coinsLen (tr.length + 2)).ok tr = true := by
  change ((_root_.DY.Libsignal.TripleRatchet.messageEncrypt me stateIdx coinsLen
    (tr.length + 2)).run tr).1.isSome = true
  rw [encrypt_ok_of_some hst hns]; rfl

private theorem stepView_messageEncrypt_eq {me : Participant} {stateIdx coinsLen : Nat}
    {tr : ExecTrace} {st : TRState} {wrapped : Bool}
    (hst : ((getLocalState me stateIdx : Traceful TRState).run tr).1 = some st)
    (hns : st.ns ≠ _root_.DY.Libsignal.TripleRatchet.u32Max) :
    stepView (.messageEncrypt me stateIdx coinsLen (tr.length + 2)) tr wrapped =
      (⟨.pt, [randTerm tr.length 32], .single, none⟩ : VisEntry) ::
        ((if coinsLen = 0 then [] else [rngEntry (randTerm (tr.length + 1) coinsLen)]) ++
          match wrapped, pendingPreKey tr stateIdx with
          | false, none => [⟨.send, [encMsg st coinsLen tr.length], .whisper, none⟩]
          | true, some (ek, ct) =>
            [⟨.send, [ek, ct, encMsg st coinsLen tr.length], .preKeySend, none⟩]
          | _, _ => []) := by
  have hok := messageEncrypt_ok_of_some (coinsLen := coinsLen) hst hns
  have hnext : (Step.messageEncrypt me stateIdx coinsLen (tr.length + 2)).next tr =
      encTr tr me stateIdx coinsLen st :=
    (run_bind_pure_val _ tr).symm.trans (encrypt_next_of_some hst hns)
  have hlast : lastSent tr (encTr tr me stateIdx coinsLen st) = some (encMsg st coinsLen tr.length) := by
    have hlen := encTr_length tr me stateIdx coinsLen st
    have hm : ((encTr tr me stateIdx coinsLen st).at? (tr.length + 6) :
        Option _root_.DY.Network.ExecEntryT) = some ⟨encMsg st coinsLen tr.length⟩ :=
      at?_append_eq_some _ _ (by simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2])
    unfold lastSent; simp only [DY.Trace.getMessageSentAt_eq_1]
    rw [ite_eq_left_iff.mpr fun h => absurd (by omega) h, show _ - 1 = tr.length + 6 by omega, hm]
  dsimp only [stepView]
  rw [hok, ite_eq_left_iff.mpr fun h => absurd rfl h, hnext, exposures_encTr, List.append_nil,
    newRandoms_encTr]
  unfold encSendEntry; rw [hlast]
  by_cases hc : coinsLen = 0 <;> cases wrapped <;> cases pendingPreKey tr stateIdx <;>
    simp [encDraws, hc, rngEntry]

private theorem parseTrSignalMsg_encMsg_wire {st : TRState} {coinsLen ts : Nat} {pm : TRSignalMsg}
    (hpm : parseTrSignalMsg (encMsg st coinsLen ts) = some pm) :
    pm.wire = encWire st coinsLen ts := by
  unfold parseTrSignalMsg encMsg at hpm
  dsimp only [_root_.DY.Concat.CanConcat.split, _root_.DY.Concat.CanConcat.concat] at hpm
  rw [_root_.DY.BytesView.view_pack] at hpm; dsimp only at hpm
  split at hpm
  · simp only [Bind.bind, Option.bind_eq_some_iff, Pure.pure, Option.some.injEq] at hpm
    obtain ⟨_, rfl, _, _, rfl⟩ := hpm; rfl
  · cases hpm

private theorem explains_and_clean_snoc_encM {mode : UAMode} {interp' : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g₀ : Ghost} {ss₀ : List Step}
    {vis₀ : List VisEntry} {evs_pre : List CliEvent} {ev : RunEvent} {p : Participant}
    {peer : Address} {out coins addr : HwBytes} {stateIdx₀ : Nat} {st₀ : TRState}
    {v_send : VisEntry} (hwf : ProtocolSetupWF r) (hReady : SemReady interp' r S)
    (hex₀ : ExplainsM mode interp' r S g₀ ss₀ vis₀ evs_pre)
    (hnrc₀ : ¬ ReadCollisionCliM mode interp' r S g₀ ss₀ evs_pre)
    (hp_ev : ev.party = p) (hcmd_ev : ev.cmd = .send peer) (hexit_ev : ev.exit = some (0, out))
    (hst₀ : ((getLocalState p stateIdx₀ : Traceful TRState).run (runTrace r ss₀)).1 = some st₀)
    (hcur₀ : isCurrentSnapshot (runTrace r ss₀) stateIdx₀ = true)
    (hns₀ : st₀.ns ≠ _root_.DY.Libsignal.TripleRatchet.u32Max)
    (hpref : coins <+: ev.coins)
    (hcoins_len : coins.length = 0 ∨ coins.length = 32 ∨ coins.length = 64)
    (haddr : addr = [] ∨ addr = serializeAddresses ⟨aliceUuid, 1⟩ ⟨bobUuid, 1⟩)
    (hs_kind : v_send.kind = .send)
    (hv_wf :
      let g' := sendEncGhost g₀ (runTrace r ss₀).length ev.input coins addr
      (v_send.layout = .preKeySend → ∀ ek ct msg pm, v_send.terms = [ek, ct, msg] →
        parseTrSignalMsg msg = some pm → g'.addr pm.wire = serializeAddresses ⟨aliceUuid, 1⟩ ⟨bobUuid, 1⟩) ∧
      (v_send.layout = .whisper → ∀ msg pm, v_send.terms = [msg] →
        parseTrSignalMsg msg = some pm → g'.addr pm.wire = []))
    (hv_eq :
      (⟨.pt, [randTerm (runTrace r ss₀).length 32], .single, none⟩ : VisEntry) ::
        ((if coins.length = 0 then []
          else [rngEntry (randTerm ((runTrace r ss₀).length + 1) coins.length)]) ++ [v_send]) =
        stepView (.messageEncrypt p stateIdx₀ coins.length ((runTrace r ss₀).length + 2))
          (runTrace r ss₀) (runWrapped ev))
    (hpt : gamma interp' S (sendEncGhost g₀ (runTrace r ss₀).length ev.input coins addr)
      (randTerm (runTrace r ss₀).length 32) = ev.input)
    (hcoins_γ : coins.length ≠ 0 →
      gamma interp' S (sendEncGhost g₀ (runTrace r ss₀).length ev.input coins addr)
        (randTerm ((runTrace r ss₀).length + 1) coins.length) = coins)
    (houts : OutputsMatch interp' r S (sendEncGhost g₀ (runTrace r ss₀).length ev.input coins addr)
      ev [v_send] (activeBundleIds evs_pre)) :
    ∃ g' ss' vis',
      ExplainsM mode interp' r S g' ss' vis' (evs_pre ++ [.run ev]) ∧
      ¬ ReadCollisionCliM mode interp' r S g' ss' (evs_pre ++ [.run ev]) := by
  let ts := (runTrace r ss₀).length
  let g₁ := sendSigGhost g₀ ts ev.input coins
  let g' := sendEncGhost g₀ ts ev.input coins addr
  obtain ⟨hcompat₀, hgwf₀, hwf₀, hme₀⟩ := (explainsM_iff (m := mode)).mp hex₀
  have hfr : CBadSigmaFrame g₀ g₁ ts := by
    have h1 := cBadSigmaFrame_updateFreshAt g₀ (Nat.le_refl ts) 32 ev.input
    have h2 := cBadSigmaFrame_updateFreshAt { g₀ with σ := updateFreshAt g₀.σ ts 32 ev.input }
      (Nat.le_succ ts) coins.length coins
    exact ⟨fun i hi n => (h2.1 i hi n).trans (h1.1 i hi n), h2.2.trans h1.2⟩
  have hReach_setup := hwf₀.2.1
  have hReach₀ := runSteps_reachable ss₀ hReach_setup hwf₀.2.2.1
  have htr₀ := traceEntriesLt_of_reachable interp' S g₀ ts hReach₀ (Nat.le_refl _)
  have hvis₀ := matchesEventsM_visStampsLt hme₀ hReach_setup hwf₀.2.2.1 (Nat.le_refl _) htr₀
  have hsetup_le : (setupTrace r).length ≤ ts :=
    _root_.DY.Trace.length_le _ _ (runSteps_le ss₀ (setupTrace r))
  have hcompat' : GhostAndSemMatchSetup interp' r S g' :=
    hReady g' fun p hp =>
      (hfr.1 p.1 (Nat.lt_of_lt_of_le (cbadG2_fst_lt_of_mem_setupRandomsAt hwf.1 hp) hsetup_le)
        p.2).trans (hcompat₀.1 p hp)
  have hgwf₁ : GhostWF g₁ vis₀ := ghostWF_transfer hfr hvis₀ hgwf₀
  have haddr_wire : ∀ {v : VisEntry} {msg : Bytes} {pm},
      v ∈ vis₀ → msg ∈ v.terms → parseTrSignalMsg msg = some pm →
      g'.addr pm.wire = g₁.addr pm.wire := fun {v msg pm} hv hmem hpm => by
    have hw_lt₀ := (stampsLt_parseTrSignalMsg ((hvis₀ v hv).1 msg hmem) hpm).1
    dsimp only [g', sendEncGhost, setSendAddr]
    rw [isFreshSendWire_eq_false_of_stampsLt_w interp' S g₀ ts pm.wire hw_lt₀]; rfl
  have hgwf_pre : GhostWF g' vis₀ :=
    ⟨hgwf₁.1, fun w => by dsimp only [g', sendEncGhost, setSendAddr]; split; exact haddr; exact hgwf₁.2.1 w,
     fun v hv hk =>
      ⟨fun hlay ek ct msg pm hterms hpm =>
        (haddr_wire hv (by simp [hterms]) hpm).trans ((hgwf₁.2.2 v hv hk).1 hlay ek ct msg pm hterms hpm),
       fun hlay msg pm hterms hpm =>
        (haddr_wire hv (by simp [hterms]) hpm).trans ((hgwf₁.2.2 v hv hk).2 hlay msg pm hterms hpm)⟩⟩
  have hme_pre := matchesEventsM_of_gammaAgree (gamma'_setSendAddr_of_stampsLt interp' S g₁ ts addr)
    (matchesEventsM_transfer hfr hme₀ hReach_setup hwf₀.2.2.1 (Nat.le_refl _))
    hReach_setup hwf₀.2.2.1 (Nat.le_refl _)
  let s : Step := .messageEncrypt p stateIdx₀ coins.length (ts + 2)
  let v_inp : VisEntry := ⟨.pt, [randTerm ts 32], .single, none⟩
  let drs : List VisEntry :=
    if coins.length = 0 then [] else [rngEntry (randTerm (ts + 1) coins.length)]
  let v : List VisEntry := v_inp :: (drs ++ [v_send])
  have hssf' : StepsStateFaithful r (ss₀ ++ [s]) :=
    Symbolic.Swarm.CREF.stepsStateFaithful_snoc_of_isCurrentSnapshot_gen hwf₀.2.2.2
      fun _ _ _ hld => by
        simp only [s, Step.stateLoad?, Option.some.injEq, Prod.mk.injEq] at hld
        rcases hld with ⟨_, rfl, _⟩; exact hcur₀
  have hmrwf' : ModelRunWF r (ss₀ ++ [s]) :=
    ⟨hwf₀.1, hReach_setup,
      (stepsWF_append_iff ss₀ [s] (setupTrace r)).mpr
        ⟨hwf₀.2.2.1, hcur₀, ⟨hcoins_len, Or.inl rfl⟩, trivial⟩, hssf'⟩
  have hdraws : DrawsMatch interp' r S g' drs ev.coins := by
    dsimp only [drs]; by_cases hc : coins = []
    · subst hc; simp only [List.length_nil, ↓reduceIte]; exact ⟨[], by simp, List.nil_prefix, .nil⟩
    · have hcl : coins.length ≠ 0 := fun h => hc (List.eq_nil_of_length_eq_zero h)
      simp only [hcl, ↓reduceIte]
      exact ⟨[coins], by simp [hc], by simpa using hpref,
        .cons ⟨rfl, by dsimp only [rngEntry, g', ts]; simp [hcoins_γ hcl]⟩ .nil⟩
  have hrm : RunMatches interp' r S g' (runTrace r ss₀) s ev v (activeBundleIds evs_pre) :=
    ⟨rfl, congrArg some hp_ev.symm, by rw [hcmd_ev]; trivial, trivial,
      messageEncrypt_ok_of_some hst₀ hns₀, ⟨out, hexit_ev⟩, hv_eq, v_inp, drs, [v_send], rfl,
      ⟨by simp [inputKind, hcmd_ev, v_inp], congrArg (· :: []) hpt⟩,
      hdraws, houts, trivial, fun _ _ => trivial⟩
  have hgwf' : GhostWF g' (vis₀ ++ v) :=
    ⟨fun u hu hk ts' n' hn' hmem => (List.mem_append.mp hu).elim
        (hgwf_pre.1 u · hk ts' n' hn' hmem) (fun hu₁ => by
          rcases List.mem_cons.mp hu₁ with rfl | hu₂; · cases hk
          rcases List.mem_append.mp hu₂ with hud | hus
          · by_cases hc : coins.length = 0
            · simp [drs, hc] at hud
            · simp only [drs, hc, ↓reduceIte, List.mem_singleton] at hud; subst hud
              simp only [rngEntry, List.mem_singleton] at hmem
              obtain ⟨rfl, rfl⟩ := mkRand_inj hmem
              simp [g', setSendAddr, sendSigGhost, updateFreshAt_self]
          · rcases List.mem_singleton.mp hus with rfl; rw [hs_kind] at hk; cases hk),
      hgwf_pre.2.1, fun u hu hk => (List.mem_append.mp hu).elim (hgwf_pre.2.2 u · hk)
        (fun hu₁ => by
          rcases List.mem_cons.mp hu₁ with rfl | hu₂; · cases hk
          rcases List.mem_append.mp hu₂ with hud | hus
          · by_cases hc : coins.length = 0 <;> simp [drs, hc] at hud; subst hud; cases hk
          · rcases List.mem_singleton.mp hus with rfl; exact hv_wf)⟩
  have hme' : MatchesEventsM mode interp' r S g' (setupTrace r) (ss₀ ++ [s])
      (evs_pre ++ [.run ev]) (vis₀ ++ v) := by
    simpa only [List.append_nil] using
      matchesEventsM_snoc_run1 (pre := []) hme_pre (fun _ h => nomatch h) hrm
  have hδ : ∀ x ∈ [s], Base.isRecvReadStep x = false := fun x hx => by
    rw [List.mem_singleton.mp hx]; rfl
  have hnrc' := not_readCollisionCliM_of_gammaAgree_noDecrypt
    (gamma'_setSendAddr_rev_of_stampsLt interp' S g₁ ts addr) hwf₀ (Nat.le_refl _) hδ
    (not_readCollisionCliM_snoc_noDecrypt hfr hwf₀ (Nat.le_refl _) hδ
      (by rw [hcmd_ev]; intro _ _ h; cases h) hnrc₀)
  exact ⟨g', ss₀ ++ [s], vis₀ ++ v, (explainsM_iff (m := mode)).mpr ⟨hcompat', hgwf', hmrwf', hme'⟩,
    hnrc'⟩

/-! ## Schedule, Leak-Record, and Post-Send Helpers -/

private theorem pqObserve_send_exited_cases {W : PEParams} {i : Inputs} {st : PqParty}
    {pt r_coins : HwBytes} {code : Nat} {out : HwBytes} {files : DirectorySnapshot}
    (heq : Outcome.exited code out files = pqxdhExpectedOutcome W i (pqSendModel W st pt r_coins)) :
    (code = 0 ∧ ∃ st', pqSendModel W st pt r_coins = some (some (st', out)) ∧
        files = filesOf (i.files ++ encodeDir W st')) ∨
      (code = 1 ∧ out = [] ∧ pqSendModel W st pt r_coins = some none ∧ files = filesOf i.files) := by
  unfold pqxdhExpectedOutcome observe at heq
  rcases hmodel : pqSendModel W st pt r_coins with _ | (_ | ⟨st', wire⟩) <;> rw [hmodel] at heq
  · cases heq
  · simp only [Option.map_some, Option.map_none, Outcome.exited.injEq] at heq
    rcases heq with ⟨rfl, rfl, rfl⟩; exact Or.inr ⟨rfl, rfl, rfl, rfl⟩
  · simp only [Option.map_some, Outcome.exited.injEq] at heq
    rcases heq with ⟨rfl, rfl, rfl⟩; exact Or.inl ⟨rfl, st', rfl, rfl⟩

private theorem sched_send_ok_facts {evs_pre : List CliEvent} {c : CliCall} {out : HwBytes}
    {who : List Participant} {ok : Nat → Bool}
    (hsched : SchedFits (callsOf (evs_pre ++ [.run (runEventOf c (some (0, out)))])) who ok) :
    failedSend (runEventOf c (some (0, out))) = false ∧ SchedFits (callsOf evs_pre) who ok ∧
    who[(callStarts (flatEvents evs_pre)).length]? = some c.party ∧
    ok (callStarts (flatEvents evs_pre)).length = true := by
  have hfs : failedSend (runEventOf c (some (0, out))) = false :=
    Bool.eq_false_iff.mpr fun ht => ((Base.failedSend_runEventOf c 0 out).mp ht).2 rfl
  rw [Base.callsOf_append, Base.callsOf_run_call c 0 out hfs] at hsched
  simp only [decide_true] at hsched
  have hlen := Base.callStarts_flatEvents_length evs_pre
  obtain ⟨_, hwho_eq⟩ := hsched.1
  refine ⟨hfs, Base.schedFits_of_append hsched, ?_, ?_⟩
  · rw [← hwho_eq, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
      List.cons_append, hlen, List.getElem?_append_right (by simp),
      show (callsOf evs_pre).length - ((callsOf evs_pre).map Prod.fst).length = 0 by simp]; rfl
  · rw [hlen]
    exact hsched.2 (callsOf evs_pre).length c.party true
      (by rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl)

private theorem sendCoins_len_cases {interp' : ExternInterpretation}
    {pqSt c_coins coins : HwBytes} {mid : List MachineEvent} (hcoins : c_coins.length = 64)
    (hmid : (coins = [] ∧ mid = []) ∨
      (coins ≠ [] ∧ sendMidOf (sendCoinsOf interp' pqSt c_coins) = [.rng coins])) :
    coins.length = 0 ∨ coins.length = 32 ∨ coins.length = 64 := by
  rcases hmid with ⟨rfl, _⟩ | ⟨_, hmid_eq⟩
  · exact Or.inl rfl
  · rcases sendMidOf_cases (sendCoinsOf interp' pqSt c_coins) with ⟨_, h0⟩ | ⟨_, h1⟩
    · rw [h0] at hmid_eq; cases hmid_eq
    · rw [h1] at hmid_eq; injection (List.cons.inj hmid_eq).1 with hcoins_eq
      rw [← hcoins_eq, sendCoinsOf, List.length_take, hcoins]
      rcases trSendDrawSizeOf_cases interp' pqSt with h | h | h <;> (rw [h]; omega)

private theorem send_run_noInitOrRecv {r : ProtocolSetup} {c : CliCall} {peer : Address}
    {code : Nat} {out : HwBytes} (hcmd : c.cmd = .send peer) :
    ∀ ev', .run ev' ∈ [CliEvent.run (runEventOf c (some (code, out)))] →
      (∀ p d, ev'.cmd ≠ .init p d) ∧
      (ev'.party = r.alice → ∀ p out', ev'.cmd = .recv p → ev'.exit ≠ some (0, out')) := by
  intro ev' hev'; simp only [List.mem_singleton, CliEvent.run.injEq] at hev'; subst hev'
  exact ⟨fun _ _ hc => (by dsimp [runEventOf] at hc; rw [hcmd] at hc; cases hc),
    fun _ _ _ hc => (by dsimp [runEventOf] at hc; rw [hcmd] at hc; cases hc)⟩

/-! ## `send` Slot Specification -/

/-- Parametric `UASlotSendSpecM` from `XlateInvSpecM`. -/
theorem slot_send_of_xlateM {mode : UAMode} (hXInv : XlateInvSpecM mode) : UASlotSendSpecM mode := by
  intro interp P r hext hagree hwf t t_clean c i code out files accepted evs_pre
    hsim hp hcmd hbun hcoins hsb hfb hbca hsent hrec_ne hin hRel
  let interp' := interpOfParams interp P; let S := compSemOf interp' r
  have hext' := externContractsHoldCli_interpOfParams P hext
  have hb' := modelHookBridge_interpOfParams hagree
  have hReady := compSemOf_ready interp' r hwf
  let c1 := toCliCallNone c
  have hcmd1 : c1.cmd = .send (peerOf r c1.party) := hcmd
  obtain ⟨hd_eq, hrec_eq, hbca1⟩ := clean_dirs_caller_eq hwf hsim hbca hp
  have hrec_ne1 : t_clean.records r c1.party ≠ none := by
    change t_clean.records r c.party ≠ none; rwa [hrec_eq]
  have hfb1 : FilesBounded (t_clean.dirs c1.party) := hd_eq.symm ▸ hfb
  have hsent1 : t_clean.sent.length < 2 ^ 32 - 1 := hsim.sent_eq.symm ▸ hsent
  have hnext1 : ValidCall interp' r t_clean c1 := by
    refine ⟨by simpa [c1, toCliCallNone, hcmd, coinsLen] using hcoins,
      by simpa [StdinBounded, c1, toCliCallNone, hcmd] using hsb, hfb1, hbca1, ?_⟩
    dsimp only [c1, toCliCallNone]; rw [hcmd]; exact ⟨hp, rfl, rfl, hsent1, hrec_ne1⟩
  obtain ⟨st, hwf_st, hrec_st, hinvP⟩ := pqDispatch_send_party hsim.dirInv hbca1 hp hfb1
  have hgA : ∀ x g, st.session = some (x, g) → c1.party = r.alice → g.party = .A :=
    fun x g hs hpA => (hwf_st.1 x g hs).2.1.trans (hinvP.party_eq.trans (hpA ▸ partyOf_alice r))
  have hcmd' : c1.cmd = .send (partyAddress st.party.other) := by
    rw [peerOf_eq_addrE_other, ← hinvP.party_eq] at hcmd1; exact hcmd1
  let coinsVec : List.Vector (BitVec 8) 64 := ⟨c1.coins, hcoins⟩
  have hin1 : InputsFor c1 (t_clean.dirs c1.party) i := hd_eq.symm ▸ inputsFor_toCliCallNone hbun hin
  have hobs_eq := (PqModelRel.exited_iff.mp hRel).send st c1.stdin coinsVec hwf_st hsb
    (inputsEquiv_pqSendInputs (by rwa [hinvP.dir_eq] at hin1) hcmd' rfl rfl)
  have hn3 : ¬ PreKeyNoMatch r t c := fun ⟨_, ⟨_, hc⟩, _⟩ => by rw [hcmd] at hc; cases hc
  have hn1 : ¬ PreKeyNoMatch r t_clean c1 := fun ⟨_, ⟨_, hc⟩, _⟩ => by
    change c.cmd = _ at hc; rw [hcmd] at hc; cases hc
  cases hsess : st.session with
  | none => exfalso; exact hrec_ne1 (by simpa [hsess] using hrec_st)
  | some xg =>
    rcases xg with ⟨x, g_st⟩
    let rec_ := encodeRecordUnderExtras (fun _ => x) g_st
    have hleak_rec : t_clean.leakRecords r c.party = some rec_ :=
      (leakRecords_party_eq_of_cliNextCall hnext1).trans (by simpa [hsess] using hrec_st)
    have hreclen : rec_.length < 2 ^ 32 - 2 ^ 20 := by
      have hlen31 : rec_.length < 2 ^ 31 := (reachPqInvPure_of_wfPq hwf_st hsess).2.2; omega
    rcases pqObserve_send_exited_cases hobs_eq with ⟨rfl, st', hmod, rfl⟩ | ⟨rfl, rfl, _, rfl⟩
    · have hmod' : pqSendModel P st c.stdin c.coins = some (some (st', out)) := hmod
      obtain ⟨hst', hsub⟩ := pqPartyInv_of_pqSendModel hinvP hwf_st hmod'
      let files₀ := filesOf ((pqSendInputs P st c1.stdin coinsVec).files ++ encodeDir P st')
      have hscr : scrub files₀ = filesOf (encodeDir P st') :=
        scrub_filesOf_pqInputs_accept P st st' _ [] _ _
          (fun _ h => nomatch h) (fun _ h => nomatch h) hsub
      let retState := encodeRecordUnderExtras (fun _ => x)
        ((pqxdhSessionParams P).send g_st c.stdin c.coins).1
      have hrec_after : (t_clean.after r c1 0 out files₀).records r c1.party = some retState := by
        obtain ⟨_, hmap⟩ := pqSendModel_some_session_oneTime hsess hmod'
        exact (records_of_pqPartyInv (by simpa [CliTurn.after, hscr] using hst')).trans hmap
      have hlr_ok := after_leakRecords_of_send_ok hnext1 hcmd1 hrec_after
      obtain ⟨hsim', hlive_step⟩ := slot_send_ok_cli_live (files₀ := files₀) (σ_pre := flatEvents evs_pre)
        hext hagree hwf hsim hp hcmd hcoins hsb hbca hbca1 hsent1 hwf_st hsess hinvP
        hleak_rec hmod' hst' hscr hlr_ok
      let t_clean' := t_clean.after r c1 0 out files₀
      have hlr_alice : t_clean'.leakRecords r r.alice =
          if r.alice = c.party then some retState else t_clean.leakRecords r r.alice :=
        congrFun hlr_ok r.alice
      refine ⟨t_clean', accepted, hsim', fun who ok hsched hinv_pre => ?_⟩
      let ev := runEventOf c (some (0, out)); let evs := evs_pre ++ [.run ev]
      rcases hinv_pre with hcol_pre | ⟨hlive, harps_all, g₀, ss₀, vis₀, hex₀, hnrc₀⟩
      · exact Or.inl (collisionAtCliM_append _ hcol_pre)
      · by_cases hcol : CollisionAfterExplainedPrefixM mode interp' r S evs
        · exact Or.inl hcol
        · obtain ⟨hfs_false, hsched_pre, hwho_k, hok_k⟩ := sched_send_ok_facts hsched
          have hlive' : CliLiveAtCli interp' r S who ok t_clean' accepted (flatEvents evs) := by
            rw [Base.flatEvents_append, Base.flatEvents_run_call c 0 out hfs_false]
            exact hlive_step who ok hwho_k hlive hok_k
          obtain ⟨τ₀, ms₀, hex_cli₀, hnrc_cli₀, htr_eq, _, _, _⟩ :=
            hXInv hwf hReady hsched_pre hex₀ hnrc₀
          have hc₀ := explainsCli_toClean hex_cli₀ hnrc_cli₀
          obtain ⟨hrel₀, _⟩ := hlive.cutRel τ₀ ⟨g₀, ms₀, hex_cli₀, hnrc_cli₀⟩
          have hinp_ev : ev.input = c.stdin := by simp [ev, runEventOf, runInput, hcmd]
          cases hp_b : g_st.session.pendingPreKey
          · have hnpend_pure : ¬ PureRecPending rec_ := fun hp_p => by
              have := (recPending_encodeRecordX_iff hwf_st hsess).mp (recPending_iff_pureRecPending.mpr hp_p)
              rw [hp_b] at this; cases this
            have hooo₀ : SpqrOooBounded g_st.session.pqRatchetState := by
              have h0 := hrel₀.oooAll c.party rec_ hleak_rec
              rwa [pqStateOf_of_canonical_Q_pend (recordCanonical_Q_of_wfPq hwf_st hsess)] at h0
            obtain ⟨hinv₀, hbook₀, _, hrole₀⟩ := pureCRel_trRecordStateInv interp' r S who ok
              (t_clean.leakRecords r) t_clean.sent accepted τ₀ g₀ ms₀ c.party rec_ hrel₀ hc₀
              hleak_rec (singleSession_encodeRecordX_of_wfPq hwf_st hsess)
              (not_alice_and_aliceInitPending_of_not_recPending hnpend_pure)
            obtain ⟨_, rec₀, st₀, stateIdx₀, hrecBytes₀, hst₀, hcur₀, hrel_st₀, _, hcanon0,
              hks₀, _⟩ := hinv₀ c.party rec_ (by simp)
            obtain ⟨_, coins, hmid, hcoins_pref, heval⟩ :=
              snd_ret_eval_clause interp' hext' r hwf S rfl g₀ ms₀ (hcanon0 hreclen) hnpend_pure
                (sndWhisperRetOut_of_pqSendModel hb' r c.party hwf_st hsess hp_b hooo₀ hsb hcoins hmod')
            have hst_lt := traceEntriesLt_at?_st
              (traceEntriesLt_of_reachable interp' S g₀
                (_root_.DY.Libsignal.Composed.Refinement.runTraceMoves r ms₀).length
                hc₀.matched.2.1.2.2.1.1 (Nat.le_refl _)) (at?_eq_some_of_getLocalState_some hst₀)
            obtain ⟨hrel_sg, hks_sg⟩ :=
              snd_stateRel_keyShape_sendGhost (pt := c.stdin) (coins := coins) hst_lt hrel_st₀ hks₀
            obtain ⟨_, _, _, _, hmsg⟩ := heval rec₀ st₀ hrecBytes₀ hrel_sg hks_sg
              (spqrInitA2BKdf_of_getLocalState hst₀)
            have hns := ns_ne_u32Max_of_trNsBound hbook₀.2.1 hsent1 hst₀
            refine Or.inr ⟨hlive', ?_, ?_⟩
            · intro g ss vis hex hnrc
              by_cases hpA : c.party = r.alice
              · refine aliceRecordPendingInSession_of_not_pending (fun rec sess hrec hcan => ?_) ?_
                · rw [hlr_alice] at hrec; simp only [hpA.symm, ↓reduceIte, Option.some.injEq] at hrec; subst hrec
                  exact postSend_not_pending_of_model hb' hwf_st hsess hp_b hooo₀ hreclen hcoins hmod' sess hcan
                · exact aliceNotPendingOn_of_explainsM_append hwf hex hnrc
                    (fun ev' hev' =>
                      ⟨(send_run_noInitOrRecv (r := r) hcmd ev' hev').1,
                       fun ha _ hc => ((send_run_noInitOrRecv (r := r) hcmd ev' hev').2 ha _ out hc
                         (by simp only [List.mem_singleton, CliEvent.run.injEq] at hev'; subst hev'; rfl)).elim⟩)
                    fun ss₁ vis₁ hex₁ hnrc₁ =>
                      (harps_all g ss₁ vis₁ hex₁ hnrc₁ rec_ (pqSession x g_st) (hpA ▸ hleak_rec)
                        (recordCanonical_Q_of_wfPq hwf_st hsess)).2 (by simp [pqSession, hp_b])
              · exact aliceRecordPendingInSession_of_explainsM_append hwf hex hnrc
                  (send_run_noInitOrRecv hcmd) (by rw [hlr_alice]; simp [Ne.symm hpA])
                  fun ss₁ vis₁ => harps_all g ss₁ vis₁
            · have hppk₀ : pendingPreKey (runTrace r ss₀) stateIdx₀ = none := by
                by_cases hpA : c.party = r.alice
                · exact (harps_all g₀ ss₀ vis₀ hex₀ hnrc₀ rec_ (pqSession x g_st) (hpA ▸ hleak_rec)
                    (recordCanonical_Q_of_wfPq hwf_st hsess)).2 (by simp [pqSession, hp_b])
                    stateIdx₀ st₀ (hpA ▸ htr_eq ▸ hst₀) (htr_eq ▸ hcur₀)
                · have hat₀ := at?_eq_some_of_getLocalState_some hst₀
                  exact pendingPreKey_eq_none_of_initiator_false
                    (handshakeSessionValid_reachable (modelRunWF_reachable ((explainsM_iff (m := mode)).mp hex₀).2.2.1))
                    (htr_eq ▸ hat₀) (by rw [hrole₀ c.party st₀ stateIdx₀ hat₀]; exact decide_eq_false hpA)
              rw [htr_eq] at hst₀ hcur₀ hmsg; rw [← hinp_ev] at hmsg
              let ts := (runTrace r ss₀).length
              let v_send : VisEntry := ⟨.send, [encMsg st₀ coins.length ts], .whisper, none⟩
              refine explains_and_clean_snoc_encM (addr := []) (v_send := v_send) hwf hReady hex₀
                hnrc₀ rfl hcmd rfl hst₀ hcur₀ hns hcoins_pref (sendCoins_len_cases hcoins hmid)
                (Or.inl rfl) rfl
                ⟨nofun, fun _ msg pm hterms hpm => by
                  simp only [v_send, List.cons.injEq, and_true] at hterms; subst hterms
                  rw [parseTrSignalMsg_encMsg_wire hpm]
                  exact sendGhost_addr_encWire g₀ st₀ coins.length ts ev.input coins⟩
                ?_ (gamma_sendGhost_pt interp' S g₀ ts ev.input coins)
                (fun hcl => gamma_sendGhost_coins interp' S g₀ ts ev.input coins hcl)
                (by unfold OutputsMatch; dsimp only [ev, runEventOf]; rw [hcmd]; exact ⟨v_send, rfl, rfl, _, rfl, hmsg⟩)
              have hrw : runWrapped ev = false := by
                unfold runWrapped; dsimp only [ev, runEventOf]; rw [hcmd, hmsg]; rfl
              rw [hrw]; dsimp only [runEventOf]
              rw [stepView_messageEncrypt_eq (coinsLen := coins.length) hst₀ hns, hppk₀]
          · have hpend_pure : PureRecPending rec_ :=
              recPending_iff_pureRecPending.mp ((recPending_encodeRecordX_iff hwf_st hsess).mpr hp_b)
            obtain ⟨⟨hrecs₀, hbook₀, _, _⟩, _⟩ := hrel₀.clean g₀ ms₀ hc₀
            obtain ⟨hpA, hpend₀⟩ := recPending_imp_alice_pending_of_recRel interp' r S c.party rec_
              g₀ ms₀ hreclen hpend_pure (hrecs₀ c.party rec_ hleak_rec).2.2
            obtain ⟨_, _, _, _, _, hlen62, _, _⟩ := pendingRecordCanon_of_aliceInitPending interp' r S
              g₀ ms₀ rec_ hpend₀ hreclen (hrel₀.oooAll c.party rec_ hleak_rec)
            obtain ⟨sess, sc, remote, items, kpk, st₀, stateIdx₀, _, _, _, _, hrc, hscope1, hscope2,
              hget, hcur, _, _, _, _, hreg, hver, hpn, hlid, hrem, hrem_ser, hsc, hrk, hck, hidx,
              hppk, _, _, hkpk, _, hpq, _, _, _, _, _, _⟩ := hpend₀
            have hout_p := sndPendingRetOut_of_pqSendModel hb' r hwf_st hsess hp_b
              (hgA x g_st hsess hpA) hsb hcoins hmod'
            obtain ⟨hwc, coins, hmid, hpref, hev⟩ := hout_p.eval sess hrc hscope1 hscope2
              (by rw [hrem]; rfl) hlen62 hreclen
              (pqStateOf_of_canonical_Q_pend hrc ▸ hrel₀.oooAll c.party rec_ hleak_rec)
            obtain ⟨⟨newPqState, salt?, pqMsgBytes⟩, hsend⟩ := Option.isSome_iff_exists.mp
              (pureEvalSendWire_some_send_isSome _ _ _ sess (some pqHarnessAddrBytes) c.stdin coins
                (retState, out) hev)
            obtain ⟨_, hexec⟩ := pureEvalSendWire_exec_pending (cryptoOf' interp') (interpW interp')
              (spqrModelOf interp') sess (some pqHarnessAddrBytes) c.stdin coins (retState, out)
              sc remote items kpk newPqState pqMsgBytes salt? hev hver hsc hrem hppk hkpk hsend
            rw [cryptoOf'_F] at hexec; injection hexec with hstate_eq hmsg_eq
            have hrc_post := (recordCanonical_of_sendPending_step hrc hscope1 hscope2 hsc hwc hstate_eq).1
            refine Or.inr ⟨hlive', ?_, ?_⟩
            · intro g ss vis hex hnrc rec₁ sess₁ hrec₁ hcan₁
              rw [Base.activeBundleIds_append_of_no_init fun ev' hev' p' d' hc' =>
                (send_run_noInitOrRecv (r := r) hcmd ev' hev').1 p' d' hc']
              rw [hlr_alice] at hrec₁; simp only [hpA.symm, ↓reduceIte, Option.some.injEq] at hrec₁; subst hrec₁
              have hsess₁_eq := recordCanonical_Q_inj hcan₁ hrc_post; subst hsess₁_eq
              refine ⟨fun items₁ kpk₁ hp₁ hk₁ =>
                ⟨((harps_all g₀ ss₀ vis₀ hex₀ hnrc₀ rec_ sess (hpA ▸ hleak_rec) hrc).1
                    items₁ kpk₁ hp₁ hk₁).1,
                  alicePendingKeysOn_of_explainsM_append hwf hex hnrc (send_run_noInitOrRecv hcmd)
                    fun ss₁ vis₁ hex₁ hnrc₁ =>
                      ((harps_all g ss₁ vis₁ hex₁ hnrc₁ rec_ sess (hpA ▸ hleak_rec) hrc).1
                        items₁ kpk₁ hp₁ hk₁).2⟩,
                fun hp_none => by change sess.pendingPreKey = none at hp_none; rw [hppk] at hp_none; cases hp_none⟩
            · have hget_ss₀ : ((getLocalState r.alice stateIdx₀ : Traceful TRState).run
                  (runTrace r ss₀)).1 = some st₀ := htr_eq ▸ hget
              have hcur_ss₀ : isCurrentSnapshot (runTrace r ss₀) stateIdx₀ = true := htr_eq ▸ hcur
              obtain ⟨habi₀, hap_keys₀⟩ :=
                (harps_all g₀ ss₀ vis₀ hex₀ hnrc₀ rec_ sess (hpA ▸ hleak_rec) hrc).1 items kpk hppk hkpk
              obtain ⟨ek_p, ct_p, hppk_tr, hbk_p, hct_p⟩ := hap_keys₀ stateIdx₀ st₀ hget_ss₀ hcur_ss₀
              let ts := (runTrace r ss₀).length; let g' := sendPendingGhost g₀ ts c.stdin coins
              have hex₀' := (explainsM_iff (m := mode)).mp hex₀
              have hReach₀ := runSteps_reachable ss₀ hex₀'.2.2.1.2.1 hex₀'.2.2.1.2.2.1
              have htr₀ := traceEntriesLt_of_reachable interp' S g₀ ts hReach₀ (Nat.le_refl ts)
              obtain ⟨hek_lt, hct_lt0⟩ := pendingPreKey_stampsLt hReach₀ (_root_.DY.Trace.le_refl _) htr₀ hppk_tr
              have hst_lt := traceEntriesLt_at?_st htr₀ (at?_eq_some_of_getLocalState_some hget_ss₀)
              have hdhs_pk_lt := (stampsLt_dhPk_pack interp' S g₀ ts ⟨st₀.dhs⟩).mpr hst_lt.2.2.2.1
              have hgr : ∀ {u}, _root_.Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp' S g₀ ts u →
                  gamma interp' S g' u = gamma interp' S g₀ u := fun hu => gamma_sendPendingGhost_of_stampsLt hu
              have hlid' : sess.state.localIdentity.serialize = gamma interp' S g' st₀.myIk := by
                rw [hgr hst_lt.1]; exact hlid
              have hbk' : items.baseKey.serialize = ecKey (gamma interp' S g' ek_p) := by
                rw [hgr hek_lt]; exact hbk_p
              have hct_ser' : kpk.ciphertext = kyberKey (gamma interp' S g' ct_p) := by
                rw [hgr hct_lt0]; exact hct_p
              set F := sha256CompressFunction interp'
              set mk := (sc.chainKey.messageKeys F).generateKeys F salt?
              set innerMsg := SignalMessage.new F protoSignalCodec 4#8 mk.macKey
                (some pqHarnessAddrBytes) sc.ratchetKey.publicKey sc.chainKey.index
                sess.state.previousCounter ((interpW interp').enc mk.cipherKey mk.iv c.stdin)
                sess.state.localIdentity remote pqMsgBytes
              obtain ⟨hct_lt, hinner_lt⟩ := psm_field_lengths_lt_of_wire_lt r.regIdA
                items.preKeyId items.signedPreKeyId kpk.preKeyId kpk.ciphertext
                items.baseKey sess.state.localIdentity innerMsg (by rw [← hreg, ← hmsg_eq]; exact hout_p.msg_lt)
              have hinner_eq := innerMsg_serialized_eq_gamma_encMsg interp' r hext'.1 g₀ ts
                c.stdin coins st₀ sc sess.state.localIdentity remote sess.state.previousCounter
                newPqState pqMsgBytes salt? (spqrInitA2BKdf_of_getLocalState hget)
                (by rw [hgr hst_lt.2.2.2.2.2.1] at *; exact hpq ▸ hsend)
                hidx hpn (by rw [hgr hst_lt.2.2.2.2.1]; exact hck)
                (hrk.trans (hgr hdhs_pk_lt).symm) hlid' (by rw [hgr hst_lt.2.1]; exact hrem_ser) hinner_lt
              have hcompat_g' : GhostAndSemMatchSetup interp' r S g' := by
                have hc := (matchedPrefix_sendPendingGhost hc₀.matched c.stdin coins).1; rwa [htr_eq] at hc
              have hpub_a : gamma interp' S g' st₀.myIk = ecKey (pubBytes interp' (secretBytes r 0)) := by
                rw [alice_myIk_of_getLocalState hwf.1 hc₀.matched.2.1 hget, gamma_serializedIk,
                  (gamma_setupPublic_0_2_6 interp' r S g' hcompat_g' hwf.1).1]
              have hwire_eq := preKeySignalMessage_serialized_eq_preKeyWire
                r.regIdA items.preKeyId items.signedPreKeyId kpk.preKeyId
                (gamma interp' S g' ek_p) (gamma interp' S g' ct_p) items.baseKey
                sess.state.localIdentity (ecKey (pubBytes interp' (secretBytes r 0))) innerMsg
                hbk' (hlid'.trans hpub_a) (by rw [← hct_ser']; exact hct_lt) hinner_lt
              have hsend_match : SendMatches interp' r S g' (activeBundleIds evs_pre) out
                  [ek_p, ct_p, encMsg st₀ coins.length ts] := by
                rw [habi₀, hmsg_eq, hreg, hct_ser', hwire_eq, hinner_eq.2.2]
                exact sendMatches_of_preKeyWire_comp interp' r S g' items.preKeyId
                  items.signedPreKeyId kpk.preKeyId ek_p ct_p (encMsg st₀ coins.length ts)
              dsimp only [g', ts] at hsend_match; rw [← hinp_ev] at hsend_match
              have haddr_eq : pqHarnessAddrBytes = serializeAddresses ⟨aliceUuid, 1⟩ ⟨bobUuid, 1⟩ := by
                have ha : aliceUuid.toList = "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b".toList := rfl
                have hb : bobUuid.toList = "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6".toList := rfl
                unfold serializeAddresses _root_.DY.Libsignal.Composed.Refinement.Cli.serializeAddress
                  _root_.DY.Libsignal.Composed.Refinement.Cli.parseUuidBytes
                dsimp only; rw [ha, hb]; simp only [String.toList]; decide +kernel
              let v_send : VisEntry := ⟨.send, [ek_p, ct_p, encMsg st₀ coins.length ts], .preKeySend, none⟩
              refine explains_and_clean_snoc_encM (addr := pqHarnessAddrBytes) (v_send := v_send)
                hwf hReady hex₀ hnrc₀ hpA hcmd rfl hget_ss₀ hcur_ss₀
                (ns_ne_u32Max_of_trNsBound hbook₀.2.1 hsent1 hget) hpref
                (sendCoins_len_cases hcoins hmid) (Or.inr haddr_eq) rfl
                ⟨fun _ _ _ msg pm hterms hpm => by
                  simp only [v_send, List.cons.injEq, and_true] at hterms; rcases hterms with ⟨_, _, rfl⟩
                  rw [parseTrSignalMsg_encMsg_wire hpm]
                  exact (sendPendingGhost_addr_encWire g₀ st₀ coins.length ts ev.input coins).trans
                    haddr_eq, nofun⟩
                ?_ (gamma_sendPendingGhost_pt interp' S g₀ ts ev.input coins)
                (fun hcl => gamma_sendPendingGhost_coins interp' S g₀ ts ev.input coins hcl)
                (by unfold OutputsMatch; dsimp only [ev, runEventOf]; rw [hcmd]; exact ⟨v_send, rfl, rfl, hsend_match⟩)
              have hrw : runWrapped ev = true := by
                obtain ⟨_, _, _, _, hout⟩ := hsend_match
                unfold runWrapped; dsimp only [ev, runEventOf]; rw [hcmd, hout]; rfl
              rw [hrw, stepView_messageEncrypt_eq (coinsLen := coins.length) hget_ss₀
                (ns_ne_u32Max_of_trNsBound hbook₀.2.1 hsent1 hget), hppk_tr]
    · let files₁ := filesOf (pqSendInputs P st c1.stdin coinsVec).files
      have hscr : scrub files₁ = t_clean.dirs c1.party := by
        rw [hinvP.dir_eq]
        exact scrub_filesOf_pqInputs_reject P st _ [] _ _ (fun _ h => nomatch h) (fun _ h => nomatch h)
      have hdirs_eq : ∀ q, (t_clean.after r c1 1 [] files₁).dirs q = t_clean.dirs q := fun q => by
        by_cases hq : q = c1.party <;> simp [CliTurn.after, hq, hscr]
      have hlr_fail := after_leakRecords_of_send_fail hcmd1
        (by simp [CliTurn.records, hdirs_eq c1.party] :
          (t_clean.after r c1 1 [] files₁).records r c1.party = t_clean.records r c1.party)
      refine ⟨t_clean.after r c1 1 [] files₁, accepted,
        pqTurnSim1A_caller_after hwf hsim hbca hp hn3 hn1 (pqDirInv_after_reject (out := []) hsim.dirInv hscr),
        fun who ok _ hinv_pre => ?_⟩
      let ev := runEventOf c (some (1, []))
      rcases hinv_pre with hcol_pre | ⟨hlive, harps_all, g₀, ss₀, vis₀, hex₀, hnrc₀⟩
      · exact Or.inl (collisionAtCliM_append _ hcol_pre)
      · have hfs : failedSend ev = true :=
          (Base.failedSend_runEventOf c 1 []).mpr ⟨⟨peerOf r c.party, hcmd⟩, by decide⟩
        have hrej : RunRejected ev := fun _ h => by simp [ev, runEventOf] at h
        refine Or.inr ⟨?_, fun g ss vis hex hnrc =>
            aliceRecordPendingInSession_of_explainsM_append hwf hex hnrc
              (send_run_noInitOrRecv hcmd) (congrFun hlr_fail r.alice) (fun ss₁ vis₁ => harps_all g ss₁ vis₁),
          g₀, ss₀, vis₀, explainsM_snoc_rejected hrej hex₀,
          SlotRpkPromAux.not_readCollisionCliM_snoc_rejected hrej hnrc₀⟩
        rw [Base.flatEvents_append, Base.flatEvents_run_failedSend hfs, List.append_nil]
        exact ⟨hlive.noAdjRng, hlive.witness, fun τ' hinh => by
          rw [hlr_fail, show (t_clean.after r c1 1 [] files₁).sent = t_clean.sent by simp [CliTurn.after],
            show (t_clean.after r c1 1 [] files₁).opkUsed r = t_clean.opkUsed r by
              simp only [CliTurn.opkUsed, hdirs_eq r.bob]]
          exact hlive.cutRel τ' hinh⟩

/-- `UASlotSendSpec` parameterized by `XlateInvSpec`. -/
theorem slot_send_of_xlate (hXInv : XlateInvSpec) : UASlotSendSpec :=
  slot_send_of_xlateM (mode := .classical) hXInv

end Symbolic.Proofs.Swarm.UA.SendCore
