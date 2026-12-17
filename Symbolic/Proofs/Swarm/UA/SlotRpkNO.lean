/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.UA.Core.VariantDefs
public import Symbolic.Proofs.Swarm.UA.Defs
import Batteries.Data.UInt
import DY.Trace.Basic
import DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import Symbolic.Proofs.Refinement.Composed.Cli.Model
import Symbolic.Proofs.Refinement.Composed.Cli.ParD3PureGates
import Symbolic.Proofs.Refinement.Composed.Cli.ParD3RpkSlot
import Symbolic.Proofs.Refinement.Composed.Cli.Transfer
import Symbolic.Proofs.SpecLemmas.Refinement.Composed.ModelTraces
import Symbolic.Proofs.Swarm.CREF.BobRecBaseKeyStart
import Symbolic.Proofs.Swarm.CREF.CBadG2.StampsReachBob
import Symbolic.Proofs.Swarm.CREF.Cli.DirStepAux
import Symbolic.Proofs.Swarm.CREF.Cli.DirStepBridge
import Symbolic.Proofs.Swarm.CREF.Cli.ModelRel
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptRecRelPure
import Symbolic.Proofs.Swarm.CREF.SendWire.WhisperPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.DecCryptoAPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SkippedFreshPure
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.RecvPrekeyNewAccept
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.RecvPrekeyNewBridge
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.RecvPrekeyNewTieBundle
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.RecvPrekeyOverModel
import Symbolic.Proofs.Swarm.CREF.Cli.TopSlotsSend
import Symbolic.Proofs.Swarm.CREF.Cli.World.TurnPure
import Symbolic.Proofs.Swarm.CREF.SendWire.WhisperPureA
import Symbolic.Proofs.Swarm.CREF.Initiate.EntryPure
import Symbolic.Proofs.Swarm.CREF.ModelBridge
import Symbolic.Proofs.Swarm.CREF.ModelMono
import Symbolic.Proofs.Swarm.CREF.ModelSplit
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptBobHistPure
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptExplainPureA
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptRecCanonPure
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptRecRelT1Pure
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptRecSizePure
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptRelPureA
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.ExplainOKPure
import Symbolic.Proofs.Swarm.CREF.Stage1Kyber
import Symbolic.Proofs.Swarm.CREF.TR.FreshSigmaHead
import Symbolic.Proofs.Swarm.CREF.TR.G1.G1RepPtAtomsTR
import Symbolic.Proofs.Swarm.CREF.TR.PQLeak
import Symbolic.Proofs.Swarm.Coinsplit.Lift.Defs
import Symbolic.Proofs.Swarm.Coinsplit.Lift.SlotCommonBase
import Symbolic.Proofs.Swarm.Coinsplit.Probe.P3SuffixExcuses
import Symbolic.Proofs.Swarm.Leaves.IC13_Stage1Kyber
import Symbolic.Proofs.Swarm.UA.BI.Step
import Symbolic.Proofs.Swarm.UA.Base
import Symbolic.Proofs.Swarm.UA.SlotInitTransfer
import Symbolic.Proofs.Swarm.UA.SlotRpkPromAux
import Symbolic.Proofs.Swarm.UA.XlateInv
import Symbolic.Proofs.Swarm.UA.XlateSteps

/-!
# Bob Non-Promote Pre-Key Receive Slot

Proves `slot_rpk_no_ua_of_xlateM` (parameterized by `UAMode`) and its classical instantiation
`slot_rpk_no_ua`, showing that Bob's non-promote pre-key `recv` slot (fresh pre-key session
creation, `PreKeyNoMatch` overwrite, and nonzero-exit rejections) preserves `PqTurnSim1A` and
`UAInvM`/`UAInv`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Swarm.UA.SlotRpkNO

cref_hide_foreign_instances
cref_open

open CryptoProofLib.Refinement (ExternInterpretation)
open _root_.DY (Bytes Participant ExecTrace)
open _root_.DY.Libsignal (HwBytes)
open _root_.DY.Libsignal.HwEvents (MachineEvent CliEvent StateAndMessage)
open _root_.DY.Libsignal.Composed (reachability)
open _root_.DY.Libsignal.Composed.Refinement
open _root_.DY.Libsignal.Composed.Refinement.Cli
open _root_.DY.Libsignal.Composed.Refinement.Cli.ParD3
open _root_.DY.Libsignal.PQXDH (BobKeyHandles PreKeyMsgHandles BobHandshakeOut)
open _root_.DY.Libsignal.TripleRatchet (TRSignalMsg RecvChain parseTrSignalMsg consumeMessageKey
  computeMac trMsgKeys messageVersion)
open _root_.DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (GhostState SignalMessage)
open CryptoVerification.E2E (PEParams PreKeyMessageFields RecordExtras ResponderPreKeySecrets
  UnreachedPqxdhPrimitives djbKey encodeRecordUnderExtras preKeyStoreEventsBytes wirePrekey
  wireWhisper)
open CryptoVerification.E2E.Record (encodeRecord)
open CryptoVerification.SignalSession (PqParty PqSessionMatches PqxdhPartyInSpecDomain encodeDir
  filesOf markKyberUsed partyAddress pqRecvInputs pqRecvPrekeyModel pqRecvWhisperModel preKeysNamedBy
  removeOpk)
open Symbolic.Swarm.COMPOSED.CompTrace (NetE RndE)
open Symbolic.Swarm.CREF (ActorAgrees ActorIn BobRecordBaseKeyInAccepted BobRecordBaseKeyInSession
  BobRuns BobStartBy BobStartOk CBadSigmaFrame CBook COooAll COpkRelC DecryptBy DeltaFaithful OpkSel
  PureBobKyberNone PureCRel RpkRecRel Runs SemReady StOpt XplBlock actorIn_of_vis_ne_nil
  b5_attackerSend_next b5_attackerSend_reachable b5_bobStart_next bks_bobStart bobChain bobKeys
  bobKeysOf bobKeys_unpack bobOpkPk_eq bobOut bobRatchetedSt bobStartTr cBadSigmaFrame_updateFreshAt
  cOOO_step_update callStarts_append cbadG2_gammaAgree_of_sigmaFrame cbadG2_gamma_eq
  compSemOf compSemOf_ready exposures_nil_of_not_leakKind forall₂_append_split
  matchedPrefix_prefix_reachable matchedPrefix_split moveActor opkUsedB_append_rnd_net pureTrSlots
  rpkR_finalSt rpkT_bobStart_block rpkT_tie_baseKey runTrace_le_append trEntry visActorsFrom
  visActorsFrom_append vis_ne_nil_of_forall₂ xplInv_rpk xpl_accept_by xpl_exposures_kind
  xpl_forall₂_mem_left xpl_head_entry xpl_kind_of_matches xpl_oneMove xpl_recvHeadKind xpl_vis_eq)
open Symbolic.Swarm.CREF.TR (PureTRRecordCanon PureTRRecordStateInv TRKeyShape at?_append_eq
  at?_append_of_lt at?_append_self bobSaltSeed bobSaltSeed_gamma computeMacBytes ekBytes
  gamma_computeMac gamma_hmac gamma_serializedIk gamma_setupPublic_0_2_6 gamma_trMsgKeys_cipherKey
  gamma_trMsgKeys_iv gamma_trMsgKeys_macKey length_hmacWith normPendingS recordBytes_injective
  rep_ek_ct_gamma sendsFit_append setupPublic_eq setupSecret_eq setupTrace_eq setupTrace_reachable
  setupTrace_state_entries)
open Symbolic.Swarm.CREF.CliPure.TR.CHistStep (CHist)
open Symbolic.Swarm.CREF.TR.FreshSigma (preKeyRepresentations_updateFreshAt_of_traceEntriesLt
  traceEntriesLt_of_reachable updateFreshAt updateFreshAt_self)
open Symbolic.Swarm.CREF.TR.G1 (g1_rep_ptAtoms_tr)
open Symbolic.Swarm.CREF.CliPure.TR.Pure (lenField_length_le)
open Symbolic.Swarm.CREF.MacInv (not_kyberMismatchOn_of_noBobStartCollision runTrace_at?_9
  runTrace_at?_13 runTrace_at?_24)
open Symbolic.Swarm.CREF.Sanitize (callCount_of_forall₂
  callCount_take_lt_of_sanitizeMoves_prekeyPath? preKeyRepresentations_sanitizeMoves
  runTrace_sanitizeMoves runVis_sanitizeMoves sanitizeMoves)
open Symbolic.Swarm.CREF.Stage1Kyber (kyberMismatchOn_congr_ct)
open Symbolic.Swarm.CREF.CliPure (EvE RecvAcceptContractPure RpkAcceptBin RpkAcceptHypsPure StE
  b2_encodeRecord_ne_nil b2_quietPost b2_quietPre bobAgreement_of_not_implicitReject bobKeyHandlesOf
  bobSaltSeed_some_of_not_implicitReject callStarts_map_rng cbadG2_cleanBy_transfer
  cbadG2_not_kyberMismatchOn_transfer coinSplit_callStarts_length_eq
  leakRecords_eq_records_of_bobOff_false newRandoms_bobStartTr preKeyRepresentations_mono_append
  pureStripPrev receivedPlaintext_bobStartTr recvPrekey_accept_record rpkA2_blockAccept
  rpkA2_blockHead rpkA2_blockShape rpkA2_frame rpkA2_nsBound rpkA2_sentBodies rpkBH_cHist_bobStart
  rpkBH_senderRatchetKey_len_notLow rpkR_pureTieRec_reduce rpkRel_getMessageSentAt_of_at?
  rpkRel_invisible_nil rpkRel_moveActor_eq_party rpkRel_sanitize_clean rpkT1_glue_of_rep
  rpkT1_of_glue rpkT1_rng_eq rpk_accept_cOpk rpk_accept_sendsFit rpk_at?_some_of_le
  rpk_bobStartCollision_sanitizeMoves rpk_bobStart_of_exactRep_pqSalt_at
  rpk_bobTrialGuard_of_contract rpk_clean_reject rpk_clean_snoc_bobStart
  rpk_deltaFaithful_of_roleFaithful rpk_exactRep_of_not_bobStartCollision
  rpk_getMessageSentAt_of_at? rpk_noDecrypt_of_pathFaithful rpk_notSpqrMacHyp
  rpk_not_kyberMismatchOn_of_clean rpk_peer_eq_of_peerFaithful rpk_pureCRecRelH_mono
  rpk_rep_of_readFaithful rpk_reps_nonempty_of_contract rpk_roleSnapshots_accept rpk_seedAkHyp
  rpk_setupPublic_8 rpk_skipped_fresh scrub_sessionPathOf vis_bobStart
  x25519LowOrder_false_of_gamma_notLow)
open Symbolic.Swarm.CREF.CliPure.AcceptD (AcceptTieD newOoo_of_acceptTieD recCanon_of_acceptTieD)
open Symbolic.Swarm.CREF.CliPure.RpkCli.XplQuiet (quiet_bobDoneBaseKeys quiet_cHist
  quiet_pureCRecRel)
open Symbolic.Swarm.CREF.Cli (PqBobInv PqDirInv PqPartyInv Xof exited_eq_pqObserve_iff
  externContractsHoldCli_interpOfParams hmacFnOf_interpOfParams interpOfParams
  keyToBytes32_bytesToKey32 mlkemOf_interpOfParams modelAgree_interpOfParams
  observedExcept_exited_iff opkUsed_eq_of_pqBobInv_oneTime_eq opkUsed_of_pqPartyInv
  pqPartyInv_alice_accepted_iff pqPartyInv_of_pqRecvPrekeyModel_fresh records_of_pqPartyInv
  scrub_agreeExcept_pqInputs_accept scrub_filesOf_pqInputs_accept sessionPathOf_eq_sessionFile
  wfPq_of_pqPartyInv)
open Symbolic.Swarm.CREF.Cli.Slots (coinSplit_rpkNew_accept coins_ne_nil_of_len_32
  pqPartyInv_bob_keysFor_inv pqPartyInv_bob_markKyberUsed_inv pqRecvPrekeyModel_none_ok_inv
  rpkModelHookBridge_interpOfParams rpkNew_accept_tie_bundle rpkNew_preKeyFieldsOf wfPq_clear_session)
open Symbolic.Swarm.Coinsplit.S1 (callStarts_eq_of_coinSplit coinSplit_triple_rng_inv
  noAdjRng_append_triple_rng)
open Symbolic.Swarm.Coinsplit.Lift (CliLiveAtCli GoodStepCut explainsCli_toClean)
open Symbolic.Swarm.Coinsplit.Lift.L02 (outcomeFaithfulCli_of_goodExit0Cut)
open Symbolic.Proofs.Swarm.Coinsplit.Lift.SlotCommonBase (explainsCli_clean_split_recv)
open Symbolic.Proofs.Swarm.UA.Defs (UASlotRpkNOSpec SchedFits callsOf flatEvents UAMode
  MatchesEventsM ExplainsM ReadCollisionCliM PreKeyStartCollidesOrRejectsM
  CollisionAfterExplainedPrefixM UASlotRpkNOSpecM XlateInvSpecM XlateExcPSpecM UAInvM)
open Symbolic.Proofs.Swarm.UA.Core.VariantDefs (explainsM_iff preKeyExcM_iff
  collisionAtCliM_append collisionAfterM_iff nextEventCollidesM_iff)
open Symbolic.Proofs.Swarm.UA.SlotInitTransfer (runSteps_le runSteps_reachable stepsWF_append_iff
  stepsStateFaithful_append_noLoad matchesEventsM_snoc_run1 matchesEventsM_visStampsLt
  ghostWF_transfer matchesEventsM_transfer bobDoneBaseKeys_stampsLt)
open Symbolic.Proofs.Swarm.UA.SlotRpkPromAux (schedFits_recv_call knownBaseKey_iff_on
  not_readCollisionCliM_snoc_noDecrypt_any aliceRecordPendingInSession_bob_recvM
  bob_recv_setup bob_recv_ua_reject_step)
open Symbolic.Proofs.Swarm.UA.BI.Step (stepIn_ok stepIn_next)
open Symbolic.Proofs.Swarm.UA.XlateSteps (preKeyRepresentations_eq bobStartCollision_iff
  network_preCond stepIn_pre bytesMatchEntry_of_eventMatchesEntry)

/-! ## Cut Pinning and Pure `PureCRel` Preservation -/

private theorem recv_accept_blk_eq {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {sent accepted : List HwBytes}
    {τ_pre blk' : List MachineEvent} {b d pt : HwBytes} {pf : PreKeyFields}
    {g : Ghost} {ms₀ δ : List Move}
    (hparse : parsePreKeyWire b = some pf) (hd_len : d.length = 32)
    (hfresh : ∀ q, parsePreKeyWire b = some q → q.baseKey.take 33 ∉ accepted)
    (hwho : who[(callStarts τ_pre).length]? = some r.bob)
    (hbook : CBook interp r S g ms₀ sent accepted τ_pre)
    (hcs_blk : CoinSplit [.recv b, .rng d, .accept pt] blk')
    (hB : XplBlock interp r S who g ms₀ δ τ_pre blk') (hrf : RoleFaithful r who (ms₀ ++ δ))
    (hpath : PathFaithful interp r S g (ms₀ ++ δ) (τ_pre ++ blk'))
    (hrng : RngLengthsFaithfulCli interp r S g (ms₀ ++ δ)) :
    blk' = [.recv b, .rng d, .accept pt] := by
  obtain ⟨pieces, _, _, rfl⟩ :=
    coinSplit_triple_rng_inv (by simp [eventKind]) (by simp [eventKind]) hcs_blk
  set blk₀ : List MachineEvent := .recv b :: (pieces.map MachineEvent.rng ++ [.accept pt])
  have htail : ∀ e ∈ blk₀.tail, eventKind e ≠ .recv ∧ eventKind e ≠ .pt ∧ eventKind e ≠ .leak := by
    intro e he
    simp only [blk₀, List.tail_cons, List.mem_append, List.mem_map, List.mem_singleton] at he
    rcases he with ⟨_, _, rfl⟩ | rfl <;> simp [eventKind]
  obtain ⟨pre, m, post, rfl, hpre, ⟨_, ha, hm⟩, hpost⟩ :=
    xpl_oneMove hB (by simp [blk₀, eventKind]) (List.cons_ne_nil _ _) htail
  obtain ⟨hpreV, hpreA⟩ := rpkRel_invisible_nil pre (runTraceMoves r ms₀) hpre
  obtain ⟨_, hpostA⟩ := rpkRel_invisible_nil post _ hpost
  obtain ⟨v₀, hv₀, hvk₀, _⟩ := xpl_head_entry hm (e := .recv b) rfl
  have hrk := xpl_recvHeadKind m _ hv₀ hvk₀
  have hi : (ms₀ ++ (pre ++ m :: post))[ms₀.length + pre.length]? = some m := by
    rw [← List.append_assoc, List.getElem?_append_right (by simp)]; simp
  have htake : (ms₀ ++ (pre ++ m :: post)).take (ms₀.length + pre.length) = ms₀ ++ pre := by
    rw [← List.append_assoc]; exact List.take_left' (by simp)
  have hcc : callCount (runVis r ((ms₀ ++ (pre ++ m :: post)).take (ms₀.length + pre.length))) =
      (callStarts τ_pre).length := by
    rw [htake, Symbolic.Swarm.CREF.TR.runVis_append, hpreV, List.append_nil]
    exact callCount_of_forall₂ hB.pre.2.2.2.2.2
  have hf : DeltaFaithful r.bob (runTraceMoves r ms₀) (pre ++ m :: post) := fun a ha => by
    rw [visActorsFrom_append, hpreA, List.nil_append] at ha
    simp only [visActorsFrom, hpostA, List.append_nil] at ha
    rw [List.eq_of_mem_replicate ha, rpkRel_moveActor_eq_party hrk]
    rcases hp : m.party? with _ | p
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (by have h := hrf (ms₀.length + pre.length) m p hi hp; rw [hcc, hwho] at h; exact h.symm))
  obtain ⟨w_acc, hw_acc, hew_acc⟩ := xpl_forall₂_mem_left hm (.accept pt) (by simp [blk₀])
  have hwk_acc : w_acc.kind = .accept := by rw [xpl_kind_of_matches hew_acc]; rfl
  have hnodec : ¬ DecryptBy r.bob m := by
    intro hdec
    have hcall : (callStarts (τ_pre ++ blk₀))[
        callCount (runVis r ((ms₀ ++ (pre ++ m :: post)).take (ms₀.length + pre.length)))]? =
        some (.recv b) := by
      have hcs_blk₀ : callStarts blk₀ = [.recv b] := by
        change callStarts ([MachineEvent.recv b] ++ (pieces.map MachineEvent.rng ++ [.accept pt])) = [.recv b]
        rw [Symbolic.Swarm.CREF.callStarts_append, Symbolic.Swarm.CREF.callStarts_append, callStarts_map_rng]; rfl
      rw [hcc, Symbolic.Swarm.CREF.callStarts_append, hcs_blk₀,
        List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero]
    have hnot_true : m.prekeyPath? ≠ some true := fun hpath_m => by
      obtain ⟨ek, hek, heq⟩ := (hpath (ms₀.length + pre.length) m true b pf hi hpath_m hcall hparse).1 rfl
      rw [htake, quiet_bobDoneBaseKeys (b2_quietPre hpre)] at hek
      exact hfresh pf hparse (heq ▸ hbook.2.2.2 ek hek)
    cases m with
    | decrypt _ si mi _ _ wrapped | decryptSkipped _ si mi _ _ _ wrapped =>
      cases wrapped
      · dsimp only [Move.vis] at hv₀ hm
        rcases hmsg : (runMoves pre (runTraceMoves r ms₀)).1.getMessageSentAt mi with _ | raw
        · rcases List.mem_append.1 hv₀ with hv_d | hv_d
          · simp only [decVis, hmsg, Option.map_none, Option.toList_none, List.nil_append,
              List.mem_append, List.mem_map] at hv_d
            rcases hv_d with ⟨_, _, rfl⟩ | hv_d
            · cases hvk₀
            · simp at hv_d; obtain ⟨_, _, rfl⟩ := hv_d; cases hvk₀
          · rw [xpl_exposures_kind hv_d] at hvk₀; cases hvk₀
        · simp only [blk₀, decVis, hmsg, Option.map_some, Option.toList_some, List.cons_append] at hm
          cases hm with
          | cons hme _ =>
            obtain ⟨t, _, hb⟩ := hme.2
            change b = wireWhisperTag :: gamma interp S g t at hb; rw [hb] at hparse
            simp [parsePreKeyWire, wireWhisperTag, PQXDH.Refinement.wirePrekeyTag] at hparse
      · exact hnot_true rfl
    | _ => exact False.elim hdec
  have hbs := (xpl_accept_by m _ hw_acc hwk_acc (actorIn_of_vis_ne_nil hf (vis_ne_nil_of_forall₂ hm (List.cons_ne_nil _ _)))).resolve_right hnodec
  cases m with
  | bobStart pB a kh regA mh pqIdx spqrMsgIdx shown =>
    rw [(Symbolic.Swarm.CREF.TR.runTrace_append r ms₀ pre).symm] at ha hm hv₀
    have hrng_m := (htake ▸ hrng (ms₀.length + pre.length) _ hi)
      (List.any_eq_true.mpr ⟨v₀, hv₀, by rw [hvk₀]; rfl⟩)
    exact (Symbolic.Swarm.Coinsplit.P3.accepted_recv_blk_dichotomy_of_rngLengths hd_len hrng_m rfl
      ha (exposures_nil_of_not_leakKind (m := .bobStart pB a kh regA mh pqIdx spqrMsgIdx shown) rfl
        (fun h => nomatch h)) hcs_blk hm).2 ⟨pB, a, kh, regA, mh, pqIdx, spqrMsgIdx, shown, rfl⟩
  | _ => exact False.elim hbs

private theorem rpk_accept_cRel_of_not_kyberMismatch {interpretation : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool}
    {records : Participant → Option HwBytes} {sent accepted : List HwBytes} {opkUsed : Bool}
    {acc : List MachineEvent} {b : HwBytes} {sm : StateAndMessage} {pf : PreKeyFields}
    {d ct_wire pt : HwBytes} (hext : ExternContractsHoldCli interpretation)
    (hwf : ProtocolSetupWF r) (hSeq : S = compSemOf interpretation r)
    (hA : RpkAcceptHypsPure interpretation r S who ok records sent accepted opkUsed acc b sm pf d
      ct_wire pt)
    (hBin : RpkAcceptBin pf sm) (hTie : AcceptTieD interpretation r pf d pt sm) :
    PureCRel interpretation r S who ok (fun q => if q = r.bob then some sm.state else records q)
      sent (accepted ++ [pf.baseKey.take 33]) (acc ++ [.recv b, .rng d, .accept pt]) := by
  have hrel := hA.ready.2.1
  have hlenA : (pf.baseKey.take 33).length = 33 := by
    have h := hA.contract.baseKey_ok.1; simp only [List.length_drop] at h; omega
  obtain ⟨st'_rec, f248, regIdB, hscope, hinv, hclamp, hsm_rec⟩ := hBin.record
  obtain ⟨rr₀, hN₀, _, hcur₀, -, hkyb₀⟩ := recvPrekey_accept_record hscope hinv hlenA hclamp hsm_rec
  have hfields : ∀ {rr : RecordRec}, sm.state = recordBytes rr →
      rr.current.aliceBaseKey = pf.baseKey.take 33 ∧ rr.current.pendingKyberPreKey = none := by
    intro rr hrr
    have hcur : normPendingS rr.current = normPendingS rr₀.current :=
      congrArg RecordRec.current (recordBytes_injective (hN₀.symm.trans hrr).symm)
    have hbk : rr.current.aliceBaseKey = rr₀.current.aliceBaseKey := by
      simpa [normPendingS] using congrArg SessionRec.aliceBaseKey hcur
    have hkyb : (rr.current.pendingKyberPreKey.map fun p => (p.1 ++ p.2, ([] : HwBytes))) = none := by
      have h := congrArg SessionRec.pendingKyberPreKey hcur
      simp only [normPendingS] at h; rw [h, hkyb₀]; rfl
    refine ⟨hbk.trans (by rw [hcur₀]; rfl), ?_⟩
    cases hk : rr.current.pendingKyberPreKey <;> simp [hk] at hkyb ⊢
  obtain ⟨hlen0, hlow0⟩ := rpkBH_senderRatchetKey_len_notLow hext.1 hTie
  refine ⟨cOOO_step_update hrel.oooAll (newOoo_of_acceptTieD hext.1 hwf hA.contract.baseKey_ok.1 hTie),
    sendsFit_append hrel.sendsFit (rpk_accept_sendsFit b d pt),
    fun rr hrr => by
      simp only [↓reduceIte, Option.some.injEq] at hrr
      rw [(hfields hrr).1]; exact List.mem_append_right _ (List.mem_singleton_self _),
    fun rr hrr => by simp only [↓reduceIte, Option.some.injEq] at hrr; exact (hfields hrr).2,
    fun g ms hc => ?_⟩
  have hmp := hc.matched
  obtain ⟨ms₀, δ, rfl, hpre₀, hmatch⟩ :=
    matchedPrefix_split hmp (rpkA2_blockHead b d pt) (matchedPrefix_prefix_reachable hmp)
  obtain ⟨⟨hrecs₀, ⟨hs₀, hns₀, ha1₀, ha2₀⟩, hch₀, hrole₀⟩, -⟩ :=
    hrel.clean g ms₀ (clean_prefix hpre₀.2.2.2.2.2.length_eq hc)
  have hB : XplBlock interpretation r S who g ms₀ δ acc [.recv b, .rng d, .accept pt] :=
    ⟨hpre₀, hmp.2.1, hmatch⟩
  have hdf := rpk_deltaFaithful_of_roleFaithful rfl hB hmp.2.2.1 hA.who_cs
  have hrole' := rpk_roleSnapshots_accept hwf hB hdf hrole₀
  obtain ⟨pre, m, post, rfl, hpre, ⟨_, _, hacc⟩, hpost⟩ := xplInv_rpk hB hdf (rpkA2_blockShape b d pt)
  have hbs : BobStartBy r.bob m := (hacc (rpkA2_blockAccept b d pt)).resolve_right
    (rpk_noDecrypt_of_pathFaithful hA.contract.parse hA.fresh hB hpre hpost
      hmp.2.2.2.1 ⟨hs₀, hns₀, ha1₀, ha2₀⟩)
  cases m with
  | bobStart pB a kh regA mh pqIdx spqrMsgIdx shown =>
    have hpB : pB = r.bob := hbs; subst hpB
    have ha : a = r.alice := rpk_peer_eq_of_peerFaithful hmp.2.1.2.2.2.2.2.1; subst ha
    obtain ⟨_, ⟨w⟩⟩ := rpkT_bobStart_block hB hpre
    have hG := rpkT1_glue_of_rep hext.1 hwf hSeq hA.contract.parse hA.contract.d_len
      hA.contract.opk_ok hB hpre w
      (rpk_not_kyberMismatchOn_of_clean hB hpre hpost w hA.contract.parse hc.not_readCollision)
      (rpk_rep_of_readFaithful hB hpre hpost w hmp.2.2.2.2.1)
      (rpk_skipped_fresh hB hpre w ha2₀ hA.contract.parse (hA.fresh pf hA.contract.parse))
    have hrr := rpkT1_of_glue hext.1 hTie hA.state_lt shown hG
    have hks : TRKeyShape interpretation S g (rpkR_finalSt w) :=
      ⟨(rpkT1_rng_eq hB hpre).2 ▸ hA.contract.d_len, by
        dsimp only [rpkR_finalSt, bobRatchetedSt]
        unfold _root_.DY.Libsignal.TripleRatchet.createChain _root_.DY.X25519.agree
          _root_.DY.Libsignal.TripleRatchet.kdfRk _root_.DY.Libsignal.TripleRatchet.hkdfBlock1
          _root_.DY.Libsignal.TripleRatchet.hkdfBlock2
        dsimp only; rw [gamma_hmac]; exact length_hmacWith _ _ _,
       by dsimp only [rpkR_finalSt, bobRatchetedSt]; rw [gamma_serializedIk]; rfl,
       by dsimp only [rpkR_finalSt, bobRatchetedSt]; rw [gamma_serializedIk]; rfl⟩
    have hrk_eq : gamma interpretation S g w.msg.ratchetKey = pf.inner.senderRatchetKey.bytes.toList := by
      rw [hG.their]; exact (Proofs.libsignal.RngG.CliPure.DecCrypto.vec32_toList_of_length_eq_32 _ hG.pkLen).symm
    have htieRec : PureTRRecordStateInv interpretation r S (pureTrSlots r) g
        (ms₀ ++ pre ++ [.bobStart r.bob r.alice kh regA mh pqIdx spqrMsgIdx shown])
        (fun q => if q = r.bob then some sm.state else none) :=
      rpkR_pureTieRec_reduce hbs (recCanon_of_acceptTieD (r₀ := r) hext.1 hwf r.bob hA.contract.baseKey_ok.1 hTie)
        fun _ _ _ _ _ _ _ hm => by cases hm; exact ⟨w, hrr, hks⟩
    obtain ⟨_, _, hrel', _, hnd', -⟩ := hrr
    have hch_step := rpkBH_cHist_bobStart shown w (quiet_cHist (b2_quietPre hpre) hch₀)
      hrel' hnd' (hrk_eq ▸ hlen0) (hrk_eq ▸ hlow0)
    obtain ⟨ek, hek, hγ⟩ := rpkT_tie_baseKey hA.contract.parse hB hpre hbs
    have hkeys : bobDoneBaseKeys (runTraceMoves r (ms₀ ++ (pre ++
          .bobStart r.bob r.alice kh regA mh pqIdx spqrMsgIdx shown :: post))) =
        bobDoneBaseKeys (runTraceMoves r ms₀) ++ [ek] := by
      rw [quiet_bobDoneBaseKeys (b2_quietPost hpost), hek, quiet_bobDoneBaseKeys (b2_quietPre hpre)]
    refine ⟨⟨fun p bs hpb => ?_, ⟨by rw [hs₀, rpkA2_sentBodies], rpkA2_nsBound hB hpre hpost hbs hns₀,
        fun k hk => by
          rw [hkeys]; rcases List.mem_append.1 hk with hk | hk
          · obtain ⟨ek', hm, rfl⟩ := ha1₀ k hk; exact ⟨ek', List.mem_append_left _ hm, rfl⟩
          · exact ⟨ek, List.mem_append_right _ (List.mem_singleton_self _),
              (List.mem_singleton.1 hk).trans hγ.symm⟩,
        fun ek' hek' => by
          rw [hkeys] at hek'; rcases List.mem_append.1 hek' with hm | hm
          · exact List.mem_append_left _ (ha2₀ ek' hm)
          · rw [List.mem_singleton.1 hm, hγ]; exact List.mem_append_right _ (List.mem_singleton_self _)⟩,
        ⟨quiet_cHist (b2_quietPost hpost) hch_step, hrole'⟩⟩,
      fun rr hrr => by
        simp only [↓reduceIte, Option.some.injEq] at hrr
        rw [(hfields hrr).1]; exact bks_bobStart hwf hA.contract.parse hB hpre hpost hbs hrole'⟩
    by_cases hp : p = r.bob
    · subst hp; simp only [ite_true, Option.some.injEq] at hpb; subst hpb
      exact ⟨Or.inr rfl, fun h => b2_encodeRecord_ne_nil _ (hsm_rec ▸ h),
        Or.inl (quiet_pureCRecRel (b2_quietPost hpost) (Or.inl htieRec))⟩
    · simp only [hp, ite_false] at hpb; obtain ⟨hmem, hne, hcr⟩ := hrecs₀ p bs hpb
      exact ⟨hmem, hne, rpk_pureCRecRelH_mono (fun _ => rpkA2_frame hwf hB hpre hpost hbs hp) hcr⟩
  | _ => exact False.elim hbs

/-! ## Shared `bobStart` Construction (Used by Both `CliLiveAtCli` and `ExplainsM`) -/

private theorem step_bobStart_run {b a : Participant} {kh : BobKeyHandles}
    {regIdxA : Nat} {mh : PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32}
    {ret : Nat} {tr tr' : ExecTrace}
    (h : BobRuns (_root_.DY.Libsignal.Composed.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx)
      tr ret tr') :
    (Step.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).ok tr = true ∧
      (Step.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).next tr = tr' :=
  ⟨(stepIn_ok _ _ tr).trans (by
      dsimp only [_root_.DY.Libsignal.Composed.bobStart.reachability]; rw [h.1]; rfl),
   (stepIn_next _ _ tr).trans h.2⟩

private theorem stepView_bobStart_eq_move_vis {b a : Participant} {kh : BobKeyHandles}
    {regIdxA : Nat} {mh : PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32}
    {tr : ExecTrace} {wrapped : Bool}
    {o : BobHandshakeOut} {msg : TRSignalMsg} {c' : RecvChain}
    {spqr' key seed pqSalt m : _root_.DY.Bytes}
    (hok : (Step.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).ok tr = true)
    (hnext_s : (Step.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).next tr =
      bobStartTr tr b a o msg c' spqr' key seed pqSalt m)
    (hnext_m : (Move.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx 3).next tr =
      bobStartTr tr b a o msg c' spqr' key seed pqSalt m) :
    stepView (Step.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx) tr wrapped =
      (Move.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx 3).vis tr := by
  unfold stepView Move.vis; simp only [hok, ↓reduceIte, hnext_s, hnext_m]
  have hlen : (bobVis tr (bobStartTr tr b a o msg c' spqr' key seed pqSalt m) mh
      (bobOpkPk b kh tr)).length = 3 := by
    unfold bobVis rngEntry; rw [newRandoms_bobStartTr, receivedPlaintext_bobStartTr]; rfl
  rw [List.take_of_length_le (Nat.le_of_eq hlen)]

private theorem rpk_clean_snoc_attackerSend {interpretation : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool}
    {g : Ghost} {ms : List Move} {acc : List MachineEvent} {t : _root_.DY.Bytes}
    (hc : Clean interpretation r S who ok g ms acc) (ht : t.AttackerKnows (runTraceMoves r ms)) :
    Clean interpretation r S who ok g (ms ++ [.attackerSend t]) acc :=
  clean_attackerSend hc (by
    rw [Symbolic.Swarm.CREF.runTrace_snoc]
    exact b5_attackerSend_reachable hc.matched.2.1.2.2.1.1 t ht)

private theorem rpk_callCount_lt_snoc_attackerSend {r : ProtocolSetup} {ms : List Move}
    {acc : List MachineEvent} {t : _root_.DY.Bytes}
    (hlt : ∀ i (m : Move) promote, ms[i]? = some m → m.prekeyPath? = some promote →
      callCount (runVis r (ms.take i)) < (callStarts acc).length) :
    ∀ i (m : Move) promote, (ms ++ [Move.attackerSend t])[i]? = some m →
      m.prekeyPath? = some promote →
      callCount (runVis r ((ms ++ [Move.attackerSend t]).take i)) < (callStarts acc).length := by
  intro i m promote hi hpath
  rcases Nat.lt_or_ge i ms.length with hlt_i | hge_i
  · rw [List.getElem?_append_left hlt_i] at hi
    rw [List.take_append_of_le_length hlt_i.le]; exact hlt i m promote hi hpath
  · rcases Nat.eq_or_lt_of_le hge_i with rfl | hgt_i
    · simp only [List.getElem?_append_right (le_refl _), Nat.sub_self,
        List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; cases hpath
    · rw [List.getElem?_eq_none (by simp; omega)] at hi; cases hi

private theorem bobSaltSeed_unpack_local (r : ProtocolSetup) (p : PreKeyFields) (x : PreKeyRep)
    (msg : TRSignalMsg) (salt seed : _root_.DY.Bytes)
    (hparse : parseTrSignalMsg x.msg = some msg) (hss : bobSaltSeed r p x = some (salt, seed)) :
    ∃ opk c' st', OpkSel r p opk ∧
      consumeMessageKey (bobChain r (bobKeysOf r x opk) msg) msg.counter = some (seed, c') ∧
      _root_.DY.Spqr.spqrRecv (_root_.DY.Spqr.spqrInit (bobKeysOf r x opk).pqr
          _root_.DY.Libsignal.TripleRatchet.spqrB2A)
        msg.pqRatchet (preKeySpqrIndex p) = some (st', salt) := by
  unfold bobSaltSeed at hss
  have hbk_eq : Symbolic.Swarm.CREF.TR.bobKeys r p x = Swarm.CREF.bobKeys r p x := by
    unfold Symbolic.Swarm.CREF.TR.bobKeys Swarm.CREF.bobKeys Swarm.Stage1Trials.bobOpk? bobKeysOf
    cases p.preKeyId with
    | none => rfl
    | some id => by_cases h : (r.withOpk && id == r.opkId) = true <;> simp [h, Bind.bind, Option.bind, Pure.pure]
  rw [hbk_eq] at hss
  rcases hbk : Swarm.CREF.bobKeys r p x with _ | keys
  · simp [hbk, Bind.bind, Option.bind] at hss
  obtain ⟨opk, hsel, rfl⟩ := bobKeys_unpack r p x keys hbk
  have hbc : Symbolic.Swarm.CREF.TR.bobChain r (bobKeysOf r x opk) msg = bobChain r (bobKeysOf r x opk) msg := rfl
  simp only [hbk, hparse, hbc, Bind.bind, Option.bind, Pure.pure] at hss
  rcases hcmk : consumeMessageKey (bobChain r (bobKeysOf r x opk) msg) msg.counter with _ | ⟨seed', c'⟩
  · simp [hcmk] at hss
  simp only [hcmk] at hss
  rcases hspqr : _root_.DY.Spqr.spqrRecv
      (_root_.DY.Spqr.spqrInit (bobKeysOf r x opk).pqr _root_.DY.Libsignal.TripleRatchet.spqrB2A)
      msg.pqRatchet (preKeySpqrIndex p) with _ | ⟨st', salt'⟩
  · simp [hspqr] at hss
  simp only [hspqr, Option.some.injEq, Prod.mk.injEq] at hss
  rcases hss with ⟨rfl, rfl⟩; exact ⟨opk, c', st', hsel, hcmk, hspqr⟩

private theorem rpk_runTrace_at?_1_local (r : ProtocolSetup) (hne : r.alice ≠ r.bob)
    (ms : List Move) :
    (runTraceMoves r ms).at? 1 =
      some (EvE (.IdentityRegistered r.alice (setupPublic r 0) (Signature.vk (randTerm 0 32)) true)) := by
  rw [(setupPublic_eq r hne).1, (setupSecret_eq r hne).1]
  refine rpk_at?_some_of_le (Symbolic.Swarm.CREF.setupTrace_le_runTrace r ms) ?_
  rw [setupTrace_eq r hne]
  cases r.withOpk <;>
    (simp only [↓reduceIte, Bool.false_eq_true, Symbolic.Swarm.CREF.TR.setupTr5,
      Symbolic.Swarm.CREF.TR.setupTr4, Symbolic.Swarm.CREF.TR.setupTr3,
      Symbolic.Swarm.CREF.TR.setupTr2, Symbolic.Swarm.CREF.TR.setupTr1]
     repeat (first
       | (rw [at?_append_of_lt _ _ ?hlt]; case hlt =>
           simp [DY.Trace.append_eq_1, DY.Trace.length_eq_1, DY.Trace.length_eq_2])
       | exact at?_append_eq _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_1, DY.Trace.length_eq_2])))

private abbrev ext4Moves (ms : List Move) (x : PreKeyRep) (pqSalt : Bytes) : List Move :=
  ms ++ [.attackerSend x.ek, .attackerSend x.ct, .attackerSend x.msg, .attackerSend pqSalt]

private abbrev ext4Steps (x : PreKeyRep) (pqSalt : Bytes) : List Step :=
  [.network x.ek, .network x.ct, .network x.msg, .network pqSalt]

private abbrev ext4Handles (r : ProtocolSetup) (ms : List Move) : PreKeyMsgHandles :=
  ⟨(runTraceMoves r ms).length, (runTraceMoves r ms).length + 1, (runTraceMoves r ms).length + 2⟩

private structure BobStartCore (interp' : ExternInterpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (who : List Participant) (ok : Nat → Bool)
    (acc : List MachineEvent) (b d pt : HwBytes) (pf : PreKeyFields)
    (g' : Ghost) (ms_s : List Move) where
  x : PreKeyRep
  msg : TRSignalMsg
  c'_ch : RecvChain
  spqr' : Bytes
  salt : Bytes
  seed : Bytes
  pqSalt : Bytes
  m : Bytes
  opk : Option Bytes
  hx : x ∈ preKeyRepresentations interp' r S g' ms_s b
  hx₄ : x ∈ preKeyRepresentations interp' r S g' (ext4Moves ms_s x pqSalt) b
  hpq_s : pqSalt.AttackerKnows (runTraceMoves r ms_s)
  hc₄ : Clean interp' r S who ok g' (ext4Moves ms_s x pqSalt) acc
  hno_done : ∀ q, parsePreKeyWire b = some q →
    ¬ ∃ ek ∈ bobDoneBaseKeys (runTraceMoves r (ext4Moves ms_s x pqSalt)),
      ecKey (gamma interp' S g' ek) = q.baseKey.take 33
  hopk_st : StOpt (runTraceMoves r (ext4Moves ms_s x pqSalt)) r.bob (bobKeyHandlesOf opk).opk opk
  hek₄ : (runTraceMoves r (ext4Moves ms_s x pqSalt)).at? (ext4Handles r ms_s).ek = some (NetE x.ek)
  hct₄ : (runTraceMoves r (ext4Moves ms_s x pqSalt)).at? (ext4Handles r ms_s).ct = some (NetE x.ct)
  hmsg₄ : (runTraceMoves r (ext4Moves ms_s x pqSalt)).at? (ext4Handles r ms_s).msg = some (NetE x.msg)
  hlen₄ : (runTraceMoves r (ext4Moves ms_s x pqSalt)).length = (runTraceMoves r ms_s).length + 4
  htr₄ : runTraceMoves r (ext4Moves ms_s x pqSalt) =
    runSteps (ext4Steps x pqSalt) (runTraceMoves r ms_s)
  hwf₄ : StepsWF (ext4Steps x pqSalt) (runTraceMoves r ms_s)
  hnkm : ¬ KyberMismatchOn interp' r S g' pf x
  hruns : ∃ ret, BobRuns (_root_.DY.Libsignal.Composed.bobStart r.bob r.alice (bobKeyHandlesOf opk) 1
      (ext4Handles r ms_s) ((runTraceMoves r ms_s).length + 3) (preKeySpqrIndex pf))
    (runTraceMoves r (ext4Moves ms_s x pqSalt)) ret
    (bobStartTr (runTraceMoves r (ext4Moves ms_s x pqSalt)) r.bob r.alice
      (bobOut (setupSecret r 1) (setupSecret r 2) (setupSecret r 4) opk (setupPublic r 0)
        x.ek x.ct (bobKeysOf r x opk)) msg c'_ch spqr' salt seed pqSalt m)
  hmp_out : MatchedPrefix interp' r S who
    { g' with σ := updateFreshAt g'.σ (runTraceMoves r (ext4Moves ms_s x pqSalt)).length 32 d }
    (ext4Moves ms_s x pqSalt ++ [Move.bobStart r.bob r.alice (bobKeyHandlesOf opk) 1
      (ext4Handles r ms_s) ((runTraceMoves r ms_s).length + 3) (preKeySpqrIndex pf) 3])
    (acc ++ [.recv b, .rng d, .accept pt])

private theorem attackerSend_step (r : ProtocolSetup) (ms : List Move) (t : Bytes) :
    runTraceMoves r (ms ++ [.attackerSend t]) = (Step.network t).next (runTraceMoves r ms) ∧
    (runTraceMoves r (ms ++ [.attackerSend t])).length = (runTraceMoves r ms).length + 1 ∧
    (runTraceMoves r (ms ++ [.attackerSend t])).at? (runTraceMoves r ms).length = some (NetE t) := by
  have htr : runTraceMoves r (ms ++ [.attackerSend t]) = (runTraceMoves r ms).append (NetE t) := by
    rw [Symbolic.Swarm.CREF.runTrace_snoc, b5_attackerSend_next]
  exact ⟨htr.trans (BI.Step.next_network _ _).symm,
    by rw [htr]; simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2],
    htr ▸ at?_append_self _ _⟩

private theorem rpk_bobStart_core {interp' : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool}
    {records : Participant → Option HwBytes} {sent accepted : List HwBytes} {opkUsed : Bool}
    {acc : List MachineEvent} {b : HwBytes} {sm : StateAndMessage} {pf : PreKeyFields}
    {d ct_wire pt : HwBytes} {g' : Ghost} {ms' : List Move} {x' : PreKeyRep}
    (hext' : ExternContractsHoldCli interp') (hr : ProtocolSetupWF r)
    (hSeq : S = compSemOf interp' r)
    (hrel : PureCRel interp' r S who ok records sent accepted acc)
    (hopk_rel : COpkRelC interp' r S who ok opkUsed acc)
    (hwho_acc : who[(callStarts acc).length]? = some r.bob)
    (hfresh : ∀ q, parsePreKeyWire b = some q → q.baseKey.take 33 ∉ accepted)
    (hC : RecvAcceptContractPure interp' r opkUsed b sm pf d ct_wire pt)
    (hc' : Clean interp' r S who ok g' ms' acc)
    (hx' : x' ∈ preKeyRepresentations interp' r S g' ms' b)
    (hnbsc : ¬ BobSessionStartCollidesOrImplicitRejects interp' r S g' ms' pf x') :
    Nonempty (BobStartCore interp' r S who ok acc b d pt pf g' (sanitizeMoves (setupTrace r) ms')) := by
  have hp := hC.parse
  set ms_s := sanitizeMoves (setupTrace r) ms'
  have hc_s := rpkRel_sanitize_clean hc'
  have hlt_s : ∀ i (m : Move) promote, ms_s[i]? = some m → m.prekeyPath? = some promote →
      callCount (runVis r (ms_s.take i)) < (callStarts acc).length :=
    fun _ _ _ hi hpath => callCount_take_lt_of_sanitizeMoves_prekeyPath? hc'.matched hi hpath
  have hx_s : x' ∈ preKeyRepresentations interp' r S g' ms_s b := by
    rwa [preKeyRepresentations_sanitizeMoves]
  have hnbsc_s : ¬ BobSessionStartCollidesOrImplicitRejects interp' r S g' ms_s pf x' := by
    rwa [rpk_bobStartCollision_sanitizeMoves]
  have hS_ck : S.chainKey = Symbolic.Swarm.SHARED.SpqrBytes.spqrChainKeyOf interp' := hSeq ▸ rfl
  obtain ⟨hek'_gamma, _, msg', hparse', hwire'_gamma, hmac'_gamma, _, hcipher'_gamma, hrk'_gamma,
      hpq'_gamma, hctr'_eq, _⟩ :=
    rep_ek_ct_gamma interp' r S g' ms_s b pf ct_wire x' hp hC.kyber_ct hx_s
  have hctr'_le := hctr'_eq ▸ hC.counter_le
  have hpq'_ne : gamma interp' S g' msg'.pqRatchet ≠ [] := hpq'_gamma ▸ hC.pqRatchet_ne_nil
  obtain ⟨_, _, _, salt', seed', hbk', hcmk', hspqr', hbss', _⟩ :=
    bobSaltSeed_some_of_not_implicitReject hC.opk_ok hparse' hctr'_le hpq'_ne
  have hnk_s := not_kyberMismatchOn_of_noBobStartCollision hnbsc_s
  obtain ⟨hsalt'_gamma, hseed'_gamma, _⟩ :=
    bobSaltSeed_gamma interp' hext'.1 r hr S g' hc_s.matched.1 opkUsed b pf hp ct_wire
      hC.kyber_ct hC.ct_len hC.opk_ok hC.counter_le hC.pqRatchet_ne_nil ms_s x' hnk_s hx_s
      msg' salt' seed' hparse' hbss'
  have hek'_rw : gamma interp' S g' x'.ek = (pf.baseKey.take 33).drop 1 :=
    hek'_gamma.trans (by simp [ekBytes, List.drop_take])
  obtain ⟨hp0, hp2, _⟩ := gamma_setupPublic_0_2_6 interp' r S g' hc_s.matched.1 hr.1
  have hmac_T_gamma : gamma interp' S g'
        (computeMac (trMsgKeys salt' seed').macKey (PQXDH.serializedIk (setupPublic r 0))
          (PQXDH.serializedIk (setupPublic r 2)) msg'.wire) =
      gamma interp' S g' msg'.mac := by
    rw [gamma_computeMac, gamma_trMsgKeys_macKey, hsalt'_gamma, hseed'_gamma,
      gamma_serializedIk, gamma_serializedIk, hp0, hp2, hwire'_gamma]
    exact (hC.mac_eq S hS_ck).trans hmac'_gamma.symm
  have hdec_s : interp' _root_.DY.Libsignal.Refinement.aesCbcDecryptSymbol
        [gamma interp' S g' msg'.ciphertext,
         gamma interp' S g' (trMsgKeys salt' seed').cipherKey,
         (gamma interp' S g' (trMsgKeys salt' seed').iv).take 16] = some pt := by
    rw [hcipher'_gamma, gamma_trMsgKeys_cipherKey, gamma_trMsgKeys_iv, hsalt'_gamma, hseed'_gamma]
    exact hC.dec_eq S hS_ck
  have hcmac_len : (gamma interp' S g' msg'.mac).length = 8 := by
    rw [← hmac_T_gamma, gamma_computeMac]; unfold computeMacBytes
    rw [List.length_take, length_hmacWith]; decide
  obtain ⟨x, msg, salt, seed, pqSalt, m, hct_eq, hx, hcan, hparse, hlow, hbss, hpq_ak, hmac, hdec, hpt⟩ :=
    rpk_exactRep_of_not_bobStartCollision hr hext'.1 hext'.2 (rpk_notSpqrMacHyp interp' r S)
      (rpk_seedAkHyp hext' hr hSeq) hc_s.matched hp hC.kyber_ct hC.ct_len
      (hC.opk_ok.imp id fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩) hx_s hnbsc_s hbk'
      (rpk_bobTrialGuard_of_contract hext'.1 hr.1 hC hopk_rel hc_s hx_s hparse')
      hparse' hcmk' hspqr' hbss' (hek'_rw ▸ hC.baseKey_ok.1) (hek'_rw ▸ hC.baseKey_ok.2.1)
      (hek'_rw ▸ hC.baseKey_ok.2.2)
      (x25519LowOrder_false_of_gamma_notLow interp' hext'.1 S g' (hrk'_gamma ▸ hC.ratchetKey_ok))
      hctr'_le hcmac_len hmac_T_gamma hdec_s hpq'_ne
      (by simpa [ms_s, runVis_sanitizeMoves] using g1_rep_ptAtoms_tr r ms_s [] (fun _ h => nomatch h) hparse')
  let ms₁ := ms_s ++ [Move.attackerSend x.ek]
  let ms₂ := ms₁ ++ [Move.attackerSend x.ct]
  let ms₃ := ms₂ ++ [Move.attackerSend x.msg]
  let ms₄ := ms₃ ++ [Move.attackerSend pqSalt]
  have hms₄_eq : ms₄ = ext4Moves ms_s x pqSalt := by simp [ms₄, ms₃, ms₂, ms₁, ext4Moves]
  obtain ⟨htr₁, hlen₁, hat₁⟩ := attackerSend_step r ms_s x.ek
  obtain ⟨htr₂, hlen₂, hat₂⟩ := attackerSend_step r ms₁ x.ct
  obtain ⟨htr₃, hlen₃, hat₃⟩ := attackerSend_step r ms₂ x.msg
  obtain ⟨htr₄, hlen₄, hat₄⟩ := attackerSend_step r ms₃ pqSalt
  have hx₁ := preKeyRepresentations_mono_append (ms' := [Move.attackerSend x.ek]) hx
  have hx₂ := preKeyRepresentations_mono_append (ms' := [Move.attackerSend x.ct]) hx₁
  have hx₃ := preKeyRepresentations_mono_append (ms' := [Move.attackerSend x.msg]) hx₂
  have hx₄ := preKeyRepresentations_mono_append (ms' := [Move.attackerSend pqSalt]) hx₃
  have hkn_step : ∀ {ms : List Move} {u t : _root_.DY.Bytes}, u.AttackerKnows (runTraceMoves r ms) →
      u.AttackerKnows (runTraceMoves r (ms ++ [.attackerSend t])) :=
    fun h => _root_.DY.Bytes.AttackerKnows_le _ _ _ (Symbolic.Swarm.CREF.runTrace_le_append r _ _) h
  have hpq₃ : pqSalt.AttackerKnows (runTraceMoves r ms₃) :=
    hkn_step (t := x.msg) (hkn_step (t := x.ct) (hkn_step (t := x.ek) hpq_ak))
  have hc₄ := rpk_clean_snoc_attackerSend (rpk_clean_snoc_attackerSend
    (rpk_clean_snoc_attackerSend (rpk_clean_snoc_attackerSend hc_s hx.1) hx₁.2.1) hx₂.2.2.1) hpq₃
  have hlt₄ := rpk_callCount_lt_snoc_attackerSend (rpk_callCount_lt_snoc_attackerSend
    (rpk_callCount_lt_snoc_attackerSend (rpk_callCount_lt_snoc_attackerSend hlt_s (t := x.ek))
      (t := x.ct)) (t := x.msg)) (t := pqSalt)
  have hlen₂' : (runTraceMoves r ms₂).length = (runTraceMoves r ms_s).length + 2 := by
    dsimp only [ms₂]; rw [hlen₂]; dsimp only [ms₁]; rw [hlen₁]
  have hlen₃' : (runTraceMoves r ms₃).length = (runTraceMoves r ms_s).length + 3 := by
    dsimp only [ms₃]; rw [hlen₃, hlen₂']
  have hlen₄' : (runTraceMoves r ms₄).length = (runTraceMoves r ms_s).length + 4 := by
    dsimp only [ms₄]; rw [hlen₄, hlen₃']
  have hle_at : ∀ {ms t j e}, (runTraceMoves r ms).at? j = some (NetE e) →
      (runTraceMoves r (ms ++ [.attackerSend t])).at? j = some (NetE e) :=
    rpk_at?_some_of_le (Symbolic.Swarm.CREF.runTrace_le_append r _ _)
  have hek₄ : (runTraceMoves r ms₄).at? (ext4Handles r ms_s).ek = some (NetE x.ek) :=
    hle_at (t := pqSalt) (hle_at (t := x.msg) (hle_at (t := x.ct) hat₁))
  have hct₄ : (runTraceMoves r ms₄).at? (ext4Handles r ms_s).ct = some (NetE x.ct) := by
    dsimp only [ext4Handles]; rw [← hlen₁]; exact hle_at (t := pqSalt) (hle_at (t := x.msg) hat₂)
  have hmsg₄ : (runTraceMoves r ms₄).at? (ext4Handles r ms_s).msg = some (NetE x.msg) := by
    dsimp only [ext4Handles]; rw [← hlen₂']; exact hle_at (t := pqSalt) hat₃
  have hpqSalt : (((runTraceMoves r ms₄).append (RndE 32)).append (NetE salt)).at?
      ((runTraceMoves r ms_s).length + 3) = some (NetE pqSalt) :=
    hlen₃' ▸ rpk_at?_some_of_le (_root_.DY.Trace.append_le _ _)
      (rpk_at?_some_of_le (_root_.DY.Trace.append_le _ _) hat₄)
  have hno_done : ∀ q, parsePreKeyWire b = some q →
      ¬ ∃ ek ∈ bobDoneBaseKeys (runTraceMoves r ms₄),
        ecKey (gamma interp' S g' ek) = q.baseKey.take 33 := fun q hq ⟨ek, hek, heq⟩ =>
    hfresh q hq (heq ▸ (hrel.clean g' ms₄ hc₄).1.2.1.2.2.2 ek hek)
  have hopk_unused : r.withOpk = true → pf.preKeyId = some r.opkId →
      PQXDH.opkUsedB (runTraceMoves r ms₄) r.bob (DiffieHellman.dhPk (setupSecret r 6)) = false := by
    intro hw hpk; rcases hC.opk_ok with hnone | ⟨_, hu, _⟩
    · rw [hnone] at hpk; cases hpk
    · simpa only [← rpk_setupPublic_8 r hr.1 hw] using hopk_rel hw hu g' ms₄ hc₄
  obtain ⟨opk, hsel, hmp_out⟩ :=
    rpk_bobStart_of_exactRep_pqSalt_at hr.1 hc₄.matched hlt₄ hwho_acc hno_done hp hC.version hx₄
      hcan hparse hlow hbss hpqSalt hmac hdec hpt hopk_unused hek₄ hct₄ hmsg₄
  obtain ⟨opk₂, c'_ch, spqr', hsel₂, hcmk₂, hspqr₂⟩ :=
    bobSaltSeed_unpack_local r pf x msg salt seed hparse hbss
  have hopk_eq : opk₂ = opk := by
    rcases hsel with ⟨hn1, rfl⟩ | ⟨_, hp1, rfl⟩ <;> rcases hsel₂ with ⟨hn2, rfl⟩ | ⟨_, hp2, rfl⟩
    · rfl
    · cases hn1.symm.trans hp2
    · cases hn2.symm.trans hp1
    · rfl
  subst opk₂
  have hopk_st : StOpt (runTraceMoves r ms₄) r.bob (bobKeyHandlesOf opk).opk opk :=
    hsel.elim (fun ⟨_, h⟩ => h ▸ trivial) fun ⟨hw, _, h⟩ => h ▸ runTrace_at?_24 r hr.1 ms₄ hw
  have hmac_eq_st : msg.mac = computeMac (trMsgKeys pqSalt seed).macKey
      (bobRatchetedSt r.alice (DiffieHellman.dhPk (setupSecret r 1)) (setupPublic r 0)
        (bobKeysOf r x opk) (setupSecret r 2) msg.ratchetKey (randTerm (runTraceMoves r ms₄).length 32)).peerIk
      (bobRatchetedSt r.alice (DiffieHellman.dhPk (setupSecret r 1)) (setupPublic r 0)
        (bobKeysOf r x opk) (setupSecret r 2) msg.ratchetKey (randTerm (runTraceMoves r ms₄).length 32)).myIk
      msg.wire := by
    rwa [show setupPublic r 2 = DiffieHellman.dhPk (setupSecret r 1) by
      rw [(setupPublic_eq r hr.1).2.1, (setupSecret_eq r hr.1).2.1]] at hmac
  have hused : ∀ o, opk = some o →
      PQXDH.opkUsedB (((runTraceMoves r ms₄).append (RndE 32)).append (NetE salt)) r.bob
        (DiffieHellman.dhPk o) = false := fun o ho => by
    rw [opkUsedB_append_rnd_net]
    rcases hsel with ⟨_, rfl⟩ | ⟨hw, hpk, rfl⟩
    · cases ho
    · exact Option.some.inj ho ▸ hopk_unused hw hpk
  have hver_msg : msg.version = messageVersion := by
    obtain ⟨_, hp₂, _, hparse₁, _, _, _, _, _, _, _, hver₁⟩ := hx.2.2.2.2
    cases hp.symm.trans hp₂; cases hparse.symm.trans hparse₁
    exact UInt8.ext (by rw [hver₁, hC.version]; decide)
  have hruns := Runs.bobStart (runTrace_at?_9 r hr.1 ms₄) (runTrace_at?_13 r hr.1 ms₄)
    (rpk_at?_some_of_le (Symbolic.Swarm.CREF.setupTrace_le_runTrace r ms₄)
      (setupTrace_state_entries r hr.1).2.2.2.1)
    hopk_st (rpk_runTrace_at?_1_local r hr.1 ms₄) hek₄ hct₄ hcan
    (bobAgreement_of_not_implicitReject r x opk) hmsg₄ hparse hver_msg hlow hcmk₂ hspqr₂ hpqSalt
    hmac_eq_st hdec hused
  have hwf₄ : StepsWF (ext4Steps x pqSalt) (runTraceMoves r ms_s) := by
    dsimp only [ext4Steps, StepsWF]
    refine ⟨(network_preCond _ _).mpr hx.1, trivial, ?_⟩; rw [← htr₁]
    refine ⟨(network_preCond _ _).mpr hx₁.2.1, trivial, ?_⟩; rw [← htr₂]
    refine ⟨(network_preCond _ _).mpr hx₂.2.2.1, trivial, ?_⟩; rw [← htr₃]
    exact ⟨(network_preCond _ _).mpr hpq₃, trivial, trivial⟩
  exact ⟨⟨x, msg, c'_ch, spqr', salt, seed, pqSalt, m, opk, hx, hms₄_eq ▸ hx₄, hpq_ak,
    hms₄_eq ▸ hc₄, hms₄_eq ▸ hno_done, hms₄_eq ▸ hopk_st, hms₄_eq ▸ hek₄, hms₄_eq ▸ hct₄,
    hms₄_eq ▸ hmsg₄, hms₄_eq ▸ hlen₄',
    hms₄_eq ▸ by dsimp only [ext4Steps, runSteps]; rw [← htr₁, ← htr₂, ← htr₃, ← htr₄],
    hwf₄, (kyberMismatchOn_congr_ct hct_eq).not.mpr hnk_s, hms₄_eq ▸ ⟨_, hruns⟩, hms₄_eq ▸ hmp_out⟩⟩

private theorem not_kyberMismatchOn_ext4 {interp' : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool}
    {acc : List MachineEvent} {b d pt : HwBytes} {pf p' : PreKeyFields} {g' g_out : Ghost}
    {ms_s : List Move} {ek' ct' msg' : Bytes}
    (core : BobStartCore interp' r S who ok acc b d pt pf g' ms_s)
    (hfr : CBadSigmaFrame g' g_out (runTraceMoves r (ext4Moves ms_s core.x core.pqSalt)).length)
    (hp : parsePreKeyWire b = some pf) (hp' : parsePreKeyWire b = some p')
    (hct' : (runTraceMoves r (ext4Moves ms_s core.x core.pqSalt)).getMessageSentAt
      (ext4Handles r ms_s).ct = some ct') :
    ¬ KyberMismatchOn interp' r S g_out p' ⟨ek', ct', msg'⟩ := by
  cases hp.symm.trans hp'
  cases (rpkRel_getMessageSentAt_of_at? core.hct₄).symm.trans hct'
  exact (kyberMismatchOn_congr_ct (x := ⟨ek', core.x.ct, msg'⟩) rfl).not.mpr
    (cbadG2_not_kyberMismatchOn_transfer hfr core.hc₄.matched core.hx₄.2.1 core.hnkm)

private theorem rpk_construct_bobStart {interpretation : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool}
    {records : Participant → Option HwBytes} {sent accepted : List HwBytes} {opkUsed : Bool}
    {acc : List MachineEvent} {b : HwBytes} {sm : StateAndMessage} {p : PreKeyFields}
    {d ct_wire pt : HwBytes} {g' : Ghost} {ms' : List Move} {x' : PreKeyRep}
    (hext : ExternContractsHoldCli interpretation) (hwf : ProtocolSetupWF r)
    (hSeq : S = compSemOf interpretation r)
    (hA : RpkAcceptHypsPure interpretation r S who ok records sent accepted opkUsed acc b sm p d
      ct_wire pt)
    (hc' : Clean interpretation r S who ok g' ms' acc)
    (hx' : x' ∈ preKeyRepresentations interpretation r S g' ms' b)
    (hnbsc : ¬ BobSessionStartCollidesOrImplicitRejects interpretation r S g' ms' p x')
    (hok_cs : ok (callStarts acc).length = true) :
    ∃ (g_out : Ghost) (δ : List Move),
      (∀ ts < (runTraceMoves r ms').length, ∀ sz, g_out.σ ts sz = g'.σ ts sz) ∧
      Clean interpretation r S who ok g_out (sanitizeMoves (setupTrace r) ms' ++ δ)
        (acc ++ [.recv b, .rng d, .accept pt]) := by
  obtain ⟨core⟩ := rpk_bobStart_core hext hwf hSeq hA.ready.2.1 hA.ready.2.2 hA.who_cs hA.fresh
    hA.contract hc' hx' hnbsc
  set ms_s := sanitizeMoves (setupTrace r) ms'
  let ms₄ := ext4Moves ms_s core.x core.pqSalt
  let mBob := Move.bobStart r.bob r.alice (bobKeyHandlesOf core.opk) 1
    (ext4Handles r ms_s) ((runTraceMoves r ms_s).length + 3) (preKeySpqrIndex p) 3
  let δ : List Move :=
    [.attackerSend core.x.ek, .attackerSend core.x.ct, .attackerSend core.x.msg,
     .attackerSend core.pqSalt, mBob]
  have hfr := cBadSigmaFrame_updateFreshAt g' (Nat.le_refl (runTraceMoves r ms₄).length) 32 d
  have hlen_le : (runTraceMoves r ms').length ≤ (runTraceMoves r ms₄).length := by
    rw [show runTraceMoves r ms' = runTraceMoves r ms_s from (runTrace_sanitizeMoves r ms').symm,
      core.hlen₄]; omega
  refine ⟨_, δ, fun ts hts sz => hfr.1 ts (Nat.lt_of_lt_of_le hts hlen_le) sz,
    (by simp [ms₄, ext4Moves, δ] : ms₄ ++ [mBob] = ms_s ++ δ) ▸
      rpk_clean_snoc_bobStart (cbadG2_cleanBy_transfer hfr core.hc₄) core.hmp_out hok_cs
        fun _ _ _ _ hp' _ hct' _ => not_kyberMismatchOn_ext4 core hfr hA.contract.parse hp' hct'⟩

private theorem rpk_no_live_accept {mode : UAMode} {interp' : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool}
    {t_clean : CliTurn} {accepted : List HwBytes} {evs_pre : List CliEvent} {c : CliCall}
    {out : HwBytes} {pf : PreKeyFields} {sm : StateAndMessage} {ct_wire : HwBytes}
    {g' : Ghost} {ss' : List Step} {vis' : List VisEntry} {x' : PreKeyRep}
    (hext' : ExternContractsHoldCli interp') (hr : ProtocolSetupWF r) (hSem : SemReady interp' r S)
    (hSeq : S = compSemOf interp' r) (hXI : XlateInvSpecM mode)
    (hsched_pre : SchedFits (callsOf evs_pre) who ok)
    (hwho_k : who[(callStarts (flatEvents evs_pre)).length]? = some r.bob)
    (hlive_pre : CliLiveAtCli interp' r S who ok t_clean accepted (flatEvents evs_pre))
    (hbob : c.party = r.bob) (hcmd : c.cmd = .recv (peerOf r r.bob)) (hcoins : c.coins.length = 32)
    (hp : parsePreKeyWire c.stdin = some pf)
    (hfresh : ∀ q, parsePreKeyWire c.stdin = some q → q.baseKey.take 33 ∉ accepted)
    (hC : RecvAcceptContractPure interp' r (t_clean.opkUsed r) c.stdin sm pf c.coins ct_wire out)
    (hex' : ExplainsM mode interp' r S g' ss' vis' evs_pre)
    (hnrc' : ¬ ReadCollisionCliM mode interp' r S g' ss' evs_pre)
    (hx'_on : x' ∈ preKeyRepresentationsOn interp' r S g' (runTrace r ss') c.stdin)
    (hnbsc_on : ¬ BobSessionStartCollidesOrImplicitRejectsOn interp' r S g' (runTrace r ss')
      vis' (honestSaltsOf r ss') pf x') :
    let ev := runEventOf c (some (0, out))
    ∃ g ss vis, ExplainsM mode interp' r S g ss vis (evs_pre ++ [.run ev]) ∧
      ¬ ReadCollisionCliM mode interp' r S g ss (evs_pre ++ [.run ev]) := by
  obtain ⟨τ', ms', hex'_cli, hnrc'_cli, htr', hsalts', hpref', hpt'⟩ :=
    hXI hr hSem hsched_pre hex' hnrc'
  have hc' := explainsCli_toClean hex'_cli hnrc'_cli
  have hlive_τ' := hlive_pre.cliLiveAt_of_cut ⟨g', ms', hex'_cli, hnrc'_cli⟩
  obtain ⟨core⟩ := rpk_bobStart_core hext' hr hSeq hlive_τ'.2.1 hlive_τ'.2.2
    ((coinSplit_callStarts_length_eq hex'_cli.1) ▸ hwho_k) hfresh hC hc'
    (preKeyRepresentations_eq htr' c.stdin ▸ hx'_on)
    (fun h => hnbsc_on ((bobStartCollision_iff htr' hsalts' hpref' hpt').mp h))
  have hex' := (explainsM_iff (m := mode)).mp hex'
  intro ev
  set ms_s := sanitizeMoves (setupTrace r) ms'
  let ms₄ := ext4Moves ms_s core.x core.pqSalt
  let tr₄ := runTraceMoves r ms₄
  let kh := bobKeyHandlesOf core.opk
  let mh := ext4Handles r ms_s
  let pqIdx := (runTraceMoves r ms_s).length + 3
  let g_out : Ghost := { g' with σ := updateFreshAt g'.σ tr₄.length 32 c.coins }
  let sBob : Step := Step.bobStart r.bob r.alice kh 1 mh pqIdx (preKeySpqrIndex pf)
  let mBob : Move := Move.bobStart r.bob r.alice kh 1 mh pqIdx (preKeySpqrIndex pf) 3
  let pre := ext4Steps core.x core.pqSalt
  obtain ⟨_, hruns⟩ := core.hruns
  obtain ⟨hok_s, hnext_s⟩ := step_bobStart_run hruns
  have hnext_m := (b5_bobStart_next r.bob r.alice kh 1 mh pqIdx (preKeySpqrIndex pf) 3 tr₄).trans hruns.2
  have htr_ms_s : runTraceMoves r ms_s = runTrace r ss' := by rw [runTrace_sanitizeMoves, htr']
  have htr₄_eq : tr₄ = runSteps pre (runTrace r ss') := htr_ms_s ▸ core.htr₄
  have hfr : CBadSigmaFrame g' g_out tr₄.length :=
    cBadSigmaFrame_updateFreshAt g' (Nat.le_refl _) 32 c.coins
  have hlen_ss'_le : (runTrace r ss').length ≤ tr₄.length :=
    htr₄_eq ▸ _root_.DY.Trace.length_le _ _ (runSteps_le pre (runTrace r ss'))
  let vBob := stepView sBob tr₄ (runWrapped ev)
  have hvBob_eq_mvis : vBob = mBob.vis tr₄ := stepView_bobStart_eq_move_vis hok_s hnext_s hnext_m
  have hvis_list := vis_bobStart hnext_m (bobOpkPk_eq tr₄ r.bob kh core.opk core.hopk_st)
    (rpk_getMessageSentAt_of_at? core.hek₄) (rpk_getMessageSentAt_of_at? core.hct₄)
    (rpk_getMessageSentAt_of_at? core.hmsg₄)
  have hF_blk : List.Forall₂ (EventMatchesEntry interp' r S g_out)
      [.recv c.stdin, .rng c.coins, .accept out] (mBob.vis tr₄) := by
    have hF_all := core.hmp_out.2.2.2.2.2
    have hrv : runVis r (ms₄ ++ [mBob]) = runVis r ms₄ ++ mBob.vis tr₄ := by
      unfold runVis; rw [← List.cons_append, Symbolic.Swarm.CREF.runMoves_append]
      simp [runMoves, runTraceMoves, tr₄]
    rw [hrv] at hF_all
    have hdrop := (forall₂_append_split hF_all).2
    rwa [← matchedPrefix_length_eq core.hc₄.matched, List.drop_left] at hdrop
  rw [hvis_list] at hF_blk hvBob_eq_mvis
  rcases hF_blk with _ | ⟨hE_recv, _ | ⟨hE_rng, _ | ⟨hE_acc, _⟩⟩⟩
  have hReach_setup := setupTrace_reachable r
  have hghost_vis' : GhostWF g_out vis' := ghostWF_transfer hfr
    (matchesEventsM_visStampsLt hex'.2.2.2 hReach_setup hex'.2.2.1.2.2.1 hlen_ss'_le
      (traceEntriesLt_of_reachable interp' S g' tr₄.length
        (runSteps_reachable ss' hReach_setup hex'.2.2.1.2.2.1) hlen_ss'_le))
    hex'.2.1
  have hghost_out : GhostWF g_out (vis' ++ vBob) :=
    ⟨fun v hv hk ts n hn hmem => (List.mem_append.mp hv).elim (hghost_vis'.1 v · hk ts n hn hmem)
      (fun hvB => by
        rw [hvBob_eq_mvis] at hvB
        rcases List.mem_cons.mp hvB with rfl | hvB; · cases hk
        rcases List.mem_cons.mp hvB with rfl | hvB
        · obtain ⟨rfl, rfl⟩ := Leaves.IC13_Stage1Kyber.randTerm_inj (List.mem_singleton.mp hmem)
          simp [g_out, updateFreshAt_self, hcoins]
        · cases List.mem_singleton.mp hvB; cases hk),
     hghost_vis'.2.1,
     fun v hv hk => (List.mem_append.mp hv).elim (hghost_vis'.2.2 v · hk) (fun hvB => by
       rw [hvBob_eq_mvis] at hvB
       rcases List.mem_cons.mp hvB with rfl | hvB; · cases hk
       rcases List.mem_cons.mp hvB with rfl | hvB; · cases hk
       cases List.mem_singleton.mp hvB; cases hk)⟩
  have hwf_steps : StepsWF (ss' ++ pre ++ [sBob]) (setupTrace r) := by
    rw [List.append_assoc]
    refine (stepsWF_append_iff ss' (pre ++ [sBob]) (setupTrace r)).mpr ⟨hex'.2.2.1.2.2.1, ?_⟩
    exact (stepsWF_append_iff pre [sBob] (runTrace r ss')).mpr
      ⟨htr_ms_s ▸ core.hwf₄, ⟨(stepIn_pre _ _ _).mpr trivial, trivial, trivial⟩⟩
  have hsf_steps : StepsStateFaithful r (ss' ++ pre ++ [sBob]) := by
    rw [List.append_assoc]
    exact stepsStateFaithful_append_noLoad hex'.2.2.1.2.2.2 fun u hu => by
      simp only [pre, ext4Steps, sBob, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl <;> rfl
  have hev_cmd : ev.cmd = .recv (peerOf r r.bob) := hcmd
  have hev_input : ev.input = c.stdin := by simp [ev, runEventOf, runInput, hcmd]
  have hev_kind : inputKind ev = .recv := by simp [inputKind, ev, runEventOf, hcmd]
  have hrm_out : RunMatches interp' r S g_out (runSteps pre (runTrace r ss')) sBob ev vBob
      (activeBundleIds evs_pre) := by
    rw [← htr₄_eq]
    have bme {e : MachineEvent} {v : VisEntry} (h : EventMatchesEntry interp' r S g_out e v)
        (h1 : v.layout ≠ .preKeySend) (h2 : ∀ eks, v.layout ≠ .preKeyInner eks) :=
      bytesMatchEntry_of_eventMatchesEntry (initIds := activeBundleIds evs_pre) h1
        (fun eks he _ _ => (h2 eks he).elim) h
    refine ⟨rfl, by simp [sBob, Step.party?, ev, runEventOf, hbob], by simp [Step.FitsCmd, sBob, hev_cmd],
      by simp [Step.MatchesSetupPeer, sBob], hok_s, ⟨out, rfl⟩, rfl,
      _, [_], [_], hvBob_eq_mvis,
      by rw [hev_kind, hev_input]; exact bme hE_recv nofun (fun _ => nofun),
      ⟨[c.coins], fun _ hp => by cases List.mem_singleton.mp hp; exact coins_ne_nil_of_len_32 hcoins,
        by simp [ev, runEventOf], .cons (bme hE_rng nofun (fun _ => nofun)) .nil⟩,
      by simp only [OutputsMatch, hev_cmd]; exact ⟨_, rfl, bme hE_acc nofun (fun _ => nofun)⟩,
      by rw [hev_input]
         exact preKeyRepresentations_updateFreshAt_of_traceEntriesLt core.hx₄
           (traceEntriesLt_of_reachable interp' S g' tr₄.length core.hc₄.matched.2.1.2.2.1.1 (Nat.le_refl _))
           32 c.coins,
      fun q hq ⟨ek, hek_mem, heq⟩ => by
        rw [hev_input] at hq
        rw [cbadG2_gamma_eq (cbadG2_gammaAgree_of_sigmaFrame interp' S hfr)
          (bobDoneBaseKeys_stampsLt (interp := interp') (S := S) (g := g')
            core.hc₄.matched.2.1.2.2.1.1 (Nat.le_refl _) hek_mem)] at heq
        exact core.hno_done q hq ⟨ek, hek_mem, heq⟩⟩
  have hpre_inv : ∀ u ∈ pre, u.cls = .invisible := fun u hu => by
    simp only [pre, ext4Steps, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> rfl
  refine ⟨g_out, ss' ++ pre ++ [sBob], vis' ++ vBob,
    (explainsM_iff (m := mode)).mpr ⟨core.hmp_out.1, hghost_out,
      ⟨hex'.2.2.1.1, hex'.2.2.1.2.1, hwf_steps, hsf_steps⟩,
      matchesEventsM_snoc_run1 (matchesEventsM_transfer hfr hex'.2.2.2 hReach_setup hex'.2.2.1.2.2.1 hlen_ss'_le)
        hpre_inv hrm_out⟩, ?_⟩
  rw [List.append_assoc]
  refine not_readCollisionCliM_snoc_noDecrypt_any hfr hex'.2.2.1 hex'.2.2.2 hlen_ss'_le ?_ hnrc'
  intro pre₁ m₀ post₁ vis₁ hδ_eq hcol
  dsimp only [pre, ext4Steps] at hδ_eq
  rcases pre₁ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩ <;> simp at hδ_eq
  · cases hδ_eq.1; exact hcol
  · cases hδ_eq.2.1; exact hcol
  · cases hδ_eq.2.2.1; exact hcol
  · cases hδ_eq.2.2.2.1; exact hcol
  · rcases hδ_eq with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    change StepReadsCollisionOn interp' r S g_out (runTrace r (ss' ++ pre)) vis₁
      (honestSaltsOf r (ss' ++ pre)) ev.input sBob at hcol
    rw [Base.runTrace_append, ← htr₄_eq, hev_input] at hcol
    obtain ⟨_, _, _, _, hp₀, _, hct₀, _, hkm₀⟩ := hcol
    exact not_kyberMismatchOn_ext4 core hfr hp hp₀ hct₀ hkm₀

/-! ## Directory Helpers and Top-Level `slot_rpk_no_ua_of_xlateM` -/

private theorem opkUsed_clean_after_rpk_accept {interp : ExternInterpretation} {P : PEParams}
    {r : ProtocolSetup} {accepted : List HwBytes} {t : CliTurn}
    {stB st1 st' : PqParty} {m : PreKeyMessageFields} {inner : SignalMessage}
    {k : ResponderPreKeySecrets} {x' : RecordExtras} {g' : GhostState HwBytes}
    {X : UnreachedPqxdhPrimitives} {rc : BitVec 256} {out : HwBytes}
    (hr : ProtocolSetupWF r) (hinvB : PqPartyInv interp P r accepted r.bob stB (t.dirs r.bob))
    (hoff : t.bobOff = false)
    (hB₀ : PqPartyInv interp P r accepted r.bob { stB with session := none }
      (filesOf (encodeDir P { stB with session := none })))
    (hmod : pqRecvPrekeyModel X P { stB with session := none } m rc = some (some (st', out)))
    (hk : preKeysNamedBy { stB with session := none } m = some k)
    (hmk : markKyberUsed { stB with session := none } m = some st1)
    (hst' : st' = { removeOpk st1 m with peerId := some ⟨⟨m.idPub⟩⟩, session := some (x', g') }) :
    ({ dirs := fun q => if q = r.bob then filesOf (encodeDir P st') else t.dirs q
       sent := t.sent, bobOff := false } : CliTurn).opkUsed r =
      (t.opkUsed r || (rpkNew_preKeyFieldsOf m inner).preKeyId.isSome) := by
  let t_clean' : CliTurn :=
    { dirs := fun q => if q = r.bob then filesOf (encodeDir P st') else t.dirs q
      sent := t.sent, bobOff := false }
  obtain ⟨_, hst'_inv, _⟩ := pqPartyInv_of_pqRecvPrekeyModel_fresh hr.1 hinvB hmod
  have hst'_turn : PqPartyInv interp P r (accepted ++ [djbKey m.baseKey]) r.bob st'
      (t_clean'.dirs r.bob) := by simpa [t_clean'] using hst'_inv
  let t₀ : CliTurn :=
    { dirs := fun q =>
        if q = r.bob then filesOf (encodeDir P { stB with session := none }) else t.dirs q
      sent := t.sent, bobOff := false }
  have hB₀_turn : PqPartyInv interp P r accepted r.bob { stB with session := none }
      (t₀.dirs r.bob) := by simpa [t₀] using hB₀
  have hk_post := pqPartyInv_bob_keysFor_inv hr.1 hB₀_turn hk
  obtain ⟨_, _, _, _, h1_ot, _⟩ :=
    pqPartyInv_bob_markKyberUsed_inv hr.1 hB₀_turn hk_post.spkId_eq hk_post.kpkId_eq hmk
  obtain ⟨_, _, ho_B, _⟩ := hinvB.bob_stores hr.1.symm
  rcases hk_post.opk_cases with ⟨hnone, _⟩ | ⟨hyes, _, hopk_some, _⟩
  · rw [show (rpkNew_preKeyFieldsOf m inner).preKeyId.isSome = false by simp [rpkNew_preKeyFieldsOf, hnone],
      Bool.or_false]
    exact opkUsed_eq_of_pqBobInv_oneTime_eq (stB₁ := st') (stB₂ := stB) hr.1
      (by unfold PqBobInv; exact hst'_turn) (by unfold PqBobInv; rw [hoff]; exact hinvB)
      (by rw [hst']; simp [removeOpk, hnone, h1_ot])
  · rw [show (rpkNew_preKeyFieldsOf m inner).preKeyId.isSome = true by simp [rpkNew_preKeyFieldsOf, hopk_some],
      Bool.or_true]
    exact ((opkUsed_of_pqPartyInv hr.1 hst'_turn).2 hyes).2.mpr (by
      rw [hst']; dsimp only; simp only [removeOpk, hopk_some, h1_ot]
      rcases ho_B with ⟨hno_w, _⟩ | ⟨_, hot_s | hot_n⟩
      · cases hno_w.symm.trans hyes
      · simp [hot_s]
      · simp [hot_n])

private theorem encodeRecordX_lt_2_63_of_rpkAcceptBin {pf : PreKeyFields} {sm : StateAndMessage}
    (hb : RpkAcceptBin pf sm) : sm.state.length < 2 ^ 63 := by
  obtain ⟨_, _, _, _, hinv, _, hsm⟩ := hb.1
  have henc := hinv.2.2.2.2.2.2
  rw [hsm]; dsimp only [encodeRecord, Option.map_some, CryptoVerification.E2E.Record.msgField]
  exact Nat.lt_of_le_of_lt (lenField_length_le 1 _) (by omega)

private theorem head?_ne_of_not_cons {α : Type} {l : List α} {a : α}
    (h : ¬ ∃ tl, l = a :: tl) : l.head? ≠ some a := by
  cases l with
  | nil => simp
  | cons hd tl => intro hh; simp only [List.head?_cons, Option.some.injEq] at hh; exact h ⟨tl, hh ▸ rfl⟩

/-- Bob's non-promote pre-key `recv` slot preserves `PqTurnSim1A` and `UAInvM`, parameterized over
`XlateInvSpecM` and `XlateExcPSpecM`. -/
theorem slot_rpk_no_ua_of_xlateM {mode : UAMode} (hXI : XlateInvSpecM mode)
    (hXP : XlateExcPSpecM mode) : UASlotRpkNOSpecM mode := by
  intro interp P r hext hagree hr t t_clean c i code out files accepted evs_pre
    hsim hbob hcmd hbun hcoins hsb hfb hbca hkind hpqh hno_prom hin hRel
  let interp' := interpOfParams interp P
  let S := compSemOf interp' r
  have hext' : ExternContractsHoldCli interp' := externContractsHoldCli_interpOfParams P hext
  have hagree' : ModelAgree interp' P := (modelAgree_interpOfParams interp P).mpr hagree
  have hSem : SemReady interp' r S := compSemOf_ready interp' r hr
  obtain ⟨hoff, htc, hDir, stB, hinvB, hwfB, heq_recv⟩ :=
    bob_recv_setup hsim hbob hcmd hbun hcoins hfb hbca hin
  subst t_clean
  let hrej_ua (s_in : HwBytes) (rc : BitVec 256) :=
    bob_recv_ua_reject_step (mode := mode) (evs_pre := evs_pre) hr hDir hoff hbob hcmd hinvB
      s_in rc fun _ _ _ _ _ hc₀ hok₀ => rpk_clean_reject c.stdin [] hc₀ hok₀
  let c1 := toCliCallNone c
  let rc := bytesToKey32 c.coins
  have hrej_obs : ∀ {s_in : HwBytes},
      CryptoVerification.SignalSession.Outcome.exited code out files =
        CryptoVerification.SignalSession.Outcome.exited 1 []
          (filesOf (pqRecvInputs P stB s_in rc).files) →
      ∃ t_clean' accepted', PqTurnSim1A interp' P r (CliTurn.after t r c code out files) t_clean' accepted' ∧
        ∀ who ok, SchedFits (callsOf (evs_pre ++ [.run (runEventOf c (some (code, out)))])) who ok →
          UAInvM mode interp' r S who ok t accepted evs_pre →
          UAInvM mode interp' r S who ok t_clean' accepted'
            (evs_pre ++ [.run (runEventOf c (some (code, out)))]) := fun {s_in} hobs => by
    injection hobs with hcode hout hfiles; rw [hcode, hout, hfiles]; exact hrej_ua s_in rc
  have hp := PqModelRel.exited_iff.mp hRel
  unfold StdinBounded at hsb; rw [hcmd] at hsb
  by_cases hw : ∃ body, c.stdin = wireWhisperTag :: body
  · obtain ⟨body, hstdin⟩ := hw
    have hrec_none : t.records r r.bob = none := hkind.resolve_left (by simp [hstdin])
    have hsess_none : stB.session = none := by
      rw [records_of_pqPartyInv hinvB] at hrec_none
      cases hs : stB.session with | none => rfl | some _ => rw [hs] at hrec_none; cases hrec_none
    have hstdin_w : c.stdin = wireWhisper :: body := by rwa [wireWhisper_eq_wireWhisperTag]
    have hobs := hp.recvWhisper stB body rc hwfB (hsb.1 body hstdin) (hstdin_w ▸ heq_recv)
    simp only [pqRecvWhisperModel, hsess_none] at hobs; exact hrej_obs hobs
  · have hnw_tag : c.stdin.head? ≠ some wireWhisperTag := head?_ne_of_not_cons hw
    have hlen_lt : c.stdin.length < 2 ^ 32 := hsb.2.1 hnw_tag
    by_cases hpk : ∃ body, c.stdin = wirePrekey :: body
    · obtain ⟨body, hstdin⟩ := hpk
      have hbody_lt : body.length < 2 ^ 32 := by rw [hstdin, List.length_cons] at hlen_lt; omega
      have heq_body : InputsEquiv i (pqRecvInputs P stB (wirePrekey :: body) rc) := hstdin ▸ heq_recv
      cases hq : parsePreKey body with
      | none => exact hrej_obs (hp.recvPrekeyReject stB body rc hwfB hbody_lt hq heq_body)
      | some q =>
        have hno_fm : ∀ x g, stB.session = some (x, g) → ¬ PqFieldsMatch x g q := fun x g hsess hfm =>
          hno_prom _ q (by rw [records_of_pqPartyInv hinvB, hsess]; rfl)
            (by rw [hstdin]; simpa using hq)
            (hstdin.symm ▸ promoteMatch_of_pqFieldsMatch hwfB hsess hq hfm)
        cases hm : preKeyOfBody? body with
        | none => exact hrej_obs (hp.recvPrekeyUntyped stB body q rc hwfB hbody_lt hq hm hno_fm heq_body)
        | some m =>
          obtain ⟨q₁, hq₁, hv4, hminner, _, _, _, _, hbk_q, _, _⟩ := preKeyOfBody?_some_inv hm
          cases Option.some.inj (hq.symm.trans hq₁)
          have hp_b : parsePreKeyWire (wirePrekey :: body) = some q := by simpa using hq
          have hmlt : m.inner.length + 2048 < 2 ^ 32 := hminner ▸ hsb.2.2.1 q (hstdin ▸ hp_b)
          let stB₀ : PqParty := { stB with session := none }
          let t₀ : CliTurn :=
            { dirs := fun p => if p = r.bob then filesOf (encodeDir P stB₀) else t.dirs p
              sent := t.sent, bobOff := false }
          have hB₀_dir : PqPartyInv interp' P r accepted r.bob stB₀ (filesOf (encodeDir P stB₀)) :=
            { party_eq := hinvB.party_eq, me_eq := hinvB.me_eq, peerId_eq := hinvB.peerId_eq
              alice_stores := fun h => absurd h.symm hr.1, bob_stores := hinvB.bob_stores
              session_reach := (fun _ _ hs => nomatch hs), dir_eq := rfl }
          have hB₀ : PqPartyInv interp' P r accepted r.bob stB₀ (t₀.dirs r.bob) := by
            simpa [t₀] using hB₀_dir
          have hopk₀ : t₀.opkUsed r = t.opkUsed r :=
            opkUsed_eq_of_pqBobInv_oneTime_eq (stB₁ := stB₀) (stB₂ := stB) hr.1
              (by unfold PqBobInv; exact hB₀) (by unfold PqBobInv; rw [hoff]; exact hinvB) rfl
          have hfinish : ∀ {st' : PqParty} {t_clean' : CliTurn} {out' : HwBytes}
              {files' : DirectorySnapshot}
              (hmod : pqRecvPrekeyModel (Xof interp' P) P stB₀ m rc = some (some (st', out')))
              (hbo' : t_clean'.bobOff = false) (hsent_eq : t_clean'.sent = t.sent)
              (hdirs_bob : t_clean'.dirs r.bob = filesOf (encodeDir P st'))
              (hdirs_oth : ∀ p, p ≠ r.bob → t_clean'.dirs p = t.dirs p)
              (mkSim : ∀ (x' : RecordExtras) (g' : GhostState HwBytes),
                st'.session = some (x', g') →
                (encodeRecordUnderExtras (fun _ => x') g').length < 2 ^ 63 →
                PqDirInv interp' P r t_clean' (accepted ++ [q.baseKey.take 33]) →
                PqPartyInv interp' P r (accepted ++ [djbKey m.baseKey]) r.bob st' (t_clean'.dirs r.bob) →
                PqTurnSim1A interp' P r (CliTurn.after t r c 0 out' files') t_clean'
                  (accepted ++ [q.baseKey.take 33])),
              ∃ t_clean'' accepted'',
                PqTurnSim1A interp' P r (CliTurn.after t r c 0 out' files') t_clean'' accepted'' ∧
                ∀ who ok,
                  SchedFits (callsOf (evs_pre ++ [.run (runEventOf c (some (0, out')))])) who ok →
                  UAInvM mode interp' r S who ok t accepted evs_pre →
                  UAInvM mode interp' r S who ok t_clean'' accepted''
                    (evs_pre ++ [.run (runEventOf c (some (0, out')))]) := by
            intro st' t_clean' out' files' hmod hbo' hsent_eq hdirs_bob hdirs_oth mkSim
            obtain ⟨inner, k, x', g', st1, htf, htrust, hk, hdec, hmk, hst'⟩ :=
              pqRecvPrekeyModel_none_ok_inv (rfl : stB₀.session = none) hmod
            obtain ⟨_, hhon_m, hfresh_m, hst_lt, hopk_rem, hcontract₀, hBin_m, hTie_m⟩ :=
              rpkNew_accept_tie_bundle hr hext' hagree' (rpkModelHookBridge_interpOfParams hagree)
                (mlkemOf_interpOfParams interp P) (hmacFnOf_interpOfParams interp P)
                (wfPq_clear_session P hwfB) hB₀ hcoins hmlt htf htrust hk hdec hmk
            rw [hopk₀] at hcontract₀
            have heq_pf := preKeyFieldsEquiv_rpkNew_of_preKeyOfBody? hm hq htf
            have hcontract := heq_pf.recvAcceptContractPure hp_b hcontract₀
            have hBin := heq_pf.rpkAcceptBin hBin_m; have hTie := heq_pf.acceptTieD hTie_m
            have hhon := heq_pf.honestIdentity hcontract₀.parse hp_b hhon_m
            have hfresh := heq_pf.fresh hcontract₀.parse hp_b hfresh_m
            let sm : StateAndMessage :=
              ⟨encodeRecordUnderExtras (fun _ => x') g', preKeyStoreEventsBytes m ++ out'⟩
            obtain ⟨_, hst'_inv, _⟩ := pqPartyInv_of_pqRecvPrekeyModel_fresh hr.1 hinvB hmod
            have hst'_after : PqPartyInv interp' P r (accepted ++ [djbKey m.baseKey]) r.bob st'
                (t_clean'.dirs r.bob) := by simpa [hdirs_bob] using hst'_inv
            obtain ⟨stA, hA⟩ := hDir.1
            have hDir' : PqDirInv interp' P r t_clean' (accepted ++ [q.baseKey.take 33]) := by
              rw [hbk_q]
              exact ⟨⟨stA, by rw [hdirs_oth r.alice hr.1]; exact pqPartyInv_alice_accepted_iff.mp hA⟩,
                ⟨st', by unfold PqBobInv; rw [hbo']; exact hst'_after⟩,
                fun p ha hb => by rw [hdirs_oth p hb]; exact hDir.2.2 p ha hb⟩
            have hsim' := mkSim x' g' (by rw [hst']) (encodeRecordX_lt_2_63_of_rpkAcceptBin hBin_m)
              hDir' hst'_after
            have hleak_eq : t_clean'.leakRecords r =
                fun p => if p = r.bob then some sm.state else t.leakRecords r p := by
              rw [leakRecords_eq_records_of_bobOff_false r hbo',
                leakRecords_eq_records_of_bobOff_false r hoff]
              funext p; by_cases hpb : p = r.bob
              · subst hpb; rw [records_of_pqPartyInv hst'_after, hst']; simp [sm]
              · simp [CliTurn.records, hpb, hdirs_oth p hpb]
            have hopk_eq : t_clean'.opkUsed r =
                (t.opkUsed r || (sm.message[opkRemovedIdx]?).any (· != 0#8)) := by
              have hopk_a : t_clean'.opkUsed r =
                  ({ dirs := fun p => if p = r.bob then filesOf (encodeDir P st') else t.dirs p
                     sent := t.sent, bobOff := false } : CliTurn).opkUsed r :=
                opkUsed_eq_of_bob_agree fun _ _ => by simp [hdirs_bob]
              rw [hopk_a, hopk_rem]
              exact opkUsed_clean_after_rpk_accept (inner := inner) hr hinvB hoff hB₀_dir hmod hk hmk hst'
            refine ⟨t_clean', accepted ++ [q.baseKey.take 33], hsim', fun who ok hsched hua => ?_⟩
            let ev := runEventOf c (some (0, out'))
            obtain ⟨hsched_pre, hwho_k, hok_k, hflat_eq⟩ := schedFits_recv_call hcmd hsched
            have hwho_b : who[(callStarts (flatEvents evs_pre)).length]? = some r.bob :=
              hbob ▸ hwho_k
            have hok_b : ok (callStarts (flatEvents evs_pre)).length = true := by simpa using hok_k
            rcases hua with hcol_pre | ⟨hlive_pre, hpend_pre, ⟨g₀, ss₀, vis₀, hex₀, hnrc₀⟩⟩
            · exact Or.inl (collisionAtCliM_append [.run ev] hcol_pre)
            by_cases hcol : CollisionAfterExplainedPrefixM mode interp' r S (evs_pre ++ [.run ev])
            · exact Or.inl hcol
            obtain ⟨τ₀, ms₀, hex₀_cli, hnrc₀_cli, htr₀, _, _, _⟩ :=
              hXI hr hSem hsched_pre hex₀ hnrc₀
            have hc₀ := explainsCli_toClean hex₀_cli hnrc₀_cli
            have hlive_τ₀ := hlive_pre.cliLiveAt_of_cut ⟨g₀, ms₀, hex₀_cli, hnrc₀_cli⟩
            have hnk₀_on : ¬ KnownBaseKeyOn interp' S g₀ (runTrace r ss₀) q := fun h => by
              obtain ⟨ek, hek, heq⟩ := (knownBaseKey_iff_on htr₀).mpr h
              exact hfresh q hp_b (heq ▸ (hlive_τ₀.2.1.clean g₀ ms₀ hc₀).1.2.1.2.2.2 ek hek)
            have hrep₀_mv := rpk_reps_nonempty_of_contract (S := S) g₀ ms₀ hhon hcontract
            have hrep₀_on : ∃ x, x ∈ preKeyRepresentationsOn interp' r S g₀ (runTrace r ss₀)
                (wirePrekey :: body) :=
              let ⟨x, hx⟩ := hrep₀_mv; ⟨x, preKeyRepresentations_eq htr₀ (wirePrekey :: body) ▸ hx⟩
            have hev_input : ev.input = wirePrekey :: body := by
              simp [ev, runEventOf, runInput, hcmd, hstdin]
            refine Or.inr ⟨hflat_eq ▸ ?_,
              aliceRecordPendingInSession_bob_recvM hr hbob hcmd hsim hsim' hpend_pre, ?_⟩
            · set b : HwBytes := wirePrekey :: body; set d : HwBytes := c.coins
              have hblk_cli : cliEntryEvents c ++ cliExitEvents c 0 out' =
                  [.recv b, .rng d, .accept out'] := by
                simp [cliEntryEvents, cliExitEvents, hcmd, hstdin, b, d]
              have hcs_blk : CoinSplit (cliEntryEvents c ++ cliExitEvents c 0 out')
                  [.recv b, .rng d, .accept out'] := by
                simpa [hstdin, b, d] using coinSplit_rpkNew_accept hcmd
                  (coins_ne_nil_of_len_32 hcontract.d_len) out'
              have hA_of_cut : ∀ {τ_cut : List MachineEvent},
                  (∃ g' ms', ExplainsCli interp' r S who ok (flatEvents evs_pre) τ_cut g' ms' ∧
                    ¬ ReadCollision interp' r S g' ms' τ_cut) →
                  RpkAcceptHypsPure interp' r S who ok (t.leakRecords r) t.sent accepted
                    (t.opkUsed r) τ_cut b sm q d _ out' := fun ⟨g', ms', hex', hnrc'⟩ =>
                { ready := hlive_pre.cliLiveAt_of_cut ⟨g', ms', hex', hnrc'⟩
                  who_cs := (congrArg List.length (callStarts_eq_of_coinSplit hex'.1)) ▸ hwho_b
                  hon := hhon, pqh := hstdin ▸ hpqh, fresh := hfresh, state_lt := hst_lt
                  contract := hcontract }
              have hnexc_mv : ¬ PreKeyStartCollidesOrRejectsMoves interp' r S who ok g₀ ms₀
                  (flatEvents evs_pre) b q := by
                have hexcp := hXP hr hSem hsched hlive_pre hex₀ hnrc₀ hcmd rfl
                  (hev_input.symm ▸ hp_b) hnk₀_on (hev_input.symm ▸ hrep₀_on) hcol τ₀ g₀ ms₀
                  hex₀_cli hnrc₀_cli
                dsimp only [ev] at hev_input; rwa [hev_input] at hexcp
              obtain ⟨τ_star, g_star, ms_star, x_star, hex_s, hnrc_s, hx_s, hnbsc_s⟩ :
                  ∃ τ₁' g' ms' x', ExplainsCli interp' r S who ok (flatEvents evs_pre) τ₁' g' ms' ∧
                    ¬ ReadCollision interp' r S g' ms' τ₁' ∧
                    x' ∈ preKeyRepresentations interp' r S g' ms' b ∧
                    ¬ BobSessionStartCollidesOrImplicitRejects interp' r S g' ms' q x' := by
                by_contra hno
                exact hnexc_mv ⟨hrep₀_mv, fun τ₁' g' ms' hex₁ hnrc₁ x' hx₁ =>
                  Classical.byContradiction fun hnbsc => hno ⟨τ₁', g', ms', x', hex₁, hnrc₁, hx₁, hnbsc⟩⟩
              have hok_star : ok (callStarts τ_star).length = true :=
                (congrArg List.length (callStarts_eq_of_coinSplit hex_s.1)) ▸ hok_b
              obtain ⟨g_out, δ, hfr_out, hclean_out⟩ := rpk_construct_bobStart hext' hr rfl
                (hA_of_cut ⟨g_star, ms_star, hex_s, hnrc_s⟩) (explainsCli_toClean hex_s hnrc_s)
                hx_s hnbsc_s hok_star
              obtain ⟨hex_out, hnrc_out⟩ := outcomeFaithfulCli_of_goodExit0Cut hex_s hcs_blk
                (GoodStepCut.callRecvAccept (w := b) (mid := [.rng d]) (out_ev := .accept out')
                  (Or.inr ⟨d, rfl, hcontract.d_len⟩) rfl hok_star)
                (Or.inr rfl) hfr_out hclean_out
              refine ⟨hblk_cli ▸ noAdjRng_append_triple_rng hlive_pre.noAdjRng
                  (by simp [eventKind]) (by simp [eventKind]),
                ⟨τ_star ++ [.recv b, .rng d, .accept out'], g_out,
                  sanitizeMoves (setupTrace r) ms_star ++ δ, hex_out, hnrc_out⟩,
                fun τ' ⟨g', ms', hex', hnrc'⟩ => ?_⟩
              rw [hblk_cli] at hex'
              obtain ⟨τ'_pre, τ₂, ms'_pre, δ', rfl, rfl, _, hcs₂, hex'_pre, hc'_pre, _, hB'⟩ :=
                explainsCli_clean_split_recv hex' hnrc'
              have hA'_pre := hA_of_cut ⟨g', ms'_pre, hex'_pre, hc'_pre.2⟩
              have hblk'_eq : (.recv b :: τ₂) = [.recv b, .rng d, .accept out'] :=
                recv_accept_blk_eq hcontract.parse hcontract.d_len hfresh hA'_pre.who_cs
                  (hA'_pre.ready.2.1.clean g' ms'_pre hc'_pre).1.2.1
                  (.keep (fun _ h => by cases h) hcs₂) hB' hex'.2.1.2.2.1
                  hex'.2.1.2.2.2.1 hex'.2.2.2
              rw [hblk'_eq]
              exact ⟨by rw [hleak_eq, hsent_eq]
                        exact rpk_accept_cRel_of_not_kyberMismatch hext' hr rfl hA'_pre hBin hTie,
                by rw [hopk_eq]; exact rpk_accept_cOpk hA'_pre⟩
            · have hnexc : ¬ PreKeyStartCollidesOrRejectsM mode interp' r S g₀ ss₀ evs_pre
                  c.stdin q := fun hexc => hcol ((collisionAfterM_iff (m := mode)).mpr
                ⟨evs_pre, ev, [], g₀, ss₀, vis₀, rfl, hex₀, by
                  have hev_cmd : ev.cmd = .recv (peerOf r r.bob) := hcmd
                  rw [nextEventCollidesM_iff, hev_cmd, hev_input]
                  exact ⟨⟨out', rfl⟩, Or.inr ⟨q, hp_b, Or.inr ⟨hnk₀_on, hstdin ▸ hexc⟩⟩⟩⟩)
              obtain ⟨g', ss', vis', hex', hnrc', x', hx'_on, hnbsc_on⟩ :
                  ∃ g' ss' vis', ExplainsM mode interp' r S g' ss' vis' evs_pre ∧
                    ¬ ReadCollisionCliM mode interp' r S g' ss' evs_pre ∧
                    ∃ x' ∈ preKeyRepresentationsOn interp' r S g' (runTrace r ss') c.stdin,
                      ¬ BobSessionStartCollidesOrImplicitRejectsOn interp' r S g'
                          (runTrace r ss') vis' (honestSaltsOf r ss') q x' := by
                by_contra hnone
                exact hnexc ((preKeyExcM_iff (m := mode)).mpr
                  ⟨hstdin.symm ▸ hrep₀_on, fun g' ss' vis' hex' hnrc' x' hx' =>
                    Classical.byContradiction fun hnbsc =>
                      hnone ⟨g', ss', vis', hex', hnrc', x', hx', hnbsc⟩⟩)
              exact rpk_no_live_accept hext' hr hSem rfl hXI hsched_pre hwho_b hlive_pre hbob hcmd
                hcoins (hstdin.symm ▸ hp_b) (hstdin.symm ▸ hfresh) (hstdin.symm ▸ hcontract)
                hex' hnrc' hx'_on hnbsc_on
          cases hsess : stB.session with
          | none =>
            have hobs := hp.recvPrekeyParsed (Xof interp' P) stB body m rc hwfB hbody_lt hm hmlt
              (fun _ _ hs => by rw [hsess] at hs; cases hs) heq_body
            rcases exited_eq_pqObserve_iff.mp hobs with
                ⟨_, rfl, rfl, rfl⟩ | ⟨st', _, hmod, rfl, rfl, rfl⟩
            · exact hrej_ua _ _
            · have hrec_none : t.records r r.bob = none := by rw [records_of_pqPartyInv hinvB, hsess]; rfl
              have hnnm : ∀ c', ¬ PreKeyNoMatch r t c' := fun _ ⟨_, _, _, _, hs, _⟩ => by
                rw [hrec_none] at hs; cases hs
              have hstB_eq : stB₀ = stB := by cases stB; cases hsess; rfl
              have hmod' : pqRecvPrekeyModel (Xof interp' P) P stB₀ m rc = some (some (st', out)) := by
                rwa [hstB_eq]
              obtain ⟨_, _, hsub⟩ := pqPartyInv_of_pqRecvPrekeyModel_fresh hr.1 hinvB hmod'
              let files_acc := filesOf ((pqRecvInputs P stB (wirePrekey :: body) rc).files ++ encodeDir P st')
              have hscr : scrub files_acc = filesOf (encodeDir P st') :=
                scrub_filesOf_pqInputs_accept P stB st' _ [] _ _ (fun _ h => nomatch h)
                  (fun _ h => nomatch h) hsub
              have hbo' : (t.after r c1 0 out files_acc).bobOff = false := by
                simp [CliTurn.after, hoff, hnnm c1]
              exact hfinish (t_clean' := t.after r c1 0 out files_acc) hmod' hbo'
                (by simp [CliTurn.after, c1, toCliCallNone, hcmd])
                (by simp [CliTurn.after, c1, toCliCallNone, hbob, hscr])
                (fun p hpb => by simp [CliTurn.after, c1, toCliCallNone, hbob, hpb])
                fun _ _ _ _ hDir' _ => by
                  rw [afterD3_eq_after_of_not_noMatch (hnnm c) (hnnm c1)]
                  exact pqTurnSim1A_refl hDir' hbo'
          | some xg =>
            rcases xg with ⟨x, g⟩
            have hnomatch : ¬ PqSessionMatches x g m := fun hsm =>
              hno_fm x g hsess ((pqFieldsMatch_iff_pqSessionMatches x g hq hm).mpr hsm)
            have hrec_bob : t.records r r.bob = some (encodeRecordUnderExtras (fun _ => x) g) := by
              rw [records_of_pqPartyInv hinvB, hsess]; rfl
            have hlen_in := (hwfB.1 x g hsess).2.2
            have hpknm3 : PreKeyNoMatch r t c :=
              ⟨hbob, ⟨peerOf r r.bob, hcmd⟩, hnw_tag, encodeRecordUnderExtras (fun _ => x) g,
                hrec_bob, fun hp_m => hno_fm x g hsess
                  (pqFieldsMatch_of_promoteMatch_v4 hwfB hsess hq hv4 (hstdin ▸ hp_m))⟩
            obtain ⟨hob_ex, hnmsf⟩ := hp.recvPrekeyParsedNoMatch (Xof interp' P) stB x g body m rc
              hwfB hsess hbody_lt hm hmlt hnomatch heq_body
            rcases observedExcept_exited_iff.mp hob_ex with
                ⟨_, rfl, rfl, rfl⟩ | ⟨st', _, hmod, rfl, rfl, hag⟩
            · exact hrej_ua _ _
            · obtain ⟨_, _, hsub⟩ := pqPartyInv_of_pqRecvPrekeyModel_fresh hr.1 hinvB hmod
              have hag_scr := scrub_agreeExcept_pqInputs_accept P stB st'
                (.recv (partyAddress stB.party.other)) [] (keyToBytes32 rc) (wirePrekey :: body)
                files hinvB.party_eq (fun _ h => nomatch h) (fun _ h => nomatch h) hsub hag
              let t_clean' : CliTurn :=
                { dirs := fun p => if p = r.bob then filesOf (encodeDir P st') else t.dirs p
                  sent := t.sent, bobOff := false }
              exact hfinish (t_clean' := t_clean') hmod rfl rfl (by simp [t_clean'])
                (fun p hpb => by simp [t_clean', hpb])
                fun x' g' hst'_sess hlen'_63 hDir_clean' hst'_turn =>
                  { dirInv := hDir_clean', clean_bobOff := rfl
                    sent_eq := by simp [t_clean', CliTurn.after, hcmd]
                    dirs_other := fun p hpb => by
                      have hpc : p ≠ c.party := hbob ▸ hpb; simp [t_clean', CliTurn.after, hpb, hpc]
                    bobOff_false_eq := fun hbo' => by
                      have hbo_t : (CliTurn.after t r c 0 out files).bobOff = true := by
                        simp [CliTurn.after, hpknm3]
                      cases hbo_t.symm.trans hbo'
                    bob_nonSession := fun path hsp => by
                      simpa [t_clean', CliTurn.after, hbob] using hag_scr path hsp
                    strip_eq := by
                      have hsess_file_bob : files (sessionPathOf r r.bob) =
                          some (noMatchRecordBytes x g x' g') := by
                        rw [sessionPathOf_eq_sessionFile, ← hinvB.party_eq]
                        exact hnmsf st' out x' g' hmod hst'_sess 0 out files rfl
                      have hrec_after_bob : (CliTurn.after t r c 0 out files).records r r.bob =
                          some (noMatchRecordBytes x g x' g') := by
                        unfold CliTurn.records
                        simp only [CliTurn.after, hbob, ↓reduceIte, scrub_sessionPathOf,
                          hsess_file_bob, noMatchRecordBytes_ne_nil]
                      have hrec_clean'_bob : t_clean'.leakRecords r r.bob =
                          some (encodeRecordUnderExtras (fun _ => x') g') := by
                        rw [leakRecords_eq_records_of_bobOff_false r rfl,
                          records_of_pqPartyInv hst'_turn, hst'_sess]; rfl
                      funext p; by_cases hpb : p = r.bob
                      · subst hpb; unfold pureStripPrev
                        rw [hrec_after_bob, hrec_clean'_bob, Option.map_some, Option.map_some,
                          pureStripBytes_noMatchRecordBytes hlen_in hlen'_63,
                          pureStripBytes_encodeRecordX hlen'_63]
                      · have hpc : p ≠ c.party := hbob ▸ hpb; unfold pureStripPrev
                        rw [leakRecords_eq_records_of_bobOff_false r (rfl : t_clean'.bobOff = false)]
                        simp [CliTurn.records, CliTurn.after, t_clean', hpb, hpc] }
    · exact hrej_obs (hp.recvOther stB c.stdin rc hwfB hlen_lt
        (by rwa [wireWhisper_eq_wireWhisperTag]) (head?_ne_of_not_cons hpk) heq_recv)

/-- Bob's non-promote pre-key `recv` slot preserves `PqTurnSim1A` and `UAInv`. -/
theorem slot_rpk_no_ua : UASlotRpkNOSpec :=
  slot_rpk_no_ua_of_xlateM (mode := .classical)
    Symbolic.Proofs.Swarm.UA.XlateInv.xlate_inv
    Symbolic.Proofs.Swarm.UA.XlateInv.xlate_exc_p

end Symbolic.Proofs.Swarm.UA.SlotRpkNO
