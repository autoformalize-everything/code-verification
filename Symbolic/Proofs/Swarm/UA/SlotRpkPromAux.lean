/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.UA.Core.VariantDefs
public import Symbolic.Proofs.Swarm.UA.Defs
public import Symbolic.Proofs.Swarm.CREF.CBad -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.CBadG2.Frame -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.CBadReadableBridge -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.ModelRel -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RelPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.Coinsplit.Lift.Defs -- proof-setup: allow-public-import
public import Symbolic.Proofs.SpecLemmas.Refinement.Composed.MatchedPrefix -- proof-setup: allow-public-import
public import Symbolic.Proofs.Refinement.Composed.Cli.LeakRecordsCompat -- proof-setup: allow-public-import
public import Symbolic.Proofs.Refinement.Composed.Cli.ParD3RpkSlot -- proof-setup: allow-public-import
import DY.Trace.Basic
import DY.Trace.Manipulation
import DY.Actions.Network
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.Network
import Symbolic.Proofs.Refinement.Composed.Cli.ParD3PureGates
import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
import Symbolic.Proofs.Swarm.CREF.CBadG2.Stamps
import Symbolic.Proofs.Swarm.CREF.Cli.DirStepAux
import Symbolic.Proofs.Swarm.CREF.Cli.DirStepBridge
import Symbolic.Proofs.Swarm.CREF.SendWire.WhisperPure
import Symbolic.Proofs.Swarm.CREF.TR.FreshSigma
import Symbolic.Proofs.Swarm.CREF.TR.FreshSigmaReach
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil
import Symbolic.Proofs.Swarm.Coinsplit.Lift.SlotCommonBase
import Symbolic.Proofs.Swarm.CREF.TR.GhostsPure
import Symbolic.Proofs.Swarm.UA.BI.Step
import Symbolic.Proofs.Swarm.UA.Base
import Symbolic.Proofs.Swarm.UA.PendingPreKey
import Symbolic.Proofs.Swarm.UA.SlotInitTransfer
import Symbolic.Proofs.Swarm.UA.XlateMovesToCli
import Symbolic.Proofs.Swarm.UA.XlateSteps

/-!
# Receive and Pre-Key Slot Auxiliary Lemmas

Shared helpers for whisper, non-promote, and session-promotion `recv` slots: schedule/flattening
facts, move-to-step pre-key predicate bridges, `ReadCollisionCliM` preservation across rejected,
non-decrypting, and accepting `recv` runs, `AliceRecordPendingInSession` preservation across Bob
`recv` calls, clean-explanation extraction from `¬ SignalMsgAcceptedOnlyViaCollisionM`, and
shared Bob `recv` setup and reject-step wrappers.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Swarm.UA.SlotRpkPromAux

open CryptoProofLib.Refinement (ExternInterpretation)
open _root_.DY (Bytes Participant ExecTrace)
open _root_.DY.Libsignal (HwBytes)
open _root_.DY.Libsignal.HwEvents (RunEvent CliEvent MachineEvent)
open scoped _root_.DY.Libsignal.Composed _root_.DY.Libsignal.Composed.Refinement
open _root_.DY.Libsignal.Composed (reachability)
open _root_.DY.Libsignal.TripleRatchet (TRSignalMsg parseTrSignalMsg)
open _root_.DY.Libsignal.Composed.Refinement (ProtocolSetup Ghost OpaqueSymbolSemantics Step VisEntry
  Move ProtocolSetupWF ModelRunWF StepsWF BundlePreKeyIds activeBundleIds RunRejected Clean
  runSteps runTrace runTraceMoves setupTrace PreKeyFields KnownBaseKey KnownBaseKeyOn
  recvRepresentations recvRepresentationsOn RecvCollision RecvCollisionOn ReselectCollision
  ReselectCollisionOn honestSaltsOf honestKeysOf prefixTerms principalTerms whisperTrials
  stepView runWrapped callStarts eventKind parsePreKeyWire bobDoneBaseKeys ecKey pubBytes
  secretBytes gamma ReadCollision ModelAcceptsTermAfterCoinSplit)
open _root_.DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open _root_.DY.Libsignal.Composed.Refinement.Cli (CliTurn CliCall DirectorySnapshot runEventOf
  runInput cliEntryEvents cliExitEvents StepReadsCollisionOn FilesBounded InputsFor InputsEquiv
  peerOf scrub ExternContractsHoldCli CoinSplit ExplainsCli RngLengthsFaithfulCli
  SignalMsgAcceptedOnlyViaCollisionMoves)
open _root_.DY.Libsignal.Composed.Refinement.Cli.ParD3 (PqTurnSim1A afterD3_eq_self_of_recv_exit1
  inputsFor_toCliCallNone pqTurnSim1A_refl toCliCallNone)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (GhostState SignalMessage)
open CryptoVerification.E2E (PEParams RecordExtras)
open CryptoVerification.SignalSession (Address Inputs PqParty PqxdhPartyInSpecDomain encodeDir
  filesOf partyAddress pqRecvInputs)
open Proofs.libsignal.Hooks2 (cryptoOf')
open Symbolic.Swarm.COMPOSED.CompTrace (NetEntry NetE at?_append_cases proj_inj_eq)
open Symbolic.Swarm.CREF (AcceptCollision CBadSigmaFrame COpkRelC PureCRel RawDecryptMatched
  SemReady XplBlock cleanBy_snoc_decrypt compSemOf cbadG2_stampsLt_getMessageSentAt_of_entries)
open Symbolic.Swarm.CREF.Cli (PqBobInv PqDirInv PqPartyInv inputsEquiv_pqRecvInputs
  interpOfParams keyToBytes32_bytesToKey32 peerOf_eq_addrE_other pqSession
  scrub_filesOf_pqInputs_reject wfPq_of_pqPartyInv)
open Symbolic.Swarm.CREF.CliPure (acceptsVia_of_rawWitness cBadG2_of_rawWitness)
open Symbolic.Swarm.CREF.CliPure.TR.PureRecvEval (pureDrawsCoins)
open Symbolic.Swarm.CREF.TR (setupTrace_reachable)
open Symbolic.Swarm.CREF.TR.FreshSigma (traceEntriesLt_of_reachable traceEntriesLt_knows)
open Symbolic.Swarm.Coinsplit.S1 (NoAdjRng callStarts_eq_of_coinSplit coinSplit_blk_of_draw
  noAdjRng_append_triple_rng)
open Symbolic.Swarm.Coinsplit.Lift (BinarySessionDecryptOk CliLiveAtCli GoodStepCut
  explainsCli_toClean)
open Symbolic.Swarm.Coinsplit.Lift.L02 (outcomeFaithfulCli_of_goodExit0Cut)
open Symbolic.Proofs.Swarm.Coinsplit.Lift.SlotCommonBase (cBad_cli_reselect_full
  exit1_cliLiveAtCli explainsCli_clean_split_recv not_acceptCollision_of_bridgeC)
open Symbolic.Proofs.Swarm.UA.Core.VariantDefs (envVis matchesEventsAtM_nil
  matchesEventsAtM_run1 matchesEventsAtM_run0 matchesEventsAtM_env matchesEventsAtM_rec
  matchesEventsAtM_cases envMatchesM_cls envMatchesM_vis explainsM_iff readCollisionCliM_iff
  modelAcceptsM_iff signalMsgExcM_iff repsCollideM_iff matchesEventsAtM_append_invisible
  collisionAtCliM_append explainsM_snoc_rejected)
open Symbolic.Proofs.Swarm.UA.Defs (AliceRecordPendingInSession SchedFits callsOf flatEvents
  failedSend UAMode MatchesEventsAtM MatchesEventsM ExplainsM ReadCollisionCliM
  ModelAcceptsTermAfterAttackerSendsM SignalMsgAcceptedOnlyViaCollisionM
  CollisionAfterExplainedPrefixM UAInvM XlateInvSpecM)
open Symbolic.Proofs.Swarm.UA.Base (callsOf_append callsOf_run_call schedFits_of_append
  flatEvents_append flatEvents_run_call failedSend_runEventOf callStarts_flatEvents_length
  runSteps_append runTrace_append)
open Symbolic.Proofs.Swarm.UA.SlotInitTransfer (runSteps_le runSteps_reachable stepsWF_append_iff
  matchesEventsM_visStampsLt matchesEventsM_transfer recvCollisionOn_transfer
  stepReadsCollisionOn_transfer)
open Symbolic.Proofs.Swarm.UA.XlateMovesToCli (acceptsViaCoinSplit_to_acceptsViaCliM)
open Symbolic.Proofs.Swarm.UA.XlateSteps (honestKeysOf_append recvRepresentations_eq
  recvCollision_iff reselectCollision_iff)

/-! ## Schedule and Pre-Key Predicate Bridges -/

/-- Schedule and event-flattening consequences for any non-failed-send call `c`. -/
theorem schedFits_nonSend_call {c : CliCall} {code : Nat} {out : HwBytes}
    {evs_pre : List CliEvent} {who : List Participant} {ok : Nat → Bool}
    (hfs : failedSend (runEventOf c (some (code, out))) = false)
    (hfit : SchedFits (callsOf (evs_pre ++ [.run (runEventOf c (some (code, out)))])) who ok) :
    SchedFits (callsOf evs_pre) who ok ∧
      who[(callStarts (flatEvents evs_pre)).length]? = some c.party ∧
      ok (callStarts (flatEvents evs_pre)).length = decide (code = 0) ∧
      flatEvents (evs_pre ++ [.run (runEventOf c (some (code, out)))]) =
        flatEvents evs_pre ++ (cliEntryEvents c ++ cliExitEvents c code out) := by
  rw [callsOf_append, callsOf_run_call c code out hfs] at hfit
  have hk_eq := callStarts_flatEvents_length evs_pre
  refine ⟨schedFits_of_append hfit, ?_, ?_, ?_⟩
  · rw [hk_eq]
    obtain ⟨_, hwho⟩ := hfit.1
    rw [List.map_append, List.map_cons, List.map_nil, List.append_assoc] at hwho
    rw [← hwho, List.getElem?_append_right (by simp), List.length_map, Nat.sub_self]; rfl
  · rw [hk_eq]; exact hfit.2 _ c.party (decide (code = 0)) (by simp)
  · rw [flatEvents_append, flatEvents_run_call c code out hfs]

/-- Schedule and event-flattening consequences for any `recv` call `c`. -/
theorem schedFits_recv_call {c : CliCall} {peer : Address} {code : Nat} {out : HwBytes}
    {evs_pre : List CliEvent} {who : List Participant} {ok : Nat → Bool}
    (hcmd : c.cmd = .recv peer)
    (hfit : SchedFits (callsOf (evs_pre ++ [.run (runEventOf c (some (code, out)))])) who ok) :
    SchedFits (callsOf evs_pre) who ok ∧
      who[(callStarts (flatEvents evs_pre)).length]? = some c.party ∧
      ok (callStarts (flatEvents evs_pre)).length = decide (code = 0) ∧
      flatEvents (evs_pre ++ [.run (runEventOf c (some (code, out)))]) =
        flatEvents evs_pre ++ (cliEntryEvents c ++ cliExitEvents c code out) :=
  schedFits_nonSend_call (Bool.eq_false_iff.mpr fun h => by
    obtain ⟨⟨_, hsend⟩, _⟩ := (failedSend_runEventOf c code out).mp h
    rw [hcmd] at hsend; cases hsend) hfit

theorem knownBaseKey_iff_on {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ms : List Move} {ss : List Step} {p : PreKeyFields}
    (htr : runTraceMoves r ms = runTrace r ss) :
    KnownBaseKey interp r S g ms p ↔ KnownBaseKeyOn interp S g (runTrace r ss) p := by
  unfold KnownBaseKey KnownBaseKeyOn; rw [htr]

/-! ## Non-Invisible Cut Uniqueness and `ReadCollisionCliM` Preservation -/

theorem not_readCollisionCliM_snoc_rejected {mode : UAMode} {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step}
    {evs : List CliEvent} {ev : RunEvent}
    (hrej : RunRejected ev) (hnrc : ¬ ReadCollisionCliM mode interp r S g ss evs) :
    ¬ ReadCollisionCliM mode interp r S g ss (evs ++ [.run ev]) := by
  intro hrc
  obtain ⟨evs₁, ev₀, evs₂, ss₁, ss₂, m, vis₁, out₀,
    heq, hss, hcmd₀, hexit₀, hme₁, hcol⟩ := (readCollisionCliM_iff (m := mode)).mp hrc
  rcases List.eq_nil_or_concat evs₂ with rfl | ⟨evs₂', last, rfl⟩
  · have hlast : [CliEvent.run ev] = [CliEvent.run ev₀] := List.append_inj_right' heq rfl
    cases hlast; exact hrej out₀ hexit₀
  · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at heq
    exact hnrc ((readCollisionCliM_iff (m := mode)).mpr ⟨evs₁, ev₀, evs₂', ss₁, ss₂, m, vis₁, out₀,
      List.append_inj_left' heq rfl, hss, hcmd₀, hexit₀, hme₁, hcol⟩)

private def isActiveEvent : CliEvent → Bool
  | .env _ => true
  | .run ev => match ev.exit with | some (0, _) => true | _ => false

private def isNonInvisible (s : Step) : Bool := s.cls != .invisible

private theorem filter_nonInvisible_eq_nil {ss : List Step}
    (hinv : ∀ x ∈ ss, x.cls = .invisible) : ss.filter isNonInvisible = [] :=
  List.filter_eq_nil_iff.mpr fun x hx => by unfold isNonInvisible; rw [hinv x hx]; decide

private theorem matchesEventsM_filter_nonInvisible_length {mode : UAMode}
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {initIds : Option BundlePreKeyIds} {tr : ExecTrace} {ss : List Step}
    {evs : List CliEvent} {vis : List VisEntry}
    (hme : MatchesEventsAtM mode interp r S g initIds tr ss evs vis) :
    (ss.filter isNonInvisible).length = (evs.filter isActiveEvent).length := by
  refine matchesEventsAtM_rec
    (P := fun _ _ ss evs _ => (ss.filter isNonInvisible).length = (evs.filter isActiveEvent).length)
    ?_ ?_ ?_ ?_ hme
  · intro _ _ _ hinv; rw [filter_nonInvisible_eq_nil hinv]; rfl
  · intro _ _ pre s _ ev _ _ _ hpre hrm _ ih
    obtain ⟨_, hex⟩ := hrm.2.2.2.2.2.1
    have hs : isNonInvisible s = true := by unfold isNonInvisible; rw [hrm.1]; decide
    simp [filter_nonInvisible_eq_nil hpre, hs, isActiveEvent, hex, ih]
  · intro _ _ pre _ ev _ _ hpre hrej _ ih
    have hact : isActiveEvent (.run ev) = false := by
      rcases hex : ev.exit with _ | ⟨_ | _, out⟩
      · simp [isActiveEvent, hex]
      · exact absurd hex (hrej out)
      · simp [isActiveEvent, hex]
    simp [filter_nonInvisible_eq_nil hpre, hact, ih]
  · intro _ _ pre s _ ev _ _ _ hpre hem _ ih
    have hs : isNonInvisible s = true := by
      unfold isNonInvisible; rw [envMatchesM_cls hem]; decide
    have hact : isActiveEvent (.env ev) = true := rfl
    simp [filter_nonInvisible_eq_nil hpre, hs, hact, ih]

private theorem matchesEventsM_cons_invisible {mode : UAMode} {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {initIds : Option BundlePreKeyIds}
    {tr : ExecTrace} {x : Step} {ss : List Step} {evs : List CliEvent} {vis : List VisEntry}
    (hx : x.cls = .invisible)
    (hme : MatchesEventsAtM mode interp r S g initIds tr (x :: ss) evs vis) :
    MatchesEventsAtM mode interp r S g initIds (x.next tr) ss evs vis := by
  refine matchesEventsAtM_rec
    (P := fun initIds tr xs evs vis =>
      ∀ {x ss}, xs = x :: ss → x.cls = .invisible →
        MatchesEventsAtM mode interp r S g initIds (x.next tr) ss evs vis)
    ?_ ?_ ?_ ?_ hme rfl hx
  · intro _ _ _ hinv x ss hxs _; subst hxs
    exact matchesEventsAtM_nil fun y hy => hinv y (List.mem_cons_of_mem x hy)
  · intro _ _ pre _ _ _ _ _ _ hpre hrm hrest _ x ss hxs hx
    rcases pre with _ | ⟨_, _⟩
    · cases hxs; rw [hrm.1] at hx; cases hx
    · cases hxs; exact matchesEventsAtM_run1 (fun y hy => hpre y (List.mem_cons_of_mem _ hy)) hrm hrest
  · intro _ _ pre _ _ _ _ hpre hrej hrest ih x ss hxs hx
    rcases pre with _ | ⟨_, _⟩
    · exact matchesEventsAtM_run0 (pre := []) (fun _ h => nomatch h) hrej (ih hxs hx)
    · cases hxs; exact matchesEventsAtM_run0 (fun y hy => hpre y (List.mem_cons_of_mem _ hy)) hrej hrest
  · intro _ _ pre _ _ _ _ _ _ hpre hem hrest _ x ss hxs hx
    rcases pre with _ | ⟨_, _⟩
    · cases hxs; rw [envMatchesM_cls hem] at hx; cases hx
    · cases hxs; exact matchesEventsAtM_env (fun y hy => hpre y (List.mem_cons_of_mem _ hy)) hem hrest

private theorem matchesEventsM_vis_nonInvisible {mode : UAMode} {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {initIds : Option BundlePreKeyIds}
    {tr : ExecTrace} {x : Step} {ss : List Step}
    {ev₀ : CliEvent} {evs' : List CliEvent} {vis : List VisEntry}
    (hx : x.cls ≠ .invisible)
    (hme : MatchesEventsAtM mode interp r S g initIds tr (x :: ss) (ev₀ :: evs') vis) :
    (∃ ev, ev₀ = .run ev ∧ RunRejected ev ∧
      MatchesEventsAtM mode interp r S g initIds tr (x :: ss) evs' vis) ∨
    (∃ ev vs initIds', ev₀ = .run ev ∧ (∃ out, ev.exit = some (0, out)) ∧
      vis = stepView x tr (runWrapped ev) ++ vs ∧
      MatchesEventsAtM mode interp r S g initIds' (x.next tr) ss evs' vs) ∨
    (∃ ev vs, ev₀ = .env ev ∧ vis = envVis x tr ev ++ vs ∧
      MatchesEventsAtM mode interp r S g initIds (x.next tr) ss evs' vs) := by
  rcases matchesEventsAtM_cases hme with
    ⟨hevs, _, _⟩ | ⟨pre, _, _, ev, _, _, vs, hxs, hevs, rfl, hpre, hrm, hrest⟩ |
    ⟨pre, _, ev, _, hxs, hevs, hpre, hrej, hrest⟩ |
    ⟨pre, _, _, ev, _, _, vs, hxs, hevs, rfl, hpre, hem, hrest⟩
  · cases hevs
  · cases hevs; rcases pre with _ | ⟨p₀, _⟩
    · cases hxs
      exact Or.inr (Or.inl ⟨ev, vs, _, rfl, hrm.2.2.2.2.2.1, congrArg (· ++ vs) hrm.2.2.2.2.2.2.1, hrest⟩)
    · have hp₀ := hpre p₀ List.mem_cons_self; cases hxs; exact absurd hp₀ hx
  · cases hevs; rcases pre with _ | ⟨p₀, _⟩
    · subst hxs; exact Or.inl ⟨ev, rfl, hrej, hrest⟩
    · have hp₀ := hpre p₀ List.mem_cons_self; cases hxs; exact absurd hp₀ hx
  · cases hevs; rcases pre with _ | ⟨p₀, _⟩
    · cases hxs; exact Or.inr (Or.inr ⟨ev, vs, rfl, congrArg (· ++ vs) (envMatchesM_vis hem), hrest⟩)
    · have hp₀ := hpre p₀ List.mem_cons_self; cases hxs; exact absurd hp₀ hx

private theorem matchesEventsM_nil_steps_inv {mode : UAMode} {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {initIds : Option BundlePreKeyIds}
    {tr : ExecTrace} {ev₀ : CliEvent} {evs' : List CliEvent} {vis : List VisEntry}
    (hme : MatchesEventsAtM mode interp r S g initIds tr [] (ev₀ :: evs') vis) :
    MatchesEventsAtM mode interp r S g initIds tr [] evs' vis := by
  rcases matchesEventsAtM_cases hme with
    ⟨h, _, _⟩ | ⟨pre, _, _, _, _, _, _, hxs, _, _, _, _, _⟩ |
    ⟨pre, _, _, _, hxs, hevs, _, _, hrest⟩ | ⟨pre, _, _, _, _, _, _, hxs, _, _, _, _, _⟩
  · cases h
  · cases pre <;> simp at hxs
  · cases hevs; rcases List.append_eq_nil_iff.mp hxs.symm with ⟨rfl, rfl⟩; exact hrest
  · cases pre <;> simp at hxs

private theorem matchesEventsM_vis_unique {mode : UAMode} {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g₁ g₂ : Ghost} :
    ∀ {evs : List CliEvent} {ss : List Step} {initIds₁ initIds₂ : Option BundlePreKeyIds}
      {tr : ExecTrace} {vis₁ vis₂ : List VisEntry},
      MatchesEventsAtM mode interp r S g₁ initIds₁ tr ss evs vis₁ →
      MatchesEventsAtM mode interp r S g₂ initIds₂ tr ss evs vis₂ →
      vis₁ = vis₂
  | [], _, _, _, _, _, _, h₁, h₂ => by
    have hnil : ∀ {g id tr ss vis}, MatchesEventsAtM mode interp r S g id tr ss [] vis → vis = [] :=
      fun h => by
        rcases matchesEventsAtM_cases h with ⟨_, rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, h, _⟩ |
          ⟨_, _, _, _, _, h, _⟩ | ⟨_, _, _, _, _, _, _, _, h, _⟩ <;> first | rfl | cases h
    rw [hnil h₁, hnil h₂]
  | _ :: _, ss, initIds₁, initIds₂, tr, vis₁, vis₂, h₁, h₂ => by
    induction ss generalizing initIds₁ initIds₂ tr vis₁ vis₂ with
    | nil =>
      exact matchesEventsM_vis_unique (matchesEventsM_nil_steps_inv h₁)
        (matchesEventsM_nil_steps_inv h₂)
    | cons x ss' ih_ss =>
      by_cases hx : x.cls = .invisible
      · exact @ih_ss initIds₁ initIds₂ (x.next tr) vis₁ vis₂
          (matchesEventsM_cons_invisible hx h₁) (matchesEventsM_cons_invisible hx h₂)
      · rcases matchesEventsM_vis_nonInvisible hx h₁ with
            ⟨_, rfl, hrej₁, hr₁⟩ | ⟨_, _, _, rfl, ⟨_, hex₁⟩, rfl, hr₁⟩ | ⟨_, _, rfl, rfl, hr₁⟩ <;>
        rcases matchesEventsM_vis_nonInvisible hx h₂ with
            ⟨_, heq, hrej₂, hr₂⟩ | ⟨_, _, _, heq, ⟨_, hex₂⟩, rfl, hr₂⟩ | ⟨_, _, heq, rfl, hr₂⟩ <;>
        cases heq
        · exact matchesEventsM_vis_unique hr₁ hr₂
        · exact absurd hex₂ (hrej₁ _)
        · exact absurd hex₁ (hrej₂ _)
        · rw [matchesEventsM_vis_unique hr₁ hr₂]
        · rw [matchesEventsM_vis_unique hr₁ hr₂]

private theorem honestKeysOf_map_network :
    ∀ (ext : List Bytes) (tr : ExecTrace), honestKeysOf tr (ext.map Step.network) = []
  | [], _ => rfl
  | _ :: ext, tr => by
    simp [honestKeysOf, Step.publishedSpqrKey?, honestKeysOf_map_network ext]

private theorem prefixTerms_runSteps_network {r : ProtocolSetup} {vis : List VisEntry} :
    ∀ (ext : List Bytes) (tr : ExecTrace),
      prefixTerms r (runSteps (ext.map Step.network) tr) vis = prefixTerms r tr vis
  | [], _ => rfl
  | _ :: ext, tr => by
    simp only [List.map_cons, runSteps, BI.Step.next_network]
    rw [prefixTerms_runSteps_network ext]
    simp [prefixTerms, principalTerms, Symbolic.Swarm.CREF.storedStates_append_network,
      Symbolic.Swarm.CREF.storedSecrets_append_network]

private theorem whisperTrials_runSteps_network {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {msg : TRSignalMsg} :
    ∀ (ext : List Bytes) (tr : ExecTrace),
      whisperTrials interp r S g (runSteps (ext.map Step.network) tr) msg =
        whisperTrials interp r S g tr msg
  | [], _ => rfl
  | x :: ext, tr => by
    simp only [List.map_cons, runSteps, BI.Step.next_network]
    rw [whisperTrials_runSteps_network ext,
      Symbolic.Swarm.CREF.whisperTrials_append_network interp r S g tr x msg]

private theorem recvCollisionOn_of_append_network {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step}
    {ext : List Bytes} {vis : List VisEntry} {t : Bytes}
    (hcol : RecvCollisionOn interp r S g (runTrace r (ss ++ ext.map Step.network)) vis
      (honestSaltsOf r (ss ++ ext.map Step.network)) t) :
    RecvCollisionOn interp r S g (runTrace r ss) vis (honestSaltsOf r ss) t := by
  have hsalts : honestSaltsOf r (ss ++ ext.map Step.network) = honestSaltsOf r ss := by
    simp [honestSaltsOf, honestKeysOf_append, honestKeysOf_map_network]
  rw [runTrace_append, hsalts] at hcol
  have hkn : ∀ u : Bytes, u.AttackerKnows (runTrace r ss) →
      u.AttackerKnows (runSteps (ext.map Step.network) (runTrace r ss)) :=
    fun _ hu => Bytes.AttackerKnows_le _ _ _ (runSteps_le _ _) hu
  have hpfx_sub : prefixTerms r (runSteps (ext.map Step.network) (runTrace r ss)) vis ⊆
      prefixTerms r (runTrace r ss) vis :=
    fun _ hu => by rwa [prefixTerms_runSteps_network] at hu
  unfold RecvCollisionOn at hcol ⊢
  cases hp : parseTrSignalMsg t with
  | none =>
    simpa [hp] using Symbolic.Swarm.Stage1Trials.MemoCollisionOn.mono_quiet
      (List.Subset.refl _) hpfx_sub rfl hkn (by simpa [hp] using hcol)
  | some msg =>
    simp only [hp] at hcol ⊢; rw [whisperTrials_runSteps_network] at hcol
    exact hcol.imp
      (Symbolic.Swarm.Stage1Trials.MemoCollisionOn.mono_quiet
        (List.Subset.refl _) hpfx_sub rfl hkn)
      (Symbolic.Swarm.Stage1Trials.MacTagForgeryOrCollision.mono_ctxs (List.Subset.refl _) hkn)

private theorem getMessageSentAt_runSteps_network :
    ∀ (ext : List Bytes) {tr : ExecTrace} {idx : Nat} {u : Bytes},
      (runSteps (ext.map Step.network) tr).getMessageSentAt idx = some u →
      (∃ k, tr.getMessageSentAt k = some u) ∨ u ∈ ext
  | [], _, idx, _, h => Or.inl ⟨idx, h⟩
  | x :: ext, tr, _, _, h => by
    simp only [List.map_cons, runSteps, BI.Step.next_network] at h
    rcases getMessageSentAt_runSteps_network ext h with ⟨k, hk⟩ | hmem
    · simp only [DY.Trace.getMessageSentAt_eq_1] at hk
      rcases hat : ((tr.append (NetE x)).at? k : Option NetEntry) with _ | ⟨y⟩ <;> simp [hat] at hk
      subst hk
      rcases at?_append_cases hat with ⟨_, heq⟩ | ⟨_, hproj⟩
      · exact Or.inl ⟨k, by simp [DY.Trace.getMessageSentAt_eq_1, heq]⟩
      · rw [proj_inj_eq] at hproj; cases hproj; exact Or.inr List.mem_cons_self
    · exact Or.inr (List.mem_cons_of_mem x hmem)

private theorem eq_of_append_cons_filter {α : Type} {p : α → Bool} :
    ∀ {xs₁ xs₂ : List α} {a b : α} {ys₁ ys₂ : List α},
      xs₁ ++ a :: ys₁ = xs₂ ++ b :: ys₂ → p a = true → p b = true →
      (xs₁.filter p).length = (xs₂.filter p).length → xs₁ = xs₂ ∧ a = b ∧ ys₁ = ys₂
  | [], [], _, _, _, _, heq, _, _, _ => by simp at heq; exact ⟨rfl, heq.1, heq.2⟩
  | [], _ :: _, _, _, _, _, heq, ha, _, hlen => by cases heq; simp [ha] at hlen
  | _ :: _, [], _, _, _, _, heq, _, hb, hlen => by cases heq; simp [hb] at hlen
  | x₁ :: xs₁, _ :: xs₂, a, b, ys₁, ys₂, heq, ha, hb, hlen => by
    obtain ⟨rfl, htail⟩ := List.cons.inj heq
    have hlen' : (xs₁.filter p).length = (xs₂.filter p).length := by
      cases hx : p x₁ <;> simp [hx] at hlen <;> omega
    obtain ⟨rfl, rfl, rfl⟩ := eq_of_append_cons_filter htail ha hb hlen'
    exact ⟨rfl, rfl, rfl⟩

private theorem filter_length_take_le {α : Type} (p : α → Bool) :
    ∀ (n : Nat) (xs : List α), ((xs.take n).filter p).length ≤ (xs.filter p).length
  | 0, _ | _ + 1, [] => by simp
  | n + 1, x :: xs => by
    cases hx : p x <;> simp only [List.take_succ_cons, List.filter_cons, hx, ↓reduceIte,
      Bool.false_eq_true, List.length_cons]
    · exact filter_length_take_le p n xs
    · exact Nat.succ_le_succ (filter_length_take_le p n xs)

private theorem isNonInvisible_of_decryptMsgIdx {m : Step} {idx : Nat}
    (h : m.decryptMsgIdx? = some idx) : isNonInvisible m = true := by
  cases m <;> simp [Step.decryptMsgIdx?, isNonInvisible, Step.cls] at h ⊢

private theorem stepReadsCollisionOn_of_decryptMsgIdx {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace}
    {vis : List VisEntry} {salts : List Bytes} {input : HwBytes} {m : Step} {msgIdx : Nat}
    (hdec : m.decryptMsgIdx? = some msgIdx)
    (hcol : StepReadsCollisionOn interp r S g tr vis salts input m) :
    ∃ t, tr.getMessageSentAt msgIdx = some t ∧ RecvCollisionOn interp r S g tr vis salts t := by
  cases m <;> simp only [Step.decryptMsgIdx?, StepReadsCollisionOn,
    Option.some.injEq, reduceCtorEq] at hdec hcol
  all_goals subst hdec; obtain ⟨_, t, _, hsent, hrc⟩ := hcol; exact ⟨t, hsent, hrc⟩

private theorem split_of_append_cons_lt {α : Type} {xs δ ys zs : List α} {m : α}
    (h : xs ++ δ = ys ++ m :: zs) (hlt : ys.length < xs.length) :
    xs = ys ++ m :: zs.take (xs.length - ys.length - 1) := by
  have htake := congrArg (List.take xs.length) h
  have hk : xs.length - ys.length = (xs.length - ys.length - 1) + 1 := by omega
  rwa [List.take_left, List.take_append, List.take_of_length_le (Nat.le_of_lt hlt),
    hk, List.take_succ_cons] at htake

private theorem not_readCollision_snoc_earlier {mode : UAMode} {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g₀ g' : Ghost} {ts : Nat}
    {ss₀ δ ss₁ ss₂ : List Step} {m : Step} {vis₀ vis₁ : List VisEntry}
    {evs_pre evs₁ evs₂' : List CliEvent} {ev₀ ev : RunEvent} {last : CliEvent} {out : HwBytes}
    (hfr : CBadSigmaFrame g₀ g' ts) (hwf₀ : ModelRunWF r ss₀)
    (hme₀ : MatchesEventsM mode interp r S g₀ (setupTrace r) ss₀ evs_pre vis₀)
    (hlen₀ : (runTrace r ss₀).length ≤ ts)
    (hnrc₀ : ¬ ReadCollisionCliM mode interp r S g₀ ss₀ evs_pre)
    (hevs : evs_pre ++ [.run ev₀] = evs₁ ++ .run ev :: (evs₂' ++ [last]))
    (hss : ss₀ ++ δ = ss₁ ++ m :: ss₂)
    (hcmd : ∃ peer, ev.cmd = .recv peer) (hexit : ev.exit = some (0, out))
    (hme₁ : MatchesEventsM mode interp r S g' (setupTrace r) ss₁ evs₁ vis₁)
    (hcol : StepReadsCollisionOn interp r S g' (runTrace r ss₁) vis₁ (honestSaltsOf r ss₁)
      ev.input m) : False := by
  have hevs_pre : evs_pre = evs₁ ++ .run ev :: evs₂' :=
    List.append_inj_left' (t₁ := [.run ev₀]) (t₂ := [last])
      (hevs.trans (by rw [← List.cons_append, ← List.append_assoc])) rfl
  have hilt : ss₁.length < ss₀.length := by
    by_contra hge
    have htake := congrArg (List.take ss₀.length) hss
    rw [List.take_left, List.take_append_of_le_length (Nat.le_of_not_lt hge)] at htake
    have hcnt₀ := matchesEventsM_filter_nonInvisible_length hme₀
    have hcnt₁ := matchesEventsM_filter_nonInvisible_length hme₁
    have hle_cnt : (ss₀.filter isNonInvisible).length ≤ (ss₁.filter isNonInvisible).length :=
      htake ▸ filter_length_take_le isNonInvisible ss₀.length ss₁
    rw [hevs_pre, List.filter_append, List.filter_cons_of_pos (by simp [isActiveEvent, hexit]),
      List.length_append, List.length_cons] at hcnt₀
    omega
  have hss₀ := split_of_append_cons_lt hss hilt
  have hfr_symm : CBadSigmaFrame g' g₀ ts := ⟨fun i hi n => (hfr.1 i hi n).symm, hfr.2.symm⟩
  have hReach_setup := setupTrace_reachable r
  have hwf₁ := ((stepsWF_append_iff ss₁ _ (setupTrace r)).mp (hss₀ ▸ hwf₀.2.2.1)).1
  have hReach₁ := runSteps_reachable ss₁ hReach_setup hwf₁
  have hlen₁ : (runTrace r ss₁).length ≤ ts :=
    Nat.le_trans (_root_.DY.Trace.length_le _ _
      (by rw [hss₀, runTrace_append]; exact runSteps_le _ _)) hlen₀
  have hvis₁' := matchesEventsM_visStampsLt hme₁ hReach_setup hwf₁ hlen₁
    (traceEntriesLt_of_reachable interp S g' ts hReach₁ hlen₁)
  exact hnrc₀ ((readCollisionCliM_iff (m := mode)).mpr ⟨evs₁, ev, evs₂', ss₁, _, m,
    vis₁, out, hevs_pre, hss₀, hcmd, hexit,
    matchesEventsM_transfer hfr_symm hme₁ hReach_setup hwf₁ hlen₁,
    stepReadsCollisionOn_transfer hfr_symm hReach₁ hlen₁ hvis₁' hcol⟩)

/-- Preserves `¬ ReadCollisionCliM` across an accepting decrypt `recv` step extension. -/
theorem not_readCollisionCliM_of_acceptsViaCli {mode : UAMode} {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {evs_pre : List CliEvent} {ev : RunEvent} {g g₁ : Ghost}
    {ss : List Step} {vis : List VisEntry} {ext : List Bytes}
    {m : Step} {msgIdx : Nat} {t_acc : Bytes}
    (hex_pre : ExplainsM mode interp r S g ss vis evs_pre)
    (hnrc_pre : ¬ ReadCollisionCliM mode interp r S g ss evs_pre)
    (hext_kn : ∀ x ∈ ext, x.AttackerKnows (runTrace r ss))
    (hm_dec : m.decryptMsgIdx? = some msgIdx)
    (haddr : g₁.addr = g.addr)
    (hσ : ∀ i, i < (runTrace r ss).length → g₁.σ i = g.σ i)
    (hget_acc : (runTrace r (ss ++ ext.map Step.network)).getMessageSentAt msgIdx = some t_acc)
    (hncol_acc : ¬ RecvCollisionOn interp r S g (runTrace r ss) vis (honestSaltsOf r ss) t_acc) :
    ¬ ReadCollisionCliM mode interp r S g₁
      (ss ++ ext.map Step.network ++ [m]) (evs_pre ++ [.run ev]) := by
  have hex_pre' := (explainsM_iff (m := mode)).mp hex_pre
  have hReach_setup := hex_pre'.2.2.1.2.1
  have hwf_ss := hex_pre'.2.2.1.2.2.1
  have hfr_01 : CBadSigmaFrame g g₁ (runTrace r ss).length :=
    ⟨fun i hi n => congrFun (hσ i hi) n, haddr⟩
  have hfr_10 : CBadSigmaFrame g₁ g (runTrace r ss).length :=
    ⟨fun i hi n => (hfr_01.1 i hi n).symm, haddr.symm⟩
  intro hrc
  obtain ⟨evs₁, ev₀, evs₂, ss₁, ss₂, m₀, vis_a, out₀,
    hevs_eq, hss_eq, hcmd₀, hexit₀, hme_a, hcol₀⟩ := (readCollisionCliM_iff (m := mode)).mp hrc
  have hm₀_ni : isNonInvisible m₀ = true := by
    unfold isNonInvisible; rw [Base.stepReadsCollisionOn_cls_party hcol₀]; decide
  have hext_inv : ∀ x ∈ ext.map Step.network, x.cls = .invisible := fun x hx => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; rfl
  rcases List.eq_nil_or_concat evs₂ with rfl | ⟨evs₂', last, hlast⟩
  · have hevs_l : evs_pre = evs₁ := List.append_inj_left' hevs_eq rfl; subst hevs_l
    have hlen_filter : ((ss ++ ext.map Step.network).filter isNonInvisible).length =
        (ss₁.filter isNonInvisible).length := by
      rw [List.filter_append, filter_nonInvisible_eq_nil hext_inv, List.append_nil,
        matchesEventsM_filter_nonInvisible_length hex_pre'.2.2.2,
        matchesEventsM_filter_nonInvisible_length hme_a]
    obtain ⟨rfl, rfl, _⟩ := eq_of_append_cons_filter hss_eq
      (isNonInvisible_of_decryptMsgIdx hm_dec) hm₀_ni hlen_filter
    obtain ⟨t₀, hget₀, hrcol₀⟩ := stepReadsCollisionOn_of_decryptMsgIdx hm_dec hcol₀
    cases Option.some.inj (hget_acc.symm.trans hget₀)
    rw [matchesEventsM_vis_unique hme_a (matchesEventsAtM_append_invisible hext_inv hex_pre'.2.2.2)]
      at hrcol₀
    rw [runTrace_append] at hget_acc
    have hReach_ss := runSteps_reachable ss hReach_setup hwf_ss
    have htr₁ := traceEntriesLt_of_reachable interp S g₁ (runTrace r ss).length hReach_ss (Nat.le_refl _)
    have hvis₁ := matchesEventsM_visStampsLt
      (matchesEventsM_transfer hfr_01 hex_pre'.2.2.2 hReach_setup hwf_ss (Nat.le_refl _))
      hReach_setup hwf_ss (Nat.le_refl _) htr₁
    have ht_st := ((getMessageSentAt_runSteps_network ext hget_acc).imp id (hext_kn t_acc)).elim
      (fun ⟨_, hk⟩ => cbadG2_stampsLt_getMessageSentAt_of_entries htr₁ hk)
      (traceEntriesLt_knows htr₁)
    exact hncol_acc (recvCollisionOn_transfer hfr_10 hReach_ss (Nat.le_refl _) hvis₁ ht_st
      (recvCollisionOn_of_append_network hrcol₀))
  · rw [List.concat_eq_append] at hlast; subst hlast
    exact not_readCollision_snoc_earlier hfr_01 hex_pre'.2.2.1 hex_pre'.2.2.2 (Nat.le_refl _)
      hnrc_pre hevs_eq (by simpa [List.append_assoc] using hss_eq) hcmd₀ hexit₀ hme_a hcol₀

/-- Parametric `¬ ReadCollisionCliM` preservation across non-decrypting step extensions. -/
theorem not_readCollisionCliM_snoc_noDecrypt_any {mode : UAMode} {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g₀ g' : Ghost} {ts : Nat}
    {ss₀ δ : List Step} {vis₀ : List VisEntry} {evs_pre : List CliEvent} {ev₀ : RunEvent}
    (hfr : CBadSigmaFrame g₀ g' ts)
    (hwf₀ : ModelRunWF r ss₀)
    (hme₀ : MatchesEventsM mode interp r S g₀ (setupTrace r) ss₀ evs_pre vis₀)
    (hlen₀ : (runTrace r ss₀).length ≤ ts)
    (hδ : ∀ pre₁ m post₁ vis₁, δ = pre₁ ++ m :: post₁ →
      ¬ StepReadsCollisionOn interp r S g' (runTrace r (ss₀ ++ pre₁)) vis₁
        (honestSaltsOf r (ss₀ ++ pre₁)) ev₀.input m)
    (hnrc₀ : ¬ ReadCollisionCliM mode interp r S g₀ ss₀ evs_pre) :
    ¬ ReadCollisionCliM mode interp r S g' (ss₀ ++ δ) (evs_pre ++ [.run ev₀]) := by
  intro hrc
  obtain ⟨evs₁, ev, evs₂, ss₁, ss₂, m, vis₁, out,
    hevs, hss, ⟨peer, hcmd⟩, hexit, hme₁, hcol⟩ := (readCollisionCliM_iff (m := mode)).mp hrc
  have hm_nonInv : isNonInvisible m = true := by
    unfold isNonInvisible; rw [Base.stepReadsCollisionOn_cls_party hcol]; decide
  rcases List.eq_nil_or_concat evs₂ with rfl | ⟨evs₂', last, hlast⟩
  · have hevs_eq : evs_pre = evs₁ := List.append_inj_left' hevs rfl
    have hrun_eq : [CliEvent.run ev₀] = [CliEvent.run ev] := List.append_inj_right' hevs rfl
    cases hrun_eq; subst hevs_eq
    have hle : ss₀.length ≤ ss₁.length := by
      by_contra hlt'
      have hss₀ := split_of_append_cons_lt hss (Nat.lt_of_not_le hlt')
      have hcnt₀ := matchesEventsM_filter_nonInvisible_length hme₀
      have hcnt₁ := matchesEventsM_filter_nonInvisible_length hme₁
      rw [hss₀, List.filter_append, List.filter_cons_of_pos hm_nonInv,
        List.length_append, List.length_cons] at hcnt₀
      omega
    have hss₁_eq : ss₁ = ss₀ ++ ss₁.drop ss₀.length := by
      have htake := congrArg (List.take ss₀.length) hss
      rw [List.take_left, List.take_append_of_le_length hle] at htake
      exact (List.take_append_drop ss₀.length ss₁).symm.trans (by rw [← htake])
    have hδ_eq : δ = ss₁.drop ss₀.length ++ m :: ss₂ := by
      have hdrop := congrArg (List.drop ss₀.length) hss
      rwa [List.drop_left, List.drop_append_of_le_length hle] at hdrop
    exact hδ (ss₁.drop ss₀.length) m ss₂ vis₁ hδ_eq (hss₁_eq ▸ hcol)
  · rw [List.concat_eq_append] at hlast; subst hlast
    exact not_readCollision_snoc_earlier hfr hwf₀ hme₀ hlen₀ hnrc₀ hevs hss ⟨peer, hcmd⟩ hexit
      hme₁ hcol

/-! ## Clean Explanation Extraction and Bob `recv` Slot Helpers -/

/-- Combines classical clean-witness extraction from `¬ SignalMsgAcceptedOnlyViaCollisionM` with
`not_readCollisionCliM_of_acceptsViaCli` to produce a clean post-`recv` explanation. -/
theorem clean_accept_of_not_signalMsgExcM {mode : UAMode} {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g₀ : Ghost} {ss₀ : List Step}
    {evs_pre : List CliEvent} {ev : RunEvent} {msgBytes : HwBytes}
    (ht₀ : ∃ t₀, t₀ ∈ recvRepresentationsOn interp S g₀ (runTrace r ss₀) msgBytes)
    (hnexc : ¬ SignalMsgAcceptedOnlyViaCollisionM mode interp r S g₀ ss₀ evs_pre ev msgBytes)
    (hstep : ∀ g' ss' vis' t',
      ExplainsM mode interp r S g' ss' vis' evs_pre →
      ¬ ReadCollisionCliM mode interp r S g' ss' evs_pre →
      t' ∈ recvRepresentationsOn interp S g' (runTrace r ss') msgBytes →
      ¬ RecvCollisionOn interp r S g' (runTrace r ss') vis' (honestSaltsOf r ss') t' →
      ¬ ReselectCollisionOn interp r S g' (runTrace r ss') vis' (honestSaltsOf r ss') t' →
      ∃ t_m ∈ recvRepresentationsOn interp S g' (runTrace r ss') msgBytes,
        ModelAcceptsTermAfterAttackerSendsM mode interp r S g' ss' evs_pre ev t_m) :
    ∃ g₁ ss₁ vis₁,
      ExplainsM mode interp r S g₁ ss₁ vis₁ (evs_pre ++ [.run ev]) ∧
      ¬ ReadCollisionCliM mode interp r S g₁ ss₁ (evs_pre ++ [.run ev]) := by
  by_contra hno
  refine hnexc ((signalMsgExcM_iff (m := mode)).mpr ⟨ht₀, fun g' ss' vis' hex' hnrc' => ?_⟩)
  rw [repsCollideM_iff]
  by_cases hall : ∀ t' ∈ recvRepresentationsOn interp S g' (runTrace r ss') msgBytes,
      RecvCollisionOn interp r S g' (runTrace r ss') vis' (honestSaltsOf r ss') t' ∨
      ReselectCollisionOn interp r S g' (runTrace r ss') vis' (honestSaltsOf r ss') t'
  · exact Or.inl hall
  · obtain ⟨t', ht'⟩ := Classical.not_forall.mp hall
    obtain ⟨ht_mem, hnr, hnrs⟩ := by rwa [Classical.not_imp, not_or] at ht'
    refine Or.inr ⟨hstep g' ss' vis' t' hex' hnrc' ht_mem hnr hnrs, fun t_a ht_a hacc_a =>
      Classical.byContradiction fun hnc => ?_⟩
    obtain ⟨ext_g, m_g, _, g₁_g, vis₁_g, hext_g, hm_g, haddr_g, hσ_g, hget_g, hex₁_g⟩ :=
      (modelAcceptsM_iff (m := mode)).mp hacc_a
    exact hno ⟨g₁_g, ss' ++ ext_g.map Step.network ++ [m_g], vis₁_g, hex₁_g,
      not_readCollisionCliM_of_acceptsViaCli hex' hnrc' hext_g hm_g haddr_g hσ_g hget_g hnc⟩

/-- Parametric `AliceRecordPendingInSession` preservation across Bob's `recv` calls. -/
theorem aliceRecordPendingInSession_bob_recvM {mode : UAMode} {interp' : ExternInterpretation}
    {P : PEParams} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {t t_clean t_clean' : CliTurn}
    {c : CliCall} {code : Nat} {out : HwBytes} {files : DirectorySnapshot}
    {accepted accepted' : List HwBytes} {evs_pre : List CliEvent} {peer : Address}
    (hwf : ProtocolSetupWF r) (hbob : c.party = r.bob) (hcmd : c.cmd = .recv peer)
    (hsim : PqTurnSim1A interp' P r t t_clean accepted)
    (hsim' : PqTurnSim1A interp' P r (CliTurn.after t r c code out files) t_clean' accepted')
    (hpre_pend : ∀ g ss vis, ExplainsM mode interp' r S g ss vis evs_pre →
      ¬ ReadCollisionCliM mode interp' r S g ss evs_pre →
      AliceRecordPendingInSession interp' r S g (runTrace r ss) (t_clean.leakRecords r)
        (activeBundleIds evs_pre)) :
    let ev := runEventOf c (some (code, out))
    ∀ g ss vis, ExplainsM mode interp' r S g ss vis (evs_pre ++ [.run ev]) →
      ¬ ReadCollisionCliM mode interp' r S g ss (evs_pre ++ [.run ev]) →
      AliceRecordPendingInSession interp' r S g (runTrace r ss) (t_clean'.leakRecords r)
        (activeBundleIds (evs_pre ++ [.run ev])) := by
  intro ev g ss vis hex hnrc
  have hrec_eq : t_clean'.leakRecords r r.alice = t_clean.leakRecords r r.alice := by
    rw [CliTurn.leakRecords_eq_records_of_bobOff_false hsim'.clean_bobOff,
      CliTurn.leakRecords_eq_records_of_bobOff_false hsim.clean_bobOff]
    simp only [CliTurn.records, hsim'.dirs_other r.alice hwf.1, CliTurn.after, hbob, hwf.1,
      ↓reduceIte, hsim.dirs_other r.alice hwf.1]
  refine PendingPreKey.aliceRecordPendingInSession_of_explainsM_append hwf hex hnrc
    (fun ev' hev' => by
      cases List.mem_singleton.mp hev'
      exact ⟨fun _ _ hc => (by change c.cmd = _ at hc; rw [hcmd] at hc; cases hc),
        fun ha _ _ _ _ => absurd (ha.symm.trans hbob) hwf.1⟩)
    hrec_eq (fun ss₁ vis₁ => hpre_pend g ss₁ vis₁)

/-- Shared preamble unpacking Bob's `PqTurnSim1A` state and `pqRecvInputs` equivalence. -/
theorem bob_recv_setup {interp : ExternInterpretation} {P : PEParams} {r : ProtocolSetup}
    {t t_clean : CliTurn} {c : CliCall} {i : Inputs} {accepted : List HwBytes}
    (hsim : PqTurnSim1A (interpOfParams interp P) P r t t_clean accepted)
    (hbob : c.party = r.bob) (hcmd : c.cmd = .recv (peerOf r r.bob))
    (hbun : c.bundle = []) (hcoins : c.coins.length = 32)
    (hfb : FilesBounded (t.dirs c.party)) (hbca : t.bobOff = true → c.party ≠ r.bob)
    (hin : InputsFor c (t.dirs c.party) i) :
    t.bobOff = false ∧ t_clean = t ∧ PqDirInv (interpOfParams interp P) P r t accepted ∧
      ∃ stB, PqPartyInv (interpOfParams interp P) P r accepted r.bob stB (t.dirs r.bob) ∧
        PqxdhPartyInSpecDomain P stB ∧
        InputsEquiv i (pqRecvInputs P stB c.stdin (bytesToKey32 c.coins)) := by
  have hoff : t.bobOff = false := by
    cases hbo : t.bobOff <;> [rfl; exact absurd hbob (hbca hbo)]
  have htc : t_clean = t := hsim.bobOff_false_eq hoff
  rw [htc] at hsim
  obtain ⟨stB, hBobInv⟩ := hsim.dirInv.2.1
  have hinvB : PqPartyInv (interpOfParams interp P) P r accepted r.bob stB (t.dirs r.bob) := by
    unfold PqBobInv at hBobInv; rwa [hoff] at hBobInv
  have hi_enc : InputsFor (toCliCallNone c) (filesOf (encodeDir P stB)) i := by
    have hin1 := inputsFor_toCliCallNone hbun hin; rwa [hbob, hinvB.dir_eq] at hin1
  exact ⟨hoff, htc, hsim.dirInv, stB, hinvB,
    wfPq_of_pqPartyInv hinvB (hbob ▸ hfb),
    inputsEquiv_pqRecvInputs (c := toCliCallNone c) hi_enc
      (by change c.cmd = _; rw [hcmd, peerOf_eq_addrE_other, ← hinvB.party_eq]) rfl
      (keyToBytes32_bytesToKey32 hcoins).symm⟩

/-- Shared `UAInvM` preservation for Bob's rejected (`code = 1`) `recv` calls, parameterized by
the `Clean ... [.reject []]` continuation. -/
theorem bob_recv_ua_reject_step {mode : UAMode}
    {interp : ExternInterpretation} {P : PEParams} {r : ProtocolSetup} (hwf : ProtocolSetupWF r)
    {t : CliTurn} {c : CliCall} {stB : PqParty} {accepted : List HwBytes}
    {evs_pre : List CliEvent}
    (hDir : PqDirInv (interpOfParams interp P) P r t accepted)
    (hoff : t.bobOff = false) (hbob : c.party = r.bob) (hcmd : c.cmd = .recv (peerOf r r.bob))
    (hinvB : PqPartyInv (interpOfParams interp P) P r accepted r.bob stB (t.dirs r.bob))
    (s_in : HwBytes) (rc : BitVec 256)
    (hclean_rej : ∀ who ok τ₀ g₀ ms₀,
      Clean (interpOfParams interp P) r (compSemOf (interpOfParams interp P) r) who ok g₀ ms₀ τ₀ →
      ok (callStarts τ₀).length = false →
      Clean (interpOfParams interp P) r (compSemOf (interpOfParams interp P) r) who ok g₀
        (Symbolic.Swarm.CREF.Sanitize.sanitizeMoves (setupTrace r) ms₀ ++ [.reject []])
        (τ₀ ++ [.recv c.stdin])) :
    let interp' := interpOfParams interp P
    let S := compSemOf interp' r
    let files := filesOf (pqRecvInputs P stB s_in rc).files
    ∃ t_clean' accepted',
      PqTurnSim1A interp' P r (t.after r c 1 [] files) t_clean' accepted' ∧
      ∀ who ok,
        SchedFits (callsOf (evs_pre ++ [.run (runEventOf c (some (1, [])))])) who ok →
        UAInvM mode interp' r S who ok t accepted evs_pre →
        UAInvM mode interp' r S who ok t_clean' accepted'
          (evs_pre ++ [.run (runEventOf c (some (1, [])))]) := by
  let interp' := interpOfParams interp P
  let S := compSemOf interp' r
  have hscr : scrub (filesOf (pqRecvInputs P stB s_in rc).files) = t.dirs c.party := by
    rw [hbob, hinvB.dir_eq]
    exact scrub_filesOf_pqInputs_reject P stB _ [] _ _ (fun _ h => nomatch h) (fun _ h => nomatch h)
  have hblk_eq : cliEntryEvents c ++ cliExitEvents c 1 [] = [.recv c.stdin, .rng c.coins] := by
    simp [cliEntryEvents, cliExitEvents, hcmd]
  have hsim' : PqTurnSim1A interp' P r (t.after r c 1 [] (filesOf (pqRecvInputs P stB s_in rc).files))
      t accepted := by
    rw [afterD3_eq_self_of_recv_exit1 hcmd hscr]; exact pqTurnSim1A_refl hDir hoff
  refine ⟨t, accepted, hsim', fun who ok hsched hua => ?_⟩
  let ev := runEventOf c (some (1, []))
  obtain ⟨_, _, hok_k, hflat_eq⟩ := schedFits_recv_call hcmd hsched
  rcases hua with hcol_pre | ⟨hlive_pre, hpend_pre, ⟨g₀, ss₀, vis₀, hex₀, hnrc₀⟩⟩
  · exact Or.inl (collisionAtCliM_append [.run ev] hcol_pre)
  by_cases hcol : CollisionAfterExplainedPrefixM mode interp' r S (evs_pre ++ [.run ev])
  · exact Or.inl hcol
  have hrej : RunRejected ev := fun _ h => by simp [ev, runEventOf] at h
  exact Or.inr ⟨hflat_eq ▸ exit1_cliLiveAtCli hwf hlive_pre hblk_eq (Or.inl ⟨c.stdin, rfl⟩)
      (by simpa using hok_k) rfl rfl rfl fun τ₀ g₀ ms₀ hex₀ hnrc₀ _ hok₀ =>
        ⟨g₀, Symbolic.Swarm.CREF.Sanitize.sanitizeMoves (setupTrace r) ms₀, [.reject []],
          Or.inr rfl, fun _ _ _ => rfl,
          hclean_rej who ok τ₀ g₀ ms₀ (explainsCli_toClean hex₀ hnrc₀) hok₀⟩,
    aliceRecordPendingInSession_bob_recvM hwf hbob hcmd (pqTurnSim1A_refl hDir hoff) hsim' hpend_pre,
    g₀, ss₀, vis₀, explainsM_snoc_rejected hrej hex₀, not_readCollisionCliM_snoc_rejected hrej hnrc₀⟩

/-- Shared accepting `recv` step engine for both Whisper and Promotion slots: builds both
`CliLiveAtCli` and the clean post-`recv` `ExplainsM` witness from a single `mkRaw` witness
builder and cut-pinning/post-relation hooks. -/
theorem recv_accept_live_and_cleanM {mode : UAMode}
    {interp interp' : ExternInterpretation} {P : PEParams} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool}
    {t_clean t_clean' : CliTurn} {accepted : List HwBytes} {evs_pre : List CliEvent}
    {c : CliCall} {me : Participant} {peer : Address}
    {st st' : PqParty} {d_me : DirectorySnapshot} {x : RecordExtras} {g_sess : GhostState HwBytes}
    {tag : BitVec 8} {body b out : HwBytes} {inner : SignalMessage} {rc : BitVec 256}
    {mid : List MachineEvent} {g₀ : Ghost} {ss₀ : List Step} {ms₀ : List Move} {t₀ : Bytes}
    (hinterp : interp' = interpOfParams interp P) (hS : S = compSemOf interp' r)
    (hext : ExternContractsHoldCli interp)
    (hagree : _root_.DY.Libsignal.Composed.Refinement.Cli.ModelAgree interp P)
    (hwf : ProtocolSetupWF r) (hSem : SemReady interp' r S)
    (hInv : XlateInvSpecM mode) (hsched_pre : SchedFits (callsOf evs_pre) who ok)
    (hlive_pre : CliLiveAtCli interp' r S who ok t_clean accepted (flatEvents evs_pre))
    (hwho_b : who[(callStarts (flatEvents evs_pre)).length]? = some me)
    (hok_b : ok (callStarts (flatEvents evs_pre)).length = true)
    (hparty_c : c.party = me) (hcmd : c.cmd = .recv peer)
    (hstdin : c.stdin = tag :: body) (hcoins : c.coins.length = 32)
    (hcoins_rc : c.coins = keyToBytes32 rc)
    (hmid_eq : mid = if pureDrawsCoins (cryptoOf' interp') (pqSession x g_sess).state
      inner.senderRatchetKey then [.rng (keyToBytes32 rc)] else [])
    (hblk_eq : cliEntryEvents c ++ cliExitEvents c 0 out =
      [.recv (tag :: body), .rng (keyToBytes32 rc), .accept out])
    (hbin : BinarySessionDecryptOk interp' P r accepted t_clean.sent (t_clean.leakRecords r)
      me st st' d_me x g_sess (tag :: body) b out inner rc)
    (ht₀_mv : t₀ ∈ recvRepresentations interp' r S g₀ ms₀ b)
    (ht₀_on : t₀ ∈ recvRepresentationsOn interp' S g₀ (runTrace r ss₀) b)
    (hnot_exc : ¬ SignalMsgAcceptedOnlyViaCollisionMoves interp' r S who ok g₀ ms₀
      (flatEvents evs_pre) (.recv (tag :: body)) [.rng (keyToBytes32 rc), .accept out] b)
    (hnexc : ¬ SignalMsgAcceptedOnlyViaCollisionM mode interp' r S g₀ ss₀ evs_pre
      (runEventOf c (some (0, out))) b)
    (hpk_hdr : ∀ pf, parsePreKeyWire (tag :: body) = some pf →
      pf.version = 4 ∧ pf.identityKey.take 33 = ecKey (pubBytes interp' (secretBytes r 0)))
    (mkRaw : ∀ τ_c g_c ms_c t_c,
      Clean interp' r S who ok g_c ms_c τ_c →
      PureCRel interp' r S who ok (t_clean.leakRecords r) t_clean.sent accepted τ_c →
      COpkRelC interp' r S who ok (t_clean.opkUsed r) τ_c →
      who[(callStarts τ_c).length]? = some me →
      t_c ∈ recvRepresentations interp' r S g_c ms_c b →
      ¬ RecvCollision interp' r S g_c ms_c t_c → ¬ ReselectCollision interp' r S g_c ms_c t_c →
      ¬ AcceptCollision interp' r S who ok g_c ms_c τ_c (.recv (tag :: body)) (mid ++ [.accept out]) b →
      ∃ (g₁ : Ghost) (stateIdx : Nat) (spqrMsgIdx : UInt32) (pqSalt t_m : Bytes) (m_step : Move),
        CBadSigmaFrame g_c g₁ (runTraceMoves r ms_c).length ∧
        t_m ∈ recvRepresentations interp' r S g_c ms_c b ∧
        pqSalt.AttackerKnows (runTraceMoves r ms_c) ∧
        (m_step = Move.decrypt me stateIdx ((runTraceMoves r ms_c).length + 1)
            (runTraceMoves r ms_c).length spqrMsgIdx (decide (tag ≠ wireWhisperTag)) ∨
          ∃ skIdx, m_step = Move.decryptSkipped me stateIdx ((runTraceMoves r ms_c).length + 1)
            skIdx (runTraceMoves r ms_c).length spqrMsgIdx (decide (tag ≠ wireWhisperTag))) ∧
        ((tag = wireWhisperTag ∧ b = body ∧ parsePreKeyWire (wireWhisperTag :: body) = none) ∨
          (tag ≠ wireWhisperTag ∧ ∃ pf, parsePreKeyWire (tag :: body) = some pf ∧ b = pf.message ∧
            (∃ ek ∈ bobDoneBaseKeys (runTraceMoves r ms_c),
              ecKey (gamma interp' S g₁ ek) = pf.baseKey.take 33))) ∧
        RawDecryptMatched interp' r S g₁
          (ms_c ++ ([.attackerSend pqSalt, .attackerSend t_m] ++ [m_step]))
          (τ_c ++ .recv (tag :: body) :: (mid ++ [.accept out])))
    (hcut : ∀ τ'_pre τ₂ ms'_pre δ g',
      who[(callStarts τ'_pre).length]? = some me →
      PureCRel interp' r S who ok (t_clean.leakRecords r) t_clean.sent accepted τ'_pre →
      COpkRelC interp' r S who ok (t_clean.opkUsed r) τ'_pre →
      Clean interp' r S who ok g' ms'_pre τ'_pre →
      Clean interp' r S who ok g' (ms'_pre ++ δ) (τ'_pre ++ (.recv (tag :: body) :: τ₂)) →
      XplBlock interp' r S who g' ms'_pre δ τ'_pre (.recv (tag :: body) :: τ₂) →
      RngLengthsFaithfulCli interp' r S g' (ms'_pre ++ δ) →
      CoinSplit [.rng (keyToBytes32 rc), .accept out] τ₂ →
      τ₂ = mid ++ [.accept out])
    (hpost : ∀ τ'_pre g' ms'_pre,
      who[(callStarts τ'_pre).length]? = some me →
      Clean interp' r S who ok g' ms'_pre τ'_pre →
      PureCRel interp' r S who ok (t_clean.leakRecords r) t_clean.sent accepted τ'_pre →
      COpkRelC interp' r S who ok (t_clean.opkUsed r) τ'_pre →
      PureCRel interp' r S who ok (t_clean'.leakRecords r) t_clean'.sent accepted
          (τ'_pre ++ (.recv (tag :: body) :: (mid ++ [.accept out]))) ∧
        COpkRelC interp' r S who ok (t_clean'.opkUsed r)
          (τ'_pre ++ (.recv (tag :: body) :: (mid ++ [.accept out])))) :
    CliLiveAtCli interp' r S who ok t_clean' accepted
        (flatEvents evs_pre ++ (cliEntryEvents c ++ cliExitEvents c 0 out)) ∧
      ∃ g₁ ss₁ vis₁,
        ExplainsM mode interp' r S g₁ ss₁ vis₁ (evs_pre ++ [.run (runEventOf c (some (0, out)))]) ∧
        ¬ ReadCollisionCliM mode interp' r S g₁ ss₁
          (evs_pre ++ [.run (runEventOf c (some (0, out)))]) := by
  subst hinterp hS hmid_eq
  let ev := runEventOf c (some (0, out))
  set mid : List MachineEvent :=
    if pureDrawsCoins (cryptoOf' (interpOfParams interp P)) (pqSession x g_sess).state
      inner.senderRatchetKey then [.rng (keyToBytes32 rc)] else []
  have hmid_cases : mid = [] ∨ mid = [.rng (keyToBytes32 rc)] := by
    dsimp only [mid]
    cases pureDrawsCoins (cryptoOf' (interpOfParams interp P)) (pqSession x g_sess).state
      inner.senderRatchetKey <;> simp
  have hmid_good : mid = [] ∨ ∃ d, mid = [.rng d] ∧ d.length = 32 :=
    hmid_cases.imp id fun h => ⟨keyToBytes32 rc, h, by simp [keyToBytes32]⟩
  have hmid_ex : mid = [] ∨ ∃ d, mid = [.rng d] :=
    hmid_good.imp id fun ⟨d, hd, _⟩ => ⟨d, hd⟩
  have hcs_blk_mid : CoinSplit (cliEntryEvents c ++ cliExitEvents c 0 out)
      (.recv (tag :: body) :: (mid ++ [.accept out])) := by
    rw [hblk_eq]; exact coinSplit_blk_of_draw _ (by simp [keyToBytes32])
  have hnoAdj : NoAdjRng (flatEvents evs_pre ++ (cliEntryEvents c ++ cliExitEvents c 0 out)) :=
    hblk_eq ▸ noAdjRng_append_triple_rng hlive_pre.noAdjRng
      (by simp [eventKind]) (by simp [eventKind])
  constructor
  · obtain ⟨τ_star, g_star, ms_star, t_star, hex_star, hnrc_star, ht_star, hnc_star,
      hnrs_star, hnac_cli⟩ := cBad_cli_reselect_full ht₀_mv hnot_exc
    have hc_star := explainsCli_toClean hex_star hnrc_star
    obtain ⟨hrel_star, hopk_star⟩ :=
      hlive_pre.cutRel τ_star ⟨g_star, ms_star, hex_star, hnrc_star⟩
    have hcs_star : (callStarts τ_star).length = (callStarts (flatEvents evs_pre)).length :=
      congrArg List.length (callStarts_eq_of_coinSplit hex_star.1).symm
    have hwho_star : who[(callStarts τ_star).length]? = some me := hcs_star ▸ hwho_b
    have hok_star : ok (callStarts τ_star).length = true := hcs_star ▸ hok_b
    have hnac_mid : ¬ AcceptCollision (interpOfParams interp P) r
        (compSemOf (interpOfParams interp P) r) who ok g_star ms_star τ_star
        (.recv (tag :: body)) (mid ++ [.accept out]) b :=
      not_acceptCollision_of_bridgeC hext hagree hwf hwho_star hrel_star hc_star hbin hnac_cli
    obtain ⟨g₁, _, _, pqSalt, t_m, m_step, hfr, ht_m, hpq_kn, hm_step, hrb, hraw⟩ :=
      mkRaw τ_star g_star ms_star t_star hc_star hrel_star hopk_star hwho_star
        ht_star hnc_star hnrs_star hnac_mid
    obtain ⟨g₁', hfr', hc₁', pre_b, post_b, m_b, t_b, hex_b, hpre_vis_b, hpre_nd_b,
      hpost_nd_b, hm_b, hbody_b, hrep_b, hncol_b⟩ :=
      cBadG2_of_rawWitness hc_star hnac_mid hfr ht_m hpq_kn hwho_star hok_star hm_step
        hmid_ex hrb hraw
    obtain ⟨hex_ext, hnrc_ext⟩ := outcomeFaithfulCli_of_goodExit0Cut hex_star
      hcs_blk_mid (GoodStepCut.callRecvAccept hmid_good rfl hok_star) (Or.inl rfl) hfr'.1
      (cleanBy_snoc_decrypt hc₁' hex_b hpre_vis_b hpre_nd_b hpost_nd_b hm_b hbody_b hrep_b hncol_b)
    refine ⟨hnoAdj, ⟨τ_star ++ (.recv (tag :: body) :: (mid ++ [.accept out])),
      g₁', ms_star ++ (pre_b ++ m_b :: post_b), hex_ext, hnrc_ext⟩,
      fun τ' ⟨g', ms', hex', hnrc'⟩ => ?_⟩
    rw [hblk_eq] at hex'
    obtain ⟨τ'_pre, τ₂, ms'_pre, δ, rfl, rfl, hcs_pre, hcs₂, hex'_pre, hc'_pre, hc_ext', hB_blk⟩ :=
      explainsCli_clean_split_recv hex' hnrc'
    obtain ⟨hrel'_pre, hopk'_pre⟩ := hlive_pre.cutRel τ'_pre ⟨g', ms'_pre, hex'_pre, hc'_pre.2⟩
    have hwho_τ' : who[(callStarts τ'_pre).length]? = some me := by
      rw [← congrArg List.length (callStarts_eq_of_coinSplit hcs_pre)]; exact hwho_b
    have hτ₂_eq : τ₂ = mid ++ [.accept out] :=
      hcut τ'_pre τ₂ ms'_pre δ g' hwho_τ' hrel'_pre hopk'_pre hc'_pre hc_ext' hB_blk
        hex'.2.2.2 hcs₂
    subst hτ₂_eq
    exact hpost τ'_pre g' ms'_pre hwho_τ' hc'_pre hrel'_pre hopk'_pre
  · have hev_cmd : ev.cmd = .recv peer := hcmd
    have hev_in : ev.input = tag :: body := by simp [ev, runEventOf, runInput, hcmd, hstdin]
    refine clean_accept_of_not_signalMsgExcM ⟨t₀, ht₀_on⟩ hnexc
      fun g' ss' vis' t' hex' hnrc' ht'_on hnrc_t' hnrs_t' => ?_
    obtain ⟨τ', ms', hex'_cli, hnrc'_cli, htr', hsalts', hpref', hpt'⟩ :=
      hInv hwf hSem hsched_pre hex' hnrc'
    have hc' := explainsCli_toClean hex'_cli hnrc'_cli
    obtain ⟨hrel', hopk'⟩ := hlive_pre.cutRel τ' ⟨g', ms', hex'_cli, hnrc'_cli⟩
    have hcs' : (callStarts τ').length = (callStarts (flatEvents evs_pre)).length :=
      congrArg List.length (callStarts_eq_of_coinSplit hex'_cli.1).symm
    have hwho' : who[(callStarts τ').length]? = some me := hcs' ▸ hwho_b
    have hok' : ok (callStarts τ').length = true := hcs' ▸ hok_b
    obtain ⟨t_m, ht_m_mv, hacc_tm⟩ : ∃ t_m ∈ recvRepresentations (interpOfParams interp P) r
        (compSemOf (interpOfParams interp P) r) g' ms' b,
        ModelAcceptsTermAfterCoinSplit (interpOfParams interp P) r
          (compSemOf (interpOfParams interp P) r) who ok g' ms' τ'
          (.recv (tag :: body)) (mid ++ [.accept out]) t_m := by
      by_contra hno_acc
      obtain ⟨g₁_w, _, _, _, t_m, m_step, hfr_w, ht_m, hpq_kn, hm_step, hrb, hraw⟩ :=
        mkRaw τ' g' ms' t' hc' hrel' hopk' hwho'
          (recvRepresentations_eq htr' b ▸ ht'_on)
          (fun h => hnrc_t' ((recvCollision_iff htr' hsalts' hpref' hpt').mp h))
          (fun h => hnrs_t' ((reselectCollision_iff htr' hsalts' hpref' hpt').mp h))
          (fun ⟨hex_a, _⟩ => hno_acc hex_a)
      exact hno_acc ⟨t_m, ht_m, acceptsVia_of_rawWitness hc' hfr_w ht_m hpq_kn hwho' hok'
        hm_step hmid_ex hrb hraw⟩
    have hwho_ev : who[(callStarts τ').length]? = some ev.party := by
      change who[(callStarts τ').length]? = some c.party; rw [hparty_c]; exact hwho'
    refine ⟨t_m, recvRepresentations_eq htr' b ▸ ht_m_mv, ?_⟩
    rcases hmid_cases with h | h
    · rw [h] at hacc_tm
      exact acceptsViaCoinSplit_to_acceptsViaCliM (ok := ok) hex'
        hc'.matched.2.2.2.2.2 htr' hwho_ev hev_cmd rfl hcoins (hev_in ▸ hpk_hdr) (Or.inl rfl)
        (by simpa [ev, runEventOf, runInput, hcmd, hstdin] using hacc_tm)
    · rw [h] at hacc_tm
      exact acceptsViaCoinSplit_to_acceptsViaCliM (ok := ok) hex'
        hc'.matched.2.2.2.2.2 htr' hwho_ev hev_cmd rfl hcoins (hev_in ▸ hpk_hdr) (Or.inr rfl)
        (by simpa [ev, runEventOf, runInput, hcmd, hstdin, hcoins_rc] using hacc_tm)

end Symbolic.Proofs.Swarm.UA.SlotRpkPromAux
