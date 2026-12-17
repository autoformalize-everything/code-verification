/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCliTraces -- proof-setup: allow-public-import
public import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeEval -- proof-setup: allow-public-import
import all DY.ALaCarte.Basic
import all DY.ALaCarte.Ordering
import all DY.Misc.Instances
import all DY.Bytes.Basic
import all DY.Trace.Basic
import all DY.Trace.Monad
import all DY.Trace.Manipulation
import all DY.Actions.Network
import all DY.Actions.PersistentLocalState
import all DY.Actions.PersistentGlobalState
import all DY.Actions.ProtocolEvent
import all DY.Actions.Random
import all Init.Data.Array.Attach
import Symbolic.Proofs.SpecLemmas.Refinement.Composed.ModelTraces
import DyLeanLemmas.DY.Trace.Basic
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsTrue
import Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollision
import Symbolic.Proofs.Tests.CliNonvacuity.Table.Checkers
import Symbolic.Proofs.Tests.CliNonvacuity.Table.Handshake

/-!
# CLI-Level Reachability of `honestHandshakeWithoutOpkTrace` and `honestHandshakeWithOpkTrace`

Combines `cliTraces_handshake` (`HandshakeCliTraces`), `explains_handshake`, and the
collision-excuses dischargers (`PtNoCollision`, `RecvNoCollision`, `HandshakeCollisionsFalse`,
`HandshakeCollisionsTrue`) to close `CliTraceReachableProof` for both PQXDH + Triple Ratchet
handshake traces.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Tests.CliNonvacuity.Handshake

set_option maxRecDepth 200000

open scoped DY.Libsignal.Composed
open DY.DiffieHellman (dhPk)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (RunEvent CliEvent)
open CryptoVerification.SignalSession (publicBundleOf)
open DY.Libsignal.Composed.Refinement
  (VisEntry VisEventKind nextBundleIds setupTrace runTrace stepView runWrapped inputKind secretBytes
   pubBytes bobDoneBaseKeys PreKeyRep BytesMatchEntry ReadsFaithfully PathFaithfulAt RunMatches
   MatchesEventsAt MatchesEvents Explains getMessageSentAt_attackerKnows preKeyRepresentationsOn)
open DY.Libsignal.Composed.Refinement.Cli
  (peerOf bundleBlob runEventOf ReadCollisionCli CollisionAfterExplainedPrefix)
open Symbolic.Tests.Nonvacuity
  (honestHandshakeWithoutOpkTrace honestHandshakeWithOpkTrace)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession
  (opkB o1 stA0 coins0 key0 m0 oOpk stA0Opk coins0Opk key0Opk m0Opk)
open Symbolic.Proofs.Tests.Shared.Composed.Runs (encMsg parse_encMsg)
open Symbolic.Proofs.Tests.CliNonvacuity.Defs
  (CliTraceReachableProof invertsGuarded_of_noInverts matchesEvents_run1)
open Symbolic.Proofs.Tests.CliNonvacuity.Witness
  (myInterp myHooks myInterp_total myInterp_contracts myHooks_agree freshBytes pt0 mkRecords mkRecords_wf mySem)
open Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollision (not_nextEventCollides_pt)
open Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollision
  (not_collisionAfterExplainedPrefix_of_from not_collision_nil not_collision_step_run not_collision_step_irrelevant
   not_nextEventCollides_accepted_prekey_no_recv)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeModel
  (tsEk tsDhsA entByte tapeInitBytes cSend0 rcBytes bE_cli wire0 pkMsg0 wire0_eq)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCliTraces
  (call1 call2 ev0 ev1 ev2 evsOf call0_runInput cliTraces_handshake)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeSteps
  (m0Of m1Of m2Of msPrefix2 msOf ghostOf ghostOf_compat mySem_eq_comp vis1Comp vis2Comp vis3Comp
   visPrefix2Comp visOfComp setupTrace_false_eq setupTrace_true_eq m0_next_false m0_next_true m0_ok_false
   m0_ok_true m1_ok_false m1_ok_true m2_ok_false m2_ok_true runTrace_msPrefix2_false
   runTrace_msPrefix2_true runTrace_msOf_false runTrace_msOf_true vis_m0_false vis_m0_true vis_m1_false
   vis_m1_true vis_m2_false vis_m2_true modelRunWF_msOf modelRunWF_msPrefix2 ghostWF_msOf
   ghostWF_msPrefix2)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeEval
  (mkRecords_eq_comp p0Fields parsePreKeyWire_wire0 honestPreKeyRep)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse (not_bobStartCollides_false)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsTrue (not_bobStartCollides_true)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.Handshake (gamma_comp_eq_hsGamma gamma_eq_hsGamma)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.Checkers
  (preKeyHdrBool preKeyRepTableBool preKeyRep_of_tableBool initIdsOf
   forall₂BytesMatchAtBool forall₂_bytesMatchEntry_of_bool forall₂_split_append)

/-! ## Table-Evaluated `PreKeyRep` and `BytesMatchEntry` Checkers -/

theorem honestPreKeyRep_mem_prefix2 (withOpk : Bool) : honestPreKeyRep withOpk ∈
      preKeyRepresentationsOn myInterp (mkRecords withOpk) (mySem withOpk)
        (ghostOf withOpk) (runTrace (mkRecords withOpk) (msPrefix2 withOpk)) (wire0 withOpk) := by
  cases withOpk
  · refine preKeyRep_of_tableBool (gamma_eq_hsGamma false)
      (congrArg (fun r => pubBytes myInterp (secretBytes r 0)) (mkRecords_eq_comp false))
      (runTrace_msPrefix2_false ▸ getMessageSentAt_attackerKnows (i := 25) rfl)
      (runTrace_msPrefix2_false ▸ getMessageSentAt_attackerKnows (i := 26) rfl)
      (runTrace_msPrefix2_false ▸ getMessageSentAt_attackerKnows (i := 37) rfl)
      (parse_encMsg stA0 coins0 key0 m0) (by rw [mkRecords_eq_comp]; decide +kernel) (by decide +kernel)
  · refine preKeyRep_of_tableBool (gamma_eq_hsGamma true)
      (congrArg (fun r => pubBytes myInterp (secretBytes r 0)) (mkRecords_eq_comp true))
      (runTrace_msPrefix2_true ▸ getMessageSentAt_attackerKnows (i := 29) rfl)
      (runTrace_msPrefix2_true ▸ getMessageSentAt_attackerKnows (i := 30) rfl)
      (runTrace_msPrefix2_true ▸ getMessageSentAt_attackerKnows (i := 41) rfl)
      (parse_encMsg stA0Opk coins0Opk key0Opk m0Opk) (by rw [mkRecords_eq_comp]; decide +kernel) (by decide +kernel)

private def initRngPieces (withOpk : Bool) : List HwBytes :=
  [freshBytes (tsEk withOpk) 32] ++ List.replicate 32 (List.replicate 4 (entByte withOpk)) ++
    [freshBytes (tsDhsA withOpk) 32]

private def kbs1 (withOpk : Bool) : List (VisEventKind × HwBytes) :=
  (.recv, bundleBlob (publicBundleOf (bE_cli withOpk))) :: (initRngPieces withOpk).map (.rng, ·)

private def kbs2 (withOpk : Bool) : List (VisEventKind × HwBytes) :=
  [(.pt, pt0), (.rng, cSend0.take 32), (.send, wire0 withOpk)]

private def kbs3 (withOpk : Bool) : List (VisEventKind × HwBytes) :=
  [(.recv, wire0 withOpk), (.rng, rcBytes withOpk), (.accept, pt0)]

private def kbsAll (withOpk : Bool) : List (VisEventKind × HwBytes) :=
  (kbs1 withOpk ++ kbs2 withOpk) ++ kbs3 withOpk

private abbrev HsBMatch (withOpk : Bool) (kb : VisEventKind × HwBytes) (v : VisEntry) : Prop :=
  BytesMatchEntry myInterp (mkRecords withOpk) (mySem withOpk) (ghostOf withOpk) kb.1 kb.2 v
    (if kb.1 == .send then some (initIdsOf (mkRecords withOpk)) else none)

private theorem bytesMatch_handshake (withOpk : Bool) :
    List.Forall₂ (HsBMatch withOpk) (kbsAll withOpk) (visOfComp withOpk) := by
  unfold HsBMatch; rw [mySem_eq_comp, mkRecords_eq_comp]
  exact forall₂_bytesMatchEntry_of_bool (gamma_comp_eq_hsGamma withOpk)
    (by cases withOpk <;> decide +kernel)

/-! ## `RunMatches` and `Explains` Proofs -/

private theorem bytesMatch_steps (withOpk : Bool) :
    List.Forall₂ (HsBMatch withOpk) (kbs1 withOpk) (vis1Comp withOpk) ∧
    List.Forall₂ (HsBMatch withOpk) (kbs2 withOpk) (vis2Comp withOpk) ∧
    List.Forall₂ (HsBMatch withOpk) (kbs3 withOpk) (vis3Comp withOpk) := by
  obtain ⟨hpre, h3⟩ := forall₂_split_append (by cases withOpk <;> decide +kernel) (bytesMatch_handshake withOpk)
  obtain ⟨h1, h2⟩ := forall₂_split_append (by cases withOpk <;> decide +kernel) hpre
  exact ⟨h1, h2, h3⟩

private theorem forall₂_cons_left {α β : Type} {R : α → β → Prop} {a : α} {as : List α} {bs : List β}
    (h : List.Forall₂ R (a :: as) bs) : ∃ b bs', bs = b :: bs' ∧ R a b ∧ List.Forall₂ R as bs' := by
  cases h with | cons hab hrs => exact ⟨_, _, rfl, hab, hrs⟩

private theorem forall₂_triple_left {α β : Type} {R : α → β → Prop} {a₁ a₂ a₃ : α} {bs : List β}
    (h : List.Forall₂ R [a₁, a₂, a₃] bs) : ∃ b₁ b₂ b₃, bs = [b₁, b₂, b₃] ∧ R a₁ b₁ ∧ R a₂ b₂ ∧ R a₃ b₃ := by
  rcases h with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, ⟨⟩⟩⟩⟩; exact ⟨_, _, _, rfl, h1, h2, h3⟩

private theorem runMatches_ev0 (withOpk : Bool) :
    RunMatches myInterp (mkRecords withOpk) (mySem withOpk) (ghostOf withOpk)
      (setupTrace (mkRecords withOpk)) (m0Of withOpk) (ev0 withOpk) (vis1Comp withOpk) := by
  have hbm1 := (bytesMatch_steps withOpk).1; unfold kbs1 at hbm1
  obtain ⟨inp0, drs0, hvis1, hinp0, hdrs0⟩ := forall₂_cons_left hbm1
  have hlay : inp0.layout = .bundle := by
    have hb : (vis1Comp withOpk).head?.map (·.layout) = some .bundle := by cases withOpk <;> decide +kernel
    rw [hvis1] at hb; injection hb
  refine ⟨by cases withOpk <;> rfl, by cases withOpk <;> rfl, by cases withOpk <;> trivial, by cases withOpk <;> rfl,
    by cases withOpk <;> [exact setupTrace_false_eq ▸ m0_ok_false; exact setupTrace_true_eq ▸ m0_ok_true], ⟨[], rfl⟩,
    by cases withOpk <;> [rw [setupTrace_false_eq, vis_m0_false]; rw [setupTrace_true_eq, vis_m0_true]] <;> rfl,
    inp0, drs0, [], by simp [hvis1],
    by rw [show inputKind (ev0 withOpk) = .recv by cases withOpk <;> rfl,
        show (ev0 withOpk).input = _ from call0_runInput withOpk]; exact hinp0,
    ⟨initRngPieces withOpk, by cases withOpk <;> decide,
      ⟨[], by rw [List.append_nil, show (initRngPieces withOpk).flatten = tapeInitBytes withOpk by cases withOpk <;> decide]; rfl⟩,
      (List.forall₂_map_left_iff (R := HsBMatch withOpk) (f := (VisEventKind.rng, ·))).mp hdrs0⟩,
    rfl, by unfold ReadsFaithfully; rw [hlay]; trivial, fun _ _ => trivial⟩

private theorem ev1_vis (withOpk : Bool) : vis2Comp withOpk =
    stepView (m1Of withOpk) ((m0Of withOpk).next (setupTrace (mkRecords withOpk))) (runWrapped (ev1 withOpk)) := by
  have hw : runWrapped (ev1 withOpk) = true := by dsimp only [ev1, runEventOf, call1, runWrapped]; rw [wire0_eq]; rfl
  rw [hw]; cases withOpk
  · rw [setupTrace_false_eq, m0_next_false, vis_m1_false]; rfl
  · rw [setupTrace_true_eq, m0_next_true, vis_m1_true]; rfl

private theorem ev1_ok (withOpk : Bool) : (m1Of withOpk).ok ((m0Of withOpk).next (setupTrace (mkRecords withOpk))) = true := by
  cases withOpk
  · rw [setupTrace_false_eq, m0_next_false]; exact m1_ok_false
  · rw [setupTrace_true_eq, m0_next_true]; exact m1_ok_true

private theorem ev1_head_layout (withOpk : Bool) : (vis2Comp withOpk).head?.map (·.layout) = some .single := by
  cases withOpk <;> decide +kernel

private theorem runMatches_ev1 (withOpk : Bool) :
    RunMatches myInterp (mkRecords withOpk) (mySem withOpk) (ghostOf withOpk)
      ((m0Of withOpk).next (setupTrace (mkRecords withOpk))) (m1Of withOpk) (ev1 withOpk) (vis2Comp withOpk)
      (some (initIdsOf (mkRecords withOpk))) := by
  have hbm2 := (bytesMatch_steps withOpk).2.1; unfold kbs2 at hbm2
  obtain ⟨inp1, dr1, out1, hvis2, hinp1, hdr1, hout1⟩ := forall₂_triple_left hbm2
  have hlay : inp1.layout = .single := by
    have hb := ev1_head_layout withOpk; rw [hvis2] at hb; injection hb
  refine ⟨by cases withOpk <;> rfl, by cases withOpk <;> rfl, by cases withOpk <;> trivial, by cases withOpk <;> trivial,
    ev1_ok withOpk, ⟨wire0 withOpk, rfl⟩, ev1_vis withOpk,
    inp1, [dr1], [out1], hvis2, hinp1,
    ⟨[cSend0.take 32], by decide, ⟨cSend0.drop 32, by cases withOpk <;> decide⟩, .cons hdr1 .nil⟩,
    ⟨out1, rfl, hout1⟩, by unfold ReadsFaithfully; rw [hlay]; trivial, by cases withOpk <;> exact fun _ _ => trivial⟩

private theorem runMatches_ev2 (withOpk : Bool) :
    RunMatches myInterp (mkRecords withOpk) (mySem withOpk) (ghostOf withOpk)
      (runTrace (mkRecords withOpk) (msPrefix2 withOpk)) (m2Of withOpk) (ev2 withOpk) (vis3Comp withOpk)
      (some (initIdsOf (mkRecords withOpk))) := by
  have hbm3 := (bytesMatch_steps withOpk).2.2; unfold kbs3 at hbm3
  obtain ⟨inp2, dr2, out2, hvis3, hinp2, hdr2, hout2⟩ := forall₂_triple_left hbm3
  have hrf : ReadsFaithfully myInterp (mkRecords withOpk) (mySem withOpk) (ghostOf withOpk)
      (runTrace (mkRecords withOpk) (msPrefix2 withOpk)) inp2 (ev2 withOpk).input := by
    cases withOpk
    · have hh : (vis3Comp false).head? = some ⟨.recv, [o1.ek, o1.ct, encMsg stA0 coins0 key0 m0], .preKeyRecv, none⟩ := rfl
      rw [hvis3] at hh; injection hh with heq; rw [heq]; exact honestPreKeyRep_mem_prefix2 false
    · have hh : (vis3Comp true).head? = some ⟨.recv, [oOpk.ek, oOpk.ct, encMsg stA0Opk coins0Opk key0Opk m0Opk, dhPk opkB], .preKeyRecv, none⟩ := rfl
      rw [hvis3] at hh; injection hh with heq; rw [heq]; exact honestPreKeyRep_mem_prefix2 true
  have hpf : PathFaithfulAt myInterp (mySem withOpk) (ghostOf withOpk)
      (runTrace (mkRecords withOpk) (msPrefix2 withOpk)) (m2Of withOpk) (ev2 withOpk).input := fun _ _ => by
    have hnil : bobDoneBaseKeys (runTrace (mkRecords withOpk) (msPrefix2 withOpk)) = [] := by
      cases withOpk <;> [rw [runTrace_msPrefix2_false]; rw [runTrace_msPrefix2_true]] <;> decide +kernel
    cases withOpk <;> (simp only [m2Of, Bool.false_eq_true, ↓reduceIte, hnil]; rintro ⟨_, h, _⟩; cases h)
  refine ⟨by cases withOpk <;> rfl, by cases withOpk <;> rfl, by cases withOpk <;> trivial, by cases withOpk <;> rfl,
    by cases withOpk <;> [exact runTrace_msPrefix2_false ▸ m2_ok_false; exact runTrace_msPrefix2_true ▸ m2_ok_true],
    ⟨pt0, rfl⟩,
    by cases withOpk <;> [rw [runTrace_msPrefix2_false, vis_m2_false]; rw [runTrace_msPrefix2_true, vis_m2_true]] <;> rfl,
    inp2, [dr2], [out2], hvis3, hinp2,
    ⟨[rcBytes withOpk], by cases withOpk <;> decide, ⟨[], by simp [ev2, runEventOf, call2]⟩, .cons hdr2 .nil⟩,
    ⟨out2, rfl, hout2⟩, hrf, hpf⟩

private theorem nextBundleIds_ev0 (withOpk : Bool) :
    nextBundleIds none (ev0 withOpk) = some (initIdsOf (mkRecords withOpk)) := by
  have ⟨peer, spk, hcmd⟩ : ∃ peer spk, (ev0 withOpk).cmd = .init peer spk := by cases withOpk <;> exact ⟨_, _, rfl⟩
  simp only [nextBundleIds, hcmd, mkRecords_eq_comp, initIdsOf]
  cases withOpk <;> decide +kernel

private theorem matchesEvents_prefix2 (withOpk : Bool) {ss evs vs}
    (htail : MatchesEventsAt myInterp (mkRecords withOpk) (mySem withOpk) (ghostOf withOpk)
      (some (initIdsOf (mkRecords withOpk)))
      ((m1Of withOpk).next ((m0Of withOpk).next (setupTrace (mkRecords withOpk)))) ss evs vs) :
    MatchesEvents myInterp (mkRecords withOpk) (mySem withOpk) (ghostOf withOpk)
      (setupTrace (mkRecords withOpk)) (msPrefix2 withOpk ++ ss)
      ([.run (ev0 withOpk), .run (ev1 withOpk)] ++ evs) (visPrefix2Comp withOpk ++ vs) := by
  have h1 := matchesEvents_run1 (runMatches_ev1 withOpk) (by cases withOpk <;> exact htail)
  rw [← nextBundleIds_ev0 withOpk] at h1
  simpa only [msPrefix2, visPrefix2Comp, List.cons_append, List.nil_append, List.append_assoc] using
    matchesEvents_run1 (runMatches_ev0 withOpk) h1

theorem explains_prefix2 (withOpk : Bool) : Explains myInterp (mkRecords withOpk) (mySem withOpk) (ghostOf withOpk)
      (msPrefix2 withOpk) (visPrefix2Comp withOpk) [.run (ev0 withOpk), .run (ev1 withOpk)] :=
  ⟨ghostOf_compat withOpk, ghostWF_msPrefix2 withOpk, modelRunWF_msPrefix2 withOpk, by
    simpa only [List.append_nil] using
      matchesEvents_prefix2 withOpk (MatchesEventsAt.nil (ss := []) (fun _ h => nomatch h))⟩

theorem explains_handshake (withOpk : Bool) : Explains myInterp (mkRecords withOpk) (mySem withOpk) (ghostOf withOpk)
      (msOf withOpk) (visOfComp withOpk) (evsOf withOpk) :=
  ⟨ghostOf_compat withOpk, ghostWF_msOf withOpk, modelRunWF_msOf withOpk, by
    have h2 := matchesEvents_run1 (runMatches_ev2 withOpk)
      (MatchesEventsAt.nil (ss := []) (initIds := nextBundleIds (some (initIdsOf (mkRecords withOpk))) (ev2 withOpk))
        (fun _ h => nomatch h))
    rw [List.append_nil] at h2
    exact matchesEvents_prefix2 withOpk h2⟩

private theorem not_readCollisionCli_prefix2 (withOpk : Bool) :
    ¬ ReadCollisionCli myInterp (mkRecords withOpk) (mySem withOpk)
        (ghostOf withOpk) (msPrefix2 withOpk) [.run (ev0 withOpk), .run (ev1 withOpk)] := by
  rintro ⟨_, _, _, _, _, m, _, _, _, hss, _, _, _, hcol⟩
  have hm : m ∈ msPrefix2 withOpk := hss ▸ by simp
  simp only [msPrefix2, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl <;> cases withOpk <;> exact hcol

theorem not_collisionAfterExplainedPrefix_handshake (withOpk : Bool) :
    ¬ CollisionAfterExplainedPrefix myInterp (mkRecords withOpk) (mySem withOpk) (evsOf withOpk) :=
  not_collisionAfterExplainedPrefix_of_from <|
    not_collision_step_irrelevant (by cases withOpk <;> rfl) <|
    not_collision_step_run (fun _ _ _ hExp =>
      not_nextEventCollides_pt (by cases withOpk <;> rfl) (by cases withOpk <;> decide)
        (by cases withOpk <;> decide) (by cases withOpk <;> decide) hExp) <|
    not_collision_step_run (fun _ _ _ hOuterExp =>
      not_nextEventCollides_accepted_prekey_no_recv (peer := peerOf (mkRecords withOpk) "bob")
        (body := (pkMsg0 withOpk).bytes) (p := p0Fields withOpk) rfl (wire0_eq withOpk) hOuterExp
        (by cases withOpk <;> rfl) (wire0_eq withOpk ▸ parsePreKeyWire_wire0 withOpk) (explains_prefix2 withOpk)
        (not_readCollisionCli_prefix2 withOpk) (wire0_eq withOpk ▸ honestPreKeyRep_mem_prefix2 withOpk)
        (by cases withOpk <;> [exact not_bobStartCollides_false; exact not_bobStartCollides_true]))
    not_collision_nil

private theorem evsOf_exit_zero (withOpk : Bool) :
    ∀ ev : RunEvent, .run ev ∈ evsOf withOpk → ∃ out, ev.exit = some (0, out) := by
  intro ev h; simp only [evsOf, List.mem_cons, List.not_mem_nil, or_false, CliEvent.run.injEq] at h
  rcases h with rfl | rfl | rfl <;> exact ⟨_, rfl⟩

private theorem cliReachable_handshake (withOpk : Bool) {tr : DY.ExecTrace}
    (htr : runTrace (mkRecords withOpk) (msOf withOpk) = tr) :
    CliTraceReachableProof tr :=
  ⟨myInterp, myHooks, mkRecords withOpk, mySem withOpk, evsOf withOpk, ghostOf withOpk,
    msOf withOpk, visOfComp withOpk, cliTraces_handshake withOpk, evsOf_exit_zero withOpk,
    explains_handshake withOpk, htr, myInterp_total, myInterp_contracts, myHooks_agree,
    mkRecords_wf withOpk, invertsGuarded_of_noInverts rfl,
    by unfold DY.Libsignal.Composed.Refinement.Cli.CoinsFresh
         DY.Libsignal.Composed.Refinement.Cli.setupDHSecrets DY.Libsignal.Composed.Refinement.secretBytes
       rw [Symbolic.Swarm.CREF.b1_setupRandomsAt_eq _ (mkRecords_wf withOpk).1]
       cases withOpk <;> decide +kernel,
    not_collisionAfterExplainedPrefix_handshake withOpk⟩

theorem cliReachable_honestHandshakeWithoutOpkTrace : CliTraceReachableProof honestHandshakeWithoutOpkTrace :=
  cliReachable_handshake false runTrace_msOf_false

theorem cliReachable_honestHandshakeWithOpkTrace : CliTraceReachableProof honestHandshakeWithOpkTrace :=
  cliReachable_handshake true runTrace_msOf_true

end Symbolic.Proofs.Tests.CliNonvacuity.Handshake
