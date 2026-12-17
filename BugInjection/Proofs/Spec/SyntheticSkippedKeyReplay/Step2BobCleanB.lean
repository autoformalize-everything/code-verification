/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.Step2BobCleanA
import BugInjection.Proofs.Spec.SyntheticRecvCommon.CleanTraceKit
import BugInjection.Proofs.Spec.SyntheticRecvCommon.CleanVisKit

/-!
# Clean 4-Call & 5-Call Explanations, `RecvCollisionOn` Refutation, and `ReadCollisionCli` Discharge
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay

open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (MachineEvent CliEvent RunEvent)
open DY DY.Libsignal.Composed DY.Libsignal.Composed.Refinement DY.Libsignal.Composed.Refinement.Cli
open DY.Libsignal.PQXDH.Refinement (PreKeyFields)
open Symbolic.Swarm.CREF
open Symbolic.BugInjection
open Symbolic.BugInjection.Disproofs.Hyp.FrozenSSC.Interp0 (compI0 compTag4 compSha256Rows)
open Symbolic.BugInjection.Proofs.Common.CompFitsSatisfiable
  (cliSetupMatchesPinned_satisfiable_of_plausible compHooks0 compRecordsI0)
open Symbolic.BugInjection.Proofs.Common443.CompI0Laws (compI0_kyberCorrectOn)
open ByteSpecs
open Symbolic.BugInjection.Proofs.Common443.CompRTag
open Symbolic.BugInjection.Proofs.Common443.CompRNbscTable
open Symbolic.BugInjection.Proofs.Common443.CompRI0ShaInj
open Symbolic.BugInjection.Proofs.Common443.CompRNbsc38MacKey
open Symbolic.BugInjection.Proofs.Common443.CompRPreKeyWire
open Symbolic.Swarm.COMPOSED
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.CleanTraceKit
  (append_len le_append_of_le at?_mono at?_append_at)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.CleanVisKit
  (newRandoms_self newRandoms_append_rnd newRandoms_append_non
   exposures_self exposures_append_nil pqExp_at_self_non trExp_at_self_non
   pqExp_at_self_ev trExp_at_self_ev eventIdx_self eventIdx_append_non eventIdx_append_ev
   receivedPlaintext_self receivedPlaintext_append_non receivedPlaintext_append_ev)

@[expose] public section

attribute [local irreducible] Symbolic.BugInjection.hexBytes

noncomputable section Step2Part2D

open Symbolic.Swarm.COMPOSED
open DY.Libsignal.Composed
open Symbolic.Proofs.Tests.Shared.Composed
open Symbolic.Proofs.Tests.Shared.Composed.Runs
open ByteSpecs (hmacWith sha256With)
open _root_.Symbolic.BugInjection.Disproofs.Hyp.FrozenSSC.Interp0 (compTag4)
open _root_.Symbolic.BugInjection.Proofs.Common443.CompRNbscTable
open _root_.Symbolic.BugInjection.Proofs.Common443.CompRNbsc38MacKey

local macro "trace_le_tac" : tactic =>
  `(tactic| (repeat (first | exact Trace.le_refl _ | apply le_append_of_le)))

local macro "exp_nil_tac" : tactic =>
  `(tactic| (
    repeat (
      apply exposures_append_nil
      · trace_le_tac
      rotate_left 1
      · first | (apply pqExp_at_self_non; rfl) | (apply pqExp_at_self_ev; rfl)
      · first | (apply trExp_at_self_non; rfl) | (apply trExp_at_self_ev; rfl))
    exact exposures_self _))

theorem stepView_s3Clean_eq (cl1 cl2 : Nat) :
    stepView s3Clean (tr3Clean cl1 cl2) (runWrapped ev3) =
      [{ kind := .recv, terms := [oClean.ek, oClean.ct, m2Clean cl1 cl2],
         layout := .preKeyRecv, anchor := none },
       rngEntry dhsBClean,
       { kind := .accept, terms := [randTerm 38 32], layout := .single, anchor := some 47 }] := by
  unfold stepView; simp only [(s3Clean_runs cl1 cl2).1, ↓reduceIte, (s3Clean_runs cl1 cl2).2]
  dsimp only [s3Clean]
  have hexp : exposures (tr3Clean cl1 cl2) (tr4Clean cl1 cl2) = [] := by
    unfold tr4Clean; dsimp only; exp_nil_tac
  rw [hexp, List.append_nil]; unfold bobVis bobOpkPk; dsimp only [Option.bind, Option.toList]
  rw [List.append_nil]
  have h13 : tr1Clean ≤ tr3Clean cl1 cl2 :=
    Trace.le_trans _ _ _ (tr1_le_tr2Clean cl1) (tr2_le_tr3Clean cl1 cl2)
  have hrec : received (tr3Clean cl1 cl2) [25, 26, 44] = [oClean.ek, oClean.ct, m2Clean cl1 cl2] := by
    simp [received, DY.Trace.getMessageSentAt_eq_1, at?_mono h13 hat25_tr1Clean,
      at?_mono h13 hat26_tr1Clean, hat44_tr3Clean cl1 cl2]
  have hrnd : newRandoms (tr3Clean cl1 cl2) (tr4Clean cl1 cl2) = [(dhsBClean, 32)] := by
    unfold tr4Clean; dsimp only
    repeat (rw [newRandoms_append_non]; swap; trace_le_tac; swap; rfl)
    rw [show CompTrace.RndE 32 = Runs.RndE 32 from rfl, newRandoms_append_rnd (Trace.le_refl _),
      Symbolic.BugInjection.Proofs.SyntheticRecvCommon.CleanVisKit.newRandoms_self, tr3Clean_len]; rfl
  have hpt : receivedPlaintext (tr3Clean cl1 cl2) (tr4Clean cl1 cl2) = some (randTerm 38 32) := by
    unfold tr4Clean; dsimp only
    repeat (first
      | (rw [receivedPlaintext_append_non]; swap; trace_le_tac; swap; rfl)
      | (rw [receivedPlaintext_append_ev]; swap; trace_le_tac))
    rw [Symbolic.BugInjection.Proofs.SyntheticRecvCommon.CleanVisKit.receivedPlaintext_self]; rfl
  have hevIdx : eventIdx isBobDone (tr3Clean cl1 cl2) (tr4Clean cl1 cl2) = some 47 := by
    unfold tr4Clean; dsimp only
    repeat (first
      | (rw [eventIdx_append_non isBobDone]; swap; trace_le_tac; swap; rfl)
      | (rw [eventIdx_append_ev isBobDone]; swap; trace_le_tac))
    rw [eventIdx_self]; simp only [isBobDone, ↓reduceIte, Option.none_or, append_len, tr3Clean_len]
  rw [hrec, hrnd, hpt, hevIdx]; rfl

theorem stepView_s4Clean_eq (cl1 cl2 : Nat) :
    stepView s4Clean (tr4Clean cl1 cl2) (runWrapped ev4) =
      [{ kind := .recv, terms := [m1Clean cl1],
         layout := .preKeyInner (sessionBaseKeys (tr4Clean cl1 cl2) 54), anchor := none },
       { kind := .accept, terms := [randTerm 31 32], layout := .single, anchor := none }] := by
  unfold stepView; simp only [(s4Clean_runs cl1 cl2).1, ↓reduceIte, (s4Clean_runs cl1 cl2).2]
  dsimp only [s4Clean]
  have hexp : exposures (tr4Clean cl1 cl2) (tr5Clean cl1 cl2) = [] := by
    unfold tr5Clean; dsimp only; exp_nil_tac
  rw [hexp, List.append_nil]; unfold decVis
  have hm37 : (tr4Clean cl1 cl2).getMessageSentAt 37 = some (m1Clean cl1) := by
    rw [DY.Trace.getMessageSentAt_eq_1, hat37_tr4Clean]
  have hrnd : newRandoms (tr4Clean cl1 cl2) (tr5Clean cl1 cl2) = [] := by
    unfold tr5Clean; dsimp only
    repeat (rw [newRandoms_append_non]; swap; trace_le_tac; swap; rfl)
    exact Symbolic.BugInjection.Proofs.SyntheticRecvCommon.CleanVisKit.newRandoms_self _
  have hpt : receivedPlaintext (tr4Clean cl1 cl2) (tr5Clean cl1 cl2) = some (randTerm 31 32) := by
    unfold tr5Clean; dsimp only
    repeat (first
      | (rw [receivedPlaintext_append_non]; swap; trace_le_tac; swap; rfl)
      | (rw [receivedPlaintext_append_ev]; swap; trace_le_tac))
    rw [Symbolic.BugInjection.Proofs.SyntheticRecvCommon.CleanVisKit.receivedPlaintext_self]; rfl
  rw [runWrapped_ev4, hm37, hrnd, hpt]; rfl

private theorem getEventAt_bobDone47_tr4Clean (cl1 cl2 : Nat) :
    (tr4Clean cl1 cl2).getEventAt DY.Libsignal.PQXDH.PQXDHEvent 47 =
      some (.BobDone "bob" "alice"
        (DY.DiffieHellman.dhPk ikBSkClean) ikAPkClean
        (DY.DiffieHellman.dhPk spkBSkClean) (DY.PQKem.kemPk pqskBClean)
        none oClean.ek oClean.ct oClean.keys) := by
  rw [DY.Trace.getEventAt_eq_1]
  have hat : ((tr4Clean cl1 cl2).at? 47 : Option CompTrace.PQXDHEntry) =
      some (CompTrace.PQEvE (.BobDone "bob" "alice"
        (DY.DiffieHellman.dhPk ikBSkClean) ikAPkClean
        (DY.DiffieHellman.dhPk spkBSkClean) (DY.PQKem.kemPk pqskBClean)
        none oClean.ek oClean.ct oClean.keys)) := by
    unfold tr4Clean; dsimp only
    exact at?_mono (le_append_of_le (le_append_of_le (le_append_of_le (le_append_of_le
      (le_append_of_le (le_append_of_le (Trace.append_le _ _) _) _) _) _) _) _)
      (at?_append_at _ _ (by simp only [append_len, tr3Clean_len]))
  rw [hat]

theorem oClean_ek_mem_bobDoneBaseKeys_tr4Clean (cl1 cl2 : Nat) :
    oClean.ek ∈ bobDoneBaseKeys (tr4Clean cl1 cl2) := by
  refine List.mem_filterMap.mpr ⟨47, List.mem_range.mpr (by rw [tr4Clean_len]; decide), ?_⟩
  rw [getEventAt_bobDone47_tr4Clean]

theorem oClean_ek_mem_sessionBaseKeys_tr4Clean (cl1 cl2 : Nat) :
    oClean.ek ∈ sessionBaseKeys (tr4Clean cl1 cl2) 54 := by
  unfold sessionBaseKeys
  have hat54 : ((tr4Clean cl1 cl2).at? 54 : Option CompTrace.TRStEntry) =
      some (CompTrace.TRStE "bob" (stB3Clean cl1 cl2)) := by
    unfold tr4Clean; dsimp only; exact at?_append_at _ _ (by simp only [append_len, tr3Clean_len])
  have hget : ExecTrace.getLocalStateAt DY.Libsignal.TripleRatchet.TRState (tr4Clean cl1 cl2) 54 =
      some ⟨"bob", stB3Clean cl1 cl2⟩ := by
    unfold ExecTrace.getLocalStateAt; rw [hat54]; rfl
  rw [hget]; dsimp only
  refine List.mem_filterMap.mpr ⟨.BobDone "bob" "alice" (DY.DiffieHellman.dhPk ikBSkClean)
    ikAPkClean (DY.DiffieHellman.dhPk spkBSkClean) (DY.PQKem.kemPk pqskBClean)
    none oClean.ek oClean.ct oClean.keys, ?_, rfl⟩
  unfold sessionHandshakeEvents
  refine List.mem_filterMap.mpr ⟨50, List.mem_range.mpr (by rw [tr4Clean_len]; decide), ?_⟩
  have hce50 : (tr4Clean cl1 cl2).getEventAt DY.Libsignal.Composed.ComposedEvent 50 =
      some (.HandshakeSession ((stB3Clean cl1 cl2).sessionInfo "bob") 47) := by
    rw [DY.Trace.getEventAt_eq_1]
    have hat : ((tr4Clean cl1 cl2).at? 50 : Option CompTrace.CEntry) =
        some (CompTrace.CEvE (.HandshakeSession ((stB3Clean cl1 cl2).sessionInfo "bob") 47)) := by
      unfold tr4Clean; dsimp only
      exact at?_mono (le_append_of_le (le_append_of_le (le_append_of_le (Trace.append_le _ _) _) _) _)
        (at?_append_at _ _ (by simp only [append_len, tr3Clean_len]))
    rw [hat]
  rw [hce50]; simp only [↓reduceIte, getEventAt_bobDone47_tr4Clean]

theorem plaintextTerms_vis4Clean (cl1 cl2 : Nat) :
    plaintextTerms (vis4Clean cl1 cl2) = [randTerm 31 32, randTerm 38 32] := by
  unfold plaintextTerms vis4Clean; rw [List.filter_append, stepView_s3Clean_eq]
  simpa [plaintextTerms, rngEntry] using plaintextTerms_vis3Clean cl1 cl2

theorem plaintextTerms_vis5Clean (cl1 cl2 : Nat) :
    plaintextTerms (vis5Clean cl1 cl2) = [randTerm 31 32, randTerm 38 32] := by
  unfold plaintextTerms vis5Clean; rw [List.filter_append, stepView_s4Clean_eq]
  simpa [plaintextTerms] using plaintextTerms_vis4Clean cl1 cl2

theorem sendTerms_vis4Clean (cl1 cl2 : Nat) :
    ((vis4Clean cl1 cl2).filter (·.kind == .send)).flatMap (·.terms) =
      [oClean.ek, oClean.ct, m1Clean cl1, oClean.ek, oClean.ct, m2Clean cl1 cl2] := by
  unfold vis4Clean; rw [List.filter_append, stepView_s3Clean_eq]
  simpa [rngEntry] using sendTerms_vis3Clean cl1 cl2

theorem sendTerms_vis5Clean (cl1 cl2 : Nat) :
    ((vis5Clean cl1 cl2).filter (·.kind == .send)).flatMap (·.terms) =
      [oClean.ek, oClean.ct, m1Clean cl1, oClean.ek, oClean.ct, m2Clean cl1 cl2] := by
  unfold vis5Clean; rw [List.filter_append, stepView_s4Clean_eq]
  simpa using sendTerms_vis4Clean cl1 cl2

theorem ghostWF_gClean_vis4Clean (g : Ghost) {cl1 cl2 : Nat}
    (hcl1 : cl1 = 0 ∨ cl1 = 32 ∨ cl1 = 64) (hcl2 : cl2 = 0 ∨ cl2 = 32 ∨ cl2 = 64) :
    GhostWF (gClean g) (vis4Clean cl1 cl2) := by
  have hg3 := ghostWF_gClean_vis3Clean g hcl1 hcl2
  refine ⟨fun v hv hkind ts n hne hmem => ?_, fun _ => Or.inr cleanAddrBs_eq_serializeAddresses,
    fun v hv hkind => ?_⟩
  · rcases List.mem_append.mp hv with hv3 | hv_s3
    · exact hg3.1 v hv3 hkind ts n hne hmem
    · rw [stepView_s3Clean_eq] at hv_s3
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_s3
      rcases hv_s3 with rfl | rfl | rfl
      · cases hkind
      · obtain ⟨rfl, rfl⟩ := randTerm_inj_loc (by simpa [rngEntry, dhsBClean] using hmem)
        change (dagBytes 127).length = 32; decide +kernel
      · cases hkind
  · rcases List.mem_append.mp hv with hv3 | hv_s3
    · exact hg3.2.2 v hv3 hkind
    · rw [stepView_s3Clean_eq] at hv_s3
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_s3
      rcases hv_s3 with rfl | rfl | rfl <;> cases hkind

theorem ghostWF_gClean_vis5Clean (g : Ghost) {cl1 cl2 : Nat}
    (hcl1 : cl1 = 0 ∨ cl1 = 32 ∨ cl1 = 64) (hcl2 : cl2 = 0 ∨ cl2 = 32 ∨ cl2 = 64) :
    GhostWF (gClean g) (vis5Clean cl1 cl2) := by
  have hg4 := ghostWF_gClean_vis4Clean g hcl1 hcl2
  refine ⟨fun v hv hkind ts n hne hmem => ?_, fun _ => Or.inr cleanAddrBs_eq_serializeAddresses,
    fun v hv hkind => ?_⟩
  · rcases List.mem_append.mp hv with hv4 | hv_s4
    · exact hg4.1 v hv4 hkind ts n hne hmem
    · rw [stepView_s4Clean_eq] at hv_s4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_s4
      rcases hv_s4 with rfl | rfl <;> cases hkind
  · rcases List.mem_append.mp hv with hv4 | hv_s4
    · exact hg4.2.2 v hv4 hkind
    · rw [stepView_s4Clean_eq] at hv_s4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_s4
      rcases hv_s4 with rfl | rfl <;> cases hkind

theorem matchesEventsAt_snoc_run1 {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {evs : List CliEvent} {ev : RunEvent}
    {initIds : Option BundlePreKeyIds} {tr : ExecTrace} {ss : List Step} {s : Step}
    {vis v : List VisEntry}
    (hM : MatchesEventsAt interp r S g initIds tr ss evs vis)
    (hRun : ∀ ids, RunMatches interp r S g (runSteps ss tr) s ev v ids) :
    MatchesEventsAt interp r S g initIds tr (ss ++ [s]) (evs ++ [.run ev]) (vis ++ v) := by
  induction hM with
  | nil hinv =>
    simpa using MatchesEventsAt.run1 hinv (hRun _) (MatchesEventsAt.nil (fun _ h => by cases h))
  | @run1 _ _ pre s₀ ss₀ _ _ v₀ _ hinv hrun₀ _ ih =>
    simpa [List.append_assoc] using MatchesEventsAt.run1 hinv hrun₀
      (ih fun ids => by simpa [runSteps_append_local, runSteps] using hRun ids)
  | @run0 _ _ pre ss₀ _ _ _ hinv hrej₀ _ ih =>
    simpa [List.append_assoc] using MatchesEventsAt.run0 hinv hrej₀
      (ih fun ids => by simpa [runSteps_append_local] using hRun ids)
  | @env _ _ pre s₀ ss₀ _ _ v₀ _ hinv henv₀ _ ih =>
    simpa [List.append_assoc] using MatchesEventsAt.env hinv henv₀
      (ih fun ids => by simpa [runSteps_append_local, runSteps] using hRun ids)

theorem bobDoneBaseKeys_tr3Clean_nil (cl1 cl2 : Nat) :
    bobDoneBaseKeys (tr3Clean cl1 cl2) = [] := by
  refine bobDoneBaseKeys_nil_of_noBobBefore3 ?_
  have h1 : NoBobBefore3 tr1Clean :=
    s0Clean_runs.2 ▸ noBobBefore3_alice_step (.inl ⟨4, 6, ⟨14, 15, 20, 21, none⟩, rfl⟩)
      (noBobBefore3_setupTrace r0)
  have h2 : NoBobBefore3 (tr2Clean cl1) :=
    (s1Clean_runs cl1).2 ▸ noBobBefore3_alice_step (.inr (.inl ⟨30, cl1, 33, rfl⟩)) h1
  exact (s2Clean_runs cl1 cl2).2 ▸ noBobBefore3_alice_step (.inr (.inl ⟨36, cl2, 40, rfl⟩)) h2

theorem partyStep_matchesEventsAt_run1 {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {initIds : Option BundlePreKeyIds} {tr : ExecTrace}
    {s : Step} {ss : List Step} {ev : RunEvent} {evs : List CliEvent} {vis : List VisEntry}
    (hs : s.cls = .party) (hnr : ¬ RunRejected ev)
    (hM : MatchesEventsAt interp r S g initIds tr (s :: ss) (.run ev :: evs) vis) :
    ∃ vis', vis = stepView s tr (runWrapped ev) ++ vis' ∧
      MatchesEventsAt interp r S g (nextBundleIds initIds ev) (s.next tr) ss evs vis' := by
  generalize hss_eq : (s :: ss : List Step) = ss_all at hM
  generalize hevs_eq : (CliEvent.run ev :: evs : List CliEvent) = evs_all at hM
  cases hM with
  | nil _ | env _ _ _ => cases hevs_eq
  | run0 _ hrej _ =>
    simp only [List.cons.injEq, CliEvent.run.injEq] at hevs_eq; exact False.elim (hnr (hevs_eq.1 ▸ hrej))
  | @run1 _ _ pre s₀ ss₀ _ _ v₀ vis₀ hinv hrun htail =>
    simp only [List.cons.injEq, CliEvent.run.injEq] at hevs_eq
    rcases hevs_eq with ⟨rfl, rfl⟩
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hss_eq
      rcases hss_eq with ⟨rfl, rfl⟩
      obtain ⟨_, _, _, _, _, _, hv_eq, _⟩ := hrun
      exact ⟨vis₀, by rw [hv_eq]; rfl, htail⟩
    | cons x _ =>
      have hx := hinv x List.mem_cons_self
      rw [← (List.cons.inj hss_eq).1, hs] at hx; cases hx

end Step2Part2D

end
end Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay
