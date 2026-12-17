/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.CBadG2.Frame -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.RetiredClassical -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.UA.Base
public import Symbolic.Proofs.Swarm.UA.Core.VariantDefs
import Symbolic.Proofs.Swarm.CREF.CBadG2.MacGuess
import Symbolic.Proofs.Swarm.CREF.CBadG2.Stamps
import Symbolic.Proofs.Swarm.CREF.CBadG2.StampsReach
import Symbolic.Proofs.Swarm.CREF.CBadG2.StampsReachBob
import Symbolic.Proofs.Swarm.CREF.SendWire.WhisperPure
import Symbolic.Proofs.Swarm.CREF.SendWire.WhisperPureA
import Symbolic.Proofs.Swarm.CREF.Stage1Kyber
import Symbolic.Proofs.Swarm.CREF.TR.FreshSigma
import Symbolic.Proofs.Swarm.CREF.TR.FreshSigmaHead
import Symbolic.Proofs.Swarm.CREF.TR.FreshSigmaReach
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil
import Symbolic.Proofs.Swarm.CREF.TR.GhostsPure
import Symbolic.Proofs.Swarm.UA.HwKnows

/-!
# Step-Level Trace, Stamp, and `CBadSigmaFrame` Transfer

Provides `Step`-level reachability and `MatchesEventsM` snoc/inversion lemmas, together with
`StampsLt` bounds for `stepView` and `CBadSigmaFrame` transfer of `GhostWF`, `MatchesEventsM`,
`RecvCollisionOn`, and `¬ ReadCollisionCliM`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Swarm.UA.SlotInitTransfer

open CryptoProofLib.Refinement (ExternInterpretation)
open _root_.DY (ExecTrace)
open _root_.DY.Libsignal (HwBytes)
open _root_.DY.Libsignal.HwEvents (RunEvent CliEvent)
open _root_.DY.Libsignal.Composed
open _root_.DY.Libsignal.Composed.Refinement
open _root_.DY.Libsignal.Composed.Refinement.Cli (StepReadsCollisionOn)
open _root_.DY.Libsignal.TripleRatchet (parseTrSignalMsg trMsgKeys computeMac)
open Symbolic.Swarm.CREF (CBadSigmaFrame CBadGammaAgree cBadSigmaFrame_updateFreshAt
  cbadG2_gammaAgree_of_sigmaFrame cbadG2_gamma_eq cbadG2_stampsLt_getMessageSentAt_of_entries
  cbadG2_getMessageSentAt_le g2b_bobDoneEk_stampsLt_of_reachable cbadG2_memoCollisionOn_iff
  cbadG2_stampsLt_prefixTerms cbadG2_stateStampsLt_availableStates
  cbadG2_stampsLt_skippedLogged_of_entries cbadG2_stampsLt_whisperTrials cbadG2_stampsLt_saltTerms
  stampsLt_wire_of_computeMac)
open Symbolic.Swarm.CREF.TR.FreshSigma (StampsLt VisStampsLt TraceEntriesLt updateFreshAt
  updateFreshAt_self traceEntriesLt_knows visStampsLt_of_terms visStampsLt_of_mem_aliceDraws
  stampsLt_of_mem_newRandoms stampsLt_of_receivedPlaintext visStampsLt_of_mem_encDraws
  stampsLt_of_mem_sessionBaseKeys stampsLt_parseTrSignalMsg traceEntriesLt_of_reachable
  stampsLt_zeroKey stampsLt_trMsgKeys stampsLt_computeMac stampsLt_kemEncap_pack)
open Symbolic.Swarm.Stage1Trials (whisperTrials_congr_gamma)
open Symbolic.Swarm.CREF.Stage1Kyber (kemEncap_fst_eq_pack)
open Symbolic.Swarm.CREF.CliPure (cbadG2_bundleMatches_transfer cbadG2_sendMatches_transfer
  cbadG2_preKeyRecvOpkMatches_transfer cbadG2_preKeyRecvMatches_transfer)
open Symbolic.Proofs.Swarm.UA.Base (runSteps_append stepBundleIds_run_of_runMatches
  stepBundleIds_run_of_runRejected isRecvReadStep not_stepReadsCollisionOn_of_isRecvReadStep_false)
open Symbolic.Proofs.Swarm.UA.Defs (UAMode MatchesEventsAtM MatchesEventsM ReadCollisionCliM)
open Symbolic.Proofs.Swarm.UA.Core.VariantDefs (matchesEventsAtM_nil matchesEventsAtM_run1
  matchesEventsAtM_run0 matchesEventsAtM_env matchesEventsAtM_rec matchesEventsAtM_cases
  envMatchesM_to_full envMatchesM_leak_iff envMatchesM_breakDH_iff envMatchesM_breakKEM_iff
  envMatchesM_invertDH_iff envMatchesM_invertKEM_iff envMatchesM_registerCorrupt_iff
  readCollisionCliM_iff)

/-! ## `Step` Trace, Reachability, and `MatchesEventsM` Helpers -/

theorem step_le_next (s : Step) (tr : ExecTrace) : tr ≤ s.next tr :=
  ((reachability.step s.toInput).2.run tr).2.property

theorem runSteps_le : ∀ (ss : List Step) (tr : ExecTrace), tr ≤ runSteps ss tr
  | [], tr => _root_.DY.Trace.le_refl tr
  | s :: ss, tr => _root_.DY.Trace.le_trans _ _ _ (step_le_next s tr) (runSteps_le ss (s.next tr))

theorem step_next_reachable {s : Step} {tr : ExecTrace}
    (hreach : tr.Reachable reachability) (hpre : s.PreCond tr) :
    (s.next tr).Reachable reachability :=
  .Step s.toInput hpre hreach

theorem runSteps_reachable : ∀ (ss : List Step) {tr : ExecTrace},
    tr.Reachable reachability → StepsWF ss tr → (runSteps ss tr).Reachable reachability
  | [], _, hreach, _ => hreach
  | _ :: ss, _, hreach, ⟨hpre, _, hwf⟩ =>
    runSteps_reachable ss (step_next_reachable hreach hpre) hwf

theorem stepsWF_append_iff : ∀ (xs ys : List Step) (tr : ExecTrace),
    StepsWF (xs ++ ys) tr ↔ StepsWF xs tr ∧ StepsWF ys (runSteps xs tr)
  | [], _, _ => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | s :: xs, ys, tr => by
    simp only [List.cons_append, StepsWF, runSteps, stepsWF_append_iff xs ys (s.next tr), and_assoc]

theorem stepsStateFaithful_append_noLoad {r : ProtocolSetup} {ss δ : List Step}
    (h : StepsStateFaithful r ss) (hδ : ∀ s ∈ δ, s.stateLoad? = none) :
    StepsStateFaithful r (ss ++ δ) := by
  intro i j si sj p k b hij hsi hsj hli hok hlj
  have hlt : ∀ {idx s l}, (ss ++ δ)[idx]? = some s → s.stateLoad? = some l → idx < ss.length := by
    intro idx s l hs hl; by_contra hge
    rw [List.getElem?_append_right (Nat.le_of_not_lt hge)] at hs
    rw [hδ s (List.mem_of_getElem? hs)] at hl; cases hl
  have hi_lt := hlt hsi hli; have hj_lt := hlt hsj hlj
  rw [List.getElem?_append_left hi_lt] at hsi; rw [List.getElem?_append_left hj_lt] at hsj
  rw [List.take_append_of_le_length (Nat.le_of_lt hi_lt)] at hok
  exact h i j si sj p k b hij hsi hsj hli hok hlj

private theorem matchesEventsAtM_snoc_run1 {m : UAMode} {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {initIds : Option BundlePreKeyIds}
    {tr : ExecTrace} {ss pre : List Step} {s : Step} {evs : List CliEvent} {ev : RunEvent}
    {vis v : List VisEntry}
    (hme : MatchesEventsAtM m interp r S g initIds tr ss evs vis)
    (hpre : ∀ x ∈ pre, x.cls = .invisible)
    (hrm : RunMatches interp r S g (runSteps pre (runSteps ss tr)) s ev v
      (evs.foldl stepBundleIds initIds)) :
    MatchesEventsAtM m interp r S g initIds tr (ss ++ pre ++ [s]) (evs ++ [.run ev]) (vis ++ v) := by
  refine matchesEventsAtM_rec
    (P := fun initIds tr ss evs vis =>
      RunMatches interp r S g (runSteps pre (runSteps ss tr)) s ev v
        (evs.foldl stepBundleIds initIds) →
      MatchesEventsAtM m interp r S g initIds tr (ss ++ pre ++ [s]) (evs ++ [.run ev]) (vis ++ v))
    (fun initIds tr ss₀ hinv hrm => by
      have hpre' : ∀ x ∈ ss₀ ++ pre, x.cls = .invisible := fun x hx =>
        (List.mem_append.mp hx).elim (hinv x) (hpre x)
      have hrm' : RunMatches interp r S g (runSteps (ss₀ ++ pre) tr) s ev v initIds := by
        simpa only [runSteps_append, List.foldl_nil] using hrm
      simpa [List.append_assoc] using
        matchesEventsAtM_run1 hpre' hrm' (matchesEventsAtM_nil (ss := []) nofun))
    (fun _ _ _ _ _ _ _ _ _ hpre₀ hrm₀ _ ih hrm => by
      simpa only [List.append_assoc, List.cons_append] using matchesEventsAtM_run1 hpre₀ hrm₀ (ih <| by
        simpa only [runSteps_append, runSteps, List.foldl_cons, stepBundleIds_run_of_runMatches hrm₀]
          using hrm))
    (fun _ _ _ _ _ _ _ hpre₀ hrej₀ _ ih hrm => by
      simpa only [List.append_assoc, List.cons_append] using matchesEventsAtM_run0 hpre₀ hrej₀ (ih <| by
        simpa only [runSteps_append, List.foldl_cons, stepBundleIds_run_of_runRejected hrej₀]
          using hrm))
    (fun _ _ _ _ _ _ _ _ _ hpre₀ hem₀ _ ih hrm => by
      simpa only [List.append_assoc, List.cons_append] using matchesEventsAtM_env hpre₀ hem₀ (ih <| by
        simpa only [runSteps_append, runSteps, List.foldl_cons, stepBundleIds] using hrm))
    hme hrm

theorem matchesEventsM_snoc_run1 {m : UAMode} {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace} {ss pre : List Step} {s : Step}
    {evs : List CliEvent} {ev : RunEvent} {vis v : List VisEntry}
    (hme : MatchesEventsM m interp r S g tr ss evs vis)
    (hpre : ∀ x ∈ pre, x.cls = .invisible)
    (hrm : RunMatches interp r S g (runSteps pre (runSteps ss tr)) s ev v (activeBundleIds evs)) :
    MatchesEventsM m interp r S g tr (ss ++ pre ++ [s]) (evs ++ [.run ev]) (vis ++ v) :=
  matchesEventsAtM_snoc_run1 hme hpre hrm

private theorem matchesEventsAtM_snoc_run_inv {m : UAMode} {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {ev : RunEvent}
    (hnotRej : ¬ RunRejected ev) :
    ∀ (evs : List CliEvent) {initIds : Option BundlePreKeyIds} {tr : ExecTrace} {ss : List Step}
      {vis : List VisEntry},
      MatchesEventsAtM m interp r S g initIds tr ss (evs ++ [.run ev]) vis →
      ∃ ss₁ pre s post vis₁ v,
        ss = ss₁ ++ pre ++ [s] ++ post ∧ vis = vis₁ ++ v ∧
        MatchesEventsAtM m interp r S g initIds tr ss₁ evs vis₁ ∧
        (∀ x ∈ pre, x.cls = .invisible) ∧
        RunMatches interp r S g (runSteps pre (runSteps ss₁ tr)) s ev v
          (evs.foldl stepBundleIds initIds) ∧
        (∀ x ∈ post, x.cls = .invisible)
  | [], _, _, _, _, hme => by
    simp only [List.nil_append] at hme
    rcases matchesEventsAtM_cases hme with ⟨hE, _, _⟩ |
      ⟨pre, s, post, _, _, v, _, rfl, hE, rfl, hpre, hrm, hrest⟩ |
      ⟨_, _, _, _, _, hE, _, hrej, _⟩ | ⟨_, _, _, _, _, _, _, _, hE, _, _, _, _⟩
    · cases hE
    · injection hE with hev hevs; injection hev with hev'; subst hev' hevs
      rcases matchesEventsAtM_cases hrest with ⟨_, rfl, hpost⟩ |
        ⟨_, _, _, _, _, _, _, _, hNil, _⟩ | ⟨_, _, _, _, _, hNil, _⟩ | ⟨_, _, _, _, _, _, _, _, hNil, _⟩
      · exact ⟨[], pre, s, post, [], v, by simp, by simp, matchesEventsAtM_nil nofun, hpre, hrm, hpost⟩
      all_goals cases hNil
    · injection hE with hev _; injection hev with hev'; subst hev'; exact absurd hrej hnotRej
    · cases hE
  | _ :: evs, _, _, _, _, hme => by
    rw [List.cons_append] at hme
    rcases matchesEventsAtM_cases hme with ⟨hE, _, _⟩ |
      ⟨pre₀, s₀, _, _, _, v₀, _, rfl, hE, rfl, hpre₀, hrm₀, hrest⟩ |
      ⟨pre₀, _, _, _, rfl, hE, hpre₀, hrej₀, hrest⟩ |
      ⟨pre₀, s₀, _, _, _, v₀, _, rfl, hE, rfl, hpre₀, hem₀, hrest⟩
    · cases hE
    · injection hE with he hevs; subst he hevs
      obtain ⟨ss₁', pre, s, post, vis₁', v, rfl, rfl, hme₁, hpre, hrm, hpost⟩ :=
        matchesEventsAtM_snoc_run_inv hnotRej evs hrest
      refine ⟨pre₀ ++ s₀ :: ss₁', pre, s, post, v₀ ++ vis₁', v, by simp, by simp,
        matchesEventsAtM_run1 hpre₀ hrm₀ hme₁, hpre, ?_, hpost⟩
      simpa only [runSteps_append, runSteps, List.foldl_cons, stepBundleIds_run_of_runMatches hrm₀]
        using hrm
    · injection hE with he hevs; subst he hevs
      obtain ⟨ss₁', pre, s, post, vis₁', v, rfl, rfl, hme₁, hpre, hrm, hpost⟩ :=
        matchesEventsAtM_snoc_run_inv hnotRej evs hrest
      refine ⟨pre₀ ++ ss₁', pre, s, post, vis₁', v, by simp, rfl,
        matchesEventsAtM_run0 hpre₀ hrej₀ hme₁, hpre, ?_, hpost⟩
      simpa only [runSteps_append, List.foldl_cons, stepBundleIds_run_of_runRejected hrej₀] using hrm
    · injection hE with he hevs; subst he hevs
      obtain ⟨ss₁', pre, s, post, vis₁', v, rfl, rfl, hme₁, hpre, hrm, hpost⟩ :=
        matchesEventsAtM_snoc_run_inv hnotRej evs hrest
      refine ⟨pre₀ ++ s₀ :: ss₁', pre, s, post, v₀ ++ vis₁', v, by simp, by simp,
        matchesEventsAtM_env hpre₀ hem₀ hme₁, hpre, ?_, hpost⟩
      simpa only [runSteps_append, runSteps, List.foldl_cons, stepBundleIds] using hrm

theorem matchesEventsM_snoc_run_inv {m : UAMode} {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ev : RunEvent} (hnotRej : ¬ RunRejected ev)
    (evs : List CliEvent) {tr : ExecTrace} {ss : List Step} {vis : List VisEntry}
    (hme : MatchesEventsM m interp r S g tr ss (evs ++ [.run ev]) vis) :
    ∃ ss₁ pre s post vis₁ v,
      ss = ss₁ ++ pre ++ [s] ++ post ∧ vis = vis₁ ++ v ∧
      MatchesEventsM m interp r S g tr ss₁ evs vis₁ ∧
      (∀ x ∈ pre, x.cls = .invisible) ∧
      RunMatches interp r S g (runSteps pre (runSteps ss₁ tr)) s ev v (activeBundleIds evs) ∧
      (∀ x ∈ post, x.cls = .invisible) :=
  matchesEventsAtM_snoc_run_inv hnotRej evs hme

/-! ## `Step`-Level Stamps and `CBadSigmaFrame` Transfer -/

section UnsealedRand
unseal _root_.DY.Bytes

theorem gamma_randTerm_eq (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (idx n : Nat) (hn : n ≠ 0) :
    gamma interp S g (randTerm idx n) = g.σ idx n := by
  unfold gamma gamma' randTerm
  rw [_root_.DY.Bytes.rec_eq (concretizeRandom g) (concretizeAll interp S g)]
  simp [concretizeRandom, node, hn]

end UnsealedRand

theorem lt_of_stampsLt_randTerm {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ts i n : Nat} (hn : n ≠ 0)
    (h : StampsLt interp S g ts (randTerm i n)) : i < ts := by
  by_contra hge
  let g' : Ghost := { g with σ := updateFreshAt g.σ i n (0#8 :: g.σ i n) }
  have heq := cbadG2_gamma_eq (cbadG2_gammaAgree_of_sigmaFrame interp S
    (cBadSigmaFrame_updateFreshAt g (Nat.le_of_not_lt hge) n (0#8 :: g.σ i n))) h
  rw [gamma_randTerm_eq interp S g' i n hn, gamma_randTerm_eq interp S g i n hn] at heq
  simp only [g', updateFreshAt_self] at heq
  have hlen := congrArg List.length heq; simp at hlen

theorem pendingPreKey_stampsLt {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ts : Nat} {tr T : ExecTrace} (hReach : tr.Reachable reachability) (hle : tr ≤ T)
    (htr : TraceEntriesLt interp S g ts T)
    {stateIdx : Nat} {ek ct : _root_.DY.Bytes} (h : pendingPreKey tr stateIdx = some (ek, ct)) :
    StampsLt interp S g ts ek ∧ StampsLt interp S g ts ct :=
  let ⟨hek, hct⟩ := HwKnows.pendingPreKey_known hReach h
  ⟨traceEntriesLt_knows htr (_root_.DY.Bytes.AttackerKnows_le _ _ _ hle hek),
   traceEntriesLt_knows htr (_root_.DY.Bytes.AttackerKnows_le _ _ _ hle hct)⟩

private theorem received_stampsLt {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ts : Nat} {tr T : ExecTrace} (hle : tr ≤ T)
    (htr : TraceEntriesLt interp S g ts T)
    {hs : List Nat} {t : _root_.DY.Bytes} (ht : t ∈ received tr hs) :
    StampsLt interp S g ts t := by
  unfold received at ht
  obtain ⟨_, _, hk⟩ := List.mem_filterMap.mp ht
  exact cbadG2_stampsLt_getMessageSentAt_of_entries htr (cbadG2_getMessageSentAt_le hle hk)

private theorem visStampsLt_decVis {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ts : Nat} {tr tr' T : ExecTrace} {stateIdx msgIdx : Nat} {wrapped : Bool}
    (hle₀ : tr ≤ T) (hle : tr' ≤ T) (hlen' : tr'.length ≤ ts)
    (htr : TraceEntriesLt interp S g ts T)
    {v : VisEntry} (hv : v ∈ decVis tr tr' stateIdx msgIdx wrapped) :
    VisStampsLt interp S g ts v := by
  unfold decVis at hv
  rcases List.mem_append.mp hv with h1 | hacc
  · rcases List.mem_append.mp h1 with hmsg | hrng
    · rcases hm : tr.getMessageSentAt msgIdx with _ | msgTerm
      · simp [hm] at hmsg
      · simp only [hm, Option.map_some, Option.toList_some, List.mem_singleton] at hmsg; subst hmsg
        have hmt := cbadG2_stampsLt_getMessageSentAt_of_entries htr (cbadG2_getMessageSentAt_le hle₀ hm)
        refine ⟨fun _ ht => List.mem_singleton.mp ht ▸ hmt, ?_⟩
        cases wrapped
        · exact fun _ ht => nomatch ht
        · exact fun _ hek => stampsLt_of_mem_sessionBaseKeys hle₀ htr hek
    · obtain ⟨_, hp, rfl⟩ := List.mem_map.mp hrng
      exact visStampsLt_of_terms rfl fun _ ht =>
        List.mem_singleton.mp ht ▸ stampsLt_of_mem_newRandoms hlen' hp
  · rcases hpt : receivedPlaintext tr tr' with _ | pt
    · simp [hpt] at hacc
    · simp only [hpt, Option.map_some, Option.toList_some, List.mem_singleton] at hacc; subst hacc
      exact visStampsLt_of_terms rfl fun _ ht =>
        List.mem_singleton.mp ht ▸ stampsLt_of_receivedPlaintext hle htr hpt

theorem visStampsLt_of_stepView {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ts : Nat} {s : Step} {tr T : ExecTrace} {wrapped : Bool}
    (hReach : tr.Reachable reachability) (hle : s.next tr ≤ T) (hlen : T.length ≤ ts)
    (htr : TraceEntriesLt interp S g ts T)
    {v : VisEntry} (hv : v ∈ stepView s tr wrapped) :
    VisStampsLt interp S g ts v := by
  have hle₀ : tr ≤ T := _root_.DY.Trace.le_trans _ _ _ (step_le_next s tr) hle
  have hlen' : (s.next tr).length ≤ ts := Nat.le_trans (_root_.DY.Trace.length_le _ _ hle) hlen
  unfold stepView at hv
  rcases List.mem_append.mp hv with hown | hexp
  · have hown' : v ∈ (match s with
        | .aliceStart _ _ _ _ h => aliceVis tr (s.next tr) h
        | .bobStart b _ kh _ mh _ _ => bobVis tr (s.next tr) mh (bobOpkPk b kh tr)
        | .messageEncrypt _ stateIdx .. =>
          encDraws (newRandoms tr (s.next tr)) ++ encSendEntry tr (s.next tr) stateIdx wrapped
        | .messageEncryptAbort .. => encDraws (newRandoms tr (s.next tr))
        | .messageDecrypt _ stateIdx msgIdx .. | .messageDecryptSkipped _ stateIdx msgIdx .. =>
          decVis tr (s.next tr) stateIdx msgIdx wrapped
        | _ => []) := by
      split at hown; exact hown; exact List.mem_of_mem_filter hown
    cases s with
    | aliceStart _ _ _ _ _ =>
      rcases List.mem_cons.mp hown' with rfl | hdr
      · exact visStampsLt_of_terms rfl fun _ ht => received_stampsLt hle₀ htr ht
      · exact visStampsLt_of_mem_aliceDraws _ _ (fun _ ht => by
          obtain ⟨_, hp, rfl⟩ := List.mem_map.mp ht; exact stampsLt_of_mem_newRandoms hlen' hp) hdr
    | bobStart b a kh regIdxA mh pqIdx spqrMsgIdx =>
      rcases List.mem_cons.mp hown' with rfl | hrest
      · exact visStampsLt_of_terms rfl fun _ ht =>
          (List.mem_append.mp ht).elim (received_stampsLt hle₀ htr) fun hopk =>
            traceEntriesLt_knows htr (_root_.DY.Bytes.AttackerKnows_le _ _ _ hle₀
              (HwKnows.bobOpkPk_known_of_reachable hReach hopk))
      · rcases List.mem_append.mp hrest with hrng | hacc
        · obtain ⟨_, hp, rfl⟩ := List.mem_map.mp hrng
          exact visStampsLt_of_terms rfl fun _ ht =>
            List.mem_singleton.mp ht ▸ stampsLt_of_mem_newRandoms hlen' hp
        · rcases hpt : receivedPlaintext tr
              (Step.next (.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx) tr) with _ | pt
          · simp [hpt] at hacc
          · simp only [hpt, Option.map_some, Option.toList_some, List.mem_singleton] at hacc; subst hacc
            exact visStampsLt_of_terms rfl fun _ ht =>
              List.mem_singleton.mp ht ▸ stampsLt_of_receivedPlaintext hle htr hpt
    | messageEncrypt _ stateIdx _ _ =>
      rcases List.mem_append.mp hown' with hdr | hsend
      · exact visStampsLt_of_mem_encDraws _ (fun _ hp => stampsLt_of_mem_newRandoms hlen' hp) hdr
      · unfold encSendEntry lastSent at hsend
        split at hsend
        · rename_i w hw; split at hw
          · have hw_lt := cbadG2_stampsLt_getMessageSentAt_of_entries htr (cbadG2_getMessageSentAt_le hle hw)
            rcases hppk : pendingPreKey tr stateIdx with _ | ⟨ek, ct⟩ <;> cases wrapped <;>
              simp only [hppk] at hsend
            · rw [List.mem_singleton.mp hsend]
              exact visStampsLt_of_terms rfl fun _ ht => List.mem_singleton.mp ht ▸ hw_lt
            · cases hsend
            · cases hsend
            · rw [List.mem_singleton.mp hsend]
              obtain ⟨hek, hct⟩ := pendingPreKey_stampsLt hReach hle₀ htr hppk
              refine visStampsLt_of_terms rfl fun _ ht => ?_
              simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
              rcases ht with rfl | rfl | rfl <;> assumption
          · simp at hw
        · cases hsend
    | messageEncryptAbort _ _ =>
      exact visStampsLt_of_mem_encDraws _ (fun _ hp => stampsLt_of_mem_newRandoms hlen' hp) hown'
    | messageDecrypt _ _ _ _ _ | messageDecryptSkipped _ _ _ _ _ _ =>
      exact visStampsLt_decVis hle₀ hle hlen' htr hown'
    | _ => cases hown'
  · unfold exposures at hexp
    rcases List.mem_append.mp hexp with hex | hex <;>
      (obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp hex;
       first | unfold pqExposureAt at hj | unfold trExposureAt at hj;
       split at hj <;> (try cases hj) <;>
         (refine visStampsLt_of_terms rfl fun _ ht => ?_;
          rcases hmsg : (s.next tr).getMessageSentAt (j + 1) with _ | _ <;> simp [hmsg] at ht;
          subst ht; exact cbadG2_stampsLt_getMessageSentAt_of_entries htr (cbadG2_getMessageSentAt_le hle hmsg)))

theorem bytesMatchEntry_transfer {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g₁ g₂ : Ghost} {ts : Nat} (hga : CBadGammaAgree interp S g₁ g₂ ts)
    {k : VisEventKind} {b : HwBytes} {v : VisEntry} {initIds : Option BundlePreKeyIds}
    (hv : VisStampsLt interp S g₁ ts v) :
    BytesMatchEntry interp r S g₂ k b v initIds ↔ BytesMatchEntry interp r S g₁ k b v initIds := by
  have hγ : ∀ t ∈ v.terms, gamma interp S g₂ t = gamma interp S g₁ t :=
    fun t ht => cbadG2_gamma_eq hga (hv.1 t ht)
  have hkeys := hv.2
  have hmap : v.terms.map (gamma interp S g₂) = v.terms.map (gamma interp S g₁) :=
    List.map_congr_left hγ
  unfold BytesMatchEntry; apply and_congr_right; intro _; dsimp only
  cases hl : v.layout with
  | single => rw [hmap]
  | whisper | leakRecord =>
    exact exists_congr fun t => and_congr_right fun ht => by rw [hγ t (by simp [ht])]
  | bundle => exact cbadG2_bundleMatches_transfer hγ
  | preKeySend => exact cbadG2_sendMatches_transfer hγ
  | preKeyRecv => exact cbadG2_preKeyRecvOpkMatches_transfer hγ
  | preKeyInner _ =>
    rw [hl] at hkeys
    refine exists_congr fun t => exists_congr fun _ => and_congr_right fun ht =>
      and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
    rw [hγ t (by simp [ht])]
    exact and_congr_left fun _ => exists_congr fun ek => and_congr_right fun hek => by
      rw [cbadG2_gamma_eq hga (hkeys ek hek)]
  | fresh _ | unconstrained => rfl
  | kyberCoin _ =>
    exact and_congr_right fun _ =>
      exists_congr fun t => and_congr_right fun ht => by rw [hγ t (by simp [ht])]
  | leakPq pq => cases pq <;> simp [hmap]

private theorem recvRepOn_transfer {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g₁ g₂ : Ghost} {ts : Nat} (hga : CBadGammaAgree interp S g₁ g₂ ts) {tr : ExecTrace}
    (htr : TraceEntriesLt interp S g₁ ts tr) {b : HwBytes} {t : _root_.DY.Bytes}
    (ht : t ∈ recvRepresentationsOn interp S g₁ tr b) :
    t ∈ recvRepresentationsOn interp S g₂ tr b := by
  obtain ⟨hk, hb, hp, hf⟩ := ht
  have hts := traceEntriesLt_knows htr hk
  refine ⟨hk, (cbadG2_gamma_eq hga hts).trans hb, hp, fun msg hmsg => ?_⟩
  obtain ⟨hw, hm, hrk, hct, hpq⟩ := stampsLt_parseTrSignalMsg hts hmsg
  obtain ⟨h1, h2, h3, h4⟩ := hf msg hmsg
  exact ⟨(cbadG2_gamma_eq hga hw).trans h1, (cbadG2_gamma_eq hga hm).trans h2, h3, fun m hm' =>
    let ⟨e1, e2, e3, e4, e5⟩ := h4 m hm'
    ⟨(cbadG2_gamma_eq hga hct).trans e1, (cbadG2_gamma_eq hga hrk).trans e2,
     (cbadG2_gamma_eq hga hpq).trans e3, e4, e5⟩⟩

private theorem preKeyRepOn_transfer {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g₁ g₂ : Ghost} {ts : Nat} (hga : CBadGammaAgree interp S g₁ g₂ ts)
    {tr : ExecTrace} (htr : TraceEntriesLt interp S g₁ ts tr)
    {b : HwBytes} {x : PreKeyRep} (hx : x ∈ preKeyRepresentationsOn interp r S g₁ tr b) :
    x ∈ preKeyRepresentationsOn interp r S g₂ tr b := by
  obtain ⟨hek, hct, hmsg, hm, p, hp, msg, hpm, e1, e2, e8, e3, e4, e7, e5, e6⟩ := hx
  have h1 := traceEntriesLt_knows htr hek; have h2 := traceEntriesLt_knows htr hct
  have h3 := traceEntriesLt_knows htr hmsg
  have hγ : ∀ t ∈ [x.ek, x.ct, x.msg], gamma interp S g₂ t = gamma interp S g₁ t := fun _ ht => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> exact cbadG2_gamma_eq hga ‹_›
  obtain ⟨hw, hmac, hrk, hct', hpq⟩ := stampsLt_parseTrSignalMsg h3 hpm
  exact ⟨hek, hct, hmsg, (cbadG2_preKeyRecvMatches_transfer hγ).mpr hm, p, hp, msg, hpm,
    (cbadG2_gamma_eq hga hw).trans e1, (cbadG2_gamma_eq hga hmac).trans e2, e8,
    (cbadG2_gamma_eq hga hct').trans e3, (cbadG2_gamma_eq hga hrk).trans e4,
    (cbadG2_gamma_eq hga hpq).trans e7, e5, e6⟩

theorem bobDoneBaseKeys_stampsLt {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ts : Nat} {tr : ExecTrace} (hReach : tr.Reachable reachability) (hlen : tr.length ≤ ts)
    {ek : _root_.DY.Bytes} (hek : ek ∈ bobDoneBaseKeys tr) :
    StampsLt interp S g ts ek := by
  unfold bobDoneBaseKeys at hek
  obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hek
  split at hi
  · rename_i b a ikB ikA spk pqpk opk _ ct keys hget; cases hi
    exact g2b_bobDoneEk_stampsLt_of_reachable interp S g ts hReach hlen i b a ikB ikA spk pqpk opk
      ek ct keys hget
  · cases hi

theorem visStampsLt_of_invertEntry {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ts : Nat} {s : Step} {tr T : ExecTrace} {layout : VisByteLayout}
    (hle : s.next tr ≤ T) (htr : TraceEntriesLt interp S g ts T)
    (hlay : layout = .leakRecord ∨ layout = .leakPq true)
    {v : VisEntry} (hv : v ∈ invertEntry s tr layout) :
    VisStampsLt interp S g ts v := by
  unfold invertEntry at hv
  rcases hls : lastSent tr (s.next tr) with _ | w
  · simp [hls] at hv
  · simp only [hls, Option.map_some, Option.toList_some, List.mem_singleton] at hv; subst hv
    unfold lastSent at hls; split at hls
    · have hw_lt := cbadG2_stampsLt_getMessageSentAt_of_entries htr (cbadG2_getMessageSentAt_le hle hls)
      rcases hlay with rfl | rfl <;>
        exact visStampsLt_of_terms rfl fun _ ht => List.mem_singleton.mp ht ▸ hw_lt
    · simp at hls

theorem getMessageSentAt_map_gamma_eq {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g₁ g₂ : Ghost} {ts : Nat} (hga : CBadGammaAgree interp S g₁ g₂ ts)
    {tr T : ExecTrace} (hle : tr ≤ T) (htr : TraceEntriesLt interp S g₁ ts T)
    (idx : Nat) :
    (tr.getMessageSentAt idx).map (gamma interp S g₂) =
      (tr.getMessageSentAt idx).map (gamma interp S g₁) := by
  rcases hm : tr.getMessageSentAt idx with _ | m
  · rfl
  · exact congrArg some (cbadG2_gamma_eq hga
      (cbadG2_stampsLt_getMessageSentAt_of_entries htr (cbadG2_getMessageSentAt_le hle hm)))

theorem matchesEventsM_visStampsLt {m : UAMode} {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {initIds : Option BundlePreKeyIds} {ts : Nat}
    {tr : ExecTrace} {ss : List Step} {evs : List CliEvent} {vis : List VisEntry}
    (hme : MatchesEventsAtM m interp r S g initIds tr ss evs vis)
    (hReach : tr.Reachable reachability) (hwf : StepsWF ss tr) (hlen : (runSteps ss tr).length ≤ ts)
    (htr : TraceEntriesLt interp S g ts (runSteps ss tr)) :
    ∀ v ∈ vis, VisStampsLt interp S g ts v := by
  refine matchesEventsAtM_rec
    (P := fun _ tr ss _ vis =>
      tr.Reachable reachability → StepsWF ss tr → (runSteps ss tr).length ≤ ts →
      TraceEntriesLt interp S g ts (runSteps ss tr) →
      ∀ v ∈ vis, VisStampsLt interp S g ts v)
    (fun _ _ _ _ _ _ _ _ _ hv => nomatch hv)
    (fun _ tr₀ pre s ss' _ _ _ _ _ hrm _ ih hReach hwf hlen htr => by
      obtain ⟨hwf_pre, hpre_s, _, hwf_ss⟩ := (stepsWF_append_iff pre (s :: ss') tr₀).mp hwf
      have hR₁ := runSteps_reachable pre hReach hwf_pre; have hR₂ := step_next_reachable hR₁ hpre_s
      rw [runSteps_append, runSteps] at hlen htr
      exact fun u hu => (List.mem_append.mp hu).elim
        (fun huv => visStampsLt_of_stepView hR₁ (runSteps_le ss' _) hlen htr (hrm.2.2.2.2.2.2.1 ▸ huv))
        (ih hR₂ hwf_ss hlen htr u))
    (fun _ tr₀ pre ss' _ _ _ _ _ _ ih hReach hwf hlen htr => by
      obtain ⟨hwf_pre, hwf_ss⟩ := (stepsWF_append_iff pre ss' tr₀).mp hwf
      rw [runSteps_append] at hlen htr
      exact ih (runSteps_reachable pre hReach hwf_pre) hwf_ss hlen htr)
    (fun _ tr₀ pre s ss' ev _ _ _ _ hem _ ih hReach hwf hlen htr => by
      obtain ⟨hwf_pre, hpre_s, _, hwf_ss⟩ := (stepsWF_append_iff pre (s :: ss') tr₀).mp hwf
      have hR₁ := runSteps_reachable pre hReach hwf_pre; have hR₂ := step_next_reachable hR₁ hpre_s
      rw [runSteps_append, runSteps] at hlen htr
      have hf := envMatchesM_to_full hem
      cases ev with
      | leak _ _ =>
        exact fun u hu => (List.mem_append.mp hu).elim
          (fun huv => visStampsLt_of_stepView hR₁ (runSteps_le ss' _) hlen htr (hf.2.2.2.1 ▸ huv))
          (ih hR₂ hwf_ss hlen htr u)
      | breakDH | breakKEM =>
        obtain ⟨_, rfl⟩ := hf; exact fun u hu => ih hR₂ hwf_ss hlen htr u hu
      | invertDH _ _ | invertKEM _ _ =>
        obtain ⟨_, _, _, _, hv_eq, _⟩ := hf
        exact fun u hu => (List.mem_append.mp hu).elim
          (fun huv => visStampsLt_of_invertEntry (runSteps_le ss' _) htr
            (by first | exact Or.inl rfl | exact Or.inr rfl) (hv_eq ▸ huv))
          (ih hR₂ hwf_ss hlen htr u)
      | registerCorrupt _ _ => cases hf)
    hme hReach hwf hlen htr

theorem ghostWF_transfer {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g₁ g₂ : Ghost} {ts : Nat} (hfr : CBadSigmaFrame g₁ g₂ ts) {vis : List VisEntry}
    (hvis : ∀ v ∈ vis, VisStampsLt interp S g₁ ts v) (hg : GhostWF g₁ vis) :
    GhostWF g₂ vis :=
  ⟨fun v hv hk i n hn hmem => by
    rw [hfr.1 i (lt_of_stampsLt_randTerm hn ((hvis v hv).1 (randTerm i n) hmem)) n]
    exact hg.1 v hv hk i n hn hmem, hfr.2 ▸ hg.2⟩

theorem matchesEventsM_of_gammaAgree {m : UAMode} {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g₁ g₂ : Ghost}
    {initIds : Option BundlePreKeyIds} {ts : Nat} (hga : CBadGammaAgree interp S g₁ g₂ ts)
    {tr : ExecTrace} {ss : List Step} {evs : List CliEvent} {vis : List VisEntry}
    (hme : MatchesEventsAtM m interp r S g₁ initIds tr ss evs vis)
    (hReach : tr.Reachable reachability) (hwf : StepsWF ss tr) (hlen : (runSteps ss tr).length ≤ ts) :
    MatchesEventsAtM m interp r S g₂ initIds tr ss evs vis := by
  refine matchesEventsAtM_rec
    (P := fun initIds tr ss evs vis =>
      tr.Reachable reachability → StepsWF ss tr → (runSteps ss tr).length ≤ ts →
      MatchesEventsAtM m interp r S g₂ initIds tr ss evs vis)
    (fun _ _ _ hinv _ _ _ => matchesEventsAtM_nil hinv)
    (fun initIds tr₀ pre s ss' ev _ v _ hpre hrm _ ih hReach hwf hlen => by
      obtain ⟨hwf_pre, hpre_s, _, hwf_ss⟩ := (stepsWF_append_iff pre (s :: ss') tr₀).mp hwf
      have hR₁ := runSteps_reachable pre hReach hwf_pre; have hR₂ := step_next_reachable hR₁ hpre_s
      rw [runSteps_append, runSteps] at hlen
      have hlen₂ := Nat.le_trans (_root_.DY.Trace.length_le _ _ (runSteps_le ss' _)) hlen
      have hlen₁ := Nat.le_trans (_root_.DY.Trace.length_le _ _ (step_le_next s _)) hlen₂
      have htr₁ := traceEntriesLt_of_reachable interp S g₁ ts hR₁ hlen₁
      have htr₂ := traceEntriesLt_of_reachable interp S g₁ ts hR₂ hlen₂
      obtain ⟨hcls, hparty, hfits, hpeer, hok, hexit, hv_eq,
        inp, drs, outs, hv_split, hinp, hdrs, houts, hrf, hpf⟩ := hrm
      have hv_st : ∀ u ∈ v, VisStampsLt interp S g₁ ts u := fun _ hu => by
        rw [hv_eq] at hu
        exact visStampsLt_of_stepView hR₁ (_root_.DY.Trace.le_refl _) hlen₂ htr₂ hu
      have hdrs' : DrawsMatch interp r S g₂ drs ev.coins := by
        obtain ⟨pieces, hne, hpref, hrel⟩ := hdrs
        refine ⟨pieces, hne, hpref, ?_⟩
        have hsub : ∀ d ∈ drs, VisStampsLt interp S g₁ ts d :=
          fun d hd => hv_st d (by rw [hv_split]; simp [hd])
        clear hv_split hv_eq hne hpref; revert pieces
        induction drs with
        | nil => intro _ hrel; cases hrel; exact .nil
        | cons d _ ih_rel =>
          intro _ hrel; cases hrel with
          | cons hp htl =>
            exact .cons ((bytesMatchEntry_transfer hga (hsub d (List.mem_cons_self ..))).mpr hp)
              (ih_rel (fun d' hd' => hsub d' (List.mem_cons_of_mem _ hd')) _ htl)
      have houts' : OutputsMatch interp r S g₂ ev outs initIds := by
        unfold OutputsMatch at houts ⊢; split at houts
        · obtain ⟨o, rfl, ho⟩ := houts
          exact ⟨o, rfl, (bytesMatchEntry_transfer hga (hv_st o (by rw [hv_split]; simp))).mpr ho⟩
        · obtain ⟨o, rfl, ho⟩ := houts
          exact ⟨o, rfl, (bytesMatchEntry_transfer hga (hv_st o (by rw [hv_split]; simp))).mpr ho⟩
        · exact houts
      have hrf' : ReadsFaithfully interp r S g₂ (runSteps pre tr₀) inp ev.input := by
        unfold ReadsFaithfully at hrf ⊢; split at hrf
        · exact recvRepOn_transfer hga htr₁ hrf
        · exact fun p hp => recvRepOn_transfer hga htr₁ (hrf p hp)
        · exact preKeyRepOn_transfer hga htr₁ hrf
        · trivial
      have hpf' : PathFaithfulAt interp S g₂ (runSteps pre tr₀) s ev.input := by
        intro p hp; have hpf0 := hpf p hp
        have hknown_iff :
            (∃ ek ∈ bobDoneBaseKeys (runSteps pre tr₀),
                ecKey (gamma interp S g₂ ek) = p.baseKey.take 33) ↔
              (∃ ek ∈ bobDoneBaseKeys (runSteps pre tr₀),
                ecKey (gamma interp S g₁ ek) = p.baseKey.take 33) :=
          exists_congr fun ek => and_congr_right fun hek => by
            rw [cbadG2_gamma_eq hga (bobDoneBaseKeys_stampsLt hR₁ hlen₁ hek)]
        dsimp only at hpf0 ⊢; cases s <;> simp_all
      exact matchesEventsAtM_run1 hpre ⟨hcls, hparty, hfits, hpeer, hok, hexit, hv_eq,
        inp, drs, outs, hv_split,
        (bytesMatchEntry_transfer hga (hv_st inp (by rw [hv_split]; simp))).mpr hinp,
        hdrs', houts', hrf', hpf'⟩ (ih hR₂ hwf_ss hlen))
    (fun _ tr₀ pre ss' _ _ _ hpre hrej _ ih hReach hwf hlen => by
      obtain ⟨hwf_pre, hwf_ss⟩ := (stepsWF_append_iff pre ss' tr₀).mp hwf
      rw [runSteps_append] at hlen
      exact matchesEventsAtM_run0 hpre hrej (ih (runSteps_reachable pre hReach hwf_pre) hwf_ss hlen))
    (fun _ tr₀ pre s ss' ev _ _ _ hpre hem _ ih hReach hwf hlen => by
      obtain ⟨hwf_pre, hpre_s, _, hwf_ss⟩ := (stepsWF_append_iff pre (s :: ss') tr₀).mp hwf
      have hR₁ := runSteps_reachable pre hReach hwf_pre; have hR₂ := step_next_reachable hR₁ hpre_s
      rw [runSteps_append, runSteps] at hlen
      have hlen₂ := Nat.le_trans (_root_.DY.Trace.length_le _ _ (runSteps_le ss' _)) hlen
      have htr₂ := traceEntriesLt_of_reachable interp S g₁ ts hR₂ hlen₂
      refine matchesEventsAtM_env hpre ?_ (ih hR₂ hwf_ss hlen)
      cases ev with
      | leak _ _ =>
        obtain ⟨hcls, hleak, hp, hv_eq, v₀, rfl, hbme⟩ := envMatchesM_leak_iff.mp hem
        have hv₀_st : VisStampsLt interp S g₁ ts v₀ :=
          visStampsLt_of_stepView hR₁ (_root_.DY.Trace.le_refl _) hlen₂ htr₂ (by rw [← hv_eq]; simp)
        exact envMatchesM_leak_iff.mpr
          ⟨hcls, hleak, hp, hv_eq, v₀, rfl, (bytesMatchEntry_transfer hga hv₀_st).mpr hbme⟩
      | breakDH => exact envMatchesM_breakDH_iff.mpr (envMatchesM_breakDH_iff.mp hem)
      | breakKEM => exact envMatchesM_breakKEM_iff.mpr (envMatchesM_breakKEM_iff.mp hem)
      | invertDH _ _ =>
        obtain ⟨hm, pkIdx, hs_eq, hok, hmsg_pk, hv_eq, v₀, rfl, hbme⟩ := envMatchesM_invertDH_iff.mp hem
        have hv₀_st : VisStampsLt interp S g₁ ts v₀ :=
          visStampsLt_of_invertEntry (_root_.DY.Trace.le_refl _) htr₂ (Or.inl rfl)
            (by rw [← hv_eq]; simp)
        rw [← getMessageSentAt_map_gamma_eq hga (step_le_next s _) htr₂ pkIdx] at hmsg_pk
        exact envMatchesM_invertDH_iff.mpr
          ⟨hm, pkIdx, hs_eq, hok, hmsg_pk, hv_eq, v₀, rfl, (bytesMatchEntry_transfer hga hv₀_st).mpr hbme⟩
      | invertKEM _ _ =>
        obtain ⟨hm, pkIdx, hs_eq, hok, hmsg_pk, hv_eq, v₀, rfl, hbme⟩ := envMatchesM_invertKEM_iff.mp hem
        have hv₀_st : VisStampsLt interp S g₁ ts v₀ :=
          visStampsLt_of_invertEntry (_root_.DY.Trace.le_refl _) htr₂ (Or.inr rfl)
            (by rw [← hv_eq]; simp)
        rw [← getMessageSentAt_map_gamma_eq hga (step_le_next s _) htr₂ pkIdx] at hmsg_pk
        exact envMatchesM_invertKEM_iff.mpr
          ⟨hm, pkIdx, hs_eq, hok, hmsg_pk, hv_eq, v₀, rfl, (bytesMatchEntry_transfer hga hv₀_st).mpr hbme⟩
      | registerCorrupt _ _ => exact (envMatchesM_registerCorrupt_iff.mp hem).elim)
    hme hReach hwf hlen

theorem matchesEventsM_transfer {m : UAMode} {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g₁ g₂ : Ghost} {initIds : Option BundlePreKeyIds} {ts : Nat}
    (hfr : CBadSigmaFrame g₁ g₂ ts)
    {tr : ExecTrace} {ss : List Step} {evs : List CliEvent} {vis : List VisEntry}
    (hme : MatchesEventsAtM m interp r S g₁ initIds tr ss evs vis)
    (hReach : tr.Reachable reachability) (hwf : StepsWF ss tr) (hlen : (runSteps ss tr).length ≤ ts) :
    MatchesEventsAtM m interp r S g₂ initIds tr ss evs vis :=
  matchesEventsM_of_gammaAgree (cbadG2_gammaAgree_of_sigmaFrame interp S hfr) hme hReach hwf hlen

private theorem honestKeysOf_sent : ∀ (ss : List Step) (tr : ExecTrace) (u : _root_.DY.Bytes),
    u ∈ honestKeysOf tr ss → ∃ k, (runSteps ss tr).getMessageSentAt k = some u
  | [], _, _, hu => by simp [honestKeysOf] at hu
  | s :: ss, tr, u, hu => by
    unfold honestKeysOf Step.publishedSpqrKey? at hu
    rcases List.mem_append.mp hu with hu | hu
    · refine ⟨DY.Libsignal.Composed.Refinement.encryptOwnSpqrKeyIdx tr,
        cbadG2_getMessageSentAt_le (runSteps_le ss (s.next tr)) ?_⟩
      cases s with
      | messageEncrypt me stateIdx coinsLen pqIdx =>
        by_cases hpq : pqIdx = DY.Libsignal.Composed.Refinement.encryptAbortAfterSpqrIdx tr
        · simp [hpq] at hu
        · simp only [hpq, ↓reduceIte] at hu
          rcases hm : (Step.next (.messageEncrypt me stateIdx coinsLen pqIdx) tr).getMessageSentAt
            (DY.Libsignal.Composed.Refinement.encryptOwnSpqrKeyIdx tr) with _ | _ <;> simp [hm] at hu
          subst hu; rfl
      | _ => simp at hu
    · exact honestKeysOf_sent ss (s.next tr) u hu

private theorem honestSaltsOf_stampsLt {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ts : Nat} {ss : List Step}
    (htr : TraceEntriesLt interp S g ts (runTrace r ss)) :
    ∀ s ∈ honestSaltsOf r ss, StampsLt interp S g ts s := fun _ hs =>
  (List.mem_cons.mp hs).elim (fun h => h ▸ stampsLt_zeroKey interp S g ts) fun hs' =>
    let ⟨_, hk⟩ := honestKeysOf_sent ss (setupTrace r) _ hs'
    cbadG2_stampsLt_getMessageSentAt_of_entries htr hk

theorem recvCollisionOn_of_gammaAgree {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g₁ g₂ : Ghost} {ts : Nat} (hga : CBadGammaAgree interp S g₁ g₂ ts)
    {ss₁ : List Step} {vis₁ : List VisEntry} {t : _root_.DY.Bytes}
    (hReach₁ : (runTrace r ss₁).Reachable reachability) (hlen₁ : (runTrace r ss₁).length ≤ ts)
    (hvis₁ : ∀ v ∈ vis₁, VisStampsLt interp S g₁ ts v)
    (ht : StampsLt interp S g₁ ts t)
    (hcol : RecvCollisionOn interp r S g₁ (runTrace r ss₁) vis₁ (honestSaltsOf r ss₁) t) :
    RecvCollisionOn interp r S g₂ (runTrace r ss₁) vis₁ (honestSaltsOf r ss₁) t := by
  let tr₁ := runTrace r ss₁
  have htr₁ := traceEntriesLt_of_reachable interp S g₁ ts hReach₁ hlen₁
  have hpre := cbadG2_stampsLt_prefixTerms interp S g₁ r hReach₁ hlen₁ hvis₁
  have hstates := fun st (hst : st ∈ availableStates r tr₁) =>
    cbadG2_stateStampsLt_availableStates (S := S) (g := g₁) (n := ts) htr₁ hst
  have hsalts := honestSaltsOf_stampsLt (r := r) (ss := ss₁) htr₁
  have hsk := cbadG2_stampsLt_skippedLogged_of_entries htr₁
  unfold RecvCollisionOn at hcol ⊢
  cases hp : parseTrSignalMsg t with
  | none =>
    simp only [hp] at hcol ⊢
    exact (cbadG2_memoCollisionOn_iff hga hpre (fun _ hu => List.mem_singleton.mp hu ▸ ht)).mpr hcol
  | some msg =>
    simp only [hp] at hcol ⊢
    have hmsg := stampsLt_parseTrSignalMsg ht hp
    have htrials := cbadG2_stampsLt_whisperTrials (r := r) htr₁ hstates hmsg
    have hwt_eq : whisperTrials interp r S g₂ tr₁ msg = whisperTrials interp r S g₁ tr₁ msg :=
      whisperTrials_congr_gamma (cbadG2_gamma_eq hga hmsg.2.2.1)
        (fun st hst_mem c hc => cbadG2_gamma_eq hga ((hstates st hst_mem).2.2.2.2.2.2 c hc).1)
        (fun idx hlt s pk ctr seed rIdx src hget =>
          cbadG2_gamma_eq hga (hsk idx s pk ctr seed rIdx src hlt hget).2)
    rw [hwt_eq]
    rcases hcol with hmemo | hmac
    · refine Or.inl ((cbadG2_memoCollisionOn_iff hga hpre fun u hu => ?_).mpr hmemo)
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ht
      · obtain ⟨ctx, hctx, hu_ctx⟩ := List.mem_flatMap.mp hu
        have htr_ctx := htrials ctx hctx; unfold trialTerms at hu_ctx
        rcases List.mem_append.mp hu_ctx with hu_ex | hu_rest
        · exact htr_ctx.2.2.1 u hu_ex
        · revert hu_rest; cases hseed_eq : ctx.seed? with
          | none => exact nofun
          | some seed =>
            dsimp only; intro hu_flat; obtain ⟨salt, hsalt, hu_salt⟩ := List.mem_flatMap.mp hu_flat
            exact cbadG2_stampsLt_saltTerms htr_ctx.1 htr_ctx.2.1 hmsg
              (htr_ctx.2.2.2.2 seed hseed_eq) (hsalts salt hsalt) u hu_salt
    · exact Or.inr (Symbolic.Swarm.Stage1Trials.MacTagForgeryOrCollision.congr_gamma
        (cbadG2_gamma_eq hga hmsg.2.1).symm (cbadG2_gamma_eq hga hmsg.1).symm
        (fun ctx hctx seed hseed => (cbadG2_gamma_eq hga ((htrials ctx hctx).2.2.2.2 seed hseed)).symm)
        (fun ctx hctx seed hseed s hs =>
          let htr_ctx := htrials ctx hctx
          let hs_lt := (List.mem_append.mp hs).elim (htr_ctx.2.2.2.1 s) (hsalts s)
          let ⟨hc, hm, hi⟩ := stampsLt_trMsgKeys hs_lt (htr_ctx.2.2.2.2 seed hseed)
          ⟨(cbadG2_gamma_eq hga hc).symm, (cbadG2_gamma_eq hga hm).symm,
           (cbadG2_gamma_eq hga hi).symm,
           (cbadG2_gamma_eq hga (stampsLt_computeMac hm htr_ctx.1 htr_ctx.2.1 hmsg.1)).symm⟩)
        (fun _ _ _ _ _ hterm => (cbadG2_gamma_eq hga (stampsLt_wire_of_computeMac (hterm ▸ hmsg.2.1))).symm)
        hmac)

theorem recvCollisionOn_transfer {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g₁ g₂ : Ghost} {ts : Nat} (hfr : CBadSigmaFrame g₁ g₂ ts)
    {ss₁ : List Step} {vis₁ : List VisEntry} {t : _root_.DY.Bytes}
    (hReach₁ : (runTrace r ss₁).Reachable reachability) (hlen₁ : (runTrace r ss₁).length ≤ ts)
    (hvis₁ : ∀ v ∈ vis₁, VisStampsLt interp S g₁ ts v)
    (ht : StampsLt interp S g₁ ts t)
    (hcol : RecvCollisionOn interp r S g₁ (runTrace r ss₁) vis₁ (honestSaltsOf r ss₁) t) :
    RecvCollisionOn interp r S g₂ (runTrace r ss₁) vis₁ (honestSaltsOf r ss₁) t :=
  recvCollisionOn_of_gammaAgree (cbadG2_gammaAgree_of_sigmaFrame interp S hfr)
    hReach₁ hlen₁ hvis₁ ht hcol

theorem kyberMismatchOn_of_gammaAgree {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g₁ g₂ : Ghost} {ts : Nat} (hga : CBadGammaAgree interp S g₁ g₂ ts)
    {p : PreKeyFields} {x : PreKeyRep} (hct : StampsLt interp S g₁ ts x.ct)
    (hkm : KyberMismatchOn interp r S g₁ p x) :
    KyberMismatchOn interp r S g₂ p x := by
  obtain ⟨eTerm, ct_b, ss_b, hct_eq, he_len, hct_p, henc, hdec⟩ := hkm
  rw [hct_eq, kemEncap_fst_eq_pack] at hct
  have hγe := cbadG2_gamma_eq hga
    ((stampsLt_kemEncap_pack interp S g₁ ts ⟨r.pqpkPubTerm, eTerm⟩).mp hct).2
  rw [← hγe] at he_len henc
  exact ⟨eTerm, ct_b, ss_b, hct_eq, he_len, hct_p, henc, hdec⟩

theorem stepReadsCollisionOn_of_gammaAgree {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g₁ g₂ : Ghost} {ts : Nat} (hga : CBadGammaAgree interp S g₁ g₂ ts)
    {ss₁ : List Step} {vis₁ : List VisEntry} {input : HwBytes} {m : Step}
    (hReach₁ : (runTrace r ss₁).Reachable reachability) (hlen₁ : (runTrace r ss₁).length ≤ ts)
    (hvis₁ : ∀ v ∈ vis₁, VisStampsLt interp S g₁ ts v)
    (hcol : StepReadsCollisionOn interp r S g₁ (runTrace r ss₁) vis₁ (honestSaltsOf r ss₁) input m) :
    StepReadsCollisionOn interp r S g₂ (runTrace r ss₁) vis₁ (honestSaltsOf r ss₁) input m := by
  have htr₁ := traceEntriesLt_of_reachable interp S g₁ ts hReach₁ hlen₁
  cases m <;> simp only [StepReadsCollisionOn] at hcol ⊢
  case messageDecrypt | messageDecryptSkipped =>
    obtain ⟨b, t, hrb, hsent, hrc⟩ := hcol
    exact ⟨b, t, hrb, hsent, recvCollisionOn_of_gammaAgree hga hReach₁ hlen₁ hvis₁
      (cbadG2_stampsLt_getMessageSentAt_of_entries htr₁ hsent) hrc⟩
  case bobStart =>
    obtain ⟨p, ek, ct, msg, hp, hek, hct, hmsg, hkm⟩ := hcol
    exact ⟨p, ek, ct, msg, hp, hek, hct, hmsg, kyberMismatchOn_of_gammaAgree hga
      (cbadG2_stampsLt_getMessageSentAt_of_entries htr₁ hct) hkm⟩

theorem stepReadsCollisionOn_transfer {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g₁ g₂ : Ghost} {ts : Nat} (hfr : CBadSigmaFrame g₁ g₂ ts)
    {ss₁ : List Step} {vis₁ : List VisEntry} {input : HwBytes} {m : Step}
    (hReach₁ : (runTrace r ss₁).Reachable reachability) (hlen₁ : (runTrace r ss₁).length ≤ ts)
    (hvis₁ : ∀ v ∈ vis₁, VisStampsLt interp S g₁ ts v)
    (hcol : StepReadsCollisionOn interp r S g₁ (runTrace r ss₁) vis₁ (honestSaltsOf r ss₁) input m) :
    StepReadsCollisionOn interp r S g₂ (runTrace r ss₁) vis₁ (honestSaltsOf r ss₁) input m :=
  stepReadsCollisionOn_of_gammaAgree (cbadG2_gammaAgree_of_sigmaFrame interp S hfr)
    hReach₁ hlen₁ hvis₁ hcol

private theorem split_ss₀_of_noRecvRead {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss₀ δ ss₁ ss₂ : List Step} {ms : Step}
    {vis₁ : List VisEntry} {inp : HwBytes}
    (hss : ss₀ ++ δ = ss₁ ++ ms :: ss₂)
    (hδ : ∀ x ∈ δ, isRecvReadStep x = false)
    (hcol : StepReadsCollisionOn interp r S g (runTrace r ss₁) vis₁ (honestSaltsOf r ss₁) inp ms) :
    ∃ k, ss₀ = ss₁ ++ ms :: ss₂.take k := by
  have hilt : ss₁.length < ss₀.length := by
    by_contra hge
    have hget := congrArg (·[ss₁.length]?) hss
    rw [List.getElem?_append_right (Nat.le_of_not_lt hge),
      List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hget
    exact not_stepReadsCollisionOn_of_isRecvReadStep_false (hδ ms (List.mem_of_getElem? hget)) hcol
  refine ⟨ss₀.length - ss₁.length - 1, ?_⟩
  have htake := congrArg (List.take ss₀.length) hss
  rwa [List.take_left, List.take_append, List.take_of_length_le (Nat.le_of_lt hilt),
    show ss₀.length - ss₁.length = (ss₀.length - ss₁.length - 1) + 1 by omega,
    List.take_succ_cons] at htake

theorem not_readCollisionCliM_of_gammaAgree_noDecrypt {m : UAMode} {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g₀ g' : Ghost} {ts : Nat}
    {ss₀ δ : List Step} {evs : List CliEvent}
    (hga : CBadGammaAgree interp S g' g₀ ts)
    (hwf₀ : ModelRunWF r ss₀) (hlen₀ : (runTrace r ss₀).length ≤ ts)
    (hδ : ∀ x ∈ δ, isRecvReadStep x = false)
    (hnrc₀ : ¬ ReadCollisionCliM m interp r S g₀ (ss₀ ++ δ) evs) :
    ¬ ReadCollisionCliM m interp r S g' (ss₀ ++ δ) evs := by
  intro hrc
  obtain ⟨evs₁, ev, evs₂, ss₁, ss₂, ms, vis₁, out, hevs, hss, hcmd, hexit, hme₁, hcol⟩ :=
    readCollisionCliM_iff.mp hrc
  obtain ⟨k, hss₀⟩ := split_ss₀_of_noRecvRead hss hδ hcol
  have hReach_setup := hwf₀.2.1
  have hwf₁ : StepsWF ss₁ (setupTrace r) :=
    ((stepsWF_append_iff ss₁ (ms :: ss₂.take k) (setupTrace r)).mp (hss₀ ▸ hwf₀.2.2.1)).1
  have hReach₁ := runSteps_reachable ss₁ hReach_setup hwf₁
  have hlen₁ : (runTrace r ss₁).length ≤ ts := by
    have hle_tr : runTrace r ss₁ ≤ runTrace r ss₀ := by
      rw [hss₀, Base.runTrace_append]; exact runSteps_le _ _
    exact Nat.le_trans (_root_.DY.Trace.length_le _ _ hle_tr) hlen₀
  exact hnrc₀ (readCollisionCliM_iff.mpr ⟨evs₁, ev, evs₂, ss₁, ss₂, ms, vis₁, out, hevs, hss, hcmd, hexit,
    matchesEventsM_of_gammaAgree hga hme₁ hReach_setup hwf₁ hlen₁,
    stepReadsCollisionOn_of_gammaAgree hga hReach₁ hlen₁
      (matchesEventsM_visStampsLt hme₁ hReach_setup hwf₁ hlen₁
        (traceEntriesLt_of_reachable interp S g' ts hReach₁ hlen₁)) hcol⟩)

theorem not_readCollisionCliM_snoc_noDecrypt {m : UAMode} {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g₀ g' : Ghost} {ts : Nat}
    {ss₀ δ : List Step} {evs_pre : List CliEvent} {ev₀ : RunEvent}
    (hfr : CBadSigmaFrame g₀ g' ts) (hwf₀ : ModelRunWF r ss₀) (hlen₀ : (runTrace r ss₀).length ≤ ts)
    (hδ : ∀ x ∈ δ, isRecvReadStep x = false)
    (hnoAccRecv : ∀ peer out, ev₀.cmd = .recv peer → ev₀.exit ≠ some (0, out))
    (hnrc₀ : ¬ ReadCollisionCliM m interp r S g₀ ss₀ evs_pre) :
    ¬ ReadCollisionCliM m interp r S g' (ss₀ ++ δ) (evs_pre ++ [.run ev₀]) := by
  have hga := cbadG2_gammaAgree_of_sigmaFrame interp S ⟨fun i hi n => (hfr.1 i hi n).symm, hfr.2.symm⟩
  refine not_readCollisionCliM_of_gammaAgree_noDecrypt hga hwf₀ hlen₀ hδ fun hrc => ?_
  obtain ⟨evs₁, ev, evs₂, ss₁, ss₂, ms, vis₁, out, hevs, hss, ⟨peer, hcmd⟩, hexit, hme₁, hcol⟩ :=
    readCollisionCliM_iff.mp hrc
  have hevs₂_ne : evs₂ ≠ [] := by
    rintro rfl; have heq := List.append_inj_right' hevs rfl
    simp only [List.cons.injEq, CliEvent.run.injEq, and_true] at heq; subst heq
    exact hnoAccRecv peer out hcmd hexit
  have hevs_pre : evs_pre = evs₁ ++ .run ev :: evs₂.dropLast := by
    have hsplit : evs₁ ++ .run ev :: evs₂ =
        (evs₁ ++ .run ev :: evs₂.dropLast) ++ [evs₂.getLast hevs₂_ne] := by
      have hlast := (List.dropLast_append_getLast hevs₂_ne).symm
      calc evs₁ ++ .run ev :: evs₂
          = evs₁ ++ (.run ev :: (evs₂.dropLast ++ [evs₂.getLast hevs₂_ne])) := by rw [← hlast]
        _ = (evs₁ ++ .run ev :: evs₂.dropLast) ++ [evs₂.getLast hevs₂_ne] := by simp
    exact List.append_inj_left' (hevs.trans hsplit) rfl
  obtain ⟨k, hss₀⟩ := split_ss₀_of_noRecvRead hss hδ hcol
  exact hnrc₀ (readCollisionCliM_iff.mpr
    ⟨evs₁, ev, evs₂.dropLast, ss₁, ss₂.take k, ms, vis₁, out, hevs_pre, hss₀, ⟨peer, hcmd⟩, hexit, hme₁, hcol⟩)

end Symbolic.Proofs.Swarm.UA.SlotInitTransfer
