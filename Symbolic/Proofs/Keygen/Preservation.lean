/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Specifications.Refinement.RefinementPreservation
import DY.Misc.Fixpoint
import DY.Trace.Basic
import DyLeanLemmas.DY.Misc.Fixpoint
import DyLeanLemmas.DY.Trace.Basic
import Symbolic.Proofs.Keygen.MultiKeySetup
import Symbolic.Proofs.SpecLemmas.Refinement.Composed.ModelTraces

/-!
# Directory-Opaque `keygen` Refinement Preservation

Proves `allSecurityQueriesHoldOnHwTraceKeygen_of_model` and
`comp_refinement_preservation_cli_keygen : ∀ R, CompRefinementPreservationCli R` without
importing any `LibsignalBinary.Proofs.*` or `CliElfLib` modules.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Keygen.Preservation

open scoped DY.Libsignal.Composed DY.Libsignal.Composed.Refinement
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (Inputs Outcome)
open DY (Bytes ExecTrace Trace)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed (reachability)
open DY.Libsignal.Composed.Refinement (
  Ghost OpaqueSymbolSemantics Step StepsWF VisEntry VisKnown
  lastSent lastSent_known newSent_known runSteps stepView_known
)
open DY.Libsignal.Composed.Refinement.Cli (CompRefinementPreservationCli)
open DY.Libsignal.Composed.Refinement.Keygen (
  AllSecurityQueriesHoldOnHwTraceKeygen BundlePreKeyIdsKg CliEventKg
  ExplainsKeygen HwAttackerKnowsKeygen KeygenBoot KeygenSetup MatchesEventsAtKeygen
  invertEntryKg runTraceN setupTraceN
)
open DY.Libsignal.Composed.Security (AllModelSecurityQueriesHold)
open Symbolic.Proofs.Keygen.MultiKeySetup (setupActN_reachable_and_secure)

/-! ## Hardware Attacker Knowledge Transfer (`ExplainsKeygen` → `AttackerKnows`) -/

private theorem runSteps_append : ∀ (xs ys : List Step) (tr : ExecTrace),
    runSteps (xs ++ ys) tr = runSteps ys (runSteps xs tr)
  | [], _, _ => rfl
  | s :: xs, ys, tr => runSteps_append xs ys (s.next tr)

private theorem runSteps_le : ∀ (ss : List Step) (tr : ExecTrace), tr ≤ runSteps ss tr
  | [], tr => Trace.le_refl tr
  | s :: ss, tr => Trace.le_trans _ _ _ ((reachability.step s.toInput).2.run tr).2.property
      (runSteps_le ss (s.next tr))

private theorem stepsWF_append : ∀ (xs : List Step) {ys : List Step} {tr : ExecTrace},
    StepsWF (xs ++ ys) tr → StepsWF xs tr ∧ StepsWF ys (runSteps xs tr)
  | [], _, _, h => ⟨trivial, h⟩
  | _ :: xs, _, _, ⟨hpre, hloc, hrest⟩ =>
    let ⟨hxs, hys⟩ := stepsWF_append xs hrest; ⟨⟨hpre, hloc, hxs⟩, hys⟩

private theorem runSteps_reachable : ∀ (ss : List Step) {tr : ExecTrace},
    tr.Reachable reachability → StepsWF ss tr → (runSteps ss tr).Reachable reachability
  | [], _, hReach, _ => hReach
  | s :: ss, _, hReach, ⟨hpre, _, hwf⟩ =>
    runSteps_reachable ss (.Step s.toInput hpre hReach) hwf

private theorem matchesEventsKeygen_known {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {initIds : Option BundlePreKeyIdsKg} {bobBk : Option HwBytes}
    {tr : ExecTrace} {ss : List Step} {evs : List CliEventKg} {vis : List VisEntry}
    (hMe : MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss evs vis)
    (hReach : tr.Reachable reachability) (hWF : StepsWF ss tr) :
    ∀ {v : VisEntry}, v ∈ vis → VisKnown (runSteps ss tr) v := by
  induction hMe with
  | nil _ => intro _ hv; cases hv
  | @run1 _ _ _ pre s ss' _ _ _ _ _ hRun _ ih =>
    obtain ⟨hWFPre, hPreS, _, hWFSS⟩ := stepsWF_append pre hWF
    have hR1 := runSteps_reachable pre hReach hWFPre
    rw [runSteps_append]; intro _ hv
    rcases List.mem_append.mp hv with hvStep | hvs
    · rw [hRun.2.2.2.2.2.2.1] at hvStep; exact (stepView_known hR1 hvStep).mono (runSteps_le ss' _)
    · exact ih (.Step s.toInput hPreS hR1) hWFSS hvs
  | @run0 _ _ _ pre _ _ _ _ _ _ _ ih =>
    obtain ⟨hWFPre, hWFSS⟩ := stepsWF_append pre hWF
    rw [runSteps_append]; exact ih (runSteps_reachable pre hReach hWFPre) hWFSS
  | @env _ _ tr₀ pre s ss' ev _ _ _ _ hEnv _ ih =>
    obtain ⟨hWFPre, hPreS, _, hWFSS⟩ := stepsWF_append pre hWF
    have hR1 := runSteps_reachable pre hReach hWFPre
    rw [runSteps_append]; intro _ hv
    rcases List.mem_append.mp hv with hvStep | hvs
    · cases ev with
      | leak _ _ => rw [hEnv.2.2.2.1] at hvStep; exact (stepView_known hR1 hvStep).mono (runSteps_le ss' _)
      | breakDH | breakKEM => rw [hEnv.2] at hvStep; cases hvStep
      | invertDH _ _ | invertKEM _ _ =>
        obtain ⟨_, _, _, _, hv_eq, _⟩ := hEnv; rw [hv_eq] at hvStep; unfold invertEntryKg at hvStep
        rcases hls : lastSent (runSteps pre tr₀) (s.next (runSteps pre tr₀)) with _ | _ <;> rw [hls] at hvStep
        · cases hvStep
        · simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hvStep; subst hvStep
          exact fun _ _ ht => Bytes.AttackerKnows_le _ _ _ (runSteps_le ss' _)
            ((List.mem_singleton.mp ht) ▸ lastSent_known hls)
      | registerCorrupt _ _ => exact False.elim hEnv
    · exact ih (.Step s.toInput hPreS hR1) hWFSS hvs
  | clear _ ih => exact ih hReach hWF

private theorem hwAttackerKnowsKeygen_implies_attackerKnows {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup}
    {kb : KeygenBoot Rel ks} {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step}
    {vis : List VisEntry} {evs : List CliEventKg}
    (h : ExplainsKeygen interp kemKeyGen ks kb S g ss vis evs) {t : Bytes}
    (ht : HwAttackerKnowsKeygen ks vis t) : t.AttackerKnows (runTraceN ks ss) := by
  obtain ⟨_, _, _, ⟨_, hSetupReach, hStepsWF, _⟩, hMe⟩ := h
  unfold HwAttackerKnowsKeygen at ht; rw [DY.Fixpoint.mkLeastFixpoint_eq_1] at ht
  refine ht (fun b => b.AttackerKnows (runTraceN ks ss)) fun b hb =>
    hb.elim (Bytes.AttackerKnows.prove DY.AttackerKnowledge.attackerKnowledge b (runTraceN ks ss)) ?_
  rintro (hs | ⟨v, hv, htMem, ho⟩)
  · exact Bytes.AttackerKnows_le _ _ _ (runSteps_le ss (setupTraceN ks)) (newSent_known hs)
  · have hvk := matchesEventsKeygen_known hMe hSetupReach hStepsWF hv
    cases hk : v.kind <;> rw [hk] at ho <;>
      first | exact False.elim ho | exact hvk (.inl hk) b htMem
            | exact hvk (.inr (.inl hk)) b htMem | exact hvk (.inr (.inr hk)) b htMem

theorem allSecurityQueriesHoldOnHwTraceKeygen_of_model
    {Rel : Inputs → Option Outcome → Prop} (hmodel : AllModelSecurityQueriesHold)
    (interp : ExternInterpretation) (kemKeyGen : HwBytes → HwBytes × HwBytes)
    (ks : KeygenSetup) (hwf : DY.Libsignal.Composed.Refinement.Keygen.KeygenSetupWF ks)
    (kb : KeygenBoot Rel ks) (S : OpaqueSymbolSemantics) (evs : List CliEventKg) :
    AllSecurityQueriesHoldOnHwTraceKeygen interp kemKeyGen ks kb S evs :=
  fun _ ss vis hexp =>
    (setupActN_reachable_and_secure hmodel ks hwf ss hexp.2.2.2.1 vis
      (fun _ ht => hwAttackerKnowsKeygen_implies_attackerKnows hexp ht)).2

theorem comp_refinement_preservation_cli_keygen (R : Inputs → Option Outcome → Prop) :
    CompRefinementPreservationCli R := fun hmodel hrefFor interp hext hmatch ks hwf kb evs htr hinv _ =>
  match hrefFor interp hext hmatch ks hwf kb evs htr hinv with
  | .inl hexp => .inl ⟨hexp, allSecurityQueriesHoldOnHwTraceKeygen_of_model hmodel interp _ ks hwf kb _ evs⟩
  | .inr ⟨evs₁, ev, evs₂, g, ss, vis, heq, hexp₁, hnext⟩ =>
    .inr ⟨evs₁, ev, evs₂, heq, ⟨g, ss, vis, hexp₁, hnext⟩,
      allSecurityQueriesHoldOnHwTraceKeygen_of_model hmodel interp _ ks hwf kb _ evs₁⟩

end Symbolic.Proofs.Keygen.Preservation
