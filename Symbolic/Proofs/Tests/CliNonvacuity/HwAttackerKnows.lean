/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.LegacyFromInit.AsmSecure
import Symbolic.Proofs.Tests.CliNonvacuity.SessionCollisionsAux
import Symbolic.Proofs.Tests.Shared.ExplanationTightness.TRCommon
import DyLeanLemmas.DY.Misc.Fixpoint
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.ProtocolEvent
public import Symbolic.Proofs.Tests.CliNonvacuity.SessionStepsAux -- proof-setup: allow-public-import

/-!
# Positive `HwAttackerKnows` Non-Vacuity Proof

Proves that on the CLI-explained exposed-session trace (`evsExposed`, hardware view `visAt 11`),
Alice's leaked receiving chain key `keys1.ck` matches the leaked bytes `ckrBytes` of
`.env (.leak "alice" ckrBytes)` on `leakCkrEntry`, is absent from `setupSent r0`, and satisfies
`HwAttackerKnows r0 (visAt 11) keys1.ck`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Tests.CliNonvacuity.HwAttackerKnows

open scoped DY.Libsignal.Composed
open DY
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent)
open DY.Libsignal.TripleRatchet (TREvent)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup OpaqueSymbolSemantics Ghost Step VisEntry
   newIndices trExposureAt exposures stepView setupSent
   BytesMatchEntry Explains HwAttackerKnows)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession
  (keys1 stA4 t11 t12 t11_length t12_length t12_exposedCKr_at t12_ck_sent_at)
open Symbolic.Proofs.Tests.Shared.ExplanationTightness.TRCommon (keys1_eq_pqxdhKdf)
open Symbolic.Proofs.Tests.CliNonvacuity.Witness (myInterp)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag (r0_eq_comp)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDefs (r0 S0 myGhost msExposed move7_leakCkr move7_next move7_ok)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionTraces (ckrBytes leakEvCkr evsExposed)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionStepsAux (visBetween visSteps visAt)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionSteps (envMatches_7 explains_exposed)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionCollisionsAux (setupSent_r0Comp_eq)

/-- The visible `.leak` entry emitted by `move7_leakCkr` at trace index `72` of `t12`. -/
@[expose] def leakCkrEntry : VisEntry := ⟨.leak, [keys1.ck], .leakRecord, some 72⟩

private theorem leakCkrEntry_mem_exposures : leakCkrEntry ∈ exposures t11 t12 := by
  have hev : t12.getEventAt TREvent 72 = some (.ExposedCKr (stA4.sessionInfo "alice") keys1.ck 0 1) := by
    rw [DY.Trace.getEventAt_eq_1, (DY.Trace.EventLoggedAt_eq_1 _ _ _).mp t12_exposedCKr_at]
  have hmsg : t12.getMessageSentAt 73 = some keys1.ck := by
    rw [DY.Trace.getMessageSentAt_eq_1, (DY.Trace.MessageSentAt_eq_1 _ _ _).mp t12_ck_sent_at]
  exact List.mem_append_right _ (List.mem_filterMap.mpr
    ⟨72, by simp [newIndices, t11_length, t12_length], by simp [trExposureAt, hev, hmsg, leakCkrEntry]⟩)

theorem leakCkrEntry_mem_visAt_11 : leakCkrEntry ∈ visAt 11 :=
  List.mem_flatten.mpr ⟨visBetween move7_leakCkr t11 t12 none false, by simp [visSteps],
    by simpa [visBetween, move7_leakCkr] using leakCkrEntry_mem_exposures⟩

theorem bytesMatchEntry_leakCkrEntry : BytesMatchEntry myInterp r0 S0 myGhost .leak ckrBytes leakCkrEntry := by
  obtain ⟨_, _, _, hvlist, v0, hv0, hbme⟩ := envMatches_7
  have hstep : stepView move7_leakCkr t11 false = exposures t11 t12 := by
    unfold stepView; rw [move7_next, move7_ok]; rfl
  have hmem : leakCkrEntry ∈ [v0] := by rw [← hv0, hvlist, hstep]; exact leakCkrEntry_mem_exposures
  rw [List.mem_singleton.mp hmem]; exact hbme

theorem keys1_ck_not_mem_setupSent : keys1.ck ∉ setupSent r0 := by
  rw [r0_eq_comp, setupSent_r0Comp_eq]
  intro hmem; obtain ⟨_, hikm⟩ := keys1_eq_pqxdhKdf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with heq | heq | heq | heq | heq | heq | heq | heq <;>
    rw [hikm] at heq <;> exact DY.BytesView.pack_ne_pack_of_proj_none heq

theorem hwAttackerKnows_keys1_ck : HwAttackerKnows r0 (visAt 11) keys1.ck := by
  unfold HwAttackerKnows; rw [DY.Fixpoint.mkLeastFixpoint_eq_1]
  exact fun _ hstep =>
    hstep keys1.ck (Or.inr (Or.inr ⟨leakCkrEntry, leakCkrEntry_mem_visAt_11, List.mem_singleton.mpr rfl, trivial⟩))

theorem leakEvCkr_mem_evsExposed : .env (.leak "alice" ckrBytes) ∈ evsExposed := by
  simp [evsExposed, leakEvCkr]

theorem hwAttackerKnows_leak_nonvacuous_proof :
    ∃ (interp : ExternInterpretation) (r : ProtocolSetup) (S : OpaqueSymbolSemantics)
      (g : Ghost) (ss : List Step) (vis : List VisEntry) (evs : List CliEvent)
      (t : DY.Bytes) (p : Participant) (bs : HwBytes),
      Explains interp r S g ss vis evs ∧
      .env (.leak p bs) ∈ evs ∧
      (∃ v ∈ vis, v.kind = .leak ∧ t ∈ v.terms ∧ BytesMatchEntry interp r S g .leak bs v) ∧
      t ∉ setupSent r ∧
      HwAttackerKnows r vis t :=
  ⟨myInterp, r0, S0, myGhost, msExposed, visAt 11, evsExposed, keys1.ck, "alice", ckrBytes,
    explains_exposed, leakEvCkr_mem_evsExposed,
    ⟨leakCkrEntry, leakCkrEntry_mem_visAt_11, rfl, List.mem_singleton.mpr rfl, bytesMatchEntry_leakCkrEntry⟩,
    keys1_ck_not_mem_setupSent, hwAttackerKnows_keys1_ck⟩

end Symbolic.Proofs.Tests.CliNonvacuity.HwAttackerKnows
