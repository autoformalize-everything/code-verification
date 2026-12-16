/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Phase  -- proof-setup: allow-public-import

/-! # Guarded-support and coupling restriction (`Compiled`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Compiled

open _root_.ReductionDsl (Sig Iface)
open Interface (wireSpec AnsPred ansGuard gsupp)
open Guard (AnswersIn simulateQ_ansGuard_run)
open Simulation (Coup liftImpl simulateQ_liftImpl)
open OracleComp OracleSpec

variable {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  {ι' : Type} {spec' : OracleSpec ι'} (impl : QueryImpl (unifSpec + wireSpec I) (OracleComp spec'))
  (Ans : AnsPred I)

theorem gsupp_of_simulateQ (hA : AnswersIn impl Ans) {α : Type}
    (oa : OracleComp (unifSpec + wireSpec I) α) {a : α} (ha : a ∈ support (simulateQ impl oa)) :
    a ∈ gsupp I Ans oa :=
  Computational.Proofs.WordRAM.Compile.PhaseSim.support_simulateQ_subset impl _ <| by
    rw [simulateQ_ansGuard_run impl Ans hA oa, support_map]; exact ⟨a, ha, rfl⟩

theorem coup_restrict_map (hA : AnswersIn impl Ans) {α β γ : Type} {R : α → β → Prop}
    (x : OptionT (OracleComp spec') α) (W : OracleComp (unifSpec + wireSpec I) γ) (m : γ → β)
    (P : β → Prop) (hP : ∀ v ∈ gsupp I Ans W, P (m v))
    (h : Coup R x (simulateQ (liftImpl impl) (m <$> W))) :
    Coup (fun a b => R a b ∧ P b) x (simulateQ (liftImpl impl) (m <$> W)) := by
  obtain ⟨J, h1, h2, h3⟩ := h
  refine ⟨J, h1, h2, fun p hp => ⟨h3 p hp, ?_⟩⟩
  have hs : some p.2 ∈ support (Prod.snd <$> J).run := by
    rw [OptionT.run_map, support_map]; exact ⟨some p, hp, rfl⟩
  rw [h2, simulateQ_liftImpl, OptionT.run_lift] at hs
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff, Option.some.injEq] at hs
  obtain ⟨b, hb, hbe⟩ := hs
  rw [← hbe, simulateQ_map, support_map] at hb
  obtain ⟨v, hv, hve⟩ := hb
  exact hve ▸ hP v (gsupp_of_simulateQ impl Ans hA W hv)

end Computational.Proofs.WordRAM.Compile.Compiled
