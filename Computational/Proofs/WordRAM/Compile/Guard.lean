/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.WireBridge  -- proof-setup: allow-public-import

/-! # Answer-guard invisibility (`Guard`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Guard

open _root_.ReductionDsl (Sig Ops Comp Iface Ty Env)
open Interface (wireSpec wireEval AnsPred ansGuard guardRun wireEvalA)
open OracleComp OracleSpec

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  {ι' : Type} {spec' : OracleSpec ι'}
  (impl : QueryImpl (unifSpec + wireSpec I) (OracleComp spec')) (A : AnsPred I)

@[expose] def AnswersIn : Prop :=
  ∀ (g : I.Tag) (x : (I.dom g).denote), ∀ y ∈ support (impl (.inr ⟨g, x⟩)), A g x y

theorem simulateQ_ansGuard_run (hA : AnswersIn impl A) {α : Type}
    (oa : OracleComp (unifSpec + wireSpec I) α) :
    simulateQ impl (simulateQ (ansGuard I A) oa).run = some <$> simulateQ impl oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t mx ih =>
    rcases t with u | ⟨g, x⟩
    · simp [ansGuard, ih]
    · simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query]
      simp [ansGuard, OptionT.run_bind, Option.elimM, OptionT.run_lift]
      refine bind_congr_of_forall_mem_support _ fun y hy => by simp [hA g x y hy, ih]

theorem simulateQ_guardRun (hA : AnswersIn impl A) {α : Type}
    (oa : OracleComp (unifSpec + wireSpec I) (Option α)) :
    simulateQ impl (guardRun I A oa) = simulateQ impl oa := by
  simp [guardRun, simulateQ_ansGuard_run impl A hA]

theorem simulateQ_wireEvalA (hA : AnswersIn impl A) {Γ : List (Ty S)} {t : Ty S}
    (cm : Comp O I Γ t) (ρ : Env Γ) :
    simulateQ impl (wireEvalA I A cm ρ) = some <$> simulateQ impl (wireEval cm ρ) :=
  simulateQ_ansGuard_run impl A hA _

theorem simulateQ_of_compOK_eq (hA : AnswersIn impl A) {Γ : List (Ty S)} {t : Ty S}
    (cm : Comp O I Γ t) (ρ : Env Γ) {β : Type}
    (F : OracleComp (unifSpec + wireSpec I) (Option (t.denote × β)))
    (h : Option.map Prod.fst <$> guardRun I A F = wireEvalA I A cm ρ) :
    Option.map Prod.fst <$> simulateQ impl F = some <$> simulateQ impl (wireEval cm ρ) := by
  have := congrArg (simulateQ impl) h
  rwa [simulateQ_map, simulateQ_guardRun impl A hA, simulateQ_wireEvalA impl A hA] at this

end Computational.Proofs.WordRAM.Compile.Guard
