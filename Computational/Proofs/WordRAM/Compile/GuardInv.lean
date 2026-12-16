/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Guard  -- proof-setup: allow-public-import

/-! # Answer-guard invisibility on an invariant (`GuardInv`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.GuardInv

open _root_.ReductionDsl (Sig Iface)
open Interface (wireSpec AnsPred ansGuard)
open OracleComp OracleSpec

variable {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  {ι' : Type} {spec' : OracleSpec ι'} {σ : Type}
  (impl : QueryImpl (unifSpec + wireSpec I) (StateT σ (OracleComp spec'))) (A : AnsPred I)
  (Inv : σ → Prop)

@[expose] def AnswersInSInv : Prop :=
  (∀ (u : unifSpec.Domain) (s : σ), Inv s → ∀ p ∈ support ((impl (.inl u)).run s), Inv p.2) ∧
  (∀ (g : I.Tag) (x : (I.dom g).denote) (s : σ), Inv s →
    ∀ p ∈ support ((impl (.inr ⟨g, x⟩)).run s), A g x p.1 ∧ Inv p.2)

theorem simulateQ_ansGuard_run_inv (hA : AnswersInSInv impl A Inv) {α : Type}
    (oa : OracleComp (unifSpec + wireSpec I) α) (s : σ) (hs : Inv s) :
    (simulateQ impl (simulateQ (ansGuard I A) oa).run).run s =
      (fun p => (some p.1, p.2)) <$> (simulateQ impl oa).run s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => simp
  | query_bind t mx ih =>
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query]
    rcases t with u | ⟨g, x⟩
    · simp [ansGuard, OptionT.run_bind, Option.elimM, OptionT.run_lift]
      refine bind_congr_of_forall_mem_support _ fun p hp => by simp [ih _ _ (hA.1 u s hs p hp)]
    · simp [ansGuard, OptionT.run_bind, Option.elimM, OptionT.run_lift]
      refine bind_congr_of_forall_mem_support _ fun p hp => by
        have h := hA.2 g x s hs p hp; simp [h.1, ih _ _ h.2]

end Computational.Proofs.WordRAM.Compile.GuardInv
