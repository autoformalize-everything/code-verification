/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VCVio.OracleComp.EvalDist.AnswerMeasure
public import VCVio.OracleComp.ProbComp.Basic
public import VCVio.OracleComp.SimSemantics.SimulateQ
public import VCVio.OracleComp.SimSemantics.StateT.Basic
import VCVio.EvalDist.ProbabilityNotation

/-!
# `ProbComp` and `StateT` Evaluation Lemmas

**Checked by Lean.**

Provides finite-support bind expansion (`bind_apply_fin`) and single-step `simulateQ` unfolding
(`run_simulateQ_query_bind`) for stateful `ProbComp` oracle implementations.
-/

set_option autoImplicit false

public section

open OracleComp OracleSpec MeasureTheory ENNReal

namespace CryptoGames.CellForgery

theorem bind_apply_fin {α β : Type} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [DiscreteMeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass β] (mx : ProbComp α) (f : α → ProbComp β) (x : β) :
    𝒟[mx >>= f] {x} = ∑ a, 𝒟[f a] {x} * 𝒟[mx] {a} := by
  rw [evalDist_bind_of_discrete, Measure.bind_apply (MeasurableSet.singleton x)
    Measurable.of_discrete.aemeasurable, lintegral_fintype]

theorem run_simulateQ_query_bind {ι : Type} {spec : OracleSpec ι} {σ α : Type}
    (impl : QueryImpl spec (StateT σ ProbComp)) (t : spec.Domain)
    (oa : spec.Range t → OracleComp spec α) (s : σ) :
    (simulateQ impl ((liftM (OracleSpec.query (spec := spec) t) : OracleComp spec _) >>= oa)).run s =
      ((impl t).run s >>= fun z => (simulateQ impl (oa z.1)).run z.2) := by
  simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
    id_map, StateT.run_bind]

end CryptoGames.CellForgery
