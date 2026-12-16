/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.LiftCompile  -- proof-setup: allow-public-import lift-and-compile holes and `capQ` appear in exported signatures

/-!
# Query-bound transfer through a query-free prefix (`LiftCapTransfer2`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.LiftCapTransfer2

open OracleComp OracleSpec

variable {ι : Type} {T : OracleSpec ι}

/-- A `q`-query-free prefix: per-output bounds give the bind bound. -/
theorem isQueryBoundP_bind_of_zero {α β : Type} {q : ι → Prop} [DecidablePred q] {n : ℕ}
    {X : OracleComp T α} {g : α → OracleComp T β} (hX : IsQueryBoundP X q 0)
    (hg : ∀ o ∈ support X, IsQueryBoundP (g o) q n) : IsQueryBoundP (X >>= g) q n := by
  induction X using OracleComp.inductionOn with
  | pure x => simpa using hg x (by simp)
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at hX; rw [bind_assoc, isQueryBoundP_query_bind_iff]
    have hq : ¬ q t := hX.1.resolve_right (Nat.lt_irrefl 0)
    refine ⟨Or.inl hq, fun u => ?_⟩; simp only [hq, ↓reduceIte] at hX ⊢
    exact ih u (hX.2 u) fun o ho =>
      hg o ((mem_support_bind_iff _ _ _).mpr ⟨u, mem_support_query t u, ho⟩)

/-- A `q`-query-free prefix: the bind bound gives per-output bounds. -/
theorem isQueryBoundP_of_bind_of_zero {α β : Type} {q : ι → Prop} [DecidablePred q] {n : ℕ}
    {X : OracleComp T α} {g : α → OracleComp T β} (hX : IsQueryBoundP X q 0)
    (h : IsQueryBoundP (X >>= g) q n) : ∀ o ∈ support X, IsQueryBoundP (g o) q n := by
  induction X using OracleComp.inductionOn with
  | pure x => intro o ho; simp only [support_pure, Set.mem_singleton_iff] at ho; subst ho; simpa using h
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at hX; rw [bind_assoc, isQueryBoundP_query_bind_iff] at h
    have hq : ¬ q t := hX.1.resolve_right (Nat.lt_irrefl 0)
    simp only [hq, ↓reduceIte] at hX h; intro o ho
    obtain ⟨u, -, hu⟩ := (mem_support_bind_iff _ _ _).mp ho
    exact ih u (hX.2 u) (h.2 u) o hu

end Computational.Proofs.WordRAM.Form1.LiftCapTransfer2
