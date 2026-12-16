/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.QueryCapTransfer  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim  -- proof-setup: allow-public-import

/-!
# Cap transfer modulo pure primitive elimination (`QueryCapTransferPrim`, L5)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.QueryCapTransferPrim

open OracleSpec OracleComp
open _root_.MainSecurity (capDec capImpl capQ)
open _root_.SignalPqxdh (Primitives PrimQuery PrimBaseSpec)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim
  (primElimL primVal absorb_primElimL)
open Computational.Proofs.ReductionDsl.StepSimUnder (simulateQ_simulateQ_of_absorb)
open Computational.Proofs.WordRAM.Form1.QueryCapTransfer (run_simulateQ_stateT_query_bind)

variable {ιX : Type} {X : OracleSpec.{0, 0} ιX} {k : ℕ}

/-- A query class that holds only on primitive queries. -/
@[expose] def PrimOnly (c : (ℕ ⊕ PrimQuery) ⊕ ιX → Bool) : Prop :=
  ∀ i, c i = true → ∃ q, i = Sum.inl (Sum.inr q)

/-- A query class that fails on every primitive query. -/
@[expose] def PrimFree (c : (ℕ ⊕ PrimQuery) ⊕ ιX → Bool) : Prop :=
  ∀ q, c (Sum.inl (Sum.inr q)) = false

private theorem elim_query_bind_prim (P : Primitives) {α : Type} (q : PrimQuery)
    (mx : (PrimBaseSpec + X).Range (Sum.inl (Sum.inr q)) → OracleComp (PrimBaseSpec + X) α) :
    simulateQ (primElimL X P) (liftM ((PrimBaseSpec + X).query (Sum.inl (Sum.inr q))) >>= mx) =
      simulateQ (primElimL X P) (mx (primVal P q)) := by
  rw [simulateQ_bind, simulateQ_spec_query]; exact pure_bind _ _

private theorem elim_query_bind_nonprim (P : Primitives) {α : Type} (i : (ℕ ⊕ PrimQuery) ⊕ ιX)
    (hi : ∀ q, i ≠ Sum.inl (Sum.inr q))
    (mx : (PrimBaseSpec + X).Range i → OracleComp (PrimBaseSpec + X) α) :
    simulateQ (primElimL X P) (liftM ((PrimBaseSpec + X).query i) >>= mx) =
      liftM ((PrimBaseSpec + X).query i) >>= fun u => simulateQ (primElimL X P) (mx u) := by
  rw [simulateQ_bind, simulateQ_spec_query]
  rcases i with (_ | q) | _
  · rfl
  · exact absurd rfl (hi q)
  · rfl

private theorem primElim_capQ_eq (P : Primitives) (ps : Fin k → (ℕ ⊕ PrimQuery) ⊕ ιX → Bool)
    (b : Fin k → ℕ) (d : (i : (ℕ ⊕ PrimQuery) ⊕ ιX) → (PrimBaseSpec + X).Range i)
    (hsplit : ∀ j, PrimOnly (ps j) ∨ PrimFree (ps j)) {α : Type}
    (Y : OracleComp (PrimBaseSpec + X) α)
    (hP : ∀ j, PrimOnly (ps j) → IsQueryBoundP Y (fun i => ps j i = true) (b j))
    (hE : ∀ j, PrimFree (ps j) →
      IsQueryBoundP (simulateQ (primElimL X P) Y) (fun i => ps j i = true) (b j)) :
    simulateQ (primElimL X P) (capQ ps b d Y) = simulateQ (primElimL X P) Y := by
  unfold capQ; rw [StateT.run'_eq]
  induction Y using OracleComp.inductionOn generalizing b with
  | pure _ => simp
  | query_bind i mx ih =>
    have hnb : ¬ ∃ j, ps j i = true ∧ b j = 0 := by
      rintro ⟨j, hj, h0⟩
      rcases hsplit j with hpo | hpf
      · rcases ((isQueryBoundP_query_bind_iff _ i mx (b j)).1 (hP j hpo)).1 with hn | hp
        · exact hn hj
        · omega
      · have hi : ∀ q, i ≠ Sum.inl (Sum.inr q) := fun q hq => by
          subst hq; rw [hpf q] at hj; exact Bool.false_ne_true hj
        have h := hE j hpf; rw [elim_query_bind_nonprim P i hi] at h
        rcases ((isQueryBoundP_query_bind_iff _ i _ (b j)).1 h).1 with hn | hp
        · exact hn hj
        · omega
    rw [run_simulateQ_stateT_query_bind]
    change simulateQ _ (Prod.fst <$> ((if ∃ j, ps j i = true ∧ b j = 0 then pure (d i, b)
      else (fun u => (u, capDec ps i b)) <$>
        (liftM ((PrimBaseSpec + X).query i) : OracleComp _ _)) >>= _)) = _
    simp only [hnb, ↓reduceIte]; rw [bind_map_left, map_bind]
    have hcont : ∀ u j, PrimOnly (ps j) →
        IsQueryBoundP (mx u) (fun i => ps j i = true) (capDec ps i b j) := fun u j hpo => by
      simpa only [capDec] using ((isQueryBoundP_query_bind_iff _ i mx (b j)).1 (hP j hpo)).2 u
    by_cases hprim : ∃ q, i = Sum.inl (Sum.inr q)
    · obtain ⟨q, rfl⟩ := hprim
      rw [elim_query_bind_prim P q, elim_query_bind_prim P q]
      refine ih _ _ (hcont _) fun j hpf => ?_
      have h := hE j hpf; rw [elim_query_bind_prim P q] at h
      simpa only [capDec, hpf q, Bool.false_eq_true, ↓reduceIte] using h
    · have hi : ∀ q, i ≠ Sum.inl (Sum.inr q) := fun q hq => hprim ⟨q, hq⟩
      rw [elim_query_bind_nonprim P i hi, elim_query_bind_nonprim P i hi]
      refine bind_congr fun u => ih u _ (hcont u) fun j hpf => ?_
      have h := hE j hpf; rw [elim_query_bind_nonprim P i hi] at h
      simpa only [capDec] using ((isQueryBoundP_query_bind_iff _ i _ (b j)).1 h).2 u

/-- **Cap transfer modulo primitive elimination.** -/
theorem simulateQ_capQ_eq_of_primElim (P : Primitives) {m : Type → Type*} [Monad m]
    [LawfulMonad m] (impl : QueryImpl (PrimBaseSpec + X) m)
    (himpl : ∀ q : PrimQuery, impl (Sum.inl (Sum.inr q)) = pure (primVal P q))
    (ps : Fin k → (ℕ ⊕ PrimQuery) ⊕ ιX → Bool)
    (b : Fin k → ℕ) (d : (i : (ℕ ⊕ PrimQuery) ⊕ ιX) → (PrimBaseSpec + X).Range i)
    (hsplit : ∀ j, PrimOnly (ps j) ∨ PrimFree (ps j)) {α : Type}
    (Y : OracleComp (PrimBaseSpec + X) α)
    (hP : ∀ j, PrimOnly (ps j) → IsQueryBoundP Y (fun i => ps j i = true) (b j))
    (hE : ∀ j, PrimFree (ps j) →
      IsQueryBoundP (simulateQ (primElimL X P) Y) (fun i => ps j i = true) (b j)) :
    simulateQ impl (capQ ps b d Y) = simulateQ impl Y := by
  rw [← simulateQ_simulateQ_of_absorb (primElimL X P) impl (absorb_primElimL impl himpl),
    primElim_capQ_eq P ps b d hsplit Y hP hE,
    simulateQ_simulateQ_of_absorb (primElimL X P) impl (absorb_primElimL impl himpl)]

end Computational.Proofs.WordRAM.Form1.QueryCapTransferPrim
