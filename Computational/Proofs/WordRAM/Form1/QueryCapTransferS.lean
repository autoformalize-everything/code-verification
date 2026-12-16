/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.QueryCapTransfer  -- proof-setup: allow-public-import
import VCVio.OracleComp.SimSemantics.StateT.StateProjection

/-!
# Query-budget caps under a stateful target implementation (`QueryCapTransferS`, L5)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.QueryCapTransferS

open OracleSpec OracleComp
open _root_.MainSecurity (capDec capImpl capQ)
open Computational.Proofs.WordRAM.Form1.QueryCapTransfer (run_simulateQ_stateT_query_bind
  capQ_eq_self)

section Cap

variable {ι : Type} {T : OracleSpec ι} {k : ℕ} {ι' : Type} {spec' : OracleSpec ι'} {σ : Type}

/-- Budget cap fused with a stateful target implementation; state `(budget, σ)`. -/
@[expose] def capChalS (ps : Fin k → ι → Bool) (d : (i : ι) → T i)
    (implS : QueryImpl T (StateT σ (OracleComp spec'))) :
    QueryImpl T (StateT ((Fin k → ℕ) × σ) (OracleComp spec')) :=
  fun i bs =>
    if ∃ j, ps j i = true ∧ bs.1 j = 0 then pure (d i, bs)
    else (fun p => (p.1, (capDec ps i bs.1, p.2))) <$> (implS i).run bs.2

/-- **Simulating a capped computation statefully is simulating the fused challenger.** -/
theorem simulateQ_capQ_run (ps : Fin k → ι → Bool) (b : Fin k → ℕ) (d : (i : ι) → T i)
    (implS : QueryImpl T (StateT σ (OracleComp spec'))) {α : Type} (X : OracleComp T α) (s : σ) :
    (simulateQ implS (capQ ps b d X)).run s =
      (fun p => (p.1, p.2.2)) <$> (simulateQ (capChalS ps d implS) X).run (b, s) := by
  unfold capQ; rw [StateT.run'_eq, simulateQ_map, StateT.run_map]
  suffices H : ∀ b s, (simulateQ implS ((simulateQ (capImpl ps d) X).run b)).run s =
      (fun p => ((p.1, p.2.1), p.2.2)) <$> (simulateQ (capChalS ps d implS) X).run (b, s) by
    rw [H, Functor.map_map]
  induction X using OracleComp.inductionOn with
  | pure _ => intro _ _; simp
  | query_bind i mx ih =>
    intro b s; rw [run_simulateQ_stateT_query_bind, run_simulateQ_stateT_query_bind]
    change (simulateQ implS ((if ∃ j, ps j i = true ∧ b j = 0 then pure (d i, b)
      else (fun u => (u, capDec ps i b)) <$> (liftM (T.query i) : OracleComp T (T i))) >>= _)).run s =
      (fun p : α × (Fin k → ℕ) × σ => ((p.1, p.2.1), p.2.2)) <$>
        ((if ∃ j, ps j i = true ∧ (b, s).1 j = 0 then pure (d i, (b, s))
        else (fun p : T i × σ => (p.1, (capDec ps i (b, s).1, p.2))) <$> (implS i).run (b, s).2) >>= _)
    split_ifs
    · simp only [pure_bind]; exact ih (d i) b s
    · rw [bind_map_left, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, bind_map_left, map_bind]
      exact bind_congr fun p => ih p.1 (capDec ps i b) p.2

/-- **Stateful cap transfer.** -/
theorem simulateQ_capQ_run_eq_of_stateful (ps : Fin k → ι → Bool) (b : Fin k → ℕ)
    (d : (i : ι) → T i) (implS : QueryImpl T (StateT σ (OracleComp spec'))) {α : Type}
    (X Y : OracleComp T α) (s : σ)
    (hXY : (simulateQ (capChalS ps d implS) X).run (b, s) =
      (simulateQ (capChalS ps d implS) Y).run (b, s))
    (hY : ∀ j, IsQueryBoundP Y (fun i => ps j i = true) (b j)) :
    (simulateQ implS (capQ ps b d X)).run s = (simulateQ implS Y).run s := by
  rw [simulateQ_capQ_run, hXY, ← simulateQ_capQ_run, capQ_eq_self ps b d Y hY]

private theorem capChalS_step_inv (ps : Fin k → ι → Bool) (d : (i : ι) → T i)
    (implS : QueryImpl T (StateT σ (OracleComp spec'))) (InvS : σ → Prop)
    (hinv : ∀ i s, InvS s → ∀ p ∈ support ((implS i).run s), InvS p.2)
    (i : ι) (bs : (Fin k → ℕ) × σ) (hs : InvS bs.2) :
    ∀ p ∈ support ((capChalS ps d implS i).run bs), InvS p.2.2 := by
  intro p hp
  change p ∈ support (if ∃ j, ps j i = true ∧ bs.1 j = 0 then pure (d i, bs)
    else (fun p => (p.1, (capDec ps i bs.1, p.2))) <$> (implS i).run bs.2) at hp
  split_ifs at hp
  · simp only [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact hs
  · rw [support_map] at hp; obtain ⟨q, hq, rfl⟩ := hp; exact hinv i bs.2 hs q hq

end Cap

section Wire

open _root_.ReductionDsl (Sig Ops Iface)
open Computational.Proofs.WordRAM.Compile.Interface (wireSpec wireBridge AnsPred)
open Computational.Proofs.WordRAM.Compile.GuardInv (AnswersInSInv)

theorem answersInSInv_capChalS {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {k : ℕ}
    {ι' : Type} {spec' : OracleSpec ι'} {σ : Type} (ps : Fin k → ι → Bool) (d : (i : ι) → T i)
    (implS : QueryImpl T (StateT σ (OracleComp spec'))) (A : AnsPred I) (InvS : σ → Prop)
    (hinv : ∀ i s, InvS s → ∀ p ∈ support ((implS i).run s), InvS p.2)
    (hd : ∀ g x, A g x (I.dec g x (d (I.enc g x))))
    (himpl : ∀ g x s, InvS s → ∀ p ∈ support ((implS (I.enc g x)).run s),
      A g x (I.dec g x p.1)) :
    AnswersInSInv (capChalS ps d implS ∘ₛ wireBridge I) A (fun bs => InvS bs.2) := by
  refine ⟨fun u bs hs p hp => simulateQ_run_preserves_inv_of_query (capChalS ps d implS)
      (fun bs => InvS bs.2) (capChalS_step_inv ps d implS InvS hinv) (I.fwdU u) bs hs p hp,
    fun g x bs hs p hp => ?_⟩
  change p ∈ support ((simulateQ (capChalS ps d implS)
    (I.dec g x <$> (liftM (T.query (I.enc g x)) : OracleComp T _))).run bs) at hp
  rw [simulateQ_map, simulateQ_spec_query, StateT.run_map, support_map] at hp
  obtain ⟨⟨u, bs'⟩, hu, rfl⟩ := hp
  refine ⟨?_, capChalS_step_inv ps d implS InvS hinv _ bs hs _ hu⟩
  change (u, bs') ∈ support (if ∃ j, ps j (I.enc g x) = true ∧ bs.1 j = 0 then
    pure (d (I.enc g x), bs) else (fun p => (p.1, (capDec ps (I.enc g x) bs.1, p.2))) <$>
      (implS (I.enc g x)).run bs.2) at hu
  split_ifs at hu
  · simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hu
    obtain ⟨rfl, -⟩ := hu; exact hd g x
  · rw [support_map] at hu; obtain ⟨q, hq, hqe⟩ := hu
    simp only [Prod.mk.injEq] at hqe; obtain ⟨rfl, -⟩ := hqe; exact himpl g x bs.2 hs q hq

end Wire

end Computational.Proofs.WordRAM.Form1.QueryCapTransferS
