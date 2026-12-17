/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CompileSim  -- proof-setup: allow-public-import

/-!
# Query-budget caps and their transfer (`QueryCapTransfer`, L5)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.QueryCapTransfer

open OracleSpec OracleComp
open _root_.MainSecurity (capDec capImpl capQ)

section Cap

variable {ι : Type} {T : OracleSpec ι} {k : ℕ}

/-- One-step unfolding of a `StateT` simulation at a query. -/
theorem run_simulateQ_stateT_query_bind {ι' : Type} {spec' : OracleSpec ι'} {σ : Type}
    (impl : QueryImpl T (StateT σ (OracleComp spec'))) {α : Type} (i : ι)
    (mx : T i → OracleComp T α) (s : σ) :
    (simulateQ impl (liftM (T.query i) >>= mx)).run s =
      (impl i).run s >>= fun p => (simulateQ impl (mx p.1)).run p.2 := by
  simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
    StateT.run_bind]; rfl

/-- **Every capped computation meets every class cap.** -/
theorem isQueryBoundP_capQ (ps : Fin k → ι → Bool) (b : Fin k → ℕ) (d : (i : ι) → T i)
    {α : Type} (X : OracleComp T α) (j : Fin k) :
    IsQueryBoundP (capQ ps b d X) (fun i => ps j i = true) (b j) := by
  unfold capQ; rw [StateT.run'_eq, isQueryBoundP_map_iff]
  induction X using OracleComp.inductionOn generalizing b with
  | pure _ => simp
  | query_bind i mx ih =>
    rw [run_simulateQ_stateT_query_bind]
    change IsQueryBoundP ((if ∃ j, ps j i = true ∧ b j = 0 then pure (d i, b)
      else (fun u => (u, capDec ps i b)) <$> (liftM (T.query i) : OracleComp T (T i))) >>= _) _ _
    split_ifs with hblk
    · rw [pure_bind]; exact ih (d i) b
    · rw [bind_map_left, isQueryBoundP_query_bind_iff]
      refine ⟨by by_cases h : ps j i = true
                 · exact Or.inr (Nat.pos_of_ne_zero fun h0 => hblk ⟨j, h, h0⟩)
                 · exact Or.inl h,
              fun u => by simpa only [capDec] using ih u (capDec ps i b)⟩

/-- **A computation already within the caps is unchanged by capping.** -/
theorem capQ_eq_self (ps : Fin k → ι → Bool) (b : Fin k → ℕ) (d : (i : ι) → T i) {α : Type}
    (Y : OracleComp T α) (h : ∀ j, IsQueryBoundP Y (fun i => ps j i = true) (b j)) :
    capQ ps b d Y = Y := by
  unfold capQ; rw [StateT.run'_eq]
  induction Y using OracleComp.inductionOn generalizing b with
  | pure _ => simp
  | query_bind i mx ih =>
    rw [run_simulateQ_stateT_query_bind]
    change Prod.fst <$> ((if ∃ j, ps j i = true ∧ b j = 0 then pure (d i, b)
      else (fun u => (u, capDec ps i b)) <$> (liftM (T.query i) : OracleComp T (T i))) >>= _) = _
    split_ifs with hblk
    · obtain ⟨j, hj, h0⟩ := hblk
      rcases ((isQueryBoundP_query_bind_iff _ i mx (b j)).1 (h j)).1 with hn | hp
      · exact (hn hj).elim
      · omega
    · rw [bind_map_left, map_bind]
      refine bind_congr fun u => ih u (capDec ps i b) fun j => ?_
      simpa only [capDec] using ((isQueryBoundP_query_bind_iff _ i mx (b j)).1 (h j)).2 u

/-- Budget cap fused with a target implementation `impl`. -/
@[expose] def capChal {ι' : Type} {spec' : OracleSpec ι'} (ps : Fin k → ι → Bool)
    (d : (i : ι) → T i) (impl : QueryImpl T (OracleComp spec')) :
    QueryImpl T (StateT (Fin k → ℕ) (OracleComp spec')) :=
  fun i b =>
    if ∃ j, ps j i = true ∧ b j = 0 then pure (d i, b)
    else (fun u => (u, capDec ps i b)) <$> impl i

/-- **Simulating a capped computation is simulating the fused stateful challenger.** -/
theorem simulateQ_capQ {ι' : Type} {spec' : OracleSpec ι'} (ps : Fin k → ι → Bool)
    (b : Fin k → ℕ) (d : (i : ι) → T i) (impl : QueryImpl T (OracleComp spec')) {α : Type}
    (X : OracleComp T α) :
    simulateQ impl (capQ ps b d X) = (simulateQ (capChal ps d impl) X).run' b := by
  unfold capQ; rw [StateT.run'_eq, StateT.run'_eq, simulateQ_map]
  suffices H : ∀ b, simulateQ impl ((simulateQ (capImpl ps d) X).run b) =
      (simulateQ (capChal ps d impl) X).run b by rw [H]
  induction X using OracleComp.inductionOn with
  | pure _ => intro _; simp
  | query_bind i mx ih =>
    intro b; rw [run_simulateQ_stateT_query_bind, run_simulateQ_stateT_query_bind]
    change simulateQ impl ((if ∃ j, ps j i = true ∧ b j = 0 then pure (d i, b)
      else (fun u => (u, capDec ps i b)) <$> (liftM (T.query i) : OracleComp T (T i))) >>= _) =
      (if ∃ j, ps j i = true ∧ b j = 0 then pure (d i, b)
      else (fun u => (u, capDec ps i b)) <$> impl i) >>= _
    split_ifs
    · simp only [pure_bind]; exact ih (d i) b
    · rw [simulateQ_bind, simulateQ_map, simulateQ_spec_query, bind_map_left, bind_map_left]
      exact bind_congr fun u => ih u (capDec ps i b)

/-- **Cap transfer.** -/
theorem simulateQ_capQ_eq_of_stateful {ι' : Type} {spec' : OracleSpec ι'}
    (ps : Fin k → ι → Bool) (b : Fin k → ℕ) (d : (i : ι) → T i)
    (impl : QueryImpl T (OracleComp spec')) {α : Type} (X Y : OracleComp T α)
    (hXY : (simulateQ (capChal ps d impl) X).run b = (simulateQ (capChal ps d impl) Y).run b)
    (hY : ∀ j, IsQueryBoundP Y (fun i => ps j i = true) (b j)) :
    simulateQ impl (capQ ps b d X) = simulateQ impl Y := by
  rw [simulateQ_capQ, StateT.run'_eq, hXY, ← StateT.run'_eq, ← simulateQ_capQ,
    capQ_eq_self ps b d Y hY]

/-- Capping preserves any further class bound (it only removes queries). -/
theorem IsQueryBoundP.capQ (ps : Fin k → ι → Bool) (b : Fin k → ℕ) (d : (i : ι) → T i)
    {α : Type} {X : OracleComp T α} {p : ι → Prop} [DecidablePred p] {n : ℕ}
    (h : IsQueryBoundP X p n) : IsQueryBoundP (capQ ps b d X) p n := by
  unfold _root_.MainSecurity.capQ; rw [StateT.run'_eq, isQueryBoundP_map_iff]
  induction X using OracleComp.inductionOn generalizing b n with
  | pure _ => simp
  | query_bind i mx ih =>
    rw [run_simulateQ_stateT_query_bind]
    change IsQueryBoundP ((if ∃ j, ps j i = true ∧ b j = 0 then pure (d i, b)
      else (fun u => (u, capDec ps i b)) <$> (liftM (T.query i) : OracleComp T (T i))) >>= _) _ _
    rw [isQueryBoundP_query_bind_iff] at h
    split_ifs
    · rw [pure_bind]; exact (ih (d i) b (h.2 (d i))).mono (by split_ifs <;> omega)
    · rw [bind_map_left, isQueryBoundP_query_bind_iff]
      exact ⟨h.1, fun u => ih u (capDec ps i b) (h.2 u)⟩

end Cap

section Wire

open _root_.ReductionDsl (Sig Ops Iface)
open Computational.Proofs.WordRAM.Compile.Interface (wireSpec wireBridge AnsPred)
open Computational.Proofs.WordRAM.Compile.GuardInv (AnswersInSInv)

theorem answersInSInv_capChal {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {k : ℕ}
    {ι' : Type} {spec' : OracleSpec ι'} (ps : Fin k → ι → Bool)
    (d : (i : ι) → T i) (impl : QueryImpl T (OracleComp spec')) (A : AnsPred I)
    (hd : ∀ g x, A g x (I.dec g x (d (I.enc g x))))
    (himpl : ∀ g x u, u ∈ support (impl (I.enc g x)) → A g x (I.dec g x u)) :
    AnswersInSInv (capChal ps d impl ∘ₛ wireBridge I) A (fun _ => True) := by
  refine ⟨fun _ _ _ _ _ => trivial, fun g x s _ p hp => ⟨?_, trivial⟩⟩
  change p ∈ support ((simulateQ (capChal ps d impl)
    (I.dec g x <$> (liftM (T.query (I.enc g x)) : OracleComp T _))).run s) at hp
  rw [simulateQ_map, simulateQ_spec_query, StateT.run_map, support_map] at hp
  obtain ⟨⟨u, s'⟩, hu, rfl⟩ := hp
  change (u, s') ∈ support (if ∃ j, ps j (I.enc g x) = true ∧ s j = 0 then
    pure (d (I.enc g x), s) else (fun u => (u, capDec ps (I.enc g x) s)) <$> impl (I.enc g x)) at hu
  split_ifs at hu
  · simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hu
    obtain ⟨rfl, -⟩ := hu; exact hd g x
  · rw [support_map] at hu; obtain ⟨u', hu', huu⟩ := hu
    simp only [Prod.mk.injEq] at huu; obtain ⟨rfl, -⟩ := huu; exact himpl g x u' hu'

end Wire

section OneStage

open _root_.MainSecurity (BitCodec RAMMacros TransducerWireSpec RAMSnapshot)
open _root_.ReductionDsl (Sig Ty Ops Iface GameCodec CostedReduction)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs wireSpec wireBridge AnsPred)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompileRed (RedCode)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB RedHolesRB AllGameQueries
  compileRedB_eval_eqR_stateful)

theorem compileRedB_capQ_game_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut out : Ty S} {k : ℕ}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {B w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {Q_in : G.Domain → Prop}
    {E : ExtCode O} {EC : ExtCodeC O I}
    (R : CostedReduction O I G Cd rIn aIn aOut out) (rc : RedCode)
    (ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote aOut.denote out.denote)
    (InvN : Nat → RAMSnapshot numRegs → R.σ.denote → Prop) (Reach : Nat → R.σ.denote → Prop)
    (x : rIn.denote) (qFuel : Nat)
    (h : RedHolesRB B w M enc A Q_in E EC R rc ws InvN Reach x qFuel)
    (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    (hbr : ws.bridge.toQueryImpl = wireBridge I)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (hQ : ∀ a, IsQueryBoundP (Adv a) (fun q => q.isRight = true) qFuel)
    (hG : ∀ a, AllGameQueries Q_in (Adv a))
    {ι' : Type} {spec' : OracleSpec ι'} (impl : QueryImpl T (OracleComp spec'))
    (ps : Fin k → ι → Bool) (b : Fin k → ℕ) (d : (i : ι) → T i)
    (hd : ∀ g x, A g x (I.dec g x (d (I.enc g x))))
    (himpl : ∀ g x u, u ∈ support (impl (I.enc g x)) → A g x (I.dec g x u))
    (hY : ∀ j, IsQueryBoundP (R.eval Adv x) (fun i => ps j i = true) (b j)) :
    simulateQ impl (capQ ps b d ((compileRedB B w E EC R rc).eval w M ws Adv x qFuel)) =
      simulateQ impl (R.eval Adv x) :=
  simulateQ_capQ_eq_of_stateful ps b d impl _ _
    (compileRedB_eval_eqR_stateful R rc ws InvN Reach x qFuel h hB hw hbr Adv hQ hG
      (capChal ps d impl) (fun _ => True) (answersInSInv_capChal ps d impl A hd himpl) b trivial)
    hY

end OneStage

end Computational.Proofs.WordRAM.Form1.QueryCapTransfer
