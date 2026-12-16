/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Native.PqPhaseCodecAt  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCoreKReach  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuthLeafOK  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.KindHandle  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.KindFuelSim  -- proof-setup: allow-public-import
import ProofLib.Solvers

/-!
# Shared 2-Kind `Auth` Query-Bound & Handle-Loop Coupling (`PqCanonAuthChalLeaf`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).
Provides:
- `IsQueryBoundP` monotonicity/min/disjunction helpers (`isQueryBoundP_mono_pred`,
  `isQueryBoundP_min_of`, `isQueryBoundP_or_add`);
- 2-kind classifiers (`isGameKind0B`, `isGameKindNonzeroB`) and `authAdv_kind_bounds`;
- 2-kind `(n, c0, c1)` handle-loop coupling (`runRAMHandleLoop_coup2Kind`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthChalLeaf

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec GameWireCodec RAMMacros RAMProgram RAMSnapshot WireCodec
  runRAMHandleLoop)
open _root_.SignalPqxdh (AuthAdversary BoundedAdv QueryBudget Setup isAuthOnlineQuery isAuthRoQuery
  isAuthRoRootQuery)
open _root_.SignalPqxdh.Security (authKindCounts)
open _root_.SignalPqxdh.Security.RAM (authGame)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries)
open Computational.Proofs.WordRAM.Compile.Simulation (Coup runRAMHandleLoop_inl
  runRAMHandleLoop_inr runRAMHandleLoop_pure)

section TwoKindSim

theorem isQueryBoundP_mono_pred {ι α : Type} {spec : OracleSpec ι} {P Q : ι → Prop}
    [DecidablePred P] [DecidablePred Q] (hPQ : ∀ q, P q → Q q) :
    ∀ (oa : OracleComp spec α) {n : Nat}, IsQueryBoundP oa Q n → IsQueryBoundP oa P n := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure _ => intros; trivial
  | query_bind q mx ih =>
    intro n hQ
    rw [isQueryBoundP_query_bind_iff] at hQ ⊢
    by_cases hP : P q
    · have hQq := hPQ q hP
      simp only [hQq, ↓reduceIte, not_true_eq_false, false_or] at hQ
      simp only [hP, ↓reduceIte, not_true_eq_false, false_or]
      exact ⟨hQ.1, fun u => ih u (hQ.2 u)⟩
    · simp only [hP, ↓reduceIte, not_false_eq_true, true_or, true_and]
      by_cases hQq : Q q
      · simp only [hQq, ↓reduceIte, not_true_eq_false, false_or] at hQ
        exact fun u => (ih u (hQ.2 u)).mono (by bound_solve)
      · simp only [hQq, ↓reduceIte, not_false_eq_true, true_or, true_and] at hQ
        exact fun u => ih u (hQ u)

theorem isQueryBoundP_min_of {ι α : Type} {spec : OracleSpec ι} {R P Q : ι → Prop}
    [DecidablePred R] [DecidablePred P] [DecidablePred Q]
    (hRP : ∀ q, R q → P q) (hRQ : ∀ q, R q → Q q)
    (oa : OracleComp spec α) {m n : Nat}
    (hm : IsQueryBoundP oa P m) (hn : IsQueryBoundP oa Q n) :
    IsQueryBoundP oa R (min m n) := by
  by_cases hle : m ≤ n
  · rw [Nat.min_eq_left hle]; exact isQueryBoundP_mono_pred hRP oa hm
  · rw [Nat.min_eq_right (by bound_solve)]; exact isQueryBoundP_mono_pred hRQ oa hn

theorem isQueryBoundP_or_add {ι α : Type} {spec : OracleSpec ι} {R P Q : ι → Prop}
    [DecidablePred R] [DecidablePred P] [DecidablePred Q]
    (hR : ∀ q, R q → P q ∨ Q q) :
    ∀ (oa : OracleComp spec α) {m n : Nat},
      IsQueryBoundP oa P m → IsQueryBoundP oa Q n → IsQueryBoundP oa R (m + n) := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure _ => intros; trivial
  | query_bind q mx ih =>
    intro m n hm hn
    rw [isQueryBoundP_query_bind_iff] at hm hn ⊢
    by_cases hRq : R q
    · simp only [hRq, ↓reduceIte, not_true_eq_false, false_or]
      rcases hR q hRq with hPq | hQq
      · simp only [hPq, ↓reduceIte, not_true_eq_false, false_or] at hm
        have hm0 : 0 < m := hm.1
        refine ⟨by bound_solve, fun u => ?_⟩
        by_cases hQq : Q q
        · simp only [hQq, ↓reduceIte, not_true_eq_false, false_or] at hn
          exact (ih u (hm.2 u) (hn.2 u)).mono (by bound_solve)
        · simp only [hQq, ↓reduceIte, not_false_eq_true, true_or, true_and] at hn
          have hsub : m - 1 + n = m + n - 1 := by omega
          rw [← hsub]; exact ih u (hm.2 u) (hn u)
      · simp only [hQq, ↓reduceIte, not_true_eq_false, false_or] at hn
        have hn0 : 0 < n := hn.1
        refine ⟨by bound_solve, fun u => ?_⟩
        by_cases hPq : P q
        · simp only [hPq, ↓reduceIte, not_true_eq_false, false_or] at hm
          exact (ih u (hm.2 u) (hn.2 u)).mono (by bound_solve)
        · simp only [hPq, ↓reduceIte, not_false_eq_true, true_or, true_and] at hm
          have hsub : m + (n - 1) = m + n - 1 := by omega
          rw [← hsub]; exact ih u (hm u) (hn.2 u)
    · simp only [hRq, ↓reduceIte, not_false_eq_true, true_or, true_and]
      intro u
      have hm' : IsQueryBoundP (mx u) P m := by
        by_cases hPq : P q
        · simp only [hPq, ↓reduceIte, not_true_eq_false, false_or] at hm
          exact (hm.2 u).mono (by bound_solve)
        · simp only [hPq, ↓reduceIte, not_false_eq_true, true_or, true_and] at hm
          exact hm u
      have hn' : IsQueryBoundP (mx u) Q n := by
        by_cases hQq : Q q
        · simp only [hQq, ↓reduceIte, not_true_eq_false, false_or] at hn
          exact (hn.2 u).mono (by bound_solve)
        · simp only [hQq, ↓reduceIte, not_false_eq_true, true_or, true_and] at hn
          exact hn u
      exact ih u hm' hn'

/-- Per-kind boolean query classifiers on `unifSpec + G'` matching `game.kind`. -/
@[expose] def isGameKind0B {ιG : Type} {G' : OracleSpec ιG} (game : GameWireCodec G') :
    (unifSpec + G').Domain → Bool
  | .inl _ => false
  | .inr t => decide (game.kind t = 0)

@[expose] def isGameKindNonzeroB {ιG : Type} {G' : OracleSpec ιG} (game : GameWireCodec G') :
    (unifSpec + G').Domain → Bool
  | .inl _ => false
  | .inr t => decide (game.kind t ≠ 0)

/-- Extracts total (`b.q_total`), online (`authKindCounts b 0 = min b.q_on b.q_total`), and offline
(`authKindCounts b 1 = min (b.q_ro + b.q_roRoot) b.q_total`) query bounds from
`A : BoundedAdv (AuthAdversary S) b`. -/
theorem authAdv_kind_bounds {S : Setup} {b : QueryBudget} (A : BoundedAdv (AuthAdversary S) b) :
    IsQueryBoundP A.1.run (fun q => q.isRight = true) b.q_total ∧
    IsQueryBoundP A.1.run (fun q => isGameKind0B (authGame S) q = true) (authKindCounts b 0) ∧
    IsQueryBoundP A.1.run (fun q => isGameKindNonzeroB (authGame S) q = true)
      (authKindCounts b 1) := by
  obtain ⟨hRo, _, _, hRoRoot, hTot0, hOn⟩ := A.2
  have hTot : IsQueryBoundP A.1.run (fun q => q.isRight = true) b.q_total :=
    isQueryBoundP_mono_pred (fun q hq => by rcases q with _ | _ <;> [cases hq; rfl]) A.1.run hTot0
  have hOff0 : IsQueryBoundP A.1.run
      (fun q => isAuthRoQuery q ∨ isAuthRoRootQuery q) (b.q_ro + b.q_roRoot) :=
    isQueryBoundP_or_add (fun _ h => h) A.1.run hRo hRoRoot
  refine ⟨hTot, ?_, ?_⟩
  · exact isQueryBoundP_min_of
      (fun q hq => by
        rcases q with _ | t
        · cases hq
        · simp only [isGameKind0B, decide_eq_true_eq] at hq
          cases t <;> simp_all [isAuthOnlineQuery, authGame, MainSecurity.nativeGameCodec,
            _root_.SignalPqxdh.Security.authQueryKind])
      (fun q hq => by rcases q with _ | _ <;> [cases hq; rfl])
      A.1.run hOn hTot
  · exact isQueryBoundP_min_of
      (fun q hq => by
        rcases q with _ | t
        · cases hq
        · simp only [isGameKindNonzeroB, decide_eq_true_eq] at hq
          cases t <;> first | exact Or.inl trivial | exact Or.inr trivial |
            (exfalso; exact hq rfl))
      (fun q hq => by rcases q with _ | _ <;> [cases hq; rfl])
      A.1.run hOff0 hTot

/-- **2-Kind `(n, c0, c1)` Handle-Loop Coupling (`runRAMHandleLoop_coup2Kind`):**
tracks total remaining queries `n` alongside remaining kind-`0` (`r0`) and kind-`≠ 0` (`r1`) budgets
(`c0 + r0 = m0`, `c1 + r1 = m1`, `c0 + c1 + n = qFuel`). -/
theorem runRAMHandleLoop_coup2Kind {ιG ιW : Type} {G' : OracleSpec ιG} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] {aOut' σ ιD : Type}
    {D : OracleSpec ιD} {r : Nat}
    (w : Nat) (M : RAMMacros) (handleP : RAMProgram r) (tStep : G'.Domain → Nat)
    (game : GameWireCodec G')
    (cAOut : WireCodec aOut') (gd : QueryImpl (unifSpec + W) (OptionT (OracleComp D)))
    (wImpl : QueryImpl (unifSpec + G') (StateT σ (OracleComp (unifSpec + W))))
    (Q_in : G'.Domain → Prop)
    (Inv : Nat → Nat → RAMSnapshot r → σ → Prop)
    (qFuel m0 m1 : Nat)
    (hwu : ∀ u, wImpl (.inl u) = StateT.lift (query (spec := unifSpec + W) (.inl u) :
      OracleComp (unifSpec + W) (unifSpec.Range u)))
    (hstep : ∀ c0 c1 n t snap s,
      c0 + c1 + (n + 1) = qFuel → c0 ≤ m0 → c1 ≤ m1 →
      (game.kind t = 0 → c0 < m0) → (game.kind t ≠ 0 → c1 < m1) →
      Q_in t → Inv c0 c1 snap s →
      Coup (fun (p : List Bool × RAMSnapshot r) (q : G'.Range t × σ) =>
          game.decR t p.1 = q.1 ∧
          Inv (c0 + if game.kind t = 0 then 1 else 0)
            (c1 + if game.kind t = 0 then 0 else 1) p.2 q.2)
        (simulateQ gd (MainSecurity.evalRAMPhase (spec := W) w M handleP (tStep t) snap (game.encQ t)))
        (simulateQ gd ((wImpl (.inr t)).run s)))
    (oa : OracleComp (unifSpec + G') aOut') :
    ∀ (n c0 c1 r0 r1 : Nat) (snap : RAMSnapshot r) (s : σ),
      c0 + c1 + n = qFuel → c0 + r0 = m0 → c1 + r1 = m1 →
      IsQueryBoundP oa (fun q => q.isRight = true) n →
      IsQueryBoundP oa (fun q => isGameKind0B game q = true) r0 →
      IsQueryBoundP oa (fun q => isGameKindNonzeroB game q = true) r1 →
      AllGameQueries Q_in oa → Inv c0 c1 snap s →
      Coup (fun (p : aOut' × RAMSnapshot r) (q : aOut' × σ) =>
          p.1 = q.1 ∧ ∃ c0' c1', c0' ≤ m0 ∧ c1' ≤ m1 ∧ c0' + c1' ≤ qFuel ∧ Inv c0' c1' p.2 q.2)
        (simulateQ gd (runRAMHandleLoop (W_chal := W) w M handleP tStep game cAOut oa n snap))
        (simulateQ gd ((simulateQ wImpl oa).run s)) := by
  induction oa using OracleComp.inductionOn with
  | pure b =>
    intro n c0 c1 r0 r1 snap s hsum hc0 hc1 _ _ _ _ hInv
    simp only [runRAMHandleLoop_pure, simulateQ_pure, StateT.run_pure]
    exact Coup.pure ⟨rfl, c0, c1, by bound_solve, by bound_solve, by bound_solve, hInv⟩
  | query_bind q mx ih =>
    intro n c0 c1 r0 r1 snap s hsum hc0 hc1 hb hb0 hb1 hG hInv
    rcases q with u | t
    · rw [runRAMHandleLoop_inl]
      rw [isQueryBoundP_query_bind_iff] at hb hb0 hb1
      simp only [AllGameQueries, construct_query_bind] at hG
      simp only [simulateQ_bind, simulateQ_query, StateT.run_bind, OracleQuery.input_query,
        OracleQuery.cont_query, id_map, hwu, StateT.run_lift, bind_assoc]
      exact (Coup.refl _).bind fun a b hab => by
        subst hab
        have hb' := hb.2 a; have hb0' := hb0.2 a; have hb1' := hb1.2 a
        dsimp only [isGameKind0B, isGameKindNonzeroB, Sum.isRight] at hb' hb0' hb1'
        simp only [Bool.false_eq_true, ↓reduceIte] at hb' hb0' hb1'
        exact ih a n c0 c1 r0 r1 snap s hsum hc0 hc1 hb' hb0' hb1' (hG a) hInv
    · rw [isQueryBoundP_query_bind_iff] at hb hb0 hb1
      simp only [AllGameQueries, construct_query_bind] at hG
      obtain ⟨n', rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hb; omega⟩
      rw [runRAMHandleLoop_inr]
      simp only [simulateQ_bind, StateT.run_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map]
      by_cases hki : game.kind t = 0
      · have hk0t : isGameKind0B game (.inr t) = true := by simp [isGameKind0B, hki]
        have hk1t : isGameKindNonzeroB game (.inr t) = false := by simp [isGameKindNonzeroB, hki]
        rw [hk0t] at hb0; rw [hk1t] at hb1
        simp only [↓reduceIte, not_true_eq_false, false_or, Bool.false_eq_true, not_false_eq_true,
          true_or, true_and] at hb0 hb1
        have hr0 : 0 < r0 := hb0.1
        refine (hstep c0 c1 n' t snap s (by omega) (by bound_solve) (by bound_solve)
          (fun _ => by bound_solve) (fun h => absurd hki h) hG.1 hInv).bind fun p q hpq => ?_
        rw [hpq.1]; simp only [hki, ↓reduceIte, Nat.add_zero] at hpq
        exact ih q.1 n' (c0 + 1) c1 (r0 - 1) r1 p.2 q.2 (by omega) (by omega) hc1
          (by simpa using hb.2 q.1) (hb0.2 q.1) (hb1 q.1) (hG.2 q.1) hpq.2
      · have hk0t : isGameKind0B game (.inr t) = false := by simp [isGameKind0B, hki]
        have hk1t : isGameKindNonzeroB game (.inr t) = true := by simp [isGameKindNonzeroB, hki]
        rw [hk0t] at hb0; rw [hk1t] at hb1
        simp only [↓reduceIte, not_true_eq_false, false_or, Bool.false_eq_true, not_false_eq_true,
          true_or, true_and] at hb0 hb1
        have hr1 : 0 < r1 := hb1.1
        refine (hstep c0 c1 n' t snap s (by omega) (by bound_solve) (by bound_solve)
          (fun h => absurd h hki) (fun _ => by bound_solve) hG.1 hInv).bind fun p q hpq => ?_
        rw [hpq.1]; simp only [hki, ↓reduceIte, Nat.add_zero] at hpq
        exact ih q.1 n' c0 (c1 + 1) r0 (r1 - 1) p.2 q.2 (by omega) hc0 (by omega)
          (by simpa using hb.2 q.1) (hb0 q.1) (hb1.2 q.1) (hG.2 q.1) hpq.2

end TwoKindSim

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthChalLeaf
