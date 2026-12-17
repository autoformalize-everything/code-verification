/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5Base -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.CollisionsC -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.SigHopA -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.RoKemHopA
import Computational.Proofs.SignalPqxdh.Security.SigHopC
import VCVio.CryptoFoundations.SecExp.Measure
import VCVio.EvalDist.Monad.Basic
import VCVio.OracleComp.EvalDist.Measure

/-!
# Shared `PrimBaseSpec` simulation and advantage helpers for Audit M5 one-key `Auth` hops

Provides reusable `PrimBaseSpec` / `PrimBaseSpec + CSpec` simulation wrappers, `ValidAuthM5`
state-size invariants, `cacheAuthAdvKeysM5` commutation, one-key `stepAuthM5OtherPrim`,
`prepareAuthM5RecvOPKPrim` / `prepareAuthM5RecvNoOPKPrim`, `finishAuthM5RecvPrim`,
`finalizeAuthM5Prim`, and `boolBias` / `sampleIndexRange` telescoping lemmas shared across
`Auth1KeyM5PrfSend`, `Auth1KeyM5G4ToG5`, `Auth1KeyM5SlotPrf`, and `Auth1KeyM5ForgeryInt`.
-/

public section

set_option autoImplicit false

open scoped ENNReal BigOperators
open OracleSpec OracleComp MeasureTheory
open SignalPqxdh SignalPqxdh.Security
open SignalPqxdh.Security.AuthSubHops1to3
open SignalPqxdh.Security.FgGapDh

namespace Proofs.SignalPqxdh.Security

/-! ## Generic `boolBias` and `sampleIndexRange` telescoping lemmas -/

private theorem toReal_absDiff_eq {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    (a.absDiff b).toReal = |a.toReal - b.toReal| := by
  unfold ENNReal.absDiff
  rcases le_total a b with h | h
  · rw [tsub_eq_zero_of_le h, zero_add, ENNReal.toReal_sub_of_le h hb,
      abs_of_nonpos (sub_nonpos.mpr (ENNReal.toReal_mono hb h))]; ring
  · rw [tsub_eq_zero_of_le h, add_zero, ENNReal.toReal_sub_of_le h ha,
      abs_of_nonneg (sub_nonneg.mpr (ENNReal.toReal_mono ha h))]

private theorem evalDist_bool_false_toReal (mx : ProbComp Bool) :
    (𝒟[mx] {false}).toReal = 1 - (𝒟[mx] {true}).toReal := by
  let _ : MeasurableSpace Bool := ⊤
  have _ : DiscreteMeasurableSpace Bool := ⟨fun _ => trivial⟩
  have hSum : 𝒟[mx] {true} + 𝒟[mx] {false} = 1 := by
    rw [← MeasureTheory.measure_union (by simp) MeasurableSet.of_discrete,
      show ({true} : Set Bool) ∪ {false} = Set.univ by ext x; cases x <;> simp, measure_univ]
  have hTo := congrArg ENNReal.toReal hSum
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at hTo; linarith

theorem evalDist_bool_coin_eq_abs_sub (f : Bool → ProbComp Bool) :
    (𝒟[do let b ← ($ᵗ Bool); let b' ← f b; return (b' == b)].boolBias).toReal =
      |(𝒟[f true] {true}).toReal - (𝒟[f false] {true}).toReal| := by
  unfold MeasureTheory.Measure.boolBias
  rw [toReal_absDiff_eq (measure_ne_top _ _) (measure_ne_top _ _), evalDist_bool_false_toReal]
  let _ : MeasurableSpace Bool := ⊤
  have _ : DiscreteMeasurableSpace Bool := ⟨fun _ => trivial⟩
  have hBind : 𝒟[do let b ← ($ᵗ Bool); let b' ← f b; return (b' == b)] {true} =
      (2 : ℝ≥0∞)⁻¹ * 𝒟[f true] {true} + (2 : ℝ≥0∞)⁻¹ * 𝒟[f false] {false} := by
    rw [evalDist_bind_of_discrete,
      MeasureTheory.Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable, lintegral_fintype]
    simp only [Fintype.sum_bool, SampleableType.evalDist_uniformSample_singleton,
      Fintype.card_bool, Nat.cast_ofNat, beq_true, bind_pure]
    rw [show 𝒟[f false >>= fun b' => pure (b' == false)] {true} = 𝒟[f false] {false} by
        rw [evalDist_bind_of_discrete, MeasureTheory.Measure.bind_apply MeasurableSet.of_discrete
          Measurable.of_discrete.aemeasurable, lintegral_fintype]; simp,
      mul_comm (𝒟[f true] {true}), mul_comm (𝒟[f false] {false})]
  rw [hBind, ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _))
      (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, evalDist_bool_false_toReal,
    show ((2 : ℝ≥0∞)⁻¹).toReal = (1 / 2 : ℝ) by simp]; congr 1; ring

theorem evalDist_sampleIndexRange_bind_true (N : Nat) (hN : 0 < N) (f : Nat → ProbComp Bool) :
    (𝒟[sampleIndexRange N >>= f] {true}).toReal =
      (∑ i ∈ Finset.range N, (𝒟[f i] {true}).toReal) / (N : ℝ) := by
  unfold sampleIndexRange; simp only [hN, ↓reduceDIte, bind_assoc, pure_bind]
  let _ : NeZero N := ⟨Nat.ne_of_gt hN⟩
  let _ : MeasurableSpace (Fin N) := ⊤
  have _ : DiscreteMeasurableSpace (Fin N) := ⟨fun _ => trivial⟩
  rw [evalDist_bind_of_discrete,
    MeasureTheory.Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable, lintegral_fintype]
  simp only [SampleableType.evalDist_uniformSample_singleton, Fintype.card_fin]
  rw [ENNReal.toReal_sum fun _ _ => ENNReal.mul_ne_top (measure_ne_top _ _) (by simp [Nat.ne_of_gt hN])]
  simp_rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ← Finset.sum_mul, div_eq_mul_inv]
  rw [Fin.sum_univ_eq_sum_range (fun i => (𝒟[f i] {true}).toReal) N]

theorem evalDist_bind_true_eq_probExpect_m5 {α : Type} (mx : ProbComp α) (f : α → ProbComp Bool) :
    𝒟[mx >>= f] {true} = probExpect mx (fun a => 𝒟[f a] {true}) := by
  let _ : MeasurableSpace α := ⊤
  have _ : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  rw [evalDist_bind_of_discrete,
    MeasureTheory.Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable]; rfl

theorem sum_range_sub_eq_first_sub_last (N : Nat) (g : Nat → ℝ) :
    ∑ i ∈ Finset.range N, (g i - g (i + 1)) = g 0 - g N := by
  induction N with | zero => simp | succ n ih => rw [Finset.sum_range_succ, ih]; ring

theorem abs_sub_boolBias_le_two_mul_of_avg_diff (N : Nat) (g : Nat → ProbComp Bool)
    (adv : ℝ)
    (hAdv : |(∑ i ∈ Finset.range N, (𝒟[g i] {true}).toReal) / (N : ℝ) -
             (∑ i ∈ Finset.range N, (𝒟[g (i + 1)] {true}).toReal) / (N : ℝ)| ≤ adv) :
    |(𝒟[g 0].boolBias).toReal - (𝒟[g N].boolBias).toReal| ≤ 2 * (N : ℝ) * adv := by
  by_cases hN : N = 0
  · subst hN; simp
  · have hNPos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    rw [← sub_div, ← Finset.sum_sub_distrib, sum_range_sub_eq_first_sub_last, abs_div,
      abs_of_pos hNPos, div_le_iff₀ hNPos] at hAdv
    have hBias := abs_sub_boolBias_toReal_le_two_mul_abs_sub (g 0) (g N); nlinarith

/-! ## `PrimBaseSpec` and `PrimBaseSpec + CSpec` generic step runners -/

@[expose] def runWithPrimStepM5 {ι α St : Type} {QSpec : OracleSpec.{0, 0} ι}
    (step : (q : ι) → St → OracleComp PrimBaseSpec (QSpec.Range q × St))
    (oa : OracleComp (unifSpec + QSpec) α) (st : St) :
    OracleComp PrimBaseSpec (α × St) :=
  OracleComp.construct
    (C := fun _ => St → OracleComp PrimBaseSpec (α × St))
    (fun a s => pure (a, s))
    (fun q _ r s =>
      match q with
      | Sum.inl uq => do
        let u ← embedUnif (liftM (OracleSpec.query (spec := unifSpec) uq))
        r u s
      | Sum.inr gq => do
        let p ← step gq s
        r p.1 p.2)
    oa st

section PrimStepTheorems
variable {ι α St : Type} {QSpec : OracleSpec.{0, 0} ι}
  (step : (q : ι) → St → OracleComp PrimBaseSpec (QSpec.Range q × St))

@[simp] theorem runWithPrimStepM5_pure (a : α) (st : St) :
    runWithPrimStepM5 step (pure a) st = pure (a, st) := rfl

theorem runWithPrimStepM5_query_bind_inl (uq : unifSpec.Domain)
    (k : (unifSpec + QSpec).Range (Sum.inl uq) → OracleComp (unifSpec + QSpec) α) (st : St) :
    runWithPrimStepM5 step (liftM (OracleSpec.query (Sum.inl uq)) >>= k) st =
      (embedUnif (liftM (OracleSpec.query (spec := unifSpec) uq)) >>= fun u =>
        runWithPrimStepM5 step (k u) st) := rfl

theorem runWithPrimStepM5_query_bind_inr (gq : ι)
    (k : (unifSpec + QSpec).Range (Sum.inr gq) → OracleComp (unifSpec + QSpec) α) (st : St) :
    runWithPrimStepM5 step (liftM (OracleSpec.query (Sum.inr gq)) >>= k) st =
      (step gq st >>= fun x => runWithPrimStepM5 step (k x.1) x.2) := rfl

private theorem add_pred_mul_le (n perQ : Nat) (hPos : 0 < n) :
    perQ + (n - 1) * perQ ≤ n * perQ := by
  cases n with | zero => omega | succ m => simp [Nat.succ_mul, Nat.add_comm]

theorem primBounded_runWithPrimStepM5 (perQ : Nat) (hStep : ∀ q st, PrimBounded (step q st) perQ)
    (oa : OracleComp (unifSpec + QSpec) α) :
    ∀ (n : Nat), OracleComp.IsQueryBoundP oa (fun q => isGameQuery q = true) n →
      ∀ st, PrimBounded (runWithPrimStepM5 step oa st) (n * perQ) := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro n _ st; rw [runWithPrimStepM5_pure]; exact primBounded_pure'
  | query_bind q k ih =>
    intro n hq st; rw [isQueryBoundP_query_bind_iff] at hq
    rcases q with uq | gq
    · simp only [isGameQuery, Bool.false_eq_true, ↓reduceIte] at hq
      exact primBounded_bind_le (n * perQ) (primBounded_embedUnif _ 0) (fun u => ih u n (hq.2 u) st) (by omega)
    · have hPos : 0 < n := hq.1.elim (fun h => False.elim (h rfl)) id
      simp only [isGameQuery, ↓reduceIte] at hq
      exact primBounded_bind_le ((n - 1) * perQ) (hStep gq st) (fun x => ih x.1 (n - 1) (hq.2 x.1) x.2) (add_pred_mul_le n perQ hPos)

end PrimStepTheorems

theorem simulateQ_runWithPrimStepM5 {ι α St : Type} {QSpec : OracleSpec.{0, 0} ι}
    (P : Primitives)
    (step : (q : ι) → St → OracleComp PrimBaseSpec (QSpec.Range q × St))
    (oa : OracleComp (unifSpec + QSpec) α) (st : St) :
    simulateQ (primBaseImpl P) (runWithPrimStepM5 step oa st) =
      (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St ProbComp) +
        (fun gq => StateT.mk (fun s => simulateQ (primBaseImpl P) (step gq s)))) oa).run st := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure a => simp [runWithPrimStepM5_pure, simulateQ_pure, StateT.run_pure]
  | query_bind q k ih =>
    rcases q with uq | gq
    · rw [runWithPrimStepM5_query_bind_inl]; simp [simulateQ_bind, simulateQ_embedUnif, StateT.run_bind, ih]
    · rw [runWithPrimStepM5_query_bind_inr]; simp [simulateQ_bind, StateT.run_bind, ih]

@[expose] def runWithChalStepM5 {ι ιC α St : Type}
    {QSpec : OracleSpec.{0, 0} ι} {CSpec : OracleSpec.{0, 0} ιC}
    (step : (q : ι) → St → OracleComp (PrimBaseSpec + CSpec) (QSpec.Range q × St))
    (oa : OracleComp (unifSpec + QSpec) α) (st : St) :
    OracleComp (PrimBaseSpec + CSpec) (α × St) :=
  OracleComp.construct
    (C := fun _ => St → OracleComp (PrimBaseSpec + CSpec) (α × St))
    (fun a s => pure (a, s))
    (fun q _ r s =>
      match q with
      | Sum.inl uq => do
        let u ← embedPrim (embedUnif (liftM (OracleSpec.query (spec := unifSpec) uq)))
        r u s
      | Sum.inr gq => do
        let p ← step gq s
        r p.1 p.2)
    oa st

section ChalStepTheorems
variable {ι ιC α St : Type} {QSpec : OracleSpec.{0, 0} ι} {CSpec : OracleSpec.{0, 0} ιC}
  (step : (q : ι) → St → OracleComp (PrimBaseSpec + CSpec) (QSpec.Range q × St))

@[simp] theorem runWithChalStepM5_pure (a : α) (st : St) :
    runWithChalStepM5 step (pure a) st = pure (a, st) := rfl

theorem runWithChalStepM5_query_bind_inl (uq : unifSpec.Domain)
    (k : (unifSpec + QSpec).Range (Sum.inl uq) → OracleComp (unifSpec + QSpec) α) (st : St) :
    runWithChalStepM5 step (liftM (OracleSpec.query (Sum.inl uq)) >>= k) st =
      (embedPrim (embedUnif (liftM (OracleSpec.query (spec := unifSpec) uq))) >>= fun u =>
        runWithChalStepM5 step (k u) st) := rfl

theorem runWithChalStepM5_query_bind_inr (gq : ι)
    (k : (unifSpec + QSpec).Range (Sum.inr gq) → OracleComp (unifSpec + QSpec) α) (st : St) :
    runWithChalStepM5 step (liftM (OracleSpec.query (Sum.inr gq)) >>= k) st =
      (step gq st >>= fun x => runWithChalStepM5 step (k x.1) x.2) := rfl

theorem isQueryBoundP_embedPrim_prim {oa : OracleComp PrimBaseSpec α} {n : Nat}
    (h : PrimBounded oa n) :
    OracleComp.IsQueryBoundP (embedPrim (spec := CSpec) oa) (fun q => isPrimQuery q = true) n := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure a => exact (isQueryBoundP_pure _ a 0).mono (Nat.zero_le n)
  | query_bind q k ih =>
    unfold PrimBounded at h; rw [embedPrim_query_bind, isQueryBoundP_query_bind_iff]
    rw [isQueryBoundP_query_bind_iff] at h
    rcases q with uq | pq
    · simp only [isPrimQuery, isPrimQuery₀, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact ⟨Or.inl (by simp), fun u => ih u (h.2 u)⟩
    · simp only [isPrimQuery, isPrimQuery₀, ↓reduceIte] at h ⊢
      exact ⟨h.1, fun u => ih u (h.2 u)⟩

theorem isQueryBoundP_embedPrim_right (oa : OracleComp PrimBaseSpec α) :
    OracleComp.IsQueryBoundP (embedPrim (spec := CSpec) oa) (fun q => q.isRight = true) 0 := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact isQueryBoundP_pure _ a 0
  | query_bind q k ih =>
    rw [embedPrim_query_bind, isQueryBoundP_query_bind_iff]
    simp only [Sum.isRight_inl, Bool.false_eq_true, ↓reduceIte]
    exact ⟨Or.inl (by simp), fun u => ih u⟩

theorem isQueryBoundP_runWithChalStepM5_prim (perQ : Nat)
    (hStep : ∀ q st, OracleComp.IsQueryBoundP (step q st) (fun q => isPrimQuery q = true) perQ)
    (oa : OracleComp (unifSpec + QSpec) α) :
    ∀ (n : Nat), OracleComp.IsQueryBoundP oa (fun q => isGameQuery q = true) n →
      ∀ st, OracleComp.IsQueryBoundP (runWithChalStepM5 step oa st)
        (fun q => isPrimQuery q = true) (n * perQ) := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _ _; exact (isQueryBoundP_pure _ _ 0).mono (Nat.zero_le _)
  | query_bind q k ih =>
    intro n hq st; rw [isQueryBoundP_query_bind_iff] at hq
    rcases q with uq | gq
    · simp only [isGameQuery, Bool.false_eq_true, ↓reduceIte] at hq
      exact (isQueryBoundP_bind (isQueryBoundP_embedPrim_prim (primBounded_embedUnif _ 0))
        (fun u _ => ih u n (hq.2 u) st)).mono (by omega)
    · have hPos : 0 < n := hq.1.elim (fun h => False.elim (h rfl)) id
      simp only [isGameQuery, ↓reduceIte] at hq
      exact (isQueryBoundP_bind (hStep gq st)
        (fun x _ => ih x.1 (n - 1) (hq.2 x.1) x.2)).mono (add_pred_mul_le n perQ hPos)

theorem isQueryBoundP_runWithChalStepM5_right_pred
    (pred : (unifSpec + QSpec).Domain → Prop) [DecidablePred pred]
    (hStepHit : ∀ q st, pred (.inr q) →
      OracleComp.IsQueryBoundP (step q st) (fun q => q.isRight = true) 1)
    (hStepMiss : ∀ q st, ¬ pred (.inr q) →
      OracleComp.IsQueryBoundP (step q st) (fun q => q.isRight = true) 0)
    (oa : OracleComp (unifSpec + QSpec) α) :
    ∀ (n : Nat), OracleComp.IsQueryBoundP oa pred n →
      ∀ st, OracleComp.IsQueryBoundP (runWithChalStepM5 step oa st) (fun q => q.isRight = true) n := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _ _; exact (isQueryBoundP_pure _ _ 0).mono (Nat.zero_le _)
  | query_bind q k ih =>
    intro n hq st; rw [isQueryBoundP_query_bind_iff] at hq; rcases hq with ⟨hFirst, hCont⟩
    rcases q with uq | gq
    · by_cases hp : pred (.inl uq)
      · have hPos : 0 < n := hFirst.elim (fun h => False.elim (h hp)) id
        exact (isQueryBoundP_bind (isQueryBoundP_embedPrim_right _)
          (fun u _ => ih u (n - 1) (by simpa [hp] using hCont u) st)).mono (by omega)
      · exact (isQueryBoundP_bind (isQueryBoundP_embedPrim_right _)
          (fun u _ => ih u n (by simpa [hp] using hCont u) st)).mono (by omega)
    · by_cases hp : pred (.inr gq)
      · have hPos : 0 < n := hFirst.elim (fun h => False.elim (h hp)) id
        exact (isQueryBoundP_bind (hStepHit gq st hp)
          (fun x _ => ih x.1 (n - 1) (by simpa [hp] using hCont x.1) x.2)).mono (by omega)
      · exact (isQueryBoundP_bind (hStepMiss gq st hp)
          (fun x _ => ih x.1 n (by simpa [hp] using hCont x.1) x.2)).mono (by omega)

end ChalStepTheorems

theorem simulateQ_runWithChalStepM5 {ι ιC α St CSt : Type}
    {QSpec : OracleSpec.{0, 0} ι} {CSpec : OracleSpec.{0, 0} ιC}
    (P : Primitives) (cImpl : QueryImpl CSpec (StateT CSt ProbComp))
    (step : (q : ι) → St → OracleComp (PrimBaseSpec + CSpec) (QSpec.Range q × St))
    (oa : OracleComp (unifSpec + QSpec) α) (st : St) (cst : CSt) :
    let fullC := (primBaseImpl P).liftTarget (StateT CSt ProbComp) + cImpl
    (simulateQ fullC (runWithChalStepM5 step oa st)).run cst =
      ((simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (St × CSt) ProbComp) +
        (fun gq => StateT.mk (fun (s, cs) => do
          let ((r, s'), cs') ← (simulateQ fullC (step gq s)).run cs
          pure (r, (s', cs'))))) oa).run (st, cst) >>= fun (a, (s', cs')) =>
            pure ((a, s'), cs')) := by
  intro fullC
  induction oa using OracleComp.inductionOn generalizing st cst with
  | pure a => simp [runWithChalStepM5_pure, simulateQ_pure, StateT.run_pure]
  | query_bind q k ih =>
    rcases q with uq | gq
    · rw [runWithChalStepM5_query_bind_inl]; dsimp only [fullC]
      simp [simulateQ_bind, StateT.run_bind, simulateQ_embedPrim_run, simulateQ_embedUnif,
        show ∀ u, (simulateQ ((primBaseImpl P).liftTarget (StateT CSt ProbComp) + cImpl)
            (runWithChalStepM5 step (k u) st)).run cst = _ from fun u => ih u st cst]; rfl
    · rw [runWithChalStepM5_query_bind_inr]; simp [simulateQ_bind, StateT.run_bind, ih]

theorem simulateQ_proj_inv_obs_m5 {ι α St1 St2 : Type}
    {QSpec : OracleSpec.{0, 0} ι}
    (proj : St1 → St2)
    (Inv : St1 → Prop)
    (impl1 : QueryImpl QSpec (StateT St1 ProbComp))
    (impl2 : QueryImpl QSpec (StateT St2 ProbComp))
    (hStep : ∀ (gq : ι) (st : St1), Inv st →
      ((impl2 gq).run (proj st) = Prod.map id proj <$> (impl1 gq).run st) ∧
      (∀ x ∈ support ((impl1 gq).run st), Inv x.2))
    (oa : OracleComp (unifSpec + QSpec) α)
    (st : St1) (hInv : Inv st)
    (obs1 : α × St1 → ProbComp Bool)
    (obs2 : α × St2 → ProbComp Bool)
    (hObs : ∀ x : α × St1, Inv x.2 → obs2 (x.1, proj x.2) = obs1 x) :
    let full1 := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St1 ProbComp) + impl1
    let full2 := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St2 ProbComp) + impl2
    ((simulateQ full2 oa).run (proj st) >>= obs2) =
      ((simulateQ full1 oa).run st >>= obs1) := by
  intro full1 full2
  induction oa using OracleComp.inductionOn generalizing st with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, pure_bind]
    exact hObs (a, st) hInv
  | query_bind q mx ih =>
    rcases q with uq | gq
    · simp only [full1, full2, simulateQ_bind, StateT.run_bind, bind_assoc, simulateQ_query,
        QueryImpl.add_apply, OracleSpec.query_def, OracleQuery.cont_mk, OracleQuery.input_mk,
        id_map, QueryImpl.liftTarget_apply, StateT.run_monadLift, monadLift_self,
        QueryImpl.ofLift_apply, pure_bind]
      exact bind_congr fun u => ih u st hInv
    · obtain ⟨hStepEq, hStepSupp⟩ := hStep gq st hInv
      simp only [full1, full2, simulateQ_bind, StateT.run_bind, bind_assoc, simulateQ_query,
        QueryImpl.add_apply, OracleSpec.query_def, OracleQuery.cont_mk, OracleQuery.input_mk, id_map]
      rw [hStepEq, bind_map_left]
      exact bind_congr_of_support ((impl1 gq).run st) _ _ (fun x hx => ih x.1 x.2 (hStepSupp x hx))

/-! ## `PrimBaseSpec` helper bounds and `simulateQ` for `AuthSubHops1to3` primitives -/

@[simp] theorem simulateQ_primQ_spqrInitSend_m5 (P : Primitives) (k coins : Bytes) :
    simulateQ (primBaseImpl P) (primQ (.spqrInitSend k coins)) = pure (P.spqrInitSend k coins) := rfl

@[simp] theorem simulateQ_primQ_spqrInitRecv_m5 (P : Primitives) (k msg : Bytes) :
    simulateQ (primBaseImpl P) (primQ (.spqrInitRecv k msg)) = pure (P.spqrInitRecv k msg) := rfl

@[simp] theorem simulateQ_primQ_chainKdfSeed_m5 (P : Primitives) (ck : Bytes) :
    simulateQ (primBaseImpl P) (primQ (.chainKdfSeed ck)) = pure (P.chainKdfSeed ck) := rfl

@[simp] theorem simulateQ_primQ_chainKdfNext_m5 (P : Primitives) (ck : Bytes) :
    simulateQ (primBaseImpl P) (primQ (.chainKdfNext ck)) = pure (P.chainKdfNext ck) := rfl

@[simp] theorem simulateQ_primQ_deriveMsgKeys_m5 (P : Primitives) (mkSeed : Bytes) (salt? : Option Bytes) :
    simulateQ (primBaseImpl P) (primQ (.deriveMsgKeys mkSeed salt?)) = pure (P.deriveMsgKeys mkSeed salt?) := rfl

@[simp] theorem simulateQ_primQ_aeadEnc_m5 (P : Primitives) (mk : MessageKeys) (ad pt : Bytes) :
    simulateQ (primBaseImpl P) (primQ (.aeadEnc mk ad pt)) = pure (P.aeadEnc mk ad pt) := rfl

@[simp] theorem simulateQ_primQ_aeadDec_m5 (P : Primitives) (mk : MessageKeys) (ad ct : Bytes) :
    simulateQ (primBaseImpl P) (primQ (.aeadDec mk ad ct)) = pure (P.aeadDec mk ad ct) := rfl

private theorem primBounded_mapMPrim_m5 {α β : Type} (f : α → OracleComp PrimBaseSpec β) (k : Nat)
    (hf : ∀ a, PrimBounded (f a) k) :
    ∀ (xs : List α), PrimBounded (AuthSubHops1to3.mapMPrim f xs) (xs.length * k)
  | [] => by simp [AuthSubHops1to3.mapMPrim]
  | x :: xs => by
    simp only [AuthSubHops1to3.mapMPrim, List.length_cons, Nat.succ_mul]
    refine primBounded_bind_le (xs.length * k) (hf x) (fun _ => ?_) (by omega)
    exact primBounded_bind_le 0 (primBounded_mapMPrim_m5 f k hf xs) (fun _ => primBounded_pure')

private theorem primBounded_mapMPrim_take_m5 {α β : Type} (f : α → OracleComp PrimBaseSpec β)
    (k N : Nat) (xs : List α) (hf : ∀ a, PrimBounded (f a) k) :
    PrimBounded (AuthSubHops1to3.mapMPrim f (xs.take N)) (N * k) :=
  primBounded_mono (primBounded_mapMPrim_m5 f k hf (xs.take N))
    (Nat.mul_le_mul_right k (List.length_take_le N xs))

private theorem simulateQ_mapMPrim_m5 {α β : Type} (P : Primitives)
    (f : α → OracleComp PrimBaseSpec β) (fPure : α → β)
    (hf : ∀ a, simulateQ (primBaseImpl P) (f a) = pure (fPure a)) :
    ∀ (xs : List α), simulateQ (primBaseImpl P) (AuthSubHops1to3.mapMPrim f xs) =
      pure (xs.map fPure)
  | [] => by simp [AuthSubHops1to3.mapMPrim]
  | x :: xs => by
    simp only [AuthSubHops1to3.mapMPrim, simulateQ_bind, hf x, pure_bind, List.map_cons]
    rw [simulateQ_mapMPrim_m5 P f fPure hf xs, pure_bind]; rfl

private theorem primBounded_consumeFirstMPrim_m5 {α : Type}
    (p : α → OracleComp PrimBaseSpec Bool) (mark : α → α) (k : Nat)
    (hp : ∀ a, PrimBounded (p a) k) :
    ∀ (xs : List α), PrimBounded (consumeFirstMPrim p mark xs) (xs.length * k)
  | [] => by simp [consumeFirstMPrim]
  | x :: xs => by
    simp only [consumeFirstMPrim, List.length_cons, Nat.succ_mul]
    refine primBounded_bind_le (xs.length * k) (hp x) (fun b => ?_) (by omega)
    cases b
    · exact primBounded_bind_le 0 (primBounded_consumeFirstMPrim_m5 p mark k hp xs) (fun _ => primBounded_pure')
    · exact primBounded_pure'

private theorem primBounded_consumeFirstMPrim_take_m5 {α : Type}
    (p : α → OracleComp PrimBaseSpec Bool) (mark : α → α) (k N : Nat)
    (xs : List α) (hp : ∀ a, PrimBounded (p a) k) :
    PrimBounded (consumeFirstMPrim p mark (xs.take N)) (N * k) :=
  primBounded_mono (primBounded_consumeFirstMPrim_m5 p mark k hp (xs.take N))
    (Nat.mul_le_mul_right k (List.length_take_le N xs))

private theorem primBounded_primQ_step {α : Type} {op : PrimQuery}
    {k : primSpec.Range op → OracleComp PrimBaseSpec α} {n : Nat}
    (hk : ∀ u, PrimBounded (k u) n) : PrimBounded (primQ op >>= k) (n + 1) :=
  primBounded_bind_le n (primBounded_primQ op) hk (by omega)

private theorem primBounded_unif_step {α β : Type} {u : ProbComp α}
    {k : α → OracleComp PrimBaseSpec β} {n : Nat} (hk : ∀ x, PrimBounded (k x) n) :
    PrimBounded (embedUnif u >>= k) n :=
  primBounded_bind_le n (primBounded_embedUnif u 0) hk (by omega)

private theorem primBounded_matchSentOPKPrim_m5 (r : RecvdOPKEvent) (s : SentOPKEvent) :
    PrimBounded (matchSentOPKPrim r s) 10 := by
  unfold matchSentOPKPrim
  iterate 10 (refine primBounded_primQ_step (fun _ => ?_))
  exact primBounded_pure'

private theorem primBounded_matchSentNoOPKPrim_m5 (r : RecvdNoOPKEvent) (s : SentNoOPKEvent) :
    PrimBounded (matchSentNoOPKPrim r s) 8 := by
  unfold matchSentNoOPKPrim
  iterate 8 (refine primBounded_primQ_step (fun _ => ?_))
  exact primBounded_pure'

private theorem simulateQ_consumeFirstMPrim_m5 {α : Type} (P : Primitives)
    (p : α → OracleComp PrimBaseSpec Bool) (pPure : α → Bool) (mark : α → α)
    (fPure : List α → Bool × List α)
    (hp : ∀ a, simulateQ (primBaseImpl P) (p a) = pure (pPure a))
    (hNil : fPure [] = (false, []))
    (hCons : ∀ x xs, fPure (x :: xs) =
      if pPure x then (true, mark x :: xs) else let r := fPure xs; (r.1, x :: r.2)) :
    ∀ xs, simulateQ (primBaseImpl P) (consumeFirstMPrim p mark xs) = pure (fPure xs)
  | [] => by simp [consumeFirstMPrim, hNil]
  | x :: xs => by
    simp only [consumeFirstMPrim, hCons, simulateQ_bind, hp x, pure_bind]
    cases pPure x <;> simp [simulateQ_consumeFirstMPrim_m5 P p pPure mark fPure hp hNil hCons xs]

theorem primBounded_checkBundleProvenanceExactPrim_m5 (S : Setup)
    (principals : List (Nat × PrincipalEntry))
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (opkEntries : List ((Nat × Nat × Nat) × OpkEntry))
    (bundle : PreKeyBundleInput) :
    PrimBounded (AuthSubHops1to3.checkBundleProvenanceExactPrim S principals spkBundles opkEntries bundle)
      (S.N_dh * 4) := by
  unfold AuthSubHops1to3.checkBundleProvenanceExactPrim
  refine primBounded_bind_le (S.N_dh * 2) (primBounded_findHonestPrincipalPrim S principals bundle.ikB)
    (fun r => ?_) (by omega)
  cases r with
  | none => exact primBounded_pure'
  | some _ =>
    cases bundle.opkB? with
    | none => exact primBounded_bind_le 0 (primBounded_pure false (S.N_dh * 2)) (fun _ => primBounded_pure')
    | some _ =>
      exact primBounded_bind_le 0
        (primBounded_anyMPrim_take _ 2 S.N_dh opkEntries (fun _ =>
          primBounded_primQ_step fun _ => primBounded_primQ_step fun _ => primBounded_pure'))
        (fun _ => primBounded_pure')

theorem simulateQ_checkBundleProvenanceExactPrim_m5 (S : Setup) (P : Primitives)
    (principals : List (Nat × PrincipalEntry))
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (opkEntries : List ((Nat × Nat × Nat) × OpkEntry))
    (bundle : PreKeyBundleInput)
    (hPrin : principals.length ≤ S.N_dh) (hOpk : opkEntries.length ≤ S.N_dh) :
    simulateQ (primBaseImpl P)
      (AuthSubHops1to3.checkBundleProvenanceExactPrim S principals spkBundles opkEntries bundle) =
      pure (checkBundleProvenanceExact P principals spkBundles opkEntries bundle) := by
  unfold AuthSubHops1to3.checkBundleProvenanceExactPrim checkBundleProvenanceExact
  rw [simulateQ_bind, simulateQ_findHonestPrincipalPrim S P principals bundle.ikB hPrin, pure_bind]
  cases findHonestPrincipal P principals bundle.ikB with
  | none => rfl
  | some kp =>
    cases bundle.opkB? with
    | none => rfl
    | some opkPair =>
      dsimp only; rw [List.take_of_length_le hOpk, simulateQ_bind,
        simulateQ_anyMPrim P _ (fun ((u, _, _), e) => u == kp.1 && P.pow8 e.opkPk == P.pow8 opkPair.2)
          (fun _ => rfl) opkEntries, pure_bind]; rfl

theorem primBounded_checkBundleSpkHonIdealPrim_m5 (S : Setup)
    (principals : List (Nat × PrincipalEntry))
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (bundle : PreKeyBundleInput) :
    PrimBounded (checkBundleSpkHonIdealPrim S principals spkBundles bundle) (S.N_dh * 4) := by
  unfold checkBundleSpkHonIdealPrim
  refine primBounded_bind_le (S.N_dh * 2) (primBounded_findHonestPrincipalPrim S principals bundle.ikB)
    (fun r => ?_) (by omega)
  cases r with
  | none => exact primBounded_pure'
  | some _ =>
    exact primBounded_anyMPrim_take _ 2 S.N_dh spkBundles
      (fun _ => primBounded_primQ_step fun _ => primBounded_primQ_step fun _ => primBounded_pure')

theorem simulateQ_checkBundleSpkHonIdealPrim_m5 (S : Setup) (P : Primitives)
    (principals : List (Nat × PrincipalEntry))
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (bundle : PreKeyBundleInput)
    (hPrin : principals.length ≤ S.N_dh) (hSpk : spkBundles.length ≤ S.N_dh) :
    simulateQ (primBaseImpl P) (checkBundleSpkHonIdealPrim S principals spkBundles bundle) =
      pure (checkBundleSpkHonIdeal P principals spkBundles bundle) := by
  unfold checkBundleSpkHonIdealPrim checkBundleSpkHonIdeal
  rw [simulateQ_bind, simulateQ_findHonestPrincipalPrim S P principals bundle.ikB hPrin, pure_bind]
  cases findHonestPrincipal P principals bundle.ikB with
  | none => rfl
  | some _ => dsimp only; rw [List.take_of_length_le hSpk]; exact simulateQ_anyMPrim P _ _ (fun ⟨⟨_, _⟩, _⟩ => rfl) spkBundles

theorem primBounded_matchIdealAuthHandshakePrim_m5 {S : Setup}
    (ikBPk spkBPk : Bytes) (opkBPk? : Option Bytes) (pqspkBPk : Bytes)
    (hdr : HandshakeHdr) (s : IdealAuthSession S) :
    PrimBounded (AuthSubHops1to3.matchIdealAuthHandshakePrim ikBPk spkBPk opkBPk? pqspkBPk hdr s) 10 := by
  unfold AuthSubHops1to3.matchIdealAuthHandshakePrim AuthSubHops1to3.sameOpkPkPrim
  iterate 6 (refine primBounded_primQ_step fun _ => ?_)
  refine primBounded_bind_le 2 (show PrimBounded _ 2 by
    cases opkBPk? <;> cases s.peerOpkPk? <;>
      first | exact primBounded_pure' | exact primBounded_primQ_step fun _ => primBounded_primQ_step fun _ => primBounded_pure')
    (fun _ => primBounded_primQ_step fun _ => primBounded_primQ_step fun _ => primBounded_pure') (by omega)

theorem simulateQ_matchIdealAuthHandshakePrim_m5 {S : Setup} (P : Primitives)
    (ikBPk spkBPk : Bytes) (opkBPk? : Option Bytes) (pqspkBPk : Bytes)
    (hdr : HandshakeHdr) (s : IdealAuthSession S) :
    simulateQ (primBaseImpl P)
      (AuthSubHops1to3.matchIdealAuthHandshakePrim ikBPk spkBPk opkBPk? pqspkBPk hdr s) =
      pure (matchIdealAuthHandshake P ikBPk spkBPk opkBPk? pqspkBPk hdr s) := by
  unfold AuthSubHops1to3.matchIdealAuthHandshakePrim matchIdealAuthHandshake AuthSubHops1to3.sameOpkPkPrim
  cases opkBPk? <;> cases s.peerOpkPk? <;> rfl

private theorem primBounded_allHonestEcPksAuthPrim_m5 (S : Setup) (st : AuthState S) :
    PrimBounded (AuthSubHops1to3.allHonestEcPksAuthPrim S st) (S.N_dh * 5) := by
  unfold AuthSubHops1to3.allHonestEcPksAuthPrim
  exact primBounded_bind_le (S.N_dh * 4) (primBounded_mapMPrim_take_m5 _ 1 S.N_dh st.principals fun _ => primBounded_primQ _)
    (fun _ => primBounded_bind_le (S.N_dh * 3) (primBounded_mapMPrim_take_m5 _ 1 S.N_dh st.spkBundles fun _ => primBounded_primQ _)
      (fun _ => primBounded_bind_le (S.N_dh * 2) (primBounded_mapMPrim_take_m5 _ 1 S.N_dh st.opkEntries fun _ => primBounded_primQ _)
        (fun _ => primBounded_bind_le 0 (primBounded_mapMPrim_take_m5 _ 2 S.N_dh st.sessions fun _ =>
          primBounded_bind_le 1 (primBounded_primQ _) fun _ => primBounded_primQ _) fun _ => primBounded_pure')
        (by omega)) (by omega)) (by omega)

private theorem simulateQ_allHonestEcPksAuthPrim_m5 (S : Setup) (P : Primitives)
    (hst : AuthHybridState S)
    (hPrin : hst.base.principals.length ≤ S.N_dh) (hSpk : hst.base.spkBundles.length ≤ S.N_dh)
    (hOpk : hst.base.opkEntries.length ≤ S.N_dh) (hSess : hst.base.sessions.length ≤ S.N_dh) :
    simulateQ (primBaseImpl P) (AuthSubHops1to3.allHonestEcPksAuthPrim S hst.base) =
      pure (allHonestEcPksAuth P hst) := by
  unfold AuthSubHops1to3.allHonestEcPksAuthPrim allHonestEcPksAuth HasAuthState.toAuthState; dsimp only
  rw [List.take_of_length_le hPrin, List.take_of_length_le hSpk, List.take_of_length_le hOpk, List.take_of_length_le hSess,
    simulateQ_bind, simulateQ_mapMPrim_m5 P _ (fun (_, e) => P.pow8 e.ikAPk) (fun _ => rfl) _, pure_bind,
    simulateQ_bind, simulateQ_mapMPrim_m5 P _ (fun (_, b) => P.pow8 b.spkPk) (fun _ => rfl) _, pure_bind,
    simulateQ_bind, simulateQ_mapMPrim_m5 P _ (fun (_, o) => P.pow8 o.opkPk) (fun _ => rfl) _, pure_bind,
    simulateQ_bind, simulateQ_mapMPrim_m5 P _ (fun s => P.pow8 (P.x25519Base s.ekASk)) (fun _ => rfl) _, pure_bind]; rfl

/-! ## `cacheAuthAdvKeysM5` and `ValidAuthM5` -/

@[expose] def cacheAuthAdvKeysM5 {S : Setup} (P : Primitives) (mst : AuthM5State S) :
    AuthM5State S :=
  { mst with
    hyb := { mst.hyb with
      base := { mst.hyb.base with
        advKeys := mst.hyb.base.advKeys.map (fun (_, pk) => (P.pow8 pk, pk)) } } }

theorem validAdvKeysPow8_cacheAuthAdvKeysM5 {S : Setup} (P : Primitives) (mst : AuthM5State S) :
    ValidAdvKeysPow8 P (cacheAuthAdvKeysM5 P mst).hyb.base.advKeys := by
  intro p hp
  simp only [cacheAuthAdvKeysM5, List.mem_map] at hp
  rcases hp with ⟨⟨_, pk⟩, _, rfl⟩; rfl

theorem cacheAuthAdvKeysM5_eq_self {S : Setup} (P : Primitives) (mst : AuthM5State S)
    (hAdv : ValidAdvKeysPow8 P mst.hyb.base.advKeys) :
    cacheAuthAdvKeysM5 P mst = mst := by
  have hMap : ∀ l : List (Bytes × Bytes), ValidAdvKeysPow8 P l →
      l.map (fun (e : Bytes × Bytes) => (P.pow8 e.2, e.2)) = l := fun l => by
    induction l with
    | nil => intro _; rfl
    | cons e es ih =>
      intro hL; rcases e with ⟨p8, pk⟩
      simp only [List.map_cons, ← hL (p8, pk) List.mem_cons_self, ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))]
  unfold cacheAuthAdvKeysM5; rw [hMap mst.hyb.base.advKeys hAdv]

private theorem isAdvRegistered_cacheM5 (P : Primitives)
    (advKeys : List (Bytes × Bytes)) (pk : Bytes) :
    isAdvRegistered P (advKeys.map (fun (_, pk') => (P.pow8 pk', pk'))) pk =
      isAdvRegistered P advKeys pk := by
  unfold isAdvRegistered; simp [List.any_map, Function.comp_def]

@[simp] theorem koskBundleOk_cacheM5 (P : Primitives)
    (principals : List (Nat × PrincipalEntry))
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (opkEntries : List ((Nat × Nat × Nat) × OpkEntry))
    (advKeys : List (Bytes × Bytes)) (bundle : PreKeyBundleInput) :
    koskBundleOk P principals spkBundles opkEntries
      (advKeys.map (fun (_, pk') => (P.pow8 pk', pk'))) bundle =
      koskBundleOk P principals spkBundles opkEntries advKeys bundle := by
  unfold koskBundleOk
  rw [isAdvRegistered_cacheM5, isAdvRegistered_cacheM5]
  cases bundle.opkB? <;> simp [isAdvRegistered_cacheM5]

@[simp] theorem koskSenderOk_cacheM5 (P : Primitives)
    (principals : List (Nat × PrincipalEntry))
    (advKeys : List (Bytes × Bytes)) (ikAPk : Bytes) :
    koskSenderOk P principals (advKeys.map (fun (_, pk') => (P.pow8 pk', pk'))) ikAPk =
      koskSenderOk P principals advKeys ikAPk := by
  unfold koskSenderOk; rw [isAdvRegistered_cacheM5]

@[expose] def ValidRecvKemRecordsM5 (P : Primitives)
    (recvRecs : List _root_.SignalPqxdh.Security.RecvKemRecord) : Prop :=
  ∀ r ∈ recvRecs, P.kemDecaps r.pqspkSk r.kemCt = some r.kemSs

private theorem hasBadKemShCrRecordsPure_eq_m5 {S : Setup} (P : Primitives)
    (initRecs : List (_root_.SignalPqxdh.Security.InitKemRecord S))
    (recvRecs : List _root_.SignalPqxdh.Security.RecvKemRecord)
    (hValid : ValidRecvKemRecordsM5 P recvRecs) :
    AuthSubHops1to3.hasBadKemShCrRecordsPure initRecs recvRecs =
      _root_.SignalPqxdh.Security.hasBadKemShCrRecords P initRecs recvRecs := by
  unfold AuthSubHops1to3.hasBadKemShCrRecordsPure _root_.SignalPqxdh.Security.hasBadKemShCrRecords
  congr 1; funext i
  induction recvRecs with
  | nil => rfl
  | cons r rs ih =>
    have hr := hValid r List.mem_cons_self
    have hbeq : (P.kemDecaps r.pqspkSk r.kemCt == some i.kemSs) = (r.kemSs == i.kemSs) := by
      rw [hr]; cases h : (r.kemSs == i.kemSs)
      · exact beq_eq_false_iff_ne.mpr (fun heq => (beq_eq_false_iff_ne.mp h) (Option.some.inj heq))
      · exact beq_iff_eq.mpr (congrArg some (beq_iff_eq.mp h))
    simp only [List.any_cons, hbeq, ih (fun r' hr' => hValid r' (List.mem_cons_of_mem _ hr'))]

/-- State-size and KEM-record invariant on `AuthM5State S` for `PrimBaseSpec` simulation. -/
structure ValidAuthM5 (S : Setup) (P : Primitives) (mst : AuthM5State S) : Prop where
  validEc      : ValidEcLists S mst.hyb.base.principals
                   mst.hyb.base.spkBundles
                   mst.hyb.base.opkEntries
                   mst.hyb.base.usedSendSessions
  sess_le      : mst.hyb.base.sessions.length ≤ mst.hyb.base.usedSendSessions.length
  ideal_le     : mst.hyb.idealSessions.length ≤ mst.hyb.base.usedSendSessions.length
  sentOPK_le   : mst.hyb.base.sentOPKEvents.length ≤ mst.hyb.base.usedSendSessions.length
  sentNoOPK_le : mst.hyb.base.sentNoOPKEvents.length ≤ mst.hyb.base.usedSendSessions.length
  validKem     : ValidRecvKemRecordsM5 P mst.hyb.recvKemRecs

theorem validAuthM5_empty (S : Setup) (P : Primitives) (secb : Bool) :
    ValidAuthM5 S P (AuthM5State.empty S secb) :=
  ⟨validEcLists_nil S, le_rfl, le_rfl, le_rfl, le_rfl, fun _ h => by cases h⟩

section ValidAuthM5Ops
variable {S : Setup} {P : Primitives} {mst : AuthM5State S}

theorem ValidAuthM5.sum_lengths_le (h : ValidAuthM5 S P mst) :
    mst.hyb.base.principals.length + mst.hyb.base.spkBundles.length +
    mst.hyb.base.opkEntries.length + mst.hyb.base.usedSendSessions.length ≤ S.N_dh := by
  let st := mst.hyb.base
  let sessPks : List (SessionId S × Bytes) := st.usedSendSessions.map (fun sid => (sid, []))
  have hMap : sessPks.map Prod.fst = st.usedSendSessions := by simp [sessPks, List.map_map, Function.comp_def]
  have hLen := validTaggedPks_length_le
    (validTaggedPks_ecTaggedFromLists S P st.principals st.spkBundles st.opkEntries sessPks (hMap.symm ▸ h.validEc))
  unfold ecTaggedFromLists at hLen; simpa only [sessPks, List.length_append, List.length_map] using hLen

theorem ValidAuthM5.principals_le (h : ValidAuthM5 S P mst) : mst.hyb.base.principals.length ≤ S.N_dh := by have := h.sum_lengths_le; omega
theorem ValidAuthM5.spkBundles_le (h : ValidAuthM5 S P mst) : mst.hyb.base.spkBundles.length ≤ S.N_dh := by have := h.sum_lengths_le; omega
theorem ValidAuthM5.opkEntries_le (h : ValidAuthM5 S P mst) : mst.hyb.base.opkEntries.length ≤ S.N_dh := by have := h.sum_lengths_le; omega
theorem ValidAuthM5.usedSend_le (h : ValidAuthM5 S P mst) : mst.hyb.base.usedSendSessions.length ≤ S.N_dh := by have := h.sum_lengths_le; omega
theorem ValidAuthM5.sessions_le (h : ValidAuthM5 S P mst) : mst.hyb.base.sessions.length ≤ S.N_dh := le_trans h.sess_le h.usedSend_le
theorem ValidAuthM5.idealSessions_le (h : ValidAuthM5 S P mst) : mst.hyb.idealSessions.length ≤ S.N_dh := le_trans h.ideal_le h.usedSend_le
theorem ValidAuthM5.sentOPKEvents_le (h : ValidAuthM5 S P mst) : mst.hyb.base.sentOPKEvents.length ≤ S.N_dh := le_trans h.sentOPK_le h.usedSend_le
theorem ValidAuthM5.sentNoOPKEvents_le (h : ValidAuthM5 S P mst) : mst.hyb.base.sentNoOPKEvents.length ≤ S.N_dh := le_trans h.sentNoOPK_le h.usedSend_le

theorem ValidAuthM5.withCaches (h : ValidAuthM5 S P mst)
    (rc : List (Bytes × DRKey)) (rrc : List ((Bytes × Bytes) × (Bytes × Bytes)))
    (irc : List ((SessionId S × Bytes) × (Bytes × Bytes)))
    (mkc : List ((SessionId S × List.Vector UInt8 32) × MessageKeys)) :
    ValidAuthM5 S P {
      hyb := { mst.hyb with base := { mst.hyb.base with roCache := rc, rootRoCache := rrc } }
      idealRootCache := irc, mkSaltCache := mkc } :=
  ⟨h.validEc, h.sess_le, h.ideal_le, h.sentOPK_le, h.sentNoOPK_le, h.validKem⟩

end ValidAuthM5Ops

private theorem consumeMatchingSentOPK_length_m5 (P : Primitives) (r : RecvdOPKEvent) :
    ∀ (xs : List SentOPKEvent), (consumeMatchingSentOPK P r xs).2.length = xs.length
  | [] => rfl
  | x :: xs => by
    simp only [consumeMatchingSentOPK]; split <;> simp [consumeMatchingSentOPK_length_m5 P r xs]

private theorem consumeMatchingSentNoOPK_length_m5 (P : Primitives) (r : RecvdNoOPKEvent) :
    ∀ (xs : List SentNoOPKEvent), (consumeMatchingSentNoOPK P r xs).2.length = xs.length
  | [] => rfl
  | x :: xs => by
    simp only [consumeMatchingSentNoOPK]; split <;> simp [consumeMatchingSentNoOPK_length_m5 P r xs]

theorem ValidAuthM5.finishSend {S : Setup} {P : Primitives} {mst : AuthM5State S}
    (h : ValidAuthM5 S P mst) (sid : SessionId S)
    (hSid : IsSendSessionId S sid) (hNotUsed : mst.hyb.base.usedSendSessions.contains sid = false)
    (uEntry : PrincipalEntry) (peerPrincipal? : Option (Nat × PrincipalEntry))
    (isFreshPeer isIdealSend : Bool) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (ekASk ekAPk ss kemCt ephASk ephAPk : Bytes) (spkHon opkHon pqspkHon : Bool)
    (drKey : DRKey) (rk1 ck1_0 mkSeed ck1_1 : Bytes) (spqrSalt? : Option Bytes)
    (pqRatchetMsg : Bytes) (deriveMessageKeys : MessageKeys) (ad aeadCt msgPlain : Bytes)
    (roCache' : List (Bytes × DRKey))
    (rootRoCache' : List ((Bytes × Bytes) × (Bytes × Bytes))) :
    ValidAuthM5 S P
      (finishAuthM5Send P sid uEntry peerPrincipal? isFreshPeer isIdealSend bundle m0 m1
        ekASk ekAPk ss kemCt ephASk ephAPk spkHon opkHon pqspkHon drKey rk1 ck1_0 mkSeed ck1_1
        spqrSalt? pqRatchetMsg deriveMessageKeys ad aeadCt msgPlain roCache' rootRoCache' mst).2 := by
  have hFresh : mst.hyb.base.usedSendSessions.any (fun s => s == sid) = false := by
    rw [List.any_eq_false]; intro s hs hEq
    have hC := List.contains_iff_mem.mpr (beq_iff_eq.mp hEq ▸ hs)
    rw [hNotUsed] at hC; cases hC
  have hEc' : ValidEcLists S mst.hyb.base.principals mst.hyb.base.spkBundles
      mst.hyb.base.opkEntries (sid :: mst.hyb.base.usedSendSessions) :=
    ⟨h.validEc.1, h.validEc.2.1, h.validEc.2.2.1,
     (validSessionIds_cons S sid mst.hyb.base.usedSendSessions hSid h.validEc.2.2.2 hFresh).1⟩
  unfold finishAuthM5Send; dsimp only
  cases peerPrincipal?.isSome <;>
  · refine ⟨hEc', Nat.succ_le_succ h.sess_le, ?_, ?_, ?_, h.validKem⟩
    · cases isIdealSend <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
      · exact Nat.le_succ_of_le h.ideal_le
      · exact Nat.succ_le_succ h.ideal_le
    · cases peerPrincipal? <;> cases bundle.opkB? <;> dsimp only
      all_goals first | exact Nat.le_succ_of_le h.sentOPK_le | exact Nat.succ_le_succ h.sentOPK_le
    · cases peerPrincipal? <;> cases bundle.opkB? <;> dsimp only
      all_goals first | exact Nat.le_succ_of_le h.sentNoOPK_le | exact Nat.succ_le_succ h.sentNoOPK_le

/-! ## `PrimBaseSpec` finalization for `AuthM5State S` -/

@[expose] def finalizeAuthM5Prim (S : Setup) (checkAuth : Bool) (secb b' : Bool)
    (mst : AuthM5State S) : OracleComp PrimBaseSpec Bool := do
  let ecPks ← AuthSubHops1to3.allHonestEcPksAuthPrim S mst.hyb.base
  if hasDuplicateBytes ecPks || hasBadSigAuth mst.hyb ||
     hasKemPkCollisionAuth mst.hyb ||
     AuthSubHops1to3.hasBadKemShCrRecordsPure mst.hyb.initKemRecs mst.hyb.recvKemRecs then
    embedUnif ($ᵗ Bool)
  else if checkAuth && mst.hyb.base.hasWonAuth then
    return true
  else if !AuthSubHops1to3.allChallengedCleanPure mst.hyb.base then
    embedUnif ($ᵗ Bool)
  else
    return (b' == secb)

theorem primBounded_finalizeAuthM5Prim (S : Setup) (checkAuth secb b' : Bool)
    (mst : AuthM5State S) :
    PrimBounded (finalizeAuthM5Prim S checkAuth secb b' mst) (S.N_dh * 5) := by
  unfold finalizeAuthM5Prim
  refine primBounded_bind_le 0 (primBounded_allHonestEcPksAuthPrim_m5 S mst.hyb.base) (fun _ => ?_)
  split_ifs <;> first | exact primBounded_embedUnif ($ᵗ Bool) 0 | exact primBounded_pure'

private theorem allChallengedCleanAux_m5 {S : Setup} (P : Primitives)
    (principals : List (Nat × PrincipalEntry)) (sessions : List (AuthInitiatorEntry S))
    (hNoSig : sessions.any (fun s => s.fresh && (!s.spkHonest || !s.pqspkHonest)) = false) :
    sessions.all (fun s => !s.challenged || (s.fresh && s.pqspkHonest)) =
      sessions.all (fun s => !s.challenged || authInitCorruptionClause P true principals s) := by
  induction sessions with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at hNoSig
    simp only [List.all_cons, ih hNoSig.2]; congr 2
    unfold authInitCorruptionClause
    cases hf : s.fresh <;> cases hp : s.pqspkHonest <;> simp_all

theorem simulateQ_finalizeAuthM5Prim (S : Setup) (P : Primitives)
    (checkAuth secb b' : Bool) (mst : AuthM5State S) (hV : ValidAuthM5 S P mst) :
    simulateQ (primBaseImpl P) (finalizeAuthM5Prim S checkAuth secb b' mst) =
      finalizeAuthM5 S P checkAuth secb b' mst := by
  unfold finalizeAuthM5Prim finalizeAuthM5
  rw [simulateQ_bind,
    simulateQ_allHonestEcPksAuthPrim_m5 S P mst.hyb hV.principals_le hV.spkBundles_le
      hV.opkEntries_le hV.sessions_le,
    pure_bind, hasBadKemShCrRecordsPure_eq_m5 P mst.hyb.initKemRecs mst.hyb.recvKemRecs hV.validKem]
  have hEc : hasDuplicateBytes (allHonestEcPksAuth P mst.hyb) = hasEcPkCollisionAuth P mst.hyb := rfl
  have hKem : _root_.SignalPqxdh.Security.hasBadKemShCrRecords P mst.hyb.initKemRecs mst.hyb.recvKemRecs =
      hasBadKemShCrAuth P mst.hyb := rfl
  rw [hEc, hKem]; dsimp only
  by_cases hBad : (hasEcPkCollisionAuth P mst.hyb || hasBadSigAuth mst.hyb ||
                   hasKemPkCollisionAuth mst.hyb || hasBadKemShCrAuth P mst.hyb) = true
  · simp only [hBad, ↓reduceIte, simulateQ_embedUnif]
  · have hBadF := Bool.eq_false_iff.mpr hBad
    have hNoSig : hasBadSigAuth mst.hyb = false := by
      revert hBadF
      cases hasEcPkCollisionAuth P mst.hyb <;> cases hasBadSigAuth mst.hyb <;> simp
    rw [← allChallengedCleanAux_m5 P mst.hyb.base.principals mst.hyb.base.sessions hNoSig]
    simp only [hBadF, Bool.false_eq_true, ↓reduceIte]
    cases checkAuth && mst.hyb.base.hasWonAuth
    · simp only [Bool.false_eq_true, ↓reduceIte, allChallengedCleanPure]
      by_cases hC : (!mst.hyb.base.sessions.all fun s => !s.challenged || s.fresh && s.pqspkHonest) = true
      · simp only [hC, ↓reduceIte, simulateQ_embedUnif]
      · simp only [hC, Bool.false_eq_true, ↓reduceIte, simulateQ_pure]
    · rfl

/-! ## One-key `stepAuthM5OtherPrim` -/

@[expose] def stepAuthM5OtherPrim (checkAuth : Bool) (S : Setup) (q : AuthQuery S)
    (mst : AuthM5State S) : OracleComp PrimBaseSpec (AuthResponse × AuthM5State S) := do
  let st := mst.hyb.base
  if checkAuth && st.hasWonAuth then
    return (.noneResp, mst)
  else
  match q with
  | .initPrin u =>
    if st.principals.any (fun (idx, _) => idx == u.val) then
      return (.noneResp, mst)
    else
      let secIKA0 ← embedUnif sampleScalar32
      let ikAPk ← primQ (.x25519Base secIKA0)
      let entry : PrincipalEntry := {
        secIKA0    := secIKA0
        ikAPk      := ikAPk
        secIKAsign := secIKA0
        ikSignPk   := ikAPk
        corrupted  := false
      }
      return (.initPrinResp ikAPk ikAPk,
        { mst with hyb := { mst.hyb with base := { st with principals := (u.val, entry) :: st.principals } } })
  | .corruptIK u =>
    match st.principals.find? (fun (idx, _) => idx == u.val) with
    | none => return (.noneResp, mst)
    | some (_, entry) =>
      let principals' := st.principals.map (fun (idx, e) =>
        if idx == u.val then (idx, { e with corrupted := true }) else (idx, e))
      return (.corrResp entry.secIKA0 entry.secIKAsign,
        { mst with hyb := { mst.hyb with base := { st with principals := principals' } } })
  | .genSPK u j =>
    if st.spkBundles.any (fun (k, _) => k == (u.val, j.val)) then
      return (.noneResp, mst)
    else
      match st.principals.find? (fun (idx, _) => idx == u.val) with
      | none => return (.noneResp, mst)
      | some (_, uEntry) =>
        let spkSk ← embedUnif sampleScalar32
        let spkPk ← primQ (.x25519Base spkSk)
        let rSpk ← embedUnif sampleRandom64
        let spkSig ← primQ (.sigSign uEntry.secIKAsign (encodeEC spkPk) rSpk)
        let (pqspkPk, pqspkSk) ← sampleKemKeyGenPrim
        let rPq ← embedUnif sampleRandom64
        let pqspkSig ← primQ (.sigSign uEntry.secIKAsign (encodeKEM pqspkPk) rPq)
        let bEntry : SpkBundleEntry := {
          spkSk := spkSk, spkPk := spkPk, spkSig := spkSig,
          pqspkSk := pqspkSk, pqspkPk := pqspkPk, pqspkSig := pqspkSig
        }
        let bundleOut : PreKeyBundleInput := {
          ikB := uEntry.ikAPk, spkId := UInt32.ofNat j.val, spkB := spkPk, spkSig := spkSig,
          opkB? := none, pqspkId := UInt32.ofNat j.val, pqspkB := pqspkPk, pqspkSig := pqspkSig
        }
        return (.bundleResp bundleOut,
          { mst with hyb := { mst.hyb with base := { st with spkBundles := ((u.val, j.val), bEntry) :: st.spkBundles } } })
  | .genOPK u j o =>
    if st.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val)) then
      return (.noneResp, mst)
    else
      let opkSk ← embedUnif sampleScalar32
      let opkPk ← primQ (.x25519Base opkSk)
      let oEntry : OpkEntry := { opkSk := opkSk, opkPk := opkPk, consumed := false }
      return (.pkResp opkPk,
        { mst with hyb := { mst.hyb with base := { st with opkEntries := ((u.val, j.val, o.val), oEntry) :: st.opkEntries } } })
  | .registerKey sk =>
    if sk.length != 32 then
      return (.noneResp, mst)
    else
      let pk ← primQ (.x25519Base sk)
      let p8 ← primQ (.pow8 pk)
      return (.pkResp pk,
        { mst with hyb := { mst.hyb with base := { st with advKeys := (p8, pk) :: st.advKeys } } })
  | .roQuery secrets =>
    let (dk, roCache') ← embedUnif (AuthSubHops1to3.evalHkdfRoPure st.roCache secrets)
    return (.drKeyResp dk,
      { mst with hyb := { mst.hyb with base := { st with roCache := roCache' } } })
  | .roRootQuery rk dh =>
    let (out, rootRoCache') ← embedUnif (AuthSubHops1to3.evalRootKdfRoPure st.rootRoCache rk dh)
    return (.rootKdfResp out.1 out.2,
      { mst with hyb := { mst.hyb with base := { st with rootRoCache := rootRoCache' } } })
  | .revealDhSecrets => return (.noneResp, mst)
  | .sendOPK _ _ _ _ _ => return (.noneResp, mst)
  | .sendNoOPK _ _ _ _ _ => return (.noneResp, mst)
  | .recvOPK _ _ _ _ => return (.noneResp, mst)
  | .recvNoOPK _ _ _ _ => return (.noneResp, mst)

theorem primBounded_stepAuthM5OtherPrim (checkAuth : Bool) (S : Setup) (q : AuthQuery S)
    (mst : AuthM5State S) :
    PrimBounded (stepAuthM5OtherPrim checkAuth S q mst) 4 := by
  unfold stepAuthM5OtherPrim; dsimp only
  split; · exact primBounded_pure'
  cases q with
  | initPrin _ | genOPK _ _ _ =>
    dsimp only; split; · exact primBounded_pure'
    exact primBounded_unif_step fun _ => primBounded_primQ_step (fun _ => primBounded_pure')
  | corruptIK _ =>
    dsimp only; cases mst.hyb.base.principals.find? _ <;> exact primBounded_pure'
  | genSPK u _ =>
    dsimp only; split; · exact primBounded_pure'
    cases mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
    | none => exact primBounded_pure'
    | some _ =>
      exact primBounded_unif_step fun _ => primBounded_primQ_step (fun _ =>
        primBounded_unif_step fun _ => primBounded_primQ_step (fun _ =>
          primBounded_bind_le 1 primBounded_sampleKemKeyGenPrim (fun _ =>
            primBounded_unif_step fun _ => primBounded_primQ_step (fun _ => primBounded_pure'))
            (by omega)))
  | registerKey _ =>
    dsimp only; split; · exact primBounded_pure'
    exact primBounded_primQ_step (fun _ => primBounded_primQ_step (fun _ => primBounded_pure'))
  | roQuery _ | roRootQuery _ _ =>
    dsimp only; exact primBounded_unif_step fun _ => primBounded_pure'
  | revealDhSecrets | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ =>
    exact primBounded_pure'

theorem simulateQ_stepAuthM5OtherPrim {S : Setup} (checkAuth : Bool) (P : Primitives)
    (stage : AuthM5Stage) (q : AuthQuery S) (mst : AuthM5State S)
    (hOther : ¬ isAuthSendQuery (.inr q) ∧ ¬ isAuthRecvQuery (.inr q)) :
    simulateQ (primBaseImpl P) (stepAuthM5OtherPrim checkAuth S q (cacheAuthAdvKeysM5 P mst)) =
      Prod.map id (cacheAuthAdvKeysM5 P) <$> authM5Step stage checkAuth S P q mst := by
  unfold stepAuthM5OtherPrim authM5Step
  cases hWon : (checkAuth && mst.hyb.base.hasWonAuth)
  · dsimp only [cacheAuthAdvKeysM5]; simp only [hWon, Bool.false_eq_true, ↓reduceIte]
    cases q with
    | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ => exact False.elim (hOther.1 trivial)
    | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => exact False.elim (hOther.2 trivial)
    | registerKey sk =>
      unfold pqxdhAuthImpl1KeyG registerAdvKey; dsimp only
      rw [StateT.run_bind, StateT.run_get, pure_bind]
      cases (sk.length != 32) <;>
        (simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_bind, simulateQ_pure, StateT.run_bind,
          StateT.run_set, StateT.run_pure, map_eq_bind_pure_comp, pure_bind]; rfl)
    | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _
    | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
      unfold pqxdhAuthImpl1KeyG evalHkdfOrRo evalRootKdfOrRo
        AuthSubHops1to3.evalHkdfRoPure AuthSubHops1to3.evalRootKdfRoPure
      dsimp only; rw [StateT.run_bind, StateT.run_get, pure_bind]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      repeat' (first | split_ifs | split)
      all_goals (simp_all [simulateQ_embedUnif, simulateQ_sampleKemKeyGenPrim, StateT.run_set,
        map_eq_bind_pure_comp, cacheAuthAdvKeysM5]; try rfl)
  · simp [hWon, cacheAuthAdvKeysM5]

/-- Support postconditions of non-send, non-receive `pqxdhAuthImpl1KeyG true checkAuth`. -/
structure OtherQueryStepM5 (S : Setup) (P : Primitives) (q : AuthQuery S) (st st' : AuthState S) : Prop where
  sessions    : st'.sessions = st.sessions
  hasWonAuth  : st'.hasWonAuth = st.hasWonAuth
  seenKyber   : st'.seenKyberBaseKeys = st.seenKyberBaseKeys
  sentOPK     : st'.sentOPKEvents = st.sentOPKEvents
  sentNoOPK   : st'.sentNoOPKEvents = st.sentNoOPKEvents
  usedSend    : st'.usedSendSessions = st.usedSendSessions
  principals  : st'.principals = st.principals ∨
    (∃ (u : Fin S.N_id), ∃ e sk, q = .initPrin u ∧ st'.principals = (u.val, e) :: st.principals ∧
      e.ikAPk = P.x25519Base sk ∧ st.principals.any (fun (idx, _) => idx == u.val) = false) ∨
    (∃ (u : Fin S.N_id), q = .corruptIK u ∧ st'.principals = st.principals.map (fun (idx, e) =>
      if idx == u.val then (idx, { e with corrupted := true }) else (idx, e)))
  spkBundles  : st'.spkBundles = st.spkBundles ∨
    (∃ (u : Fin S.N_id) (j : Fin S.N_recv), ∃ b, q = .genSPK u j ∧
      st'.spkBundles = ((u.val, j.val), b) :: st.spkBundles ∧ b.spkSk.length = 32 ∧
      b.spkPk = P.x25519Base b.spkSk ∧ st.spkBundles.any (fun (k, _) => k == (u.val, j.val)) = false)
  opkEntries  : st'.opkEntries = st.opkEntries ∨
    (∃ (u : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk), ∃ e, q = .genOPK u j o ∧
      st'.opkEntries = ((u.val, j.val, o.val), e) :: st.opkEntries ∧
      st.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val)) = false)
  rootRoCache : st'.rootRoCache = st.rootRoCache ∨
    (isAuthRoRootQuery (.inr q) ∧ ∃ e, st'.rootRoCache = e :: st.rootRoCache)

theorem OtherQueryStepM5.refl {S : Setup} {P : Primitives} {q : AuthQuery S} {st : AuthState S} :
    OtherQueryStepM5 S P q st st :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl⟩

theorem pqxdhAuthImpl1KeyG_other_support_m5 {S : Setup} (checkAuth : Bool) (P : Primitives)
    {q : AuthQuery S} (hOther : ¬ isAuthSendQuery (.inr q) ∧ ¬ isAuthRecvQuery (.inr q))
    {st : AuthState S} {p : AuthResponse × AuthState S}
    (hp : p ∈ support ((pqxdhAuthImpl1KeyG true checkAuth S P q).run st)) :
    OtherQueryStepM5 S P q st p.2 := by
  unfold pqxdhAuthImpl1KeyG at hp; rw [StateT.run_bind, StateT.run_get, pure_bind] at hp
  cases q with
  | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ => exact False.elim (hOther.1 trivial)
  | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => exact False.elim (hOther.2 trivial)
  | initPrin u =>
    dsimp only at hp; split at hp; · simp at hp; rw [hp]; exact .refl
    next hA =>
    simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure,
      pure_bind, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hp
    rcases hp with ⟨⟨sk, _⟩, _, hEq⟩; rw [(Prod.mk.inj hEq).2]
    exact { OtherQueryStepM5.refl with
      principals := Or.inr (Or.inl ⟨u, _, sk, rfl, rfl, rfl, Bool.eq_false_iff.mpr hA⟩) }
  | corruptIK u =>
    dsimp only at hp
    cases hF : st.principals.find? (fun (idx, _) => idx == u.val) <;> rw [hF] at hp
    · simp at hp; rw [hp]; exact .refl
    · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hp
      rw [(Prod.mk.inj hp).2]
      exact { OtherQueryStepM5.refl with principals := Or.inr (Or.inr ⟨u, rfl, rfl⟩) }
  | genSPK u j =>
    dsimp only at hp; split at hp; · simp at hp; rw [hp]; exact .refl
    next hA =>
    cases hF : st.principals.find? (fun (idx, _) => idx == u.val) <;> rw [hF] at hp
    · simp at hp; rw [hp]; exact .refl
    · simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure,
        pure_bind, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hp
      rcases hp with ⟨_, ⟨spkSk, hSpk, rfl⟩, _, _, _, _, _, _, hEq⟩; rw [(Prod.mk.inj hEq).2]
      have hLen : spkSk.length = 32 := by
        unfold sampleScalar32 sampleBytes32 at hSpk
        simp only [map_eq_bind_pure_comp, MonadAttach.mem_support_bind, Function.comp_apply,
          support_pure, Set.mem_singleton_iff] at hSpk
        rcases hSpk with ⟨_, _, rfl⟩; simp [word256ToBytes]
      exact { OtherQueryStepM5.refl with
        spkBundles := Or.inr ⟨u, j, _, rfl, rfl, hLen, rfl, Bool.eq_false_iff.mpr hA⟩ }
  | genOPK u j o =>
    dsimp only at hp; split at hp; · simp at hp; rw [hp]; exact .refl
    next hA =>
    simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure,
      pure_bind, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hp
    rcases hp with ⟨_, _, hEq⟩; rw [(Prod.mk.inj hEq).2]
    exact { OtherQueryStepM5.refl with
      opkEntries := Or.inr ⟨u, j, o, _, rfl, rfl, Bool.eq_false_iff.mpr hA⟩ }
  | roRootQuery rk dh =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
      monadLift_self, StateT.run_set, StateT.run_pure, pure_bind, MonadAttach.mem_support_bind,
      support_pure, Set.mem_singleton_iff] at hp
    rcases hp with ⟨_, ⟨y, hRt, rfl⟩, hEq⟩; rw [hEq]
    refine { OtherQueryStepM5.refl with rootRoCache := ?_ }
    unfold evalRootKdfOrRo at hRt; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hRt
    cases hF : st.rootRoCache.find? (fun (inp, _) => inp == (rk, dh)) <;> rw [hF] at hRt
    · simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hRt
      rcases hRt with ⟨_, _, _, _, rfl⟩; exact Or.inr ⟨trivial, _, rfl⟩
    · simp only [support_pure, Set.mem_singleton_iff] at hRt; rw [hRt]; exact Or.inl rfl
  | registerKey _ =>
    dsimp only at hp
    cases hR : registerAdvKey P st.advKeys _ <;> rw [hR] at hp
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp; rw [hp]; exact .refl
    · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hp
      rw [hp]; exact { OtherQueryStepM5.refl with sessions := rfl }
  | roQuery _ =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
      monadLift_self, StateT.run_set, StateT.run_pure, pure_bind, MonadAttach.mem_support_bind,
      support_pure, Set.mem_singleton_iff] at hp
    rcases hp with ⟨_, ⟨_, _, rfl⟩, hEq⟩; rw [hEq]; exact { OtherQueryStepM5.refl with sessions := rfl }
  | revealDhSecrets =>
    simp at hp; rw [hp]; exact .refl

/-- Combined support specification for non-send, non-receive `authM5Step` queries. -/
theorem authM5Step_other_support_spec {S : Setup} (stage : AuthM5Stage)
    (checkAuth : Bool) (P : Primitives) (q : AuthQuery S) (mst : AuthM5State S)
    (hOther : ¬ isAuthSendQuery (.inr q) ∧ ¬ isAuthRecvQuery (.inr q)) :
    ∀ x ∈ support (authM5Step stage checkAuth S P q mst),
      (ValidAuthM5 S P mst → ValidAuthM5 S P x.2) ∧
      (∀ e ∈ x.2.hyb.base.principals,
        (∃ sk, e.2.ikAPk = P.x25519Base sk) ∨
        (∃ e0 ∈ mst.hyb.base.principals, e.2.ikAPk = e0.2.ikAPk)) ∧
      x.2.hyb.base.usedSendSessions = mst.hyb.base.usedSendSessions ∧
      x.2.hyb.idealSessions = mst.hyb.idealSessions ∧
      x.2.mkSaltCache = mst.mkSaltCache := by
  intro x hx
  cases hWon : (checkAuth && mst.hyb.base.hasWonAuth)
  · have hEq : authM5Step stage checkAuth S P q mst =
        (pqxdhAuthImpl1KeyG true checkAuth S P q).run mst.hyb.base >>= fun (resp, st') =>
          pure (resp, { mst with hyb := { mst.hyb with base := st' } }) := by
      unfold authM5Step; simp only [hWon, Bool.false_eq_true, ↓reduceIte]
      cases q with
      | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ => exact False.elim (hOther.1 trivial)
      | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => exact False.elim (hOther.2 trivial)
      | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
      | roQuery _ | roRootQuery _ _ | revealDhSecrets => rfl
    rw [hEq, MonadAttach.mem_support_bind] at hx
    rcases hx with ⟨⟨_, st'⟩, hq, hEqX⟩; simp only [support_pure, Set.mem_singleton_iff] at hEqX; subst hEqX
    have hO := pqxdhAuthImpl1KeyG_other_support_m5 checkAuth P hOther hq
    refine ⟨fun hV => ⟨⟨?_, ?_, ?_, hO.usedSend ▸ hV.validEc.2.2.2⟩,
      by dsimp only; rw [hO.sessions, hO.usedSend]; exact hV.sess_le,
      by dsimp only; rw [hO.usedSend]; exact hV.ideal_le,
      by dsimp only; rw [hO.sentOPK, hO.usedSend]; exact hV.sentOPK_le,
      by dsimp only; rw [hO.sentNoOPK, hO.usedSend]; exact hV.sentNoOPK_le, hV.validKem⟩,
      ?_, hO.usedSend, rfl, rfl⟩
    · rcases hO.principals with h | ⟨u, e, _, _, h, _, hA⟩ | ⟨u, _, h⟩
      · exact h ▸ hV.validEc.1
      · exact h ▸ (validPrincipals_cons S u e _ hV.validEc.1 hA).1
      · exact h ▸ (validPrincipals_map_corrupted S P u.val _ hV.validEc.1).1
    · rcases hO.spkBundles with h | ⟨u, j, b, _, h, _, _, hA⟩
      · exact h ▸ hV.validEc.2.1
      · exact h ▸ (validSpkBundles_cons S u j b _ hV.validEc.2.1 hA).1
    · rcases hO.opkEntries with h | ⟨u, j, o, e, _, h, hA⟩
      · exact h ▸ hV.validEc.2.2.1
      · exact h ▸ (validOpkEntries_cons S u j o e _ hV.validEc.2.2.1 hA).1
    · rcases hO.principals with h | ⟨_, _, sk, _, h, hSk, _⟩ | ⟨_, _, h⟩ <;> rw [h]
      · exact fun e he => Or.inr ⟨e, he, rfl⟩
      · exact fun e he => (List.mem_cons.mp he).elim (fun hE => Or.inl ⟨sk, hE ▸ hSk⟩) (fun hE => Or.inr ⟨e, hE, rfl⟩)
      · intro e he; rcases List.mem_map.mp he with ⟨⟨i0, e0⟩, he0, rfl⟩; exact Or.inr ⟨(i0, e0), he0, by dsimp only; split_ifs <;> rfl⟩
  · unfold authM5Step at hx; simp only [hWon, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hx
    rw [hx]; exact ⟨id, fun e he => Or.inr ⟨e, he, rfl⟩, rfl, rfl, rfl⟩

theorem authM5Step_recv_support_base {S : Setup} (stage : AuthM5Stage) (checkAuth : Bool)
    (P : Primitives) {q : AuthQuery S} (hRecv : isAuthRecvQuery (.inr q)) (mst : AuthM5State S)
    {x : AuthResponse × AuthM5State S} (hx : x ∈ support (authM5Step stage checkAuth S P q mst)) :
    x.2.hyb.base.sessions = mst.hyb.base.sessions ∧
    x.2.hyb.base.spkBundles = mst.hyb.base.spkBundles ∧
    x.2.hyb.base.principals = mst.hyb.base.principals ∧
    x.2.hyb.idealSessions = mst.hyb.idealSessions := by
  unfold authM5Step at hx; dsimp only at hx
  split at hx; · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨rfl, rfl, rfl, rfl⟩
  cases q with
  | recvOPK k j o msg | recvNoOPK k j o msg =>
    dsimp only at hx
    repeat (split at hx; · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨rfl, rfl, rfl, rfl⟩)
    cases h1 : mst.hyb.base.principals.find? _ <;> rw [h1] at hx; · simp at hx; subst hx; exact ⟨rfl, rfl, rfl, rfl⟩
    cases h2 : mst.hyb.base.spkBundles.find? _ <;> rw [h2] at hx; · simp at hx; subst hx; exact ⟨rfl, rfl, rfl, rfl⟩
    try (cases h3 : mst.hyb.base.opkEntries.find? _ <;> rw [h3] at hx; · simp at hx; subst hx; exact ⟨rfl, rfl, rfl, rfl⟩)
    dsimp only at hx
    repeat (split at hx; · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨rfl, rfl, rfl, rfl⟩)
    cases h4 : P.kemDecaps _ _ <;> rw [h4] at hx; · simp at hx; subst hx; exact ⟨rfl, rfl, rfl, rfl⟩
    simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
    rcases hx with ⟨⟨res?, _, _, _, _⟩, _, rfl⟩
    try unfold finishAuthM5RecvOPK
    try unfold finishAuthM5RecvNoOPK
    dsimp only
    cases res? with
    | none => exact ⟨rfl, rfl, rfl, rfl⟩
    | some _ => cases findHonestPrincipal P mst.hyb.base.principals msg.hdr.ikAPk with
      | none => exact ⟨rfl, rfl, rfl, rfl⟩ | some _ => dsimp only; split <;> exact ⟨rfl, rfl, rfl, rfl⟩
  | _ => exact False.elim hRecv

theorem authM5Step_other_preserves_valid {S : Setup} (stage : AuthM5Stage)
    (checkAuth : Bool) (P : Primitives) (q : AuthQuery S) (mst : AuthM5State S)
    (hOther : ¬ isAuthSendQuery (.inr q) ∧ ¬ isAuthRecvQuery (.inr q))
    (hV : ValidAuthM5 S P mst) :
    ∀ x ∈ support (authM5Step stage checkAuth S P q mst), ValidAuthM5 S P x.2 :=
  fun x hx => (authM5Step_other_support_spec stage checkAuth P q mst hOther x hx).1 hV

/-- Commutation of non-send, non-receive `authM5Step` with `advKeys` caching plus arbitrary
    `idealSessions` and `mkSaltCache` transformations. -/
theorem authM5Step_other_map_ideal_adv {S : Setup}
    (P : Primitives) (fId : IdealAuthSession S → IdealAuthSession S)
    (fMkc : List ((SessionId S × List.Vector UInt8 32) × MessageKeys) →
      List ((SessionId S × List.Vector UInt8 32) × MessageKeys))
    (q : AuthQuery S) (mst : AuthM5State S)
    (hOther : ¬ isAuthSendQuery (.inr q) ∧ ¬ isAuthRecvQuery (.inr q)) :
    let mapSt : AuthM5State S → AuthM5State S := fun m =>
      let mC := cacheAuthAdvKeysM5 P m
      { mC with hyb := { mC.hyb with idealSessions := mC.hyb.idealSessions.map fId },
                mkSaltCache := fMkc mC.mkSaltCache }
    Prod.map id (cacheAuthAdvKeysM5 P) <$> authM5Step .g4_fn false S P q (mapSt mst) =
      Prod.map id mapSt <$> authM5Step .g4_fn false S P q mst := by
  intro mapSt
  cases q with
  | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ => exact False.elim (hOther.1 trivial)
  | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => exact False.elim (hOther.2 trivial)
  | registerKey sk =>
    dsimp only [mapSt]
    unfold authM5Step pqxdhAuthImpl1KeyG registerAdvKey cacheAuthAdvKeysM5
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind]
    cases (sk.length != 32) <;>
      simp [StateT.run_set]
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _
  | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
    dsimp only [mapSt]
    unfold authM5Step pqxdhAuthImpl1KeyG cacheAuthAdvKeysM5
    simp only [Bool.false_and, Bool.false_eq_true, Bool.not_true, ↓reduceIte,
      StateT.run_bind, StateT.run_get, StateT.run_monadLift, monadLift_self, StateT.run_set,
      StateT.run_pure, map_bind, map_pure, bind_assoc, pure_bind]
    repeat' (first | split_ifs | split)
    all_goals (
      try simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
        StateT.run_pure, bind_assoc, pure_bind]
      repeat' (refine bind_congr fun _ => ?_)
      simp)

/-! ## `PrimBaseSpec` prepare and finish for M5 `recvOPK` / `recvNoOPK` (persisted caches) -/

inductive AuthM5RecvTag (S : Setup) where
  | opk (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk)
        (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (oEntry : OpkEntry)
        (usedTriples' : List (Nat × KeyId × KeyId × Bytes)) (msg : PreKeyMsg)
        (hstDec : AuthHybridState S)
  | noOpk (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk)
          (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry)
          (usedTriples' : List (Nat × KeyId × KeyId × Bytes)) (msg : PreKeyMsg)
          (hstDec : AuthHybridState S)

@[expose] def AuthM5RecvTag.hstDec {S : Setup} : AuthM5RecvTag S → AuthHybridState S
  | .opk _ _ _ _ _ _ _ _ hstDec => hstDec
  | .noOpk _ _ _ _ _ _ _ hstDec => hstDec

@[expose] def AuthM5RecvTag.mapHst {S : Setup} (f : AuthHybridState S → AuthHybridState S) :
    AuthM5RecvTag S → AuthM5RecvTag S
  | .opk k j o kE bE oE ut msg h => .opk k j o kE bE oE ut msg (f h)
  | .noOpk k j l kE bE ut msg h => .noOpk k j l kE bE ut msg (f h)

@[expose] def AuthM5RecvTag.finishPure {S : Setup} (checkAuth : Bool) (P : Primitives) :
    AuthM5RecvTag S → AuthM5RecvScheduleRes S → AuthResponse × AuthM5State S
  | .opk k j o kE bE oE ut msg hstDec, res =>
    finishAuthM5RecvOPK checkAuth P k j o kE bE oE ut msg hstDec res
  | .noOpk k j l kE bE ut msg hstDec, res =>
    finishAuthM5RecvNoOPK checkAuth P k j l kE bE ut msg hstDec res

@[expose] def AuthM5RecvTag.finishPrim {S : Setup} (checkAuth : Bool)
    (tag : AuthM5RecvTag S) (schedRes : AuthM5RecvScheduleRes S) :
    OracleComp PrimBaseSpec (AuthResponse × AuthM5State S) := do
  let (res?, roCache', rootRoCache', idealRootCache', mkSaltCache') := schedRes
  match tag with
  | .opk k j o kEntry bEntry oEntry usedTriples' msg hstDec =>
    let st := hstDec.base
    match res? with
    | none =>
      return (.noneResp,
        { hyb := { hstDec with base := { st with roCache := roCache', rootRoCache := rootRoCache' } }
          idealRootCache := idealRootCache'
          mkSaltCache := mkSaltCache' })
    | some (drKey, rk1, ck1_1, pt) =>
      let opkEntries' := st.opkEntries.map (fun (idx, e) =>
        if idx == (k.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e))
      match ← findHonestPrincipalPrim S st.principals msg.hdr.ikAPk with
      | some (_, senderEntry) =>
        if !senderEntry.corrupted then
          let recvEv : RecvdOPKEvent := {
            bCorr := kEntry.corrupted, a0 := msg.hdr.ikAPk, b0 := kEntry.ikAPk,
            sb := bEntry.spkPk, ob := oEntry.opkPk, a1 := msg.hdr.ekAPk,
            pk1 := bEntry.pqspkPk, ct := msg.hdr.kemCt, m := pt
          }
          let (matchedOk, sentOPK') ←
            consumeFirstMPrim (matchSentOPKPrim recvEv) (fun s => { s with matched := true })
              (st.sentOPKEvents.take S.N_dh)
          let wonAuth' := st.hasWonAuth || (checkAuth && !matchedOk)
          return (.recvHonestResp,
            { hyb := { hstDec with
                base := { st with
                  hasWonAuth := wonAuth', opkEntries := opkEntries',
                  usedRecvOPK := (k.val, j.val, o.val) :: st.usedRecvOPK,
                  seenKyberBaseKeys := usedTriples', sentOPKEvents := sentOPK',
                  recvdOPKEvents := recvEv :: st.recvdOPKEvents,
                  roCache := roCache', rootRoCache := rootRoCache' } }
              idealRootCache := idealRootCache', mkSaltCache := mkSaltCache' })
        else
          return (.recvHonestResp,
            { hyb := { hstDec with
                base := { st with
                  opkEntries := opkEntries',
                  usedRecvOPK := (k.val, j.val, o.val) :: st.usedRecvOPK,
                  seenKyberBaseKeys := usedTriples',
                  roCache := roCache', rootRoCache := rootRoCache' } }
              idealRootCache := idealRootCache', mkSaltCache := mkSaltCache' })
      | none =>
        return (.recvUnfreshResp drKey rk1 ck1_1 pt,
          { hyb := { hstDec with
              base := { st with
                opkEntries := opkEntries',
                usedRecvOPK := (k.val, j.val, o.val) :: st.usedRecvOPK,
                seenKyberBaseKeys := usedTriples',
                roCache := roCache', rootRoCache := rootRoCache' } }
            idealRootCache := idealRootCache', mkSaltCache := mkSaltCache' })
  | .noOpk k j l kEntry bEntry usedTriples' msg hstDec =>
    let st := hstDec.base
    match res? with
    | none =>
      return (.noneResp,
        { hyb := { hstDec with base := { st with roCache := roCache', rootRoCache := rootRoCache' } }
          idealRootCache := idealRootCache'
          mkSaltCache := mkSaltCache' })
    | some (drKey, rk1, ck1_1, pt) =>
      match ← findHonestPrincipalPrim S st.principals msg.hdr.ikAPk with
      | some (_, senderEntry) =>
        if !senderEntry.corrupted then
          let recvEv : RecvdNoOPKEvent := {
            bCorr := kEntry.corrupted, a0 := msg.hdr.ikAPk, b0 := kEntry.ikAPk,
            sb := bEntry.spkPk, a1 := msg.hdr.ekAPk,
            pk1 := bEntry.pqspkPk, ct := msg.hdr.kemCt, m := pt
          }
          let (matchedOk, sentNoOPK') ←
            consumeFirstMPrim (matchSentNoOPKPrim recvEv) (fun s => { s with matched := true })
              (st.sentNoOPKEvents.take S.N_dh)
          let wonAuth' := st.hasWonAuth || (checkAuth && !matchedOk)
          return (.recvHonestResp,
            { hyb := { hstDec with
                base := { st with
                  hasWonAuth := wonAuth',
                  usedRecvNoOPK := (k.val, j.val, l.val) :: st.usedRecvNoOPK,
                  seenKyberBaseKeys := usedTriples', sentNoOPKEvents := sentNoOPK',
                  recvdNoOPKEvents := recvEv :: st.recvdNoOPKEvents,
                  roCache := roCache', rootRoCache := rootRoCache' } }
              idealRootCache := idealRootCache', mkSaltCache := mkSaltCache' })
        else
          return (.recvHonestResp,
            { hyb := { hstDec with
                base := { st with
                  usedRecvNoOPK := (k.val, j.val, l.val) :: st.usedRecvNoOPK,
                  seenKyberBaseKeys := usedTriples',
                  roCache := roCache', rootRoCache := rootRoCache' } }
              idealRootCache := idealRootCache', mkSaltCache := mkSaltCache' })
      | none =>
        return (.recvUnfreshResp drKey rk1 ck1_1 pt,
          { hyb := { hstDec with
              base := { st with
                usedRecvNoOPK := (k.val, j.val, l.val) :: st.usedRecvNoOPK,
                seenKyberBaseKeys := usedTriples',
                roCache := roCache', rootRoCache := rootRoCache' } }
            idealRootCache := idealRootCache', mkSaltCache := mkSaltCache' })

theorem primBounded_authM5RecvTag_finishPrim {S : Setup} (checkAuth : Bool)
    (tag : AuthM5RecvTag S) (schedRes : AuthM5RecvScheduleRes S) :
    PrimBounded (tag.finishPrim checkAuth schedRes) (S.N_dh * 12) := by
  rcases schedRes with ⟨res?, rc', rrc', irc', mkc'⟩
  cases tag with
  | opk _ _ _ _ _ _ _ msg hstDec | noOpk _ _ _ _ _ _ msg hstDec =>
    unfold AuthM5RecvTag.finishPrim
    cases res? with
    | none => exact primBounded_pure'
    | some _ =>
      dsimp only
      refine primBounded_bind_le (S.N_dh * 10)
        (primBounded_findHonestPrincipalPrim S hstDec.base.principals msg.hdr.ikAPk)
        (fun r => ?_) (by omega)
      cases r with
      | none => exact primBounded_pure'
      | some _ =>
        dsimp only; split_ifs
        · first
          | exact primBounded_bind_le 0
              (primBounded_consumeFirstMPrim_take_m5 _ _ 10 S.N_dh _ (primBounded_matchSentOPKPrim_m5 _))
              (fun _ => primBounded_pure')
          | exact primBounded_bind_le 0
              (primBounded_consumeFirstMPrim_take_m5 _ _ 10 S.N_dh _
                (fun a => (primBounded_matchSentNoOPKPrim_m5 _ a).mono (by omega)))
              (fun _ => primBounded_pure')
        · exact primBounded_pure'

theorem simulateQ_authM5RecvTag_finishPrim {S : Setup} (checkAuth : Bool) (P : Primitives)
    (tag : AuthM5RecvTag S) (schedRes : AuthM5RecvScheduleRes S)
    (hPrin : tag.hstDec.base.principals.length ≤ S.N_dh)
    (hSentOPK : tag.hstDec.base.sentOPKEvents.length ≤ S.N_dh)
    (hSentNoOPK : tag.hstDec.base.sentNoOPKEvents.length ≤ S.N_dh) :
    simulateQ (primBaseImpl P) (tag.finishPrim checkAuth schedRes) =
      pure (tag.finishPure checkAuth P schedRes) := by
  rcases schedRes with ⟨res?, rc', rrc', irc', mkc'⟩
  cases tag with
  | opk _ _ _ _ _ _ _ msg hstDec | noOpk _ _ _ _ _ _ msg hstDec =>
    unfold AuthM5RecvTag.finishPrim AuthM5RecvTag.finishPure finishAuthM5RecvOPK finishAuthM5RecvNoOPK
    cases res? with
    | none => rfl
    | some _ =>
      dsimp only [AuthM5RecvTag.hstDec] at hPrin hSentOPK hSentNoOPK ⊢
      rw [simulateQ_bind,
        simulateQ_findHonestPrincipalPrim S P hstDec.base.principals msg.hdr.ikAPk hPrin, pure_bind]
      cases findHonestPrincipal P hstDec.base.principals msg.hdr.ikAPk with
      | none => rfl
      | some _ =>
        dsimp only; split_ifs
        · first
          | rw [List.take_of_length_le hSentOPK, simulateQ_bind,
              simulateQ_consumeFirstMPrim_m5 P _ (matchSentOPK P _) _ (consumeMatchingSentOPK P _)
                (fun _ => rfl) rfl (fun _ _ => rfl) hstDec.base.sentOPKEvents, pure_bind]; rfl
          | rw [List.take_of_length_le hSentNoOPK, simulateQ_bind,
              simulateQ_consumeFirstMPrim_m5 P _ (matchSentNoOPK P _) _ (consumeMatchingSentNoOPK P _)
                (fun _ => rfl) rfl (fun _ _ => rfl) hstDec.base.sentNoOPKEvents, pure_bind]; rfl
        · rfl

theorem authM5RecvTag_finishPure_cache {S : Setup} (checkAuth : Bool) (P : Primitives)
    (tag : AuthM5RecvTag S) (schedRes : AuthM5RecvScheduleRes S) :
    (tag.mapHst (fun h => { h with base := { h.base with
        advKeys := h.base.advKeys.map (fun (_, pk) => (P.pow8 pk, pk)) } })).finishPure checkAuth P schedRes =
      Prod.map id (cacheAuthAdvKeysM5 P) (tag.finishPure checkAuth P schedRes) := by
  rcases schedRes with ⟨res?, _, _, _, _⟩
  cases tag with
  | opk _ _ _ _ _ _ _ msg hstDec | noOpk _ _ _ _ _ _ msg hstDec =>
    unfold AuthM5RecvTag.mapHst AuthM5RecvTag.finishPure finishAuthM5RecvOPK
      finishAuthM5RecvNoOPK cacheAuthAdvKeysM5
    cases res? with
    | none => rfl
    | some _ =>
      dsimp only
      cases findHonestPrincipal P hstDec.base.principals msg.hdr.ikAPk with
      | none => rfl
      | some _ => dsimp only; split_ifs <;> rfl

theorem authM5RecvTag_finishPure_preserves_valid {S : Setup} (checkAuth : Bool) (P : Primitives)
    (tag : AuthM5RecvTag S) (schedRes : AuthM5RecvScheduleRes S)
    (hV : ValidAuthM5 S P { hyb := tag.hstDec }) :
    ValidAuthM5 S P (tag.finishPure checkAuth P schedRes).2 := by
  rcases schedRes with ⟨res?, _, _, _, _⟩
  cases tag with
  | opk k j o _ _ _ _ msg hstDec | noOpk _ _ _ _ _ _ msg hstDec =>
    unfold AuthM5RecvTag.finishPure finishAuthM5RecvOPK finishAuthM5RecvNoOPK
    dsimp only [AuthM5RecvTag.hstDec] at hV ⊢
    cases res? with
    | none => exact ⟨hV.validEc, hV.sess_le, hV.ideal_le, hV.sentOPK_le, hV.sentNoOPK_le, hV.validKem⟩
    | some _ =>
      dsimp only
      cases findHonestPrincipal P hstDec.base.principals msg.hdr.ikAPk with
      | none =>
        refine ⟨⟨hV.validEc.1, hV.validEc.2.1, ?_, hV.validEc.2.2.2⟩,
          hV.sess_le, hV.ideal_le, hV.sentOPK_le, hV.sentNoOPK_le, hV.validKem⟩
        first | exact (validOpkEntries_map_consumed S P _ _ hV.validEc.2.2.1).1 | exact hV.validEc.2.2.1
      | some _ =>
        dsimp only; split_ifs <;>
          refine ⟨⟨hV.validEc.1, hV.validEc.2.1, ?_, hV.validEc.2.2.2⟩, hV.sess_le, hV.ideal_le,
            ?_, ?_, hV.validKem⟩
        all_goals first
          | exact (validOpkEntries_map_consumed S P _ _ hV.validEc.2.2.1).1
          | exact hV.validEc.2.2.1
          | (rw [consumeMatchingSentOPK_length_m5]; exact hV.sentOPK_le)
          | exact hV.sentOPK_le
          | (rw [consumeMatchingSentNoOPK_length_m5]; exact hV.sentNoOPK_le)
          | exact hV.sentNoOPK_le

theorem authM5RecvTag_finishPure_fields_m5 {S : Setup} (P : Primitives)
    (tag : AuthM5RecvTag S) (schedRes : AuthM5RecvScheduleRes S) :
    let st' := (tag.finishPure false P schedRes).2
    st'.hyb.base.principals = tag.hstDec.base.principals ∧
    st'.hyb.base.advKeys = tag.hstDec.base.advKeys ∧
    st'.hyb.base.usedSendSessions = tag.hstDec.base.usedSendSessions ∧
    st'.hyb.idealSessions = tag.hstDec.idealSessions ∧
    st'.mkSaltCache = schedRes.2.2.2.2 := by
  rcases schedRes with ⟨opt, _, _, _, _⟩
  cases tag with
  | opk _ _ _ _ _ _ _ msg hstDec | noOpk _ _ _ _ _ _ msg hstDec =>
    dsimp only [AuthM5RecvTag.finishPure, AuthM5RecvTag.hstDec, finishAuthM5RecvOPK,
      finishAuthM5RecvNoOPK]
    cases opt with
    | none => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | some _ =>
      dsimp only
      cases findHonestPrincipal P hstDec.base.principals msg.hdr.ikAPk with
      | none => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      | some sp => dsimp only; cases sp.2.corrupted <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem authM5RecvTag_mapHst_lengths_m5 {S : Setup} {P : Primitives}
    (f : AuthHybridState S → AuthHybridState S)
    (hf : ∀ h, (f h).base.principals = h.base.principals ∧
      (f h).base.sentOPKEvents = h.base.sentOPKEvents ∧
      (f h).base.sentNoOPKEvents = h.base.sentNoOPKEvents)
    (tag : AuthM5RecvTag S) {mst : AuthM5State S}
    (hBase : tag.hstDec.base = mst.hyb.base) (hV : ValidAuthM5 S P mst) :
    (tag.mapHst f).hstDec.base.principals.length ≤ S.N_dh ∧
    (tag.mapHst f).hstDec.base.sentOPKEvents.length ≤ S.N_dh ∧
    (tag.mapHst f).hstDec.base.sentNoOPKEvents.length ≤ S.N_dh := by
  have hF : (tag.mapHst f).hstDec = f tag.hstDec := by cases tag <;> rfl
  obtain ⟨h0, h1, h2⟩ := hf tag.hstDec
  rw [hF, h0, h1, h2, hBase]
  exact ⟨hV.principals_le, hV.sentOPKEvents_le, hV.sentNoOPKEvents_le⟩

structure PreparedAuthM5Recv (S : Setup) where
  kEntry                    : PrincipalEntry
  bEntry                    : SpkBundleEntry
  opkPk?                    : Option Bytes
  secrets                   : Bytes
  dhRatchet                 : Bytes
  ad                        : Bytes
  msg                       : PreKeyMsg
  isUncorruptedHonestSender : Bool
  matchedSess?              : Option (IdealAuthSession S)
  sameEph                   : Bool
  hstDec                    : AuthHybridState S
  tag                       : AuthM5RecvTag S

@[expose] def prepareAuthM5RecvOPKPrim (checkAuth : Bool) (S : Setup)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (msg : PreKeyMsg)
    (mst : AuthM5State S) : OracleComp PrimBaseSpec (Option (PreparedAuthM5Recv S)) := do
  let hst := mst.hyb
  let st := hst.base
  if checkAuth && st.hasWonAuth then return none
  else if !(msg.hdr.spkId == UInt32.ofNat j.val &&
       msg.hdr.pqspkId == UInt32.ofNat j.val &&
       msg.hdr.opkId? == some (UInt32.ofNat o.val) &&
       msg.hdr.ikAPk.length == 32 &&
       msg.hdr.ekAPk.length == 32 &&
       msg.ephAPk.length == 32) then return none
  else if st.usedRecvOPK.contains (k.val, j.val, o.val) then return none
  else
    let koskOk ← koskSenderOkPrim S st.principals st.advKeys msg.hdr.ikAPk
    if !koskOk then return none
    else
      match st.principals.find? (fun (idx, _) => idx == k.val),
            st.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)),
            st.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with
      | some (_, kEntry), some (_, bEntry), some (_, oEntry) =>
        if oEntry.consumed then return none
        else
          let (replayOk, usedTriples') :=
            checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys k.val msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk
          let canon ← primQ (.isCanonical msg.hdr.ekAPk)
          let canonEph ← primQ (.isCanonical msg.ephAPk)
          if !replayOk || !canon || !canonEph then return none
          else
            match ← primQ (.kemDecaps bEntry.pqspkSk msg.hdr.kemCt) with
            | none => return none
            | some ss =>
              let rRec : _root_.SignalPqxdh.Security.RecvKemRecord := {
                k := k.val, j := j.val, pqspkPk := bEntry.pqspkPk,
                pqspkSk := bEntry.pqspkSk, kemCt := msg.hdr.kemCt, kemSs := ss
              }
              let hstDec := { hst with recvKemRecs := rRec :: hst.recvKemRecs }
              let dh1 ← primQ (.x25519 bEntry.spkSk msg.hdr.ikAPk)
              let dh2 ← primQ (.x25519 kEntry.secIKA0 msg.hdr.ekAPk)
              let dh3 ← primQ (.x25519 bEntry.spkSk msg.hdr.ekAPk)
              let dh4 ← primQ (.x25519 oEntry.opkSk msg.hdr.ekAPk)
              let secrets := buildSecrets dh1 dh2 dh3 (some dh4) ss
              let dhRatchet ← primQ (.x25519 bEntry.spkSk msg.ephAPk)
              let senderPrincipal? ← findHonestPrincipalPrim S st.principals msg.hdr.ikAPk
              let isUncorruptedHonestSender : Bool :=
                match senderPrincipal? with
                | some (_, sEntry) => !sEntry.corrupted
                | none             => false
              let matchedSess? ←
                findMPrim
                  (AuthSubHops1to3.matchIdealAuthHandshakePrim kEntry.ikAPk bEntry.spkPk
                    (some oEntry.opkPk) bEntry.pqspkPk msg.hdr)
                  (hstDec.idealSessions.take S.N_dh)
              let sameEph ←
                match matchedSess? with
                | some s => do
                  let p1 ← primQ (.pow8 msg.ephAPk)
                  let p2 ← primQ (.pow8 s.ephAPk)
                  pure (p1 == p2)
                | none => pure false
              let ad := firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg
              return some {
                kEntry := kEntry, bEntry := bEntry, opkPk? := some oEntry.opkPk,
                secrets := secrets, dhRatchet := dhRatchet, ad := ad, msg := msg,
                isUncorruptedHonestSender := isUncorruptedHonestSender,
                matchedSess? := matchedSess?, sameEph := sameEph, hstDec := hstDec,
                tag := .opk k j o kEntry bEntry oEntry usedTriples' msg hstDec }
      | _, _, _ => return none

@[expose] def prepareAuthM5RecvNoOPKPrim (checkAuth : Bool) (S : Setup)
    (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk) (msg : PreKeyMsg)
    (mst : AuthM5State S) : OracleComp PrimBaseSpec (Option (PreparedAuthM5Recv S)) := do
  let hst := mst.hyb
  let st := hst.base
  if checkAuth && st.hasWonAuth then return none
  else if !(msg.hdr.spkId == UInt32.ofNat j.val &&
       msg.hdr.pqspkId == UInt32.ofNat j.val &&
       msg.hdr.opkId? == none &&
       msg.hdr.ikAPk.length == 32 &&
       msg.hdr.ekAPk.length == 32 &&
       msg.ephAPk.length == 32) then return none
  else if st.usedRecvNoOPK.contains (k.val, j.val, l.val) then return none
  else
    let koskOk ← koskSenderOkPrim S st.principals st.advKeys msg.hdr.ikAPk
    if !koskOk then return none
    else
      match st.principals.find? (fun (idx, _) => idx == k.val),
            st.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
      | some (_, kEntry), some (_, bEntry) =>
        let (replayOk, usedTriples') :=
          checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys k.val msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk
        let canon ← primQ (.isCanonical msg.hdr.ekAPk)
        let canonEph ← primQ (.isCanonical msg.ephAPk)
        if !replayOk || !canon || !canonEph then return none
        else
          match ← primQ (.kemDecaps bEntry.pqspkSk msg.hdr.kemCt) with
          | none => return none
          | some ss =>
            let rRec : _root_.SignalPqxdh.Security.RecvKemRecord := {
              k := k.val, j := j.val, pqspkPk := bEntry.pqspkPk,
              pqspkSk := bEntry.pqspkSk, kemCt := msg.hdr.kemCt, kemSs := ss
            }
            let hstDec := { hst with recvKemRecs := rRec :: hst.recvKemRecs }
            let dh1 ← primQ (.x25519 bEntry.spkSk msg.hdr.ikAPk)
            let dh2 ← primQ (.x25519 kEntry.secIKA0 msg.hdr.ekAPk)
            let dh3 ← primQ (.x25519 bEntry.spkSk msg.hdr.ekAPk)
            let secrets := buildSecrets dh1 dh2 dh3 none ss
            let dhRatchet ← primQ (.x25519 bEntry.spkSk msg.ephAPk)
            let senderPrincipal? ← findHonestPrincipalPrim S st.principals msg.hdr.ikAPk
            let isUncorruptedHonestSender : Bool :=
              match senderPrincipal? with
              | some (_, sEntry) => !sEntry.corrupted
              | none             => false
            let matchedSess? ←
              findMPrim
                (AuthSubHops1to3.matchIdealAuthHandshakePrim kEntry.ikAPk bEntry.spkPk
                  none bEntry.pqspkPk msg.hdr)
                (hstDec.idealSessions.take S.N_dh)
            let sameEph ←
              match matchedSess? with
              | some s => do
                let p1 ← primQ (.pow8 msg.ephAPk)
                let p2 ← primQ (.pow8 s.ephAPk)
                pure (p1 == p2)
              | none => pure false
            let ad := firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg
            return some {
              kEntry := kEntry, bEntry := bEntry, opkPk? := none,
              secrets := secrets, dhRatchet := dhRatchet, ad := ad, msg := msg,
              isUncorruptedHonestSender := isUncorruptedHonestSender,
              matchedSess? := matchedSess?, sameEph := sameEph, hstDec := hstDec,
              tag := .noOpk k j l kEntry bEntry usedTriples' msg hstDec }
      | _, _ => return none

local macro "primBounded_recv_tail " s:term : tactic => `(tactic| (
  simp only [pure_bind]
  refine primBounded_bind_le (($s).N_dh * 10 + 2) (primBounded_findHonestPrincipalPrim _ _ _) (fun _ => ?_) (by omega)
  refine primBounded_bind_le 2 (primBounded_findMPrim_take _ 10 ($s).N_dh _
    (primBounded_matchIdealAuthHandshakePrim_m5 _ _ _ _ _)) (fun ms? => ?_) (by omega)
  cases ms? with
  | none => exact primBounded_pure'
  | some _ => exact primBounded_primQ_step fun _ => primBounded_primQ_step fun _ => primBounded_pure'))

theorem primBounded_prepareAuthM5RecvOPKPrim (checkAuth : Bool) (S : Setup)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (msg : PreKeyMsg)
    (mst : AuthM5State S) :
    PrimBounded (prepareAuthM5RecvOPKPrim checkAuth S k j o msg mst) (S.N_dh * 14 + 12) := by
  unfold prepareAuthM5RecvOPKPrim; dsimp only
  iterate 3 (split; · exact primBounded_pure')
  refine primBounded_bind_le (S.N_dh * 12 + 10) (primBounded_koskSenderOkPrim S _ _ _) (fun _ => ?_) (by omega)
  split; · exact primBounded_pure'
  split; swap; · exact primBounded_pure'
  split; · exact primBounded_pure'
  refine primBounded_primQ_step fun _ => primBounded_primQ_step fun _ => ?_
  split; · exact primBounded_pure'
  refine primBounded_primQ_step fun ss? => ?_
  cases ss? with
  | none => exact primBounded_pure'
  | some _ =>
    dsimp only
    refine primBounded_primQ_step fun _ => primBounded_primQ_step fun _ =>
      primBounded_primQ_step fun _ => primBounded_primQ_step fun _ =>
      primBounded_primQ_step fun _ => ?_
    primBounded_recv_tail S

theorem primBounded_prepareAuthM5RecvNoOPKPrim (checkAuth : Bool) (S : Setup)
    (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk) (msg : PreKeyMsg)
    (mst : AuthM5State S) :
    PrimBounded (prepareAuthM5RecvNoOPKPrim checkAuth S k j l msg mst) (S.N_dh * 14 + 12) := by
  unfold prepareAuthM5RecvNoOPKPrim; dsimp only
  iterate 3 (split; · exact primBounded_pure')
  refine primBounded_bind_le (S.N_dh * 12 + 10) (primBounded_koskSenderOkPrim S _ _ _) (fun _ => ?_) (by omega)
  split; · exact primBounded_pure'
  split; swap; · exact primBounded_pure'
  refine primBounded_primQ_step fun _ => primBounded_primQ_step fun _ => ?_
  split; · exact primBounded_pure'
  refine primBounded_primQ_step fun ss? => ?_
  cases ss? with
  | none => exact primBounded_pure'
  | some _ =>
    dsimp only
    refine primBounded_primQ_step fun _ => primBounded_primQ_step fun _ =>
      primBounded_primQ_step fun _ => primBounded_primQ_step fun _ => ?_
    primBounded_recv_tail S

@[expose] def prepareAuthM5RecvOPKPure (checkAuth : Bool) {S : Setup} (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (msg : PreKeyMsg)
    (mst : AuthM5State S) : Option (PreparedAuthM5Recv S) :=
  let hst := mst.hyb
  let st := hst.base
  if checkAuth && st.hasWonAuth then none
  else if !(msg.hdr.spkId == UInt32.ofNat j.val &&
       msg.hdr.pqspkId == UInt32.ofNat j.val &&
       msg.hdr.opkId? == some (UInt32.ofNat o.val) &&
       msg.hdr.ikAPk.length == 32 &&
       msg.hdr.ekAPk.length == 32 &&
       msg.ephAPk.length == 32) then none
  else if st.usedRecvOPK.contains (k.val, j.val, o.val) then none
  else if !koskSenderOk P st.principals st.advKeys msg.hdr.ikAPk then none
  else
    match st.principals.find? (fun (idx, _) => idx == k.val),
          st.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)),
          st.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with
    | some (_, kEntry), some (_, bEntry), some (_, oEntry) =>
      if oEntry.consumed then none
      else
        let (replayOk, usedTriples') :=
          checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys k.val msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk
        if !replayOk || !P.isCanonical msg.hdr.ekAPk || !P.isCanonical msg.ephAPk then none
        else
          match P.kemDecaps bEntry.pqspkSk msg.hdr.kemCt with
          | none => none
          | some ss =>
            let rRec : _root_.SignalPqxdh.Security.RecvKemRecord := {
              k := k.val, j := j.val, pqspkPk := bEntry.pqspkPk,
              pqspkSk := bEntry.pqspkSk, kemCt := msg.hdr.kemCt, kemSs := ss
            }
            let hstDec := { hst with recvKemRecs := rRec :: hst.recvKemRecs }
            let dh1 := P.x25519 bEntry.spkSk msg.hdr.ikAPk
            let dh2 := P.x25519 kEntry.secIKA0 msg.hdr.ekAPk
            let dh3 := P.x25519 bEntry.spkSk msg.hdr.ekAPk
            let dh4 := P.x25519 oEntry.opkSk msg.hdr.ekAPk
            let secrets := buildSecrets dh1 dh2 dh3 (some dh4) ss
            let dhRatchet := P.x25519 bEntry.spkSk msg.ephAPk
            let senderPrincipal? := findHonestPrincipal P st.principals msg.hdr.ikAPk
            let isUncorruptedHonestSender : Bool :=
              match senderPrincipal? with | some (_, sEntry) => !sEntry.corrupted | none => false
            let matchedSess? :=
              hstDec.idealSessions.find?
                (matchIdealAuthHandshake P kEntry.ikAPk bEntry.spkPk (some oEntry.opkPk) bEntry.pqspkPk msg.hdr)
            let sameEph : Bool :=
              match matchedSess? with | some s => P.pow8 msg.ephAPk == P.pow8 s.ephAPk | none => false
            let ad := firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg
            some {
              kEntry := kEntry, bEntry := bEntry, opkPk? := some oEntry.opkPk,
              secrets := secrets, dhRatchet := dhRatchet, ad := ad, msg := msg,
              isUncorruptedHonestSender := isUncorruptedHonestSender,
              matchedSess? := matchedSess?, sameEph := sameEph, hstDec := hstDec,
              tag := .opk k j o kEntry bEntry oEntry usedTriples' msg hstDec }
    | _, _, _ => none

@[expose] def prepareAuthM5RecvNoOPKPure (checkAuth : Bool) {S : Setup} (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk) (msg : PreKeyMsg)
    (mst : AuthM5State S) : Option (PreparedAuthM5Recv S) :=
  let hst := mst.hyb
  let st := hst.base
  if checkAuth && st.hasWonAuth then none
  else if !(msg.hdr.spkId == UInt32.ofNat j.val &&
       msg.hdr.pqspkId == UInt32.ofNat j.val &&
       msg.hdr.opkId? == none &&
       msg.hdr.ikAPk.length == 32 &&
       msg.hdr.ekAPk.length == 32 &&
       msg.ephAPk.length == 32) then none
  else if st.usedRecvNoOPK.contains (k.val, j.val, l.val) then none
  else if !koskSenderOk P st.principals st.advKeys msg.hdr.ikAPk then none
  else
    match st.principals.find? (fun (idx, _) => idx == k.val),
          st.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
    | some (_, kEntry), some (_, bEntry) =>
      let (replayOk, usedTriples') :=
        checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys k.val msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk
      if !replayOk || !P.isCanonical msg.hdr.ekAPk || !P.isCanonical msg.ephAPk then none
      else
        match P.kemDecaps bEntry.pqspkSk msg.hdr.kemCt with
        | none => none
        | some ss =>
          let rRec : _root_.SignalPqxdh.Security.RecvKemRecord := {
            k := k.val, j := j.val, pqspkPk := bEntry.pqspkPk,
            pqspkSk := bEntry.pqspkSk, kemCt := msg.hdr.kemCt, kemSs := ss
          }
          let hstDec := { hst with recvKemRecs := rRec :: hst.recvKemRecs }
          let dh1 := P.x25519 bEntry.spkSk msg.hdr.ikAPk
          let dh2 := P.x25519 kEntry.secIKA0 msg.hdr.ekAPk
          let dh3 := P.x25519 bEntry.spkSk msg.hdr.ekAPk
          let secrets := buildSecrets dh1 dh2 dh3 none ss
          let dhRatchet := P.x25519 bEntry.spkSk msg.ephAPk
          let senderPrincipal? := findHonestPrincipal P st.principals msg.hdr.ikAPk
          let isUncorruptedHonestSender : Bool :=
            match senderPrincipal? with | some (_, sEntry) => !sEntry.corrupted | none => false
          let matchedSess? :=
            hstDec.idealSessions.find?
              (matchIdealAuthHandshake P kEntry.ikAPk bEntry.spkPk none bEntry.pqspkPk msg.hdr)
          let sameEph : Bool :=
            match matchedSess? with | some s => P.pow8 msg.ephAPk == P.pow8 s.ephAPk | none => false
          let ad := firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg
          some {
            kEntry := kEntry, bEntry := bEntry, opkPk? := none,
            secrets := secrets, dhRatchet := dhRatchet, ad := ad, msg := msg,
            isUncorruptedHonestSender := isUncorruptedHonestSender,
            matchedSess? := matchedSess?, sameEph := sameEph, hstDec := hstDec,
            tag := .noOpk k j l kEntry bEntry usedTriples' msg hstDec }
    | _, _ => none

theorem simulateQ_prepareAuthM5RecvOPKPrim (checkAuth : Bool) (S : Setup) (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (msg : PreKeyMsg)
    (mst : AuthM5State S) (hV : ValidAuthM5 S P mst)
    (hAdv : ValidAdvKeysPow8 P mst.hyb.base.advKeys) :
    simulateQ (primBaseImpl P) (prepareAuthM5RecvOPKPrim checkAuth S k j o msg mst) =
      pure (prepareAuthM5RecvOPKPure checkAuth P k j o msg mst) := by
  unfold prepareAuthM5RecvOPKPrim prepareAuthM5RecvOPKPure; dsimp only
  iterate 3 (split; · rfl)
  rw [simulateQ_bind, simulateQ_koskSenderOkPrim S P _ _ _ hV.principals_le hAdv, pure_bind]
  split; · rfl
  rcases mst.hyb.base.principals.find? _ with _ | ⟨_, _⟩ <;>
  rcases mst.hyb.base.spkBundles.find? _ with _ | ⟨_, bE⟩ <;>
  rcases mst.hyb.base.opkEntries.find? _ with _ | ⟨_, _⟩
  all_goals dsimp only; try rfl
  split; · rfl
  repeat rw [simulateQ_bind, simulateQ_primQ_isCanonical, pure_bind]
  split; · rfl
  rw [simulateQ_bind, simulateQ_primQ_kemDecaps, pure_bind]
  cases P.kemDecaps bE.pqspkSk msg.hdr.kemCt with
  | none => rfl
  | some _ =>
    dsimp only; repeat rw [simulateQ_bind, simulateQ_primQ_x25519, pure_bind]
    rw [simulateQ_bind, simulateQ_findHonestPrincipalPrim S P _ _ hV.principals_le, pure_bind,
      List.take_of_length_le hV.idealSessions_le, simulateQ_bind,
      simulateQ_findMPrim P _ (matchIdealAuthHandshake P _ _ _ _ msg.hdr)
        (simulateQ_matchIdealAuthHandshakePrim_m5 P _ _ _ _ _) mst.hyb.idealSessions, pure_bind]
    cases mst.hyb.idealSessions.find? (matchIdealAuthHandshake P _ _ _ _ msg.hdr) <;> rfl

theorem simulateQ_prepareAuthM5RecvNoOPKPrim (checkAuth : Bool) (S : Setup) (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk) (msg : PreKeyMsg)
    (mst : AuthM5State S) (hV : ValidAuthM5 S P mst)
    (hAdv : ValidAdvKeysPow8 P mst.hyb.base.advKeys) :
    simulateQ (primBaseImpl P) (prepareAuthM5RecvNoOPKPrim checkAuth S k j l msg mst) =
      pure (prepareAuthM5RecvNoOPKPure checkAuth P k j l msg mst) := by
  unfold prepareAuthM5RecvNoOPKPrim prepareAuthM5RecvNoOPKPure; dsimp only
  iterate 3 (split; · rfl)
  rw [simulateQ_bind, simulateQ_koskSenderOkPrim S P _ _ _ hV.principals_le hAdv, pure_bind]
  split; · rfl
  rcases mst.hyb.base.principals.find? _ with _ | ⟨_, _⟩ <;>
  rcases mst.hyb.base.spkBundles.find? _ with _ | ⟨_, bE⟩
  all_goals dsimp only; try rfl
  repeat rw [simulateQ_bind, simulateQ_primQ_isCanonical, pure_bind]
  split; · rfl
  rw [simulateQ_bind, simulateQ_primQ_kemDecaps, pure_bind]
  cases P.kemDecaps bE.pqspkSk msg.hdr.kemCt with
  | none => rfl
  | some _ =>
    dsimp only; repeat rw [simulateQ_bind, simulateQ_primQ_x25519, pure_bind]
    rw [simulateQ_bind, simulateQ_findHonestPrincipalPrim S P _ _ hV.principals_le, pure_bind,
      List.take_of_length_le hV.idealSessions_le, simulateQ_bind,
      simulateQ_findMPrim P _ (matchIdealAuthHandshake P _ _ _ _ msg.hdr)
        (simulateQ_matchIdealAuthHandshakePrim_m5 P _ _ _ _ _) mst.hyb.idealSessions, pure_bind]
    cases mst.hyb.idealSessions.find? (matchIdealAuthHandshake P _ _ _ _ msg.hdr) <;> rfl

private theorem validAuthM5_cons_recvKem {S : Setup} {P : Primitives} {mst : AuthM5State S}
    (hV : ValidAuthM5 S P mst) {r : _root_.SignalPqxdh.Security.RecvKemRecord}
    (hr : P.kemDecaps r.pqspkSk r.kemCt = some r.kemSs) :
    ValidAuthM5 S P { hyb := { mst.hyb with recvKemRecs := r :: mst.hyb.recvKemRecs } } :=
  ⟨hV.validEc, hV.sess_le, hV.ideal_le, hV.sentOPK_le, hV.sentNoOPK_le,
   fun r' hr' => (List.mem_cons.mp hr').elim (fun h => h ▸ hr) (hV.validKem r')⟩

theorem prepareAuthM5RecvOPKPure_valid {S : Setup} (checkAuth : Bool) (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (msg : PreKeyMsg)
    (mst : AuthM5State S) (hV : ValidAuthM5 S P mst) {p : PreparedAuthM5Recv S}
    (hp : prepareAuthM5RecvOPKPure checkAuth P k j o msg mst = some p) :
    p.tag.hstDec = p.hstDec ∧ ValidAuthM5 S P { hyb := p.hstDec } := by
  unfold prepareAuthM5RecvOPKPure at hp; dsimp only at hp
  repeat (split at hp <;> try cases hp)
  all_goals rename_i hK; exact ⟨rfl, validAuthM5_cons_recvKem hV hK⟩

theorem prepareAuthM5RecvNoOPKPure_valid {S : Setup} (checkAuth : Bool) (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk) (msg : PreKeyMsg)
    (mst : AuthM5State S) (hV : ValidAuthM5 S P mst) {p : PreparedAuthM5Recv S}
    (hp : prepareAuthM5RecvNoOPKPure checkAuth P k j l msg mst = some p) :
    p.tag.hstDec = p.hstDec ∧ ValidAuthM5 S P { hyb := p.hstDec } := by
  unfold prepareAuthM5RecvNoOPKPure at hp; dsimp only at hp
  repeat (split at hp <;> try cases hp)
  all_goals rename_i hK; exact ⟨rfl, validAuthM5_cons_recvKem hV hK⟩

theorem prepareAuthM5RecvOPKPure_cache {S : Setup} (checkAuth : Bool) (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (msg : PreKeyMsg)
    (mst : AuthM5State S) :
    let fH : AuthHybridState S → AuthHybridState S := fun h =>
      { h with base := { h.base with advKeys := h.base.advKeys.map (fun (_, pk) => (P.pow8 pk, pk)) } }
    prepareAuthM5RecvOPKPure checkAuth P k j o msg (cacheAuthAdvKeysM5 P mst) =
      (prepareAuthM5RecvOPKPure checkAuth P k j o msg mst).map (fun p =>
        { p with hstDec := fH p.hstDec, tag := p.tag.mapHst fH }) := by
  intro fH
  unfold prepareAuthM5RecvOPKPure cacheAuthAdvKeysM5; dsimp only
  rw [koskSenderOk_cacheM5]; repeat (first | rfl | split)

theorem prepareAuthM5RecvNoOPKPure_cache {S : Setup} (checkAuth : Bool) (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk) (msg : PreKeyMsg)
    (mst : AuthM5State S) :
    let fH : AuthHybridState S → AuthHybridState S := fun h =>
      { h with base := { h.base with advKeys := h.base.advKeys.map (fun (_, pk) => (P.pow8 pk, pk)) } }
    prepareAuthM5RecvNoOPKPure checkAuth P k j l msg (cacheAuthAdvKeysM5 P mst) =
      (prepareAuthM5RecvNoOPKPure checkAuth P k j l msg mst).map (fun p =>
        { p with hstDec := fH p.hstDec, tag := p.tag.mapHst fH }) := by
  intro fH
  unfold prepareAuthM5RecvNoOPKPure cacheAuthAdvKeysM5; dsimp only
  rw [koskSenderOk_cacheM5]; repeat (first | rfl | split)

structure PrepRecvFields {S : Setup} (P : Primitives) (mst : AuthM5State S)
    (p : PreparedAuthM5Recv S) : Prop where
  tagHst    : p.tag.hstDec = p.hstDec
  hstBase   : p.hstDec.base = mst.hyb.base
  hstIdeal  : p.hstDec.idealSessions = mst.hyb.idealSessions
  matched   : p.matchedSess? = mst.hyb.idealSessions.find?
    (matchIdealAuthHandshake P p.kEntry.ikAPk p.bEntry.spkPk p.opkPk? p.bEntry.pqspkPk p.msg.hdr)
  sameEphEq : p.sameEph = match p.matchedSess? with
    | some s0 => P.pow8 p.msg.ephAPk == P.pow8 s0.ephAPk | none => false
  dhEq      : p.dhRatchet = P.x25519 p.bEntry.spkSk p.msg.ephAPk
  adEq      : p.ad = firstMsgAD p.msg.hdr.ikAPk p.kEntry.ikAPk p.msg.ephAPk p.msg.pqRatchetMsg
  uncEq     : p.isUncorruptedHonestSender = match findHonestPrincipal P mst.hyb.base.principals p.msg.hdr.ikAPk with
    | some (_, sE) => !sE.corrupted | none => false
  ikALen    : p.msg.hdr.ikAPk.length = 32
  ephLen    : p.msg.ephAPk.length = 32
  kEntryMem : ∃ idx, (idx, p.kEntry) ∈ mst.hyb.base.principals

section PrepRecvOps
variable {S : Setup} {P : Primitives} {mst : AuthM5State S} {p : PreparedAuthM5Recv S}

theorem PrepRecvFields.tagBase (h : PrepRecvFields P mst p) : p.tag.hstDec.base = mst.hyb.base := by rw [h.tagHst, h.hstBase]
theorem PrepRecvFields.tagPrin (h : PrepRecvFields P mst p) (r : AuthM5RecvScheduleRes S) :
    (p.tag.finishPure false P r).2.hyb.base.principals = mst.hyb.base.principals := by
  rw [(authM5RecvTag_finishPure_fields_m5 P p.tag r).1, h.tagBase]
theorem PrepRecvFields.tagUsed (h : PrepRecvFields P mst p) (r : AuthM5RecvScheduleRes S) :
    (p.tag.finishPure false P r).2.hyb.base.usedSendSessions = mst.hyb.base.usedSendSessions := by
  rw [(authM5RecvTag_finishPure_fields_m5 P p.tag r).2.2.1, h.tagBase]
theorem PrepRecvFields.tagIdeal (h : PrepRecvFields P mst p) (r : AuthM5RecvScheduleRes S) :
    (p.tag.finishPure false P r).2.hyb.idealSessions = mst.hyb.idealSessions := by
  rw [(authM5RecvTag_finishPure_fields_m5 P p.tag r).2.2.2.1, h.tagHst, h.hstIdeal]
theorem PrepRecvFields.tagMkc (_ : PrepRecvFields P mst p) (r : AuthM5RecvScheduleRes S) :
    (p.tag.finishPure false P r).2.mkSaltCache = r.2.2.2.2 :=
  (authM5RecvTag_finishPure_fields_m5 P p.tag r).2.2.2.2
theorem PrepRecvFields.sameEph (h : PrepRecvFields P mst p) (s : IdealAuthSession S)
    (hs : p.matchedSess? = some s) : p.sameEph = (P.pow8 p.msg.ephAPk == P.pow8 s.ephAPk) := by
  rw [h.sameEphEq, hs]

end PrepRecvOps

theorem prepareAuthM5RecvOPKPure_fields_m5 {S : Setup} (checkAuth : Bool) (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (msg : PreKeyMsg)
    (mst : AuthM5State S) {p : PreparedAuthM5Recv S}
    (hp : prepareAuthM5RecvOPKPure checkAuth P k j o msg mst = some p) :
    PrepRecvFields P mst p := by
  unfold prepareAuthM5RecvOPKPure at hp
  cases hW : (checkAuth && mst.hyb.base.hasWonAuth) <;>
    simp only [hW, Bool.false_eq_true, ↓reduceIte] at hp
  swap; · cases hp
  split at hp; · cases hp
  next hHdr =>
  have hH : _ = false := Bool.eq_false_iff.mpr hHdr
  simp only [Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq] at hH
  repeat (split at hp <;> try cases hp)
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hH.1.1.2, hH.2,
    _, List.mem_of_find?_eq_some (by assumption)⟩

theorem prepareAuthM5RecvNoOPKPure_fields_m5 {S : Setup} (checkAuth : Bool) (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk) (msg : PreKeyMsg)
    (mst : AuthM5State S) {p : PreparedAuthM5Recv S}
    (hp : prepareAuthM5RecvNoOPKPure checkAuth P k j l msg mst = some p) :
    PrepRecvFields P mst p := by
  unfold prepareAuthM5RecvNoOPKPure at hp
  cases hW : (checkAuth && mst.hyb.base.hasWonAuth) <;>
    simp only [hW, Bool.false_eq_true, ↓reduceIte] at hp
  swap; · cases hp
  split at hp; · cases hp
  next hHdr =>
  have hH : _ = false := Bool.eq_false_iff.mpr hHdr
  simp only [Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq] at hH
  repeat (split at hp <;> try cases hp)
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hH.1.1.2, hH.2,
    _, List.mem_of_find?_eq_some (by assumption)⟩

end Proofs.SignalPqxdh.Security
