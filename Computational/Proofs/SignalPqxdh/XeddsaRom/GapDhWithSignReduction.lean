/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.XeddsaRom.Statements -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.XeddsaRom.HvzkSim
import VCVio.OracleComp.Constructions.SampleableType.Measure
import ProofLib.Solvers

/-!
# Reductions from `GapDhWithSignRo` to standalone `GapDH`

**Checked by Lean.** Combines the HVZK signing simulation bound (`gapDhWithSignRo_le_sim`) with two
black-box `GapDH` reductions: `gapDhAdv1A` guesses the Edwards public-key sign bit uniformly in one
run (`GapDhWithSignRoBound1A`), and `gapDhAdv1B` checks its first candidate against `ddhOracle`
before a fallback second run to eliminate the factor-2 sign-bit loss (`GapDhWithSignRoBound1B`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.XeddsaRom.GapDhWithSignReduction

open MeasureTheory (Measure IsProbabilityMeasure lintegral_const_mul lintegral_mono)
open scoped ENNReal OracleSpec.PrimitiveQuery
open OracleComp OracleSpec
open _root_.SignalPqxdh (
  Bytes Primitives PrimQuery primSpec primImpl PrimBaseSpec primBaseImpl isPrimQuery
  DdhQuery gapDhOracleSpec SigQuery sigOracleSpec
  GapDhAdv gapDhExp GapDH WellFormedPrimitivesδ sampleScalar32
)
open Computational.Proofs.SignalPqxdh.XeddsaRom.PrimeL25519 (clampedScalarZMod)
open Computational.Proofs.SignalPqxdh.XeddsaRom.Statements (
  sha512RoSpec Sha512RoComp sha512RoImpl xeddsaSignRo xeddsaVerifyRo primRoStep primRoImpl
  primBaseRoImpl XeddsaRomOracleSpec isRomPrimQuery isRomDdhChalQuery
  GapDhWithSignRoAdv GapDhWithSignRo XeddsaCurveWitness XeddsaCurveLaws
  GapDhWithSignRoBound1A GapDhWithSignRoBound1B
)
open Computational.Proofs.SignalPqxdh.XeddsaRom.HvzkSim (
  xeddsaSimSign gapDhWithSignSimRun gapDhWithSignSimExpAt gapDhWithSignSimExp
  gapDhWithSignRo_le_sim
)

private abbrev GDhSpec := PrimBaseSpec + gapDhOracleSpec
private abbrev GDhComp := StateT sha512RoSpec.QueryCache (OracleComp GDhSpec)

private def liftProbToGapDh {α : Type} (mx : ProbComp α) : OracleComp GDhSpec α :=
  simulateQ (fun k => liftM (GDhSpec.query (.inl (.inl k)))) mx

private theorem simulateQ_liftProbToGapDh {α : Type} (P : Primitives)
    (ddhImpl : QueryImpl gapDhOracleSpec ProbComp) (mx : ProbComp α) :
    simulateQ (primBaseImpl P + ddhImpl) (liftProbToGapDh mx) = mx := by
  induction mx using OracleComp.inductionOn with
  | pure _ => simp [liftProbToGapDh, simulateQ_pure]
  | query_bind k _ ih =>
    simp only [liftProbToGapDh, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, QueryImpl.add_apply_inl, primBaseImpl, QueryImpl.ofLift_apply]
    exact congrArg _ (funext ih)

private theorem isQueryBoundP_liftProbToGapDh {α : Type} (mx : ProbComp α)
    (pred : GDhSpec.Domain → Prop) [DecidablePred pred] (h0 : ∀ k, ¬ pred (.inl (.inl k))) :
    (liftProbToGapDh mx).IsQueryBoundP pred 0 := by
  induction mx using OracleComp.inductionOn with
  | pure _ => simp [liftProbToGapDh, simulateQ_pure]
  | query_bind k _ ih =>
    rw [liftProbToGapDh, simulateQ_bind]
    have hq : (liftM (GDhSpec.query (.inl (.inl k))) : OracleComp GDhSpec (Fin (k + 1))).IsQueryBoundP pred 0 := by
      rw [isQueryBoundP_query_iff]
      exact fun hp => absurd hp (h0 k)
    simpa only [liftProbToGapDh, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      Nat.zero_add] using isQueryBoundP_bind hq (fun u _ => ih u)

private def primStepInGapDh (P : Primitives) : QueryImpl primSpec GDhComp
  | .sigSign sk m r => StateT.mk fun c => liftProbToGapDh ((simulateQ sha512RoImpl (xeddsaSignRo P sk m r)).run c)
  | .sigVerify pk m sg => StateT.mk fun c => liftProbToGapDh ((simulateQ sha512RoImpl (xeddsaVerifyRo P pk m sg)).run c)
  | pq => StateT.mk fun c => (·, c) <$> (liftM (GDhSpec.query (.inl (.inr pq))) : OracleComp GDhSpec (primSpec.Range pq))

private def simStep (P : Primitives) (U : Bytes) (bSim : UInt8) : QueryImpl XeddsaRomOracleSpec GDhComp
  | .inl (.inl (.inl k)) => StateT.mk fun c => (·, c) <$> (liftM (GDhSpec.query (.inl (.inl k))) : OracleComp GDhSpec _)
  | .inl (.inl (.inr pq)) => primStepInGapDh P pq
  | .inl (.inr bs) => StateT.mk fun c => liftProbToGapDh ((sha512RoImpl bs).run c)
  | .inr (.inl (.sign m)) => StateT.mk fun c => liftProbToGapDh ((xeddsaSimSign P U bSim m).run c)
  | .inr (.inr dq) => StateT.mk fun c => (·, c) <$> (liftM (GDhSpec.query (.inr dq)) : OracleComp GDhSpec Bool)

private def simRunInGapDh (P : Primitives) (A : GapDhWithSignRoAdv) (bSim : UInt8) (U V : Bytes) :
    OracleComp GDhSpec Bytes :=
  (simulateQ (simStep P U bSim) (A.run U V)).run' ∅

private theorem simulateQ_simRunInGapDh (P : Primitives)
    (isValidDhTriple : Bytes → Bytes → Bytes → Bool) (A : GapDhWithSignRoAdv) (bSim : UInt8) (U V : Bytes) :
    let ddhImpl : QueryImpl gapDhOracleSpec ProbComp := fun (X, Y, Z) => pure (isValidDhTriple X Y Z)
    simulateQ (primBaseImpl P + ddhImpl) (simRunInGapDh P A bSim U V) =
      gapDhWithSignSimRun P isValidDhTriple U V bSim A := by
  intro ddhImpl
  let sigRo : QueryImpl sigOracleSpec Sha512RoComp := fun (.sign m) => xeddsaSimSign P U bSim m
  let ddhRo : QueryImpl gapDhOracleSpec Sha512RoComp := fun (X, Y, Z) => pure (isValidDhTriple X Y Z)
  have hstep (q : XeddsaRomOracleSpec.Domain) (c : sha512RoSpec.QueryCache) :
      simulateQ (primBaseImpl P + ddhImpl) ((simStep P U bSim q).run c) =
        ((primBaseRoImpl P + (sigRo + ddhRo)) q).run c := by
    rcases q with (((k | pq) | bs) | (⟨m⟩ | ⟨X, Y, Z⟩))
    · simp [simStep, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        primBaseImpl, primBaseRoImpl, QueryImpl.ofLift_apply, StateT.run_monadLift, map_eq_bind_pure_comp]
    · simp only [simStep, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr, primBaseRoImpl]
      cases pq <;> first
        | exact simulateQ_liftProbToGapDh P ddhImpl _
        | simp [primStepInGapDh, primRoImpl, primRoStep, simulateQ_map, simulateQ_query,
            OracleQuery.input_query, OracleQuery.cont_query, primBaseImpl, primImpl]
    · simp [simStep, simulateQ_liftProbToGapDh, primBaseRoImpl]
    · simp [simStep, simulateQ_liftProbToGapDh, sigRo]
    · simp [simStep, ddhImpl, ddhRo, simulateQ_map, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query]
  have hoa {α : Type} (oa : OracleComp XeddsaRomOracleSpec α) (c : sha512RoSpec.QueryCache) :
      simulateQ (primBaseImpl P + ddhImpl) ((simulateQ (simStep P U bSim) oa).run c) =
        (simulateQ (primBaseRoImpl P + (sigRo + ddhRo)) oa).run c := by
    induction oa using OracleComp.inductionOn generalizing c with
    | pure _ => simp [simulateQ_pure]
    | query_bind q _ ih =>
      rw [simulateQ_query_bind, StateT.run_bind, simulateQ_bind, simulateQ_query_bind, StateT.run_bind]
      change (simulateQ (primBaseImpl P + ddhImpl) ((simStep P U bSim q).run c) >>= _) = _
      rw [hstep q c]
      exact congrArg _ (funext fun p => ih p.1 p.2)
  unfold simRunInGapDh gapDhWithSignSimRun
  rw [StateT.run'_eq, StateT.run'_eq, simulateQ_map, hoa]

private theorem isQueryBoundP_simRunInGapDh (P : Primitives) (A : GapDhWithSignRoAdv) (bSim : UInt8) (U V : Bytes)
    {pIn : XeddsaRomOracleSpec.Domain → Prop} [DecidablePred pIn]
    {pOut : GDhSpec.Domain → Prop} [DecidablePred pOut] {n : ℕ}
    (hA : (A.run U V).IsQueryBoundP pIn n) (h0 : ∀ k, ¬ pOut (.inl (.inl k)))
    (hp : ∀ pq, pOut (.inl (.inr pq)) → pIn (.inl (.inl (.inr pq))))
    (hd : ∀ dq, pOut (.inr dq) → pIn (.inr (.inr dq))) :
    (simRunInGapDh P A bSim U V).IsQueryBoundP pOut n := by
  unfold simRunInGapDh
  rw [StateT.run'_eq, isQueryBoundP_map_iff]
  refine hA.simulateQ_run_StateT_of_step (fun q c => ?_) ∅
  rcases q with (((k | pq) | bs) | (⟨m⟩ | dq))
  · simp only [simStep, StateT.run, StateT.mk, isQueryBoundP_map_iff, isQueryBoundP_query_iff]
    exact fun h => absurd h (h0 k)
  · cases pq <;> first
      | exact (isQueryBoundP_liftProbToGapDh _ pOut h0).mono (Nat.zero_le _)
      | (dsimp only [simStep, primStepInGapDh, StateT.run, StateT.mk]
         rw [isQueryBoundP_map_iff, isQueryBoundP_query_iff]
         exact fun h => by simp [hp _ h])
  · exact (isQueryBoundP_liftProbToGapDh _ pOut h0).mono (Nat.zero_le _)
  · exact (isQueryBoundP_liftProbToGapDh _ pOut h0).mono (Nat.zero_le _)
  · simp only [simStep, StateT.run, StateT.mk, isQueryBoundP_map_iff, isQueryBoundP_query_iff]
    exact fun h => by simp [hd dq h]

private theorem isQueryBoundP_ddh_simRun (P : Primitives) {A : GapDhWithSignRoAdv} (hA : A.Bounded)
    (bSim : UInt8) (U V : Bytes) :
    (simRunInGapDh P A bSim U V).IsQueryBoundP (fun q => q.isRight = true) A.q_ddh :=
  isQueryBoundP_simRunInGapDh P A bSim U V (hA.1 U V) (by simp) (by simp) (by simp [isRomDdhChalQuery])

private theorem isQueryBoundP_prim_simRun (P : Primitives) {A : GapDhWithSignRoAdv} (hA : A.Bounded)
    (bSim : UInt8) (U V : Bytes) :
    (simRunInGapDh P A bSim U V).IsQueryBoundP (fun q => isPrimQuery q = true) A.q_prim :=
  isQueryBoundP_simRunInGapDh P A bSim U V (hA.2.2.1 U V) (by simp [isPrimQuery])
    (by simp [isRomPrimQuery]) (by simp [isPrimQuery])

private def gapDhExpAt (P : Primitives) (isValidDhTriple : Bytes → Bytes → Bytes → Bool)
    (pow8 : Bytes → Bytes) (u v : Bytes) (B : GapDhAdv) : ProbComp Bool := do
  let ddhImpl : QueryImpl gapDhOracleSpec ProbComp := fun (X, Y, Z) => pure (isValidDhTriple X Y Z)
  let Z ← simulateQ (primBaseImpl P + ddhImpl) (B.run (P.x25519Base u) (P.x25519Base v))
  return (pow8 Z == pow8 (P.x25519 u (P.x25519Base v)))

private theorem gapDhWithSignRo_of_pointwise {P : Primitives} (hWF : WellFormedPrimitivesδ P)
    (C : XeddsaCurveWitness P) {A : GapDhWithSignRoAdv} (hA : A.Bounded)
    (B : GapDhAdv) (c : ℝ≥0∞) (hc_top : c ≠ ⊤)
    (hpt : ∀ u v, 𝒟[gapDhWithSignSimExpAt P P.isValidDhTriple P.pow8 u v (C.edSign (clampedScalarZMod u)) A] {true} ≤
      c * 𝒟[gapDhExpAt P P.isValidDhTriple P.pow8 u v B] {true}) :
    GapDhWithSignRo P P.isValidDhTriple P.pow8 A ≤
      c.toReal * GapDH P P.isValidDhTriple P.pow8 B +
        Statements.xeddsaSimLoss A.q_sig (Statements.xeddsaChalBudget A.q_ro A.q_verify A.q_prim_sigSign) := by
  let : MeasurableSpace Bytes := ⊤
  let : MeasurableSpace Bool := ⊤
  have hbind (mx : ProbComp Bytes) (f g : Bytes → ProbComp Bool)
      (hfg : ∀ a, 𝒟[f a] {true} ≤ c * 𝒟[g a] {true}) :
      𝒟[mx >>= f] {true} ≤ c * 𝒟[mx >>= g] {true} := by
    rw [evalDist_bind_of_discrete, Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
      evalDist_bind_of_discrete, Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
      ← lintegral_const_mul c Measurable.of_discrete]
    exact lintegral_mono hfg
  have hsim := gapDhWithSignRo_le_sim P hWF C A hA
  have hdom := ENNReal.toReal_mono
    (ENNReal.mul_ne_top hc_top (ne_top_of_le_ne_top ENNReal.one_ne_top (evalDist_apply_le_one _ _)))
    (hbind sampleScalar32 _ _ fun u => hbind sampleScalar32 _ _ fun v => hpt u v)
  rw [ENNReal.toReal_mul] at hdom
  change (𝒟[gapDhWithSignSimExp P C P.isValidDhTriple P.pow8 A] {true}).toReal ≤
    c.toReal * GapDH P P.isValidDhTriple P.pow8 B at hdom
  linarith

/-! ## Single-run (`GapDhWithSignRoBound1A`) and DDH-checked (`GapDhWithSignRoBound1B`) reductions -/

/-- Single-run `GapDH` adversary that samples a uniform sign-bit guess for `simRunInGapDh`. -/
def gapDhAdv1A (P : Primitives) (A : GapDhWithSignRoAdv) : GapDhAdv where
  run U V := do
    let coin ← liftProbToGapDh ($ᵗ Bool)
    simRunInGapDh P A (if coin then 1 else 0) U V
  q_ddh := A.q_ddh
  q_prim := A.q_prim

/-- Single-run `2×` reduction from `GapDhWithSignRo` to standalone `GapDH`. -/
theorem gapDhWithSignRoBound1A_holds : GapDhWithSignRoBound1A := by
  intro P hWF ⟨C⟩ A hA
  have hB : (gapDhAdv1A P A).Bounded :=
    ⟨fun U V => (isQueryBoundP_bind (isQueryBoundP_liftProbToGapDh ($ᵗ Bool) _ (by simp))
        fun coin _ => isQueryBoundP_ddh_simRun P hA (if coin then 1 else 0) U V).mono (by dsimp [gapDhAdv1A]; bound_solve),
     fun U V => (isQueryBoundP_bind (isQueryBoundP_liftProbToGapDh ($ᵗ Bool) _ (by simp [isPrimQuery]))
        fun coin _ => isQueryBoundP_prim_simRun P hA (if coin then 1 else 0) U V).mono (by dsimp [gapDhAdv1A]; bound_solve)⟩
  refine ⟨gapDhAdv1A P A, hB, le_rfl, le_rfl, ?_⟩
  simpa using gapDhWithSignRo_of_pointwise hWF C hA (gapDhAdv1A P A) 2 (by norm_num) fun u v => by
    let : MeasurableSpace Bool := ⊤
    let f : Bool → ProbComp Bool := fun coin =>
      gapDhWithSignSimExpAt P P.isValidDhTriple P.pow8 u v (if coin then 1 else 0) A
    have hadv : gapDhExpAt P P.isValidDhTriple P.pow8 u v (gapDhAdv1A P A) = (($ᵗ Bool) >>= f) := by
      unfold gapDhExpAt gapDhAdv1A f gapDhWithSignSimExpAt
      dsimp only
      rw [simulateQ_bind, simulateQ_liftProbToGapDh, bind_assoc]
      exact congrArg _ (funext fun _ => by rw [simulateQ_simRunInGapDh])
    rw [hadv, ← prEvent_eq_evalDist_singleton, ← prEvent_eq_evalDist_singleton,
      prEvent_bind_eq_sum_fintype ($ᵗ Bool) f (· = true), Fintype.sum_bool,
      SampleableType.prEvent_uniformSample_eq_singleton, SampleableType.prEvent_uniformSample_eq_singleton,
      Fintype.card_bool, Nat.cast_ofNat, mul_add, ← mul_assoc, ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul, one_mul]
    rcases C.edSign_bool (clampedScalarZMod u) with h0 | h1
    · rw [h0]; exact le_add_self
    · rw [h1]; exact le_self_add

/-- Two-run `GapDH` adversary that tests the `bSim = 0` candidate against `ddhOracle` before falling
back to `bSim = 1`. -/
def gapDhAdv1B (P : Primitives) (A : GapDhWithSignRoAdv) : GapDhAdv where
  run U V := do
    let Z₀ ← simRunInGapDh P A 0 U V
    let ok : Bool ← liftM (GDhSpec.query (.inr (U, V, Z₀)))
    if ok then return Z₀ else simRunInGapDh P A 1 U V
  q_ddh := 2 * A.q_ddh + 1
  q_prim := 2 * A.q_prim

/-- Two-run DDH-checked `1×` reduction from `GapDhWithSignRo` to standalone `GapDH`. -/
theorem gapDhWithSignRoBound1B_holds : GapDhWithSignRoBound1B := by
  intro P hWF ⟨C⟩ A hA
  have hgo (pred : GDhSpec.Domain → Prop) [DecidablePred pred] (n k : ℕ)
      (hsim : ∀ b U V, (simRunInGapDh P A b U V).IsQueryBoundP pred n)
      (hdq : ∀ dq, pred (.inr dq) → 0 < k) (U V : Bytes) :
      ((gapDhAdv1B P A).run U V).IsQueryBoundP pred (2 * n + k) :=
    (isQueryBoundP_bind (hsim 0 U V) fun Z₀ _ =>
      isQueryBoundP_bind ((isQueryBoundP_query_iff ..).2 (hdq (U, V, Z₀))) fun ok _ =>
        by cases ok <;> [exact hsim 1 U V; simp]).mono (by bound_solve)
  have hB : (gapDhAdv1B P A).Bounded :=
    ⟨hgo _ A.q_ddh 1 (isQueryBoundP_ddh_simRun P hA) (fun _ _ => Nat.zero_lt_one),
     hgo _ A.q_prim 0 (isQueryBoundP_prim_simRun P hA) (fun _ h => by simp [isPrimQuery] at h)⟩
  refine ⟨gapDhAdv1B P A, hB, le_rfl, le_rfl, ?_⟩
  simpa using gapDhWithSignRo_of_pointwise hWF C hA (gapDhAdv1B P A) 1 ENNReal.one_ne_top fun u v => by
    let : MeasurableSpace Bytes := ⊤
    let : MeasurableSpace Bool := ⊤
    set m₀ := gapDhWithSignSimRun P P.isValidDhTriple (P.x25519Base u) (P.x25519Base v) 0 A
    set m₁ := gapDhWithSignSimExpAt P P.isValidDhTriple P.pow8 u v 1 A
    let k : Bytes → ProbComp Bool := fun Z₀ =>
      if P.pow8 Z₀ == P.pow8 (P.x25519 u (P.x25519Base v)) then pure true else m₁
    have hddh (Z : Bytes) : P.isValidDhTriple (P.x25519Base u) (P.x25519Base v) Z =
        (P.pow8 Z == P.pow8 (P.x25519 u (P.x25519Base v))) := by
      cases h : P.isValidDhTriple (P.x25519Base u) (P.x25519Base v) Z
      · exact (beq_eq_false_iff_ne.2 fun heq => Bool.false_ne_true (h ▸ (hWF.ddh_consistent u v Z).2 heq)).symm
      · exact (beq_iff_eq.2 ((hWF.ddh_consistent u v Z).1 h)).symm
    have hadv : gapDhExpAt P P.isValidDhTriple P.pow8 u v (gapDhAdv1B P A) = (m₀ >>= k) := by
      unfold gapDhExpAt gapDhAdv1B m₀ k m₁ gapDhWithSignSimExpAt
      dsimp only
      rw [simulateQ_bind, simulateQ_simRunInGapDh, bind_assoc]
      refine congrArg _ (funext fun Z₀ => ?_)
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, QueryImpl.add_apply_inr, pure_bind, hddh]
      cases hwin : (P.pow8 Z₀ == P.pow8 (P.x25519 u (P.x25519Base v))) <;>
        simp [simulateQ_simRunInGapDh, simulateQ_pure, hwin]
    rw [one_mul, hadv]
    rcases C.edSign_bool (clampedScalarZMod u) with h0 | h1
    · rw [h0]; unfold gapDhWithSignSimExpAt
      exact evalDist_bind_apply_mono_of_discrete m₀ _ k MeasurableSet.of_discrete fun Z₀ => by
        dsimp only [k]; cases (P.pow8 Z₀ == P.pow8 (P.x25519 u (P.x25519Base v))) <;> simp
    · rw [h1]
      have : IsProbabilityMeasure 𝒟[m₀] := ⟨evalDist_apply_univ_eq_one m₀⟩
      exact le_evalDist_bind_apply m₀ k Measurable.of_discrete MeasurableSet.of_discrete
        (Filter.Eventually.of_forall fun Z₀ => by
          dsimp only [k]; cases (P.pow8 Z₀ == P.pow8 (P.x25519 u (P.x25519Base v))) <;> [exact le_rfl; simp])

end Computational.Proofs.SignalPqxdh.XeddsaRom.GapDhWithSignReduction
