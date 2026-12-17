/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SpecLemmas.Pqxdh.Security.BoundProofDefs
public import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndGapDhGrow -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndGapDhStep -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs
import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhEvalEq
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndGapDhStepInit
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndGapDhEvalEq
import VCVio.EvalDist.Monad.Basic
import VCVio.OracleComp.EvalDist.Measure
import VCVio.CryptoFoundations.SecExp.Measure

/-!
# Evaluation Equivalence for Active One-Key `GapDhWithSign` Reduction

Proves parameter-sampler evaluation and distributional equivalence against flat-index decoding,
handler/finish evaluation equivalence, list-growth bounds, and `GapDhWithSignReal` advantage
equality between `(pqxdhKeyInd1KeyActiveCostedSims S).eval.gdh` and `fgKeyInd1KeyGapDhActiveAdv4`.
-/

set_option autoImplicit false

open OracleSpec OracleComp Function
open Finset (range sum_congr mem_range sum_range_add sum_range_succ sum_add_distrib sum_mul sum_comm)
open scoped ENNReal
open ReductionDsl (Ty Var Env Expr Comp CostedReduction handlerImpl)
open SignalPqxdh SignalPqxdh.LegacyCosted
open SignalPqxdh.Security (embedUnif embedPrim primQ)
open SignalPqxdh.Security.FgGapDh (GdhSimSpec FgKeyIndSimState unifGdh sampleIndexRange
  primGdhQ fgKeyIndStep fgRunAcceptOPKGdh koskBundleOkPrim)
open SignalPqxdh.Security.FgGapDh.Opk (fgRunAcceptOPKGdhOpk)
open SignalPqxdh.Security.FgGapDh1Key (GdhSignSimSpec FgKeyInd1KeySimState liftGdhToSign
  unifGdhSign runWithGdhSignStep)
open SignalPqxdh.Security.ReductionDsl.KeyInd
open scoped SignalPqxdh.Security.ReductionDsl.KeyInd SignalPqxdh.Security.ReductionDsl.KeyIndGapDh
open SignalPqxdh.Security.ReductionDsl.KeyIndGapDh hiding bind_congr
open SignalPqxdh.Security.ReductionDsl.KeyIndGapDh renaming bind_congr → gdh_bind_congr
open SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveBounds (gdhActiveAtomic_eval_eq)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow

namespace Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveGapDhEval

public section
section
set_option allowUnsafeReducibility true
attribute [local implicit_reducible] sigAndDdhOracle
end

/-! ## Parameter sampler evaluation and distributional equivalence -/

private abbrev ActP := FgActiveParams
private abbrev ActSt := FgKeyInd1KeyActiveSimState
private abbrev emptyAct := FgKeyInd1KeyActiveSimState.empty
private abbrev SimSt := FgKeyIndSimState
private abbrev gdhProg := fgKeyInd1KeyGapDhActiveAtomicProg
private abbrev gdhAdv4 := fgKeyInd1KeyGapDhActiveAdv4
private abbrev actStep := fgKeyInd1KeyActiveStep
private abbrev actFin := fgKeyInd1KeyActiveFinish
private abbrev flatIdx := fgActiveTotalIndexCount
private abbrev flatP := activeParamsFlat

private def paVal (pa : ActP) : paramsTy.denote :=
  (pa.U, (pa.V, (pa.Up, (pa.prinFlag, (pa.prinIdx, (pa.dhFlag,
    (pa.ephIdx, (pa.spkIdx, (pa.opkMode, (pa.opkIdx, pa.mode))))))))))

private def stVal {S : Setup} (pa : ActP) (stA : ActSt S) : gdh1KeyActiveStateTy.denote :=
  (sim1KeyStateToVal (paVal pa) stA.st1, (stA.resolvedPrin?, stA.sendOpkCnt))

private def encRS {S : Setup} (pa : ActP) (p : KeyIndResponse × ActSt S) :
    (Ty.prod keyIndRespTy gdh1KeyActiveStateTy).denote :=
  (keyIndRespToVal p.1, stVal pa p.2)

private def bernProb (A B : Nat) : ProbComp Bool :=
  if A = 0 then pure false else if B = 0 then pure true
  else if A ≤ B then do
    let x ← sampleIndexRange (A + B); let y1 ← sampleIndexRange A; let y2 ← sampleIndexRange A
    pure (decide (x < y1 + y2 + 1))
  else do
    let x ← sampleIndexRange (A + B); let y1 ← sampleIndexRange B; let y2 ← sampleIndexRange B
    pure (!decide (x < y1 + y2 + 1))

private def arm2Prob {α : Type} (w1 w2 : Nat) (p1 p2 : ProbComp α) : ProbComp α :=
  if w1 = 0 then p2 else if w2 = 0 then p1
  else do let sel ← bernProb w1 w2; if sel = true then p1 else p2

private def pairProb {α : Type} (M N : Nat) (dflt : α) (mk : Nat → Nat → α) : ProbComp α :=
  if M * N = 0 then pure dflt
  else do let i ← sampleIndexRange M; let j ← sampleIndexRange N; pure (mk i j)

private def initProb (S : Setup) (b : QueryBudget) (U V : Bytes) : ProbComp FgActiveParams :=
  let n_id := activeIdCount S b.q_on; let n_spk := activeSpkCount S b.q_on
  let n_opk := activeOpkCount S b.q_on; let n_send := activeSendCount S b.q_on
  let n_send_opk := activeSendOpkCount S b.q_on
  if fgActiveTotalIndexCount S b.q_on = 0 then pure (activeParamsZero b U V)
  else arm2Prob (n_id * n_spk + n_send * n_spk) (n_send * n_id + n_send_opk * n_opk)
    (arm2Prob (n_id * n_spk) (n_send * n_spk)
      (pairProb n_id n_spk (activeParamsDh1 b U V 0 0) (activeParamsDh1 b U V))
      (pairProb n_send n_spk (activeParamsDh3 b U V 0 0) (activeParamsDh3 b U V)))
    (arm2Prob (n_send * n_id) (n_send_opk * n_opk)
      (pairProb n_send n_id (activeParamsDh2 b U V 0 0) (activeParamsDh2 b U V))
      (pairProb n_send_opk n_opk (activeParamsDh4 b U V 0 0) (activeParamsDh4 b U V)))

private theorem fgEmbedPrim_bind {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β : Type}
    (m : OracleComp PrimBaseSpec α) (k : α → OracleComp PrimBaseSpec β) :
    SignalPqxdh.Security.FgGapDh.embedPrim (spec := spec) (m >>= k) =
      (SignalPqxdh.Security.FgGapDh.embedPrim (spec := spec) m >>=
        fun a => SignalPqxdh.Security.FgGapDh.embedPrim (spec := spec) (k a)) := by
  rw [FgGapDh_embedPrim_eq]
  induction m using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind _ _ ih => simp only [bind_assoc, embedPrim, construct_query_bind]; exact bind_congr ih

private theorem embedPrim_embedUnif_eq {α : Type} (m : ProbComp α) : embedPrim (embedUnif m) = unifGdh m := by
  rw [← FgGapDh_embedPrim_eq, ← FgGapDh_embedUnif_eq]; rfl

private theorem unifGdh_pure {α : Type} (x : α) : unifGdh (pure x : ProbComp α) = pure x := by
  simp [unifGdh, FgGapDh_embedUnif_eq, embedUnif, embedPrim]

private theorem unifGdh_bind {α β : Type} (m : ProbComp α) (f : α → ProbComp β) :
    unifGdh (m >>= f) = (unifGdh m >>= fun x => unifGdh (f x)) := by
  unfold unifGdh; rw [FgGapDh_embedUnif_eq]; unfold embedUnif
  rw [liftComp_bind, fgEmbedPrim_bind]; simp only [FgGapDh_embedUnif_eq, embedUnif]

private theorem bernC_eval {Δ : List PT} (A B : Nat) (env : Env Δ) :
    (bernoulliRatioGdhC A B).eval env = unifGdh (bernProb A B) := by
  unfold bernoulliRatioGdhC bernProb
  split_ifs
  · simp [Comp.eval, Expr.eval, unifGdh_pure]
  · simp [Comp.eval, Expr.eval, unifGdh_pure]
  all_goals
    simp only [bindV, gPrim_eval, sIndex_eval, Comp.eval, embedPrim_embedUnif_eq, unifGdh_bind, unifGdh_pure]
    exact bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => by
      simp [v, Expr.eval, Ext.step_wk', Ext.refl_wk', Env.get_succ', Env.get_zero']

private theorem arm2C_eval {Γ₁ : List PT} (uv : Var Γ₁ (.prod (B 32) (B 32)))
    (U V : Bytes) {α : PT} (w1 w2 : Nat)
    (c1 c2 : ∀ {Δ' : List PT} [Ext Γ₁ Δ'], Comp pqxdhOps pqGapDhIface Δ' α)
    (p1 p2 : ProbComp α.denote)
    (hc1 : ∀ {Δ' : List PT} [Ext Γ₁ Δ'] (env' : Env Δ'), env'.get (Ext.wk uv) = (U, V) → (c1 (Δ' := Δ')).eval env' = unifGdh p1)
    (hc2 : ∀ {Δ' : List PT} [Ext Γ₁ Δ'] (env' : Env Δ'), env'.get (Ext.wk uv) = (U, V) → (c2 (Δ' := Δ')).eval env' = unifGdh p2)
    {Δ : List PT} [Ext Γ₁ Δ] (env : Env Δ) (huv : env.get (Ext.wk uv) = (U, V)) :
    (chooseArm2C (Γ₁ := Γ₁) (Δ := Δ) w1 w2 c1 c2).eval env = unifGdh (arm2Prob w1 w2 p1 p2) := by
  unfold chooseArm2C arm2Prob
  split_ifs
  · exact hc2 env huv
  · exact hc1 env huv
  · simp only [bindV, Comp.eval, bernC_eval, unifGdh_bind]
    refine bind_congr fun sel => ?_
    have huv' : (Env.cons sel env).get (Ext.wk (Δ := .bool :: Δ) uv) = (U, V) := by
      simpa [Ext.step_wk', Env.get_succ'] using huv
    cases sel <;> simp [v, Expr.eval, Ext.refl_wk', Env.get_zero', hc1 (.cons _ env) huv', hc2 (.cons _ env) huv']

private theorem initC_eval (S : Setup) (b : QueryBudget) {Γ₁ Δ : List PT} [Ext Γ₁ Δ]
    (uv : Var Γ₁ (.prod (B 32) (B 32))) (env : Env Δ) (U V : Bytes) (huv : env.get (Ext.wk uv) = (U, V)) :
    (initParams1KeyActiveC S b (Δ := Δ) uv).eval env = unifGdh (paVal <$> initProb S b U V) := by
  have hMapChoose (w1 w2 : Nat) (q1 q2 : ProbComp FgActiveParams) :
      (paVal <$> arm2Prob w1 w2 q1 q2) = arm2Prob w1 w2 (paVal <$> q1) (paVal <$> q2) := by
    unfold arm2Prob; split_ifs
    · rfl
    · rfl
    · simp only [map_eq_bind_pure_comp, bind_assoc]; exact bind_congr fun sel => by cases sel <;> rfl
  have hMapPair (M N : Nat) (dflt : FgActiveParams) (mk : Nat → Nat → FgActiveParams) :
      (paVal <$> pairProb M N dflt mk) = pairProb M N (paVal dflt) (fun i j => paVal (mk i j)) := by
    unfold pairProb; split_ifs <;> simp [map_eq_bind_pure_comp, bind_assoc]
  unfold initParams1KeyActiveC initProb; dsimp only
  by_cases htot : fgActiveTotalIndexCount S b.q_on = 0
  · simp [htot, v, Comp.eval, Expr.eval, huv, paMk, paVal, activeParamsZero, unifGdh_pure]
  · simp only [htot, ↓reduceIte, hMapChoose, hMapPair]
    refine arm2C_eval uv U V _ _ _ _ _ _
      (fun env' huv' => arm2C_eval uv U V _ _ _ _ _ _ (fun env'' huv'' => ?_) (fun env'' huv'' => ?_) env' huv')
      (fun env' huv' => arm2C_eval uv U V _ _ _ _ _ _ (fun env'' huv'' => ?_) (fun env'' huv'' => ?_) env' huv')
      env huv
    all_goals
      unfold pairProb; split_ifs
      · simp [v, Comp.eval, Expr.eval, huv'', paMk, paVal,
          activeParamsDh1, activeParamsDh2, activeParamsDh3, activeParamsDh4, unifGdh_pure]
      · simp only [bindV, gPrim_eval, sIndex_eval, Comp.eval, embedPrim_embedUnif_eq, unifGdh_bind, unifGdh_pure]
        exact bind_congr fun _ => bind_congr fun _ => by
          simp [v, Expr.eval, Ext.step_wk', Ext.refl_wk', Env.get_succ', Env.get_zero', huv'', paMk,
            paVal, activeParamsDh1, activeParamsDh2, activeParamsDh3, activeParamsDh4]

private theorem simQ_unifGdhSign {α : Type} (primImpl0 : QueryImpl primSpec ProbComp)
    (chalImpl : QueryImpl sigAndDdhSpec ProbComp) (mx : ProbComp α) :
    simulateQ ((QueryImpl.ofLift unifSpec ProbComp + primImpl0) + chalImpl) (unifGdhSign mx) = mx := by
  unfold unifGdhSign unifGdh; rw [FgGapDh_embedUnif_eq, FgGapDh_embedPrim_eq]; unfold embedUnif
  induction mx using OracleComp.inductionOn with
  | pure _ => simp [embedPrim, liftGdhToSign_pure]
  | query_bind k _ ih =>
    rw [liftComp_bind, liftComp_query]
    change simulateQ _ (liftGdhToSign (embedPrim ((id <$> liftM (OracleSpec.query (spec := PrimBaseSpec) (.inl k))) >>= _))) = _
    rw [id_map]; simp only [embedPrim, construct_query_bind]
    change simulateQ _ (liftGdhToSign (liftM (OracleSpec.query (spec := GdhSimSpec) (.inl (.inl k))) >>= _)) = _
    rw [liftGdhToSign_bind, liftGdhToSign_query_inl, simulateQ_bind]; simp; exact bind_congr ih

private theorem evalDist_sampleIdx_bind {β : Type} [MeasurableSpace β] [DiscreteMeasurableSpace β]
    {N : ℕ} (hN : 0 < N) (g : ℕ → ProbComp β) (z : β) :
    𝒟[sampleIndexRange N >>= g] {z} = ∑ k ∈ range N, 𝒟[g k] {z} * (N : ℝ≥0∞)⁻¹ := by
  have _ : NeZero N := ⟨Nat.ne_of_gt hN⟩
  simp only [sampleIndexRange, hN, ↓reduceDIte, bind_assoc, pure_bind]
  rw [evalDist_bind_of_discrete, MeasureTheory.Measure.bind_apply (MeasurableSet.singleton z)
    (Measurable.of_discrete).aemeasurable, MeasureTheory.lintegral_fintype]
  simp_rw [SampleableType.evalDist_uniformSample_singleton, Fintype.card_fin]
  exact Fin.sum_univ_eq_sum_range (fun k => 𝒟[g k] {z} * (N : ℝ≥0∞)⁻¹) N

private theorem mul_evalDist_sampleIdx {β : Type} [MeasurableSpace β] [DiscreteMeasurableSpace β]
    {N : ℕ} (hN : 0 < N) (f : ℕ → ProbComp β) (z : β) :
    (N : ℝ≥0∞) * 𝒟[sampleIndexRange N >>= f] {z} = ∑ i ∈ range N, 𝒟[f i] {z} := by
  rw [evalDist_sampleIdx_bind hN, ← sum_mul, ← mul_assoc, mul_comm (N : ℝ≥0∞), mul_assoc,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)) (ENNReal.natCast_ne_top N), mul_one]

private theorem sum_mul_div_mod (M N : ℕ) (g : ℕ → ℕ → ℝ≥0∞) :
    ∑ k ∈ range (M * N), g (k / N) (k % N) = ∑ i ∈ range M, ∑ j ∈ range N, g i j := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_one_mul, sum_range_add, ih, sum_range_succ]; congr 1
    refine sum_congr rfl fun j hj => ?_; have hj' := mem_range.mp hj
    rw [Nat.add_comm (m * N) j, Nat.add_mul_div_right j m (by omega), Nat.div_eq_of_lt hj',
      Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj']

private theorem sum_sq_add_one (m : ℕ) : (∑ y1 ∈ range m, ∑ y2 ∈ range m, (y1 + y2 + 1)) = m * m * m := by
  have hOdd : ∀ n, ∑ x ∈ range n, (2 * x + 1) = n * n := fun n => by
    induction n with | zero => simp | succ k ih => rw [sum_range_succ, ih]; ring
  induction m with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]; simp_rw [sum_range_succ]; rw [sum_add_distrib, ih]
    have hC : (∑ x ∈ range k, (x + k + 1)) + ∑ x ∈ range k, (k + x + 1) =
        (∑ x ∈ range k, (2 * x + 1)) + ∑ _x ∈ range k, (2 * k + 1) := by
      rw [← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by omega
    have h1 := hOdd k; have h2 : ∑ _x ∈ range k, (2 * k + 1) = k * (2 * k + 1) := by simp
    nlinarith

private theorem bernCube_scaled {β : Type} [MeasurableSpace β] [DiscreteMeasurableSpace β]
    {M K : ℕ} (hM : 0 < M) (hMK : M + M ≤ K) (pT pF : ProbComp β) (z : β) :
    (K : ℝ≥0∞) * 𝒟[sampleIndexRange K >>= fun x =>
        sampleIndexRange M >>= fun y1 => sampleIndexRange M >>= fun y2 =>
          if decide (x < y1 + y2 + 1) = true then pT else pF] {z} =
      (M : ℝ≥0∞) * 𝒟[pT] {z} + ((K - M : ℕ) : ℝ≥0∞) * 𝒟[pF] {z} := by
  have hM0 : (M : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
  have hMtop : (M : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top M
  have hSplitLt : ∀ c ≤ K, (∑ x ∈ range K, if x < c then 𝒟[pT] {z} else 𝒟[pF] {z}) =
      (c : ℝ≥0∞) * 𝒟[pT] {z} + ((K - c : ℕ) : ℝ≥0∞) * 𝒟[pF] {z} := fun c hc => by
    conv_lhs => rw [← Nat.add_sub_of_le hc]
    rw [sum_range_add]; congr 1
    · trans (∑ _ ∈ range c, 𝒟[pT] {z}); · exact sum_congr rfl fun y hy => by simp [mem_range.mp hy]
      simp
    · trans (∑ _ ∈ range (K - c), 𝒟[pF] {z}); · exact sum_congr rfl fun y _ => by simp [show ¬(c + y < c) by omega]
      simp
  have hSubSum : (∑ y1 ∈ range M, ∑ y2 ∈ range M, (K - (y1 + y2 + 1))) = M * M * (K - M) := by
    have hAdd : (∑ y1 ∈ range M, ∑ y2 ∈ range M, (K - (y1 + y2 + 1))) +
        (∑ y1 ∈ range M, ∑ y2 ∈ range M, (y1 + y2 + 1)) = M * M * K := by
      rw [← sum_add_distrib]
      trans (∑ _ ∈ range M, M * K)
      · refine sum_congr rfl fun y1 hy1 => ?_; rw [← sum_add_distrib]
        trans (∑ _ ∈ range M, K)
        · exact sum_congr rfl fun y2 hy2 => by have := mem_range.mp hy1; have := mem_range.mp hy2; omega
        simp
      simp [Nat.mul_assoc]
    rw [sum_sq_add_one] at hAdd; have hmK : M ≤ K := by omega
    zify [hmK] at hAdd ⊢; nlinarith
  rw [mul_evalDist_sampleIdx (by omega : 0 < K)]
  have hInner : ∀ x ∈ range K, 𝒟[sampleIndexRange M >>= fun y1 => sampleIndexRange M >>= fun y2 =>
      if decide (x < y1 + y2 + 1) = true then pT else pF] {z} =
      (∑ y1 ∈ range M, ∑ y2 ∈ range M, if x < y1 + y2 + 1 then 𝒟[pT] {z} else 𝒟[pF] {z}) *
        (M : ℝ≥0∞)⁻¹ * (M : ℝ≥0∞)⁻¹ := fun x _ => by
    simp_rw [evalDist_sampleIdx_bind hM, ← sum_mul]; congr 1; congr 1
    exact sum_congr rfl fun y1 _ => sum_congr rfl fun y2 _ => by by_cases h : x < y1 + y2 + 1 <;> simp [h]
  rw [sum_congr rfl hInner]; simp_rw [← sum_mul]; rw [sum_comm]
  have hSumEq : (∑ y1 ∈ range M, ∑ x ∈ range K, ∑ y2 ∈ range M, if x < y1 + y2 + 1 then 𝒟[pT] {z} else 𝒟[pF] {z}) =
      ((M * M * M : ℕ) : ℝ≥0∞) * 𝒟[pT] {z} + ((M * M * (K - M) : ℕ) : ℝ≥0∞) * 𝒟[pF] {z} := by
    have h1 (y1 : ℕ) (hy1 : y1 ∈ range M) :
        (∑ x ∈ range K, ∑ y2 ∈ range M, if x < y1 + y2 + 1 then 𝒟[pT] {z} else 𝒟[pF] {z}) =
        ∑ y2 ∈ range M, (((y1 + y2 + 1 : ℕ) : ℝ≥0∞) * 𝒟[pT] {z} + ((K - (y1 + y2 + 1) : ℕ) : ℝ≥0∞) * 𝒟[pF] {z}) := by
      rw [sum_comm]
      exact sum_congr rfl fun y2 hy2 => hSplitLt _ (by have := mem_range.mp hy1; have := mem_range.mp hy2; omega)
    rw [sum_congr rfl h1]; simp_rw [sum_add_distrib, ← sum_mul, ← Nat.cast_sum]; rw [sum_sq_add_one M, hSubSum]
  rw [hSumEq]
  let cM : ℝ≥0∞ := M
  have hCancel (c : ℝ≥0∞) : (cM * cM * c) * cM⁻¹ * cM⁻¹ = c := by
    rw [mul_comm (cM * cM) c, mul_assoc c, mul_assoc cM cM cM⁻¹,
      ENNReal.mul_inv_cancel hM0 hMtop, mul_one, mul_assoc c, ENNReal.mul_inv_cancel hM0 hMtop, mul_one]
  simp only [Nat.cast_mul, add_mul, mul_assoc]
  rw [show cM * (cM * (cM * (𝒟[pT] {z} * (cM⁻¹ * cM⁻¹)))) = (cM * cM * (cM * 𝒟[pT] {z})) * cM⁻¹ * cM⁻¹ by ring,
    show cM * (cM * (((K - M : ℕ) : ℝ≥0∞) * (𝒟[pF] {z} * (cM⁻¹ * cM⁻¹)))) =
      (cM * cM * (((K - M : ℕ) : ℝ≥0∞) * 𝒟[pF] {z})) * cM⁻¹ * cM⁻¹ by ring, hCancel, hCancel]

private theorem arm2_scaled {α β : Type} [MeasurableSpace β] [DiscreteMeasurableSpace β]
    (w1 w2 : ℕ) (p1 p2 : ProbComp α) (g : α → ProbComp β) (z : β) :
    ((w1 + w2 : ℕ) : ℝ≥0∞) * 𝒟[arm2Prob w1 w2 p1 p2 >>= g] {z} =
      (w1 : ℝ≥0∞) * 𝒟[p1 >>= g] {z} + (w2 : ℝ≥0∞) * 𝒟[p2 >>= g] {z} := by
  unfold arm2Prob bernProb
  by_cases hw1 : w1 = 0; · simp [hw1]
  by_cases hw2 : w2 = 0; · simp [hw1, hw2]
  simp only [hw1, hw2, ↓reduceIte, bind_assoc]
  by_cases hle : w1 ≤ w2
  · simp only [hle, ↓reduceIte, bind_assoc, pure_bind]
    rw [show (sampleIndexRange (w1 + w2) >>= fun x => sampleIndexRange w1 >>= fun y1 =>
          sampleIndexRange w1 >>= fun y2 => (if decide (x < y1 + y2 + 1) = true then p1 else p2) >>= g) =
        (sampleIndexRange (w1 + w2) >>= fun x => sampleIndexRange w1 >>= fun y1 =>
          sampleIndexRange w1 >>= fun y2 => if decide (x < y1 + y2 + 1) = true then p1 >>= g else p2 >>= g) from
        bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => by split_ifs <;> rfl,
      bernCube_scaled (Nat.pos_of_ne_zero hw1) (by omega), Nat.add_sub_cancel_left]
  · simp only [hle, ↓reduceIte, bind_assoc, pure_bind]
    rw [show (sampleIndexRange (w1 + w2) >>= fun x => sampleIndexRange w2 >>= fun y1 =>
          sampleIndexRange w2 >>= fun y2 => (if (!decide (x < y1 + y2 + 1)) = true then p1 else p2) >>= g) =
        (sampleIndexRange (w1 + w2) >>= fun x => sampleIndexRange w2 >>= fun y1 =>
          sampleIndexRange w2 >>= fun y2 => if decide (x < y1 + y2 + 1) = true then p2 >>= g else p1 >>= g) from
        bind_congr fun x => bind_congr fun y1 => bind_congr fun y2 => by cases decide (x < y1 + y2 + 1) <;> rfl,
      bernCube_scaled (Nat.pos_of_ne_zero hw2) (by omega), Nat.add_sub_cancel_right, add_comm]

private theorem pair_scaled {α β : Type} [MeasurableSpace β] [DiscreteMeasurableSpace β]
    (M N : ℕ) (dflt : α) (mk : ℕ → ℕ → α) (g : α → ProbComp β) (z : β) :
    ((M * N : ℕ) : ℝ≥0∞) * 𝒟[pairProb M N dflt mk >>= g] {z} = ∑ k ∈ range (M * N), 𝒟[g (mk (k / N) (k % N))] {z} := by
  unfold pairProb; by_cases h0 : M * N = 0; · simp [h0]
  simp only [h0, ↓reduceIte, bind_assoc, pure_bind]
  have hPos := Nat.pos_of_ne_zero h0
  rw [Nat.cast_mul, mul_comm (M : ℝ≥0∞) (N : ℝ≥0∞), mul_assoc,
    mul_evalDist_sampleIdx (Nat.pos_of_mul_pos_right hPos), Finset.mul_sum]
  simp_rw [mul_evalDist_sampleIdx (Nat.pos_of_mul_pos_left hPos)]
  exact (sum_mul_div_mod M N (fun i j => 𝒟[g (mk i j)] {z})).symm

private theorem initProb_bind {β : Type} [MeasurableSpace β] [DiscreteMeasurableSpace β]
    (S : Setup) (b : QueryBudget) (U V : Bytes) (g : ActP → ProbComp β) (z : β) :
    𝒟[initProb S b U V >>= g] {z} =
      𝒟[sampleIndexRange (flatIdx S b.q_on) >>= fun idx => g (flatP S b U V idx)] {z} := by
  by_cases htot : flatIdx S b.q_on = 0
  · simp [initProb, flatIdx, flatP, htot, sampleIndexRange, activeParamsFlat_eq_zero S b U V 0 htot]
  rw [← ENNReal.mul_right_inj (Nat.cast_ne_zero.mpr htot) (ENNReal.natCast_ne_top _),
    mul_evalDist_sampleIdx (Nat.pos_of_ne_zero htot)]
  unfold initProb; simp only [htot, ↓reduceIte]
  let n_id := activeIdCount S b.q_on; let n_spk := activeSpkCount S b.q_on
  let n_opk := activeOpkCount S b.q_on; let n_send := activeSendCount S b.q_on
  let n_send_opk := activeSendOpkCount S b.q_on
  let nA := n_id * n_spk; let nC := n_send * n_spk; let nB := n_send * n_id; let nD := n_send_opk * n_opk
  have hTotEq : flatIdx S b.q_on = (nA + nC) + (nB + nD) := by
    dsimp only [flatIdx, fgActiveTotalIndexCount, nA, nC, nB, nD, n_id, n_spk, n_opk, n_send, n_send_opk]; omega
  conv_lhs => rw [hTotEq]
  rw [arm2_scaled (nA + nC) (nB + nD), arm2_scaled nA nC, arm2_scaled nB nD,
    pair_scaled n_id n_spk, pair_scaled n_send n_spk, pair_scaled n_send n_id, pair_scaled n_send_opk n_opk,
    show flatIdx S b.q_on = nA + nC + nB + nD from rfl,
    sum_range_add, sum_range_add, sum_range_add, ← add_assoc]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
  · exact sum_congr rfl fun k hk => by rw [flatP, activeParamsFlat_dh1 S b U V k (mem_range.mp hk)]
  · exact sum_congr rfl fun k hk => by
      have hd := activeParamsFlat_dh3 S b U V (nA + k) (Nat.not_lt.mpr (Nat.le_add_right _ _)) (Nat.add_lt_add_left (mem_range.mp hk) nA)
      dsimp only at hd; rw [Nat.add_sub_cancel_left] at hd; rw [flatP, hd]
  · exact sum_congr rfl fun k hk => by
      have hd := activeParamsFlat_dh2 S b U V (nA + nC + k) (Nat.not_lt.mpr (Nat.le_add_right _ _)) (Nat.add_lt_add_left (mem_range.mp hk) (nA + nC))
      dsimp only at hd; rw [Nat.add_sub_cancel_left] at hd; rw [flatP, hd]
  · exact sum_congr rfl fun k hk => by
      have hd := activeParamsFlat_dh4 S b U V (nA + nC + nB + k) (Nat.not_lt.mpr (Nat.le_add_right _ _)) (Nat.add_lt_add_left (mem_range.mp hk) (nA + nC + nB))
      dsimp only at hd; rw [Nat.add_sub_cancel_left] at hd; rw [flatP, hd]

/-! ## Handler and finish evaluation equivalence -/

@[local simp] private theorem optNatMatchesE_eval {Γ : List PT}
    (tpOpt : Expr pqxdhOps Γ (.opt .nat)) (u : Expr pqxdhOps Γ .nat) (env : Env Γ) :
    (optNatMatchesE tpOpt u).eval env = optNatMatches (tpOpt.eval env) (u.eval env) := by
  unfold optNatMatchesE optNatMatches eLet2 eLet eCaseOpt
  rcases h : tpOpt.eval env with _ | t <;>
    simp [Expr.eval, v, h, Env.get_zero', Env.get_succ', Ext.step_wk', Ext.refl_wk', natEq_eval]

private def dummyPa2 (pa : ActP) : params2Ty.denote :=
  (pa.U, (pa.V, (pa.Up, (none, (false, (none, (none, (pa.opkMode, (none, 1)))))))))

private theorem callGdh_eval {S : Setup} (K : Nat) {Δ : List PT}
    (stAV : Var Δ gdh1KeyActiveStateTy) (qV : Var Δ keyIndQueryTy) (env : Env Δ)
    (pa : ActP) (stA : ActSt S) (q : KeyIndQuery S)
    (f : SimSt S → OracleComp GdhSimSpec (KeyIndResponse × SimSt S))
    (hst : env.get stAV = stVal pa stA) (hq : env.get qV = keyIndQueryToVal q)
    (hGdh : (gdhHandle S K).eval
        (.cons (params2ToFlat S (dummyPa2 pa), simStateToVal stA.st1.sim) (.cons (keyIndQueryToVal q) .nil)) =
      encGdhRS (params2ToFlat S (dummyPa2 pa)) <$> f stA.st1.sim) :
    (callGdhActiveHandle S K stAV qV).eval env = encRS pa <$> liftSimStep1KeyActive f stA := by
  let pa2 := dummyPa2 pa
  have hInB : InBoundsParams2 S pa2 :=
    Or.inr ⟨by simp [pa2, dummyPa2], by simp [pa2, dummyPa2], by simp [pa2, dummyPa2], by simp [pa2, dummyPa2]⟩
  have hEq2 := (gdhHandle2_eval_map_eq S K pa2 hInB (simStateToVal stA.st1.sim) q).1
  unfold callGdhActiveHandle liftSimStep1KeyActive
  simp only [letV_eval, bindV, Comp.eval, renameComp_eval, pullEnv_twoVarRen, liftGdhComp_eval,
    v, Expr.eval, Ext.step_wk', Ext.refl_wk', Env.get_zero', Env.get_succ', hst, hq,
    stVal, sim1KeyStateToVal, pa2Mk, paU, paV, paUp, paOpkMode, paVal]
  have hMap :
      (liftGdhToSign ((gdhHandle2 S K).eval
        (.cons (pa2, simStateToVal stA.st1.sim) (.cons ((keyIndCodec S).qenc q) .nil))) >>= fun res =>
        pure (res.1, (((paVal pa, res.2.2), stA.st1.sigBudget), (stA.resolvedPrin?, stA.sendOpkCnt)))) =
      liftGdhToSign ((fun r : keyIndRespTy.denote × (paramsTy.denote × simTy.denote) =>
          (r.1, (((paVal pa, r.2.2), stA.st1.sigBudget), (stA.resolvedPrin?, stA.sendOpkCnt)))) <$>
        ((fun r : keyIndRespTy.denote × gdhState2Ty.denote => (r.1, (params2ToFlat S r.2.1, r.2.2))) <$>
          (gdhHandle2 S K).eval (.cons (pa2, simStateToVal stA.st1.sim) (.cons ((keyIndCodec S).qenc q) .nil)))) := by
    simp only [map_eq_bind_pure_comp, liftGdhToSign_bind, liftGdhToSign_pure, bind_assoc, pure_bind, comp_def]
  change (liftGdhToSign ((gdhHandle2 S K).eval
    (.cons (pa2, simStateToVal stA.st1.sim) (.cons ((keyIndCodec S).qenc q) .nil))) >>= fun res =>
    pure (res.1, (((paVal pa, res.2.2), stA.st1.sigBudget), (stA.resolvedPrin?, stA.sendOpkCnt)))) = _
  rw [hMap, hEq2, show (keyIndCodec S).qenc q = keyIndQueryToVal q from rfl, hGdh]
  simp only [map_eq_bind_pure_comp, liftGdhToSign_bind, liftGdhToSign_pure, bind_assoc, pure_bind,
    comp_def, encGdhRS, encRS, stVal, sim1KeyStateToVal]

private theorem finish_eval (S : Setup) (K : Nat) (a : Bool) (pa : ActP)
    (stA : ActSt S) (hMode : pa.mode = 0 ∨ pa.mode = 1 ∨ pa.mode = 2 ∨ pa.mode = 3)
    (hB : FgSimListsBounded stA.st1.sim K) :
    (gdh1KeyActiveFinish S K).eval (.cons (stVal pa stA) (.cons a .nil)) = fgKeyInd1KeyActiveFinish pa S K stA := by
  have hEq : (gdh1KeyActiveFinish S K).eval (.cons (stVal pa stA) (.cons a .nil)) =
      liftGdhToSign ((gdhFinish S K).eval (.cons (paVal pa, simStateToVal stA.st1.sim) (.cons a .nil))) := by
    simp [gdh1KeyActiveFinish, stVal, sim1KeyStateToVal, letV_eval, renameComp_eval, pullEnv_twoVarRen,
      liftGdhComp_eval, v, Expr.eval, Env.get_zero', Env.get_succ', Ext.refl_wk']
  rw [hEq]; unfold fgKeyInd1KeyActiveFinish
  rcases hMode with h0 | h1 | h2 | h3
  · rw [gdhFinish_eval_mode0 S K a (paVal pa) stA.st1.sim h0 hB.advKeyPows_le hB.base_le]; simp [h0, paVal]
  · rw [gdhFinish_eval_mode1 S K a (paVal pa) stA.st1.sim h1]; simp [h1, paVal]
  · rw [gdhFinish_eval_mode2 S K a (paVal pa) stA.st1.sim h2]; simp [h2, paVal]
  · rw [gdhFinish_eval_mode3 S K a (paVal pa) stA.st1.sim h3]; simp [h3, paVal]

local macro "rs_simp" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [$xs,*, encRS, stVal, sim1KeyStateToVal, paVal, keyIndRespToVal, simStateToVal])

private theorem initPrin_eval {S : Setup} (K : Nat) {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (stAV : Var Γ₁ gdh1KeyActiveStateTy) (uV : Var Γ₂ .nat) (env : Env Δ)
    (pa : ActP) (stA : ActSt S) (u : Fin S.N_id)
    (hst : env.get (Ext.wk stAV) = stVal pa stA) (hu : env.get (Ext.wk uV) = u.val)
    (hB : FgSimListsBounded stA.st1.sim K) :
    (initPrin1KeyActiveGdhB K stAV uV).eval env =
      encRS pa <$> fgInitPrin1KeyActiveGdh pa.prinFlag pa.prinIdx pa.Up u stA := by
  unfold initPrin1KeyActiveGdhB fgInitPrin1KeyActiveGdh
  simp only [letV_eval, bindV, Comp.eval, liftGdhComp_gPrim_sBytes32_eval, liftGdhComp_gPrim_qX25519Base_eval]
  gdh_simp [hst, hu, stVal, sim1KeyStateToVal, paVal, List.take_of_length_le, List.length_map, hB.base_le.principals_le]
  by_cases h : (stA.st1.sim.base.principals.any fun x => x.1 == ↑u) = true
  · rs_simp [h]
  · simp only [h, Bool.false_eq_true, ↓reduceIte, map_eq_bind_pure_comp, bind_assoc, pure_bind]
    exact bind_congr fun _ => bind_congr fun _ => by rs_simp [keyIndStateToVal, principalEntryToVal]

private theorem genSpk_eval {S : Setup} (K : Nat) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    (paV : Var Γ₁ paramsTy) (smV : Var Γ₂ simTy) (bStV : Var Γ₃ keyIndStateTy)
    (xV : Var Γ₄ (.prod .nat .nat)) (env : Env Δ) (pa : ActP) (st : SimSt S)
    (u : Fin S.N_id) (j : Fin S.N_recv) (hpa : env.get (Ext.wk paV) = paVal pa)
    (hsm : env.get (Ext.wk smV) = simStateToVal st) (hbSt : env.get (Ext.wk bStV) = keyIndStateToVal st.base)
    (hx : env.get (Ext.wk xV) = (u.val, j.val)) (hB : FgSimListsBounded st K) :
    (genSpkGdhActiveB K paV smV bStV xV).eval env = encSimRS <$> fgGenSpkActiveGdh pa.spkIdx pa.V u j st := by
  unfold genSpkGdhActiveB fgGenSpkActiveGdh
  gdh_simp [hpa, hsm, hbSt, hx, paVal, List.take_of_length_le, List.length_map,
    hB.base_le.principals_le, hB.base_le.spkBundles_le, nat2_beq, unifGdh, sampleScalar32, primGdhQ]
  by_cases h : (st.base.spkBundles.any fun x => x.1.1 == ↑u && x.1.2 == ↑j) = true
  · simp [h, encSimRS, keyIndRespToVal, simStateToVal]
  · rcases hf : st.base.principals.find? (fun x => x.1 == ↑u) with _ | ⟨_, _⟩
    · simp [h, hf, encSimRS, keyIndRespToVal, simStateToVal]
    · simp only [h, hf, Bool.false_eq_true, ↓reduceIte, Option.map_some, map_eq_bind_pure_comp, bind_assoc, pure_bind]
      exact bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr fun _ =>
        bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => by
          simp [encSimRS, keyIndRespToVal, simStateToVal, keyIndStateToVal, spkBundleEntryToVal]

private theorem genSpk1_eval {S : Setup} (K : Nat) {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (stAV : Var Γ₁ gdh1KeyActiveStateTy) (xV : Var Γ₂ (.prod .nat .nat)) (env : Env Δ)
    (pa : ActP) (stA : ActSt S) (u : Fin S.N_id) (j : Fin S.N_recv)
    (hst : env.get (Ext.wk stAV) = stVal pa stA) (hx : env.get (Ext.wk xV) = (u.val, j.val))
    (hB : FgSimListsBounded stA.st1.sim K) :
    (genSpk1KeyActiveGdhB K stAV xV).eval env =
      encRS pa <$> fgGenSPK1KeyActiveGdh pa.spkIdx pa.V u j stA := by
  by_cases hT : optNatMatches stA.resolvedPrin? u.val = true
  · unfold genSpk1KeyActiveGdhB fgGenSPK1KeyActiveGdh
    simp only [letV_eval, bindV, caseOptV, Comp.eval, optNatMatchesE_eval,
      v, Expr.eval, Env.get_zero', Env.get_succ', Ext.step_wk', Ext.refl_wk', hst, hx, stVal, hT, ↓reduceIte,
      liftGdhComp_gPrim_sBytes32_eval, liftGdhComp_gPrim_sRandom64_eval,
      liftGdhComp_gPrim_qX25519Base_eval, liftGdhComp_gPrim_qKemKeyGen_eval, sigChalQ_dsl_eval]
    gdh_simp [hx, sim1KeyStateToVal, paVal, List.take_of_length_le, List.length_map,
      hB.base_le.principals_le, hB.base_le.spkBundles_le, nat2_beq]
    by_cases hAny : (stA.st1.sim.base.spkBundles.any fun x => x.1.1 == ↑u && x.1.2 == ↑j) = true
    · rs_simp [hAny]
    · rcases hf : stA.st1.sim.base.principals.find? (fun x => x.1 == ↑u) with _ | ⟨_, _⟩
      · rs_simp [hAny, hf]
      · simp only [hAny, hf, Bool.false_eq_true, ↓reduceIte, Option.map_some]
        by_cases hZ : (stA.st1.sigBudget == 0) = true
        · rs_simp [hZ]
        · simp only [hZ, Bool.false_eq_true, ↓reduceIte, map_eq_bind_pure_comp, bind_assoc, pure_bind]
          exact bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr fun _ =>
            bind_congr fun ⟨_, _⟩ => bind_congr fun _ => by rs_simp [keyIndStateToVal, spkBundleEntryToVal, principalEntryToVal]
  · unfold genSpk1KeyActiveGdhB fgGenSPK1KeyActiveGdh
    let sVal := env.get (Ext.wk stAV)
    let smZ : Var (simTy :: paramsTy :: gdh1KeyStateTy :: Δ) simTy := .zero
    let e3 := Env.cons sVal.1.1.2 (.cons sVal.1.1.1 (.cons sVal.1 env))
    let env5 : Env (.nat :: keyIndStateTy :: simTy :: paramsTy :: gdh1KeyStateTy :: Δ) :=
      .cons sVal.1.2 (.cons ((smBase (v smZ)).eval e3) e3)
    have hCond : (optNatMatchesE (.fst (.snd (v stAV))) (.fst (v xV))).eval env5 = false := by
      simpa [env5, e3, sVal, optNatMatchesE_eval, v, Expr.eval, Env.get_succ', Ext.step_wk', Ext.refl_wk',
        hst, hx, stVal] using Bool.eq_false_iff.mpr hT
    simp only [letV_eval, Comp.eval, v, Expr.eval, Env.get_zero', Ext.refl_wk']
    change (if (optNatMatchesE (.fst (.snd (v stAV))) (.fst (v xV))).eval env5 = true then _ else _) = _
    rw [hCond]; simp only [hT, Bool.false_eq_true, ↓reduceIte, bindV, Comp.eval, liftGdhComp_eval]
    have hInner := genSpk_eval K (.zero : Var (paramsTy :: gdh1KeyStateTy :: Δ) paramsTy) smZ
      (.zero : Var (keyIndStateTy :: simTy :: paramsTy :: gdh1KeyStateTy :: Δ) keyIndStateTy) xV env5 pa stA.st1.sim u j
      (by simp [env5, e3, sVal, Env.get_succ', Ext.step_wk', Ext.refl_wk', hst, stVal, sim1KeyStateToVal])
      (by simp [env5, e3, sVal, smZ, Env.get_succ', Ext.step_wk', Ext.refl_wk', hst, stVal, sim1KeyStateToVal])
      (by simp [env5, e3, sVal, smZ, Env.get_succ', Ext.step_wk', Ext.refl_wk', hst, stVal,
          sim1KeyStateToVal, smBase, v, Expr.eval, simStateToVal])
      (by simp [env5, e3, Env.get_succ', Ext.step_wk', hx]) hB
    change (liftGdhToSign ((genSpkGdhActiveB K _ _ _ xV).eval env5) >>= _) = _
    rw [hInner]
    simp only [liftSimStep1KeyActive, encSimRS, encRS, stVal, sim1KeyStateToVal, hst, Expr.eval,
      Env.get_zero', Env.get_succ', Ext.step_wk', Ext.refl_wk',
      map_eq_bind_pure_comp, liftGdhToSign_bind, liftGdhToSign_pure, bind_assoc, comp_def, pure_bind]

private theorem genOpk_eval {S : Setup} (K : Nat) {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (stAV : Var Γ₁ gdh1KeyActiveStateTy) (xV : Var Γ₂ (.prod .nat (.prod .nat .nat))) (env : Env Δ)
    (pa : ActP) (stA : ActSt S) (u : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk)
    (hst : env.get (Ext.wk stAV) = stVal pa stA) (hx : env.get (Ext.wk xV) = (u.val, (j.val, o.val)))
    (hB : FgSimListsBounded stA.st1.sim K) :
    (genOpkActiveGdhB K stAV xV).eval env =
      encRS pa <$> fgGenOPKActiveGdh pa.opkMode pa.opkIdx pa.V u j o stA := by
  unfold genOpkActiveGdhB fgGenOPKActiveGdh
  simp only [letV_eval, bindV, Comp.eval, liftGdhComp_gPrim_sBytes32_eval, liftGdhComp_gPrim_qX25519Base_eval]
  gdh_simp [hst, hx, stVal, sim1KeyStateToVal, paVal, List.take_of_length_le, List.length_map,
    hB.base_le.opkEntries_le, nat3_beq]
  by_cases h : (stA.st1.sim.base.opkEntries.any fun x => x.1.1 == ↑u && (x.1.2.1 == ↑j && x.1.2.2 == ↑o)) = true
  · rs_simp [h]
  · simp only [h, Bool.false_eq_true, ↓reduceIte, map_eq_bind_pure_comp, bind_assoc, pure_bind]
    exact bind_congr fun _ => bind_congr fun _ => by rs_simp [keyIndStateToVal, opkEntryToVal]

private def encInitRS {S : Setup} (p : KeyIndResponse × (SimSt S × Nat)) :
    (Ty.prod keyIndRespTy (.prod simTy .nat)).denote :=
  (keyIndRespToVal p.1, (simStateToVal p.2.1, p.2.2))

@[local simp] private theorem isSomeE_eval {Γ : List PT} {τ : PT} (e : Expr pqxdhOps Γ (.opt τ)) (env : Env Γ) :
    (isSomeE e).eval env = (e.eval env).isSome := by unfold isSomeE; simp only [Expr.eval]; cases e.eval env <;> rfl
@[local simp] private theorem optFst_eval {Γ : List PT} {τ₁ τ₂ : PT} (e : Expr pqxdhOps Γ (.opt (.prod τ₁ τ₂))) (env : Env Γ) :
    (optFst e).eval env = (e.eval env).map Prod.fst := by unfold optFst eCaseOpt; simp only [Expr.eval]; cases e.eval env <;> rfl
@[local simp] private theorem optSnd_eval {Γ : List PT} {τ₁ τ₂ : PT} (e : Expr pqxdhOps Γ (.opt (.prod τ₁ τ₂))) (env : Env Γ) :
    (optSnd e).eval env = (e.eval env).map Prod.snd := by unfold optSnd eCaseOpt; simp only [Expr.eval]; cases e.eval env <;> rfl

private theorem initPre_eval (S : Setup) (K : Nat) {Γ₂ Γ₃ Γ₄ Δ : List PT} [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    (smV : Var Γ₂ simTy) (bStV : Var Γ₃ keyIndStateTy) (xV : Var Γ₄ initQTy) (env : Env Δ)
    (st : SimSt S) (u iVal : Nat) (sid : SessionId S) (bundle : PreKeyBundleInput)
    (hSidEq : ∀ x, sidEqV (sessionIdToVal x) (sessionIdToVal sid) = (x == sid))
    (hsm : env.get (Ext.wk smV) = simStateToVal st) (hbSt : env.get (Ext.wk bStV) = keyIndStateToVal st.base)
    (hx : env.get (Ext.wk xV) = (u, (iVal, preKeyBundleToVal bundle))) (hB : FgSimListsBounded st K) :
    let buZ : Var (preKeyBundleTy :: Δ) preKeyBundleTy := .zero
    let sidZ : Var (sidT :: preKeyBundleTy :: Δ) sidT := .zero
    (eAny K (stSess (v bStV)) fun s => sidEq (seSid (v s)) (v sidZ)).eval
        (.cons (sessionIdToVal sid) (.cons (preKeyBundleToVal bundle) env)) = st.base.sessions.any (fun x => x.sid == sid) ∧
    (eFind K (stPrin (v bStV)) fun p => natEq (.fst (v p)) (.fst (v xV))).eval
        (.cons (sessionIdToVal sid) (.cons (preKeyBundleToVal bundle) env)) =
        (st.base.principals.find? (fun x => x.1 == u)).map (Prod.map id principalEntryToVal) ∧
    (∀ u' uE, (koskBundleOkPowsC S K (Δ := (.prod .nat principalEntryTy) :: sidT :: preKeyBundleTy :: Δ)
          bStV (smPows (v smV)) buZ).eval
        (.cons (u', principalEntryToVal uE) (.cons (sessionIdToVal sid) (.cons (preKeyBundleToVal bundle) env))) =
        koskBundleOkPrim S st.base.principals st.base.spkBundles st.base.opkEntries st.advKeyPows bundle) := by
  refine ⟨?_, ?_, fun _ _ => ?_⟩
  · gdh_simp [hbSt, hB.base_le.sessions_le, List.take_of_length_le, List.length_map]
    unfold sessionIdToVal sidV at hSidEq; simp only [hSidEq]
  · gdh_simp [hbSt, hx, hB.base_le.principals_le, List.take_of_length_le, List.length_map]
  · rw [koskBundleOkPowsC_eval']
    gdh_simp [hsm, hbSt, List.take_of_length_le, List.length_map,
      hB.base_le.principals_le, hB.base_le.spkBundles_le, hB.base_le.opkEntries_le, hB.advKeyPows_le,
      decPrin_enc, decSpks_enc, decSpks_enc', decOpks_enc, decOpks_enc', preKeyBundleToVal, bundleV, valToPreKeyBundle, bundleOfV]
    try rw [decPrin_enc]; try rw [decSpks_enc]; try rw [decOpks_enc]; try rw [decOpks_enc']
    simp [List.take_of_length_le hB.base_le.principals_le, List.take_of_length_le hB.base_le.spkBundles_le,
      List.take_of_length_le hB.base_le.opkEntries_le]

private theorem initInner_eval (S : Setup) (K : Nat) (hasOpk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (paV : Var Γ₁ paramsTy) (smV : Var Γ₂ simTy) (bStV : Var Γ₃ keyIndStateTy)
    (cntV : Var Γ₅ .nat) (xV : Var Γ₄ initQTy) (env : Env Δ)
    (pa : ActP) (st : SimSt S) (cnt : Nat)
    (u : Fin S.N_id) (i : Fin (if hasOpk then S.N_send_opk else S.N_send_no_opk)) (bundle : PreKeyBundleInput)
    (hpa : env.get (Ext.wk paV) = paVal pa) (hsm : env.get (Ext.wk smV) = simStateToVal st)
    (hbSt : env.get (Ext.wk bStV) = keyIndStateToVal st.base) (hcnt : env.get (Ext.wk cntV) = cnt)
    (hx : env.get (Ext.wk xV) = (u.val, (i.val, preKeyBundleToVal bundle))) (hB : FgSimListsBounded st K) :
    let sid : SessionId S := match hasOpk, i with | true, i => .sendOPK u i | false, i => .sendNoOPK u i
    (initiateGdhActiveInnerB S K paV smV bStV cntV hasOpk xV).eval env =
      encInitRS <$> fgRunInitiateActiveGdh pa.dhFlag pa.opkMode pa.ephIdx S K pa.U hasOpk sid u bundle st cnt := by
  intro sid
  have hSidEq (x : SessionId S) : sidEqV (sessionIdToVal x) (sessionIdToVal sid) = (x == sid) := by
    cases hasOpk
    · exact sidEqV_sendNoOPK x u i
    · exact sidEqV_sendOPK x u i
  have hGuardE (e : Env (preKeyBundleTy :: Δ)) :
      (if hasOpk then isSomeE (buOpkB (v (.zero : Var (preKeyBundleTy :: Δ) preKeyBundleTy)))
        else .not (isSomeE (buOpkB (v (.zero : Var (preKeyBundleTy :: Δ) preKeyBundleTy))))).eval e =
      if hasOpk then (e.get .zero).2.2.2.2.1.isSome else !(e.get .zero).2.2.2.2.1.isSome := by
    cases hasOpk <;> simp [buOpkB, v, Expr.eval]
  have hSidE (e : Env (preKeyBundleTy :: Δ)) (he : e.get (Ext.wk xV) = (u.val, (i.val, preKeyBundleToVal bundle))) :
      (initSidE hasOpk (v xV)).eval e = sessionIdToVal sid := by
    cases hasOpk <;> simp only [sid, initSidE, sessionIdToVal, sidV, v, Expr.eval, ↓reduceIte, Bool.false_eq_true, he]
  have hEphE {Δ' : List PT} [Ext Γ₁ Δ'] [Ext Γ₃ Δ'] [Ext Γ₅ Δ'] (e : Env Δ')
      (h1 : e.get (Ext.wk paV) = paVal pa) (h2 : e.get (Ext.wk bStV) = keyIndStateToVal st.base)
      (h3 : e.get (Ext.wk cntV) = cnt) :
      (if hasOpk then Expr.and (.not (paDhFlag (v paV))) (natEq (.ite (paOpkMode (v paV)) (v cntV) (.len (stSess (v bStV)))) (paEphIdx (v paV)))
        else Expr.and (.not (paDhFlag (v paV))) (.and (.not (paOpkMode (v paV))) (natEq (.len (stSess (v bStV))) (paEphIdx (v paV))))).eval e =
      if hasOpk then (!pa.dhFlag) && ((if pa.opkMode then cnt else st.base.sessions.length) == pa.ephIdx)
      else (!pa.dhFlag) && ((!pa.opkMode) && (st.base.sessions.length == pa.ephIdx)) := by
    cases hasOpk <;> simp [paDhFlag, paOpkMode, paEphIdx, stSess, natEq_eval, v, Expr.eval, h1, h2, h3, paVal, keyIndStateToVal]
  have hOpkIsSome : (preKeyBundleToVal bundle).2.2.2.2.1.isSome = bundle.opkB?.isSome := by
    cases h : bundle.opkB? <;> simp [preKeyBundleToVal, bundleV, h]
  unfold initiateGdhActiveInnerB fgRunInitiateActiveGdh
  rw [letV_eval, Comp.eval, Expr.eval, hGuardE, show (Expr.snd (Expr.snd (v xV))).eval env = preKeyBundleToVal bundle by simp [v, Expr.eval, hx]]
  simp only [Env.get_zero', hOpkIsSome]
  by_cases hG : (if hasOpk then bundle.opkB?.isSome else !bundle.opkB?.isSome) = true
  swap
  · cases hasOpk <;> cases h : bundle.opkB? <;>
      simp_all [encInitRS, keyIndRespToVal, simStateToVal, Env.get_succ', Ext.step_wk', v, Expr.eval, Comp.eval, rNone]
  simp only [hG, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [letV_eval, hSidE _ (by simp [Env.get_succ', Ext.step_wk', hx]), Comp.eval]
  let buZ : Var (preKeyBundleTy :: Δ) preKeyBundleTy := .zero
  let sidZ : Var (sidT :: preKeyBundleTy :: Δ) sidT := .zero
  let ueZ : Var ((.prod .nat principalEntryTy) :: sidT :: preKeyBundleTy :: Δ) (.prod .nat principalEntryTy) := .zero
  obtain ⟨hAny, hFind, hKosk⟩ := initPre_eval S K smV bStV xV env st u.val i.val sid bundle hSidEq hsm hbSt hx hB
  rw [hAny]
  by_cases h1 : (st.base.sessions.any fun x => x.sid == sid) = true
  · simp [h1, encInitRS, keyIndRespToVal, simStateToVal, hsm, hcnt, Env.get_succ', Ext.step_wk', v, Expr.eval, Comp.eval, rNone]
  simp only [h1, Bool.false_eq_true, ↓reduceIte]; rw [caseOptV, Comp.eval, hFind]
  rcases h2 : st.base.principals.find? (fun x => x.1 == ↑u) with _ | ⟨u', uE⟩
  · simp [h2, encInitRS, keyIndRespToVal, simStateToVal, hsm, hcnt, Env.get_succ', Ext.step_wk', v, Expr.eval, Comp.eval, rNone]
  rw [h2]; dsimp only [Option.map_some, Prod.map, id_eq]
  rw [bindV, Comp.eval, gPrim_eval, map_eq_bind_pure_comp, bind_assoc, hKosk u' uE]
  have hBindCon : ∀ {α β} {m₁ m₂ : OracleComp GdhSimSpec α} {f₁ f₂ : α → OracleComp GdhSimSpec β},
      m₁ = m₂ → (∀ x, f₁ x = f₂ x) → (m₁ >>= f₁) = (m₂ >>= f₂) := fun hm hf => by rw [hm]; exact gdh_bind_congr hf
  refine gdh_bind_congr fun bOk => ?_
  rw [Comp.eval]; conv_lhs => arg 1; simp only [v, Expr.eval, Env.get_zero', Ext.refl_wk']
  cases bOk
  · simp [encInitRS, keyIndRespToVal, simStateToVal, hsm, hcnt, Env.get_succ', Ext.step_wk', v, Expr.eval, Comp.eval, rNone]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [letV_eval, hEphE _ (by simp [Env.get_succ', Ext.step_wk', hpa])
    (by simp [Env.get_succ', Ext.step_wk', hbSt]) (by simp [Env.get_succ', Ext.step_wk', hcnt])]
  generalize (if hasOpk = true then (!pa.dhFlag) && ((if pa.opkMode = true then cnt else st.base.sessions.length) == pa.ephIdx)
    else (!pa.dhFlag) && ((!pa.opkMode) && (st.base.sessions.length == pa.ephIdx))) = isTEV
  rw [bindV, Comp.eval, gPrim_eval, bind_assoc]
  refine hBindCon (by simp only [sBytes32_eval, embedPrim_embedUnif_eq]; rfl) fun ekSkRaw => ?_
  rw [bindV, Comp.eval, gPrim_eval, bind_assoc]
  refine hBindCon (by simp only [sBytes32_eval, embedPrim_embedUnif_eq]; rfl) fun _ => ?_
  rw [bindV, Comp.eval, gPrim_eval, resolveSigPkC_eval, bind_assoc]
  refine hBindCon (by
    simp only [FgGapDh_resolveSigPkPrim_eq, v, Expr.eval, Env.get_zero', Env.get_succ', Ext.step_wk', Ext.refl_wk',
      hbSt, keyIndStateToVal, preKeyBundleToVal, bundleV]
    rw [decPrin_enc, List.take_of_length_le hB.base_le.principals_le]) fun _ => ?_
  rw [bindV, Comp.eval, gPrim_eval, bind_assoc]
  refine hBindCon (by
    simp only [qSigVerify_eval, encEC_eval, buSpkB, buSpkSig, v, Expr.eval,
      Env.get_zero', Env.get_succ', Ext.step_wk', Ext.refl_wk', preKeyBundleToVal, bundleV]; rfl) fun v1 => ?_
  rw [bindV, Comp.eval, gPrim_eval, bind_assoc]
  refine hBindCon (by
    simp only [qSigVerify_eval, encKEM_eval, buPqspkB, buPqspkSig, v, Expr.eval,
      Env.get_zero', Env.get_succ', Ext.step_wk', Ext.refl_wk', preKeyBundleToVal, bundleV]; rfl) fun v2 => ?_
  rw [Comp.eval]; conv_lhs => arg 1; simp only [v, Expr.eval, Env.get_zero', Env.get_succ', Ext.refl_wk', Ext.step_wk']
  by_cases hv : (v1 && v2) = true
  swap
  · simp only [Bool.not_eq_true] at hv
    simp [hv, encInitRS, keyIndRespToVal, simStateToVal, hsm, hcnt, Env.get_succ', Ext.step_wk', v, Expr.eval, Comp.eval, rNone]
  simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [bindV, Comp.eval, gPrim_eval, bind_assoc]
  refine hBindCon (by
    simp only [qKemEncaps_eval, buPqspkB, v, Expr.eval,
      Env.get_zero', Env.get_succ', Ext.step_wk', Ext.refl_wk', preKeyBundleToVal, bundleV]; rfl) fun krOpt => ?_
  rw [caseOptV, Comp.eval]
  have hKrV : ∀ {Γ' : List PT} (e' : Env (.opt (.prod (B 32) (B 1568)) :: Γ')),
      (v (.zero : Var (.opt (.prod (B 32) (B 1568)) :: Γ') (.opt (.prod (B 32) (B 1568))))).eval e' =
      e'.get .zero := fun _ => by simp [v, Expr.eval, Ext.refl_wk']
  rw [hKrV, Env.get_zero']
  rcases krOpt with _ | ⟨ss, kemCt⟩
  · simp [encInitRS, keyIndRespToVal, simStateToVal, hsm, hcnt, Env.get_succ', Ext.step_wk', v, Expr.eval, Comp.eval, rNone]
  dsimp only
  obtain ⟨ikB, sId, spkB, spkSig, opkB?, pqId, pqB, pqSig⟩ := bundle
  simp only [letV_eval, bindV, Comp.eval, gPrim_eval, honestPeerC_eval, checkProvC_eval, findHonestC_eval,
    map_eq_bind_pure_comp, bind_assoc]
  gdh_simp [hpa, hsm, hbSt, hcnt, buZ, sidZ, ueZ, paVal, simStateToVal, principalEntryToVal,
    preKeyBundleToVal, bundleV, valToPreKeyBundle, bundleOfV, primQ, primGdhQ, List.take_of_length_le,
    List.length_map, hB.base_le.principals_le, hB.base_le.spkBundles_le, hB.base_le.opkEntries_le,
    hB.base_le.sessions_le, hB.advKeyPows_le, decPrin_enc, decSpks_enc, decSpks_enc', decOpks_enc, decOpks_enc']
  refine gdh_bind_congr fun ekPkRaw => ?_
  rw [lookupSpkSkC_eval S K bStV _ _ _ st.advKeyPows (by simp [Expr.eval, hsm, simStateToVal, Env.get_succ']) hB.advKeyPows_le]
  gdh_simp [hbSt, buZ, decSpks_enc, decSpks_enc']; try rw [decSpks_enc]; try rw [decSpks_enc']
  rw [List.take_of_length_le hB.base_le.spkBundles_le]
  refine gdh_bind_congr fun _ => ?_
  gdh_simp [ueZ, buZ, principalEntryToVal, computePosC_eval, computeOptPosInitC_eval,
    map_eq_bind_pure_comp, bind_assoc, pure_bind]
  refine gdh_bind_congr fun p1 => gdh_bind_congr fun p2 => gdh_bind_congr fun p3 => gdh_bind_congr fun p4 => ?_
  rw [fgPatchC_eval K _ _ _ _ _ _ _ p1 p2 p3 p4 ss st.fgL rfl rfl rfl rfl rfl (by simp [Expr.eval, hsm, simStateToVal, Env.get_succ'])]
  simp only [map_eq_bind_pure_comp, comp_def, bind_assoc, pure_bind]
  refine gdh_bind_congr fun ⟨drKeyReal, fgL'⟩ => ?_
  rw [decPrin_enc, List.take_of_length_le hB.base_le.principals_le]
  refine gdh_bind_congr fun hp => ?_
  try rw [decOpks_enc]; try rw [decOpks_enc']
  rw [checkProvK_eq S K _ _ _ _ hB.base_le.principals_le hB.base_le.spkBundles_le hB.base_le.opkEntries_le]
  refine gdh_bind_congr fun ⟨spkHon, opkHon, pqspkHon⟩ => ?_
  let hdr : HandshakeHdr := ⟨uE.ikAPk, if isTEV then pa.U else ekPkRaw, sId, opkB?.map Prod.fst, pqId, kemCt⟩
  let sInit : KeyIndInitiatorEntry S :=
    ⟨sid, hp, ikB, spkB, opkB?.map Prod.snd, pqB, spkHon, opkHon, pqspkHon, if isTEV then [] else ekSkRaw,
      hp.isSome, drKeyReal, drKeyReal, hdr, false, false⟩
  rw [chooseInitRandC_eval S K bStV .zero _ st.base.respSessions sInit
    (by simp [hbSt, keyIndStateToVal, Env.get_succ', Ext.step_wk'])
    (by cases hp <;> cases opkB? <;> simp [sInit, hdr, keyIndSessionEntryToVal]) hB.base_le.respSessions_le]
  simp only [map_eq_bind_pure_comp, comp_def, bind_assoc, pure_bind]
  refine gdh_bind_congr fun _ => gdh_bind_congr fun fh => ?_
  cases fh <;> (
    simp only [pure_bind, encInitRS, keyIndRespToVal, simStateToVal, keyIndStateToVal, map_quad_id]
    cases hasOpk <;> (
      simp only [Bool.false_eq_true, ↓reduceIte, Expr.eval, Env.get_succ', hcnt]
      cases hp <;> cases opkB? <;> rfl))

private theorem initAct_eval (S : Setup) (K : Nat) (hasOpk : Bool) {Γ₁ Γ₂ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] (stAV : Var Γ₁ gdh1KeyActiveStateTy) (xV : Var Γ₂ initQTy) (env : Env Δ)
    (pa : ActP) (stA : ActSt S)
    (u : Fin S.N_id) (i : Fin (if hasOpk then S.N_send_opk else S.N_send_no_opk)) (bundle : PreKeyBundleInput)
    (hst : env.get (Ext.wk stAV) = stVal pa stA)
    (hx : env.get (Ext.wk xV) = (u.val, (i.val, preKeyBundleToVal bundle))) (hB : FgSimListsBounded stA.st1.sim K) :
    let sid : SessionId S := match hasOpk, i with | true, i => .sendOPK u i | false, i => .sendNoOPK u i
    (initiateActiveGdhB S K hasOpk stAV xV).eval env =
      encRS pa <$> fgInitiateActiveGdh pa.dhFlag pa.opkMode pa.ephIdx S K pa.U hasOpk sid u bundle stA := by
  intro sid; unfold initiateActiveGdhB fgInitiateActiveGdh
  let smZ : Var (simTy :: paramsTy :: gdh1KeyStateTy :: Δ) simTy := .zero
  let e3 := Env.cons (env.get (Ext.wk stAV)).1.1.2 (.cons (env.get (Ext.wk stAV)).1.1.1 (.cons (env.get (Ext.wk stAV)).1 env))
  let env5 : Env (.nat :: keyIndStateTy :: simTy :: paramsTy :: gdh1KeyStateTy :: Δ) :=
    .cons (env.get (Ext.wk stAV)).2.2 (.cons ((smBase (v smZ)).eval e3) e3)
  simp only [letV_eval, bindV, Comp.eval, liftGdhComp_eval, v, Expr.eval, Env.get_zero', Ext.refl_wk']
  have hInner := initInner_eval S K hasOpk (.zero : Var (paramsTy :: gdh1KeyStateTy :: Δ) paramsTy) smZ
    (.zero : Var (keyIndStateTy :: simTy :: paramsTy :: gdh1KeyStateTy :: Δ) keyIndStateTy)
    (.zero : Var (.nat :: keyIndStateTy :: simTy :: paramsTy :: gdh1KeyStateTy :: Δ) .nat)
    xV env5 pa stA.st1.sim stA.sendOpkCnt u i bundle
    (by simp [env5, e3, Env.get_succ', Ext.step_wk', Ext.refl_wk', hst, stVal, sim1KeyStateToVal])
    (by simp [env5, e3, smZ, Env.get_succ', Ext.step_wk', Ext.refl_wk', hst, stVal, sim1KeyStateToVal])
    (by simp [env5, e3, smZ, Env.get_succ', Ext.step_wk', Ext.refl_wk', hst, stVal,
        sim1KeyStateToVal, smBase, v, Expr.eval, simStateToVal])
    (by simp [env5, Env.get_zero', Ext.refl_wk', hst, stVal])
    (by simp [env5, e3, Env.get_succ', Ext.step_wk', hx]) hB
  change (liftGdhToSign ((initiateGdhActiveInnerB S K _ _ _ _ hasOpk xV).eval env5) >>= _) = _
  rw [hInner]
  simp only [encInitRS, encRS, stVal, sim1KeyStateToVal, hst, Env.get_zero', Env.get_succ', Ext.step_wk',
    Ext.refl_wk', map_eq_bind_pure_comp, liftGdhToSign_bind, liftGdhToSign_pure, bind_assoc, comp_def, pure_bind]
  cases hasOpk <;> rfl

section
set_option allowUnsafeReducibility true
attribute [local implicit_reducible] Env.get Ext.wk

private theorem handle_eval (S : Setup) (K : Nat) (pa : ActP)
    (q : KeyIndQuery S) (stA : ActSt S) (hB : FgSimListsBounded stA.st1.sim K) :
    (gdh1KeyActiveHandle S K).eval (.cons (stVal pa stA) (.cons (keyIndQueryToVal q) .nil)) =
      encRS pa <$> fgKeyInd1KeyActiveStep pa S K q stA := by
  let paFlat := params2ToFlat S (dummyPa2 pa)
  have hGdh := gdhHandle_eval_step S K paFlat q stA.st1.sim hB
  cases q <;>
    simp only [gdh1KeyActiveHandle, fgKeyInd1KeyActiveStep, keyIndQueryToVal, keyIndQenc, caseSumV,
      Comp.eval, v, Expr.eval, Env.get_zero', Env.get_succ', Ext.refl_wk']
  · exact initPrin_eval K _ _ _ pa stA _ rfl rfl hB
  · exact callGdh_eval K _ _ _ pa stA _ _ rfl rfl hGdh
  · exact genSpk1_eval K _ _ _ pa stA _ _ rfl rfl hB
  · exact genOpk_eval K _ _ _ pa stA _ _ _ rfl rfl hB
  · exact initAct_eval S K true _ _ _ pa stA _ _ _ rfl rfl hB
  · exact initAct_eval S K false _ _ _ pa stA _ _ _ rfl rfl hB
  · exact callGdh_eval K _ _ _ pa stA _ _ rfl rfl (by
      have hOpk : paFlat.2.2.2.2.2.2.2.2.1 = pa.opkMode := rfl
      cases h' : pa.opkMode <;> simp only [hOpk, h', ↓reduceIte, Bool.false_eq_true] at hGdh ⊢ <;> exact hGdh)
  all_goals exact callGdh_eval K _ _ _ pa stA _ _ rfl rfl hGdh

set_option allowUnsafeReducibility true in
attribute [local semireducible] Env.get Ext.wk
end

/-! ## One-step list-growth bounds and end-to-end advantage equality -/

private theorem liftSim_grow {S : Setup}
    (f : SimSt S → OracleComp GdhSimSpec (KeyIndResponse × SimSt S))
    (stA : ActSt S) (hf : ∀ y ∈ support (f stA.st1.sim), Grow stA.st1.sim y.2) :
    ∀ x ∈ support (liftSimStep1KeyActive f stA), Grow stA.st1.sim x.2.st1.sim := by
  intro x hx; unfold liftSimStep1KeyActive at hx
  simp only [support_bind, Set.mem_iUnion, exists_prop, support_pure, Set.mem_singleton_iff] at hx
  obtain ⟨y, hy, rfl⟩ := hx; exact hf y (mem_support_liftGdhToSign hy)

private theorem step_grow {S : Setup} (pa : ActP) (K : Nat) (q : KeyIndQuery S) (stA : ActSt S) :
    ∀ x ∈ support (fgKeyInd1KeyActiveStep pa S K q stA), Grow stA.st1.sim x.2.st1.sim := by
  cases q with
  | initPrin u => show AllOut (fgInitPrin1KeyActiveGdh _ _ _ u stA) _; unfold fgInitPrin1KeyActiveGdh; grow_loop; all_goals grow_leaf
  | genSPK u j =>
    dsimp only [fgKeyInd1KeyActiveStep]; unfold fgGenSPK1KeyActiveGdh
    by_cases hT : optNatMatches stA.resolvedPrin? u.val = true
    · simp only [hT, ↓reduceIte]; show AllOut _ (fun x : KeyIndResponse × FgKeyInd1KeyActiveSimState S => Grow stA.st1.sim x.2.st1.sim)
      grow_loop; all_goals grow_leaf
    · simp only [hT, Bool.false_eq_true, ↓reduceIte]; refine liftSim_grow _ stA ?_
      show AllOut _ _; unfold fgGenSpkActiveGdh; grow_loop; all_goals grow_leaf
  | genOPK u j o => show AllOut (fgGenOPKActiveGdh _ _ _ u j o stA) _; unfold fgGenOPKActiveGdh; grow_loop; all_goals grow_leaf
  | initiateOPK u i bundle | initiateNoOPK u i bundle =>
    intro x hx; dsimp only [fgKeyInd1KeyActiveStep] at hx; unfold fgInitiateActiveGdh at hx
    simp only [support_bind, Set.mem_iUnion, exists_prop, support_pure, Set.mem_singleton_iff] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have hInit : ∀ hasOpk sid, AllOut (fgRunInitiateActiveGdh pa.dhFlag pa.opkMode pa.ephIdx S K pa.U
        hasOpk sid u bundle stA.st1.sim stA.sendOpkCnt) (fun w => Grow stA.st1.sim w.2.1) := fun _ _ => by
      unfold fgRunInitiateActiveGdh; grow_loop; all_goals grow_leaf
    exact hInit _ _ y (mem_support_liftGdhToSign hy)
  | acceptOPK k j o hdr =>
    dsimp only [fgKeyInd1KeyActiveStep]; refine liftSim_grow _ stA ?_
    cases pa.opkMode
    · exact fgRunAcceptOPKGdh_grow K k j o hdr stA.st1.sim
    · exact fgRunAcceptOPKGdhOpk_grow K k j o hdr stA.st1.sim
  | _ => exact liftSim_grow _ stA (fgKeyIndStep_grow pa.dhFlag pa.ephIdx pa.spkIdx K pa.U pa.V _ stA.st1.sim)

private def runFrom (S : Setup) (K : Nat) (A : OracleComp (unifSpec + keyIndSpec S) Bool)
    (x0 : gdh1KeyActiveStateTy.denote) : OracleComp GdhSignSimSpec Bytes := do
  let (out, s') ← (simulateQ (handlerImpl (C := keyIndCodec S) (gdh1KeyActiveHandle S K)) A).run x0
  (gdh1KeyActiveFinish S K).eval (.cons s' (.cons out .nil))

private theorem runFrom_eq (S : Setup) (b : QueryBudget) (K : Nat) (pa : ActP)
    (hMode : pa.mode = 0 ∨ pa.mode = 1 ∨ pa.mode = 2 ∨ pa.mode = 3)
    (A : OracleComp (unifSpec + keyIndSpec S) Bool)
    (hA : IsQueryBoundP A (fun q : ℕ ⊕ KeyIndQuery S => q.isRight = true) K) (secb : Bool) :
    runFrom S K A (stVal pa (emptyAct S b secb)) =
      (do let (_, s) ← runWithGdhSignStep (actStep pa S K) A (emptyAct S b secb)
          actFin pa S K s) := by
  unfold runFrom
  refine simulateQ_handlerImpl_bind_eq_runWithGdhSignStep_bind (C := keyIndCodec S) (σ := gdh1KeyActiveStateTy)
    (gdh1KeyActiveHandle S K) (actStep pa S K) (stVal pa)
    (fun k stA => Inv K k stA.st1.sim) (fun k stA h => Inv.mono K k stA.st1.sim h)
    (fun k q stA h => by
      dsimp only [keyIndCodec, keyIndQueryToVal]
      rw [handle_eval S K pa q stA (Inv.bnd K (k + 1) stA.st1.sim h)]
      simp only [encRS, keyIndRespToVal, keyIndRdec_keyIndRenc, map_eq_bind_pure_comp, bind_assoc, comp_def, pure_bind])
    (fun k q stA h x hx => Inv.of_grow K k stA.st1.sim x.2.st1.sim h (step_grow pa K q stA x hx))
    (fun p => (gdh1KeyActiveFinish S K).eval (.cons p.2 (.cons p.1 .nil)))
    (fun p => actFin pa S K p.2)
    (fun a stA h => finish_eval S K a pa stA hMode (Inv.bnd K 0 stA.st1.sim h))
    A K hA _ (Inv.empty S K secb)

private theorem dsl_eval_runFrom (S : Setup) (b : QueryBudget)
    (A : OracleComp (unifSpec + keyIndSpec S) Bool) (U V : Bytes) :
    (fgKeyInd1KeyGapDhActiveDslProg S b).eval (fun _ => A) (U, V) =
      (unifGdhSign (initProb S b U V) >>= fun pa =>
        unifGdhSign ($ᵗ Bool) >>= fun secb => runFrom S b.q_total A (stVal pa (emptyAct S b secb))) := by
  simp only [CostedReduction.eval, fgKeyInd1KeyGapDhActiveDslProg, letV_eval, bindV, Comp.eval,
    liftGdhComp_eval, gPrim_eval, sBool_eval, emptySimE_eval (S := S), v, Expr.eval,
    Env.get_zero', Env.get_succ', Ext.step_wk', Ext.refl_wk', bind_assoc, pure_bind]
  rw [initC_eval S b .zero _ U V rfl]
  simp only [CostedReduction.impl, runFrom, map_eq_bind_pure_comp, comp_def, unifGdh_bind, unifGdh_pure,
    liftGdhToSign_bind, liftGdhToSign_pure, stVal, sim1KeyStateToVal, emptyAct, FgKeyInd1KeyActiveSimState.empty,
    FgKeyInd1KeySimState.empty, bind_assoc, pure_bind]
  simp only [unifGdhSign, unifGdh, FgGapDh_embedPrim_eq, FgGapDh_embedUnif_eq]; rfl

private theorem gapDhWithSign_active_eq (S : Setup) (P : Primitives)
    (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b)
    (hRunFrom : ∀ pa, (pa.mode = 0 ∨ pa.mode = 1 ∨ pa.mode = 2 ∨ pa.mode = 3) → ∀ secb,
      runFrom S b.q_total A.1.run (stVal pa (emptyAct S b secb)) =
        (do let (_, s) ← runWithGdhSignStep (actStep pa S b.q_total) A.1.run (emptyAct S b secb)
            actFin pa S b.q_total s)) :
    GapDhWithSign P P.isValidDhTriple P.pow8
      { run := fun U V => (gdhProg S b).eval (fun _ => A.1.run) (U, V)
        q_ddh := gdhQueryBudget S b, q_sig := 2 * min S.N_spk_tot S.N_recv, q_prim := gdhPrimQueryBudget S b } =
    GapDhWithSign P P.isValidDhTriple P.pow8 (gdhAdv4 S b A) := by
  have hExp : 𝒟[gapDhWithSignExp P P.isValidDhTriple P.pow8
      { run := fun U V => (gdhProg S b).eval (fun _ => A.1.run) (U, V)
        q_ddh := gdhQueryBudget S b, q_sig := 2 * min S.N_spk_tot S.N_recv, q_prim := gdhPrimQueryBudget S b }] =
      𝒟[gapDhWithSignExp P P.isValidDhTriple P.pow8 (gdhAdv4 S b A)] := by
    unfold gapDhWithSignExp primBaseImpl
    refine evalDist_bind_congr_of_support sampleScalar32 _ _ fun u _ =>
      evalDist_bind_congr_of_support sampleScalar32 _ _ fun v _ => ?_
    let U := P.x25519Base u; let V := P.x25519Base v
    let k (w : Bytes) : ProbComp Bool := pure (P.pow8 w == P.pow8 (P.x25519 u V))
    suffices ∀ (primImpl0 : QueryImpl primSpec ProbComp) (chalImpl : QueryImpl sigAndDdhSpec ProbComp),
        𝒟[simulateQ ((QueryImpl.ofLift unifSpec ProbComp + primImpl0) + chalImpl) ((gdhProg S b).eval (fun _ => A.1.run) (U, V)) >>= k] =
        𝒟[simulateQ ((QueryImpl.ofLift unifSpec ProbComp + primImpl0) + chalImpl) ((gdhAdv4 S b A).run U V) >>= k] from this _ _
    intro primImpl0 chalImpl
    let impl := (QueryImpl.ofLift unifSpec ProbComp + primImpl0) + chalImpl
    rw [gdhActiveAtomic_eval_eq S b _ U V, dsl_eval_runFrom S b A.1.run U V]
    let g (pa : ActP) : ProbComp Bool := ($ᵗ Bool) >>= fun secb =>
      simulateQ impl (runFrom S b.q_total A.1.run (stVal pa (emptyAct S b secb))) >>= k
    have hDsl : (simulateQ impl (unifGdhSign (initProb S b U V) >>= fun pa => unifGdhSign ($ᵗ Bool) >>= fun secb =>
          runFrom S b.q_total A.1.run (stVal pa (emptyAct S b secb))) >>= k) = (initProb S b U V >>= g) := by
      rw [simulateQ_bind, simQ_unifGdhSign, bind_assoc]
      exact bind_congr fun pa => by rw [simulateQ_bind, simQ_unifGdhSign, bind_assoc]
    have hSh : (simulateQ impl ((gdhAdv4 S b A).run U V) >>= k) =
        (sampleIndexRange (flatIdx S b.q_on) >>= fun idx => g (flatP S b U V idx)) := by
      unfold gdhAdv4 fgKeyInd1KeyGapDhActiveAdv4 fgKeyInd1KeyGapDhActiveRunAtFlat fgKeyInd1KeyActiveRunWithParams
      dsimp only; rw [simulateQ_bind, simQ_unifGdhSign, bind_assoc]
      refine bind_congr fun idx => ?_; rw [simulateQ_bind, simQ_unifGdhSign, bind_assoc]
      exact bind_congr fun secb => congrArg (· >>= k) (congrArg (simulateQ impl)
        (hRunFrom _ (activeParamsFlat_mode_lt4 S b U V idx) secb).symm)
    rw [hDsl, hSh]; exact MeasureTheory.Measure.ext_of_singleton (initProb_bind S b U V g)
  simp only [GapDhWithSign, hExp]

/-- Real-valued `GapDhWithSignReal` advantage equality for `(pqxdhKeyInd1KeyActiveCostedSims S).eval.gdh`. -/
theorem gapDhWithSignReal_fgKeyInd1KeyGapDhActiveAtomicProg_eq (S : Setup) (P : Primitives)
    (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b) :
    GapDhWithSignReal P P.isValidDhTriple P.pow8 ((pqxdhKeyInd1KeyActiveCostedSims S).eval.gdh b A) =
      GapDhWithSignReal P P.isValidDhTriple P.pow8 (fgKeyInd1KeyGapDhActiveAdv4 S b A) :=
  congrArg ENNReal.toReal (gapDhWithSign_active_eq S P b A
    (fun pa hMode secb => runFrom_eq S b b.q_total pa hMode A.1.run
      (by obtain ⟨_, _, _, h, _⟩ := A.2; convert h using 1; funext q; cases q <;> rfl) secb))

end

end Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveGapDhEval
