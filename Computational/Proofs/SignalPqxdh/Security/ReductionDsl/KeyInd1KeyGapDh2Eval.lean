/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyGapDh
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhEvalEq -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndGapDhEval
import VCVio.EvalDist.Monad.Basic
import VCVio.OracleComp.EvalDist.Measure
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndGapDhEvalEq

/-!
# Query Transfer and Distributional Equivalence for `fgKeyInd1KeyGapDh2Prog`

Transfers `ddh`, `prim`, and `sig` query bounds from `fgKeyInd1KeyGapDhProg` to
`fgKeyInd1KeyGapDh2Prog` and proves that `fgKeyInd1KeyGapDh2Prog` and `fgKeyInd1KeyGapDhAdv4`
induce the same output distribution in `gapDhWithSignExp`.
-/

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh2Eval

public section

set_option autoImplicit false

open scoped ENNReal BigOperators
open OracleSpec OracleComp
open _root_.ReductionDsl (Var Env Expr Comp Ty CostedReduction handlerImpl)
open _root_.SignalPqxdh (Setup Bytes Primitives QueryBudget BoundedAdv KeyIndAdversary KeyIndQuery
  KeyIndResponse keyIndSpec GapDhWithSignAdv gapDhWithSignExp gdhQueryBudget gdhPrimQueryBudget
  primBaseImpl sigAndDdhSpec PrimQuery SigQuery DdhQuery)
open _root_.SignalPqxdh.LegacyCosted (B keyIndCodec keyIndQenc pqxdhOps pqGapDhIface
  pqSigAndDdhIface sigAndDdhOracle gapDhDdhOracle)
open _root_.SignalPqxdh.Security (fgTotalIndexCount embedPrim)
open _root_.SignalPqxdh.Security.FgGapDh (GdhSimSpec sampleIndexRange unifGdh embedUnif)
open _root_.SignalPqxdh.Security.FgGapDh1Key (GdhSignSimSpec liftGdhToSign unifGdhSign
  FgKeyInd1KeySimState fgKeyInd1KeyGapDhAdv4)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (PT Ext v bindV letV letV_eval caseOptV
  caseSumV gPrim sIndex sIndex_eval sBool sBool_eval emptySimE keyIndQueryTy keyIndRespTy
  keyIndStateTy simTy simStateToVal paramsTy params2Ty ephTargetTy spkTargetTy opkTargetTy
  pa2Mk paUp paV paPrinFlag paPrinIdx paSpkIdx spkFlatIdxE mulRight pa2V pa2Up pa2PrinTarget
  pa2SpkTarget params2ToFlat bernoulliRatioGdhC chooseArm2C samplePrin2C sampleSpkPair2C
  sampleOpkTriple2C sampleSendOpkTarget2C sampleSendNoOpkTarget2C sampleSendTarget2C
  natEq natEq_eval nat2Eq eAny eFind eCaseOpt stPrin stSpks smBase
  litB consB peMk peIkAPk sbMk buMk u32OfNat encEC encKEM rNone rInitPrin rBundle
  stUpd stMk stSecb stOpks stResps stUsedO stUsedN stSess stAdv stRo stKyb
  smUpd smMk smFgL smRaw smLog smPows fgKeyInd1KeyGapDhProg fgKeyInd1KeyGapDh2Prog)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh (paramsDhVal paramsOpkVal gPrim_eval
  emptySimE_eval FgGapDh_embedPrim_eq FgGapDh_embedUnif_eq InBoundsParams2 gdhHandle2_eval_map_eq
  gdhFinish2_eval_eq)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh.DistHelpers
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (gdh1KeyStateTy gdh1KeyState2Ty
  sim1KeyStateToVal callGdhHandle callGdhHandle2 initPrin1KeyB initPrin1Key2B genSpk1KeyB
  genSpk1Key2B gdh1KeyHandle gdh1KeyHandle2 gdh1KeyFinish gdh1KeyFinish2 initParams1Key2C
  initAdv4_1Key2Base initAdv4_1Key2 liftGdhComp renameComp twoVarRen sigChalQ_dsl_eval
  liftGdhComp_eval renameComp_eval pullEnv_twoVarRen liftGdhToSign_bind liftGdhToSign_pure
  liftGdhToSign_map liftGdhToSign_query_inl mem_support_liftGdhToSign runFrom1Key
  params1KeyIkVal params1KeyFlatVal fgKeyInd1KeyGapDhRunAtFlatComp
  fgKeyInd1KeyGapDhProg_eval_runFrom1Key fgKeyInd1KeyGapDhProg_eval_eq_of_queryBound
  fgKeyInd1KeyGapDhProg_eval_eq)

set_option allowUnsafeReducibility true
attribute [local implicit_reducible] sigAndDdhOracle gapDhDdhOracle Env.get Ext.wk

/-! ## Parameter Tree Distributional Equivalence -/

private def initParams1Key2Prob (S : Setup) (U V : Bytes) : ProbComp params2Ty.denote :=
  if fgTotalIndexCount S = 0 then
    pure (U, (V, (U, (none, (false, (some (true, (0, 0)), (none, (true, (some (0, (0, 0)), 3)))))))))
  else
    let nA := S.N_id * S.N_spk_tot; let nC := S.N_send_tot * S.N_spk_tot
    let nB := S.N_send_tot * S.N_id; let nD := S.N_send_opk_tot * S.N_opk_tot
    chooseArm2Prob (nA + nC) (nB + nD)
      (chooseArm2Prob nA nC
        (do let pt ← samplePrin2Prob S; let st ← sampleSpkPair2Prob S; return (U,
          (V, (U, (pt, (true, (none, (st, (false, (none, 0))))))))))
        (do let et ← sampleSendTarget2Prob S; let st ← sampleSpkPair2Prob S; return (U,
          (V, (U, (none, (false, (et, (st, (false, (none, 1)))))))))))
      (chooseArm2Prob nB nD
        (do let et ← sampleSendTarget2Prob S; let pt ← samplePrin2Prob S; return (V,
          (U, (U, (pt, (false, (et, (none, (false, (none, 2))))))))))
        (do let et ← sampleSendOpkTarget2Prob S; let ot ← sampleOpkTriple2Prob S; return (U,
          (V, (U, (none, (false, (et, (none, (true, (ot, 3)))))))))))

private theorem initParams1Key2C_eval (S : Setup) {Γ₁ Δ : List PT} [Ext Γ₁ Δ]
    (uv : Var Γ₁ (.prod (B 32) (B 32))) (env : Env Δ) :
    (initParams1Key2C S (Δ := Δ) uv).eval env =
      unifGdh (initParams1Key2Prob S (env.get (Ext.wk uv)).1 (env.get (Ext.wk uv)).2) := by
  unfold initParams1Key2C initParams1Key2Prob
  split_ifs
  · simp [pa2Mk, v, Comp.eval, Expr.eval, unifGdh_pure]
  · refine chooseArm2C_eval _ _ _ _ _ _ env (fun _ h1 => ?_) (fun _ h1 => ?_) <;>
      refine chooseArm2C_eval _ _ _ _ _ _ _ (fun _ h2 => ?_) (fun _ h2 => ?_) <;>
      (have hv := (h2 uv).trans (h1 uv)
       simp [bindV, pa2Mk, v, Comp.eval, Expr.eval, samplePrin2C_eval, sampleSpkPair2C_eval,
         sampleSendTarget2C_eval, sampleSendOpkTarget2C_eval, sampleOpkTriple2C_eval,
         Ext.wk, hv, unifGdh_bind, unifGdh_map])

private theorem mem_support_initParams1Key2Prob_inBounds (S : Setup) (U V : Bytes)
    {pa2 : params2Ty.denote} (hpa : pa2 ∈ support (initParams1Key2Prob S U V)) : InBoundsParams2 S pa2 := by
  have hPrin : ∀ {pt}, pt ∈ support (samplePrin2Prob S) → ∀ u, pt = some u → u < S.N_id := fun hpt _ hu => by
    unfold samplePrin2Prob at hpt
    split_ifs at hpt with hId
    · simp at hpt
      subst hpt
      cases hu
    · simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hpt
      obtain ⟨_, hv, rfl⟩ := hpt
      cases hu
      exact mem_support_sampleIndexRange_lt (Nat.pos_of_ne_zero hId) hv
  have hPair : ∀ {M N : Nat} {α : Type} (f : Nat → Nat → α) {o : Option α},
      o ∈ support (if M * N = 0 then pure none else sampleIndexRange M >>= fun a => sampleIndexRange N >>= fun b =>
        pure (some (f a b))) →
      ∀ x, o = some x → ∃ a b, a < M ∧ b < N ∧ f a b = x := fun {M N α} f {o} ho _ hx => by
    split_ifs at ho with h0
    · simp at ho
      subst ho
      cases hx
    · have hPos := Nat.pos_of_ne_zero h0
      simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at ho
      obtain ⟨a, ha, b, hb, rfl⟩ := ho
      cases hx
      exact ⟨a, b, mem_support_sampleIndexRange_lt (Nat.pos_of_mul_pos_right hPos) ha,
        mem_support_sampleIndexRange_lt (Nat.pos_of_mul_pos_left hPos) hb, rfl⟩
  have hSpk : ∀ {st}, st ∈ support (sampleSpkPair2Prob S) → ∀ u j, st = some (u, j) → u < S.N_id ∧ j < S.N_recv :=
    fun h u j he => by
    obtain ⟨_, _, ha, hb, hEq⟩ := hPair (M := S.N_id) (N := S.N_recv) Prod.mk h _ he
    cases hEq
    exact ⟨ha, hb⟩
  have hSO : ∀ {et}, et ∈ support (sampleSendOpkTarget2Prob S) → ∀ b u i, et = some (b,
    (u, i)) → u < S.N_id ∧ (if b then i < S.N_send_opk else i < S.N_send_no_opk) := fun h _ _ _ he => by
    obtain ⟨_, _, ha, hb, hEq⟩ := hPair (M := S.N_id) (N := S.N_send_opk) (fun a b => (true, (a, b))) h _ he
    cases hEq
    exact ⟨ha, hb⟩
  have hSN : ∀ {et}, et ∈ support (sampleSendNoOpkTarget2Prob S) → ∀ b u i, et = some (b,
    (u, i)) → u < S.N_id ∧ (if b then i < S.N_send_opk else i < S.N_send_no_opk) := fun h _ _ _ he => by
    obtain ⟨_, _, ha, hb, hEq⟩ := hPair (M := S.N_id) (N := S.N_send_no_opk) (fun a b => (false, (a, b))) h _ he
    cases hEq
    exact ⟨ha, hb⟩
  have hSend : ∀ {et}, et ∈ support (sampleSendTarget2Prob S) → ∀ b u i, et = some (b,
    (u, i)) → u < S.N_id ∧ (if b then i < S.N_send_opk else i < S.N_send_no_opk) := fun h b u i he => by
    unfold sampleSendTarget2Prob at h
    split_ifs at h
    · simp at h
      subst h
      cases he
    · exact (mem_support_chooseArm2Prob h).elim (fun h1 => hSO h1 b u i he) (fun h2 => hSN h2 b u i he)
  have hOpk : ∀ {ot}, ot ∈ support (sampleOpkTriple2Prob S) → ∀ u j o, ot = some (u,
    (j, o)) → u < S.N_id ∧ j < S.N_recv ∧ o < S.N_opk := fun hot _ _ _ hujo => by
    unfold sampleOpkTriple2Prob at hot
    split_ifs at hot with hO0
    · simp at hot
      subst hot
      cases hujo
    · have hPos : 0 < (S.N_id * S.N_recv) * S.N_opk := Nat.pos_of_ne_zero hO0
      have hSpkPos := Nat.pos_of_mul_pos_right hPos
      simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hot
      obtain ⟨_, hu', _, hj', _, ho', rfl⟩ := hot
      cases hujo
      exact ⟨mem_support_sampleIndexRange_lt (Nat.pos_of_mul_pos_right hSpkPos) hu',
        mem_support_sampleIndexRange_lt (Nat.pos_of_mul_pos_left hSpkPos) hj',
        mem_support_sampleIndexRange_lt (Nat.pos_of_mul_pos_left hPos) ho'⟩
  unfold initParams1Key2Prob at hpa
  split_ifs at hpa with hTot0
  · exact Or.inl hTot0
  · right
    rcases mem_support_chooseArm2Prob hpa with hAC | hBD
    · rcases mem_support_chooseArm2Prob hAC with hA | hC <;> simp only [support_bind, support_pure, Set.mem_iUnion,
        Set.mem_singleton_iff] at *
      · obtain ⟨_, hpt, _, hst, rfl⟩ := hA
        exact ⟨hPrin hpt, (fun _ _ _ h => nomatch h), hSpk hst, (fun _ _ _ h => nomatch h)⟩
      · obtain ⟨_, het, _, hst, rfl⟩ := hC
        exact ⟨(fun _ h => nomatch h), hSend het, hSpk hst, (fun _ _ _ h => nomatch h)⟩
    · rcases mem_support_chooseArm2Prob hBD with hB | hD <;> simp only [support_bind, support_pure, Set.mem_iUnion,
        Set.mem_singleton_iff] at *
      · obtain ⟨_, het, _, hpt, rfl⟩ := hB
        exact ⟨hPrin hpt, hSend het, (fun _ _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩
      · obtain ⟨_, het, _, hot, rfl⟩ := hD
        exact ⟨(fun _ h => nomatch h), hSO het, (fun _ _ h => nomatch h), hOpk hot⟩

private def sendTarget2OfFlat (S : Setup) (tIdx : Nat) : Option (Bool × (Nat × Nat)) :=
  if tIdx < S.N_send_opk_tot then some (true, (tIdx / S.N_send_opk, tIdx % S.N_send_opk))
  else let r := tIdx - S.N_send_opk_tot; some (false, (r / S.N_send_no_opk, r % S.N_send_no_opk))

private theorem eiRaw_sendTarget2OfFlat (S : Setup) {tIdx : Nat} (ht : tIdx < S.N_send_tot) :
    (match sendTarget2OfFlat S tIdx with
      | none => S.N_send_tot
      | some (true, (u, i)) => u * Nat.min S.N_send_opk S.N_send_opk_tot + i
      | some (false, (u, i)) => S.N_send_opk_tot + (u * Nat.min S.N_send_no_opk S.N_send_no_opk_tot + i)) = tIdx := by
  have hSendEq : S.N_send_tot = S.N_id * S.N_send_opk + S.N_id * S.N_send_no_opk := rfl
  have hIdPos : 0 < S.N_id := by
    by_contra h0
    rw [hSendEq, show S.N_id = 0 by omega] at ht
    simp at ht
  unfold sendTarget2OfFlat
  split_ifs with hlt
  · dsimp only [Setup.N_send_opk_tot]
    rw [min_mul_left_pos hIdPos, Nat.mul_comm _ S.N_send_opk, Nat.div_add_mod]
  · dsimp only [Setup.N_send_no_opk_tot]
    rw [min_mul_left_pos hIdPos, Nat.mul_comm _ S.N_send_no_opk, Nat.div_add_mod]
    exact Nat.add_sub_of_le (Nat.le_of_not_lt hlt)

private theorem k1g_evalDist_sampleSendTarget2Prob_scaled (S : Setup)
    (k : Option (Bool × (Nat × Nat)) → ProbComp Bool) (z : Bool) :
    (S.N_send_tot : ℝ≥0∞) * 𝒟[sampleSendTarget2Prob S >>= k]
    {z} = ∑ tIdx ∈ Finset.range S.N_send_tot, 𝒟[k (sendTarget2OfFlat S tIdx)] {z} := by
  unfold sampleSendTarget2Prob
  by_cases h0 : S.N_send_tot = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have hTotEq : S.N_send_tot = S.N_send_opk_tot + S.N_send_no_opk_tot := rfl
    rw [hTotEq, evalDist_chooseArm2Prob_bind_scaled, Finset.sum_range_add]
    have hSO := evalDist_pair_scaled (M := S.N_id) (N := S.N_send_opk) (fun u i => (true, (u, i))) k z
    have hSN := evalDist_pair_scaled (M := S.N_id) (N := S.N_send_no_opk) (fun u i => (false, (u, i))) k z
    change _ + _ = _; rw [show (S.N_send_opk_tot : ℝ≥0∞) * 𝒟[sampleSendOpkTarget2Prob S >>= k] {z} = _ from hSO,
      show (S.N_send_no_opk_tot : ℝ≥0∞) * 𝒟[sampleSendNoOpkTarget2Prob S >>= k] {z} = _ from hSN]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun t ht => by simp [sendTarget2OfFlat, Finset.mem_range.mp ht])
      (Finset.sum_congr rfl fun r _ => by
        simp [sendTarget2OfFlat, show ¬ (S.N_send_opk_tot + r < S.N_send_opk_tot) by omega])

private theorem k1g_evalDist_samplePrin2Prob_scaled (S : Setup) (k : Option Nat → ProbComp Bool) (z : Bool) :
    (S.N_id : ℝ≥0∞) * 𝒟[samplePrin2Prob S >>= k] {z} = ∑ u ∈ Finset.range S.N_id, 𝒟[k (some u)] {z} := by
  unfold samplePrin2Prob
  by_cases h0 : S.N_id = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte, bind_assoc, pure_bind]
    exact mul_evalDist_sampleIndexRange (Nat.pos_of_ne_zero h0) (fun u => k (some u)) z

private theorem k1g_evalDist_sampleOpkTriple2Prob_scaled (S : Setup) (k : Option (Nat × (Nat × Nat)) → ProbComp Bool)
    (z : Bool) :
    (S.N_opk_tot : ℝ≥0∞) * 𝒟[sampleOpkTriple2Prob S >>= k] {z} =
      ∑ oIdx ∈ Finset.range S.N_opk_tot,
    𝒟[k (some ((oIdx / S.N_opk) / S.N_recv, ((oIdx / S.N_opk) % S.N_recv, oIdx % S.N_opk)))]
    {z} := by
  unfold sampleOpkTriple2Prob
  by_cases h0 : S.N_opk_tot = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte, bind_assoc, pure_bind]
    have hPos : 0 < (S.N_id * S.N_recv) * S.N_opk := Nat.pos_of_ne_zero h0
    have hSpkPos := Nat.pos_of_mul_pos_right hPos
    change (((S.N_id * S.N_recv) * S.N_opk : ℕ) : ℝ≥0∞) * _ = ∑ oIdx ∈ Finset.range ((S.N_id * S.N_recv) * S.N_opk), _
    rw [sum_range_mul_div_mod_ennreal (S.N_id * S.N_recv) S.N_opk (fun sIdx o => 𝒟[k (some (sIdx / S.N_recv,
      (sIdx % S.N_recv, o)))] {z})]
    simp_rw [sum_range_mul_div_mod_ennreal S.N_id S.N_recv (fun u j => ∑ o ∈ Finset.range S.N_opk,
      𝒟[k (some (u, (j, o)))] {z})]
    rw [Nat.cast_mul, Nat.cast_mul, mul_assoc (S.N_id : ℝ≥0∞) (S.N_recv : ℝ≥0∞) (S.N_opk : ℝ≥0∞),
      mul_comm (S.N_id : ℝ≥0∞), mul_assoc ((S.N_recv : ℝ≥0∞) * (S.N_opk : ℝ≥0∞)),
      mul_evalDist_sampleIndexRange (Nat.pos_of_mul_pos_right hSpkPos), Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [mul_comm (S.N_recv : ℝ≥0∞) (S.N_opk : ℝ≥0∞), mul_assoc,
      mul_evalDist_sampleIndexRange (Nat.pos_of_mul_pos_left hSpkPos), Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_evalDist_sampleIndexRange (Nat.pos_of_mul_pos_left hPos) _ z

private theorem evalDist_initParams1Key2Prob_map_bind (S : Setup) (U V : Bytes)
    (g : paramsTy.denote → ProbComp Bool) (z : Bool) :
    𝒟[initParams1Key2Prob S U V >>= fun pa2 => g (params2ToFlat S pa2)] {z} =
      𝒟[sampleIndexRange (fgTotalIndexCount S) >>= fun idx => g (params1KeyFlatVal S U V idx)] {z} := by
  let g2 : params2Ty.denote → ProbComp Bool := fun pa2 => g (params2ToFlat S pa2)
  change 𝒟[initParams1Key2Prob S U V >>= g2] {z} = _
  unfold initParams1Key2Prob
  by_cases hTot0 : fgTotalIndexCount S = 0
  · simp only [hTot0, ↓reduceIte, sampleIndexRange, lt_self_iff_false, ↓reduceDIte, pure_bind]
    have hSplit : S.N_id * S.N_spk_tot + S.N_send_tot * S.N_spk_tot + S.N_send_tot * S.N_id + S.N_send_opk_tot *
      S.N_opk_tot = 0 := hTot0
    exact congrArg (fun p => 𝒟[g p] {z}) (by simp [params2ToFlat, params1KeyFlatVal, paramsOpkVal,
      show S.N_id * S.N_spk_tot = 0 by omega, show S.N_send_tot * S.N_spk_tot = 0 by
        omega, show S.N_send_tot * S.N_id = 0 by omega])
  · simp only [hTot0, ↓reduceIte]
    let nA := S.N_id * S.N_spk_tot
    let nC := S.N_send_tot * S.N_spk_tot
    let nB := S.N_send_tot * S.N_id
    let nD := S.N_send_opk_tot * S.N_opk_tot
    have hTotDef : fgTotalIndexCount S = (nA + nC) + (nB + nD) := by
      unfold fgTotalIndexCount
      omega
    have hSpkSc : ∀ k : Option (Nat × Nat) → ProbComp Bool, (S.N_spk_tot : ℝ≥0∞) * 𝒟[sampleSpkPair2Prob S >>= k] {z} =
        ∑ sIdx ∈ Finset.range S.N_spk_tot, 𝒟[k (some (sIdx / S.N_recv, sIdx % S.N_recv))] {z} := fun k =>
          evalDist_pair_scaled (M := S.N_id) (N := S.N_recv) Prod.mk k z
    have hSOSc : ∀ k : Option (Bool × (Nat × Nat)) →
      ProbComp Bool, (S.N_send_opk_tot : ℝ≥0∞) * 𝒟[sampleSendOpkTarget2Prob S >>= k] {z} =
        ∑ t ∈ Finset.range S.N_send_opk_tot, 𝒟[k (some (true, (t / S.N_send_opk, t % S.N_send_opk)))] {z} := fun k =>
          evalDist_pair_scaled (M := S.N_id) (N := S.N_send_opk) (fun u i => (true, (u, i))) k z
    refine (ENNReal.mul_right_inj (Nat.cast_ne_zero.mpr hTot0) (ENNReal.natCast_ne_top _)).mp ?_
    rw [mul_evalDist_sampleIndexRange (Nat.pos_of_ne_zero hTot0)]
    (conv_lhs => arg 1; rw [hTotDef])
    rw [evalDist_chooseArm2Prob_bind_scaled, evalDist_chooseArm2Prob_bind_scaled, evalDist_chooseArm2Prob_bind_scaled,
      hTotDef, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) (congrArg₂ (· + ·) ?_ ?_)
    · dsimp only [nA]
      simp only [bind_assoc, pure_bind]
      rw [Nat.cast_mul, mul_comm (S.N_id : ℝ≥0∞), mul_assoc, k1g_evalDist_samplePrin2Prob_scaled, Finset.mul_sum]
      simp_rw [hSpkSc]
      conv_rhs => rw [Finset.sum_congr rfl (g :=
        fun idx => 𝒟[g (paramsDhVal S true (idx / S.N_spk_tot) (idx % S.N_spk_tot) U V)] {z}) fun idx hi => by
        simp [params1KeyFlatVal, Finset.mem_range.mp hi],
        sum_range_mul_div_mod_ennreal S.N_id S.N_spk_tot (fun u sIdx => 𝒟[g (paramsDhVal S true u sIdx U V)] {z})]
      refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun _ _ => congrArg (fun p => 𝒟[g p] {z}) ?_
      simp only [params2ToFlat, paramsDhVal, Setup.N_spk_tot]
      rw [min_mul_left_pos (show 0 < S.N_id by have := Finset.mem_range.mp hu; omega), Nat.mul_comm _ S.N_recv,
        Nat.div_add_mod]
      rfl
    · dsimp only [nC]
      simp only [bind_assoc, pure_bind]
      rw [Nat.cast_mul, mul_comm (S.N_send_tot : ℝ≥0∞), mul_assoc, k1g_evalDist_sampleSendTarget2Prob_scaled,
        Finset.mul_sum]
      simp_rw [hSpkSc]
      conv_rhs => rw [Finset.sum_congr rfl (g :=
        fun r => 𝒟[g (paramsDhVal S false (r / S.N_spk_tot) (r % S.N_spk_tot) U V)] {z}) fun r hr => by
          have := Finset.mem_range.mp hr
          dsimp only [nA]
          simp [params1KeyFlatVal, show ¬ (S.N_id * S.N_spk_tot + r < S.N_id * S.N_spk_tot) by omega,
            show S.N_id * S.N_spk_tot + r < S.N_id * S.N_spk_tot + S.N_send_tot * S.N_spk_tot by omega],
        sum_range_mul_div_mod_ennreal S.N_send_tot S.N_spk_tot (fun tIdx sIdx =>
          𝒟[g (paramsDhVal S false tIdx sIdx U V)] {z})]
      refine Finset.sum_congr rfl fun tIdx ht => Finset.sum_congr rfl fun sIdx hs => congrArg (fun p => 𝒟[g p] {z}) ?_
      have hIdPos : 0 < S.N_id :=
        Nat.pos_of_mul_pos_right (Nat.lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_range.mp hs : sIdx <
        S.N_id * S.N_recv))
      simp [params2ToFlat, paramsDhVal]
      exact ⟨eiRaw_sendTarget2OfFlat S (Finset.mem_range.mp ht), by
        dsimp only [Setup.N_spk_tot]
        rw [min_mul_left_pos hIdPos, Nat.mul_comm _ S.N_recv, Nat.div_add_mod]⟩
    · dsimp only [nB]
      simp only [bind_assoc, pure_bind]
      rw [Nat.cast_mul, mul_comm (S.N_send_tot : ℝ≥0∞), mul_assoc, k1g_evalDist_sampleSendTarget2Prob_scaled,
        Finset.mul_sum]
      simp_rw [k1g_evalDist_samplePrin2Prob_scaled]
      conv_rhs => rw [Finset.sum_congr rfl (g := fun r => 𝒟[g (params1KeyIkVal S (r / S.N_id) (r % S.N_id) U V)] {z})
        fun r hr => by
          have := Finset.mem_range.mp hr
          dsimp only [nA, nC]
          simp [params1KeyFlatVal,
            show ¬ (S.N_id * S.N_spk_tot + S.N_send_tot * S.N_spk_tot + r < S.N_id * S.N_spk_tot) by
            omega, show ¬ (S.N_id * S.N_spk_tot + S.N_send_tot * S.N_spk_tot + r <
            S.N_id * S.N_spk_tot + S.N_send_tot * S.N_spk_tot) by
            omega, show S.N_id * S.N_spk_tot + S.N_send_tot * S.N_spk_tot + r <
            S.N_id * S.N_spk_tot + S.N_send_tot * S.N_spk_tot + S.N_send_tot * S.N_id by omega],
        sum_range_mul_div_mod_ennreal S.N_send_tot S.N_id (fun tIdx pIdx =>
          𝒟[g (params1KeyIkVal S tIdx pIdx U V)] {z})]
      refine Finset.sum_congr rfl fun tIdx ht => Finset.sum_congr rfl fun _ _ => congrArg (fun p => 𝒟[g p] {z}) ?_
      simp [params2ToFlat, params1KeyIkVal]
      exact eiRaw_sendTarget2OfFlat S (Finset.mem_range.mp ht)
    · dsimp only [nD]
      simp only [bind_assoc, pure_bind]
      rw [Nat.cast_mul, mul_comm (S.N_send_opk_tot : ℝ≥0∞), mul_assoc, hSOSc, Finset.mul_sum]
      simp_rw [k1g_evalDist_sampleOpkTriple2Prob_scaled]
      conv_rhs => rw [Finset.sum_congr rfl (g :=
        fun r => 𝒟[g (paramsOpkVal S (r / S.N_opk_tot) (r % S.N_opk_tot) U V)] {z}) fun r _ => by
          dsimp only [nA, nC, nB]
          simp [params1KeyFlatVal,
            show ¬ (S.N_id * S.N_spk_tot + S.N_send_tot * S.N_spk_tot + (S.N_send_tot * S.N_id + r) <
            S.N_id * S.N_spk_tot) by
            omega, show ¬ (S.N_id * S.N_spk_tot + S.N_send_tot * S.N_spk_tot + (S.N_send_tot * S.N_id + r) <
            S.N_id * S.N_spk_tot + S.N_send_tot * S.N_spk_tot) by
            omega, show ¬ (S.N_id * S.N_spk_tot + S.N_send_tot * S.N_spk_tot + (S.N_send_tot * S.N_id + r) <
            S.N_id * S.N_spk_tot + S.N_send_tot * S.N_spk_tot + S.N_send_tot * S.N_id) by
            omega, show S.N_id * S.N_spk_tot + S.N_send_tot * S.N_spk_tot + (S.N_send_tot * S.N_id + r) -
            (S.N_id * S.N_spk_tot + S.N_send_tot * S.N_spk_tot + S.N_send_tot * S.N_id) = r by omega],
        sum_range_mul_div_mod_ennreal S.N_send_opk_tot S.N_opk_tot (fun tIdx oIdx =>
          𝒟[g (paramsOpkVal S tIdx oIdx U V)] {z})]
      refine Finset.sum_congr rfl fun tIdx _ => Finset.sum_congr rfl fun oIdx ho => congrArg (fun p => 𝒟[g p] {z}) ?_
      have hSpkPos : 0 < S.N_id * S.N_recv :=
        Nat.pos_of_mul_pos_right (Nat.lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_range.mp ho : oIdx <
        (S.N_id * S.N_recv) * S.N_opk))
      have hIdPos := Nat.pos_of_mul_pos_right hSpkPos
      simp only [params2ToFlat, paramsOpkVal, Setup.N_send_opk_tot, Setup.N_spk_tot, Setup.N_opk_tot]
      rw [min_mul_left_pos hIdPos, min_mul_left_pos hIdPos, min_mul_left_pos hSpkPos,
        Nat.mul_comm (tIdx / S.N_send_opk) S.N_send_opk, Nat.div_add_mod,
        Nat.mul_comm (oIdx / S.N_opk / S.N_recv) S.N_recv, Nat.div_add_mod,
        Nat.mul_comm (oIdx / S.N_opk) S.N_opk, Nat.div_add_mod]; rfl

private theorem simulateQ_primBaseImpl_unifGdhSign_bind {α β : Type} (P : Primitives)
    (rest : QueryImpl sigAndDdhSpec ProbComp) (m : ProbComp α) (f : α → OracleComp GdhSignSimSpec β) :
    simulateQ (primBaseImpl P + rest) (unifGdhSign m >>= f) =
    (m >>= fun a => simulateQ (primBaseImpl P + rest) (f a)) := by
  induction m using OracleComp.inductionOn with
  | pure a =>
    change simulateQ (primBaseImpl P + rest) (pure a >>= f) = _
    simp only [pure_bind]
  | query_bind q _ ih =>
    change simulateQ (primBaseImpl P + rest) ((liftM (OracleSpec.query (spec := GdhSignSimSpec) (.inl (.inl q))) >>=
      fun u => unifGdhSign _) >>= f) = _
    rw [bind_assoc, simulateQ_bind, simulateQ_query, bind_assoc]
    exact congrArg _ (funext ih)

private theorem probComp_bind_congr_support {α β : Type} (m : ProbComp α) (f₁ f₂ : α → ProbComp β)
    (h : ∀ x ∈ support m, f₁ x = f₂ x) : (m >>= f₁) = (m >>= f₂) := by
  induction m using OracleComp.inductionOn with
  | pure a => exact h a (by simp)
  | query_bind q r ih =>
    change ((liftM (OracleSpec.query q) >>= r) >>= f₁) = ((liftM (OracleSpec.query q) >>= r) >>= f₂)
    rw [bind_assoc, bind_assoc]
    exact congrArg _ (funext fun u => ih u fun x hx => h x (by
      change x ∈ support (liftM (OracleSpec.query q) >>= r)
      rw [mem_support_bind_iff]
      exact ⟨u, by simp, hx⟩))

/-! ## State Projection Homomorphism -/

private def sigSlack (S : Setup) (K : Nat) : Nat := min S.N_spk_tot S.N_recv - min K (min S.N_spk_tot S.N_recv)
private def mapState1Key2 (S : Setup) (K : Nat) (s2 : gdh1KeyState2Ty.denote) : gdh1KeyStateTy.denote :=
  ((params2ToFlat S s2.1.1, s2.1.2), s2.2 + sigSlack S K)
private def Inv1Key2 (S : Setup) (K k : Nat) (s2 : gdh1KeyState2Ty.denote) : Prop :=
  InBoundsParams2 S s2.1.1 ∧ (sigSlack S K = 0 ∨ k ≤ s2.2)

private theorem Inv1Key2_mono {S : Setup} {K k : Nat} {s2 : gdh1KeyState2Ty.denote}
    (h : Inv1Key2 S K (k + 1) s2) : Inv1Key2 S K k s2 := ⟨h.1, h.2.imp id fun _ => by omega⟩

private theorem callGdhHandle2_eval_map_eq (S : Setup) (K k : Nat) {Δ : List PT}
    (st2 : Var Δ gdh1KeyState2Ty) (q2 : Var Δ keyIndQueryTy) (env2 : Env Δ)
    {Δ' : List PT} (st1 : Var Δ' gdh1KeyStateTy) (q1 : Var Δ' keyIndQueryTy) (env1 : Env Δ')
    (s2 : gdh1KeyState2Ty.denote) (gq : KeyIndQuery S) (hInv : Inv1Key2 S K (k + 1) s2)
    (hs2 : env2.get st2 = s2) (hq2 : env2.get q2 = (keyIndCodec S).qenc gq)
    (hs1 : env1.get st1 = mapState1Key2 S K s2) (hq1 : env1.get q1 = (keyIndCodec S).qenc gq) :
    (fun r : keyIndRespTy.denote × gdh1KeyState2Ty.denote => (r.1, mapState1Key2 S K r.2)) <$>
        (callGdhHandle2 S K st2 q2).eval env2 = (callGdhHandle S K st1 q1).eval env1 ∧
    ∀ r ∈ support ((callGdhHandle2 S K st2 q2).eval env2), Inv1Key2 S K k r.2 := by
  rcases s2 with ⟨⟨pa2, sm⟩, sigB2⟩
  obtain ⟨hMap, hSup⟩ := gdhHandle2_eval_map_eq S K pa2 hInv.1 sm gq
  unfold callGdhHandle2 callGdhHandle
  simp only [letV_eval, bindV, Comp.eval, v, Expr.eval, Env.get, Ext.wk, renameComp_eval, pullEnv_twoVarRen,
    liftGdhComp_eval, hs2, hq2, hs1, hq1, mapState1Key2]
  constructor
  · have hL := congrArg liftGdhToSign hMap
    rw [liftGdhToSign_map] at hL
    rw [← hL]
    simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind]
  · intro r hr
    rw [mem_support_bind_iff] at hr
    rcases hr with ⟨res, hres, hrEq⟩
    simp only [support_pure, Set.mem_singleton_iff] at hrEq
    subst hrEq
    exact ⟨by dsimp only; rw [hSup res (mem_support_liftGdhToSign hres)]; exact hInv.1, hInv.2.imp id fun _ => by
      dsimp only
      omega⟩

private theorem initPrin1Key2B_eval_map_eq (S : Setup) (K k : Nat) (s2 : gdh1KeyState2Ty.denote)
    (u : Fin S.N_id) (hInv : Inv1Key2 S K (k + 1) s2) :
    let env2 : Env [.nat, gdh1KeyState2Ty,
      keyIndQueryTy] := .cons u.val (.cons s2 (.cons ((keyIndCodec S).qenc (.initPrin u)) .nil))
    let env1 : Env [.nat, gdh1KeyStateTy,
      keyIndQueryTy] := .cons u.val (.cons (mapState1Key2 S K s2) (.cons ((keyIndCodec S).qenc (.initPrin u)) .nil))
    (fun r : keyIndRespTy.denote × gdh1KeyState2Ty.denote => (r.1, mapState1Key2 S K r.2)) <$>
        (initPrin1Key2B K (Γ₁ := [gdh1KeyState2Ty, keyIndQueryTy]) (Γ₂ := [.nat, gdh1KeyState2Ty,
          keyIndQueryTy]) .zero .zero).eval env2 =
      (initPrin1KeyB K (Γ₁ := [gdh1KeyStateTy, keyIndQueryTy]) (Γ₂ := [.nat, gdh1KeyStateTy,
        keyIndQueryTy]) .zero .zero).eval env1 ∧
    ∀ r ∈ support ((initPrin1Key2B K (Γ₁ := [gdh1KeyState2Ty, keyIndQueryTy]) (Γ₂ := [.nat, gdh1KeyState2Ty,
      keyIndQueryTy]) .zero .zero).eval env2), Inv1Key2 S K k r.2 := by
  rcases s2 with ⟨⟨pa2, sm⟩, sigB2⟩; dsimp only; unfold initPrin1Key2B initPrin1KeyB
  simp only [letV_eval, bindV, Comp.eval, smBase, v, Expr.eval, Env.get, Ext.wk, mapState1Key2]
  let qEnc : keyIndQueryTy.denote := (keyIndCodec S).qenc (.initPrin u)
  let e2 : Env [keyIndStateTy, simTy, params2Ty, .nat, gdh1KeyState2Ty,
    keyIndQueryTy] := Env.cons sm.1 (.cons sm (.cons pa2 (.cons u.val (.cons ((pa2, sm), sigB2) (.cons qEnc .nil)))))
  let e1 : Env [keyIndStateTy, simTy, paramsTy, .nat, gdh1KeyStateTy,
    keyIndQueryTy] :=
    Env.cons sm.1 (.cons sm (.cons (params2ToFlat S pa2) (.cons u.val (.cons ((params2ToFlat S pa2, sm),
    sigB2 + sigSlack S K) (.cons qEnc .nil)))))
  have hcAny : (eAny K (stPrin (.var .zero)) fun p =>
    natEq (.fst (.var p)) (.var (.succ (.succ (.succ (.succ .zero)))))).eval e2 =
      (eAny K (stPrin (.var .zero)) fun p =>
        natEq (.fst (.var p)) (.var (.succ (.succ (.succ (.succ .zero)))))).eval e1 := rfl
  dsimp only [e2, e1, qEnc] at hcAny; change _ ∧ _; rw [← hcAny]
  cases (eAny K (stPrin (.var .zero)) fun p =>
    natEq (.fst (.var p)) (.var (.succ (.succ (.succ (.succ .zero)))))).eval
      (Env.cons (t := keyIndStateTy) sm.1 (Env.cons (t := simTy) sm (Env.cons (t := params2Ty) pa2
        (Env.cons (t := .nat) u.val (Env.cons (t := gdh1KeyState2Ty) ((pa2, sm),
          sigB2) (Env.cons (t := keyIndQueryTy) ((keyIndCodec S).qenc (.initPrin u)) .nil))))))
  · have hPT : (eCaseOpt (pa2PrinTarget (.var (.succ (.succ .zero)))) (.bool false) fun uT =>
      natEq (.var (.succ (.succ (.succ (.succ .zero))))) (.var uT)).eval e2 =
        (Expr.and (paPrinFlag (.var (.succ (.succ .zero))))
          (natEq (.var (.succ (.succ (.succ .zero)))) (paPrinIdx (.var (.succ (.succ .zero)))))).eval e1 := by
      simp only [e2, e1, eCaseOpt, pa2PrinTarget, paPrinFlag, paPrinIdx, natEq_eval, Expr.eval,
        Env.get]; rcases pa2 with ⟨_, _, _, _ | uT, _, _, _, _, _, _⟩ <;> simp [params2ToFlat]
    dsimp only [e2, e1, qEnc] at hPT; have hUp : pa2.2.2.1 = (params2ToFlat S pa2).2.2.1 := by
        rcases pa2 with ⟨_, _, _, _, _, _, _, _, _, _⟩
        rfl
    simp only [Bool.false_eq_true, ↓reduceIte, hPT, liftGdhComp_eval, gPrim_eval, map_eq_bind_pure_comp, bind_assoc,
      Function.comp_def, pure_bind]
    refine ⟨_root_.bind_congr fun _ => _root_.bind_congr fun _ => by
      simp [pa2Up, paUp, litB, peMk, rInitPrin, stUpd, stMk, smUpd, smMk, smFgL, smRaw, smLog, smPows, stSecb, stPrin,
        stSpks, stOpks, stResps, stUsedO, stUsedN, stSess, stAdv, stRo, stKyb, Expr.eval, hUp],
      fun _ hr => by
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
        rcases hr with ⟨_, _, _, _, rfl⟩
        exact Inv1Key2_mono hInv⟩
  · simp only [↓reduceIte, map_pure, support_pure,
      Set.mem_singleton_iff]; exact ⟨by simp [rNone, Expr.eval], fun _ hr => hr ▸ Inv1Key2_mono hInv⟩

private theorem genSpk1Key2B_eval_map_eq (S : Setup) (K k : Nat) (s2 : gdh1KeyState2Ty.denote)
    (u : Fin S.N_id) (j : Fin S.N_recv) {T1 T2 : PT} (r1Val : T1.denote) (r2Val : T2.denote) (hInv : Inv1Key2 S K (k +
      1) s2) :
    let qEnc : keyIndQueryTy.denote := (keyIndCodec S).qenc (.genSPK u j)
    let env2 : Env [.prod .nat .nat, T2, T1, gdh1KeyState2Ty,
      keyIndQueryTy] := Env.cons (u.val, j.val) (.cons r2Val (.cons r1Val (.cons s2 (.cons qEnc .nil))))
    let env1 : Env [.prod .nat .nat, T2, T1, gdh1KeyStateTy,
      keyIndQueryTy] :=
      Env.cons (u.val, j.val) (.cons r2Val (.cons r1Val (.cons (mapState1Key2 S K s2) (.cons qEnc .nil))))
    (fun r : keyIndRespTy.denote × gdh1KeyState2Ty.denote => (r.1, mapState1Key2 S K r.2)) <$>
        (genSpk1Key2B S K (.succ (.succ (.succ .zero))) (.succ (.succ (.succ (.succ .zero)))) .zero).eval env2 =
      (genSpk1KeyB S K (.succ (.succ (.succ .zero))) (.succ (.succ (.succ (.succ .zero)))) .zero).eval env1 ∧
    ∀ r ∈ support
      ((genSpk1Key2B S K (.succ (.succ (.succ .zero))) (.succ (.succ (.succ (.succ .zero)))) .zero).eval env2),
      Inv1Key2 S K k r.2 := by
  dsimp only; unfold genSpk1Key2B genSpk1KeyB; set qEnc : keyIndQueryTy.denote :=
    (keyIndCodec S).qenc (.genSPK u j) with hqEnc
  let base2 : Env [.prod .nat .nat, T2, T1, gdh1KeyState2Ty,
    keyIndQueryTy] := Env.cons (u.val, j.val) (.cons r2Val (.cons r1Val (.cons s2 (.cons qEnc .nil))))
  let base1 : Env [.prod .nat .nat, T2, T1, gdh1KeyStateTy,
    keyIndQueryTy] :=
    Env.cons (u.val, j.val) (.cons r2Val (.cons r1Val (.cons (mapState1Key2 S K s2) (.cons qEnc .nil))))
  let st2 : Var [.prod .nat .nat, T2, T1, gdh1KeyState2Ty,
    keyIndQueryTy] gdh1KeyState2Ty := .succ (.succ (.succ .zero))
  let x2 : Var [.prod .nat .nat, T2, T1, gdh1KeyState2Ty, keyIndQueryTy] (.prod .nat .nat) := .zero
  let st1 : Var [.prod .nat .nat, T2, T1, gdh1KeyStateTy, keyIndQueryTy] gdh1KeyStateTy := .succ (.succ (.succ .zero))
  let x1 : Var [.prod .nat .nat, T2, T1, gdh1KeyStateTy, keyIndQueryTy] (.prod .nat .nat) := .zero
  have hOuter : (eCaseOpt (pa2PrinTarget (.fst (.fst (v st2)))) (.bool false) fun uT =>
    natEq (.fst (v x2)) (v uT)).eval base2 =
      (Expr.and (paPrinFlag (.fst (.fst (v st1))))
        (natEq (.fst (v x1)) (paPrinIdx (.fst (.fst (v st1)))))).eval base1 := by
    rcases s2 with ⟨⟨pa2, sm⟩, sigB2⟩; simp only [base2, base1, st2, x2, st1, x1, eCaseOpt, pa2PrinTarget, paPrinFlag,
      paPrinIdx, natEq_eval, v, Expr.eval, Env.get, Ext.wk, mapState1Key2]
    rcases pa2 with ⟨_, _, _, _ | uT, _, _, _, _, _, _⟩ <;> simp [params2ToFlat]
  dsimp only [st2, x2, base2, st1, x1, base1] at hOuter; simp only [Comp.eval]; rw [hOuter]
  by_cases hT : (Expr.and (paPrinFlag (.fst (.fst (v st1))))
    (natEq (.fst (v x1)) (paPrinIdx (.fst (.fst (v st1)))))).eval base1 = true
  · clear_value qEnc; clear hqEnc; dsimp only [st1, x1, base1] at hT; simp only [hT,
      ↓reduceIte]; rcases s2 with ⟨⟨pa2, sm⟩, sigB2⟩
    simp only [letV_eval, caseOptV, bindV, Comp.eval, smBase, v, Expr.eval, Env.get, Ext.wk, mapState1Key2]
    let mid2 : Env [.nat, keyIndStateTy, simTy, params2Ty, .prod .nat .nat, T2, T1, gdh1KeyState2Ty,
      keyIndQueryTy] := Env.cons sigB2 (.cons sm.1 (.cons sm (.cons pa2 base2)))
    let mid1 : Env [.nat, keyIndStateTy, simTy, paramsTy, .prod .nat .nat, T2, T1, gdh1KeyStateTy,
      keyIndQueryTy] := Env.cons (sigB2 + sigSlack S K) (.cons sm.1 (.cons sm (.cons (params2ToFlat S pa2) base1)))
    have hAnyEq : (eAny K (stSpks (.var (.succ .zero))) fun p =>
      nat2Eq (.fst (.var p)) (.var (.succ (.succ (.succ (.succ (.succ .zero))))))).eval mid2 =
        (eAny K (stSpks (.var (.succ .zero))) fun p =>
          nat2Eq (.fst (.var p)) (.var (.succ (.succ (.succ (.succ (.succ .zero))))))).eval mid1 := rfl
    dsimp only [mid2, mid1, base2, base1, mapState1Key2] at hAnyEq; rw [← hAnyEq]
    cases (eAny K (stSpks (.var (.succ .zero))) fun p =>
      nat2Eq (.fst (.var p)) (.var (.succ (.succ (.succ (.succ (.succ .zero))))))).eval
        (Env.cons (t := .nat) sigB2
          (Env.cons (t := keyIndStateTy) sm.1 (Env.cons (t := simTy) sm (Env.cons (t := params2Ty) pa2
          (Env.cons (t := .prod .nat .nat) (u.val,
            j.val) (Env.cons (t := T2) r2Val (Env.cons (t := T1) r1Val (Env.cons (t := gdh1KeyState2Ty) ((pa2, sm),
            sigB2) (Env.cons (t := keyIndQueryTy) qEnc .nil)))))))))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hFindEq : (eFind K (stPrin (.var (.succ .zero))) fun p =>
        natEq (.fst (.var p)) (.fst (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))).eval mid2 =
          (eFind K (stPrin (.var (.succ .zero))) fun p =>
            natEq (.fst (.var p)) (.fst (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))).eval mid1 := rfl
      dsimp only [mid2, mid1, base2, base1, mapState1Key2] at hFindEq; rw [← hFindEq]
      cases (eFind K (stPrin (.var (.succ .zero))) fun p =>
        natEq (.fst (.var p)) (.fst (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))).eval
          (Env.cons (t := .nat) sigB2
            (Env.cons (t := keyIndStateTy) sm.1 (Env.cons (t := simTy) sm (Env.cons (t := params2Ty) pa2
            (Env.cons (t := .prod .nat .nat) (u.val,
              j.val) (Env.cons (t := T2) r2Val (Env.cons (t := T1) r1Val (Env.cons (t := gdh1KeyState2Ty) ((pa2, sm),
              sigB2) (Env.cons (t := keyIndQueryTy) qEnc .nil))))))))) with
      | none => simp only [map_pure, support_pure,
          Set.mem_singleton_iff]; exact ⟨by simp [rNone, Expr.eval], fun _ hr => hr ▸ Inv1Key2_mono hInv⟩
      | some ue =>
        simp only [natEq, Expr.eval, Env.get]
        have hSigZero : decide (sigB2 = 0) = decide (sigB2 + sigSlack S K = 0) := by
          rcases hInv.2 with hSl0 | hLe
          · rw [hSl0, Nat.add_zero]
          · have hPos : 0 < (sigB2 : Nat) := lt_of_lt_of_le (Nat.succ_pos k) hLe
            simp only [Nat.ne_of_gt hPos, Nat.ne_of_gt (lt_of_lt_of_le hPos (Nat.le_add_right _ _)), decide_false]
        rw [hSigZero]; by_cases hZ : decide (sigB2 + sigSlack S K = 0) = true
        · simp only [hZ, ↓reduceIte, map_pure, support_pure, Set.mem_singleton_iff]
          exact ⟨by simp [rNone, Expr.eval], fun _ hr => by
            subst hr
            exact ⟨hInv.1, Or.inl (Nat.eq_zero_of_add_eq_zero_left (of_decide_eq_true hZ))⟩⟩
        · simp only [hZ, Bool.false_eq_true, ↓reduceIte]
          have hBeq : ∀ a b : Nat, (a == b) = decide (a = b) := fun a b => by cases h : (a == b) <;> simp_all
          have hSpkT : (eCaseOpt (pa2SpkTarget (.var (.succ (.succ (.succ (.succ .zero)))))) (.bool false) fun sp =>
            nat2Eq (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))) (.var sp)).eval (.cons ue mid2) =
              (natEq (spkFlatIdxE S (.fst (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))
                (.snd (.var (.succ (.succ (.succ (.succ (.succ .zero))))))))
                (paSpkIdx (.var (.succ (.succ (.succ (.succ .zero))))))).eval (.cons ue mid1) := by
            simp only [mid2, mid1, base2, base1, eCaseOpt, pa2SpkTarget, paSpkIdx, spkFlatIdxE, mulRight, nat2Eq,
              natEq_eval, Expr.eval, Env.get, hBeq]
            have hM := spkTarget_match_eq S pa2 hInv.1 u j; rcases pa2 with ⟨_, _, _, _, _, _, _ | sp, _, _, _⟩ <;>
              exact hM
          dsimp only [mid2, mid1, base2, base1, mapState1Key2] at hSpkT
          have hV : pa2.2.1 = (params2ToFlat S pa2).2.1 := by
              rcases pa2 with ⟨_, _, _, _, _, _, _, _, _, _⟩
              rfl
          rw [hSpkT]; simp only [liftGdhComp_eval, gPrim_eval, sigChalQ_dsl_eval]; constructor
          · simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind]
            refine _root_.bind_congr fun _ => _root_.bind_congr fun _ => ?_
            simp only [pa2V, paV, litB, encEC, consB, Expr.eval, Env.get, hV]
            refine _root_.bind_congr fun _ => _root_.bind_congr fun _ => _root_.bind_congr fun _ => ?_
            simp only [encKEM, consB, Expr.eval]; refine _root_.bind_congr fun _ => ?_
            have hSub : (sigB2 : Nat) - 1 + sigSlack S K = (sigB2 : Nat) + sigSlack S K - 1 := by
              rcases hInv.2 with hSl0 | hLe
              · rw [hSl0, Nat.add_zero, Nat.add_zero]
              · exact (Nat.sub_add_comm (le_trans (Nat.succ_le_succ (Nat.zero_le k)) hLe)).symm
            simp [u32OfNat, sbMk, buMk, peIkAPk, rBundle, stUpd, stMk, smUpd, smMk, smFgL, smRaw, smLog, smPows,
              stSecb, stPrin, stSpks, stOpks, stResps, stUsedO, stUsedN, stSess, stAdv, stRo, stKyb, Expr.eval,
                hSub]; rfl
          · intro _ hr; simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
            rcases hr with ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩; exact ⟨hInv.1, hInv.2.imp id fun _ => by
              dsimp only
              omega⟩
    · simp only [↓reduceIte, map_pure, support_pure,
        Set.mem_singleton_iff]; exact ⟨by simp [rNone, Expr.eval], fun _ hr => hr ▸ Inv1Key2_mono hInv⟩
  · dsimp only [st1, x1, base1] at hT; simp only [hT, Bool.false_eq_true, ↓reduceIte]
    exact callGdhHandle2_eval_map_eq S K k st2 (.succ (.succ (.succ (.succ .zero)))) base2 st1
      (.succ (.succ (.succ (.succ .zero)))) base1 s2 (.genSPK u j) hInv rfl hqEnc rfl hqEnc

private theorem gdh1KeyHandle2_eval_map_eq (S : Setup) (K k : Nat) (s2 : gdh1KeyState2Ty.denote)
    (gq : KeyIndQuery S) (hInv : Inv1Key2 S K (k + 1) s2) :
    (fun r : keyIndRespTy.denote × gdh1KeyState2Ty.denote => (r.1, mapState1Key2 S K r.2)) <$>
        (gdh1KeyHandle2 S K).eval (.cons s2 (.cons ((keyIndCodec S).qenc gq) .nil)) =
      (gdh1KeyHandle S K).eval (.cons (mapState1Key2 S K s2) (.cons ((keyIndCodec S).qenc gq) .nil)) ∧
    ∀ r ∈ support
    ((gdh1KeyHandle2 S K).eval (.cons s2 (.cons ((keyIndCodec S).qenc gq) .nil))), Inv1Key2 S K k r.2 := by
  cases hq : gq
  case initPrin u => simpa only [gdh1KeyHandle2, gdh1KeyHandle, keyIndCodec, keyIndQenc, caseSumV, Comp.eval, v,
      Expr.eval, Env.get, Ext.wk] using initPrin1Key2B_eval_map_eq S K k s2 u hInv
  case genSPK u j => simpa only [gdh1KeyHandle2, gdh1KeyHandle, keyIndCodec, keyIndQenc, caseSumV, Comp.eval, v,
      Expr.eval, Env.get, Ext.wk] using genSpk1Key2B_eval_map_eq S K k s2 u j _ _ hInv
  all_goals
    simp only [gdh1KeyHandle2, gdh1KeyHandle, keyIndCodec, keyIndQenc, caseSumV, Comp.eval, v, Expr.eval, Env.get,
      Ext.wk]
    exact callGdhHandle2_eval_map_eq S K k _ _ _ _ _ _ s2 gq hInv rfl (by simp [hq, keyIndCodec, keyIndQenc]) rfl (by
      simp [hq, keyIndCodec, keyIndQenc])

private theorem gdh1KeyFinish2_eval_eq (S : Setup) (K : Nat) (s2 : gdh1KeyState2Ty.denote) (b : Bool) :
    (gdh1KeyFinish2 S K).eval (.cons s2 (.cons b .nil)) = (gdh1KeyFinish S K).eval
    (.cons (mapState1Key2 S K s2) (.cons b .nil)) := by
  rcases s2 with ⟨⟨pa2, sm⟩, sigB2⟩
  simp only [gdh1KeyFinish2, gdh1KeyFinish, mapState1Key2, letV_eval, renameComp_eval, pullEnv_twoVarRen,
    liftGdhComp_eval, v, Expr.eval, Env.get, Ext.wk, gdhFinish2_eval_eq S K pa2 sm b]

private def runFrom1Key2 (S : Setup) (K : Nat) (A : OracleComp (unifSpec + keyIndSpec S) Bool)
    (x0 : gdh1KeyState2Ty.denote) :
    OracleComp GdhSignSimSpec Bytes :=
  do
  let (b, s') ← (simulateQ (handlerImpl (C := keyIndCodec S) (gdh1KeyHandle2 S K)) A).run x0;
    (gdh1KeyFinish2 S K).eval (.cons s' (.cons b .nil))

private theorem simulateQ_gdh1KeyHandle2_bind_eq {α : Type} (S : Setup) (K : Nat)
    (mx : OracleComp (unifSpec + keyIndSpec S) α)
    (qRem : Nat) (hMx : IsQueryBoundP mx (fun q : ℕ ⊕ KeyIndQuery S => q.isRight = true) qRem)
    (s2 : gdh1KeyState2Ty.denote) (hInv : Inv1Key2 S K qRem s2)
    (f2 : α × gdh1KeyState2Ty.denote → OracleComp GdhSignSimSpec Bytes) (f1 : α × gdh1KeyStateTy.denote →
      OracleComp GdhSignSimSpec Bytes)
    (hf : ∀ a s2', f2 (a, s2') = f1 (a, mapState1Key2 S K s2')) :
    ((simulateQ (handlerImpl (C := keyIndCodec S) (gdh1KeyHandle2 S K)) mx).run s2 >>= f2) =
      ((simulateQ (handlerImpl (C := keyIndCodec S) (gdh1KeyHandle S K)) mx).run (mapState1Key2 S K s2) >>= f1) := by
  induction mx using OracleComp.inductionOn generalizing qRem s2 with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, pure_bind]
    exact hf a s2
  | query_bind q k ih =>
    rw [isQueryBoundP_query_bind_iff] at hMx
    rcases q with uq | gq
    · rcases hMx with ⟨_, hCont⟩
      simp only [Sum.isRight_inl, Bool.false_eq_true, ↓reduceIte] at hCont
      rw [simulateQ_query_bind, simulateQ_query_bind, StateT.run_bind, StateT.run_bind]
      change (((pqSigAndDdhIface.fwdU uq >>= fun u => pure (u,
        s2)) >>= fun x =>
        (simulateQ (handlerImpl (C := keyIndCodec S) (gdh1KeyHandle2 S K)) (k x.1)).run x.2) >>= f2) =
        (((pqSigAndDdhIface.fwdU uq >>= fun u => pure (u,
          mapState1Key2 S K s2)) >>= fun x =>
          (simulateQ (handlerImpl (C := keyIndCodec S) (gdh1KeyHandle S K)) (k x.1)).run x.2) >>= f1)
      simp only [bind_assoc, pure_bind]
      exact _root_.bind_congr fun u => ih u qRem (hCont u) s2 hInv
    · rcases hMx with ⟨hFirst, hCont⟩
      have hPos : 0 < qRem := hFirst.elim (fun hAbs => absurd rfl hAbs) id
      obtain ⟨n, rfl⟩ : ∃ n, qRem = n + 1 := ⟨qRem - 1, by omega⟩
      simp only [Sum.isRight_inr, ↓reduceIte, Nat.add_sub_cancel] at hCont
      obtain ⟨hStep, hPres⟩ := gdh1KeyHandle2_eval_map_eq S K n s2 gq hInv
      rw [simulateQ_query_bind, simulateQ_query_bind, StateT.run_bind, StateT.run_bind]
      change (((do
          let p ← (gdh1KeyHandle2 S K).eval (.cons s2 (.cons ((keyIndCodec S).qenc gq) .nil))
          pure ((keyIndCodec S).rdec gq p.1, p.2)) >>= fun x =>
        (simulateQ (handlerImpl (C := keyIndCodec S) (gdh1KeyHandle2 S K)) (k x.1)).run x.2) >>= f2) =
        (((do
          let p ← (gdh1KeyHandle S K).eval (.cons (mapState1Key2 S K s2) (.cons ((keyIndCodec S).qenc gq) .nil))
          pure ((keyIndCodec S).rdec gq p.1, p.2)) >>= fun x =>
          (simulateQ (handlerImpl (C := keyIndCodec S) (gdh1KeyHandle S K)) (k x.1)).run x.2) >>= f1)
      rw [← hStep]
      simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind]
      exact bind_congr_of_forall_mem_support _ fun r hr =>
        ih ((keyIndCodec S).rdec gq r.1) n (hCont _) r.2 (hPres r hr)

private theorem fgKeyInd1KeyGapDh2Prog_eval_runFrom1Key2 (S : Setup) (K : Nat)
    (A : OracleComp (unifSpec + keyIndSpec S) Bool) (U V : Bytes) :
    (fgKeyInd1KeyGapDh2Prog S K).eval (fun _ => A) (U, V) =
      (unifGdhSign (initParams1Key2Prob S U V) >>= fun pa2 => do
        let secb ← unifGdhSign ($ᵗ Bool)
        runFrom1Key2 S K A
          ((pa2, simStateToVal (FgKeyInd1KeySimState.empty S secb).sim), min K (min S.N_spk_tot S.N_recv))) := by
  simp only [CostedReduction.eval, fgKeyInd1KeyGapDh2Prog, initAdv4_1Key2, initAdv4_1Key2Base, bindV, letV_eval,
    Comp.eval,
    liftGdhComp_eval, gPrim_eval, sBool_eval, emptySimE_eval (S := S), initParams1Key2C_eval, v, Expr.eval, Env.get,
      Ext.wk,
    liftGdhToSign_bind, liftGdhToSign_pure, unifGdhSign, unifGdh, FgGapDh_embedPrim_eq, FgGapDh_embedUnif_eq,
      bind_assoc, pure_bind]; rfl

private theorem runFrom1Key2_eq_runFrom1Key (S : Setup) (K : Nat) (pa2 : params2Ty.denote)
    (hB : InBoundsParams2 S pa2)
    (A : OracleComp (unifSpec + keyIndSpec S) Bool) (hA : IsQueryBoundP A (fun q : ℕ ⊕ KeyIndQuery S => q.isRight =
      true) K) (secb : Bool) :
    runFrom1Key2 S K A ((pa2, simStateToVal (FgKeyInd1KeySimState.empty S secb).sim),
      min K (min S.N_spk_tot S.N_recv)) =
      runFrom1Key S K A (sim1KeyStateToVal (params2ToFlat S pa2) (FgKeyInd1KeySimState.empty S secb)) := by
  have hInit : mapState1Key2 S K ((pa2, simStateToVal (FgKeyInd1KeySimState.empty S secb).sim),
    min K (min S.N_spk_tot S.N_recv)) =
      sim1KeyStateToVal (params2ToFlat S pa2) (FgKeyInd1KeySimState.empty S secb) := by
    unfold mapState1Key2 sim1KeyStateToVal FgKeyInd1KeySimState.empty
    exact Prod.ext rfl (by
      change min K (min S.N_spk_tot S.N_recv) + sigSlack S K = min S.N_spk_tot S.N_recv
      unfold sigSlack
      omega)
  have hInv : Inv1Key2 S K K ((pa2, simStateToVal (FgKeyInd1KeySimState.empty S secb).sim),
    min K (min S.N_spk_tot S.N_recv)) :=
    ⟨hB, by unfold sigSlack; by_cases hle : min S.N_spk_tot S.N_recv ≤ K <;> [left; right] <;> omega⟩
  unfold runFrom1Key2 runFrom1Key
  rw [← hInit]
  exact simulateQ_gdh1KeyHandle2_bind_eq S K A K hA _ hInv
    (fun p => (gdh1KeyFinish2 S K).eval (.cons p.2 (.cons p.1 .nil)))
    (fun p => (gdh1KeyFinish S K).eval (.cons p.2 (.cons p.1 .nil))) (fun a s2' => gdh1KeyFinish2_eval_eq S K s2' a)

private theorem evalDist_simulateQ_primBaseImpl_of_run_eq_param
    (P : Primitives) (S : Setup) (U V : Bytes) (rest : QueryImpl sigAndDdhSpec ProbComp)
    (kFinal : Bytes → ProbComp Bool) (m2 m1 : OracleComp GdhSignSimSpec Bytes)
    (run2 : params2Ty.denote → OracleComp GdhSignSimSpec Bytes)
    (run1 : paramsTy.denote → OracleComp GdhSignSimSpec Bytes)
    (hRun2 : m2 = (unifGdhSign (initParams1Key2Prob S U V) >>= run2))
    (hRun1 : m1 = (unifGdhSign (sampleIndexRange (fgTotalIndexCount S)) >>=
      fun idx => run1 (params1KeyFlatVal S U V idx)))
    (hAgree : ∀ pa2, InBoundsParams2 S pa2 → run2 pa2 = run1 (params2ToFlat S pa2)) :
    𝒟[simulateQ (primBaseImpl P + rest) m2 >>= kFinal] = 𝒟[simulateQ (primBaseImpl P + rest) m1 >>= kFinal] := by
  rw [hRun2, hRun1, simulateQ_primBaseImpl_unifGdhSign_bind, simulateQ_primBaseImpl_unifGdhSign_bind, bind_assoc,
    bind_assoc]
  let g : paramsTy.denote → ProbComp Bool := fun pa => simulateQ (primBaseImpl P + rest) (run1 pa) >>= kFinal
  rw [probComp_bind_congr_support (initParams1Key2Prob S U V) _ (fun pa2 => g (params2ToFlat S pa2))
    fun pa2 hMem => by dsimp only [g]; rw [hAgree pa2 (mem_support_initParams1Key2Prob_inBounds S U V hMem)]]
  exact MeasureTheory.Measure.ext_of_singleton (evalDist_initParams1Key2Prob_map_bind S U V g)

private theorem evalDist_gapDhWithSignExp_of_run_eq_param
    (P : Primitives) (isValidDhTriple : Bytes → Bytes → Bytes → Bool) (pow8 : Bytes → Bytes)
    (S : Setup) (A2 A1 : GapDhWithSignAdv)
    (run2 : Bytes → Bytes → params2Ty.denote → OracleComp GdhSignSimSpec Bytes)
    (run1 : Bytes → Bytes → paramsTy.denote → OracleComp GdhSignSimSpec Bytes)
    (hRun2 : ∀ U V, A2.run U V = (unifGdhSign (initParams1Key2Prob S U V) >>= run2 U V))
    (hRun1 : ∀ U V, A1.run U V =
      (unifGdhSign (sampleIndexRange (fgTotalIndexCount S)) >>= fun idx => run1 U V (params1KeyFlatVal S U V idx)))
    (hAgree : ∀ U V pa2, InBoundsParams2 S pa2 → run2 U V pa2 = run1 U V (params2ToFlat S pa2)) :
    𝒟[gapDhWithSignExp P isValidDhTriple pow8 A2] = 𝒟[gapDhWithSignExp P isValidDhTriple pow8 A1] := by
  let : MeasurableSpace Bytes := ⊤
  unfold gapDhWithSignExp
  rw [evalDist_bind_of_discrete, evalDist_bind_of_discrete]
  congr 1
  funext u
  rw [evalDist_bind_of_discrete, evalDist_bind_of_discrete]
  congr 1
  funext v
  dsimp only
  exact evalDist_simulateQ_primBaseImpl_of_run_eq_param P S (P.x25519Base u) (P.x25519Base v) _ _ _ _
    (run2 (P.x25519Base u) (P.x25519Base v)) (run1 (P.x25519Base u) (P.x25519Base v))
    (hRun2 (P.x25519Base u) (P.x25519Base v)) (hRun1 (P.x25519Base u) (P.x25519Base v))
    (hAgree (P.x25519Base u) (P.x25519Base v))

/-! ## Query Transfer and Distributional Equivalence -/

/-- `fgKeyInd1KeyGapDh2Prog` and `fgKeyInd1KeyGapDhAdv4` induce the exact same output
    distribution in `gapDhWithSignExp`. -/
theorem fgKeyInd1KeyGapDh2Prog_evalDist_gapDhWithSignExp_eq (P : Primitives)
    (isValidDhTriple : Bytes → Bytes → Bytes → Bool) (pow8 : Bytes → Bytes)
    (S : Setup) (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b) :
    𝒟[gapDhWithSignExp P isValidDhTriple pow8
        { run := fun U V => (fgKeyInd1KeyGapDh2Prog S b.q_total).eval (fun _ => A.1.run) (U, V)
          q_ddh := gdhQueryBudget S b, q_sig := 2 * min S.N_spk_tot S.N_recv, q_prim := gdhPrimQueryBudget S b }] =
      𝒟[gapDhWithSignExp P isValidDhTriple pow8 (fgKeyInd1KeyGapDhAdv4 S b A)] := by
  have hA : IsQueryBoundP A.1.run (fun q : ℕ ⊕ KeyIndQuery S => q.isRight = true) b.q_total := by
    obtain ⟨_, _, _, h, _⟩ := A.2; convert h using 1; funext q; cases q <;> rfl
  exact evalDist_gapDhWithSignExp_of_run_eq_param P isValidDhTriple pow8 S _ _
    (fun _ _ pa2 => do
      let secb ← unifGdhSign ($ᵗ Bool)
      runFrom1Key2 S b.q_total A.1.run
        ((pa2, simStateToVal (FgKeyInd1KeySimState.empty S secb).sim), min b.q_total (min S.N_spk_tot S.N_recv)))
    (fun _ _ pa => do
      let secb ← unifGdhSign ($ᵗ Bool)
      runFrom1Key S b.q_total A.1.run
        (sim1KeyStateToVal pa (FgKeyInd1KeySimState.empty S secb)))
    (fun U V => fgKeyInd1KeyGapDh2Prog_eval_runFrom1Key2 S b.q_total A.1.run U V)
    (fun U V => (fgKeyInd1KeyGapDhProg_eval_eq S b A U V).symm.trans
      (fgKeyInd1KeyGapDhProg_eval_runFrom1Key S b.q_total A.1.run U V))
    (fun _ _ pa2 hB => _root_.bind_congr fun secb => runFrom1Key2_eq_runFrom1Key S b.q_total pa2 hB A.1.run hA secb)

end

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh2Eval
