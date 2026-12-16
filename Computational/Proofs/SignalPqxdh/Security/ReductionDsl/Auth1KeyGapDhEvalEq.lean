/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeyGapDhStepEval -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeyGapDhGrow
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthGapDhStepSmall
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthGapDhStepRecv
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthGapDhFinish
import Computational.Proofs.SpecLemmas.SignalPqxdh.Game
import VCVio.EvalDist.Monad.Basic
import VCVio.OracleComp.EvalDist.Measure
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhEvalEq
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyGapDhIdComb -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHop
import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopA
import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopB2
import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopB3
import Computational.Proofs.SignalPqxdh.Security.FgGapDhCouplingA
import Computational.Proofs.SignalPqxdh.Security.FgGapDhE
import Computational.Proofs.SignalPqxdh.Security.FgGapDhIk
import Computational.Proofs.SignalPqxdh.Security.FgGapDhIkInv
import Computational.Proofs.SignalPqxdh.Security.FgGapDhOpk
import Computational.Proofs.SignalPqxdh.Security.FgGapDhOpkInv
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndGapDhEvalEq
import Computational.Proofs.SignalPqxdh.Security.RoKemHop
import Computational.Proofs.SignalPqxdh.Security.RoKemHopB
import Computational.Proofs.SignalPqxdh.Security.SigHop
import VCVio.OracleComp.Constructions.SampleableType.Measure
import VCVio.ProgramLogic.Unary.HoareTriple

/-!
# Evaluation Equivalence for the One-Key `Auth` Gap-DH Program

**Checked by Lean.** Proves that evaluating `fgAuth1KeyGapDhProg S b.q_total` against a bounded
`Auth` adversary induces the same output distribution as `fgAuth1KeyGapDhAdv4 S b A`
(`fgAuth1KeyGapDhProg_eval_eq`).
-/

public section

set_option autoImplicit false

namespace SignalPqxdh.Security.ReductionDsl.AuthHs

open _root_.ReductionDsl hiding
  B PTag U32 bundleOfV bundleT bundleV dhSecretsT drKeyOfV drKeyT drKeyV hdrOfV hdrT hdrV
  keyIndCodec keyIndQT keyIndQenc keyIndRT keyIndRdec keyIndRenc pqPrimIface pqSigAndDdhIface
  sampleIndex sidT sidV
open SignalPqxdh SignalPqxdh.LegacyCosted SignalPqxdh.Security SignalPqxdh.Security.ReductionDsl
open SignalPqxdh.Security.FgGapDh1Key Proofs.SignalPqxdh.Security
open SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh
open OracleSpec OracleComp
open scoped ENNReal

theorem a1g2HandleDsl_eval (S : Setup) (K : Nat) {k : Nat} (st : FgAuth1KeySimState S)
    (U V : Bytes) (useDh1 : Bool) (t sIdx : Nat) (hI : AgInv2 K (k + 1) st) (qv : AuthQuery S) :
    (a1g2HandleDsl S K).eval
      (.cons (a1g2StToVal S K (pa2Val S U V useDh1 t sIdx) st) (.cons (authQueryToVal qv) .nil)) =
      (fun r => (authRespToVal r.1, a1g2StToVal S K (pa2Val S U V useDh1 t sIdx) r.2)) <$>
        fgAuth1KeyStepHalt useDh1 t sIdx S K U V qv st :=
  a1gStep2C_eval S K _ st U V useDh1 t sIdx _ _ qv rfl rfl hI

private theorem fgFinish2Dsl_eval (S : Setup) (K : Nat) (st : FgAuthSimState S) (U V : Bytes)
    (useDh1 : Bool) (t sIdx : Nat) (hB : AgBnd K st) (hresp : st.respRecs.length ≤ K) (a : Bool) :
    (fgFinish2Dsl S K).eval (.cons (pa2Val S U V useDh1 t sIdx, fgSimToVal st) (.cons a .nil)) =
      extractCdhFromAuthSimState S useDh1 K U V st := by
  simp only [fgFinish2Dsl, letV, Comp.eval_letC, Expr.eval, Env.get_vz, Env.get_vs]
  exact fgExtract2C_eval S K _ U V useDh1 t sIdx st _ _ rfl rfl hB hresp

theorem a1g2FinishDsl_eval (S : Setup) (K : Nat) (st : FgAuth1KeySimState S) (U V : Bytes)
    (useDh1 : Bool) (t sIdx : Nat) (hI : AgInv2 K 0 st) (a : Bool) :
    (a1g2FinishDsl S K).eval (.cons (a1g2StToVal S K (pa2Val S U V useDh1 t sIdx) st) (.cons a .nil)) =
      liftGdhToSign (extractCdhFromAuthSimState S useDh1 K U V st.sim) := by
  simp only [a1g2FinishDsl, letV, Comp.eval_letC, renameComp_eval, pullEnv_twoVarRen, liftGdhComp_eval, Expr.eval,
    Env.get_vz, Env.get_vs, a1g2StToVal]
  exact congrArg liftGdhToSign (fgFinish2Dsl_eval S K st.sim U V useDh1 t sIdx hI.bnd (by have := hI.2.1; omega) a)

theorem a1g2Run_eq (S : Setup) (K : Nat) (U V : Bytes) (useDh1 : Bool) (t sIdx : Nat)
    (A : OracleComp (unifSpec + authSpec S) Bool)
    (hA : IsQueryBoundP A (fun q : ℕ ⊕ AuthQuery S => q.isRight = true) K) (secb : Bool) :
    ((simulateQ (handlerImpl (C := authCodec S) (a1g2HandleDsl S K)) A).run
        (a1g2StToVal S K (pa2Val S U V useDh1 t sIdx) (FgAuth1KeySimState.empty S secb)) >>=
        fun p => (a1g2FinishDsl S K).eval (.cons p.2 (.cons p.1 .nil))) =
      (runWithGdhSignStep (fgAuth1KeyStepHalt useDh1 t sIdx S K U V) A (FgAuth1KeySimState.empty S secb) >>= fun p =>
        liftGdhToSign (extractCdhFromAuthSimState S useDh1 K U V p.2.sim)) :=
  simulateQ_handlerImpl_bind_eq_runWithGdhSignStep_bind (C := authCodec S) (σ := a1g2StTy)
    (a1g2HandleDsl S K) (fgAuth1KeyStepHalt useDh1 t sIdx S K U V) (a1g2StToVal S K (pa2Val S U V useDh1 t sIdx))
    (AgInv2 K) (AgInv2.mono K)
    (fun _ q st h => by
      dsimp only [authCodec]; rw [a1g2HandleDsl_eval S K st U V useDh1 t sIdx h q]
      simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind, agValToAuthResp_authRespToVal])
    (fgAuth1KeyStepHalt_agInv2 useDh1 t sIdx K · U V)
    _ _ (fun a st h => a1g2FinishDsl_eval S K st U V useDh1 t sIdx h a) A K hA _ (AgInv2.empty S K secb)

@[expose] def bernoulliRatioProb (A B : Nat) : ProbComp Bool :=
  if A = 0 then pure false
  else if B = 0 then pure true
  else if A ≤ B then do
    let x ← sampleIndexRange (A + B)
    let y1 ← sampleIndexRange A
    let y2 ← sampleIndexRange A
    pure (decide (x < y1 + y2 + 1))
  else do
    let x ← sampleIndexRange (A + B)
    let y1 ← sampleIndexRange B
    let y2 ← sampleIndexRange B
    pure (!decide (x < y1 + y2 + 1))

@[expose] def sampleSpkPair2Prob (S : Setup) : ProbComp (Option (Nat × Nat)) :=
  if S.N_spk_tot = 0 then pure none
  else do
    let uS ← sampleIndexRange S.N_id
    let jS ← sampleIndexRange S.N_recv
    pure (some (uS, jS))

@[expose] def sampleRole2Prob (S : Setup) : ProbComp a1gRole2Ty.denote :=
  if S.N_id = 0 then
    pure (.inr (.inl (0, 0)))
  else do
    let uT ← sampleIndexRange S.N_id
    let w ← sampleIndexRange (1 + S.N_send_opk + S.N_send_no_opk)
    if (w == 0) = true then
      pure (.inl uT)
    else if S.N_send_opk_tot = 0 then
      if S.N_send_no_opk_tot = 0 then
        pure (.inr (.inl (0, 0)))
      else do
        let iT ← sampleIndexRange S.N_send_no_opk
        pure (.inr (.inr (uT, iT)))
    else if S.N_send_no_opk_tot = 0 then do
      let iT ← sampleIndexRange S.N_send_opk
      pure (.inr (.inl (uT, iT)))
    else do
      let useOpk ← bernoulliRatioProb S.N_send_opk S.N_send_no_opk
      if useOpk = true then do
        let iT ← sampleIndexRange S.N_send_opk
        pure (.inr (.inl (uT, iT)))
      else do
        let iT ← sampleIndexRange S.N_send_no_opk
        pure (.inr (.inr (uT, iT)))

private theorem fgSampleIndexRange_eq (N : ℕ) : FgGapDh.sampleIndexRange N = sampleIndexRange N := rfl

private theorem bernoulliRatioC_eval (A B : Nat) {Δ : List (Ty pqSig)} (env : Env Δ) :
    (bernoulliRatioC A B).eval env = unifGdh (bernoulliRatioProb A B) := by
  unfold bernoulliRatioC bernoulliRatioProb
  split_ifs <;>
    simp only [bindV, v, eval_sampleIndexC, fgSampleIndexRange_eq, Comp.eval, Expr.eval, Ext.step_wk, Ext.refl_wk,
      Env.get_vs, Env.get_vz,
      unifGdh, FgGapDh.embedUnif, _root_.SignalPqxdh.Security.embedUnif, liftComp_bind, liftComp_pure, agEmbedPrim_eq,
        embedPrim_bind, embedPrim_pure]
  · exact bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => by simp
  · exact bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => by simp

private theorem sampleSpkPair2C_eval (S : Setup) {Δ : List (Ty pqSig)} (env : Env Δ) :
    (sampleSpkPair2C S).eval env = unifGdh (sampleSpkPair2Prob S) := by
  unfold sampleSpkPair2C sampleSpkPair2Prob
  split_ifs <;>
    simp [bindV, v, eval_sampleIndexC, fgSampleIndexRange_eq, Comp.eval, Expr.eval, Ext.step_wk, Ext.refl_wk,
      Env.get_vs, Env.get_vz,
      unifGdh, FgGapDh.embedUnif, _root_.SignalPqxdh.Security.embedUnif, embedPrim_bind, embedPrim_pure]

private theorem sampleRole2C_eval (S : Setup) {Δ : List (Ty pqSig)} (env : Env Δ) :
    (sampleRole2C S).eval env = unifGdh (sampleRole2Prob S) := by
  unfold sampleRole2C sampleRole2Prob
  by_cases hId : S.N_id = 0
  · simp [hId, Comp.eval, Expr.eval, unifGdh, FgGapDh.embedUnif]
  · simp only [hId, ↓reduceIte, bindV, v, eval_natEq, eval_sampleIndexC, fgSampleIndexRange_eq, Comp.eval, Expr.eval,
      Ext.step_wk, Ext.refl_wk, Env.get_vs, Env.get_vz, unifGdh, FgGapDh.embedUnif,
        _root_.SignalPqxdh.Security.embedUnif, liftComp_bind, agEmbedPrim_eq, embedPrim_bind]
    refine bind_congr fun uT => bind_congr fun w => ?_
    by_cases hw : (w == 0) = true
    · simp [hw, embedPrim_pure]
    · simp only [hw, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> simp only [bernoulliRatioC_eval, eval_sampleIndexC, fgSampleIndexRange_eq, Comp.eval, Expr.eval,
        Env.get_vs, Env.get_vz,
        unifGdh, FgGapDh.embedUnif, _root_.SignalPqxdh.Security.embedUnif, liftComp_bind, liftComp_pure,
          agEmbedPrim_eq, embedPrim_bind, embedPrim_pure]
      exact bind_congr fun b => by
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, liftComp_bind, liftComp_pure, embedPrim_bind,
          embedPrim_pure]

private theorem fgInit2Dsl_eval (S : Setup) (U V : Bytes) :
    (fgInit2Dsl S).eval (.cons (U, V) .nil) =
      (unifGdh (sampleRole2Prob S) >>= fun role => unifGdh (sampleSpkPair2Prob S) >>= fun spk =>
        unifGdh ($ᵗ Bool) >>= fun secb => pure
    ((), ((U, (V, (role, spk))), fgSimToVal (FgAuthSimState.empty S secb)))) := by
  simp only [fgInit2Dsl, bindV, v, emptySimE, emptyAuthStE, fsMk, stMk, sampleRole2C_eval, sampleSpkPair2C_eval,
    eval_sampleBoolC,
    Comp.eval, Expr.eval, Ext.step_wk, Ext.refl_wk, Env.get_vs, Env.get_vz]; rfl

theorem a1g2InitDsl_eval (S : Setup) (K : Nat) (U V : Bytes) :
    (a1g2InitDsl S K).eval (.cons (U, V) .nil) =
      (unifGdhSign (sampleRole2Prob S) >>= fun role => unifGdhSign (sampleSpkPair2Prob S) >>= fun spk =>
        unifGdhSign ($ᵗ Bool) >>= fun secb => pure
    ((), a1g2StToVal S K (U, (V, (role, spk))) (FgAuth1KeySimState.empty S secb))) := by
  unfold a1g2InitDsl
  rw [bindV, Comp.eval, liftGdhComp_eval, fgInit2Dsl_eval]
  simp only [v, Comp.eval, Expr.eval, Ext.refl_wk, Env.get_vz, unifGdhSign, liftGdhToSign_bind, liftGdhToSign_pure,
    bind_assoc, pure_bind, a1g2StToVal, a1gClampedSigB, FgAuth1KeySimState.empty, Nat.sub_self, Nat.sub_zero]

private theorem a1g_div_mod_mul_add {u i N : ℕ} (hi : i < N) : (u * N + i) / N = u ∧ (u * N + i) % N = i :=
  ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi, Nat.zero_add],
   by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]⟩

private theorem a1g_mkOpk {S : Setup} {uT iT : ℕ} (hu : uT < S.N_id) (hi : iT < S.N_send_opk) :
    ∃ t, (Sum.inr (Sum.inl (uT, iT)) : a1gRole2Ty.denote) = pa2RoleVal S false t := by
  have hlt : uT * S.N_send_opk + iT < S.N_send_opk_tot := by
    change _ < S.N_id * S.N_send_opk
    nlinarith
  obtain ⟨hd, hm⟩ := a1g_div_mod_mul_add (u := uT) hi
  exact ⟨uT * S.N_send_opk + iT, by simp [pa2RoleVal, hlt, hd, hm]⟩

private theorem a1g_mkNoOpk {S : Setup} {uT iT : ℕ} (hu : uT < S.N_id) (hi : iT < S.N_send_no_opk) :
    ∃ t, (Sum.inr (Sum.inr (uT, iT)) : a1gRole2Ty.denote) = pa2RoleVal S false t := by
  have hr : uT * S.N_send_no_opk + iT < S.N_send_no_opk_tot := by
    change _ < S.N_id * S.N_send_no_opk
    nlinarith
  have hlt2 : S.N_send_opk_tot + (uT * S.N_send_no_opk + iT) < S.N_send_tot := by
    unfold Setup.N_send_tot
    omega
  obtain ⟨hd, hm⟩ := a1g_div_mod_mul_add (u := uT) hi
  exact ⟨S.N_send_opk_tot + (uT * S.N_send_no_opk + iT), by
    simp [pa2RoleVal, show ¬ (S.N_send_opk_tot + (uT * S.N_send_no_opk + iT) < S.N_send_opk_tot) by omega, hlt2, hd,
      hm]⟩

theorem sampleSpkPair2Prob_mem_support (S : Setup) {spk : Option (Nat × Nat)}
    (h : spk ∈ support (sampleSpkPair2Prob S)) : ∃ sIdx, spk = paSpkOpt S sIdx := by
  unfold sampleSpkPair2Prob at h
  by_cases h0 : S.N_spk_tot = 0
  · simp only [h0, ↓reduceIte, support_pure, Set.mem_singleton_iff] at h
    exact ⟨0, by simp [h, paSpkOpt, h0]⟩
  · simp only [h0, ↓reduceIte, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at h
    rcases h with ⟨uS, huS, jS, hjS, rfl⟩
    have hPos : 0 < S.N_id * S.N_recv := Nat.pos_of_ne_zero h0
    have hu := KeyIndGapDh.DistHelpers.mem_support_sampleIndexRange_lt (Nat.pos_of_mul_pos_right hPos) huS
    have hj := KeyIndGapDh.DistHelpers.mem_support_sampleIndexRange_lt (Nat.pos_of_mul_pos_left hPos) hjS
    have hlt : uS * S.N_recv + jS < S.N_spk_tot := by
      change _ < S.N_id * S.N_recv
      nlinarith
    obtain ⟨hd, hm⟩ := a1g_div_mod_mul_add (u := uS) hj
    exact ⟨uS * S.N_recv + jS, by simp [paSpkOpt, hlt, hd, hm]⟩

private theorem a1g_send_branch_mem_support (S : Setup) {uT : ℕ} (hu : uT < S.N_id)
    (hPos : 0 < S.N_send_opk + S.N_send_no_opk)
    {role : a1gRole2Ty.denote}
    (hRest : role ∈ support (if S.N_send_opk_tot = 0 then
        if S.N_send_no_opk_tot = 0 then pure (.inr (.inl (0, 0))) else sampleIndexRange S.N_send_no_opk >>= fun iT =>
          pure (.inr (.inr (uT, iT)))
      else if S.N_send_no_opk_tot = 0 then sampleIndexRange S.N_send_opk >>= fun iT => pure (.inr (.inl (uT, iT)))
      else bernoulliRatioProb S.N_send_opk S.N_send_no_opk >>= fun useOpk =>
        if useOpk = true then sampleIndexRange S.N_send_opk >>= fun iT => pure (.inr (.inl (uT, iT)))
        else sampleIndexRange S.N_send_no_opk >>= fun iT => pure (.inr (.inr (uT, iT))))) :
    ∃ t, role = pa2RoleVal S false t := by
  have hId : S.N_id ≠ 0 := by omega
  by_cases hOpk0 : S.N_send_opk_tot = 0 <;> by_cases hNoOpk0 : S.N_send_no_opk_tot = 0
  · have := (Nat.mul_eq_zero.mp hOpk0).resolve_left hId
    have := (Nat.mul_eq_zero.mp hNoOpk0).resolve_left hId
    omega
  · simp only [hOpk0, hNoOpk0, ↓reduceIte, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hRest
    rcases hRest with ⟨_, hiT, rfl⟩
    exact a1g_mkNoOpk hu
      (KeyIndGapDh.DistHelpers.mem_support_sampleIndexRange_lt
      (Nat.pos_of_mul_pos_left (Nat.pos_of_ne_zero hNoOpk0)) hiT)
  · simp only [hOpk0, hNoOpk0, ↓reduceIte, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hRest
    rcases hRest with ⟨_, hiT, rfl⟩
    exact a1g_mkOpk hu
      (KeyIndGapDh.DistHelpers.mem_support_sampleIndexRange_lt
      (Nat.pos_of_mul_pos_left (Nat.pos_of_ne_zero hOpk0)) hiT)
  · simp only [hOpk0, hNoOpk0, ↓reduceIte, MonadAttach.mem_support_bind] at hRest
    rcases hRest with ⟨useOpk, _, hBr⟩
    cases useOpk <;>
      simp only [Bool.false_eq_true, ↓reduceIte, MonadAttach.mem_support_bind, support_pure,
        Set.mem_singleton_iff] at hBr
    · rcases hBr with ⟨_, hiT, rfl⟩
      exact a1g_mkNoOpk hu
        (KeyIndGapDh.DistHelpers.mem_support_sampleIndexRange_lt
        (Nat.pos_of_mul_pos_left (Nat.pos_of_ne_zero hNoOpk0)) hiT)
    · rcases hBr with ⟨_, hiT, rfl⟩
      exact a1g_mkOpk hu
        (KeyIndGapDh.DistHelpers.mem_support_sampleIndexRange_lt
        (Nat.pos_of_mul_pos_left (Nat.pos_of_ne_zero hOpk0)) hiT)

theorem sampleRole2Prob_mem_support (S : Setup) {role : a1gRole2Ty.denote}
    (h : role ∈ support (sampleRole2Prob S)) : ∃ useDh1 t, role = pa2RoleVal S useDh1 t := by
  unfold sampleRole2Prob at h
  by_cases hId : S.N_id = 0
  · simp only [hId, ↓reduceIte, support_pure, Set.mem_singleton_iff] at h
    have hO : S.N_send_opk_tot = 0 := by simp [Setup.N_send_opk_tot, hId]
    have hT : S.N_send_tot = 0 := by simp [Setup.N_send_tot, Setup.N_send_no_opk_tot, hO, hId]
    exact ⟨false, 0, by simp [h, pa2RoleVal, hO, hT, hId]⟩
  · simp only [hId, ↓reduceIte, MonadAttach.mem_support_bind] at h
    rcases h with ⟨uT, huT, w, hw, hRest⟩
    have hu := KeyIndGapDh.DistHelpers.mem_support_sampleIndexRange_lt (Nat.pos_of_ne_zero hId) huT
    by_cases hw0 : (w == 0) = true
    · simp only [hw0, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hRest
      exact ⟨true, uT, by simp [hRest, pa2RoleVal]⟩
    · simp only [hw0, Bool.false_eq_true, ↓reduceIte] at hRest
      have hwNe : w ≠ 0 := beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr hw0)
      have hwLt := KeyIndGapDh.DistHelpers.mem_support_sampleIndexRange_lt (by
        omega : 0 < 1 + S.N_send_opk + S.N_send_no_opk) hw
      obtain ⟨t, ht⟩ := a1g_send_branch_mem_support S hu (by omega) hRest
      exact ⟨false, t, ht⟩

private theorem simulateQ_unifGdhSign {α : Type} (primImpl0 : QueryImpl primSpec ProbComp)
    (chalImpl : QueryImpl sigAndDdhSpec ProbComp) (mx : ProbComp α) :
    simulateQ ((QueryImpl.ofLift unifSpec ProbComp + primImpl0) + chalImpl) (unifGdhSign mx) = mx := by
  unfold unifGdhSign unifGdh FgGapDh.embedUnif
  rw [agEmbedPrim_eq]
  unfold _root_.SignalPqxdh.Security.embedPrim
  induction mx using OracleComp.inductionOn with
  | pure _ => simp [liftGdhToSign_pure]
  | query_bind _ _ ih =>
    simp
    exact bind_congr ih

scoped instance instMeasurableSpaceListUInt8 : MeasurableSpace (List UInt8) := ⊤
scoped instance instMeasurableSpaceBytes : MeasurableSpace Bytes := ⊤
scoped instance instMeasurableSpaceB32Denote : MeasurableSpace (B 32).denote := ⊤
scoped instance instDiscreteMeasurableSpaceListUInt8 : DiscreteMeasurableSpace (List UInt8) := ⟨fun _ => trivial⟩
scoped instance instDiscreteMeasurableSpaceBytes : DiscreteMeasurableSpace Bytes := ⟨fun _ => trivial⟩
scoped instance instDiscreteMeasurableSpaceB32Denote : DiscreteMeasurableSpace (B 32).denote := ⟨fun _ => trivial⟩

section DistHelpers

private theorem a1g_evalDist_sampleIndexRange_bind {n : ℕ} (hn : 0 < n) {α : Type} [MeasurableSpace α]
    [DiscreteMeasurableSpace α]
    (g : ℕ → ProbComp α) (z : α) :
    𝒟[sampleIndexRange n >>= g] {z} = ∑ k ∈ Finset.range n, 𝒟[g k] {z} * (n : ℝ≥0∞)⁻¹ :=
  KeyIndGapDh.DistHelpers.evalDist_sampleIndexRange_bind hn g z

private theorem evalDist_sampleSpkPair2Prob_bind (S : Setup) (g : Option (Nat × Nat) → ProbComp Bytes) (z : Bytes) :
    𝒟[sampleSpkPair2Prob S >>= g] {z} = 𝒟[sampleIndexRange S.N_spk_tot >>= fun sIdx => g (paSpkOpt S sIdx)] {z} := by
  unfold sampleSpkPair2Prob
  by_cases h0 : S.N_spk_tot = 0
  · simp [h0, sampleIndexRange, paSpkOpt]
  · simp only [h0, ↓reduceIte, bind_assoc, pure_bind]
    have hPos : 0 < S.N_id * S.N_recv := Nat.pos_of_ne_zero h0
    have hM := Nat.pos_of_mul_pos_right hPos
    have hN := Nat.pos_of_mul_pos_left hPos
    change _ = 𝒟[sampleIndexRange (S.N_id * S.N_recv) >>= fun sIdx => g (paSpkOpt S sIdx)] {z}
    rw [a1g_evalDist_sampleIndexRange_bind hPos, a1g_evalDist_sampleIndexRange_bind hM]
    conv_rhs =>
      rw [Finset.sum_congr rfl (g :=
        fun sIdx => 𝒟[g (some (sIdx / S.N_recv, sIdx % S.N_recv))] {z} * ((S.N_id * S.N_recv : ℕ) : ℝ≥0∞)⁻¹)
            fun sIdx hs => by
              have : sIdx < S.N_spk_tot := Finset.mem_range.mp hs
              simp [paSpkOpt, this],
          KeyIndGapDh.DistHelpers.sum_range_mul_div_mod_ennreal S.N_id S.N_recv (fun u j =>
            𝒟[g (some (u, j))] {z} * ((S.N_id * S.N_recv : ℕ) : ℝ≥0∞)⁻¹)]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [a1g_evalDist_sampleIndexRange_bind hN, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by
      rw [Nat.cast_mul,
        ENNReal.mul_inv (.inl (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM))) (.inl (ENNReal.natCast_ne_top S.N_id)),
        mul_assoc, mul_comm (S.N_id : ℝ≥0∞)⁻¹]

private def role2OfFlat (S : Setup) (flatIdx : Nat) : a1gRole2Ty.denote :=
  pa2RoleVal S (decide (flatIdx < S.N_id)) (if flatIdx < S.N_id then flatIdx else flatIdx - S.N_id)

private theorem a1g_sum_send_blocks (S : Setup) (g : a1gRole2Ty.denote → ProbComp Bytes) (z : Bytes) (c : ℝ≥0∞) :
    (∑ t ∈ Finset.range (S.N_id * S.N_send_opk), 𝒟[g (pa2RoleVal S false t)] {z} * c) +
      (∑ r ∈ Finset.range (S.N_id * S.N_send_no_opk), 𝒟[g (pa2RoleVal S false (S.N_id * S.N_send_opk + r))] {z} * c) =
      ∑ uT ∈ Finset.range S.N_id,
        ((∑ i ∈ Finset.range S.N_send_opk, 𝒟[g (.inr (.inl (uT, i)))] {z}) + (∑ i ∈ Finset.range S.N_send_no_opk,
    𝒟[g (.inr (.inr (uT, i)))] {z})) * c := by
  have h1 : (∑ t ∈ Finset.range (S.N_id * S.N_send_opk), 𝒟[g (pa2RoleVal S false t)] {z} * c) =
      ∑ uT ∈ Finset.range S.N_id, (∑ i ∈ Finset.range S.N_send_opk, 𝒟[g (.inr (.inl (uT, i)))] {z}) * c := by
    rw [Finset.sum_congr rfl (g := fun t => 𝒟[g (.inr (.inl (t / S.N_send_opk, t % S.N_send_opk)))] {z} * c)
        fun t ht => by
          have hlt : t < S.N_send_opk_tot := Finset.mem_range.mp ht
          simp [pa2RoleVal, hlt],
      KeyIndGapDh.DistHelpers.sum_range_mul_div_mod_ennreal S.N_id S.N_send_opk (fun uT i =>
        𝒟[g (.inr (.inl (uT, i)))] {z} * c)]
    exact Finset.sum_congr rfl fun _ _ => (Finset.sum_mul ..).symm
  have h2 : (∑ r ∈ Finset.range (S.N_id * S.N_send_no_opk),
    𝒟[g (pa2RoleVal S false (S.N_id * S.N_send_opk + r))] {z} * c) =
      ∑ uT ∈ Finset.range S.N_id, (∑ i ∈ Finset.range S.N_send_no_opk, 𝒟[g (.inr (.inr (uT, i)))] {z}) * c := by
    rw [Finset.sum_congr rfl (g := fun r => 𝒟[g (.inr (.inr (r / S.N_send_no_opk, r % S.N_send_no_opk)))] {z} * c)
        fun r hr => by
          have hge : ¬ (S.N_send_opk_tot + r < S.N_send_opk_tot) := by omega
          have hlt2 : S.N_send_opk_tot + r < S.N_send_tot := Nat.add_lt_add_left (Finset.mem_range.mp hr) _
          change 𝒟[g (pa2RoleVal S false (S.N_send_opk_tot + r))] {z} * c = _
          simp [pa2RoleVal, hge, hlt2],
      KeyIndGapDh.DistHelpers.sum_range_mul_div_mod_ennreal S.N_id S.N_send_no_opk (fun uT i =>
        𝒟[g (.inr (.inr (uT, i)))] {z} * c)]
    exact Finset.sum_congr rfl fun _ _ => (Finset.sum_mul ..).symm
  rw [h1, h2, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by rw [add_mul]

private theorem a1g_send_branch_scaled (S : Setup) (hId : S.N_id ≠ 0) (uT : ℕ)
    (g : a1gRole2Ty.denote → ProbComp Bytes) (z : Bytes) :
    ((S.N_send_opk + S.N_send_no_opk : ℕ) : ℝ≥0∞) *
      𝒟[(if S.N_send_opk_tot = 0 then
          if S.N_send_no_opk_tot = 0 then pure (.inr (.inl (0, 0))) else sampleIndexRange S.N_send_no_opk >>=
            fun iT => pure (.inr (.inr (uT, iT)))
        else if S.N_send_no_opk_tot = 0 then sampleIndexRange S.N_send_opk >>= fun iT => pure (.inr (.inl (uT, iT)))
        else bernoulliRatioProb S.N_send_opk S.N_send_no_opk >>= fun useOpk =>
          if useOpk = true then sampleIndexRange S.N_send_opk >>= fun iT => pure (.inr (.inl (uT, iT)))
          else sampleIndexRange S.N_send_no_opk >>= fun iT => pure (.inr (.inr (uT, iT)))) >>= g] {z} =
      (∑ i ∈ Finset.range S.N_send_opk, 𝒟[g (.inr (.inl (uT, i)))] {z}) +
    (∑ i ∈ Finset.range S.N_send_no_opk, 𝒟[g (.inr (.inr (uT, i)))] {z}) := by
  by_cases hOpk0 : S.N_send_opk_tot = 0 <;> by_cases hNoOpk0 : S.N_send_no_opk_tot = 0
  · simp [hOpk0, hNoOpk0, (Nat.mul_eq_zero.mp hOpk0).resolve_left hId, (Nat.mul_eq_zero.mp hNoOpk0).resolve_left hId]
  · simp only [hOpk0, hNoOpk0, ↓reduceIte, (Nat.mul_eq_zero.mp hOpk0).resolve_left hId, bind_assoc, pure_bind,
      Finset.range_zero, Finset.sum_empty, zero_add]
    exact KeyIndGapDh.DistHelpers.mul_evalDist_sampleIndexRange
      (Nat.pos_of_mul_pos_left (Nat.pos_of_ne_zero hNoOpk0)) _ z
  · simp only [hOpk0, hNoOpk0, ↓reduceIte, (Nat.mul_eq_zero.mp hNoOpk0).resolve_left hId, bind_assoc, pure_bind,
      Finset.range_zero, Finset.sum_empty, add_zero]
    exact KeyIndGapDh.DistHelpers.mul_evalDist_sampleIndexRange
      (Nat.pos_of_mul_pos_left (Nat.pos_of_ne_zero hOpk0)) _ z
  · have hAPos := Nat.pos_of_mul_pos_left (Nat.pos_of_ne_zero hOpk0)
    have hBPos := Nat.pos_of_mul_pos_left (Nat.pos_of_ne_zero hNoOpk0)
    simp only [hOpk0, hNoOpk0, ↓reduceIte]
    have hBind : ((bernoulliRatioProb S.N_send_opk S.N_send_no_opk >>= fun useOpk =>
        if useOpk = true then sampleIndexRange S.N_send_opk >>= fun iT =>
          pure (.inr (.inl (uT, iT))) else sampleIndexRange S.N_send_no_opk >>= fun iT =>
          pure (.inr (.inr (uT, iT)))) >>= g) =
        (KeyIndGapDh.DistHelpers.bernoulliRatioProb S.N_send_opk S.N_send_no_opk >>= fun useOpk =>
          if useOpk = true then FgGapDh.sampleIndexRange S.N_send_opk >>= fun iT =>
            g (.inr (.inl (uT, iT))) else FgGapDh.sampleIndexRange S.N_send_no_opk >>= fun iT =>
            g (.inr (.inr (uT, iT)))) := by
      rw [bind_assoc]
      exact bind_congr fun b => by
        cases b <;> (simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]; rfl)
    rw [hBind, KeyIndGapDh.DistHelpers.evalDist_bernoulliRatioProb_scaled hAPos hBPos,
      KeyIndGapDh.DistHelpers.mul_evalDist_sampleIndexRange hAPos,
        KeyIndGapDh.DistHelpers.mul_evalDist_sampleIndexRange hBPos]

private theorem evalDist_sampleRole2Prob_bind (S : Setup) (g : a1gRole2Ty.denote → ProbComp Bytes) (z : Bytes) :
    𝒟[sampleRole2Prob S >>= g] {z} = 𝒟[sampleIndexRange (S.N_id + S.N_send_tot) >>= fun idx => g (role2OfFlat S idx)]
    {z} := by
  unfold sampleRole2Prob
  by_cases hId : S.N_id = 0
  · have hO : S.N_send_opk_tot = 0 := by simp [Setup.N_send_opk_tot, hId]
    have hS : S.N_send_tot = 0 := by simp [Setup.N_send_tot, Setup.N_send_no_opk_tot, hO, hId]
    simp [hId, hO, hS, sampleIndexRange, role2OfFlat, pa2RoleVal]
  · simp only [hId, ↓reduceIte, bind_assoc]
    have hPosId : 0 < S.N_id := Nat.pos_of_ne_zero hId
    let W := 1 + S.N_send_opk + S.N_send_no_opk
    have hTotEq : S.N_id + S.N_send_tot = S.N_id + (S.N_id * S.N_send_opk + S.N_id * S.N_send_no_opk) := rfl
    have hTotMul : S.N_id + S.N_send_tot = S.N_id * W := by
      dsimp only [W]
      rw [hTotEq]
      ring
    have hInv : ((S.N_id + S.N_send_tot : ℕ) : ℝ≥0∞)⁻¹ = (W : ℝ≥0∞)⁻¹ * (S.N_id : ℝ≥0∞)⁻¹ := by
      rw [hTotMul, Nat.cast_mul,
        ENNReal.mul_inv (.inl (Nat.cast_ne_zero.mpr hId)) (.inl (ENNReal.natCast_ne_top S.N_id)), mul_comm]
    rw [a1g_evalDist_sampleIndexRange_bind hPosId,
      a1g_evalDist_sampleIndexRange_bind (by rw [hTotMul]; exact Nat.mul_pos hPosId (by omega))]
    simp_rw [hInv, ← mul_assoc]
    (conv_rhs => rw [hTotEq])
    rw [Finset.sum_range_add, Finset.sum_range_add]
    have hB1 : (∑ idx ∈ Finset.range S.N_id, 𝒟[g (role2OfFlat S idx)] {z} * (W : ℝ≥0∞)⁻¹ * (S.N_id : ℝ≥0∞)⁻¹) =
        ∑ uT ∈ Finset.range S.N_id, 𝒟[g (.inl uT)] {z} * (W : ℝ≥0∞)⁻¹ * (S.N_id : ℝ≥0∞)⁻¹ :=
      Finset.sum_congr rfl fun uT hu => by simp [role2OfFlat, pa2RoleVal, Finset.mem_range.mp hu]
    have hB23 : (∑ t ∈ Finset.range (S.N_id * S.N_send_opk),
      𝒟[g (role2OfFlat S (S.N_id + t))] {z} * (W : ℝ≥0∞)⁻¹ * (S.N_id : ℝ≥0∞)⁻¹) +
        (∑ r ∈ Finset.range (S.N_id * S.N_send_no_opk),
          𝒟[g (role2OfFlat S (S.N_id + (S.N_id * S.N_send_opk + r)))] {z} * (W : ℝ≥0∞)⁻¹ * (S.N_id : ℝ≥0∞)⁻¹) =
        ∑ uT ∈ Finset.range S.N_id, ((∑ i ∈ Finset.range S.N_send_opk,
          𝒟[g (.inr (.inl (uT, i)))] {z}) + (∑ i ∈ Finset.range S.N_send_no_opk,
          𝒟[g (.inr (.inr (uT, i)))] {z})) * ((W : ℝ≥0∞)⁻¹ * (S.N_id : ℝ≥0∞)⁻¹) := by
      simp_rw [mul_assoc _ (W : ℝ≥0∞)⁻¹]
      exact (congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun t _ => by simp [role2OfFlat, show ¬ (S.N_id + t < S.N_id) by omega])
        (Finset.sum_congr rfl fun r _ => by
          simp [role2OfFlat,
            show ¬ (S.N_id + (S.N_id * S.N_send_opk + r) < S.N_id) by omega])).trans (a1g_sum_send_blocks S g z _)
    rw [hB1, add_assoc, hB23, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun uT _ => ?_
    rw [show 1 + (S.N_send_opk + S.N_send_no_opk) = W by dsimp only [W]; omega, a1g_evalDist_sampleIndexRange_bind (by
      omega : 0 < W)]
    (conv_lhs => arg 1; arg 1; rw [show W = (S.N_send_opk + S.N_send_no_opk) + 1 by dsimp only [W]; omega])
    rw [Finset.sum_range_succ']
    simp only [beq_self_eq_true, ↓reduceIte, pure_bind, Nat.succ_ne_zero, beq_iff_eq, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    rw [← mul_assoc (((S.N_send_opk + S.N_send_no_opk : ℕ) : ℝ≥0∞)), a1g_send_branch_scaled S hId uT g z]
    ring

end DistHelpers

/-- Evaluating `fgAuth1KeyGapDhProg` against a bounded `Auth` adversary induces the same output
    distribution as `fgAuth1KeyGapDhAdv4` under any primitive and challenger implementations. -/
theorem fgAuth1KeyGapDhProg_eval_eq (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (U V : Bytes)
    (primImpl0 : QueryImpl primSpec ProbComp) (chalImpl : QueryImpl sigAndDdhSpec ProbComp) :
    𝒟[simulateQ ((QueryImpl.ofLift unifSpec ProbComp + primImpl0) + chalImpl)
        ((fgAuth1KeyGapDhProg S b.q_total).eval (fun _ => A.1.run) (U, V))] =
      𝒟[simulateQ ((QueryImpl.ofLift unifSpec ProbComp + primImpl0) + chalImpl)
        ((fgAuth1KeyGapDhAdv4 S b A).run U V)] := by
  let impl := (QueryImpl.ofLift unifSpec ProbComp + primImpl0) + chalImpl
  have hA : IsQueryBoundP A.1.run (fun q : ℕ ⊕ AuthQuery S => q.isRight = true) b.q_total := by
    convert SignalPqxdh.QueryBounded.auth_total A.2 using 1
    funext q
    cases q <;> rfl
  let runAt (role : a1gRole2Ty.denote) (spk : Option (Nat × Nat)) : ProbComp Bytes :=
    ($ᵗ Bool) >>= fun secb => simulateQ impl
      (((simulateQ (handlerImpl (C := authCodec S) (a1g2HandleDsl S b.q_total)) A.1.run).run
          (a1g2StToVal S b.q_total (U, (V, (role, spk))) (FgAuth1KeySimState.empty S secb))) >>=
        fun p => (a1g2FinishDsl S b.q_total).eval (.cons p.2 (.cons p.1 .nil)))
  have hDsl : simulateQ impl ((fgAuth1KeyGapDhProg S b.q_total).eval (fun _ => A.1.run) (U, V)) =
      (sampleRole2Prob S >>= fun role => sampleSpkPair2Prob S >>= fun spk => runAt role spk) := by
    unfold CostedReduction.eval CostedReduction.impl
    dsimp only [fgAuth1KeyGapDhProg]
    rw [a1g2InitDsl_eval]
    simp only [bind_assoc, pure_bind]
    rw [simulateQ_bind, simulateQ_unifGdhSign]
    refine bind_congr fun _ => ?_
    rw [simulateQ_bind, simulateQ_unifGdhSign]
    refine bind_congr fun _ => ?_
    rw [simulateQ_bind, simulateQ_unifGdhSign]
    rfl
  have hSh : simulateQ impl ((fgAuth1KeyGapDhAdv4 S b A).run U V) =
      (sampleIndexRange (S.N_id + S.N_send_tot) >>= fun flatIdx => sampleIndexRange S.N_spk_tot >>= fun bIdx =>
        runAt (role2OfFlat S flatIdx) (paSpkOpt S bIdx)) := by
    dsimp only [fgAuth1KeyGapDhAdv4]
    rw [simulateQ_bind, simulateQ_unifGdhSign]
    simp only [sampleIndexRange2, bind_assoc, pure_bind]
    refine bind_congr fun flatIdx => bind_congr fun bIdx => ?_
    by_cases h : flatIdx < S.N_id <;>
      (simp only [h, decide_true, decide_false, ↓reduceIte, role2OfFlat, fgAuth1KeyGapDhRunAt]; rw [simulateQ_bind,
        simulateQ_unifGdhSign]
       exact bind_congr fun secb =>
         congrArg (simulateQ impl) (a1g2Run_eq S b.q_total U V _ _ bIdx A.1.run hA secb).symm)
  rw [hDsl, hSh]
  refine MeasureTheory.Measure.ext_of_singleton fun w => ?_
  rw [evalDist_sampleRole2Prob_bind S (fun role => sampleSpkPair2Prob S >>= fun spk => runAt role spk) w]
  by_cases hTot0 : S.N_id + S.N_send_tot = 0
  · simp only [hTot0, sampleIndexRange, lt_self_iff_false, ↓reduceDIte, pure_bind]
    exact evalDist_sampleSpkPair2Prob_bind S (fun spk => runAt (role2OfFlat S 0) spk) w
  · have hPos := Nat.pos_of_ne_zero hTot0
    rw [a1g_evalDist_sampleIndexRange_bind hPos, a1g_evalDist_sampleIndexRange_bind hPos]
    exact Finset.sum_congr rfl fun flatIdx _ =>
      congrArg (· * _) (evalDist_sampleSpkPair2Prob_bind S (fun spk => runAt (role2OfFlat S flatIdx) spk) w)

/-! ## Case-C (`DH3`-only) send-mixture program `fgAuth1KeyGapDhSendProg` -/

@[expose] def sampleRoleSend2Prob (S : Setup) : ProbComp a1gRole2Ty.denote :=
  if S.N_id = 0 then
    pure (.inr (.inl (0, 0)))
  else if S.N_send_opk_tot = 0 then
    if S.N_send_no_opk_tot = 0 then
      pure (.inr (.inl (0, 0)))
    else do
      let uT ← sampleIndexRange S.N_id
      let iT ← sampleIndexRange S.N_send_no_opk
      pure (.inr (.inr (uT, iT)))
  else if S.N_send_no_opk_tot = 0 then do
    let uT ← sampleIndexRange S.N_id
    let iT ← sampleIndexRange S.N_send_opk
    pure (.inr (.inl (uT, iT)))
  else do
    let uT ← sampleIndexRange S.N_id
    let useOpk ← bernoulliRatioProb S.N_send_opk S.N_send_no_opk
    if useOpk = true then do
      let iT ← sampleIndexRange S.N_send_opk
      pure (.inr (.inl (uT, iT)))
    else do
      let iT ← sampleIndexRange S.N_send_no_opk
      pure (.inr (.inr (uT, iT)))

private theorem sampleRoleSend2C_eval (S : Setup) {Δ : List (Ty pqSig)} (env : Env Δ) :
    (sampleRoleSend2C S).eval env = unifGdh (sampleRoleSend2Prob S) := by
  unfold sampleRoleSend2C sampleRoleSend2Prob
  split_ifs <;>
    simp only [bindV, v, eval_sampleIndexC, fgSampleIndexRange_eq, Comp.eval, Expr.eval, Ext.step_wk, Ext.refl_wk,
      Env.get_vs, Env.get_vz,
      unifGdh, FgGapDh.embedUnif, _root_.SignalPqxdh.Security.embedUnif, liftComp_bind, liftComp_pure, agEmbedPrim_eq,
        embedPrim_bind, embedPrim_pure]
  refine bind_congr fun _ => ?_
  simp only [bernoulliRatioC_eval, unifGdh, FgGapDh.embedUnif, agEmbedPrim_eq]
  exact bind_congr fun b => by
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, liftComp_bind, liftComp_pure, embedPrim_bind,
      embedPrim_pure]

private theorem fgInitSend2Dsl_eval (S : Setup) (U V : Bytes) :
    (fgInitSend2Dsl S).eval (.cons (U, V) .nil) =
      (unifGdh (sampleRoleSend2Prob S) >>= fun role => unifGdh (sampleSpkPair2Prob S) >>= fun spk =>
        unifGdh ($ᵗ Bool) >>= fun secb => pure
    ((), ((U, (V, (role, spk))), fgSimToVal (FgAuthSimState.empty S secb)))) := by
  simp only [fgInitSend2Dsl, bindV, v, emptySimE, emptyAuthStE, fsMk, stMk, sampleRoleSend2C_eval,
    sampleSpkPair2C_eval,
    eval_sampleBoolC, Comp.eval, Expr.eval, Ext.step_wk, Ext.refl_wk, Env.get_vs, Env.get_vz]; rfl

theorem a1g2SendInitDsl_eval (S : Setup) (K : Nat) (U V : Bytes) :
    (a1g2SendInitDsl S K).eval (.cons (U, V) .nil) =
      (unifGdhSign (sampleRoleSend2Prob S) >>= fun role => unifGdhSign (sampleSpkPair2Prob S) >>= fun spk =>
        unifGdhSign ($ᵗ Bool) >>= fun secb => pure
    ((), a1g2StToVal S K (U, (V, (role, spk))) (FgAuth1KeySimState.empty S secb))) := by
  unfold a1g2SendInitDsl
  rw [bindV, Comp.eval, liftGdhComp_eval, fgInitSend2Dsl_eval]
  simp only [v, Comp.eval, Expr.eval, Ext.refl_wk, Env.get_vz, unifGdhSign, liftGdhToSign_bind, liftGdhToSign_pure,
    bind_assoc, pure_bind, a1g2StToVal, a1gClampedSigB, FgAuth1KeySimState.empty, Nat.sub_self, Nat.sub_zero]

private theorem fgGenSpk2C_eval_pa_congr {Γ₁ Γ₂ Γ₃ Δ₁ Γ₁' Γ₂' Γ₃' Δ₂ : List (Ty pqSig)}
    [h₁ : Ext Γ₁ Δ₁] [h₂ : Ext Γ₂ Δ₁] [h₃ : Ext Γ₃ Δ₁] [h₁' : Ext Γ₁' Δ₂] [h₂' : Ext Γ₂' Δ₂] [h₃' : Ext Γ₃' Δ₂]
    (K : Nat) (pa₁ : Var Γ₁ a1gParams2Ty) (sim₁ : Var Γ₂ fgSimTy) (x₁ : Var Γ₃ (.prod .nat .nat))
    (pa₂ : Var Γ₁' a1gParams2Ty) (sim₂ : Var Γ₂' fgSimTy) (x₂ : Var Γ₃' (.prod .nat .nat)) (env₁ : Env Δ₁)
      (env₂ : Env Δ₂)
    (hV : (env₁.get (h₁.wk pa₁)).2.1 = (env₂.get (h₁'.wk pa₂)).2.1) (hTS : (env₁.get (h₁.wk pa₁)).2.2.2 =
      (env₂.get (h₁'.wk pa₂)).2.2.2)
    (hsim : env₁.get (h₂.wk sim₁) = env₂.get (h₂'.wk sim₂)) (hx : env₁.get (h₃.wk x₁) = env₂.get (h₃'.wk x₂)) :
    (fgGenSpk2C K pa₁ sim₁ x₁).eval env₁ = (fgGenSpk2C K pa₂ sim₂ x₂).eval env₂ := by
  simp only [fgGenSpk2C, pa2V, pa2TS, fsBase, stSpks, stPrin, peSecIKAsign, peIkAPk, sbMk, buMk, stUpd, fsUpd, aNone,
    aBundle,
    nat2Eq, natEq, letV, Comp.letC, Comp.iteC, bindV, caseOptV, eAny, eFind, eCaseOpt, v, Comp.eval, encEC_eval,
      encKEM_eval,
    Expr.eval, Ext.step_wk, Ext.refl_wk, Env.get_vz, Env.get_vs, eval_sampleBytes32C, eval_sampleRandom64C,
      eval_queryPrimC,
    Expr.eval_litBytes, Expr.eval_u32OfNat, hV, hTS, hsim, hx]; rfl

local macro "a1g_sz_arm" h:Lean.Parser.Tactic.rwRule : tactic =>
  `(tactic| (
    simp only [a1gPre2C, fgStep2C, caseSumV, bindV, v, authQueryToVal, authQenc, Comp.eval, Expr.eval,
      Ext.step_wk, Ext.refl_wk, Env.get_vz, Env.get_vs, liftGdhComp_eval, pure_bind]
    rw [$h]
    simp only [map_eq_bind_pure_comp, liftAuthSimStep1Key, liftGdhToSign_bind, liftGdhToSign_pure, bind_assoc,
      pure_bind, Function.comp_def, a1gClampedSigB, fgAuthStep]))

private theorem a1g2HandleDsl_eval_sendZero (S : Setup) (K : Nat) (hSend0 : S.N_send_tot = 0)
    {k : Nat} (st : FgAuth1KeySimState S) (U V : Bytes) (sIdx : Nat) (hI : AgInv2 K (k + 1) st) (qv : AuthQuery S) :
    (a1g2HandleDsl S K).eval (.cons (a1g2StToVal S K (U,
      (V, (.inr (.inl (0, 0)), paSpkOpt S sIdx))) st) (.cons (authQueryToVal qv) .nil)) =
      (fun r => (authRespToVal r.1, a1g2StToVal S K (U, (V, (.inr (.inl (0, 0)), paSpkOpt S sIdx))) r.2)) <$>
        fgAuth1KeyStepHalt false 0 sIdx S K U V qv st := by
  have hOpk0 : S.N_send_opk_tot = 0 := by
    unfold Setup.N_send_tot at hSend0
    omega
  have hNoOpk0 : S.N_send_no_opk_tot = 0 := by
    unfold Setup.N_send_tot at hSend0
    omega
  set pa₀ : a1gParams2Ty.denote := (U, (V, (.inr (.inl (0, 0)), paSpkOpt S sIdx)))
  simp only [a1g2HandleDsl, a1gStep2C, letV, Comp.letC, Comp.iteC, bindV, caseSumV, eCaseSum, pa2Role, v, Comp.eval,
    Expr.eval,
    Ext.step_wk, Ext.refl_wk, Env.get_vz, Env.get_vs, a1g2StToVal, pa₀, pure_bind, Bool.false_eq_true, ↓reduceIte,
      fgAuth1KeyStepHalt, fgAuth1KeyStep, Bool.false_and]
  cases qv with
  | sendOPK u i _ _ _ =>
    have := Nat.mul_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt) (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)
    change S.N_id * S.N_send_opk = 0 at hOpk0
    omega
  | sendNoOPK u i _ _ _ =>
    have := Nat.mul_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt) (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)
    change S.N_id * S.N_send_no_opk = 0 at hNoOpk0
    omega
  | initPrin u =>
    simp only [a1gPre2C, a1gInitPrin2C, caseSumV, bindV, letV, Comp.letC, Comp.iteC, eCaseSum, eAny, pa2Role, pa2U,
      fsBase, stPrin, aNone, aInitPrin,
      peMk, stUpd, fsUpd, v, authQueryToVal, authQenc, Comp.eval, eval_natEq, Expr.eval, Ext.step_wk, Ext.refl_wk,
        Env.get_vz, Env.get_vs,
      eval_sampleBytes32C, eval_queryPrimC, Expr.eval_litBytes, Bool.false_eq_true, ↓reduceIte, liftGdhComp_eval,
        bind_assoc, pure_bind, fgSimToVal, authStateToVal]
    rw [List.take_of_length_le (by simp [List.length_map]; exact hI.bnd.base.principals_le)]
    simp only [fgAuthInitPrin1KeyGdh, List.any_map, Function.comp_def, Prod.map_fst, id_eq]
    cases st.sim.base.principals.any (fun x => x.1 == (u : Nat)) <;>
      (simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, liftGdhToSign_bind, liftGdhToSign_pure, map_bind,
        map_pure, bind_assoc, pure_bind]; rfl)
  | genSPK u j =>
    have hStep0 := fgStep2C_eval S K
      (.cons (fgSimToVal st.sim) (.cons (pa2Val S U V false 0 sIdx) (.cons (authQueryToVal (.genSPK u j)) .nil)))
      U V false 0 sIdx st.sim (.vz : Var [a1gParams2Ty, authQueryTy] a1gParams2Ty) (.vz : Var [fgSimTy, a1gParams2Ty,
        authQueryTy] fgSimTy)
      (.vz : Var [authQueryTy] authQueryTy) (.genSPK u j) rfl rfl rfl hI.bnd
    simp only [fgStep2C, caseSumV, v, authQueryToVal, authQenc, Comp.eval, Expr.eval, Ext.step_wk, Ext.refl_wk,
      Env.get_vz, Env.get_vs] at hStep0
    simp only [a1gPre2C, fgStep2C, caseSumV, bindV, eCaseSum, pa2Role, v, authQueryToVal, authQenc, Comp.iteC,
      Comp.eval, Expr.eval,
      Ext.step_wk, Ext.refl_wk, Env.get_vz, Env.get_vs, Bool.false_eq_true, ↓reduceIte, liftGdhComp_eval, pure_bind]
    refine Eq.trans (b := liftGdhToSign ((fun r => (authRespToVal r.1,
      fgSimToVal r.2)) <$> fgAuthStep false 0 sIdx S K U V (.genSPK u j) st.sim) >>= fun x =>
        pure (x.1, (pa₀, x.2), a1gClampedSigB S K st)) ?_ ?_
    · refine congrArg (· >>= _) (congrArg liftGdhToSign (Eq.trans ?_ hStep0))
      apply fgGenSpk2C_eval_pa_congr <;> rfl
    · simp only [map_eq_bind_pure_comp, fgAuthGenSPK1KeyGdh, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        liftAuthSimStep1Key,
        liftGdhToSign_bind, liftGdhToSign_pure, bind_assoc, pure_bind, Function.comp_def, a1gClampedSigB]; rfl
  | corruptIK u =>
    a1g_sz_arm fgCorruptC_eval (S := S) (K := K) (U := U) (V := V) (useDh1 := false) (t := 0) (sIdx := sIdx)
      (st := st.sim) (hsim := rfl) (uf := u) (hu := rfl) (hB := hI.bnd)
  | genOPK u j o =>
    a1g_sz_arm fgGenOpkC_eval (S := S) (K := K) (U := U) (V := V) (useDh1 := false) (t := 0) (sIdx := sIdx)
      (st := st.sim) (hsim := rfl) (uf := u) (jf := j) (of := o) (hx := rfl) (hB := hI.bnd)
  | recvOPK k j o msg =>
    a1g_sz_arm fgRecvB_eval_opk (S := S) (K := K) (U := U) (V := V) (useDh1 := false) (t := 0) (sIdx := sIdx)
      (st := st.sim) (hsim := rfl) (hx := rfl) (hB := hI.bnd)
  | recvNoOPK k j l msg =>
    a1g_sz_arm fgRecvB_eval_noopk (S := S) (K := K) (U := U) (V := V) (useDh1 := false) (t := 0) (sIdx := sIdx)
      (st := st.sim) (hsim := rfl) (hx := rfl) (hB := hI.bnd)
  | roQuery sec =>
    a1g_sz_arm fgRoC_eval (S := S) (K := K) (U := U) (V := V) (useDh1 := false) (t := 0) (sIdx := sIdx)
      (st := st.sim) (hsim := rfl) (secv := sec) (hsec := rfl) (hB := hI.bnd)
  | roRootQuery rk dh =>
    a1g_sz_arm fgRoRootC_eval (S := S) (K := K) (U := U) (V := V) (useDh1 := false) (t := 0) (sIdx := sIdx)
      (st := st.sim) (hsim := rfl) (rk := rk) (dh := dh) (hx := rfl)
  | revealDhSecrets =>
    simp only [a1gPre2C, fgStep2C, caseSumV, bindV, v, authQueryToVal, authQenc, aNone, Comp.eval, Expr.eval,
      Ext.step_wk, Ext.refl_wk,
      Env.get_vz, Env.get_vs, liftGdhComp_eval, liftAuthSimStep1Key, liftGdhToSign_pure, pure_bind, map_pure,
        fgAuthStep, authRespToVal, authRenc]
  | registerKey sk =>
    a1g_sz_arm fgRegisterC_eval (S := S) (K := K) (U := U) (V := V) (useDh1 := false) (t := 0) (sIdx := sIdx)
      (st := st.sim) (hsim := rfl) (skv := sk) (hsk := rfl)

private theorem a1g2FinishDsl_eval_sendZero (S : Setup) (K : Nat) (st : FgAuth1KeySimState S)
    (U V : Bytes) (sIdx : Nat) (hI : AgInv2 K 0 st) (a : Bool) :
    (a1g2FinishDsl S K).eval (.cons (a1g2StToVal S K (U,
      (V, (.inr (.inl (0, 0)), paSpkOpt S sIdx))) st) (.cons a .nil)) =
      liftGdhToSign (extractCdhFromAuthSimState S false K U V st.sim) := by
  have ⟨r, hr⟩ : ∃ r, pa2RoleVal S false 0 = .inr r := by
    unfold pa2RoleVal
    simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> exact ⟨_, rfl⟩
  have hEq : (fgFinish2Dsl S K).eval (.cons ((U, (V, (.inr (.inl (0, 0)), paSpkOpt S sIdx))),
    fgSimToVal st.sim) (.cons a .nil)) =
      (fgFinish2Dsl S K).eval (.cons (pa2Val S U V false 0 sIdx, fgSimToVal st.sim) (.cons a .nil)) := by
    simp only [fgFinish2Dsl, fgExtract2C, letV, Comp.letC, Comp.iteC, bindV, caseOptV, logScan2C, findMap2C,
      respCand2C, findMV, foldMV,
      eMap, eCaseOpt, eCaseSum, eFind, pa2Dh1, pa2Role, pa2U, pa2V, fsLog, fsBase, fsResp, stSpks, stSess, sbSpkSk,
        seEkASk, sePeerSpk,
      slice32, zero32, bytesEmpty, nat2Eq, natEq, Comp.eval, Expr.eval, Ext.step_wk, Ext.refl_wk, Env.get_vz,
        Env.get_vs, v, pa2Val, hr,
      queryPrimC_x25519_eval, eval_queryDdh, Expr.eval_litBytes, Expr.eval_bytesBeq, Expr.eval_bytesTakeK,
        Expr.eval_bytesDrop, pure_bind, Bool.false_eq_true, ↓reduceIte]; rfl
  simp only [a1g2FinishDsl, letV, Comp.eval_letC, renameComp_eval, pullEnv_twoVarRen, liftGdhComp_eval, Expr.eval,
    Env.get_vz, Env.get_vs, a1g2StToVal]
  rw [hEq, fgFinish2Dsl_eval S K st.sim U V false 0 sIdx hI.bnd (by have := hI.2.1; omega) a]

theorem a1g2Run_eq_sendZero (S : Setup) (K : Nat) (hSend0 : S.N_send_tot = 0)
    (U V : Bytes) (sIdx : Nat) (A : OracleComp (unifSpec + authSpec S) Bool)
    (hA : IsQueryBoundP A (fun q : ℕ ⊕ AuthQuery S => q.isRight = true) K) (secb : Bool) :
    ((simulateQ (handlerImpl (C := authCodec S) (a1g2HandleDsl S K)) A).run
        (a1g2StToVal S K (U, (V, (.inr (.inl (0, 0)), paSpkOpt S sIdx))) (FgAuth1KeySimState.empty S secb)) >>=
        fun p => (a1g2FinishDsl S K).eval (.cons p.2 (.cons p.1 .nil))) =
      (runWithGdhSignStep (fgAuth1KeyStepHalt false 0 sIdx S K U V) A (FgAuth1KeySimState.empty S secb) >>= fun p =>
        liftGdhToSign (extractCdhFromAuthSimState S false K U V p.2.sim)) :=
  simulateQ_handlerImpl_bind_eq_runWithGdhSignStep_bind (C := authCodec S) (σ := a1g2StTy)
    (a1g2HandleDsl S K) (fgAuth1KeyStepHalt false 0 sIdx S K U V) (a1g2StToVal S K (U,
      (V, (.inr (.inl (0, 0)), paSpkOpt S sIdx))))
    (AgInv2 K) (AgInv2.mono K)
    (fun _ q st h => by
      dsimp only [authCodec]; rw [a1g2HandleDsl_eval_sendZero S K hSend0 st U V sIdx h q]
      simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind, agValToAuthResp_authRespToVal])
    (fgAuth1KeyStepHalt_agInv2 false 0 sIdx K · U V)
    _ _ (fun a st h => a1g2FinishDsl_eval_sendZero S K st U V sIdx h a) A K hA _ (AgInv2.empty S K secb)

private theorem sampleRoleSend2Prob_factor (S : Setup) (hPos : 0 < S.N_send_tot) :
    sampleRoleSend2Prob S = (sampleIndexRange S.N_id >>= fun uT =>
      if S.N_send_opk_tot = 0 then
        if S.N_send_no_opk_tot = 0 then pure (.inr (.inl (0, 0))) else sampleIndexRange S.N_send_no_opk >>= fun iT =>
          pure (.inr (.inr (uT, iT)))
      else if S.N_send_no_opk_tot = 0 then sampleIndexRange S.N_send_opk >>= fun iT => pure (.inr (.inl (uT, iT)))
      else bernoulliRatioProb S.N_send_opk S.N_send_no_opk >>= fun useOpk =>
        if useOpk = true then sampleIndexRange S.N_send_opk >>= fun iT => pure (.inr (.inl (uT, iT)))
        else sampleIndexRange S.N_send_no_opk >>= fun iT => pure (.inr (.inr (uT, iT)))) := by
  have hId : S.N_id ≠ 0 := fun h0 => by
    simp [Setup.N_send_tot, Setup.N_send_opk_tot, Setup.N_send_no_opk_tot, h0] at hPos
  unfold sampleRoleSend2Prob
  simp only [hId, ↓reduceIte]
  by_cases hO : S.N_send_opk_tot = 0
  · have hN : S.N_send_no_opk_tot ≠ 0 := by
      unfold Setup.N_send_tot at hPos
      omega
    simp [hO, hN]
  · by_cases hN : S.N_send_no_opk_tot = 0 <;> simp [hO, hN]

theorem sampleRoleSend2Prob_mem_support (S : Setup) (hPos : 0 < S.N_send_tot)
    {role : a1gRole2Ty.denote} (h : role ∈ support (sampleRoleSend2Prob S)) : ∃ t, role = pa2RoleVal S false t := by
  have hTotMul : S.N_send_tot = S.N_id * (S.N_send_opk + S.N_send_no_opk) := by
    change S.N_id * S.N_send_opk + S.N_id * S.N_send_no_opk = _
    ring
  rw [sampleRoleSend2Prob_factor S hPos, mem_support_bind_iff] at h
  rcases h with ⟨uT, huT, hRest⟩
  exact a1g_send_branch_mem_support S
    (KeyIndGapDh.DistHelpers.mem_support_sampleIndexRange_lt (Nat.pos_of_mul_pos_right (hTotMul ▸ hPos)) huT)
    (Nat.pos_of_mul_pos_left (hTotMul ▸ hPos)) hRest

private theorem evalDist_sampleRoleSend2Prob_bind (S : Setup) (hPos : 0 < S.N_send_tot)
    (g : a1gRole2Ty.denote → ProbComp Bytes) (z : Bytes) :
    𝒟[sampleRoleSend2Prob S >>= g] {z} = 𝒟[sampleIndexRange S.N_send_tot >>= fun idx => g (pa2RoleVal S false idx)]
    {z} := by
  have hId : S.N_id ≠ 0 := fun h0 => by
    simp [Setup.N_send_tot, Setup.N_send_opk_tot, Setup.N_send_no_opk_tot, h0] at hPos
  have hPosId := Nat.pos_of_ne_zero hId
  have hTotEq : S.N_send_tot = S.N_id * S.N_send_opk + S.N_id * S.N_send_no_opk := rfl
  have hTotMul : S.N_send_tot = S.N_id * (S.N_send_opk + S.N_send_no_opk) := by
    rw [hTotEq]
    ring
  have hPosAB : 0 < S.N_send_opk + S.N_send_no_opk := Nat.pos_of_mul_pos_left (hTotMul ▸ hPos)
  have hInv : (S.N_send_tot : ℝ≥0∞)⁻¹ = ((S.N_send_opk + S.N_send_no_opk : ℕ) : ℝ≥0∞)⁻¹ * (S.N_id : ℝ≥0∞)⁻¹ := by
    rw [hTotMul, Nat.cast_mul,
      ENNReal.mul_inv (.inl (Nat.cast_ne_zero.mpr hId)) (.inl (ENNReal.natCast_ne_top S.N_id)), mul_comm]
  rw [a1g_evalDist_sampleIndexRange_bind hPos]
  simp_rw [hInv]
  (conv_rhs => rw [hTotEq])
  rw [Finset.sum_range_add, a1g_sum_send_blocks S g z _, sampleRoleSend2Prob_factor S hPos, bind_assoc,
    a1g_evalDist_sampleIndexRange_bind hPosId]
  refine Finset.sum_congr rfl fun uT _ => ?_
  rw [← mul_assoc _ _ (S.N_id : ℝ≥0∞)⁻¹]
  congr 1
  rw [← a1g_send_branch_scaled S hId uT g z, mul_comm (((S.N_send_opk + S.N_send_no_opk : ℕ) : ℝ≥0∞)),
    mul_assoc, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hPosAB)) (ENNReal.natCast_ne_top _),
      mul_one]

/-- Evaluating `fgAuth1KeyGapDhSendProg` against a bounded `Auth` adversary induces the same
    output distribution as `fgAuth1KeyGapDhSendAdv`. -/
theorem fgAuth1KeyGapDhSendProg_eval_eq (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (U V : Bytes)
    (primImpl0 : QueryImpl primSpec ProbComp) (chalImpl : QueryImpl sigAndDdhSpec ProbComp) :
    𝒟[simulateQ ((QueryImpl.ofLift unifSpec ProbComp + primImpl0) + chalImpl)
        ((fgAuth1KeyGapDhSendProg S b.q_total).eval (fun _ => A.1.run) (U, V))] =
      𝒟[simulateQ ((QueryImpl.ofLift unifSpec ProbComp + primImpl0) + chalImpl)
        ((fgAuth1KeyGapDhSendAdv S b A).run U V)] := by
  let impl := (QueryImpl.ofLift unifSpec ProbComp + primImpl0) + chalImpl
  have hA : IsQueryBoundP A.1.run (fun q : ℕ ⊕ AuthQuery S => q.isRight = true) b.q_total := by
    convert SignalPqxdh.QueryBounded.auth_total A.2 using 1
    funext q
    cases q <;> rfl
  let runAt (role : a1gRole2Ty.denote) (spk : Option (Nat × Nat)) : ProbComp Bytes :=
    ($ᵗ Bool) >>= fun secb => simulateQ impl
      (((simulateQ (handlerImpl (C := authCodec S) (a1g2HandleDsl S b.q_total)) A.1.run).run
          (a1g2StToVal S b.q_total (U, (V, (role, spk))) (FgAuth1KeySimState.empty S secb))) >>=
        fun p => (a1g2FinishDsl S b.q_total).eval (.cons p.2 (.cons p.1 .nil)))
  have hDsl : simulateQ impl ((fgAuth1KeyGapDhSendProg S b.q_total).eval (fun _ => A.1.run) (U, V)) =
      (sampleRoleSend2Prob S >>= fun role => sampleSpkPair2Prob S >>= fun spk => runAt role spk) := by
    unfold CostedReduction.eval CostedReduction.impl
    dsimp only [fgAuth1KeyGapDhSendProg]
    rw [a1g2SendInitDsl_eval]
    simp only [bind_assoc, pure_bind]
    rw [simulateQ_bind, simulateQ_unifGdhSign]
    refine bind_congr fun _ => ?_
    rw [simulateQ_bind, simulateQ_unifGdhSign]
    refine bind_congr fun _ => ?_
    rw [simulateQ_bind, simulateQ_unifGdhSign]
    rfl
  have hSh : simulateQ impl ((fgAuth1KeyGapDhSendAdv S b A).run U V) =
      (sampleIndexRange S.N_send_tot >>= fun sIdx => sampleIndexRange S.N_spk_tot >>= fun bIdx =>
        runAt (pa2RoleVal S false sIdx) (paSpkOpt S bIdx)) := by
    dsimp only [fgAuth1KeyGapDhSendAdv]
    rw [simulateQ_bind, simulateQ_unifGdhSign]
    simp only [sampleIndexRange2, bind_assoc, pure_bind]
    refine bind_congr fun sIdx => bind_congr fun bIdx => ?_
    simp only [fgAuth1KeyGapDhRunAt]
    rw [simulateQ_bind, simulateQ_unifGdhSign]
    exact bind_congr fun secb =>
      congrArg (simulateQ impl) (a1g2Run_eq S b.q_total U V false sIdx bIdx A.1.run hA secb).symm
  rw [hDsl, hSh]
  refine MeasureTheory.Measure.ext_of_singleton fun w => ?_
  by_cases hSend0 : S.N_send_tot = 0
  · have hO : S.N_send_opk_tot = 0 := by
      unfold Setup.N_send_tot at hSend0
      omega
    have hN : S.N_send_no_opk_tot = 0 := by
      unfold Setup.N_send_tot at hSend0
      omega
    have hRole0 : sampleRoleSend2Prob S = pure (.inr (.inl (0, 0))) := by
      unfold sampleRoleSend2Prob
      by_cases hId : S.N_id = 0 <;> simp [hId, hO, hN]
    rw [hRole0]
    simp only [hSend0, sampleIndexRange, lt_self_iff_false, ↓reduceDIte, pure_bind]
    rw [bind_congr_of_support _ _ (fun spk => runAt (pa2RoleVal S false 0) spk) fun spk hSpk => by
      obtain ⟨sIdx, rfl⟩ := sampleSpkPair2Prob_mem_support S hSpk
      dsimp only [runAt]
      exact bind_congr fun secb => congrArg (simulateQ impl) (by
        rw [a1g2Run_eq_sendZero S b.q_total hSend0 U V sIdx A.1.run hA secb,
          ← a1g2Run_eq S b.q_total U V false 0 sIdx A.1.run hA secb]
        rfl)]
    exact evalDist_sampleSpkPair2Prob_bind S (fun spk => runAt (pa2RoleVal S false 0) spk) w
  · have hPos := Nat.pos_of_ne_zero hSend0
    rw [evalDist_sampleRoleSend2Prob_bind S hPos (fun role => sampleSpkPair2Prob S >>= fun spk => runAt role spk) w,
      a1g_evalDist_sampleIndexRange_bind hPos, a1g_evalDist_sampleIndexRange_bind hPos]
    exact Finset.sum_congr rfl fun sIdx _ =>
      congrArg (· * _) (evalDist_sampleSpkPair2Prob_bind S (fun spk => runAt (pa2RoleVal S false sIdx) spk) w)

end SignalPqxdh.Security.ReductionDsl.AuthHs
