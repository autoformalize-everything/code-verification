/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeySigBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeySigEval
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeySigSessionSplit
public import Computational.Proofs.SpecLemmas.Pqxdh.Security.BoundProofDefs
import Computational.Proofs.ReductionDsl.GRedBoundedOfBounds
import Computational.Proofs.ReductionDsl.Size
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndGapDhProofsInit
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndGapDhProofsAccept
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhProofs
public import Computational.Proofs.SignalPqxdh.CostedTablesCompat -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeySigProg -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshake
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndGapDhEval
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndGapDhEvalEq
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndSigEval
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndSigKemProofs
import VCVio.OracleComp.Constructions.SampleableType.Measure
import VCVio.ProgramLogic.Unary.HoareTriple

/-!
# One-Key `GapSigEufCma` Reduction Wiring

**Checked by Lean.** Packages the costed `ReductionDsl` one-key `GapSigEufCma` reduction
`sigKeyInd1KeyDslProg` as `sigKeyInd1KeyDslAdv` and proves its block-size bounds, semantic query
bounds, and advantage equality with `sigReductionKeyInd1Key`.
-/

public section

set_option autoImplicit false

namespace SignalPqxdh.Security.ReductionDsl.KeyInd

open _root_.ReductionDsl hiding
  B PTag U32 bundleOfV bundleT bundleV dhSecretsT drKeyOfV drKeyT drKeyV hdrOfV hdrT hdrV
  keyIndCodec keyIndQT keyIndQenc keyIndRT keyIndRdec keyIndRenc pqPrimIface pqSigAndDdhIface
  sampleIndex sidT sidV
open SignalPqxdh SignalPqxdh.LegacyCosted SignalPqxdh.Security
open OracleSpec OracleComp

/-- The `ReductionDsl` one-key `GapSigEufCma` reduction adversary matching
    `(KeyIndCostedReductionFamily.eval R).sig b A` when `R.sig = sigKeyInd1KeyDslProg S`. -/
@[expose] def sigKeyInd1KeyDslAdv (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (KeyIndAdversary S) b) : GapSigEufCmaAdv where
  run pk := (sigKeyInd1KeyDslProg S b).eval (fun _ => A.1.run) pk
  q_sig := 2 * min S.N_spk_tot S.N_recv
  q_ddh := gdhQueryBudget S b
  q_prim := gdhPrimQueryBudget S b

/-- Output block-size bound for `sigKeyInd1KeyDslProg S b`. -/
theorem sigKeyInd1KeyDslProg_blocks (S : Setup) (b : QueryBudget) (ℓ : Nat) :
    SignalPqxdh.LegacyCosted.GRedBlockBounded S b ℓ (sigKeyInd1KeyDslProg S b) :=
  gredBlockBounded_of_totalCost_le pqSamplers_sizeHonest
    one_le_pqChalIface_qCost one_le_pqSamplers_sCost S b ℓ (sigKeyInd1KeyDslProg S b)
    (sigKeyInd1KeyDslProg_totalCost_le_stepCostBudget S b)

section SemanticSig1KeyDdhBound

open SignalPqxdh.Security.FgGapDh
open SignalPqxdh.Security.ReductionDsl.KeyIndGapDh

set_option allowUnsafeReducibility true
set_option linter.unusedSimpArgs false
attribute [local implicit_reducible] Env.get Ext.wk pqChalIface pqPrimIface pqSigAndDdhIface
  gapDhDdhOracle sigAndDdhOracle sigAndDdhSpec pqSamplers keyIndCodec

private def SigDdhStep {α : Type} (m : ℕ) (Q : α → Prop)
    (oa : OracleComp (PrimBaseSpec + sigAndDdhSpec) α) : Prop :=
  oa.IsQueryBoundP (fun q => isDdhChalQuery q = true) m ∧ ∀ x ∈ support oa, Q x

private theorem hwSig1KeyDdh : ∀ g x,
    (fun q : (PrimBaseSpec + sigAndDdhSpec).Domain => isDdhChalQuery q = true)
      (pqSigAndDdhIface.enc g x) → 1 ≤ SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight g := by
  rintro (t | (m | ⟨⟩)) _ hx <;>
    simp [pqSigAndDdhIface, pqChalIface, sigAndDdhOracle, isDdhChalQuery,
      SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight] at hx ⊢

private theorem hUSig1KeyDdh : ∀ n,
    (pqSigAndDdhIface.fwdU n).IsQueryBoundP (fun q => isDdhChalQuery q = true) 0 := by
  intro n
  change IsQueryBoundP (liftM (OracleSpec.query (spec := PrimBaseSpec + sigAndDdhSpec) (.inl (.inl n))) :
    OracleComp (PrimBaseSpec + sigAndDdhSpec) _) _ 0
  rw [isQueryBoundP_query_iff]
  simp [isDdhChalQuery]

private theorem mem_support_embedGdhSigDdh {α : Type}
    (oa : OracleComp (PrimBaseSpec + gapDhDdhOracle.spec) α) (y : α) :
    y ∈ support (embedGdhSigDdh oa) ↔ y ∈ support oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind q r ih =>
    rcases q with pq | dq
    · change y ∈ support (liftM (OracleSpec.query (spec := SigDdhSimSpec) (Sum.inl pq)) >>= fun u =>
        embedGdhSigDdh (r u)) ↔ _
      simp only [mem_support_bind_iff, support_query, Set.mem_univ, true_and]
      exact exists_congr ih
    · change y ∈ support (liftM (OracleSpec.query (spec := SigDdhSimSpec) (Sum.inr (Sum.inr dq))) >>= fun u =>
        embedGdhSigDdh (r u)) ↔ _
      simp only [mem_support_bind_iff, support_query, Set.mem_univ, true_and]
      exact exists_congr ih

private theorem isQueryBoundP_embedGdhSigDdh {α : Type}
    (oa : OracleComp (PrimBaseSpec + gapDhDdhOracle.spec) α) :
    ∀ {m : ℕ}, oa.IsQueryBoundP (fun q => q.isRight = true) m →
      (embedGdhSigDdh oa).IsQueryBoundP (fun q => isDdhChalQuery q = true) m := by
  induction oa using OracleComp.inductionOn with
  | pure _ =>
    intro _ _
    simp [embedGdhSigDdh_pure]
  | query_bind q r ih =>
    intro m h
    rw [isQueryBoundP_query_bind_iff] at h
    rcases q with pq | dq
    · change IsQueryBoundP (liftM (OracleSpec.query (spec := SigDdhSimSpec) (Sum.inl pq)) >>= fun u =>
        embedGdhSigDdh (r u)) _ m
      rw [isQueryBoundP_query_bind_iff]
      refine ⟨Or.inl (by simp [isDdhChalQuery]), fun u => ?_⟩
      simp only [isDdhChalQuery, Bool.false_eq_true, ↓reduceIte]
      exact ih u (by simpa using h.2 u)
    · change IsQueryBoundP (liftM (OracleSpec.query (spec := SigDdhSimSpec) (Sum.inr (Sum.inr dq))) >>= fun u =>
        embedGdhSigDdh (r u)) _ m
      rw [isQueryBoundP_query_bind_iff]
      refine ⟨Or.inr (h.1.resolve_left (by simp)), fun u => ?_⟩
      simp only [isDdhChalQuery, ↓reduceIte]
      exact ih u (by simpa using h.2 u)

private theorem embedGdhSigDdh_sigDdhStep {α : Type} {m : ℕ} {Q : α → Prop}
    {oa : OracleComp (PrimBaseSpec + gapDhDdhOracle.spec) α} (h : DdhStep m Q oa) :
    SigDdhStep m Q (embedGdhSigDdh oa) :=
  ⟨isQueryBoundP_embedGdhSigDdh oa h.1, fun x hx => h.2 x ((mem_support_embedGdhSigDdh oa x).mp hx)⟩

private theorem sig1KeyInitPrinB_fgL_eq (K : ℕ) {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (s : Var Γ₁ sig1KeyStTy) (u : Var Γ₂ .nat) (env : Env Δ) :
    ∀ r ∈ support ((sig1KeyInitPrinB K s u).eval env),
      r.2.1.2.1 = ((v s : Expr pqxdhOps Δ sig1KeyStTy).eval env).1.2.1 := by
  unfold sig1KeyInitPrinB
  simp only [Comp.eval]
  split
  · intro r hr
    simp only [support_pure, Set.mem_singleton_iff] at hr
    subst hr
    rfl
  · intro r hr
    simp only [bindV, Comp.eval, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
    obtain ⟨_, _, _, _, rfl⟩ := hr
    simp [s1Upd, s1Mk, smUpd, smMk, smFgL, s1Fg, v, Expr.eval, Env.get_succ', Ext.step_wk']

private theorem sig1KeyTargetGenSpkB_fgL_eq (K : ℕ) {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (s : Var Γ₁ sig1KeyStTy) (x : Var Γ₂ (.prod .nat .nat)) (env : Env Δ) :
    ∀ r ∈ support ((sig1KeyTargetGenSpkB K s x).eval env),
      r.2.1.2.1 = ((v s : Expr pqxdhOps Δ sig1KeyStTy).eval env).1.2.1 := by
  unfold sig1KeyTargetGenSpkB
  simp only [Comp.eval]
  split
  · intro r hr
    simp only [support_pure, Set.mem_singleton_iff] at hr
    subst hr
    rfl
  · simp only [caseOptV, Comp.eval]
    cases (eFind K (stPrin (s1Base (v s))) fun e => natEq (.fst (v e)) (.fst (v x))).eval env with
    | none =>
      intro r hr
      simp only [support_pure, Set.mem_singleton_iff] at hr
      subst hr
      rfl
    | some _ =>
      simp only [Comp.eval]
      split
      · intro r hr
        simp only [support_pure, Set.mem_singleton_iff] at hr
        subst hr
        simp [v, Expr.eval, Env.get_succ', Ext.step_wk']
      · intro r hr
        simp only [bindV, Comp.eval, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hr
        simp [s1Upd, s1Mk, smUpd, smMk, smFgL, s1Fg, v, Expr.eval, Env.get_succ', Ext.step_wk']

private theorem sig1KeyInitiateCheckC_fgL_eq (S : Setup) (K : ℕ) {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (s : Var Γ₁ sig1KeyStTy) (x : Var Γ₂ initQTy) (env : Env Δ) :
    ∀ pre ∈ support ((sig1KeyInitiateCheckC S K s x).eval env),
      ∀ res, pre = .inl res → res.2.1.2.1 = ((v s : Expr pqxdhOps Δ sig1KeyStTy).eval env).1.2.1 := by
  unfold sig1KeyInitiateCheckC
  rw [letV_eval]
  simp only [bindV, Comp.eval, mem_support_bind_iff]
  rintro _ ⟨_, _, hpre⟩ res rfl
  split at hpre
  · simp only [Expr.eval, support_pure, Set.mem_singleton_iff, Sum.inl.injEq] at hpre
    subst hpre
    simp [s1Upd, s1Mk, s1Fg, v, Expr.eval]
  · simp only [Expr.eval, support_pure, Set.mem_singleton_iff, reduceCtorEq] at hpre

private theorem v_zero_eval_cons {Γ : List PT} {τ : PT} (x : τ.denote) (env : Env Γ) :
    (v (.zero : Var (τ :: Γ) τ)).eval (.cons x env) = x := rfl

private theorem sig1KeyPreDispatchC_sigDdhStep (S : Setup) (K : ℕ) {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (s : Var Γ₁ sig1KeyStTy) (q : Var Γ₂ keyIndQueryTy) (env : Env Δ) :
    SigDdhStep 0
      (fun pre => ∀ res, pre = .inl res → res.2.1.2.1 = ((v s : Expr pqxdhOps Δ sig1KeyStTy).eval env).1.2.1)
      ((sig1KeyPreDispatchC S K s q).eval env) := by
  refine ⟨?_, ?_⟩
  · have hq := Comp.queryBound_eval (fun q => isDdhChalQuery q = true)
      SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight SignalPqxdh.LegacyCosted.samplerZeroQueryWeight
      hwSig1KeyDdh hUSig1KeyDdh (sig1KeyPreDispatchC S K s q) env
    rwa [sig1KeyPreDispatchC_ddhQueries] at hq
  · unfold sig1KeyPreDispatchC
    dsimp only [Comp.eval]
    split
    · intro pre hpre res hEq
      simp only [Expr.eval, support_pure, Set.mem_singleton_iff] at hpre
      subst hpre
      cases hEq
      rfl
    · dsimp only [caseSumV, Comp.eval]
      rcases ((v q : Expr pqxdhOps Δ keyIndQueryTy).eval env) with u | q1
      · intro _ hpre _ hEq
        simp only [bindV, Comp.eval, Expr.eval, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hpre
        obtain ⟨r, hr, hpre⟩ := hpre
        subst hpre
        cases hEq
        simpa [v, Expr.eval] using sig1KeyInitPrinB_fgL_eq K s .zero _ r hr
      · dsimp only
        rw [v_zero_eval_cons]
        rcases q1 with _ | q2
        · intro _ hpre _ hEq
          simp only [Comp.eval, Expr.eval, support_pure, Set.mem_singleton_iff] at hpre
          subst hpre
          cases hEq
        · dsimp only
          rw [v_zero_eval_cons]
          rcases q2 with x | q3
          · dsimp only [Comp.eval]
            split
            · intro _ hpre _ hEq
              simp only [bindV, Comp.eval, Expr.eval, mem_support_bind_iff, support_pure,
                Set.mem_singleton_iff] at hpre
              obtain ⟨r, hr, hpre⟩ := hpre
              subst hpre
              cases hEq
              simpa [v, Expr.eval] using sig1KeyTargetGenSpkB_fgL_eq K s .zero _ r hr
            · intro _ hpre _ hEq
              simp only [Comp.eval, Expr.eval, support_pure, Set.mem_singleton_iff] at hpre
              subst hpre
              cases hEq
          · dsimp only
            rw [v_zero_eval_cons]
            rcases q3 with _ | q4
            · intro _ hpre _ hEq
              simp only [Comp.eval, Expr.eval, support_pure, Set.mem_singleton_iff] at hpre
              subst hpre
              cases hEq
            · dsimp only
              rw [v_zero_eval_cons]
              rcases q4 with x | q5
              · intro pre hpre res hEq
                simpa [v, Expr.eval] using sig1KeyInitiateCheckC_fgL_eq S K s .zero _ pre hpre res hEq
              · dsimp only
                rw [v_zero_eval_cons]
                rcases q5 with x | _
                · intro pre hpre res hEq
                  simpa [v, Expr.eval] using sig1KeyInitiateCheckC_fgL_eq S K s .zero _ pre hpre res hEq
                · intro _ hpre _ hEq
                  simp only [Comp.eval, Expr.eval, support_pure, Set.mem_singleton_iff] at hpre
                  subst hpre
                  cases hEq

private theorem ddhStep_letV_any {Γ : List PT} {τ₁ τ₂ : PT} {m : ℕ} {Q : τ₂.denote → Prop}
    (e : Expr pqxdhOps Γ τ₁) (k : Var (τ₁ :: Γ) τ₁ → Comp pqxdhOps pqGapDhIface (τ₁ :: Γ) τ₂)
    (env : Env Γ) (hk : ∀ y, DdhStep m Q ((k .zero).eval (.cons y env))) :
    DdhStep m Q ((letV e k).eval env) := ddhStep_letV e k env (hk (e.eval env))

private theorem wrapBase2_ddhStep {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (pa : Var Γ₁ params2Ty) (sm : Var Γ₂ simTy) (c : Comp pqxdhOps pqPrimIface Δ (.prod keyIndRespTy keyIndStateTy))
      (env : Env Δ) :
    DdhStep 0 (fun p => p.2.2.2.1 = ((v sm).eval env).2.1) ((wrapBase2 pa sm c).eval env) := by
  unfold wrapBase2
  exact ddhStep_bindV_zero _ _ _ (gPrim_queries_wDdhGdh _) fun _ => ddhStep_ret _ _ rfl

private theorem wrapSim2_ddhStep {Γ₁ Δ : List PT} [Ext Γ₁ Δ] {m : ℕ} {Q : List fgPatchEntryTy.denote → Prop}
    (pa : Var Γ₁ params2Ty) (c : Comp pqxdhOps pqGapDhIface Δ (.prod keyIndRespTy simTy)) (env : Env Δ)
    (hc : DdhStep m (fun p => Q p.2.2.1) (c.eval env)) :
    DdhStep m (fun p => Q p.2.2.2.1) ((wrapSim2 pa c).eval env) := by
  unfold wrapSim2
  exact ddhStep_mono (m₁ := m + 0) (by omega) (fun _ hx => hx) (ddhStep_bindV _ _ _ hc fun _ hr => ddhStep_ret _ _ hr)

local macro "gdh2_step0" : tactic => `(tactic| repeat' (first
  | refine ddhStep_letV_any _ _ _ fun _ => ?_
  | refine ddhStep_bindV_zero _ _ _ (gPrim_queries_wDdhGdh _) fun _ => ?_
  | refine ddhStep_bindV_zero _ _ _ (computePosC_chal _ _ _ _) fun _ => ?_
  | refine ddhStep_bindV_zero _ _ _ (computeOptPosInitC_chal _ _ _) fun _ => ?_
  | refine ddhStep_bindV_zero _ _ _ (mkSecretPosC_chal _) fun _ => ?_
  | refine ddhStep_bindV_zero _ _ _ (chooseInitRandC_chal _ _ _ _) fun _ => ?_))

private theorem initPrinGdh2B_ddhStep (K : Nat) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    (pa : Var Γ₁ params2Ty) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy) (u : Var Γ₄ .nat) (env : Env Δ) :
    DdhStep 0 (fun p => p.2.2.1 = ((v sm).eval env).2.1) ((initPrinGdh2B K pa sm bSt u).eval env) := by
  unfold initPrinGdh2B
  refine ddhStep_ite _ _ _ _ (fun _ => ddhStep_ret _ _ rfl) fun _ => ?_
  gdh2_step0
  refine ddhStep_ret _ _ ?_
  simp only [smUpd, smMk, smFgL, v, Expr.eval, Ext.step_wk', Ext.refl_wk', Env.get_zero', Env.get_succ']

private theorem genSpkGdh2B_ddhStep (K : Nat) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    (pa : Var Γ₁ params2Ty) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy) (x : Var Γ₄ (.prod .nat .nat))
      (env : Env Δ) :
    DdhStep 0 (fun p => p.2.2.1 = ((v sm).eval env).2.1) ((genSpkGdh2B K pa sm bSt x).eval env) := by
  unfold genSpkGdh2B
  refine ddhStep_ite _ _ _ _ (fun _ => ddhStep_ret _ _ rfl) fun _ =>
    ddhStep_caseOptV _ _ _ _ (fun _ => ddhStep_ret _ _ rfl) fun _ _ => ?_
  gdh2_step0
  refine ddhStep_ret _ _ ?_
  simp only [smUpd, smMk, smFgL, v, Expr.eval, Ext.step_wk', Ext.refl_wk', Env.get_zero', Env.get_succ']

private theorem genOpkGdh2B_ddhStep (K : Nat) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    (pa : Var Γ₁ params2Ty) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
      (x : Var Γ₄ (.prod .nat (.prod .nat .nat))) (env : Env Δ) :
    DdhStep 0 (fun p => p.2.2.1 = ((v sm).eval env).2.1) ((genOpkGdh2B K pa sm bSt x).eval env) := by
  unfold genOpkGdh2B
  refine ddhStep_ite _ _ _ _ (fun _ => ddhStep_ret _ _ rfl) fun _ => ?_
  gdh2_step0
  refine ddhStep_ret _ _ ?_
  simp only [smUpd, smMk, smFgL, v, Expr.eval, Ext.step_wk', Ext.refl_wk', Env.get_zero', Env.get_succ']

private theorem ddhStep_ite_ret {Δ : List PT} {τ : PT} {m : Nat} {P : τ.denote → Prop}
    (b : Expr pqxdhOps Δ .bool) (e : Expr pqxdhOps Δ τ) (c₂ : Comp pqxdhOps pqGapDhIface Δ τ) (env : Env Δ)
    (h₁ : b.eval env = true → DdhStep m P ((Comp.ret (I := pqGapDhIface) e).eval env))
    (h₂ : b.eval env = false → DdhStep m P (c₂.eval env)) :
    DdhStep m P ((Comp.ite b (Comp.ret (I := pqGapDhIface) e) c₂).eval env) :=
  ddhStep_ite b (Comp.ret (I := pqGapDhIface) e) c₂ env h₁ h₂

local macro "gdh2_sess_guards" hRet0:ident : tactic => `(tactic| repeat' (first
  | refine ddhStep_letV_any _ _ _ fun _ => ?_
  | (with_reducible apply ddhStep_bindV_zero
     focus (with_reducible (first
       | exact gPrim_queries_wDdhGdh _
       | exact computePosC_chal _ _ _ _
       | exact computeOptPosInitC_chal _ _ _
       | exact mkSecretPosC_chal _
       | exact chooseInitRandC_chal _ _ _ _))
     intro _)
  | refine ddhStep_caseOptV _ _ _ _ (fun _ => $hRet0 _ (by simp [v, Expr.eval, Ext.step_wk',
      Env.get_succ'])) fun _ _ => ?_
  | with_reducible refine ddhStep_ite_ret _ _ _ _ (fun _ => $hRet0 _ (by
      first | rfl | simp [v, Expr.eval, Ext.step_wk', Env.get_succ'])) fun _ => ?_))

set_option maxHeartbeats 1600000 in
private theorem initiateGdh2B_ddhStep (S : Setup) (K : Nat) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ]
    [Ext Γ₄ Δ]
    (pa : Var Γ₁ params2Ty) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy) (hasOpk : Bool) (x : Var Γ₄ initQTy)
      (env : Env Δ) :
    DdhStep (4 * (fgRDone ((v sm).eval env).2.1 + fgSDone ((v sm).eval env).2.1))
      (fun p => SessPost ((v sm).eval env).2.1 p.2.2.1) ((initiateGdh2B S K pa sm bSt hasOpk x).eval env) := by
  have hRet0 : ∀ {Δ' : List PT} [Ext Γ₂ Δ'] (env' : Env Δ'), ((v sm).eval env').2.1 = ((v sm).eval env).2.1 →
      DdhStep (4 * (fgRDone ((v sm).eval env).2.1 + fgSDone ((v sm).eval env).2.1)) (fun p =>
        SessPost ((v sm).eval env).2.1 p.2.2.1)
        ((Comp.ret (.pair rNone (v sm)) : Comp pqxdhOps pqGapDhIface Δ' _).eval env') := fun _ hEq =>
    ddhStep_mono (m₁ := 0) (Nat.zero_le _) (fun _ h => h) (ddhStep_ret _ _ (by
      simpa [Expr.eval, hEq] using sessPost_refl ((v sm).eval env).2.1))
  unfold initiateGdh2B
  gdh2_sess_guards hRet0
  refine ddhStep_mono (by simp only [smFgL, v, Expr.eval, Ext.step_wk', Env.get_succ']; omega) (fun _ h => h)
    (ddhStep_bindV (m₂ := 0) _ _ _ (fgPatchC_any_step K _ _ _ _ _ _ _) fun _ hPatch => ?_)
  refine ddhStep_letV_any _ _ _ fun _ => ddhStep_letV _ _ _ <| ddhStep_letV_any _ _ _ fun _ =>
    ddhStep_bindV_zero _ _ _ (gPrim_queries_wDdhGdh _) fun _ =>
    ddhStep_bindV_zero _ _ _ (gPrim_queries_wDdhGdh _) fun _ =>
    ddhStep_letV_any _ _ _ fun _ => ddhStep_bindV_zero _ _ _ (chooseInitRandC_chal _ _ _ _) fun _ =>
    ddhStep_letV _ _ _ <| ddhStep_bindV_zero _ _ _ (gPrim_queries_wDdhGdh _) fun _ =>
    ddhStep_ret _ _ ?_
  simp only [eCaseOpt, Expr.eval]
  split <;> simpa only [SessPost, smFgL, smUpd, smMk, v, Expr.eval, Ext.step_wk', Ext.refl_wk', Env.get_zero',
    Env.get_succ'] using hPatch

private theorem acceptOpkGdh2B_ddhStep (S : Setup) (K : Nat) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    (pa : Var Γ₁ params2Ty) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy) (x : Var Γ₄ accQTy) (env : Env Δ) :
    DdhStep (4 * (fgRDone ((v sm).eval env).2.1 + fgSDone ((v sm).eval env).2.1))
      (fun p => SessPost ((v sm).eval env).2.1 p.2.2.1) ((acceptOpkGdh2B S K pa sm bSt x).eval env) := by
  have hRet0 : ∀ {Δ' : List PT} [Ext Γ₂ Δ'] (env' : Env Δ'), ((v sm).eval env').2.1 = ((v sm).eval env).2.1 →
      DdhStep (4 * (fgRDone ((v sm).eval env).2.1 + fgSDone ((v sm).eval env).2.1)) (fun p =>
        SessPost ((v sm).eval env).2.1 p.2.2.1)
        ((Comp.ret (.pair rNone (v sm)) : Comp pqxdhOps pqGapDhIface Δ' _).eval env') := fun _ hEq =>
    ddhStep_mono (m₁ := 0) (Nat.zero_le _) (fun _ h => h) (ddhStep_ret _ _ (by
      simpa [Expr.eval, hEq] using sessPost_refl ((v sm).eval env).2.1))
  unfold acceptOpkGdh2B
  refine ddhStep_ite _ _ _ _ (fun _ => hRet0 _ rfl) fun _ => ?_
  refine ddhStep_ite _ _ _ _ (fun _ => hRet0 _ rfl) fun _ => ?_
  refine ddhStep_bindV_zero _ _ _ (gPrim_queries_wDdhGdh _) fun _ => ?_
  refine ddhStep_ite _ _ _ _ (fun _ => hRet0 _ (by simp [v, Expr.eval, Ext.step_wk', Env.get_succ'])) fun _ => ?_
  refine ddhStep_caseOptV _ _ _ _ (fun _ => hRet0 _ (by simp [v, Expr.eval, Ext.step_wk',
    Env.get_succ'])) fun _ _ => ?_
  refine ddhStep_caseOptV _ _ _ _ (fun _ => hRet0 _ (by simp [v, Expr.eval, Ext.step_wk',
    Env.get_succ'])) fun _ _ => ?_
  refine ddhStep_caseOptV _ _ _ _ (fun _ => hRet0 _ (by simp [v, Expr.eval, Ext.step_wk',
    Env.get_succ'])) fun _ _ => ?_
  refine ddhStep_ite _ _ _ _ (fun _ => hRet0 _ (by simp [v, Expr.eval, Ext.step_wk', Env.get_succ'])) fun _ => ?_
  refine ddhStep_letV_any _ _ _ fun _ => ?_
  refine ddhStep_bindV_zero _ _ _ (gPrim_queries_wDdhGdh _) fun _ => ?_
  refine ddhStep_bindV_zero _ _ _ (gPrim_queries_wDdhGdh _) fun _ => ?_
  refine ddhStep_bindV_zero _ _ _ (gPrim_queries_wDdhGdh _) fun _ => ?_
  refine ddhStep_ite _ _ _ _ (fun _ => ?_) (fun _ => ?_)
  · refine ddhStep_bindV_zero _ _ _ (gPrim_queries_wDdhGdh _) fun _ => ?_
    refine ddhStep_ite _ _ _ _ (fun _ => hRet0 _ (by simp [v, Expr.eval, Ext.step_wk', Env.get_succ'])) fun _ => ?_
    refine ddhStep_caseOptV _ _ _ _ (fun _ => hRet0 _ (by simp [v, Expr.eval, Ext.step_wk',
      Env.get_succ'])) fun _ _ => ?_
    refine ddhStep_bindV_zero _ _ _ (computePosC_chal _ _ _ _) fun _ => ?_
    refine ddhStep_bindV_zero _ _ _ (computePosC_chal _ _ _ _) fun _ => ?_
    refine ddhStep_bindV_zero _ _ _ (computePosC_chal _ _ _ _) fun _ => ?_
    refine ddhStep_bindV_zero _ _ _ (computePosC_chal _ _ _ _) fun _ => ?_
    refine ddhStep_letV_any _ _ _ fun _ => ?_
    refine ddhStep_mono ?_ (fun _ h => h)
      (ddhStep_bindV (m₂ := 0) _ _ _ (fgPatchC_any_step K _ _ _ _ _ _ _) fun patchR hPatch => ?_)
    · simp only [smFgL, v, Expr.eval, Ext.step_wk', Env.get_succ']
      omega
    · dsimp only []
      apply finishAcceptGdhC_ddhStep
      simpa only [SessPost, smFgL, v, Expr.eval, Ext.step_wk', Ext.refl_wk', Env.get_zero',
        Env.get_succ'] using hPatch
  · refine ddhStep_bindV_zero _ _ _ (gPrim_queries_wDdhGdh _) fun _ => ?_
    refine ddhStep_bindV_zero _ _ _ (gPrim_queries_wDdhGdh _) fun _ => ?_
    refine ddhStep_ite _ _ _ _ (fun _ => hRet0 _ (by simp [v, Expr.eval, Ext.step_wk', Env.get_succ'])) fun _ => ?_
    refine ddhStep_caseOptV _ _ _ _ (fun _ => hRet0 _ (by simp [v, Expr.eval, Ext.step_wk',
      Env.get_succ'])) fun _ _ => ?_
    refine ddhStep_bindV_zero _ _ _ (computePosC_chal _ _ _ _) fun _ => ?_
    refine ddhStep_bindV_zero _ _ _ (computePosC_chal _ _ _ _) fun _ => ?_
    refine ddhStep_bindV_zero _ _ _ (computePosC_chal _ _ _ _) fun _ => ?_
    refine ddhStep_bindV_zero _ _ _ (mkSecretPosC_chal _) fun _ => ?_
    refine ddhStep_letV_any _ _ _ fun _ => ?_
    refine ddhStep_mono ?_ (fun _ h => h)
      (ddhStep_bindV (m₂ := 0) _ _ _ (fgPatchC_any_step K _ _ _ _ _ _ _) fun patchR hPatch => ?_)
    · simp only [smFgL, v, Expr.eval, Ext.step_wk', Env.get_succ']
      omega
    · dsimp only []
      apply finishAcceptGdhC_ddhStep
      simpa only [SessPost, smFgL, v, Expr.eval, Ext.step_wk', Ext.refl_wk', Env.get_zero',
        Env.get_succ'] using hPatch

local macro "gdh2_unfold" : tactic => `(tactic| (
  unfold gdhHandle2
  simp only [keyIndCodec, keyIndQenc, letV_eval, caseSumV, Comp.eval, v,
    Ext.step_wk', Ext.refl_wk', Env.get_zero', Env.get_succ', Expr.eval, smBase]))

private theorem gdhHandle2_ddhStep_ro (S : Setup) (K : Nat) (st : gdhState2Ty.denote) (gq : KeyIndQuery S)
    (hRo : isRoQ gq = true) :
    DdhStep (4 * fgSDone st.2.2.1) (fun p =>
      fgRDone p.2.2.2.1 ≤ fgRDone st.2.2.1 + 1 ∧ fgSDone p.2.2.2.1 = fgSDone st.2.2.1)
      ((gdhHandle2 S K).eval (.cons st (.cons ((keyIndCodec S).qenc gq) .nil))) := by
  cases gq <;> try simp [isRoQ] at hRo
  gdh2_unfold
  exact wrapSim2_ddhStep (Q := fun L' => fgRDone L' ≤ fgRDone st.2.2.1 + 1 ∧ fgSDone L' = fgSDone st.2.2.1)
    _ _ _ (KeyIndGapDh.roParsedC_ddhStep K _ _ _)

private theorem gdhHandle2_ddhStep_sess (S : Setup) (K : Nat) (st : gdhState2Ty.denote) (gq : KeyIndQuery S)
    (hSess : isSessQ gq = true) :
    DdhStep (4 * (fgRDone st.2.2.1 + fgSDone st.2.2.1))
      (fun p => let r := fgRDone st.2.2.1; let s := fgSDone st.2.2.1
        (fgRDone p.2.2.2.1 = r ∧ fgSDone p.2.2.2.1 = s) ∨ (fgRDone p.2.2.2.1 = r + 1 ∧ fgSDone p.2.2.2.1 = s) ∨
        (fgRDone p.2.2.2.1 = r ∧ fgSDone p.2.2.2.1 = s + 1))
      ((gdhHandle2 S K).eval (.cons st (.cons ((keyIndCodec S).qenc gq) .nil))) := by
  cases gq <;> try simp [isSessQ] at hSess
  all_goals
    gdh2_unfold
    refine ddhStep_mono le_rfl (fun _ hp => hp) (wrapSim2_ddhStep (Q := SessPost st.2.2.1) _ _ _ ?_)
  · exact initiateGdh2B_ddhStep S K _ _ _ true _ _
  · exact initiateGdh2B_ddhStep S K _ _ _ false _ _
  · exact acceptOpkGdh2B_ddhStep S K _ _ _ _ _
  · exact KeyIndGapDh.acceptNoOpkGdhB_ddhStep S K _ _ _ _

private theorem gdhHandle2_ddhStep_other (S : Setup) (K : Nat) (st : gdhState2Ty.denote)
    (gq : KeyIndQuery S) (hRo : isRoQ gq = false) (hSess : isSessQ gq = false) :
    DdhStep 0 (fun p => p.2.2.2.1 = st.2.2.1)
    ((gdhHandle2 S K).eval (.cons st (.cons ((keyIndCodec S).qenc gq) .nil))) := by
  cases gq <;> try (simp [isRoQ, isSessQ] at hRo hSess; done)
  all_goals gdh2_unfold
  · exact wrapSim2_ddhStep (Q := fun L' => L' = st.2.2.1) _ _ _ (initPrinGdh2B_ddhStep K _ _ _ _ _)
  · exact wrapBase2_ddhStep _ _ _ _
  · exact wrapSim2_ddhStep (Q := fun L' => L' = st.2.2.1) _ _ _ (genSpkGdh2B_ddhStep K _ _ _ _ _)
  · exact wrapSim2_ddhStep (Q := fun L' => L' = st.2.2.1) _ _ _ (genOpkGdh2B_ddhStep K _ _ _ _ _)
  · exact wrapBase2_ddhStep _ _ _ _
  · exact ddhStep_pure _ rfl
  · exact wrapBase2_ddhStep _ _ _ _
  · exact wrapSim2_ddhStep (Q := fun L' => L' = st.2.2.1) _ _ _ (registerGdhB_ddhStep _ _ _ _)
  · exact wrapBase2_ddhStep _ _ _ _

private theorem delegateFgC_sigDdhStep (S : Setup) (K : ℕ) {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (s : Var Γ₁ sig1KeyStTy) (q : Var Γ₂ keyIndQueryTy) (env : Env Δ) {m : ℕ} {Q : List fgPatchEntryTy.denote → Prop}
    (hGdh : ∀ pa : params2Ty.denote, DdhStep m (fun p => Q p.2.2.2.1)
      ((gdhHandle2 S K).eval (.cons (pa, ((v s : Expr pqxdhOps Δ sig1KeyStTy).eval env).1)
        (.cons ((v q : Expr pqxdhOps Δ keyIndQueryTy).eval env) .nil)))) :
    SigDdhStep m (fun r : S1RS.denote => Q r.2.1.2.1) ((delegateFgC S K s q).eval env) := by
  unfold delegateFgC
  rw [letV_eval]
  simp only [bindV, Comp.eval, liftGdhToSigDdh_eval, Comp.rename_eval]
  set paVal : params2Ty.denote := (pa2Zero (s1Pk (v s))).eval env
  have hEnvEq : Env.ofRename (renamePair .zero (.succ (Ext.wk q)))
      (Env.cons (t := gdhState2Ty) (((pa2Zero (s1Pk (v s))).pair (s1Fg (v s))).eval env) env) =
      Env.cons (t := gdhState2Ty) (paVal, ((v s : Expr pqxdhOps Δ sig1KeyStTy).eval env).1)
        (Env.cons (t := keyIndQueryTy) ((v q : Expr pqxdhOps Δ keyIndQueryTy).eval env) .nil) := by
    simp [Env.ofRename, renamePair, paVal, s1Fg, v, Expr.eval]
  rw [hEnvEq]
  have hStep := embedGdhSigDdh_sigDdhStep (hGdh paVal)
  refine ⟨(isQueryBoundP_bind (n := m) (m := 0) hStep.1 (fun _ _ => isQueryBoundP_pure _ _ 0)).mono (by omega),
    fun y hy => ?_⟩
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hy
  obtain ⟨r, hr, rfl⟩ := hy
  simpa [s1Upd, s1Mk, s1Fg, v, Expr.eval] using hStep.2 r hr

private theorem sig1KeyHandleC_sigDdhStep (S : Setup) (K : ℕ) (st : sig1KeyStTy.denote) (gq : KeyIndQuery S)
    {m : ℕ} {Q : List fgPatchEntryTy.denote → Prop} (hRefl : Q st.1.2.1)
    (hGdh : ∀ pa : params2Ty.denote, DdhStep m (fun p => Q p.2.2.2.1)
      ((gdhHandle2 S K).eval (.cons (pa, st.1) (.cons ((keyIndCodec S).qenc gq) .nil)))) :
    SigDdhStep m (fun r : S1RS.denote => Q r.2.1.2.1)
      ((sig1KeyHandleC S K).eval (.cons st (.cons ((keyIndCodec S).qenc gq) .nil))) := by
  unfold sig1KeyHandleC
  simp only [bindV, caseSumV, Comp.eval]
  have hPre := sig1KeyPreDispatchC_sigDdhStep S K (Γ₁ := [sig1KeyStTy, keyIndQueryTy]) (Γ₂ := [sig1KeyStTy,
    keyIndQueryTy])
    (Δ := [sig1KeyStTy, keyIndQueryTy]) .zero (.succ .zero) (.cons st (.cons ((keyIndCodec S).qenc gq) .nil))
  have hDel : ∀ u, SigDdhStep m (fun r : S1RS.denote => Q r.2.1.2.1)
      ((delegateFgC S K (Γ₁ := [sig1KeyStTy, keyIndQueryTy]) (Γ₂ := [sig1KeyStTy, keyIndQueryTy])
        (Δ := .unit :: .sum S1RS .unit :: [sig1KeyStTy, keyIndQueryTy]) .zero (.succ .zero)).eval
        (.cons u (.cons (.inr u) (.cons st (.cons ((keyIndCodec S).qenc gq) .nil))))) := fun u =>
    delegateFgC_sigDdhStep S K _ _ _ hGdh
  refine ⟨(isQueryBoundP_bind (n := 0) (m := m) hPre.1 (fun pre _ => by
    rcases pre with res | u
    · simp only [Comp.eval, v, Expr.eval]
      exact (isQueryBoundP_pure _ _ 0).mono (Nat.zero_le m)
    · exact (hDel u).1)).mono (by omega), fun y hy => ?_⟩
  simp only [mem_support_bind_iff] at hy
  obtain ⟨pre, hpre, hy⟩ := hy
  rcases pre with res | u
  · simp only [Comp.eval, v, Expr.eval, support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact (hPre.2 (.inl y) hpre y rfl).symm ▸ hRefl
  · exact (hDel u).2 y hy

private theorem simulateQ_handlerImpl_sigDdhPhi {S : Setup} {σ : PT} {α : Type}
    (fgLOf : σ.denote → List fgPatchEntryTy.denote)
    (h : Comp pqxdhOps pqSigAndDdhIface [σ, (keyIndCodec S).Q] (.prod (keyIndCodec S).R σ))
    (hStepRo : ∀ st gq, isRoQ gq = true →
      SigDdhStep (4 * fgSDone (fgLOf st)) (fun p =>
        fgRDone (fgLOf p.2) ≤ fgRDone (fgLOf st) + 1 ∧ fgSDone (fgLOf p.2) = fgSDone (fgLOf st))
        (h.eval (.cons st (.cons ((keyIndCodec S).qenc gq) .nil))))
    (hStepSess : ∀ st gq, isSessQ gq = true →
      SigDdhStep (4 * (fgRDone (fgLOf st) + fgSDone (fgLOf st)))
        (fun p => let r := fgRDone (fgLOf st); let s := fgSDone (fgLOf st)
          (fgRDone (fgLOf p.2) = r ∧ fgSDone (fgLOf p.2) = s) ∨
            (fgRDone (fgLOf p.2) = r + 1 ∧ fgSDone (fgLOf p.2) = s) ∨
          (fgRDone (fgLOf p.2) = r ∧ fgSDone (fgLOf p.2) = s + 1))
        (h.eval (.cons st (.cons ((keyIndCodec S).qenc gq) .nil))))
    (hStepOther : ∀ st gq, isRoQ gq = false → isSessQ gq = false →
      SigDdhStep 0 (fun p => fgLOf p.2 = fgLOf st) (h.eval (.cons st (.cons ((keyIndCodec S).qenc gq) .nil))))
    (oa : OracleComp (unifSpec + keyIndSpec S) α) :
    ∀ (r_rem s_rem : ℕ) (st : σ.denote),
      oa.IsQueryBoundP (_root_.ReductionDsl.onGame (G := keyIndSpec S) (fun t => isRoQ t = true)) r_rem →
      oa.IsQueryBoundP (_root_.ReductionDsl.onGame (G := keyIndSpec S) (fun t => isSessQ t = true)) s_rem →
      ((simulateQ (handlerImpl (C := keyIndCodec S) h) oa).run st).IsQueryBoundP
        (fun q => isDdhChalQuery q = true) (fgDdhPhi (fgRDone (fgLOf st)) (fgSDone (fgLOf st)) r_rem s_rem) := by
  induction oa using OracleComp.inductionOn with
  | pure _ =>
    intro _ _ _ _ _
    simp [simulateQ_pure]
  | query_bind t mx ih =>
    intro r_rem s_rem st hRo hSess
    rw [isQueryBoundP_query_bind_iff] at hRo hSess
    rw [simulateQ_query_bind, StateT.run_bind]
    rcases t with uq | gq
    · have hStep0 : (((handlerImpl (C := keyIndCodec S) h) (.inl uq)).run st).IsQueryBoundP (fun q =>
        isDdhChalQuery q = true) 0 := by
        simpa [handlerImpl] using isQueryBoundP_bind (n := 0) (m := 0) (hUSig1KeyDdh uq)
          (fun u _ => isQueryBoundP_pure (fun q : (PrimBaseSpec + sigAndDdhSpec).Domain => isDdhChalQuery q =
            true) (u, st) 0)
      refine (isQueryBoundP_bind (n := 0) (m := fgDdhPhi (fgRDone (fgLOf st)) (fgSDone (fgLOf st)) r_rem s_rem) hStep0
        fun x hx => ?_).mono (by omega)
      simp only [handlerImpl, StateT.run_lift, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hx
      obtain ⟨_, _, rfl⟩ := hx
      exact ih _ r_rem s_rem st (by simpa [_root_.ReductionDsl.onGame] using hRo.2 _) (by
        simpa [_root_.ReductionDsl.onGame] using hSess.2 _)
    · cases hR : isRoQ gq
      · cases hS : isSessQ gq
        · have hs := hStepOther st gq hR hS
          refine (isQueryBoundP_bind (n := 0) (m := fgDdhPhi (fgRDone (fgLOf st)) (fgSDone (fgLOf st)) r_rem s_rem)
            (isQueryBoundP_bind (n := 0) (m := 0) hs.1 fun p _ =>
              isQueryBoundP_pure _ ((keyIndCodec S).rdec gq p.1, p.2) 0)
            fun x hx => ?_).mono (by omega)
          simp only [handlerImpl, StateT.run_mk, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hx
          obtain ⟨p, hp, rfl⟩ := hx
          have hCont := ih ((keyIndCodec S).rdec gq p.1) r_rem s_rem p.2
            (by simpa [_root_.ReductionDsl.onGame, hR] using hRo.2 _) (by
              simpa [_root_.ReductionDsl.onGame, hS] using hSess.2 _)
          rwa [hs.2 p hp] at hCont
        · have hPos : 0 < s_rem := hSess.1.resolve_left (by simp [_root_.ReductionDsl.onGame, hS])
          obtain ⟨s', rfl⟩ : ∃ s', s_rem = s' + 1 := ⟨s_rem - 1, by omega⟩
          have hs := hStepSess st gq hS
          refine (isQueryBoundP_bind (n := 4 * (fgRDone (fgLOf st) + fgSDone (fgLOf st)))
            (m := fgDdhPhi (fgRDone (fgLOf st)) (fgSDone (fgLOf st) + 1) r_rem s')
            (isQueryBoundP_bind (n := 4 * (fgRDone (fgLOf st) + fgSDone (fgLOf st))) (m := 0) hs.1
              fun p _ => isQueryBoundP_pure _ ((keyIndCodec S).rdec gq p.1, p.2) 0)
            fun x hx => ?_).mono (by rw [fgDdhPhi_sess_step])
          simp only [handlerImpl, StateT.run_mk, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hx
          obtain ⟨p, hp, rfl⟩ := hx
          exact (ih ((keyIndCodec S).rdec gq p.1) r_rem s' p.2
            (by simpa [_root_.ReductionDsl.onGame, hR] using hRo.2 _)
            (by simpa [_root_.ReductionDsl.onGame,
              hS] using hSess.2 _)).mono (fgDdhPhi_le_sess_inc (hs.2 p hp) r_rem s')
      · have hS : isSessQ gq = false := by cases gq <;> simp_all [isRoQ, isSessQ]
        have hPos : 0 < r_rem := hRo.1.resolve_left (by simp [_root_.ReductionDsl.onGame, hR])
        obtain ⟨r', rfl⟩ : ∃ r', r_rem = r' + 1 := ⟨r_rem - 1, by omega⟩
        have hs := hStepRo st gq hR
        refine (isQueryBoundP_bind (n := 4 * fgSDone (fgLOf st))
          (m := fgDdhPhi (fgRDone (fgLOf st) + 1) (fgSDone (fgLOf st)) r' s_rem)
          (isQueryBoundP_bind (n := 4 * fgSDone (fgLOf st)) (m := 0) hs.1
            fun p _ => isQueryBoundP_pure _ ((keyIndCodec S).rdec gq p.1, p.2) 0)
          fun x hx => ?_).mono (by rw [fgDdhPhi_ro_step])
        simp only [handlerImpl, StateT.run_mk, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hx
        obtain ⟨p, hp, rfl⟩ := hx
        obtain ⟨hr_le, hs_eq⟩ := hs.2 p hp
        have hCont := ih ((keyIndCodec S).rdec gq p.1) r' s_rem p.2
          (by simpa [_root_.ReductionDsl.onGame, hR] using hRo.2 _) (by
            simpa [_root_.ReductionDsl.onGame, hS] using hSess.2 _)
        rw [hs_eq] at hCont
        exact hCont.mono (fgDdhPhi_mono hr_le le_rfl le_rfl)

private theorem sigKeyInd1KeyProg_ddhBounded_bilinear (S : Setup) (K r_max s_max : Nat)
    (A : Unit → OracleComp (unifSpec + keyIndSpec S) Bool)
    (hRo : ∀ a, (A a).IsQueryBoundP (_root_.ReductionDsl.onGame (G := keyIndSpec S) (fun t => isRoQ t = true)) r_max)
    (hSess : ∀ a,
      (A a).IsQueryBoundP (_root_.ReductionDsl.onGame (G := keyIndSpec S) (fun t => isSessQ t = true)) s_max)
    (pk : Bytes) :
    ((sigKeyInd1KeyProg S K).eval A pk).IsQueryBoundP (fun q => isDdhChalQuery q = true)
      (4 * r_max * s_max + 2 * s_max * (s_max - 1)) := by
  have hInitQ : (((sigKeyInd1KeyProg S K).init).eval (.cons pk .nil)).IsQueryBoundP (fun q =>
    isDdhChalQuery q = true) 0 := by
    have hq := Comp.queryBound_eval (fun q => isDdhChalQuery q = true)
      SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight SignalPqxdh.LegacyCosted.samplerZeroQueryWeight
      hwSig1KeyDdh hUSig1KeyDdh (sigKeyInd1KeyProg S K).init (.cons pk .nil)
    dsimp only [sigKeyInd1KeyProg, bindV, s1Prim, liftBase, sIndex, sBool, Comp.queries,
      SignalPqxdh.LegacyCosted.samplerZeroQueryWeight] at hq
    exact hq
  have hInitEmpty : ∀ as : (Ty.prod .unit sig1KeyStTy).denote,
      as ∈ support (((sigKeyInd1KeyProg S K).init).eval (.cons pk .nil)) → as.2.1.2.1 = [] := by
    intro as has
    change as ∈ support ((bindV (s1Prim (sIndex S.N_id)) fun k => bindV (s1Prim sBool) fun secb =>
      Comp.ret (.pair .unit (s1Mk (emptySimE (v secb)) (v k) (.var (.succ (.succ .zero)))
        (.nat (min K (min S.N_spk_tot S.N_recv))) .none))).eval (.cons pk .nil)) at has
    simp only [bindV, Comp.eval, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at has
    obtain ⟨_, _, _, _, rfl⟩ := has
    simp [emptySimE, smMk, Expr.eval]
  unfold CostedReduction.eval CostedReduction.impl
  refine (isQueryBoundP_bind (n := 0) (m := 4 * r_max * s_max + 2 * s_max * (s_max - 1)) hInitQ fun as has =>
    ?_).mono (by omega)
  have hSim := simulateQ_handlerImpl_sigDdhPhi (fun s : sig1KeyStTy.denote => s.1.2.1) (sig1KeyHandleC S K)
    (fun st gq hR =>
      sig1KeyHandleC_sigDdhStep (Q := fun L => fgRDone L ≤ fgRDone st.1.2.1 + 1 ∧ fgSDone L = fgSDone st.1.2.1)
      S K st gq ⟨Nat.le_succ _, rfl⟩ (fun pa => gdhHandle2_ddhStep_ro S K (pa, st.1) gq hR))
    (fun st gq hS => sig1KeyHandleC_sigDdhStep (Q := fun L => let r := fgRDone st.1.2.1; let s := fgSDone st.1.2.1
        (fgRDone L = r ∧ fgSDone L = s) ∨ (fgRDone L = r + 1 ∧ fgSDone L = s) ∨ (fgRDone L = r ∧ fgSDone L = s + 1))
      S K st gq (Or.inl ⟨rfl, rfl⟩) (fun pa => gdhHandle2_ddhStep_sess S K (pa, st.1) gq hS))
    (fun st gq hR hS => sig1KeyHandleC_sigDdhStep (Q := fun L => L = st.1.2.1) S K st gq rfl
      (fun pa => gdhHandle2_ddhStep_other S K (pa, st.1) gq hR hS))
    (A as.1) r_max s_max as.2 (hRo as.1) (hSess as.1)
  rw [hInitEmpty as has, show fgRDone [] = 0 from rfl, show fgSDone [] = 0 from rfl, fgDdhPhi_zero_done] at hSim
  refine (isQueryBoundP_bind (n := 4 * r_max * s_max + 2 * s_max * (s_max - 1)) (m := 0) hSim fun bs _ => ?_).mono (by
    omega)
  exact Comp.queryBound_eval (fun q => isDdhChalQuery q = true)
    SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight SignalPqxdh.LegacyCosted.samplerZeroQueryWeight
    hwSig1KeyDdh hUSig1KeyDdh (sigKeyInd1KeyProg S K).finish (.cons bs.2 (.cons bs.1 .nil))

private theorem sigKeyInd1KeyProg_ddhBounded_gdhQueryBudget (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (KeyIndAdversary S) b) (pk : Bytes) :
    ((sigKeyInd1KeyDslProg S b).eval (fun _ => A.1.run) pk).IsQueryBoundP
      (fun q => isDdhChalQuery q = true) (gdhQueryBudget S b) := by
  obtain ⟨hRoRaw, hSend, hRecv, hTotRaw, hOnRaw⟩ := A.2
  have hTot : A.1.run.IsQueryBoundP (_root_.ReductionDsl.isGameQuery (G := keyIndSpec S)) b.q_total := by
    convert hTotRaw using 1
    funext q
    cases q <;> [exact propext ⟨False.elim, Bool.noConfusion⟩; exact propext ⟨fun _ => rfl, fun _ => trivial⟩]
  let M_ro := min b.q_ro b.q_total
  let M_sess := min (min b.q_on b.q_total) S.N_sess_tot
  by_cases hLe : 4 * b.q_total ^ 2 ≤ 4 * M_ro * M_sess + 2 * M_sess * (M_sess - 1)
  · refine (sigKeyInd1KeyProg_ddhBounded S b.q_total b.q_total (fun _ => A.1.run) (fun _ => hTot) pk).mono ?_
    unfold gdhQueryBudget
    dsimp only
    change 4 * b.q_total * b.q_total ≤
      min (4 * b.q_total ^ 2) (4 * M_ro * M_sess + 2 * M_sess * (M_sess - 1)) + b.q_total + S.N_dh + S.N_sess_tot
    rw [Nat.min_eq_left hLe]
    nlinarith
  · have hMin : min (4 * b.q_total ^ 2) (4 * M_ro * M_sess + 2 * M_sess * (M_sess - 1)) =
      4 * M_ro * M_sess + 2 * M_sess * (M_sess - 1) :=
      Nat.min_eq_right (Nat.le_of_not_le hLe)
    have hRoOn : A.1.run.IsQueryBoundP (_root_.ReductionDsl.onGame (G := keyIndSpec S) (fun t => isRoQ t =
      true)) b.q_ro :=
      isQueryBoundP_of_imp (fun t ht => by
        rcases t with _ | gq <;> [exact ht.elim; cases gq <;> simp_all [_root_.ReductionDsl.onGame, isRoQ,
          isKeyIndRoQuery]]) hRoRaw
    have hSessOn : A.1.run.IsQueryBoundP (_root_.ReductionDsl.onGame (G := keyIndSpec S) (fun t => isSessQ t =
      true)) S.N_sess_tot :=
      isQueryBoundP_or_add (p₁ := isKeyIndSendQuery) (p₂ := isKeyIndRecvQuery)
        (fun t ht => by
          rcases t with _ | gq <;> [exact ht.elim; cases gq <;> simp_all [_root_.ReductionDsl.onGame, isSessQ,
            isKeyIndSendQuery, isKeyIndRecvQuery]]) hSend hRecv
    have hSessQOn : A.1.run.IsQueryBoundP (_root_.ReductionDsl.onGame (G := keyIndSpec S) (fun t => isSessQ t =
      true)) b.q_on :=
      isQueryBoundP_of_imp (fun t ht => by
        rcases t with _ | gq <;> [exact ht.elim; cases gq <;> simp_all [_root_.ReductionDsl.onGame, isSessQ,
          isKeyIndOnlineQuery]]) hOnRaw
    have hMinTot : ∀ (p : KeyIndQuery S → Prop) [DecidablePred p] (m : ℕ),
      A.1.run.IsQueryBoundP (_root_.ReductionDsl.onGame (G := keyIndSpec S) p) m →
        A.1.run.IsQueryBoundP (_root_.ReductionDsl.onGame (G := keyIndSpec S) p) (min m b.q_total) := fun p _ m hm =>
          by
      by_cases h1 : m ≤ b.q_total
      · simpa [Nat.min_eq_left h1] using hm
      · simpa [Nat.min_eq_right (Nat.le_of_not_le h1)] using isQueryBoundP_of_imp
          (fun t (ht : _root_.ReductionDsl.onGame (G := keyIndSpec S) p t) => by
            cases t with | inl _ => exact ht.elim | inr _ => trivial) hTot
    have hSessM : A.1.run.IsQueryBoundP (_root_.ReductionDsl.onGame (G := keyIndSpec S) (fun t => isSessQ t =
      true)) M_sess := by
      by_cases h2 : min b.q_on b.q_total ≤ S.N_sess_tot
      · simpa [M_sess, Nat.min_eq_left h2] using hMinTot _ _ hSessQOn
      · simpa [M_sess, Nat.min_eq_right (Nat.le_of_not_le h2)] using hSessOn
    refine (sigKeyInd1KeyProg_ddhBounded_bilinear S b.q_total M_ro M_sess (fun _ => A.1.run)
      (fun _ => hMinTot _ _ hRoOn) (fun _ => hSessM) pk).mono ?_
    unfold gdhQueryBudget
    dsimp only
    change 4 * M_ro * M_sess + 2 * M_sess * (M_sess - 1) ≤
      min (4 * b.q_total ^ 2) (4 * M_ro * M_sess + 2 * M_sess * (M_sess - 1)) + b.q_total + S.N_dh + S.N_sess_tot
    rw [hMin]
    omega

set_option allowUnsafeReducibility true in
attribute [local semireducible] Env.get Ext.wk
end SemanticSig1KeyDdhBound

/-- Semantic query-budget compliance (`q_sig`, `q_ddh`, `q_prim`) for `sigKeyInd1KeyDslAdv`. -/
theorem sigKeyInd1KeyDslAdv_bounded (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (KeyIndAdversary S) b) :
    (sigKeyInd1KeyDslAdv S b A).Bounded :=
  ⟨fun pk => sigKeyInd1KeyProg_sigBounded S b.q_total (fun _ => A.1.run) pk,
   fun pk => sigKeyInd1KeyProg_ddhBounded_gdhQueryBudget S b A pk,
   fun pk => sigKeyInd1KeyProg_primBounded_gdhPrimQueryBudget S b.q_total b A pk⟩

/-- Exact equality between `sigKeyInd1KeyDslAdv` and the shallow `sigReductionKeyInd1Key`, whose
    declared primitive budget is the coarser `primQueryBudget S b`. -/
theorem sigKeyInd1KeyDslAdv_eq (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (KeyIndAdversary S) b) :
    sigKeyInd1KeyDslAdv S b A =
      { sigReductionKeyInd1Key S b A with q_prim := gdhPrimQueryBudget S b } := by
  unfold sigKeyInd1KeyDslAdv sigKeyInd1KeyDslProg
  have hrun : (fun pk => (sigKeyInd1KeyProg S b.q_total).eval (fun _ => A.1.run) pk) =
      (sigReductionKeyInd1Key S b A).run := funext fun pk => sigKeyInd1KeyProg_eval_eq S b A pk
  rw [hrun]
  rfl

/-- `GapSigEufCma` advantage equality between `sigKeyInd1KeyDslAdv` and `sigReductionKeyInd1Key`. -/
theorem GapSigEufCma_sigKeyInd1KeyDslAdv (P : Primitives)
    (isValidDhTriple : Bytes → Bytes → Bytes → Bool)
    (S : Setup) (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b) :
    GapSigEufCma P isValidDhTriple (sigKeyInd1KeyDslAdv S b A) =
      GapSigEufCma P isValidDhTriple (sigReductionKeyInd1Key S b A) := by
  rw [sigKeyInd1KeyDslAdv_eq]
  rfl

end SignalPqxdh.Security.ReductionDsl.KeyInd
