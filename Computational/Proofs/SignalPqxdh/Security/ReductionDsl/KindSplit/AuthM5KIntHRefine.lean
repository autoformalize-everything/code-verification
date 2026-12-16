/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.StepSimUnder -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseHRefine -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntH -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaHRefine
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseSim
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthPrfMkHmArmsElim
meta import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthPrfMkHmArmsElim
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthPrfMkKHRefine
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthPrfHmKHRefine
public meta import Lean -- shake: keep

/-!
# Program-Level `primElimL prfHmacSpec` Refinement for `AuthM5KIntH` (`AuthM5KIntHRefine`)

Proves `ForgetSimUnder (primElimL prfHmacSpec P)` between `prfHmacM5_1KeyKindProg S b` and its
`pow8`-hoisted counterpart `prfHmacM5_1KeyKindProgH S b`, exporting:
* `prfHmacM5_1KeyKindProgH_forgetSim`
* `prfHmacM5_1KeyKindProgH_elim` (exact hypothesis required by `AuthM5WBase.authM5_int_adv_eq`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntHRefine

open OracleSpec OracleComp
open _root_.SignalPqxdh (Setup QueryBudget AuthQuery AuthAdversary BoundedAdv PrimBaseSpec
  Primitives authSpec prfHmacSpec authMaxMsgLen authMaxWireLen)
open _root_.SignalPqxdh.Costed (authCodec pqPrfHmacIface)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface hmacPrfOracle B)
open _root_.ReductionDsl (Ty Var Expr Comp Env Iface pqAtomicSig pqAtomicOps PB)
open _root_.Computational.Proofs.ReductionDsl.StepSim (bind_congr_support mem_support_simulateQ)
open _root_.Computational.Proofs.ReductionDsl.StepSimUnder (ForgetSimUnder)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (
  AtomicIface embedTy embedVal projVal projVal_embedVal embedVal_projVal tlPrfHmac aiPrfHmac
  mapComp mapComp_eval comp_queries_zero_of_zero)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (
  PT Ext v bindV letV caseOptV caseSumV
  idealAuthSessionTy idealShadowTy sendQTy recvQTy recvFinishTagTy
  liftPrimComp eval_liftPrimComp
  peIkAPk pkbIkB pkbOpkB? aNone)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac (
  hmEncPreC encPostC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfShadowRefine (
  ShElimInv ext_refl_wk get_cons_zero get_cons_succ)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfRecvShadowRefine (
  ext_step_wk)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfSendShadowRefine (shOf)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim (
  primElim0 primElimL)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  AuthKindFuels authSendQAtomicTy authRecvQAtomicTy aNoneAtomicE dispatchAuthQ)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase (
  dispatchAuthQEval dispatchAuthQ_eval_qenc)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (
  shadowArmC shadowFstC shadowInitC shadowBindC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (
  authM5StateTy RSM5 authM5AtomicTy authM5ShadowStTy
  roM5ShadowArmC roRootM5ShadowArmC syncM5ShadowRespC liftM5Comp1 liftM5PrimChal1
  m5InitPrin1KeyB m5CorruptB m5GenSpkB m5GenOpkB m5RegisterB
  preparedM5SendTy pmsIsIdeal m5PersistPreparedSendE finishAuthM5SendNoPE
  prepareAuthM5SendKC finishNonIdealSendKC finishUnifSendKC
  preparedM5RecvTy pmrTag m5RecvSchedResTy prepareAuthM5RecvKC finishAuthM5RecvKC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseSim (
  liftM5Comp1_eval liftM5PrimChal1_eval)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH (
  shA prepareAuthM5SendHC finishAuthM5SendNoPHC finishNonIdealSendHC finishUnifSendHC
  prepareAuthM5RecvHC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseHRefine (
  m5IdealS m5AtomicIdealS m5ShadowIdealS simulateQ_primElimL_liftPrimComp
  prepareAuthM5SendHC_elim finishAuthM5SendNoPHC_elim finishNonIdealSendHC_elim
  finishUnifSendHC_elim m5IdealS_m5PersistPreparedSendE prepareAuthM5RecvHC_elim
  shadowInitC_elim_lift shadowFstC_elim_lift shadowArmC_elim_lift shadowBindC_elim_lift)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaHRefine (
  recvTagIdealS m5InitPrin1KeyB_idealS m5CorruptB_idealS m5GenSpkB_idealS m5GenOpkB_idealS
  m5RegisterB_idealS roM5ShadowArmC_bind_ret_idealS roRootM5ShadowArmC_bind_ret_idealS
  syncM5ShadowRespC_bind_ret_idealS
  prepareAuthM5RecvKC_idealS finishAuthM5RecvKC_idealS)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt (
  armAStTy armSStTy armBStTy intArmStateTy intShadowStTy RSIntArm
  m5IntASendTailC m5IntSSendTailC m5IntBSendTailC
  m5IntARecvSchedC m5IntSRecvSchedC m5IntBTagChalC m5IntBRecvPreC m5IntBRecvSchedC
  m5IntSendKC m5IntRecvKC m5IntInitLegC
  prfHmacM5InitC m5IntBaseArmC m5IntSendArmC m5IntRecvArmC prfHmacM5HandleC prfHmacM5FinishC
  prfHmacM5_1KeyKindProg)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntH (
  intShadowStHTy RSIntArmH
  m5IntASendTailHC m5IntSSendTailHC m5IntBSendTailHC m5IntSendHC m5IntRecvHC
  prfHmacM5InitHC m5IntSendArmHC m5IntRecvArmHC prfHmacM5HandleHC prfHmacM5FinishHC
  prfHmacM5_1KeyKindProgH)

local macro "unfold_vhelpers" : tactic => `(tactic| (
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseSumV
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC))

/-! ## Section 1: State Lifting, `embedPrim`, and Support Helpers -/

/-- Projection of raw `idealSessions` from `intShadowStTy.denote`. -/
@[expose, reducible] def m5IntIdealS (sR : intShadowStTy.denote) :
    List idealAuthSessionTy.denote :=
  m5ShadowIdealS sR.1

/-- Canonical shadow lift `intShadowStTy.denote → intShadowStHTy.denote`. -/
@[expose, reducible] def liftM5Int (P : Primitives) (sR : intShadowStTy.denote) :
    intShadowStHTy.denote :=
  (sR, embedVal idealShadowTy (shOf P (m5IntIdealS sR)))

private theorem tlPrfHmac_unsup_zero : ∀ g, tlPrfHmac.unsupportedW g = 0 := by
  intro g; rcases g with g | g <;> rfl

private theorem embedPrim_map {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β : Type}
    (f : α → β) (oa : OracleComp PrimBaseSpec α) :
    _root_.SignalPqxdh.Security.FgGapDh.embedPrim (spec := spec) (f <$> oa) =
      f <$> _root_.SignalPqxdh.Security.FgGapDh.embedPrim (spec := spec) oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    change _root_.SignalPqxdh.Security.FgGapDh.embedPrim (spec := spec)
        (liftM (OracleSpec.query q) >>= fun u => f <$> k u) =
      f <$> (liftM (OracleSpec.query (spec := PrimBaseSpec + spec) (Sum.inl q)) >>=
        fun u => _root_.SignalPqxdh.Security.FgGapDh.embedPrim (spec := spec) (k u))
    rw [map_bind]
    change (liftM (OracleSpec.query (spec := PrimBaseSpec + spec) (Sum.inl q)) >>=
        fun u => _root_.SignalPqxdh.Security.FgGapDh.embedPrim (spec := spec) (f <$> k u)) = _
    exact bind_congr ih

private theorem mem_support_embedPrim {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}
    (oa : OracleComp PrimBaseSpec α) :
    ∀ x ∈ support (_root_.SignalPqxdh.Security.FgGapDh.embedPrim (spec := spec) oa),
      x ∈ support oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro x hx; exact hx
  | query_bind q k ih =>
    intro x hx
    change x ∈ support (liftM (OracleSpec.query (spec := PrimBaseSpec + spec) (Sum.inl q)) >>=
      fun u => _root_.SignalPqxdh.Security.FgGapDh.embedPrim (spec := spec) (k u)) at hx
    rw [mem_support_bind_iff] at hx
    obtain ⟨u, _, hxu⟩ := hx
    rw [mem_support_bind_iff]
    exact ⟨u, by simp, ih u x hxu⟩

private theorem bind_congr_support_eq {ι : Type} {T : OracleSpec.{0, 0} ι} {α β : Type}
    {oa ob : OracleComp T α} {f g : α → OracleComp T β}
    (hab : oa = ob) (hfg : ∀ x ∈ support ob, f x = g x) :
    (oa >>= f) = (ob >>= g) := by
  rw [hab]; exact bind_congr_support ob f g hfg

private theorem supp_bind_ret_eval_mem {ι : Type} {T : OracleSpec.{0, 0} ι}
    {I : Iface pqAtomicSig T} {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I Γ a) (e : Expr pqAtomicOps (a :: Γ) b) (ρ : Env Γ)
    {P : b.denote → Prop} (h : ∀ u ∈ support (c.eval ρ), P (e.eval (.cons u ρ))) :
    ∀ p ∈ support ((Comp.bind c (.ret e)).eval ρ), P p := by
  intro p hp
  rw [Comp.eval, mem_support_bind_iff] at hp
  obtain ⟨u, hu, hpu⟩ := hp
  rw [Comp.eval, mem_support_pure_iff] at hpu
  rw [hpu]
  exact h u hu

private theorem supp_ret_gen {ι : Type} {T : OracleSpec.{0, 0} ι} {I : Iface pqSig T}
    {Γ : List PT} {t : PT} {e : Expr pqxdhOps Γ t} {ρ : Env Γ} {P : t.denote → Prop}
    (h : P (e.eval ρ)) :
    ∀ x ∈ support ((Comp.ret (I := I) e).eval ρ), P x := by
  intro x hx; rw [Comp.eval, mem_support_pure_iff] at hx; rw [hx]; exact h

private theorem supp_letV_gen {ι : Type} {T : OracleSpec.{0, 0} ι} {I : Iface pqSig T}
    {Γ : List PT} {a t : PT} {e : Expr pqxdhOps Γ a}
    {k : Var (a :: Γ) a → Comp pqxdhOps I (a :: Γ) t} {ρ : Env Γ} {P : t.denote → Prop}
    (h : ∀ x ∈ support ((k .zero).eval (.cons (e.eval ρ) ρ)), P x) :
    ∀ x ∈ support ((letV e k).eval ρ), P x := by
  intro x hx
  simp only [letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.eval,
    pure_bind] at hx
  exact h x hx

private theorem supp_bindV_gen {ι : Type} {T : OracleSpec.{0, 0} ι} {I : Iface pqSig T}
    {Γ : List PT} {a t : PT} {c : Comp pqxdhOps I Γ a}
    {k : Var (a :: Γ) a → Comp pqxdhOps I (a :: Γ) t} {ρ : Env Γ} {P : t.denote → Prop}
    (h : ∀ u ∈ support (c.eval ρ), ∀ x ∈ support ((k .zero).eval (.cons u ρ)), P x) :
    ∀ x ∈ support ((bindV c k).eval ρ), P x := by
  intro x hx
  rw [bindV, Comp.eval, mem_support_bind_iff] at hx
  obtain ⟨u, hu, hxu⟩ := hx
  exact h u hu x hxu

private theorem supp_caseOptV_gen {ι : Type} {T : OracleSpec.{0, 0} ι} {I : Iface pqSig T}
    {Γ : List PT} {a t : PT} {e : Expr pqxdhOps Γ (.opt a)}
    {cN : Comp pqxdhOps I Γ t} {cS : Var (a :: Γ) a → Comp pqxdhOps I (a :: Γ) t}
    {ρ : Env Γ} {P : t.denote → Prop}
    (hN : e.eval ρ = none → ∀ x ∈ support (cN.eval ρ), P x)
    (hS : ∀ u, e.eval ρ = some u → ∀ x ∈ support ((cS .zero).eval (.cons u ρ)), P x) :
    ∀ x ∈ support ((caseOptV e cN cS).eval ρ), P x := by
  intro x hx
  rw [caseOptV, Comp.eval] at hx
  cases he : e.eval ρ with
  | none => rw [he] at hx; exact hN he x hx
  | some u => rw [he] at hx; exact hS u he x hx

private theorem projVal_prod {a b : PT} (p : (embedTy (.prod a b)).denote) :
    projVal (.prod a b) p = (projVal a p.1, projVal b p.2) := rfl

private theorem embedVal_prod {a b : PT} (p : (Ty.prod a b).denote) :
    embedVal (.prod a b) p = (embedVal a p.1, embedVal b p.2) := rfl

private theorem eval_letV {ι : Type} {T : OracleSpec.{0, 0} ι} {I : Iface pqSig T}
    {Γ : List PT} {a b : PT} (e : Expr pqxdhOps Γ a)
    (k : Var (a :: Γ) a → Comp pqxdhOps I (a :: Γ) b) (ρ : Env Γ) :
    (letV e k).eval ρ = (k .zero).eval (.cons (e.eval ρ) ρ) := by
  simp [letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.eval]

private theorem m5IntBaseArmC_idealS (S : Setup) {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5)
    (hStep : ∀ (mv : authM5StateTy.denote) (xv : arg.denote),
      ∀ r ∈ support ((step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
          (.zero : Var [authM5StateTy, .prod authM5StateTy arg] _)
          (.zero : Var [arg, authM5StateTy, .prod authM5StateTy arg] _)).eval
        (.cons xv (.cons mv (.cons (mv, xv) .nil)))),
        m5IdealS r.2 = m5IdealS mv)
    {Γ : List (Ty pqAtomicSig)} (xv : (embedTy arg).denote) (sR : intShadowStTy.denote) (ρ : Env Γ) :
    ∀ p ∈ support ((m5IntBaseArmC S step).eval (.cons xv (.cons sR ρ))),
      m5IntIdealS p.2 = m5IntIdealS sR := by
  unfold m5IntBaseArmC
  refine supp_bind_ret_eval_mem (P := fun (p : (Ty.prod (authCodec S).R intShadowStTy).denote) =>
    m5IntIdealS p.2 = m5IntIdealS sR) _ _ _ (fun u hu => ?_)
  erw [liftM5PrimChal1_eval tlPrfHmac tlPrfHmac_unsup_zero, support_map, Set.mem_image] at hu
  obtain ⟨r, hr, rfl⟩ := hu
  have hr' := mem_support_embedPrim _ r hr
  simp only [letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.eval,
    pure_bind, Expr.eval, Env.get] at hr'
  rw [projVal_prod] at hr'
  have hId := hStep (projVal authM5StateTy sR.1.1) (projVal arg xv) r hr'
  change m5IdealS (projVal authM5StateTy (embedVal RSM5 r).2) = m5IdealS (projVal authM5StateTy sR.1.1)
  rw [embedVal_prod]
  dsimp only
  rw [projVal_embedVal authM5StateTy]
  exact hId

private theorem m5IntRecvKC_idealS (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (mst : authM5StateTy.denote) (arm : intArmStateTy.denote) (x : recvQTy.denote) :
    ∀ r ∈ support ((m5IntRecvKC S F opk).eval (.cons ((mst, arm), x) .nil)),
      m5IdealS r.1.2 = m5IdealS mst := by
  unfold m5IntRecvKC
  iterate 3 apply supp_letV_gen
  apply supp_bindV_gen; intro p? hp?
  rw [eval_liftPrimComp] at hp?
  have hp?' := prepareAuthM5RecvKC_idealS false S F.K_on opk _ _ _ p? (mem_support_embedPrim _ p? hp?)
  apply supp_caseOptV_gen
  · intro _; apply supp_ret_gen; rfl
  intro p hp
  dsimp only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_zero] at hp
  subst hp
  dsimp only at hp?'
  apply supp_bindV_gen; intro schedArm _
  apply supp_letV_gen
  apply supp_bindV_gen; intro rsm hrsm
  rw [eval_liftPrimComp] at hrsm
  have hrsm' := finishAuthM5RecvKC_idealS false S F.K_on _ _ _ rsm (mem_support_embedPrim _ rsm hrsm)
  apply supp_ret_gen
  simpa only [pmrTag, v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using
    hrsm'.trans hp?'.2

/-! ## Section 2: Cross-Context Congruence (`ceAuto`) & Hoisted Send/Recv Refinements -/

section CrossCtx

open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthPrfMkHmArmsElim
  (ce_ret ce_bind ce_ite ce_caseOpt ce_caseSum ce_sample ce_query ce_findM ce_anyM ce_mapM
   ce_consumeFirstM ce_foldM ce_iter)

private theorem ceG_ret {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ₁ Γ₂ : List PT} {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂} {t : PT}
    {e₁ : Expr pqxdhOps Γ₁ t} {e₂ : Expr pqxdhOps Γ₂ t}
    (he : e₁.eval ρ₁ = e₂.eval ρ₂) :
    (Comp.ret (I := I) e₁).eval ρ₁ = (Comp.ret (I := I) e₂).eval ρ₂ := by
  simp only [Comp.eval, he]

private theorem ceG_letV {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ₁ Γ₂ : List PT} {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂} {a t : PT}
    {e₁ : Expr pqxdhOps Γ₁ a} {e₂ : Expr pqxdhOps Γ₂ a}
    {k₁ : Var (a :: Γ₁) a → Comp pqxdhOps I (a :: Γ₁) t}
    {k₂ : Var (a :: Γ₂) a → Comp pqxdhOps I (a :: Γ₂) t}
    (he : e₁.eval ρ₁ = e₂.eval ρ₂)
    (hk : ∀ x, (k₁ .zero).eval (.cons x ρ₁) = (k₂ .zero).eval (.cons x ρ₂)) :
    (letV e₁ k₁).eval ρ₁ = (letV e₂ k₂).eval ρ₂ := by
  simp only [letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.eval,
    pure_bind, he, hk]

private theorem ceG_bindV {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ₁ Γ₂ : List PT} {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂} {a t : PT}
    {c₁ : Comp pqxdhOps I Γ₁ a} {c₂ : Comp pqxdhOps I Γ₂ a}
    {k₁ : Var (a :: Γ₁) a → Comp pqxdhOps I (a :: Γ₁) t}
    {k₂ : Var (a :: Γ₂) a → Comp pqxdhOps I (a :: Γ₂) t}
    (hc : c₁.eval ρ₁ = c₂.eval ρ₂)
    (hk : ∀ x, (k₁ .zero).eval (.cons x ρ₁) = (k₂ .zero).eval (.cons x ρ₂)) :
    (bindV c₁ k₁).eval ρ₁ = (bindV c₂ k₂).eval ρ₂ := by
  simp only [bindV, Comp.eval, hc]
  exact bind_congr hk

private theorem ceG_ite {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ₁ Γ₂ : List PT} {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂} {t : PT}
    {b₁ : Expr pqxdhOps Γ₁ .bool} {b₂ : Expr pqxdhOps Γ₂ .bool}
    {c₁ d₁ : Comp pqxdhOps I Γ₁ t} {c₂ d₂ : Comp pqxdhOps I Γ₂ t}
    (hb : b₁.eval ρ₁ = b₂.eval ρ₂)
    (hc : c₁.eval ρ₁ = c₂.eval ρ₂) (hd : d₁.eval ρ₁ = d₂.eval ρ₂) :
    (Comp.ite b₁ c₁ d₁).eval ρ₁ = (Comp.ite b₂ c₂ d₂).eval ρ₂ := by
  simp only [Comp.eval, hb, hc, hd]

private theorem ceG_caseOpt {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ₁ Γ₂ : List PT} {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂} {a t : PT}
    {e₁ : Expr pqxdhOps Γ₁ (.opt a)} {e₂ : Expr pqxdhOps Γ₂ (.opt a)}
    {n₁ : Comp pqxdhOps I Γ₁ t} {n₂ : Comp pqxdhOps I Γ₂ t}
    {s₁ : Var (a :: Γ₁) a → Comp pqxdhOps I (a :: Γ₁) t}
    {s₂ : Var (a :: Γ₂) a → Comp pqxdhOps I (a :: Γ₂) t}
    (he : e₁.eval ρ₁ = e₂.eval ρ₂) (hn : n₁.eval ρ₁ = n₂.eval ρ₂)
    (hs : ∀ x, (s₁ .zero).eval (.cons x ρ₁) = (s₂ .zero).eval (.cons x ρ₂)) :
    (caseOptV e₁ n₁ s₁).eval ρ₁ = (caseOptV e₂ n₂ s₂).eval ρ₂ := by
  simp only [caseOptV, Comp.eval, he]
  cases e₂.eval ρ₂ with
  | none => exact hn
  | some x => exact hs x

private theorem ceG_caseSum {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ₁ Γ₂ : List PT} {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂} {a b t : PT}
    {e₁ : Expr pqxdhOps Γ₁ (.sum a b)} {e₂ : Expr pqxdhOps Γ₂ (.sum a b)}
    {l₁ : Var (a :: Γ₁) a → Comp pqxdhOps I (a :: Γ₁) t}
    {l₂ : Var (a :: Γ₂) a → Comp pqxdhOps I (a :: Γ₂) t}
    {r₁ : Var (b :: Γ₁) b → Comp pqxdhOps I (b :: Γ₁) t}
    {r₂ : Var (b :: Γ₂) b → Comp pqxdhOps I (b :: Γ₂) t}
    (he : e₁.eval ρ₁ = e₂.eval ρ₂)
    (hl : ∀ x, (l₁ .zero).eval (.cons x ρ₁) = (l₂ .zero).eval (.cons x ρ₂))
    (hr : ∀ x, (r₁ .zero).eval (.cons x ρ₁) = (r₂ .zero).eval (.cons x ρ₂)) :
    (caseSumV e₁ l₁ r₁).eval ρ₁ = (caseSumV e₂ l₂ r₂).eval ρ₂ := by
  simp only [caseSumV, Comp.eval, he]
  cases e₂.eval ρ₂ with
  | inl x => exact hl x
  | inr x => exact hr x

private theorem ceG_query {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ₁ Γ₂ : List PT} {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂}
    {g : I.Tag} {e₁ : Expr pqxdhOps Γ₁ (I.dom g)} {e₂ : Expr pqxdhOps Γ₂ (I.dom g)}
    (he : e₁.eval ρ₁ = e₂.eval ρ₂) :
    (Comp.query (I := I) g e₁).eval ρ₁ = (Comp.query (I := I) g e₂).eval ρ₂ := by
  simp only [Comp.eval]
  rw [he]

private theorem finishAuthM5SendNoPE_ce
    {Δ₁ Δ₂ : List PT} {ρ₁ : Env Δ₁} {ρ₂ : Env Δ₂}
    {p₁ : Expr pqxdhOps Δ₁ preparedM5SendTy} {p₂ : Expr pqxdhOps Δ₂ preparedM5SendTy}
    {mkSeed₁ ck1_1₁ : Expr pqxdhOps Δ₁ (B 32)} {mkSeed₂ ck1_1₂ : Expr pqxdhOps Δ₂ (B 32)}
    {spqrSalt₁ : Expr pqxdhOps Δ₁ (.opt (B 32))} {spqrSalt₂ : Expr pqxdhOps Δ₂ (.opt (B 32))}
    {pqMsg₁ : Expr pqxdhOps Δ₁ (B authMaxWireLen)} {pqMsg₂ : Expr pqxdhOps Δ₂ (B authMaxWireLen)}
    {mk₁ : Expr pqxdhOps Δ₁ _} {mk₂ : Expr pqxdhOps Δ₂ _}
    {ad₁ : Expr pqxdhOps Δ₁ (B 8318)} {ad₂ : Expr pqxdhOps Δ₂ (B 8318)}
    {aeadCt₁ : Expr pqxdhOps Δ₁ (B authMaxWireLen)} {aeadCt₂ : Expr pqxdhOps Δ₂ (B authMaxWireLen)}
    {msgPlain₁ : Expr pqxdhOps Δ₁ (B authMaxMsgLen)} {msgPlain₂ : Expr pqxdhOps Δ₂ (B authMaxMsgLen)}
    {mst₁ : Expr pqxdhOps Δ₁ authM5StateTy} {mst₂ : Expr pqxdhOps Δ₂ authM5StateTy}
    (hp : p₁.eval ρ₁ = p₂.eval ρ₂)
    (hms : mkSeed₁.eval ρ₁ = mkSeed₂.eval ρ₂)
    (hck : ck1_1₁.eval ρ₁ = ck1_1₂.eval ρ₂)
    (hss : spqrSalt₁.eval ρ₁ = spqrSalt₂.eval ρ₂)
    (hpq : pqMsg₁.eval ρ₁ = pqMsg₂.eval ρ₂)
    (hmk : mk₁.eval ρ₁ = mk₂.eval ρ₂)
    (had : ad₁.eval ρ₁ = ad₂.eval ρ₂)
    (hct : aeadCt₁.eval ρ₁ = aeadCt₂.eval ρ₂)
    (hmp : msgPlain₁.eval ρ₁ = msgPlain₂.eval ρ₂)
    (hm : mst₁.eval ρ₁ = mst₂.eval ρ₂) :
    (finishAuthM5SendNoPE p₁ mkSeed₁ ck1_1₁ spqrSalt₁ pqMsg₁ mk₁ ad₁ aeadCt₁ msgPlain₁ mst₁).eval ρ₁ =
      (finishAuthM5SendNoPE p₂ mkSeed₂ ck1_1₂ spqrSalt₂ pqMsg₂ mk₂ ad₂ aeadCt₂ msgPlain₂ mst₂).eval ρ₂ := by
  unfold finishAuthM5SendNoPE
  ceAuto []

private theorem m5PersistPreparedSendE_ce
    {Δ₁ Δ₂ : List PT} {ρ₁ : Env Δ₁} {ρ₂ : Env Δ₂}
    {m₁ : Expr pqxdhOps Δ₁ authM5StateTy} {m₂ : Expr pqxdhOps Δ₂ authM5StateTy}
    {p₁ : Expr pqxdhOps Δ₁ preparedM5SendTy} {p₂ : Expr pqxdhOps Δ₂ preparedM5SendTy}
    (hm : m₁.eval ρ₁ = m₂.eval ρ₂) (hp : p₁.eval ρ₁ = p₂.eval ρ₂) :
    (m5PersistPreparedSendE m₁ p₁).eval ρ₁ = (m5PersistPreparedSendE m₂ p₂).eval ρ₂ := by
  unfold m5PersistPreparedSendE; ceAuto []

set_option maxHeartbeats 600000 in
private theorem prepareAuthM5SendKC_ce (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ₁ Γ₁' Γ₂' Δ₂ : List PT}
    {idAead₁ : Expr pqxdhOps Δ₁ .bool} {idAead₂ : Expr pqxdhOps Δ₂ .bool}
    {mst₁ : Var Γ₁ authM5StateTy} {x₁ : Var Γ₂ sendQTy}
    {mst₂ : Var Γ₁' authM5StateTy} {x₂ : Var Γ₂' sendQTy}
    [Ext Γ₁ Δ₁] [Ext Γ₂ Δ₁] [Ext Γ₁' Δ₂] [Ext Γ₂' Δ₂]
    {ρ₁ : Env Δ₁} {ρ₂ : Env Δ₂}
    (hi : idAead₁.eval ρ₁ = idAead₂.eval ρ₂)
    (hm : (v mst₁).eval ρ₁ = (v mst₂).eval ρ₂)
    (hx : (v x₁).eval ρ₁ = (v x₂).eval ρ₂) :
    (prepareAuthM5SendKC false S K_on K_ro opk idAead₁ mst₁ x₁).eval ρ₁ =
      (prepareAuthM5SendKC false S K_on K_ro opk idAead₂ mst₂ x₂).eval ρ₂ := by
  cases opk
  all_goals
    unfold prepareAuthM5SendKC; unfold_vhelpers
    simp only [Bool.false_eq_true, ↓reduceIte, id]
    ceAuto []

set_option maxHeartbeats 600000 in
private theorem prepareAuthM5RecvKC_ce (S : Setup) (K_on : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ₁ Γ₁' Γ₂' Δ₂ : List PT}
    {mst₁ : Var Γ₁ authM5StateTy} {x₁ : Var Γ₂ recvQTy}
    {mst₂ : Var Γ₁' authM5StateTy} {x₂ : Var Γ₂' recvQTy}
    [Ext Γ₁ Δ₁] [Ext Γ₂ Δ₁] [Ext Γ₁' Δ₂] [Ext Γ₂' Δ₂]
    {ρ₁ : Env Δ₁} {ρ₂ : Env Δ₂}
    (hm : (v mst₁).eval ρ₁ = (v mst₂).eval ρ₂)
    (hx : (v x₁).eval ρ₁ = (v x₂).eval ρ₂) :
    (prepareAuthM5RecvKC false S K_on opk mst₁ x₁).eval ρ₁ =
      (prepareAuthM5RecvKC false S K_on opk mst₂ x₂).eval ρ₂ := by
  cases opk
  all_goals
    unfold prepareAuthM5RecvKC; unfold_vhelpers
    simp only [Bool.false_eq_true, ↓reduceIte, id]
    ceAuto []

set_option maxHeartbeats 600000 in
private theorem finishAuthM5RecvKC_ce (S : Setup) (K_on : ℕ)
    {Γ₁ Δ₁ Γ₁' Δ₂ : List PT}
    {tag₁ : Var Γ₁ recvFinishTagTy} {tag₂ : Var Γ₁' recvFinishTagTy}
    {sr₁ : Expr pqxdhOps Δ₁ m5RecvSchedResTy} {sr₂ : Expr pqxdhOps Δ₂ m5RecvSchedResTy}
    [Ext Γ₁ Δ₁] [Ext Γ₁' Δ₂] {ρ₁ : Env Δ₁} {ρ₂ : Env Δ₂}
    (ht : (v tag₁).eval ρ₁ = (v tag₂).eval ρ₂)
    (hs : sr₁.eval ρ₁ = sr₂.eval ρ₂) :
    (finishAuthM5RecvKC false S K_on tag₁ sr₁).eval ρ₁ =
      (finishAuthM5RecvKC false S K_on tag₂ sr₂).eval ρ₂ := by
  unfold finishAuthM5RecvKC; unfold_vhelpers
  simp only [Bool.false_eq_true, ↓reduceIte]
  ceAuto []

private theorem finishNonIdealSendKC_ce
    {Γ₁ Γ₂ Δ₁ Γ₁' Γ₂' Δ₂ : List PT}
    {p₁ : Var Γ₁ preparedM5SendTy} {mst₁ : Var Γ₂ authM5StateTy}
    {p₂ : Var Γ₁' preparedM5SendTy} {mst₂ : Var Γ₂' authM5StateTy}
    [Ext Γ₁ Δ₁] [Ext Γ₂ Δ₁] [Ext Γ₁' Δ₂] [Ext Γ₂' Δ₂]
    {ρ₁ : Env Δ₁} {ρ₂ : Env Δ₂}
    (hp : (v p₁).eval ρ₁ = (v p₂).eval ρ₂)
    (hm : (v mst₁).eval ρ₁ = (v mst₂).eval ρ₂) :
    (finishNonIdealSendKC p₁ mst₁).eval ρ₁ = (finishNonIdealSendKC p₂ mst₂).eval ρ₂ := by
  unfold finishNonIdealSendKC; unfold_vhelpers
  ceAuto []

private theorem hmEncPreC_ce (K_on : ℕ) {Δ₁ Δ₂ : List PT} {ρ₁ : Env Δ₁} {ρ₂ : Env Δ₂}
    {a₁ : Expr pqxdhOps Δ₁ _} {a₂ : Expr pqxdhOps Δ₂ _}
    (ha : a₁.eval ρ₁ = a₂.eval ρ₂) :
    (hmEncPreC K_on a₁).eval ρ₁ = (hmEncPreC K_on a₂).eval ρ₂ := by
  unfold hmEncPreC; unfold_vhelpers; ceAuto []

private theorem encPostC_ce (K_on : ℕ) {Δ₁ Δ₂ : List PT} {ρ₁ : Env Δ₁} {ρ₂ : Env Δ₂}
    {a₁ : Expr pqxdhOps Δ₁ _} {a₂ : Expr pqxdhOps Δ₂ _}
    (ha : a₁.eval ρ₁ = a₂.eval ρ₂) :
    (encPostC K_on a₁).eval ρ₁ = (encPostC K_on a₂).eval ρ₂ := by
  unfold encPostC; unfold_vhelpers; ceAuto []

set_option maxHeartbeats 600000 in
private theorem finishUnifSendKC_ce
    {Γ₁ Γ₂ Γ₃ Δ₁ Γ₁' Γ₂' Γ₃' Δ₂ : List PT}
    {p₁ : Var Γ₁ preparedM5SendTy} {mst₁ : Var Γ₂ authM5StateTy} {nb₁ : Var Γ₃ (.list (B 32))}
    {p₂ : Var Γ₁' preparedM5SendTy} {mst₂ : Var Γ₂' authM5StateTy} {nb₂ : Var Γ₃' (.list (B 32))}
    [Ext Γ₁ Δ₁] [Ext Γ₂ Δ₁] [Ext Γ₃ Δ₁] [Ext Γ₁' Δ₂] [Ext Γ₂' Δ₂] [Ext Γ₃' Δ₂]
    {ρ₁ : Env Δ₁} {ρ₂ : Env Δ₂}
    (hp : (v p₁).eval ρ₁ = (v p₂).eval ρ₂)
    (hm : (v mst₁).eval ρ₁ = (v mst₂).eval ρ₂)
    (hnb : (v nb₁).eval ρ₁ = (v nb₂).eval ρ₂) :
    (finishUnifSendKC p₁ mst₁ nb₁).eval ρ₁ = (finishUnifSendKC p₂ mst₂ nb₂).eval ρ₂ := by
  unfold finishUnifSendKC; unfold_vhelpers; ceAuto []

private theorem m5IntBSendTailC_ce
    {Γ₁ Γ₂ Γ₃ Δ₁ Γ₁' Γ₂' Γ₃' Δ₂ : List PT}
    {p₁ : Var Γ₁ preparedM5SendTy} {mst₁ : Var Γ₂ authM5StateTy} {bSt₁ : Var Γ₃ armBStTy}
    {p₂ : Var Γ₁' preparedM5SendTy} {mst₂ : Var Γ₂' authM5StateTy} {bSt₂ : Var Γ₃' armBStTy}
    [Ext Γ₁ Δ₁] [Ext Γ₂ Δ₁] [Ext Γ₃ Δ₁] [Ext Γ₁' Δ₂] [Ext Γ₂' Δ₂] [Ext Γ₃' Δ₂]
    {ρ₁ : Env Δ₁} {ρ₂ : Env Δ₂}
    (hp : (v p₁).eval ρ₁ = (v p₂).eval ρ₂)
    (hm : (v mst₁).eval ρ₁ = (v mst₂).eval ρ₂)
    (hb : (v bSt₁).eval ρ₁ = (v bSt₂).eval ρ₂) :
    (m5IntBSendTailC p₁ mst₁ bSt₁).eval ρ₁ = (m5IntBSendTailC p₂ mst₂ bSt₂).eval ρ₂ := by
  unfold m5IntBSendTailC
  refine ceG_letV (by ceAuto []) fun _ =>
    ceG_bindV (finishUnifSendKC_ce (by ceAuto []) (by ceAuto []) (by ceAuto [])) fun _ =>
    ceG_ret (by ceAuto [])

set_option maxHeartbeats 600000 in
private theorem m5IntARecvSchedC_ce (K_on K_ro : ℕ)
    {Γ₁ Γ₂ Γ₃ Δ₁ Γ₁' Γ₂' Γ₃' Δ₂ : List PT}
    {mst₁ : Var Γ₁ authM5StateTy} {p₁ : Var Γ₂ preparedM5RecvTy} {aSt₁ : Var Γ₃ armAStTy}
    {mst₂ : Var Γ₁' authM5StateTy} {p₂ : Var Γ₂' preparedM5RecvTy} {aSt₂ : Var Γ₃' armAStTy}
    [Ext Γ₁ Δ₁] [Ext Γ₂ Δ₁] [Ext Γ₃ Δ₁] [Ext Γ₁' Δ₂] [Ext Γ₂' Δ₂] [Ext Γ₃' Δ₂]
    {ρ₁ : Env Δ₁} {ρ₂ : Env Δ₂}
    (hm : (v mst₁).eval ρ₁ = (v mst₂).eval ρ₂)
    (hp : (v p₁).eval ρ₁ = (v p₂).eval ρ₂)
    (ha : (v aSt₁).eval ρ₁ = (v aSt₂).eval ρ₂) :
    (m5IntARecvSchedC K_on K_ro mst₁ p₁ aSt₁).eval ρ₁ =
      (m5IntARecvSchedC K_on K_ro mst₂ p₂ aSt₂).eval ρ₂ := by
  unfold m5IntARecvSchedC; unfold_vhelpers; ceAuto []

set_option maxHeartbeats 600000 in
private theorem m5IntSRecvSchedC_ce (K_on K_ro : ℕ)
    {Γ₁ Γ₂ Γ₃ Δ₁ Γ₁' Γ₂' Γ₃' Δ₂ : List PT}
    {mst₁ : Var Γ₁ authM5StateTy} {p₁ : Var Γ₂ preparedM5RecvTy} {sSt₁ : Var Γ₃ armSStTy}
    {mst₂ : Var Γ₁' authM5StateTy} {p₂ : Var Γ₂' preparedM5RecvTy} {sSt₂ : Var Γ₃' armSStTy}
    [Ext Γ₁ Δ₁] [Ext Γ₂ Δ₁] [Ext Γ₃ Δ₁] [Ext Γ₁' Δ₂] [Ext Γ₂' Δ₂] [Ext Γ₃' Δ₂]
    {ρ₁ : Env Δ₁} {ρ₂ : Env Δ₂}
    (hm : (v mst₁).eval ρ₁ = (v mst₂).eval ρ₂)
    (hp : (v p₁).eval ρ₁ = (v p₂).eval ρ₂)
    (hs : (v sSt₁).eval ρ₁ = (v sSt₂).eval ρ₂) :
    (m5IntSRecvSchedC K_on K_ro mst₁ p₁ sSt₁).eval ρ₁ =
      (m5IntSRecvSchedC K_on K_ro mst₂ p₂ sSt₂).eval ρ₂ := by
  unfold m5IntSRecvSchedC; unfold_vhelpers; ceAuto []

set_option maxHeartbeats 600000 in
private theorem m5IntBRecvPreC_ce (K_on K_ro : ℕ)
    {Γ₁ Γ₂ Γ₃ Δ₁ Γ₁' Γ₂' Γ₃' Δ₂ : List PT}
    {mst₁ : Var Γ₁ authM5StateTy} {p₁ : Var Γ₂ preparedM5RecvTy} {bSt₁ : Var Γ₃ armBStTy}
    {mst₂ : Var Γ₁' authM5StateTy} {p₂ : Var Γ₂' preparedM5RecvTy} {bSt₂ : Var Γ₃' armBStTy}
    [Ext Γ₁ Δ₁] [Ext Γ₂ Δ₁] [Ext Γ₃ Δ₁] [Ext Γ₁' Δ₂] [Ext Γ₂' Δ₂] [Ext Γ₃' Δ₂]
    {ρ₁ : Env Δ₁} {ρ₂ : Env Δ₂}
    (hm : (v mst₁).eval ρ₁ = (v mst₂).eval ρ₂)
    (hp : (v p₁).eval ρ₁ = (v p₂).eval ρ₂)
    (hb : (v bSt₁).eval ρ₁ = (v bSt₂).eval ρ₂) :
    (m5IntBRecvPreC K_on K_ro mst₁ p₁ bSt₁).eval ρ₁ =
      (m5IntBRecvPreC K_on K_ro mst₂ p₂ bSt₂).eval ρ₂ := by
  unfold m5IntBRecvPreC; unfold_vhelpers; ceAuto []

private theorem m5IntBTagChalC_ce (K_on : ℕ)
    {Γ₁ Δ₁ Γ₁' Δ₂ : List PT}
    {bSt₁ : Var Γ₁ armBStTy} {bSt₂ : Var Γ₁' armBStTy}
    {mkK₁ : Expr pqxdhOps Δ₁ _} {mkK₂ : Expr pqxdhOps Δ₂ _}
    {ad₁ : Expr pqxdhOps Δ₁ (B 8318)} {ad₂ : Expr pqxdhOps Δ₂ (B 8318)}
    {ct₁ : Expr pqxdhOps Δ₁ (B authMaxWireLen)} {ct₂ : Expr pqxdhOps Δ₂ (B authMaxWireLen)}
    [Ext Γ₁ Δ₁] [Ext Γ₁' Δ₂] {ρ₁ : Env Δ₁} {ρ₂ : Env Δ₂}
    (hb : (v bSt₁).eval ρ₁ = (v bSt₂).eval ρ₂)
    (hmk : mkK₁.eval ρ₁ = mkK₂.eval ρ₂)
    (had : ad₁.eval ρ₁ = ad₂.eval ρ₂)
    (hct : ct₁.eval ρ₁ = ct₂.eval ρ₂) :
    (m5IntBTagChalC K_on bSt₁ mkK₁ ad₁ ct₁).eval ρ₁ =
      (m5IntBTagChalC K_on bSt₂ mkK₂ ad₂ ct₂).eval ρ₂ := by
  unfold m5IntBTagChalC
  refine ceG_letV (by ceAuto []) fun _ => ceG_letV (by ceAuto []) fun _ =>
    ceG_letV (by ceAuto []) fun _ => ceG_letV (by ceAuto []) fun _ =>
    ceG_letV (by ceAuto []) fun _ => ceG_letV (by ceAuto []) fun _ =>
    ceG_letV (by ceAuto []) fun _ =>
    ceG_ite (by ceAuto [])
      (ceG_bindV (ceG_query (by ceAuto [])) fun _ => ceG_ret (by ceAuto []))
      (ceG_ret (by ceAuto []))

private theorem m5IntBRecvSchedC_ce (K_on K_ro : ℕ)
    {Γ₁ Γ₂ Γ₃ Δ₁ Γ₁' Γ₂' Γ₃' Δ₂ : List PT}
    {mst₁ : Var Γ₁ authM5StateTy} {p₁ : Var Γ₂ preparedM5RecvTy} {bSt₁ : Var Γ₃ armBStTy}
    {mst₂ : Var Γ₁' authM5StateTy} {p₂ : Var Γ₂' preparedM5RecvTy} {bSt₂ : Var Γ₃' armBStTy}
    [Ext Γ₁ Δ₁] [Ext Γ₂ Δ₁] [Ext Γ₃ Δ₁] [Ext Γ₁' Δ₂] [Ext Γ₂' Δ₂] [Ext Γ₃' Δ₂]
    {ρ₁ : Env Δ₁} {ρ₂ : Env Δ₂}
    (hm : (v mst₁).eval ρ₁ = (v mst₂).eval ρ₂)
    (hp : (v p₁).eval ρ₁ = (v p₂).eval ρ₂)
    (hb : (v bSt₁).eval ρ₁ = (v bSt₂).eval ρ₂) :
    (m5IntBRecvSchedC K_on K_ro mst₁ p₁ bSt₁).eval ρ₁ =
      (m5IntBRecvSchedC K_on K_ro mst₂ p₂ bSt₂).eval ρ₂ := by
  unfold m5IntBRecvSchedC
  refine ceG_bindV (by rw [eval_liftPrimComp, eval_liftPrimComp, m5IntBRecvPreC_ce K_on K_ro hm hp hb]) fun pre => ?_
  refine ceG_caseOpt (by ceAuto []) (ceG_ret (by ceAuto [])) fun mkK => ?_
  refine ceG_bindV ?_ fun _ => ceG_ret (by ceAuto [])
  exact m5IntBTagChalC_ce K_on
    (by simpa only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using hb)
    rfl (by ceAuto []) (by ceAuto [])

end CrossCtx

/-! ## Section 3: Hoisted 3-Arm Send and Recv `primElimL prfHmacSpec` Refinements -/

private theorem m5IntBSendTailHC_elim (P : Primitives)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy)
    (bSt : Var Γ₃ armBStTy) (sh : Var Γ₄ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] (ρ : Env Δ)
    (hSh : ShElimInv P ((v sh).eval ρ) (m5IdealS ((v mst).eval ρ))) :
    simulateQ (primElim0 P) ((m5IntBSendTailHC p mst bSt sh (Δ := Δ)).eval ρ) =
      (fun r => (r, shOf P (m5IdealS r.1.2))) <$>
        simulateQ (primElim0 P) ((m5IntBSendTailC p mst bSt (Δ := Δ)).eval ρ) := by
  unfold m5IntBSendTailHC m5IntBSendTailC; unfold_vhelpers
  simp only [Comp.eval, pure_bind, simulateQ_bind, simulateQ_pure, map_bind, map_pure]
  rw [finishUnifSendHC_elim P p mst _ sh _
    (by simpa only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using hSh)]
  rw [bind_map_left]
  rfl

private theorem elHm_ret (P : Primitives) {Γ₁ Γ₂ : List PT} {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂}
    {t₁ t₂ : PT} (f : t₂.denote → t₁.denote)
    {e₁ : Expr pqxdhOps Γ₁ t₁} {e₂ : Expr pqxdhOps Γ₂ t₂}
    (h : e₁.eval ρ₁ = f (e₂.eval ρ₂)) :
    simulateQ (primElimL hmacPrfOracle.spec P)
        ((Comp.ret (I := _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface) e₁).eval ρ₁) =
      f <$> simulateQ (primElimL hmacPrfOracle.spec P)
        ((Comp.ret (I := _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface) e₂).eval ρ₂) := by
  simp only [Comp.eval, simulateQ_pure, map_pure, h]

private theorem elHm_letV (P : Primitives) {Γ₁ Γ₂ : List PT} {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂}
    {a t₁ t₂ : PT} (f : t₂.denote → t₁.denote)
    {e₁ : Expr pqxdhOps Γ₁ a} {e₂ : Expr pqxdhOps Γ₂ a}
    {k₁ : Var (a :: Γ₁) a → Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface (a :: Γ₁) t₁}
    {k₂ : Var (a :: Γ₂) a → Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface (a :: Γ₂) t₂}
    (he : e₁.eval ρ₁ = e₂.eval ρ₂)
    (hk : ∀ x, simulateQ (primElimL hmacPrfOracle.spec P) ((k₁ .zero).eval (.cons x ρ₁)) =
      f <$> simulateQ (primElimL hmacPrfOracle.spec P) ((k₂ .zero).eval (.cons x ρ₂))) :
    simulateQ (primElimL hmacPrfOracle.spec P) ((letV e₁ k₁).eval ρ₁) =
      f <$> simulateQ (primElimL hmacPrfOracle.spec P) ((letV e₂ k₂).eval ρ₂) := by
  simp only [letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.eval,
    pure_bind, he, hk]

private theorem elHm_bindV (P : Primitives) {Γ₁ Γ₂ : List PT} {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂}
    {a t₁ t₂ : PT} (f : t₂.denote → t₁.denote)
    {c₁ : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface Γ₁ a}
    {c₂ : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface Γ₂ a}
    {k₁ : Var (a :: Γ₁) a → Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface (a :: Γ₁) t₁}
    {k₂ : Var (a :: Γ₂) a → Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface (a :: Γ₂) t₂}
    (hc : simulateQ (primElimL hmacPrfOracle.spec P) (c₁.eval ρ₁) =
      simulateQ (primElimL hmacPrfOracle.spec P) (c₂.eval ρ₂))
    (hk : ∀ x, simulateQ (primElimL hmacPrfOracle.spec P) ((k₁ .zero).eval (.cons x ρ₁)) =
      f <$> simulateQ (primElimL hmacPrfOracle.spec P) ((k₂ .zero).eval (.cons x ρ₂))) :
    simulateQ (primElimL hmacPrfOracle.spec P) ((bindV c₁ k₁).eval ρ₁) =
      f <$> simulateQ (primElimL hmacPrfOracle.spec P) ((bindV c₂ k₂).eval ρ₂) := by
  simp only [bindV, Comp.eval, simulateQ_bind, map_bind, hc]
  exact bind_congr hk

private theorem elHm_ite (P : Primitives) {Γ₁ Γ₂ : List PT} {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂}
    {t₁ t₂ : PT} (f : t₂.denote → t₁.denote)
    {b₁ : Expr pqxdhOps Γ₁ .bool} {b₂ : Expr pqxdhOps Γ₂ .bool}
    {c₁ d₁ : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface Γ₁ t₁}
    {c₂ d₂ : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface Γ₂ t₂}
    (hb : b₁.eval ρ₁ = b₂.eval ρ₂)
    (hc : simulateQ (primElimL hmacPrfOracle.spec P) (c₁.eval ρ₁) =
      f <$> simulateQ (primElimL hmacPrfOracle.spec P) (c₂.eval ρ₂))
    (hd : simulateQ (primElimL hmacPrfOracle.spec P) (d₁.eval ρ₁) =
      f <$> simulateQ (primElimL hmacPrfOracle.spec P) (d₂.eval ρ₂)) :
    simulateQ (primElimL hmacPrfOracle.spec P) ((Comp.ite b₁ c₁ d₁).eval ρ₁) =
      f <$> simulateQ (primElimL hmacPrfOracle.spec P) ((Comp.ite b₂ c₂ d₂).eval ρ₂) := by
  simp only [Comp.eval, hb]
  split <;> assumption

private theorem elHm_caseOpt (P : Primitives) {Γ₁ Γ₂ : List PT} {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂}
    {a t₁ t₂ : PT} (f : t₂.denote → t₁.denote)
    {e₁ : Expr pqxdhOps Γ₁ (.opt a)} {e₂ : Expr pqxdhOps Γ₂ (.opt a)}
    {n₁ : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface Γ₁ t₁}
    {n₂ : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface Γ₂ t₂}
    {s₁ : Var (a :: Γ₁) a → Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface (a :: Γ₁) t₁}
    {s₂ : Var (a :: Γ₂) a → Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface (a :: Γ₂) t₂}
    (he : e₁.eval ρ₁ = e₂.eval ρ₂)
    (hn : simulateQ (primElimL hmacPrfOracle.spec P) (n₁.eval ρ₁) =
      f <$> simulateQ (primElimL hmacPrfOracle.spec P) (n₂.eval ρ₂))
    (hs : ∀ x, simulateQ (primElimL hmacPrfOracle.spec P) ((s₁ .zero).eval (.cons x ρ₁)) =
      f <$> simulateQ (primElimL hmacPrfOracle.spec P) ((s₂ .zero).eval (.cons x ρ₂))) :
    simulateQ (primElimL hmacPrfOracle.spec P) ((caseOptV e₁ n₁ s₁).eval ρ₁) =
      f <$> simulateQ (primElimL hmacPrfOracle.spec P) ((caseOptV e₂ n₂ s₂).eval ρ₂) := by
  simp only [caseOptV, Comp.eval, he]
  cases e₂.eval ρ₂ with
  | none => exact hn
  | some x => exact hs x

private theorem elHm_caseSum (P : Primitives) {Γ₁ Γ₂ : List PT} {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂}
    {a b t₁ t₂ : PT} (f : t₂.denote → t₁.denote)
    {e₁ : Expr pqxdhOps Γ₁ (.sum a b)} {e₂ : Expr pqxdhOps Γ₂ (.sum a b)}
    {l₁ : Var (a :: Γ₁) a → Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface (a :: Γ₁) t₁}
    {l₂ : Var (a :: Γ₂) a → Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface (a :: Γ₂) t₂}
    {r₁ : Var (b :: Γ₁) b → Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface (b :: Γ₁) t₁}
    {r₂ : Var (b :: Γ₂) b → Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface (b :: Γ₂) t₂}
    (he : e₁.eval ρ₁ = e₂.eval ρ₂)
    (hl : ∀ x, simulateQ (primElimL hmacPrfOracle.spec P) ((l₁ .zero).eval (.cons x ρ₁)) =
      f <$> simulateQ (primElimL hmacPrfOracle.spec P) ((l₂ .zero).eval (.cons x ρ₂)))
    (hr : ∀ x, simulateQ (primElimL hmacPrfOracle.spec P) ((r₁ .zero).eval (.cons x ρ₁)) =
      f <$> simulateQ (primElimL hmacPrfOracle.spec P) ((r₂ .zero).eval (.cons x ρ₂))) :
    simulateQ (primElimL hmacPrfOracle.spec P) ((caseSumV e₁ l₁ r₁).eval ρ₁) =
      f <$> simulateQ (primElimL hmacPrfOracle.spec P) ((caseSumV e₂ l₂ r₂).eval ρ₂) := by
  simp only [caseSumV, Comp.eval, he]
  cases e₂.eval ρ₂ with
  | inl x => exact hl x
  | inr x => exact hr x

private theorem m5IntASendTailHC_elim (P : Primitives) (K_on : ℕ)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy)
    (aSt : Var Γ₃ armAStTy) (sh : Var Γ₄ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] (ρ : Env Δ)
    (hSh : ShElimInv P ((v sh).eval ρ) (m5IdealS ((v mst).eval ρ))) :
    simulateQ (primElimL hmacPrfOracle.spec P) ((m5IntASendTailHC K_on p mst aSt sh (Δ := Δ)).eval ρ) =
      (fun r => (r, shOf P (m5IdealS r.1.2))) <$>
        simulateQ (primElimL hmacPrfOracle.spec P) ((m5IntASendTailC K_on p mst aSt (Δ := Δ)).eval ρ) := by
  unfold m5IntASendTailHC m5IntASendTailC
  refine elHm_ite P _ rfl ?_ ?_
  · refine elHm_bindV P _ rfl fun mkSeed => elHm_bindV P _ rfl fun ck1_1 =>
      elHm_bindV P _ rfl fun sp? => elHm_caseOpt P _ rfl ?_ fun sp => ?_
    · refine elHm_ret P _ (Prod.ext rfl ?_)
      dsimp only [Expr.eval]
      rw [m5IdealS_m5PersistPreparedSendE]
      simpa only [ShElimInv, shOf, v, Expr.eval, ext_step_wk, ext_refl_wk,
        get_cons_succ, get_cons_zero] using hSh
    · refine elHm_letV P _ rfl fun ad => elHm_letV P _ rfl fun idx =>
        elHm_bindV P _ rfl fun ep => elHm_bindV P _ rfl fun ctSt =>
        elHm_caseOpt P _ rfl ?_ fun aeadCt => ?_
      · refine elHm_ret P _ (Prod.ext rfl ?_)
        dsimp only [Expr.eval]
        rw [m5IdealS_m5PersistPreparedSendE]
        simpa only [ShElimInv, shOf, v, Expr.eval, ext_step_wk, ext_refl_wk,
          get_cons_succ, get_cons_zero] using hSh
      · simp only [bindV, Comp.eval, simulateQ_bind, simulateQ_pure]
        rw [simulateQ_primElimL_liftPrimComp P, finishAuthM5SendNoPHC_elim P]
        · rfl
        · simpa only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using hSh
  · simp only [bindV, Comp.eval, simulateQ_bind, simulateQ_pure, map_bind, map_pure]
    rw [simulateQ_primElimL_liftPrimComp P, simulateQ_primElimL_liftPrimComp P,
      finishNonIdealSendHC_elim P p mst sh ρ hSh, embedPrim_map, bind_map_left]
    rfl

private theorem m5IntSSendTailHC_elim (P : Primitives)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy)
    (sSt : Var Γ₃ armSStTy) (sh : Var Γ₄ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] (ρ : Env Δ)
    (hSh : ShElimInv P ((v sh).eval ρ) (m5IdealS ((v mst).eval ρ))) :
    simulateQ (primElimL hmacPrfOracle.spec P) ((m5IntSSendTailHC p mst sSt sh (Δ := Δ)).eval ρ) =
      (fun r => (r, shOf P (m5IdealS r.1.2))) <$>
        simulateQ (primElimL hmacPrfOracle.spec P) ((m5IntSSendTailC p mst sSt (Δ := Δ)).eval ρ) := by
  unfold m5IntSSendTailHC m5IntSSendTailC
  refine elHm_letV P _ rfl fun nonB2' => elHm_letV P _ rfl fun sc' =>
    elHm_bindV P _ rfl fun ckP => elHm_bindV P _ rfl fun sp? =>
    elHm_caseOpt P _ rfl ?_ fun sp => elHm_letV P _ rfl fun ad =>
    elHm_ite P _ rfl ?_ ?_
  · refine elHm_ret P _ (Prod.ext rfl ?_)
    dsimp only [Expr.eval]
    rw [m5IdealS_m5PersistPreparedSendE]
    simpa only [ShElimInv, shOf, v, Expr.eval, ext_step_wk, ext_refl_wk,
      get_cons_succ, get_cons_zero] using hSh
  · refine elHm_bindV P _ rfl fun mk => elHm_bindV P _ rfl fun ct0 =>
      elHm_bindV P _ rfl fun aeadCt => ?_
    simp only [bindV, Comp.eval, simulateQ_bind, simulateQ_pure]
    rw [simulateQ_primElimL_liftPrimComp P, finishAuthM5SendNoPHC_elim P]
    · rfl
    · simpa only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using hSh
  · refine elHm_bindV P _ rfl fun mk => elHm_bindV P _ rfl fun ct => ?_
    simp only [bindV, Comp.eval, simulateQ_bind, simulateQ_pure]
    rw [simulateQ_primElimL_liftPrimComp P, finishAuthM5SendNoPHC_elim P]
    · rfl
    · simpa only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using hSh

section TailCe

private theorem m5IntASendTailC_ce (K_on : ℕ)
    {Γ₁ Γ₂ Γ₃ Δ₁ Γ₁' Γ₂' Γ₃' Δ₂ : List PT}
    {p₁ : Var Γ₁ preparedM5SendTy} {mst₁ : Var Γ₂ authM5StateTy} {aSt₁ : Var Γ₃ armAStTy}
    {p₂ : Var Γ₁' preparedM5SendTy} {mst₂ : Var Γ₂' authM5StateTy} {aSt₂ : Var Γ₃' armAStTy}
    [Ext Γ₁ Δ₁] [Ext Γ₂ Δ₁] [Ext Γ₃ Δ₁] [Ext Γ₁' Δ₂] [Ext Γ₂' Δ₂] [Ext Γ₃' Δ₂]
    {ρ₁ : Env Δ₁} {ρ₂ : Env Δ₂}
    (hp : (v p₁).eval ρ₁ = (v p₂).eval ρ₂)
    (hm : (v mst₁).eval ρ₁ = (v mst₂).eval ρ₂)
    (ha : (v aSt₁).eval ρ₁ = (v aSt₂).eval ρ₂) :
    (m5IntASendTailC K_on p₁ mst₁ aSt₁).eval ρ₁ =
      (m5IntASendTailC K_on p₂ mst₂ aSt₂).eval ρ₂ := by
  unfold m5IntASendTailC
  refine ceG_ite (by ceAuto []) ?_ ?_
  · refine ceG_bindV rfl fun _ => ceG_bindV rfl fun _ =>
      ceG_bindV (by rw [eval_liftPrimComp, eval_liftPrimComp]; exact congrArg _ (ceG_query (by ceAuto []))) fun _ =>
      ceG_caseOpt (by ceAuto [])
        (ceG_ret (by
          dsimp only [Expr.eval]
          exact Prod.ext (Prod.ext rfl (m5PersistPreparedSendE_ce
            (by simpa only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using hm)
            (by simpa only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using hp)))
            (by simpa only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using ha)))
        fun _ =>
      ceG_letV (by ceAuto []) fun _ => ceG_letV (by ceAuto []) fun _ =>
      ceG_bindV (by rw [eval_liftPrimComp, eval_liftPrimComp]; exact congrArg _ (hmEncPreC_ce K_on (by ceAuto []))) fun _ =>
      ceG_bindV (ceG_caseSum (by ceAuto []) (fun _ => ceG_ret (by ceAuto [])) fun _ =>
        ceG_bindV (ceG_caseOpt (by ceAuto []) (ceG_query (by ceAuto [])) (fun _ => ceG_ret (by ceAuto []))) fun _ =>
        by rw [eval_liftPrimComp, eval_liftPrimComp]; exact congrArg _ (encPostC_ce K_on (by ceAuto []))) fun _ =>
      ceG_caseOpt (by ceAuto [])
        (ceG_ret (by
          dsimp only [Expr.eval]
          refine Prod.ext (Prod.ext rfl (m5PersistPreparedSendE_ce
            (by simpa only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using hm)
            (by simpa only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using hp))) ?_
          dsimp only
          have ha' : ρ₁.get (Ext.wk aSt₁) = ρ₂.get (Ext.wk aSt₂) := ha
          simp only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero, ha']))
        fun _ =>
      ceG_letV (finishAuthM5SendNoPE_ce
        (by simpa only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using hp)
        rfl rfl rfl rfl rfl rfl rfl (by ceAuto [])
        (by simpa only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using hm))
        fun _ =>
      ceG_ret (by
        have hp' : ρ₁.get (Ext.wk p₁) = ρ₂.get (Ext.wk p₂) := hp
        have ha' : ρ₁.get (Ext.wk aSt₁) = ρ₂.get (Ext.wk aSt₂) := ha
        simp only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero, hp', ha'])
  · refine ceG_bindV (by rw [eval_liftPrimComp, eval_liftPrimComp, finishNonIdealSendKC_ce hp hm]) fun _ =>
      ceG_ret (by ceAuto [])

private theorem m5IntSSendTailC_ce
    {Γ₁ Γ₂ Γ₃ Δ₁ Γ₁' Γ₂' Γ₃' Δ₂ : List PT}
    {p₁ : Var Γ₁ preparedM5SendTy} {mst₁ : Var Γ₂ authM5StateTy} {sSt₁ : Var Γ₃ armSStTy}
    {p₂ : Var Γ₁' preparedM5SendTy} {mst₂ : Var Γ₂' authM5StateTy} {sSt₂ : Var Γ₃' armSStTy}
    [Ext Γ₁ Δ₁] [Ext Γ₂ Δ₁] [Ext Γ₃ Δ₁] [Ext Γ₁' Δ₂] [Ext Γ₂' Δ₂] [Ext Γ₃' Δ₂]
    {ρ₁ : Env Δ₁} {ρ₂ : Env Δ₂}
    (hp : (v p₁).eval ρ₁ = (v p₂).eval ρ₂)
    (hm : (v mst₁).eval ρ₁ = (v mst₂).eval ρ₂)
    (hs : (v sSt₁).eval ρ₁ = (v sSt₂).eval ρ₂) :
    (m5IntSSendTailC p₁ mst₁ sSt₁).eval ρ₁ =
      (m5IntSSendTailC p₂ mst₂ sSt₂).eval ρ₂ := by
  unfold m5IntSSendTailC
  refine ceG_letV (by ceAuto []) fun _ => ceG_letV (by ceAuto []) fun _ =>
    ceG_bindV (ceG_ite (by ceAuto []) rfl
      (ceG_bindV (by rw [eval_liftPrimComp, eval_liftPrimComp]; exact congrArg _ (ceG_query (by ceAuto []))) fun _ =>
       ceG_bindV (by rw [eval_liftPrimComp, eval_liftPrimComp]; exact congrArg _ (ceG_query (by ceAuto []))) fun _ =>
       ceG_ret (by ceAuto []))) fun _ =>
    ceG_bindV (by rw [eval_liftPrimComp, eval_liftPrimComp]; exact congrArg _ (ceG_query (by ceAuto []))) fun _ =>
    ceG_caseOpt (by ceAuto [])
      (ceG_ret (by
        dsimp only [Expr.eval]
        refine Prod.ext (Prod.ext rfl (m5PersistPreparedSendE_ce
          (by simpa only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using hm)
          (by simpa only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using hp))) ?_
        dsimp only
        have hs' : ρ₁.get (Ext.wk sSt₁) = ρ₂.get (Ext.wk sSt₂) := hs
        simp only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero, hs']))
      fun _ =>
    ceG_letV (by ceAuto []) fun _ =>
    ceG_ite (by ceAuto [])
      (ceG_bindV rfl fun _ =>
       ceG_bindV (by rw [eval_liftPrimComp, eval_liftPrimComp]; exact congrArg _ (ceG_query (by ceAuto []))) fun _ =>
       ceG_bindV (ceG_ite (by ceAuto []) rfl
         (ceG_ite (by ceAuto [])
           (ceG_bindV (ceG_query (by ceAuto [])) fun _ => ceG_ret (by ceAuto []))
           (ceG_ret (by ceAuto [])))) fun _ =>
       ceG_ret (by
         dsimp only [Expr.eval]
         refine Prod.ext (finishAuthM5SendNoPE_ce
           (by simpa only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using hp)
           rfl rfl rfl rfl rfl rfl rfl (by ceAuto [])
           (by simpa only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using hm)) ?_
         dsimp only
         have hs' : ρ₁.get (Ext.wk sSt₁) = ρ₂.get (Ext.wk sSt₂) := hs
         simp only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero, hs']))
      (ceG_bindV (by rw [eval_liftPrimComp, eval_liftPrimComp]; exact congrArg _ (ceG_query (by ceAuto []))) fun _ =>
       ceG_bindV (by rw [eval_liftPrimComp, eval_liftPrimComp]; exact congrArg _ (ceG_query (by ceAuto []))) fun _ =>
       ceG_ret (by
         dsimp only [Expr.eval]
         refine Prod.ext (finishAuthM5SendNoPE_ce
           (by simpa only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using hp)
           rfl rfl rfl rfl rfl rfl rfl (by ceAuto [])
           (by simpa only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using hm)) ?_
         dsimp only
         have hs' : ρ₁.get (Ext.wk sSt₁) = ρ₂.get (Ext.wk sSt₂) := hs
         simp only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero, hs']))

end TailCe

private theorem m5IntSendHC_elim (P : Primitives) (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (mst : authM5StateTy.denote) (arm : intArmStateTy.denote) (x : sendQTy.denote)
    (sh : idealShadowTy.denote) (hSh : ShElimInv P sh (m5IdealS mst)) :
    simulateQ (primElimL hmacPrfOracle.spec P)
        ((m5IntSendHC S F opk).eval (.cons (((mst, arm), x), sh) .nil)) =
      (fun r => (r, shOf P (m5IdealS r.1.2))) <$>
        simulateQ (primElimL hmacPrfOracle.spec P)
          ((m5IntSendKC S F opk).eval (.cons ((mst, arm), x) .nil)) := by
  unfold m5IntSendHC m5IntSendKC
  repeat rw [eval_letV]
  refine elHm_ite P _ (by
    simp only [Expr.eval, v, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero]
    cases opk <;> rfl) ?_ ?_
  · refine elHm_ret P _ (Prod.ext ?_ ?_)
    · refine Prod.ext (Prod.ext rfl (by
        simp only [Expr.eval, v, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero])) ?_
      cases arm with
      | inl _ => rfl
      | inr sb => cases sb <;> rfl
    · simpa only [ShElimInv, shOf, Expr.eval, v, ext_step_wk, ext_refl_wk,
        get_cons_succ, get_cons_zero] using hSh
  · refine elHm_bindV P _ ?_ fun _ => elHm_caseOpt P _ rfl ?_ fun _ =>
      elHm_caseSum P _ (by simp only [Expr.eval, v, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero]) ?_ fun _ =>
      elHm_caseSum P _ rfl ?_ ?_
    · rw [simulateQ_primElimL_liftPrimComp P, simulateQ_primElimL_liftPrimComp P,
        prepareAuthM5SendHC_elim P false S F.K_on F.K_ro]
      refine congrArg (fun c => _root_.SignalPqxdh.Security.FgGapDh.embedPrim (simulateQ (primElim0 P) c)) ?_
      exact prepareAuthM5SendKC_ce S F.K_on F.K_ro opk rfl
        (by simp only [Expr.eval, v, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero])
        (by simp only [Expr.eval, v, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero])
    · refine elHm_ret P _ (Prod.ext ?_ ?_)
      · refine Prod.ext (Prod.ext rfl (by
          simp only [Expr.eval, v, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero])) ?_
        cases arm with
        | inl _ => rfl
        | inr sb => cases sb <;> rfl
      · simpa only [ShElimInv, shOf, Expr.eval, v, ext_step_wk, ext_refl_wk,
          get_cons_succ, get_cons_zero] using hSh
    · intro aSt
      simp only [bindV, Comp.eval, simulateQ_bind, simulateQ_pure, map_bind, map_pure]
      rw [m5IntASendTailHC_elim P F.K_on]
      · rw [bind_map_left]
        refine congrArg (fun c => (simulateQ (primElimL hmacPrfOracle.spec P) c) >>=
          fun (r : RSM5.denote × armAStTy.denote) =>
            pure ((r.1, Sum.inl r.2), shOf P (m5IdealS r.1.2))) ?_
        exact m5IntASendTailC_ce F.K_on rfl
          (by simp only [Expr.eval, v, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero]) rfl
      · simpa only [Expr.eval, v, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using hSh
    · intro sSt
      simp only [bindV, Comp.eval, simulateQ_bind, simulateQ_pure, map_bind, map_pure]
      rw [m5IntSSendTailHC_elim P]
      · rw [bind_map_left]
        refine congrArg (fun c => (simulateQ (primElimL hmacPrfOracle.spec P) c) >>=
          fun (r : RSM5.denote × armSStTy.denote) =>
            pure ((r.1, Sum.inr (Sum.inl r.2)), shOf P (m5IdealS r.1.2))) ?_
        exact m5IntSSendTailC_ce rfl
          (by simp only [Expr.eval, v, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero]) rfl
      · simpa only [Expr.eval, v, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using hSh
    · intro bSt
      simp only [bindV, Comp.eval, simulateQ_bind, simulateQ_pure, map_bind, map_pure]
      rw [simulateQ_primElimL_liftPrimComp P, simulateQ_primElimL_liftPrimComp P,
        m5IntBSendTailHC_elim P]
      · rw [embedPrim_map, bind_map_left]
        refine congrArg (fun c => _root_.SignalPqxdh.Security.FgGapDh.embedPrim (simulateQ (primElim0 P) c) >>=
          fun (r : RSM5.denote × armBStTy.denote) =>
            pure ((r.1, Sum.inr (Sum.inr r.2)), shOf P (m5IdealS r.1.2))) ?_
        exact m5IntBSendTailC_ce rfl
          (by simp only [Expr.eval, v, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero]) rfl
      · simpa only [Expr.eval, v, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using hSh

private theorem m5IntRecvHC_elim (P : Primitives) (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (mst : authM5StateTy.denote) (arm : intArmStateTy.denote) (x : recvQTy.denote)
    (sh : idealShadowTy.denote) (hSh : ShElimInv P sh (m5IdealS mst)) :
    simulateQ (primElimL hmacPrfOracle.spec P)
        ((m5IntRecvHC S F opk).eval (.cons (((mst, arm), x), sh) .nil)) =
      simulateQ (primElimL hmacPrfOracle.spec P)
        ((m5IntRecvKC S F opk).eval (.cons ((mst, arm), x) .nil)) := by
  rw [← id_map (simulateQ (primElimL hmacPrfOracle.spec P) ((m5IntRecvKC S F opk).eval _))]
  unfold m5IntRecvHC m5IntRecvKC
  repeat rw [eval_letV]
  refine elHm_bindV P id ?_ fun _ => elHm_caseOpt P id rfl
    (elHm_ret P id (by simp only [Expr.eval, v, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero]; rfl))
    fun _ => elHm_bindV P id ?_ fun _ => elHm_letV P id rfl fun _ => elHm_bindV P id ?_ fun _ =>
    elHm_ret P id rfl
  · rw [simulateQ_primElimL_liftPrimComp P, simulateQ_primElimL_liftPrimComp P,
      prepareAuthM5RecvHC_elim P false S F.K_on opk _ _ _ _
        (by simpa only [Expr.eval, v, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using hSh)]
    refine congrArg (fun c => _root_.SignalPqxdh.Security.FgGapDh.embedPrim (simulateQ (primElim0 P) c)) ?_
    exact prepareAuthM5RecvKC_ce S F.K_on opk
      (by simp only [Expr.eval, v, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero])
      (by simp only [Expr.eval, v, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero])
  · simp only [caseSumV, Comp.eval, v, Expr.eval, ext_step_wk, ext_refl_wk,
      get_cons_succ, get_cons_zero]
    cases arm with
    | inl aSt =>
      simp only [bindV, Comp.eval, simulateQ_bind, simulateQ_pure]
      rw [simulateQ_primElimL_liftPrimComp P, simulateQ_primElimL_liftPrimComp P]
      refine congrArg (fun c => _root_.SignalPqxdh.Security.FgGapDh.embedPrim (simulateQ (primElim0 P) c) >>= _) ?_
      exact m5IntARecvSchedC_ce F.K_on F.K_ro
        (by simp only [Expr.eval, v, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero]) rfl rfl
    | inr sb =>
      cases sb with
      | inl sSt =>
        simp only [bindV, Comp.eval, simulateQ_bind, simulateQ_pure]
        rw [simulateQ_primElimL_liftPrimComp P, simulateQ_primElimL_liftPrimComp P]
        refine congrArg (fun c => _root_.SignalPqxdh.Security.FgGapDh.embedPrim (simulateQ (primElim0 P) c) >>= _) ?_
        exact m5IntSRecvSchedC_ce F.K_on F.K_ro
          (by simp only [Expr.eval, v, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero]) rfl rfl
      | inr bSt =>
        simp only [bindV, Comp.eval, simulateQ_bind, simulateQ_pure]
        refine congrArg (fun c => (simulateQ (primElimL hmacPrfOracle.spec P) c) >>= _) ?_
        exact m5IntBRecvSchedC_ce F.K_on F.K_ro
          (by simp only [Expr.eval, v, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero]) rfl rfl
  · rw [simulateQ_primElimL_liftPrimComp P, simulateQ_primElimL_liftPrimComp P]
    exact congrArg (fun c => _root_.SignalPqxdh.Security.FgGapDh.embedPrim (simulateQ (primElim0 P) c))
      (finishAuthM5RecvKC_ce S F.K_on rfl rfl)

/-! ## Section 4: Atomic Arm Lifts and `ForgetSimUnder` Assembly -/

attribute [local irreducible] AuthM5KBase.syncM5ShadowRespC AuthM5KBase.roM5ShadowArmC
  AuthM5KBase.roRootM5ShadowArmC AuthM5KInt.m5IntRecvKC AuthM5KInt.m5IntSendKC
  AuthM5KIntH.m5IntRecvHC AuthM5KIntH.m5IntSendHC

private theorem m5IntRoArmC_idealS (S : Setup) (cap : ℕ) (xv : (PB 192).denote)
    (sR : intShadowStTy.denote) (qv : ((authCodec S).Q).denote) :
    ∀ p ∈ support ((Comp.bind (roM5ShadowArmC aiPrfHmac false cap (.fst .v1) .v0)
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v2))))).eval
      (.cons xv (.cons sR (.cons qv .nil)))),
      m5IntIdealS p.2 = m5IntIdealS sR :=
  roM5ShadowArmC_bind_ret_idealS aiPrfHmac false cap (.fst .v1) .v0
    (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v2))) (.cons xv (.cons sR (.cons qv .nil)))
    (P := fun (p : (Ty.prod (authCodec S).R intShadowStTy).denote) =>
      m5IntIdealS p.2 = m5IntIdealS sR)
    (fun _ hw => hw)

private theorem m5IntRoRootArmC_idealS (S : Setup) (cap : ℕ) (xv : (Ty.prod (PB 32) (PB 32)).denote)
    (sR : intShadowStTy.denote) (qv : ((authCodec S).Q).denote) :
    ∀ p ∈ support ((Comp.bind (roRootM5ShadowArmC aiPrfHmac false cap (.fst .v1) .v0)
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) (AuthM5KInt.addNonB2IfSBAtomicE (.snd .v2) (.fst .v1)))))).eval
      (.cons xv (.cons sR (.cons qv .nil)))),
      m5IntIdealS p.2 = m5IntIdealS sR :=
  roRootM5ShadowArmC_bind_ret_idealS aiPrfHmac false cap (.fst .v1) .v0
    (.pair (.fst .v0) (.pair (.snd .v0) (AuthM5KInt.addNonB2IfSBAtomicE (.snd .v2) (.fst .v1))))
    (.cons xv (.cons sR (.cons qv .nil)))
    (P := fun (p : (Ty.prod (authCodec S).R intShadowStTy).denote) =>
      m5IntIdealS p.2 = m5IntIdealS sR)
    (fun _ hw => hw)

private theorem m5IntSendArmHC_elim_lift (S : Setup) (F : AuthKindFuels) (P : Primitives)
    (opk : Bool) (xv : authSendQAtomicTy.denote) (sR : intShadowStTy.denote)
    (qv : ((authCodec S).Q).denote) :
    simulateQ (primElimL hmacPrfOracle.spec P)
        ((m5IntSendArmHC S F opk).eval (.cons xv (.cons (liftM5Int P sR) (.cons qv .nil)))) =
      Prod.map id (liftM5Int P) <$>
        simulateQ (primElimL hmacPrfOracle.spec P)
          ((m5IntSendArmC S F opk).eval (.cons xv (.cons sR (.cons qv .nil)))) := by
  unfold m5IntSendArmHC m5IntSendArmC
  refine shadowBindC_elim_lift (primElimL hmacPrfOracle.spec P) P m5IntIdealS _ _ _
    (fun (r : (embedTy RSIntArm).denote) => m5AtomicIdealS r.1.2) xv sR (.cons qv .nil) ?_ ?_
  · erw [liftM5Comp1_eval tlPrfHmac tlPrfHmac_unsup_zero,
      liftM5Comp1_eval tlPrfHmac tlPrfHmac_unsup_zero,
      simulateQ_map, simulateQ_map, Functor.map_map]
    simp only [Expr.eval, Env.get, Expr.v0, Expr.v1, Expr.v2]
    rw [projVal_prod, projVal_prod, projVal_prod]
    rw [projVal_embedVal idealShadowTy]
    dsimp only
    rw [m5IntSendHC_elim P S F opk (projVal authM5StateTy sR.1.1) (projVal intArmStateTy sR.2)
      (projVal sendQTy xv) (shOf P (m5IntIdealS sR)) rfl, Functor.map_map]
    refine congrArg (fun f => f <$> _) (funext fun r => ?_)
    refine Prod.ext rfl ?_
    change embedVal idealShadowTy (shOf P (m5IdealS r.1.2)) =
      embedVal idealShadowTy
        (shOf P (m5IdealS (projVal authM5StateTy (embedVal RSIntArm r).1.2)))
    rw [embedVal_prod, embedVal_prod]
    dsimp only
    rw [projVal_embedVal authM5StateTy]
  · intro u _ q hq
    exact syncM5ShadowRespC_bind_ret_idealS F.K_cap (.fst .v0) (.snd (.fst .v2))
      (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v1)))
      (.cons u (.cons xv (.cons sR (.cons qv .nil))))
      (P := fun (q : (Ty.prod (authCodec S).R intShadowStTy).denote) =>
        m5IntIdealS q.2 = m5AtomicIdealS u.1.2)
      (fun _ hw => hw) q (mem_support_simulateQ (primElimL hmacPrfOracle.spec P) _ hq)

private theorem m5IntRecvArmHC_elim_lift (S : Setup) (F : AuthKindFuels) (P : Primitives)
    (opk : Bool) (xv : authRecvQAtomicTy.denote) (sR : intShadowStTy.denote)
    (qv : ((authCodec S).Q).denote) :
    simulateQ (primElimL hmacPrfOracle.spec P)
        ((m5IntRecvArmHC S F opk).eval (.cons xv (.cons (liftM5Int P sR) (.cons qv .nil)))) =
      Prod.map id (liftM5Int P) <$>
        simulateQ (primElimL hmacPrfOracle.spec P)
          ((m5IntRecvArmC S F opk).eval (.cons xv (.cons sR (.cons qv .nil)))) := by
  unfold m5IntRecvArmHC m5IntRecvArmC
  refine shadowBindC_elim_lift (primElimL hmacPrfOracle.spec P) P m5IntIdealS _ _ _
    (fun (r : (embedTy RSIntArm).denote) => m5AtomicIdealS r.1.2) xv sR (.cons qv .nil) ?_ ?_
  · simp only [Comp.eval, Expr.eval, Env.get, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
      simulateQ_bind, simulateQ_pure]
    erw [liftM5Comp1_eval tlPrfHmac tlPrfHmac_unsup_zero,
      liftM5Comp1_eval tlPrfHmac tlPrfHmac_unsup_zero,
      simulateQ_map, simulateQ_map, bind_map_left, Functor.map_map]
    simp only [Expr.eval, Env.get]
    rw [projVal_prod, projVal_prod, projVal_prod]
    rw [projVal_embedVal idealShadowTy]
    dsimp only
    rw [m5IntRecvHC_elim P S F opk (projVal authM5StateTy sR.1.1) (projVal intArmStateTy sR.2)
      (projVal recvQTy xv) (shOf P (m5IntIdealS sR)) rfl, map_eq_bind_pure_comp]
    refine bind_congr_support _ _ _ fun r hr => ?_
    have hr' := mem_support_simulateQ (primElimL hmacPrfOracle.spec P) _ hr
    have hId := m5IntRecvKC_idealS S F opk _ _ _ r hr'
    simp only [Function.comp_apply, m5AtomicIdealS]
    change pure (embedVal RSIntArm r, embedVal idealShadowTy (shOf P (m5IntIdealS sR))) =
      pure (embedVal RSIntArm r,
        embedVal idealShadowTy (shOf P (m5IdealS (projVal authM5StateTy (embedVal RSIntArm r).1.2))))
    rw [embedVal_prod, embedVal_prod]
    dsimp only
    rw [projVal_embedVal authM5StateTy, hId]
  · intro u _ q hq
    exact syncM5ShadowRespC_bind_ret_idealS F.K_cap (.fst .v0) (.snd (.fst .v2))
      (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v1)))
      (.cons u (.cons xv (.cons sR (.cons qv .nil))))
      (P := fun (q : (Ty.prod (authCodec S).R intShadowStTy).denote) =>
        m5IntIdealS q.2 = m5AtomicIdealS u.1.2)
      (fun _ hw => hw) q (mem_support_simulateQ (primElimL hmacPrfOracle.spec P) _ hq)

private theorem prfHmacM5InitHC_elim_lift (S : Setup) (b : QueryBudget) (P : Primitives) (x : Unit) :
    simulateQ (primElimL hmacPrfOracle.spec P) ((prfHmacM5InitHC S b).eval (.cons x .nil)) =
      Prod.map id (liftM5Int P) <$>
        simulateQ (primElimL hmacPrfOracle.spec P) ((prfHmacM5InitC S b).eval (.cons x .nil)) := by
  unfold prfHmacM5InitHC
  refine shadowInitC_elim_lift (primElimL hmacPrfOracle.spec P) P m5IntIdealS (prfHmacM5InitC S b)
    (.cons x .nil) ?_
  intro p hp
  have hp' := mem_support_simulateQ (primElimL hmacPrfOracle.spec P) _ hp
  unfold prfHmacM5InitC at hp'
  refine supp_bind_ret_eval_mem (P := fun (p : (Ty.prod .unit intShadowStTy).denote) =>
    m5IntIdealS p.2 = []) _ _ _ (fun u hu => ?_) p hp'
  change u ∈ support ((mapComp tlPrfHmac (m5IntInitLegC S b)).eval
    (_root_.Computational.Proofs.SignalPqxdh.AtomicLift.embedEnv (.cons x .nil))) at hu
  rw [mapComp_eval tlPrfHmac _ (comp_queries_zero_of_zero tlPrfHmac_unsup_zero _),
    support_map, Set.mem_image] at hu
  obtain ⟨v0, hv0, rfl⟩ := hu
  simp only [m5IntInitLegC, bindV, letV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.eval, pure_bind,
    mem_support_bind_iff, mem_support_pure_iff] at hv0
  obtain ⟨idx, _, secb, _, rfl⟩ := hv0
  simp only [Expr.eval, embedVal]
  rfl

private theorem dispatchAuthQ_eval_match {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {S : Setup} {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig}
    (qE : Expr pqAtomicOps Γ AuthCoreK.authQueryAtomicTy) (ρ : Env Γ) (t : AuthQuery S)
    (hQ : qE.eval ρ = (authCodec S).qenc t)
    (armInitPrin armCorrupt : Comp pqAtomicOps I (.nat :: Γ) out)
    (armGenSpk : Comp pqAtomicOps I (.prod .nat .nat :: Γ) out)
    (armGenOpk : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: Γ) out)
    (armSendOpk armSendNoOpk : Comp pqAtomicOps I (authSendQAtomicTy :: Γ) out)
    (armRecvOpk armRecvNoOpk : Comp pqAtomicOps I (authRecvQAtomicTy :: Γ) out)
    (armRo : Comp pqAtomicOps I (PB 192 :: Γ) out)
    (armRoRoot : Comp pqAtomicOps I (.prod (PB 32) (PB 32) :: Γ) out)
    (armRevealDh : Comp pqAtomicOps I (.unit :: Γ) out)
    (armRegister : Comp pqAtomicOps I (PB 32 :: Γ) out) :
    (dispatchAuthQ qE armInitPrin armCorrupt armGenSpk armGenOpk
      armSendOpk armSendNoOpk armRecvOpk armRecvNoOpk
      armRo armRoRoot armRevealDh armRegister).eval ρ =
    match t with
    | .initPrin u => armInitPrin.eval (.cons u.val ρ)
    | .corruptIK u => armCorrupt.eval (.cons u.val ρ)
    | .genSPK u j => armGenSpk.eval (.cons (u.val, j.val) ρ)
    | .genOPK k j o => armGenOpk.eval (.cons (k.val, (j.val, o.val)) ρ)
    | .sendOPK u i bu m0 m1 => armSendOpk.eval (.cons (u.val, (i.val, (_root_.ReductionDsl.bundleV bu, (m0, m1)))) ρ)
    | .sendNoOPK u i bu m0 m1 => armSendNoOpk.eval (.cons (u.val, (i.val, (_root_.ReductionDsl.bundleV bu, (m0, m1)))) ρ)
    | .recvOPK k j o msg => armRecvOpk.eval (.cons (k.val, (j.val, (o.val, _root_.SignalPqxdh.Costed.preKeyMsgV msg))) ρ)
    | .recvNoOPK k j l msg => armRecvNoOpk.eval (.cons (k.val, (j.val, (l.val, _root_.SignalPqxdh.Costed.preKeyMsgV msg))) ρ)
    | .roQuery sec => armRo.eval (.cons sec ρ)
    | .roRootQuery rk dh => armRoRoot.eval (.cons (rk, dh) ρ)
    | .revealDhSecrets => armRevealDh.eval (.cons () ρ)
    | .registerKey sk => armRegister.eval (.cons sk ρ) := by
  rw [dispatchAuthQ_eval_qenc qE ρ t hQ]
  cases t <;> rfl

private theorem m5IntBaseArmC_shadow_elim_lift (S : Setup) (P : Primitives) {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5)
    (hStep : ∀ (mv : authM5StateTy.denote) (xv : arg.denote),
      ∀ r ∈ support ((step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
          (.zero : Var [authM5StateTy, .prod authM5StateTy arg] _)
          (.zero : Var [arg, authM5StateTy, .prod authM5StateTy arg] _)).eval
        (.cons xv (.cons mv (.cons (mv, xv) .nil)))),
        m5IdealS r.2 = m5IdealS mv)
    (xv : (embedTy arg).denote) (sR : intShadowStTy.denote) (qv : ((authCodec S).Q).denote) :
    simulateQ (primElimL hmacPrfOracle.spec P)
        ((shadowArmC (m5IntBaseArmC S step)).eval (.cons xv (.cons (liftM5Int P sR) (.cons qv .nil)))) =
      Prod.map id (liftM5Int P) <$>
        simulateQ (primElimL hmacPrfOracle.spec P)
          ((m5IntBaseArmC S step).eval (.cons xv (.cons sR (.cons qv .nil)))) :=
  shadowArmC_elim_lift (primElimL hmacPrfOracle.spec P) P m5IntIdealS (m5IntBaseArmC S step)
    xv sR (.cons qv .nil)
    fun p hp => m5IntBaseArmC_idealS S step hStep xv sR (.cons qv .nil) p
      (mem_support_simulateQ (primElimL hmacPrfOracle.spec P) _ hp)

private theorem prfHmacM5HandleHC_elim_lift (S : Setup) (F : AuthKindFuels) (P : Primitives)
    (sR : intShadowStTy.denote) (t : AuthQuery S) :
    simulateQ (primElimL hmacPrfOracle.spec P)
        ((prfHmacM5HandleHC S F).eval (.cons (liftM5Int P sR) (.cons ((authCodec S).qenc t) .nil))) =
      Prod.map id (liftM5Int P) <$>
        simulateQ (primElimL hmacPrfOracle.spec P)
          ((prfHmacM5HandleC S F).eval (.cons sR (.cons ((authCodec S).qenc t) .nil))) := by
  dsimp only [prfHmacM5HandleHC, prfHmacM5HandleC]
  erw [dispatchAuthQ_eval_match _ _ t rfl, dispatchAuthQ_eval_match _ _ t rfl]
  cases t with
  | initPrin u =>
    dsimp only
    with_reducible
      refine m5IntBaseArmC_shadow_elim_lift S P (arg := .nat)
        (fun mst u => m5InitPrin1KeyB false F.K_on mst u) ?_ u.val sR _
    intro mv xv r hr
    simpa only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using
      m5InitPrin1KeyB_idealS false F.K_on (Δ := [.nat, authM5StateTy, .prod authM5StateTy .nat])
        (.zero : Var [authM5StateTy, .prod authM5StateTy .nat] _)
        (.zero : Var [.nat, authM5StateTy, .prod authM5StateTy .nat] _)
        (.cons xv (.cons mv (.cons (t := .prod authM5StateTy .nat) (mv, xv) .nil))) r hr
  | corruptIK u =>
    dsimp only
    with_reducible
      refine m5IntBaseArmC_shadow_elim_lift S P (arg := .nat)
        (fun mst u => m5CorruptB false F.K_on mst u) ?_ u.val sR _
    intro mv xv r hr
    simpa only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using
      m5CorruptB_idealS false F.K_on (Δ := [.nat, authM5StateTy, .prod authM5StateTy .nat])
        (.zero : Var [authM5StateTy, .prod authM5StateTy .nat] _)
        (.zero : Var [.nat, authM5StateTy, .prod authM5StateTy .nat] _)
        (.cons xv (.cons mv (.cons (t := .prod authM5StateTy .nat) (mv, xv) .nil))) r hr
  | genSPK u j =>
    dsimp only
    with_reducible
      refine m5IntBaseArmC_shadow_elim_lift S P (arg := .prod .nat .nat)
        (fun mst x => m5GenSpkB false F.K_on mst x) ?_ (u.val, j.val) sR _
    intro mv xv r hr
    simpa only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using
      m5GenSpkB_idealS false F.K_on (Δ := [.prod .nat .nat, authM5StateTy, .prod authM5StateTy (.prod .nat .nat)])
        (.zero : Var [authM5StateTy, .prod authM5StateTy _] _)
        (.zero : Var [_, authM5StateTy, .prod authM5StateTy _] _)
        (.cons xv (.cons mv (.cons (t := .prod authM5StateTy (.prod .nat .nat)) (mv, xv) .nil))) r hr
  | genOPK k j o =>
    dsimp only
    with_reducible
      refine m5IntBaseArmC_shadow_elim_lift S P (arg := .prod .nat (.prod .nat .nat))
        (fun mst x => m5GenOpkB false F.K_on mst x) ?_ (k.val, (j.val, o.val)) sR _
    intro mv xv r hr
    simpa only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using
      m5GenOpkB_idealS false F.K_on
        (Δ := [.prod .nat (.prod .nat .nat), authM5StateTy, .prod authM5StateTy (.prod .nat (.prod .nat .nat))])
        (.zero : Var [authM5StateTy, .prod authM5StateTy _] _)
        (.zero : Var [_, authM5StateTy, .prod authM5StateTy _] _)
        (.cons xv (.cons mv (.cons (t := .prod authM5StateTy (.prod .nat (.prod .nat .nat))) (mv, xv) .nil))) r hr
  | sendOPK u i bu m0 m1 =>
    dsimp only
    with_reducible exact m5IntSendArmHC_elim_lift S F P true _ sR _
  | sendNoOPK u i bu m0 m1 =>
    dsimp only
    with_reducible exact m5IntSendArmHC_elim_lift S F P false _ sR _
  | recvOPK k j o msg =>
    dsimp only
    with_reducible exact m5IntRecvArmHC_elim_lift S F P true _ sR _
  | recvNoOPK k j l msg =>
    dsimp only
    with_reducible exact m5IntRecvArmHC_elim_lift S F P false _ sR _
  | roQuery sec =>
    dsimp only
    refine shadowArmC_elim_lift (primElimL hmacPrfOracle.spec P) P m5IntIdealS _ _ sR _ ?_
    intro p hp
    exact m5IntRoArmC_idealS S F.K_cap sec sR _ p
      (mem_support_simulateQ (primElimL hmacPrfOracle.spec P) _ hp)
  | roRootQuery rk dh =>
    dsimp only
    refine shadowArmC_elim_lift (primElimL hmacPrfOracle.spec P) P m5IntIdealS _ _ sR _ ?_
    intro p hp
    exact m5IntRoRootArmC_idealS S F.K_cap (rk, dh) sR _ p
      (mem_support_simulateQ (primElimL hmacPrfOracle.spec P) _ hp)
  | revealDhSecrets =>
    dsimp only
    simp only [Comp.eval, Expr.eval, Env.get, Expr.v1]; rfl
  | registerKey sk =>
    dsimp only
    with_reducible
      refine m5IntBaseArmC_shadow_elim_lift S P (arg := B 32)
        (fun mst sk => m5RegisterB false mst sk) ?_ sk sR _
    intro mv xv r hr
    simpa only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using
      m5RegisterB_idealS false (Δ := [B 32, authM5StateTy, .prod authM5StateTy (B 32)])
        (.zero : Var [authM5StateTy, .prod authM5StateTy _] _)
        (.zero : Var [_, authM5StateTy, .prod authM5StateTy _] _)
        (.cons xv (.cons mv (.cons (t := .prod authM5StateTy (B 32)) (mv, xv) .nil))) r hr

/-- One-stage `ForgetSimUnder (primElimL hmacPrfOracle.spec P)` witness from `prfHmacM5_1KeyKindProg S b`
to `prfHmacM5_1KeyKindProgH S b` via `forget := liftM5Int P`. -/
theorem prfHmacM5_1KeyKindProgH_forgetSim (S : Setup) (b : QueryBudget) (P : Primitives) :
    ForgetSimUnder (primElimL hmacPrfOracle.spec P)
      (prfHmacM5_1KeyKindProg S b)
      (prfHmacM5_1KeyKindProgH S b)
      (liftM5Int P) (m := 0) (fun _ _ => False) (fun _ => 0) () (fun _ _ => True) where
  hInit :=
    ⟨by rw [simulateQ_map]; exact (prfHmacM5InitHC_elim_lift S b P ()).symm, fun _ _ => trivial⟩
  hHandle _ sR t _ _ _ :=
    ⟨by rw [simulateQ_map]; exact (prfHmacM5HandleHC_elim_lift S (AuthKindFuels.ofBudget S b) P sR t).symm, fun _ _ => trivial⟩
  hFinish _ sR bOut _ _ := by
    dsimp only [prfHmacM5_1KeyKindProg, prfHmacM5_1KeyKindProgH, prfHmacM5FinishHC]
    exact (shadowFstC_elim_lift (primElimL hmacPrfOracle.spec P) (prfHmacM5FinishC _) sR _ (.cons bOut .nil)).symm

/-- Exact `primElimL prfHmacSpec P` equality between `prfHmacM5_1KeyKindProgH S b` and
`prfHmacM5_1KeyKindProg S b`, matching `AuthM5WBase.authM5_int_adv_eq`. -/
theorem prfHmacM5_1KeyKindProgH_elim (S : Setup) (b : QueryBudget) (P : Primitives)
    (A : BoundedAdv (AuthAdversary S) b) :
    simulateQ (primElimL prfHmacSpec P)
        ((prfHmacM5_1KeyKindProgH S b).eval (fun _ => A.1.run) ()) =
      simulateQ (primElimL prfHmacSpec P)
        ((prfHmacM5_1KeyKindProg S b).eval (fun _ => A.1.run) ()) :=
  ((prfHmacM5_1KeyKindProgH_forgetSim S b P).eval_eq (primElimL hmacPrfOracle.spec P)
    (fun _ => A.1.run) (fun _ j => Fin.elim0 j)).symm

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntHRefine
