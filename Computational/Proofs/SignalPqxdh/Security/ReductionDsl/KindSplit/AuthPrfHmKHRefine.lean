/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.StepSimUnderPhi -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfShadowRefine -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArms -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfSendShadowRefine
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimPrfBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthPrfMkHmArmsElim
meta import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthPrfMkHmArmsElim
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthPrfMkKHRefine
public meta import Lean -- shake: keep

/-!
# Program-Level Elimination Refinement for Hoisted One-Key `Auth` `PrfHmac` (E8 lane A1)

Establishes `ForgetSimUnderPhi` and program-level `primElimL` / challenger-experiment equalities
between `AuthCoreKArmsH.prfHmac1KeyKindProgH` and `AuthCoreKArms.prfHmac1KeyKindProg`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthPrfHmKHRefine

open OracleSpec OracleComp
open _root_.ReductionDsl (Ty Var Env Expr Comp pqAtomicSig pqAtomicOps)
open Computational.Proofs.ReductionDsl.StepSim (mem_support_simulateQ bind_congr_support)
open Computational.Proofs.ReductionDsl.StepSimUnder (simulateQ_simulateQ_of_absorb)
open Computational.Proofs.ReductionDsl.StepSimUnderPhi (ForgetSimUnderPhi)
open Computational.Proofs.SignalPqxdh.AtomicLift
  (embedTy embedVal projVal embedVal_projVal projVal_embedVal embedEnv
   mapComp mapComp_eval compRename_eval comp_queries_zero_of_zero aiPrfHmac tlPrfHmac authQenc_eq)
open _root_.SignalPqxdh
  (Primitives PrimQuery Setup QueryBudget AuthQuery authSpec prfHmacSpec PrimBaseSpec
   PrfHmacAdv prfHmacExp PrfHmac authMaxMsgLen authMaxWireLen)
open _root_.SignalPqxdh.Costed (authCodec)
open _root_.SignalPqxdh.LegacyCosted
  (pqSig pqxdhOps pqPrimIface B U32 hmacPrfOracle)
open _root_.SignalPqxdh.Security.FgGapDh (embedPrim)
open _root_.SignalPqxdh.Security.ReductionDsl (HoldsOnLeaves)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf
  (Ext PT v letV bindV caseOptV caseSumV letV_eval bindV_eval caseOptV_eval
   eCaseOpt eMap nat3Eq aNone liftPrimComp
   idealAuthSessionTy idealShadowTy authStateTy preKeyBundleTy principalEntryTy
   authHybridStateTy authHybridStateFixedTy authMkSaltCacheTy sendQTy recvQTy authRespTy RSF
   ahsBase ahsIdealSessions ahsUpd ahsMk
   ahsfHybrid ahsfRecvCount ahsfMkSaltCache ahsfUpd ahsfMk ahsfMkSlots
   stUpd oeUpd asOpkEntries asUsedRecvOPK asUsedRecvNoOPK
   emptyAuthHybridStFixedE emptyAuthHybridStE checkBundleProvenanceExactC)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthAead (spkHonIdealFromPeerC)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac
  (muKeyIdTy muStTy encContTy intPrepTy intFinArgsTy hmSendContTy hmRecvDataTy
   schedPrepArgsTy schedFinArgsTy schedArgsTy schedOutTy hmResTy hmPreTy hmPreHTy hmStTy
   queryHmacEval hmContX0E hmKeyIdC encPostC hmEncPreIdC hmForgeIdC forgeRetIdC
   finishIntC hmSendTailC hmRecvPrepC hmSchedFinC hmPostC hmPostHC finErasedE hmInitC hmInitCK emptyMuE)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfShadowRefine (ShElimInv p8e)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfSendShadowRefine
  (shOf withShH withShP hmPost_elim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim
  (primElim0 primElimL absorb_primBaseImpl_liftTarget_add)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH
  (shadowInitC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK
  (AuthKindFuels roBothAvlTy
   initPrin1KeyFixedKB corruptFixedKB genSpkFixedKB genOpkFixedKB registerFixedKB
   dispatchAuthQ)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase
  (dispatchAuthQEval dispatchAuthQ_eval_qenc)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimPrfBase
  (AllLeaves_mem_support allLeaves_of_holdsOnLeaves mem_support_liftPrimComp)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthPrfMkHmArmsElim
  (ckx_step_wk ckx_refl_wk ckx_get_succ ckx_get_zero
   ce_ret ce_bind ce_ite ce_caseOpt ce_caseSum ce_findM ce_anyM ce_mapM ce_iter
   ce_consumeFirstM ce_foldM ce_query ce_sample
   ee_pair ee_fst ee_snd ee_inl ee_inr ee_some ee_not ee_len ee_tconst
   ee_mulK ee_divK ee_modK ee_and ee_add ee_sub ee_lt ee_eqN ee_cons ee_take
   ee_appendL ee_tget ee_ite ee_tset ee_caseOpt ee_caseSum ee_letE
   ee_findB ee_anyB ee_mapB ee_foldrB ee_op
   findHonestC_ce isAdvRegC_ce isGameSpkC_ce isGameOpkC_ce koskBundleOkC_ce
   resolveSigPkC_ce checkBundleSpkHonIdealC_ce hkdfRoC_ce rootRoC_ce
   finishAuthHybridSendC_ce koskSenderOkC_ce matchSentOPKC_ce matchSentNoOPKC_ce
   matchIdealAuthHandshakeC_ce
   HstDecIdealEq hmRecvPrep_idealS withShK hmSend_elim hmRecv_elim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthPrfMkKHRefine
  (shadowInitC_eval shadowFstC_eval shadowArmC_sim
   shadowBindC_sync_sendQ shadowBindC_sync_recvQ
   embedPrim_map mem_support_embedPrim simulateQ_liftPrimComp
   projVal_pair embedVal_fst embedVal_snd
   bind_eq_bind_support comp_ret_eval caseSumV_eval mem_support_bind_ret
   IdealList hl_letV' hl_letV_eq' hl_bindV' hl_bindV_leaves hl_ite'
   hl_caseOptV' hl_caseOptV_eq hl_caseSumV' hl_ret'
   dispatchAuthQEval_initPrin dispatchAuthQEval_corruptIK
   dispatchAuthQEval_genSPK dispatchAuthQEval_genOPK
   dispatchAuthQEval_sendOPK dispatchAuthQEval_sendNoOPK
   dispatchAuthQEval_recvOPK dispatchAuthQEval_recvNoOPK
   dispatchAuthQEval_roQuery dispatchAuthQEval_roRootQuery
   dispatchAuthQEval_revealDhSecrets dispatchAuthQEval_registerKey
   forgetSim_dispatchAuthQ
   initPrin1KeyFixedKB_idealS corruptFixedKB_idealS genSpkFixedKB_idealS
   genOpkFixedKB_idealS registerFixedKB_idealS
   roFixedShadowArmC_idealS roRootFixedShadowArmC_idealS)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (authFixedShadowStTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (shA)

/-! ## `liftPrfHmac1` evaluation -/

section LiftPrfHmac

@[expose] def evalPrfHmac1 {a r : Ty pqSig}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface [a] r) (x : a.denote) :
    OracleComp (PrimBaseSpec + _root_.SignalPqxdh.Costed.hmacPrfOracle.spec) r.denote :=
  c.eval (.cons x .nil)

@[expose] def toCostedHm {α : Type}
    (m : OracleComp (PrimBaseSpec + hmacPrfOracle.spec) α) :
    OracleComp (PrimBaseSpec + _root_.SignalPqxdh.Costed.hmacPrfOracle.spec) α := m

theorem toCostedHm_map {α β : Type} (f : α → β)
    (m : OracleComp (PrimBaseSpec + hmacPrfOracle.spec) α) :
    f <$> toCostedHm m = toCostedHm (f <$> m) := rfl

theorem simulateQ_evalPrfHmac1 (P : Primitives) {a r : Ty pqSig}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface [a] r) (x : a.denote) :
    simulateQ (primElimL _root_.SignalPqxdh.Costed.hmacPrfOracle.spec P) (evalPrfHmac1 c x) =
      toCostedHm (simulateQ (primElimL hmacPrfOracle.spec P) (c.eval (.cons x .nil))) := rfl

theorem liftPrfHmac1_eval {a r : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface [a] r)
    (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) :
    (AuthCoreKArms.liftPrfHmac1 c e).eval ρ =
      embedVal r <$> evalPrfHmac1 c (projVal a (e.eval ρ)) := by
  simp only [AuthCoreKArms.liftPrfHmac1, Comp.eval, pure_bind]
  refine (compRename_eval (mapComp tlPrfHmac c) AuthCoreKArms.dropShadow0
    (embedEnv (.cons (projVal a (e.eval ρ)) .nil)) (.cons (e.eval ρ) ρ) ?_).trans ?_
  · intro _ vr
    cases vr with
    | zero => exact (embedVal_projVal a (e.eval ρ)).symm
    | succ v' => nomatch v'
  · exact mapComp_eval tlPrfHmac c (comp_queries_zero_of_zero (fun _ => rfl) c) _

theorem liftPrfHmac1H_eval {a r : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface [a] r)
    (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) :
    (AuthCoreKArmsH.liftPrfHmac1 c e).eval ρ =
      embedVal r <$> evalPrfHmac1 c (projVal a (e.eval ρ)) :=
  liftPrfHmac1_eval c e ρ

end LiftPrfHmac

/-! ## `PrfHmac` leaf invariants on `idealSessions` -/

section HmLeaves

@[local simp] private theorem ext_step_wk {Γ Δ : List PT} {σ τ : PT} [h : Ext Γ Δ] (x : Var Γ τ) :
    (Ext.step (σ := σ) (Γ := Γ) (Δ := Δ)).wk x = .succ (h.wk x) := rfl

@[local simp] private theorem ext_refl_wk {Γ : List PT} {τ : PT} (x : Var Γ τ) :
    (Ext.refl (Γ := Γ)).wk x = x := rfl

@[local simp] private theorem env_get_succ {Γ : List PT} {σ τ : PT} (x : Var Γ τ) (a : σ.denote)
    (env : Env Γ) : Env.get (.cons a env) (.succ x) = Env.get env x := rfl

@[local simp] private theorem env_get_zero {Γ : List PT} {σ : PT} (a : σ.denote) (env : Env Γ) :
    Env.get (.cons a env) .zero = a := rfl

/-- Leaf predicate for `hmSendKC`: paused leaves carry a continuation whose `fhst` has ideal
sessions `I0` (finished `.inl` leaves already carry their own recomputed shadow). -/
private def HmSendPreLeafOk (I0 : IdealList) : hmPreTy.denote → Prop
  | .inl _ => True
  | .inr c => c.1.2.2.2.2.1.1.2.2.2 = I0

private theorem hl_ret_hmSend_inl {ι : Type} {T : OracleSpec ι}
    {I : _root_.ReductionDsl.Iface pqSig T} {Γ : List PT} (I0 : IdealList)
    (e : Expr pqxdhOps Γ hmResTy) (ρ : Env Γ) :
    HoldsOnLeaves (HmSendPreLeafOk I0)
      ((Comp.ret (.inl e) : Comp pqxdhOps I Γ hmPreTy).eval ρ) :=
  HoldsOnLeaves.pure trivial

private theorem hmSendKC_idealS (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (jt : Var Γ₁ .nat) (fhst : Var Γ₂ authHybridStateFixedTy)
    (mst : Var Γ₃ muStTy) (x : Var Γ₄ sendQTy)
    [Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] (ρ : Env Δ) :
    HoldsOnLeaves (HmSendPreLeafOk (ρ.get (h₂.wk fhst)).1.2.2.2)
      ((AuthCoreKArmsBase.hmSendKC S K_on K_ro opk jt fhst mst x).eval ρ) := by
  let I0 := (ρ.get (h₂.wk fhst)).1.2.2.2
  change HoldsOnLeaves (HmSendPreLeafOk I0) _
  unfold AuthCoreKArmsBase.hmSendKC hmSendTailC
  refine hl_ite' (hl_ret_hmSend_inl I0 _ _) ?_
  refine hl_bindV' fun _ => ?_
  refine hl_caseOptV' (hl_ret_hmSend_inl I0 _ _) fun _ => ?_
  iterate 5 refine hl_letV' fun _ => ?_
  refine hl_ite' ?_ ?_
  · refine hl_bindV' fun _ => ?_
    refine hl_caseSumV' (fun _ => ?_) fun _ => ?_
    · refine hl_bindV' fun _ => ?_
      exact hl_ret_hmSend_inl I0 _ _
    · exact hl_ret' (by dsimp only [HmSendPreLeafOk, v, Expr.eval, ext_step_wk, ext_refl_wk, env_get_succ, env_get_zero])
  · iterate 3 refine hl_bindV' fun _ => ?_
    exact hl_ret_hmSend_inl I0 _ _

/-- Leaf predicate for `hmRecvKC`: every leaf is `.inl r` and preserves `idealSessions = I0`. -/
private def HmRecvPreLeafOk (I0 : IdealList) : hmPreTy.denote → Prop
  | .inl r => r.1.2.1.2.2.2 = I0
  | .inr _ => False

private theorem eCaseOpt_eval {Γ : List PT} {α β : PT}
    (e : Expr pqxdhOps Γ (.opt α)) (n : Expr pqxdhOps Γ β)
    (s : Var (α :: Γ) α → Expr pqxdhOps (α :: Γ) β) (ρ : Env Γ) :
    (eCaseOpt e n s).eval ρ =
      match e.eval ρ with
      | none => n.eval ρ
      | some x => (s .zero).eval (.cons x ρ) := by
  dsimp only [eCaseOpt, Expr.eval]
  cases e.eval ρ <;> rfl

private theorem finErasedE_idealS (K : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Γ : List PT}
    (kjo : Var Γ₁ (.prod .nat (.prod .nat .nat)))
    (usedT' : Var Γ₂ (.list (.prod .nat (.prod U32 (.prod U32 (B 32))))))
    (sndHon : Var Γ₃ .bool) (hstDec : Var Γ₄ authHybridStateTy)
    (res? : Var Γ₅ schedOutTy)
    [Ext Γ₁ Γ] [Ext Γ₂ Γ] [Ext Γ₃ Γ] [h₄ : Ext Γ₄ Γ] [Ext Γ₅ Γ] (ρ : Env Γ) :
    ((finErasedE K opk kjo usedT' sndHon hstDec res?).eval ρ).2.2.2.2 =
      (ρ.get (h₄.wk hstDec)).2.2.2 := by
  unfold finErasedE
  rw [eCaseOpt_eval]
  cases (v res?).eval ρ <;> rfl

private theorem hmRecvKC_idealS (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (jt : Var Γ₁ .nat) (fhst : Var Γ₂ authHybridStateFixedTy)
    (mst : Var Γ₃ muStTy) (x : Var Γ₄ recvQTy)
    [Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] (ρ : Env Δ) :
    HoldsOnLeaves (HmRecvPreLeafOk (ρ.get (h₂.wk fhst)).1.2.2.2)
      ((AuthCoreKArmsBase.hmRecvKC S K_on K_ro opk jt fhst mst x).eval ρ) := by
  let I0 := (ρ.get (h₂.wk fhst)).1.2.2.2
  change HoldsOnLeaves (HmRecvPreLeafOk I0) _
  unfold AuthCoreKArmsBase.hmRecvKC
  refine hl_bindV_leaves (hmRecvPrep_idealS S opk K_on fhst x ρ) fun d? hd? => ?_
  refine hl_caseOptV_eq
    (fun _ => hl_ret' (by simp only [HmRecvPreLeafOk, ahsfHybrid, v, Expr.eval]; rfl))
    fun d hdEq => ?_
  have hdEq' : d? = some d := by simpa [v, Expr.eval] using hdEq
  have hdI : d.2.2.2.2.1.2.2.2 = I0 := hd? d hdEq'
  refine hl_bindV_leaves (P₁ := fun r : hmResTy.denote => r.1.2.1.2.2.2 = I0) ?_
    fun r hr => HoldsOnLeaves.pure hr
  unfold AuthCoreKArmsBase.hmRecvTailKC
  iterate 6 refine hl_letV' fun _ => ?_
  refine hl_letV_eq' fun hstDec hhstDec => ?_
  have hhstDecI : hstDec.2.2.2 = I0 := by
    have : hstDec = d.2.2.2.2.1 := hhstDec
    rw [this]; exact hdI
  iterate 2 refine hl_letV' fun _ => ?_
  refine hl_bindV' fun _ => ?_
  iterate 3 refine hl_letV' fun _ => ?_
  refine hl_letV_eq' fun fin hfin => ?_
  have hfinI : fin.2.2.2.2 = I0 := by
    rw [hfin, finErasedE_idealS]
    exact hhstDecI
  exact HoldsOnLeaves.pure hfinI

end HmLeaves

/-! ## Cross-context evaluation congruence for `PrfHmac` arms -/

section HmCrossCtx

variable {S : Setup} {K K_on K_ro : ℕ} {opk : Bool}
  {Δ' Δ Γ₁' Γ₁ Γ₂' Γ₂ Γ₃' Γ₃ Γ₄' Γ₄ Γ₅' Γ₅ : List (Ty pqSig)} {ρ' : Env Δ'} {ρ : Env Δ}

theorem spkHonIdealFromPeerC_ce
    {st' : Var Γ₁' authStateTy} {st : Var Γ₁ authStateTy}
    {pp' : Var Γ₂' (.opt (.prod .nat principalEntryTy))}
    {pp : Var Γ₂ (.opt (.prod .nat principalEntryTy))}
    {bu' : Var Γ₃' preKeyBundleTy} {bu : Var Γ₃ preKeyBundleTy}
    [Ext Γ₁' Δ'] [Ext Γ₁ Δ] [Ext Γ₂' Δ'] [Ext Γ₂ Δ] [Ext Γ₃' Δ'] [Ext Γ₃ Δ]
    (hst : ρ'.get (Ext.wk st') = ρ.get (Ext.wk st))
    (hpp : ρ'.get (Ext.wk pp') = ρ.get (Ext.wk pp))
    (hbu : ρ'.get (Ext.wk bu') = ρ.get (Ext.wk bu)) :
    (spkHonIdealFromPeerC S K st' pp' bu').eval ρ' =
      (spkHonIdealFromPeerC S K st pp bu).eval ρ := by
  ceAuto []

theorem checkBundleProvenanceExactC_ce
    {st' : Var Γ₁' authStateTy} {st : Var Γ₁ authStateTy}
    {bu' : Var Γ₂' preKeyBundleTy} {bu : Var Γ₂ preKeyBundleTy}
    [Ext Γ₁' Δ'] [Ext Γ₁ Δ] [Ext Γ₂' Δ'] [Ext Γ₂ Δ]
    (hst : ρ'.get (Ext.wk st') = ρ.get (Ext.wk st))
    (hbu : ρ'.get (Ext.wk bu') = ρ.get (Ext.wk bu)) :
    (checkBundleProvenanceExactC S K st' bu').eval ρ' =
      (checkBundleProvenanceExactC S K st bu).eval ρ := by
  ceAuto [findHonestC_ce, isGameOpkC_ce]

theorem hmKeyIdC_ce
    {a' : Expr pqxdhOps Δ' (.prod muKeyIdTy muStTy)}
    {a : Expr pqxdhOps Δ (.prod muKeyIdTy muStTy)}
    (ha : a'.eval ρ' = a.eval ρ) :
    (hmKeyIdC K a').eval ρ' = (hmKeyIdC K a).eval ρ := by
  ceAuto []

theorem encPostC_ce
    {a' : Expr pqxdhOps Δ' (.prod encContTy (B 32))}
    {a : Expr pqxdhOps Δ (.prod encContTy (B 32))}
    (ha : a'.eval ρ' = a.eval ρ) :
    (encPostC K a').eval ρ' = (encPostC K a).eval ρ := by
  ceAuto []

theorem hmEncPreIdC_ce
    {a' : Expr pqxdhOps Δ' (.prod .nat (.prod muKeyIdTy (.prod (B 8318) (.prod (B authMaxMsgLen) muStTy))))}
    {a : Expr pqxdhOps Δ (.prod .nat (.prod muKeyIdTy (.prod (B 8318) (.prod (B authMaxMsgLen) muStTy))))}
    (ha : a'.eval ρ' = a.eval ρ) :
    (hmEncPreIdC K a').eval ρ' = (hmEncPreIdC K a).eval ρ := by
  ceAuto [hmKeyIdC_ce]

theorem hmForgeIdC_ce
    {a' : Expr pqxdhOps Δ' (.prod .nat (.prod muKeyIdTy (.prod (B 8318) (.prod (B authMaxWireLen) muStTy))))}
    {a : Expr pqxdhOps Δ (.prod .nat (.prod muKeyIdTy (.prod (B 8318) (.prod (B authMaxWireLen) muStTy))))}
    (ha : a'.eval ρ' = a.eval ρ) :
    (hmForgeIdC K a').eval ρ' = (hmForgeIdC K a).eval ρ := by
  ceAuto [hmKeyIdC_ce]

theorem forgeRetIdC_ce
    {fc' : Var Γ₁' (.prod .nat (.prod (B 8318) (.prod (B authMaxWireLen) muStTy)))}
    {fc : Var Γ₁ (.prod .nat (.prod (B 8318) (.prod (B authMaxWireLen) muStTy)))}
    [Ext Γ₁' Δ'] [Ext Γ₁ Δ]
    {idx' : Expr pqxdhOps Δ' muKeyIdTy} {idx : Expr pqxdhOps Δ muKeyIdTy}
    {ca' : Expr pqxdhOps Δ' authMkSaltCacheTy} {ca : Expr pqxdhOps Δ authMkSaltCacheTy}
    (hfc : ρ'.get (Ext.wk fc') = ρ.get (Ext.wk fc))
    (hidx : idx'.eval ρ' = idx.eval ρ) (hca : ca'.eval ρ' = ca.eval ρ) :
    (forgeRetIdC K fc' idx' ca').eval ρ' = (forgeRetIdC K fc idx ca).eval ρ := by
  ceAuto [hmForgeIdC_ce]

theorem finishIntC_ce
    {a' : Expr pqxdhOps Δ' intFinArgsTy} {a : Expr pqxdhOps Δ intFinArgsTy}
    (ha : a'.eval ρ' = a.eval ρ) :
    (finishIntC a').eval ρ' = (finishIntC a).eval ρ := by
  ceAuto []

theorem hmPostC_ce
    {a' : Expr pqxdhOps Δ' (.prod hmSendContTy (B 32))}
    {a : Expr pqxdhOps Δ (.prod hmSendContTy (B 32))}
    (ha : a'.eval ρ' = a.eval ρ) :
    (hmPostC K a').eval ρ' = (hmPostC K a).eval ρ := by
  ceAuto [encPostC_ce, finishIntC_ce]

private theorem intSendPrepKC_false_ce
    {fhst' : Var Γ₁' authHybridStateFixedTy} {fhst : Var Γ₁ authHybridStateFixedTy}
    {x' : Var Γ₂' sendQTy} {x : Var Γ₂ sendQTy}
    [Ext Γ₁' Δ'] [Ext Γ₁ Δ] [Ext Γ₂' Δ'] [Ext Γ₂ Δ]
    (hfhst : ρ'.get (Ext.wk fhst') = ρ.get (Ext.wk fhst))
    (hx : ρ'.get (Ext.wk x') = ρ.get (Ext.wk x)) :
    (AuthCoreKArmsBase.intSendPrepKC S K_on K_ro false fhst' x').eval ρ' =
      (AuthCoreKArmsBase.intSendPrepKC S K_on K_ro false fhst x).eval ρ := by
  ceAuto [findHonestC_ce, koskBundleOkC_ce, checkBundleProvenanceExactC_ce,
    spkHonIdealFromPeerC_ce, hkdfRoC_ce, rootRoC_ce]

private theorem intSendPrepKC_true_ce
    {fhst' : Var Γ₁' authHybridStateFixedTy} {fhst : Var Γ₁ authHybridStateFixedTy}
    {x' : Var Γ₂' sendQTy} {x : Var Γ₂ sendQTy}
    [Ext Γ₁' Δ'] [Ext Γ₁ Δ] [Ext Γ₂' Δ'] [Ext Γ₂ Δ]
    (hfhst : ρ'.get (Ext.wk fhst') = ρ.get (Ext.wk fhst))
    (hx : ρ'.get (Ext.wk x') = ρ.get (Ext.wk x)) :
    (AuthCoreKArmsBase.intSendPrepKC S K_on K_ro true fhst' x').eval ρ' =
      (AuthCoreKArmsBase.intSendPrepKC S K_on K_ro true fhst x).eval ρ := by
  ceAuto [findHonestC_ce, koskBundleOkC_ce, checkBundleProvenanceExactC_ce,
    spkHonIdealFromPeerC_ce, hkdfRoC_ce, rootRoC_ce]

theorem intSendPrepKC_ce
    {fhst' : Var Γ₁' authHybridStateFixedTy} {fhst : Var Γ₁ authHybridStateFixedTy}
    {x' : Var Γ₂' sendQTy} {x : Var Γ₂ sendQTy}
    [Ext Γ₁' Δ'] [Ext Γ₁ Δ] [Ext Γ₂' Δ'] [Ext Γ₂ Δ]
    (hfhst : ρ'.get (Ext.wk fhst') = ρ.get (Ext.wk fhst))
    (hx : ρ'.get (Ext.wk x') = ρ.get (Ext.wk x)) :
    (AuthCoreKArmsBase.intSendPrepKC S K_on K_ro opk fhst' x').eval ρ' =
      (AuthCoreKArmsBase.intSendPrepKC S K_on K_ro opk fhst x).eval ρ := by
  cases opk
  · exact intSendPrepKC_false_ce hfhst hx
  · exact intSendPrepKC_true_ce hfhst hx

theorem hmSendTailC_ce
    {jt' : Var Γ₁' .nat} {jt : Var Γ₁ .nat}
    {fhst' : Var Γ₂' authHybridStateFixedTy} {fhst : Var Γ₂ authHybridStateFixedTy}
    {mst' : Var Γ₃' muStTy} {mst : Var Γ₃ muStTy}
    {x' : Var Γ₄' sendQTy} {x : Var Γ₄ sendQTy}
    {p' : Var Γ₅' intPrepTy} {p : Var Γ₅ intPrepTy}
    [Ext Γ₁' Δ'] [Ext Γ₁ Δ] [Ext Γ₂' Δ'] [Ext Γ₂ Δ] [Ext Γ₃' Δ'] [Ext Γ₃ Δ]
    [Ext Γ₄' Δ'] [Ext Γ₄ Δ] [Ext Γ₅' Δ'] [Ext Γ₅ Δ]
    (hjt : ρ'.get (Ext.wk jt') = ρ.get (Ext.wk jt))
    (hfhst : ρ'.get (Ext.wk fhst') = ρ.get (Ext.wk fhst))
    (hmst : ρ'.get (Ext.wk mst') = ρ.get (Ext.wk mst))
    (hx : ρ'.get (Ext.wk x') = ρ.get (Ext.wk x))
    (hp : ρ'.get (Ext.wk p') = ρ.get (Ext.wk p)) :
    (hmSendTailC S K opk jt' fhst' mst' x' p').eval ρ' =
      (hmSendTailC S K opk jt fhst mst x p).eval ρ := by
  cases opk <;> ceAuto [hmEncPreIdC_ce, finishIntC_ce]

theorem hmSendKC_ce
    {jt' : Var Γ₁' .nat} {jt : Var Γ₁ .nat}
    {fhst' : Var Γ₂' authHybridStateFixedTy} {fhst : Var Γ₂ authHybridStateFixedTy}
    {mst' : Var Γ₃' muStTy} {mst : Var Γ₃ muStTy}
    {x' : Var Γ₄' sendQTy} {x : Var Γ₄ sendQTy}
    [Ext Γ₁' Δ'] [Ext Γ₁ Δ] [Ext Γ₂' Δ'] [Ext Γ₂ Δ]
    [Ext Γ₃' Δ'] [Ext Γ₃ Δ] [Ext Γ₄' Δ'] [Ext Γ₄ Δ]
    (hjt : ρ'.get (Ext.wk jt') = ρ.get (Ext.wk jt))
    (hfhst : ρ'.get (Ext.wk fhst') = ρ.get (Ext.wk fhst))
    (hmst : ρ'.get (Ext.wk mst') = ρ.get (Ext.wk mst))
    (hx : ρ'.get (Ext.wk x') = ρ.get (Ext.wk x)) :
    (AuthCoreKArmsBase.hmSendKC S K_on K_ro opk jt' fhst' mst' x').eval ρ' =
      (AuthCoreKArmsBase.hmSendKC S K_on K_ro opk jt fhst mst x).eval ρ := by
  cases opk <;> ceAuto [intSendPrepKC_ce, hmSendTailC_ce]

theorem hmRecvPrepC_ce
    {fhst' : Var Γ₁' authHybridStateFixedTy} {fhst : Var Γ₁ authHybridStateFixedTy}
    {x' : Var Γ₂' recvQTy} {x : Var Γ₂ recvQTy}
    [Ext Γ₁' Δ'] [Ext Γ₁ Δ] [Ext Γ₂' Δ'] [Ext Γ₂ Δ]
    (hfhst : ρ'.get (Ext.wk fhst') = ρ.get (Ext.wk fhst))
    (hx : ρ'.get (Ext.wk x') = ρ.get (Ext.wk x)) :
    (hmRecvPrepC S K opk fhst' x').eval ρ' = (hmRecvPrepC S K opk fhst x).eval ρ := by
  cases opk <;>
    ceAuto [findHonestC_ce, isAdvRegC_ce, isGameSpkC_ce, isGameOpkC_ce, koskSenderOkC_ce,
      matchSentOPKC_ce, matchSentNoOPKC_ce]

theorem hmSchedPrepKC_ce
    {a' : Expr pqxdhOps Δ' schedPrepArgsTy} {a : Expr pqxdhOps Δ schedPrepArgsTy}
    (ha : a'.eval ρ' = a.eval ρ) :
    (AuthCoreKArmsBase.hmSchedPrepKC S K_on K_ro a').eval ρ' =
      (AuthCoreKArmsBase.hmSchedPrepKC S K_on K_ro a).eval ρ := by
  ceAuto [findHonestC_ce, matchIdealAuthHandshakeC_ce, hkdfRoC_ce, rootRoC_ce]

theorem hmSchedFinC_ce
    {a' : Expr pqxdhOps Δ' schedFinArgsTy} {a : Expr pqxdhOps Δ schedFinArgsTy}
    (ha : a'.eval ρ' = a.eval ρ) :
    (hmSchedFinC S K a').eval ρ' = (hmSchedFinC S K a).eval ρ := by
  ceAuto [forgeRetIdC_ce]

theorem hmSchedKC_ce
    {a' : Expr pqxdhOps Δ' schedArgsTy} {a : Expr pqxdhOps Δ schedArgsTy}
    (ha : a'.eval ρ' = a.eval ρ) :
    (AuthCoreKArmsBase.hmSchedKC S K_on K_ro a').eval ρ' =
      (AuthCoreKArmsBase.hmSchedKC S K_on K_ro a).eval ρ := by
  ceAuto [hmSchedPrepKC_ce, hmSchedFinC_ce]

theorem hmRecvTailKC_ce
    {jt' : Var Γ₁' .nat} {jt : Var Γ₁ .nat}
    {fhst' : Var Γ₂' authHybridStateFixedTy} {fhst : Var Γ₂ authHybridStateFixedTy}
    {mst' : Var Γ₃' muStTy} {mst : Var Γ₃ muStTy}
    {x' : Var Γ₄' recvQTy} {x : Var Γ₄ recvQTy}
    {d' : Var Γ₅' hmRecvDataTy} {d : Var Γ₅ hmRecvDataTy}
    [Ext Γ₁' Δ'] [Ext Γ₁ Δ] [Ext Γ₂' Δ'] [Ext Γ₂ Δ] [Ext Γ₃' Δ'] [Ext Γ₃ Δ]
    [Ext Γ₄' Δ'] [Ext Γ₄ Δ] [Ext Γ₅' Δ'] [Ext Γ₅ Δ]
    (hjt : ρ'.get (Ext.wk jt') = ρ.get (Ext.wk jt))
    (hfhst : ρ'.get (Ext.wk fhst') = ρ.get (Ext.wk fhst))
    (hmst : ρ'.get (Ext.wk mst') = ρ.get (Ext.wk mst))
    (hx : ρ'.get (Ext.wk x') = ρ.get (Ext.wk x))
    (hd : ρ'.get (Ext.wk d') = ρ.get (Ext.wk d)) :
    (AuthCoreKArmsBase.hmRecvTailKC S K_on K_ro opk jt' fhst' mst' x' d').eval ρ' =
      (AuthCoreKArmsBase.hmRecvTailKC S K_on K_ro opk jt fhst mst x d).eval ρ := by
  cases opk <;> ceAuto [hmSchedKC_ce]

theorem hmRecvKC_ce
    {jt' : Var Γ₁' .nat} {jt : Var Γ₁ .nat}
    {fhst' : Var Γ₂' authHybridStateFixedTy} {fhst : Var Γ₂ authHybridStateFixedTy}
    {mst' : Var Γ₃' muStTy} {mst : Var Γ₃ muStTy}
    {x' : Var Γ₄' recvQTy} {x : Var Γ₄ recvQTy}
    [Ext Γ₁' Δ'] [Ext Γ₁ Δ] [Ext Γ₂' Δ'] [Ext Γ₂ Δ]
    [Ext Γ₃' Δ'] [Ext Γ₃ Δ] [Ext Γ₄' Δ'] [Ext Γ₄ Δ]
    (hjt : ρ'.get (Ext.wk jt') = ρ.get (Ext.wk jt))
    (hfhst : ρ'.get (Ext.wk fhst') = ρ.get (Ext.wk fhst))
    (hmst : ρ'.get (Ext.wk mst') = ρ.get (Ext.wk mst))
    (hx : ρ'.get (Ext.wk x') = ρ.get (Ext.wk x)) :
    (AuthCoreKArmsBase.hmRecvKC S K_on K_ro opk jt' fhst' mst' x').eval ρ' =
      (AuthCoreKArmsBase.hmRecvKC S K_on K_ro opk jt fhst mst x).eval ρ := by
  cases opk <;> ceAuto [hmRecvPrepC_ce, hmRecvTailKC_ce]

end HmCrossCtx

/-! ## Online arms and `ForgetSimUnderPhi` for `prfHmac1KeyKindProgH` -/

section HmProgram

private theorem hmRebuildE_H_eq {Γ : List (Ty pqAtomicSig)}
    (sE : Expr pqAtomicOps Γ (embedTy hmStTy))
    (fsE : Expr pqAtomicOps Γ authFixedShadowStTy) :
    AuthCoreKArmsH.hmRebuildE sE fsE = AuthCoreKArms.hmRebuildE sE fsE := rfl

private theorem hmBaseArmC_H_eq (S : Setup) {arg : Ty pqSig}
    (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authHybridStateFixedTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSF)
    {Γ : List (Ty pqAtomicSig)} :
    AuthCoreKArmsH.hmBaseArmC S step (Γ := Γ) = AuthCoreKArms.hmBaseArmC S step (Γ := Γ) := rfl

/-- Ideal sessions stored in the atomic non-shadow state `(embedTy hmStTy × roBothAvlTy)`. -/
@[expose] def hmIdealS (sR : (Ty.prod (embedTy hmStTy) roBothAvlTy).denote) :
    (Ty.list idealAuthSessionTy : Ty pqSig).denote :=
  (projVal authHybridStateFixedTy sR.1.2.1).1.2.2.2

/-- Ideal sessions of the `hmStTy` output of an online pre-step. -/
@[expose] def hmOutIdealS
    (tv : (embedTy (.prod authRespTy hmStTy)).denote) :
    (Ty.list idealAuthSessionTy : Ty pqSig).denote :=
  (projVal authHybridStateFixedTy tv.2.2.1).1.2.2.2

/-- Shadow invariant on the hoisted `PrfHmac` state. -/
@[expose] def HmElimInv (P : Primitives)
    (s' : (Ty.prod (.prod (embedTy hmStTy) roBothAvlTy) shA).denote) : Prop :=
  ShElimInv P (projVal idealShadowTy s'.2) (hmIdealS s'.1)

private theorem hmIdealS_eq_projVal (sR : (Ty.prod (embedTy hmStTy) roBothAvlTy).denote) :
    hmIdealS sR = (projVal hmStTy sR.1).2.1.1.2.2.2 := rfl

private theorem hmOutIdealS_embedVal (r : (Ty.prod authRespTy hmStTy).denote) :
    hmOutIdealS (embedVal (.prod authRespTy hmStTy) r) = r.2.2.1.1.2.2.2 := by
  change (projVal authHybridStateFixedTy (embedVal authHybridStateFixedTy r.2.2.1)).1.2.2.2 = _
  rw [projVal_embedVal]

private theorem hmBaseArmC_idealS (S : Setup) {arg : Ty pqSig}
    (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authHybridStateFixedTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSF)
    (hStep : ∀ (f : authHybridStateFixedTy.denote) (xv : arg.denote)
      (rsf : RSF.denote),
      rsf ∈ support ((step (Δ := [arg, authHybridStateFixedTy, .prod authHybridStateFixedTy arg])
          (.zero : Var [authHybridStateFixedTy, .prod authHybridStateFixedTy arg] _)
          (.zero : Var [arg, authHybridStateFixedTy, .prod authHybridStateFixedTy arg] _)).eval
        (.cons xv (.cons f (.cons (f, xv) .nil)))) →
      rsf.2.1.2.2.2 = f.1.2.2.2)
    (xv : (embedTy arg).denote)
    (sR : (Ty.prod (embedTy hmStTy) roBothAvlTy).denote)
    (qv : ((authCodec S).Q).denote) :
    ∀ p ∈ support ((AuthCoreKArms.hmBaseArmC S step).eval (.cons xv (.cons sR (.cons qv .nil)))),
      hmIdealS p.2 = hmIdealS sR := by
  intro p hp
  unfold AuthCoreKArms.hmBaseArmC at hp
  change p ∈ support (_ >>= _) at hp
  rw [mem_support_bind_iff] at hp
  obtain ⟨rsfE, hrsfE, hp2⟩ := hp
  rw [liftPrfHmac1_eval, support_map, Set.mem_image] at hrsfE
  obtain ⟨rsf, hrsfL, rfl⟩ := hrsfE
  dsimp only [evalPrfHmac1, Expr.v0, Expr.v1, Expr.eval, Env.get] at hrsfL
  rw [projVal_pair (a := authHybridStateFixedTy) (b := arg)] at hrsfL
  obtain ⟨rsf0, hrsf, hEq⟩ := mem_support_liftPrimComp _ _ rsf hrsfL
  subst hEq
  simp only [letV_eval, Expr.eval, Env.get] at hrsf
  change p ∈ support (pure _) at hp2
  rw [mem_support_pure_iff] at hp2
  subst hp2
  dsimp only [hmIdealS, AuthCoreKArms.hmRebuildE, Expr.eval, Env.get, Expr.v0, Expr.v2]
  change (projVal authHybridStateFixedTy (embedVal authHybridStateFixedTy rsf0.2)).1.2.2.2 = _
  rw [projVal_embedVal]
  exact hStep (projVal authHybridStateFixedTy sR.1.2.1) (projVal arg xv) rsf0 hrsf

private abbrev φHm (P : Primitives) :=
  primElimL _root_.SignalPqxdh.Costed.hmacPrfOracle.spec P

private theorem hmContX0E_eval_eq {Γ₁ Γ₂ : List PT}
    (e₁ : Expr pqxdhOps Γ₁ hmSendContTy) (ρ₁ : Env Γ₁)
    (e₂ : Expr pqxdhOps Γ₂ hmSendContTy) (ρ₂ : Env Γ₂)
    (h : e₁.eval ρ₁ = e₂.eval ρ₂) :
    (hmContX0E e₁).eval ρ₁ = (hmContX0E e₂).eval ρ₂ := by
  have hRet : (Comp.ret (hmContX0E e₁) : Comp pqxdhOps pqPrimIface Γ₁ _).eval ρ₁ =
      (Comp.ret (hmContX0E e₂) : Comp pqxdhOps pqPrimIface Γ₂ _).eval ρ₂ := by
    ceAuto []
  have hSup : (hmContX0E e₁).eval ρ₁ ∈
      support ((Comp.ret (hmContX0E e₂) : Comp pqxdhOps pqPrimIface Γ₂ _).eval ρ₂) := by
    rw [← hRet, comp_ret_eval, mem_support_pure_iff]
  rwa [comp_ret_eval, mem_support_pure_iff] at hSup

private theorem queryHmacEval_eval_canon {Γ : List PT}
    (e : Expr pqxdhOps Γ (B 24839)) (ρ : Env Γ) (x : (B 24839).denote)
    (hx : e.eval ρ = x) :
    (queryHmacEval e).eval ρ =
      (queryHmacEval (.var .zero : Expr pqxdhOps [B 24839] (B 24839))).eval (.cons x .nil) := by
  unfold queryHmacEval
  dsimp only [Comp.eval, Expr.eval, Env.get]
  subst hx
  rfl

private theorem queryHmacEval_ce {Γ₁ Γ₂ : List PT}
    (e₁ : Expr pqxdhOps Γ₁ (B 24839)) (ρ₁ : Env Γ₁)
    (e₂ : Expr pqxdhOps Γ₂ (B 24839)) (ρ₂ : Env Γ₂)
    (h : e₁.eval ρ₁ = e₂.eval ρ₂) :
    (queryHmacEval e₁).eval ρ₁ = (queryHmacEval e₂).eval ρ₂ :=
  (queryHmacEval_eval_canon e₁ ρ₁ _ rfl).trans (queryHmacEval_eval_canon e₂ ρ₂ _ h.symm).symm

set_option linter.unusedSimpArgs false in
private theorem hmSendOnline_pre_elim (S : Setup) (F : AuthKindFuels) (P : Primitives) (opk : Bool)
    (xv : (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sendQTy).denote)
    (sR : (Ty.prod (embedTy hmStTy) roBothAvlTy).denote)
    (shv : shA.denote) (qv : ((authCodec S).Q).denote)
    (hInv : HmElimInv P (sR, shv)) :
    simulateQ (φHm P)
      ((AuthCoreKArmsH.liftPrfHmac1
        (letV (.fst (.fst (.var .zero))) fun s =>
         letV (.snd (.fst (.var (.succ .zero)))) fun x =>
         letV (.snd (.var (.succ (.succ .zero)))) fun sh =>
         letV (.fst (v s)) fun jt =>
         letV (.fst (.snd (v s))) fun fhst =>
         letV (.snd (.snd (v s))) fun mst =>
         bindV (liftPrimComp (AuthCoreKArmsH.hmSendKC S F.K_on F.K_ro opk jt fhst mst x sh)) fun _pre =>
         AuthCoreKArmsH.hmPostRunC F.K_on (.succ (.succ (.succ .zero))) .zero
           (.succ (.succ (.succ (.succ .zero)))))
        (.pair (.pair (.fst .v1) .v0) .v2)).eval
        (.cons xv (.cons sR (.cons shv (.cons qv .nil))))) =
      (fun tv => (tv, embedVal idealShadowTy (shOf P (hmOutIdealS tv)))) <$>
        simulateQ (φHm P)
          ((AuthCoreKArms.liftPrfHmac1
            (letV (.fst (.var .zero)) fun s =>
             letV (.snd (.var (.succ .zero))) fun x =>
             letV (.fst (v s)) fun jt =>
             letV (.fst (.snd (v s))) fun fhst =>
             letV (.snd (.snd (v s))) fun mst =>
             bindV (liftPrimComp (AuthCoreKArms.hmSendKC S F.K_on F.K_ro opk jt fhst mst x)) fun _pre =>
             AuthCoreKArms.hmPostRunC F.K_on (.succ (.succ (.succ .zero))) .zero)
            (.pair (.fst .v1) .v0)).eval
            (.cons xv (.cons sR (.cons qv .nil)))) := by
  rw [liftPrfHmac1H_eval, liftPrfHmac1_eval, simulateQ_map, simulateQ_map,
    simulateQ_evalPrfHmac1, simulateQ_evalPrfHmac1, toCostedHm_map, toCostedHm_map,
    toCostedHm_map, Functor.map_map]
  apply congrArg toCostedHm
  simp only [Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get,
    AuthCoreKArmsH.hmSendKC, AuthCoreKArms.hmSendKC]
  rw [projVal_pair (a := .prod hmStTy sendQTy) (b := idealShadowTy),
    projVal_pair (a := hmStTy) (b := sendQTy)]
  simp only [letV_eval, bindV_eval, v, Expr.eval, ckx_step_wk, ckx_refl_wk,
    ckx_get_succ, ckx_get_zero, simulateQ_bind, map_bind]
  rw [simulateQ_liftPrimComp P (AuthCoreKArmsBaseH.hmSendKC S F.K_on F.K_ro opk _ _ _ _ _),
    simulateQ_liftPrimComp P (AuthCoreKArmsBase.hmSendKC S F.K_on F.K_ro opk _ _ _ _)]
  have hI0 : ShElimInv P (projVal idealShadowTy shv) (projVal hmStTy sR.1).2.1.1.2.2.2 := by
    simpa only [HmElimInv, hmIdealS_eq_projVal] using hInv
  rw [hmSend_elim S F.K_on F.K_ro opk P _ _ _ _ _ _
      (by simpa only [ahsIdealSessions, ahsfHybrid, v, Expr.eval,
        ckx_step_wk, ckx_refl_wk, ckx_get_succ, ckx_get_zero] using hI0),
    embedPrim_map, bind_map_left]
  refine bind_eq_bind_support ?_ fun preVal hPreSupp => ?_
  · apply congrArg embedPrim; apply congrArg (simulateQ (primElim0 P))
    exact hmSendKC_ce (hjt := rfl) (hfhst := rfl) (hmst := rfl) (hx := rfl)
  have hPreRaw := mem_support_simulateQ (primElim0 P) _ (mem_support_embedPrim _ _ hPreSupp)
  have hLeaf := AllLeaves_mem_support
    (allLeaves_of_holdsOnLeaves (hmSendKC_idealS S F.K_on F.K_ro opk _ _ _ _ _)) hPreRaw
  rcases preVal with res | cont
  · simp only [withShP, Sum.map_inl, withShH, AuthCoreKArmsH.hmPostRunC, AuthCoreKArms.hmPostRunC,
      caseSumV_eval, comp_ret_eval, v, Expr.eval, Env.get, ckx_step_wk, ckx_refl_wk,
      ckx_get_succ, ckx_get_zero, simulateQ_pure, map_pure, hmOutIdealS_embedVal]
    rfl
  · dsimp only [HmSendPreLeafOk] at hLeaf
    simp only [Env.get, ckx_step_wk, ckx_refl_wk, ckx_get_succ, ckx_get_zero] at hLeaf
    simp only [withShP, Sum.map_inr, id_eq, AuthCoreKArmsH.hmPostRunC, AuthCoreKArms.hmPostRunC,
      caseSumV_eval, bindV_eval, v, Expr.eval, Env.get, ckx_step_wk, ckx_refl_wk,
      ckx_get_succ, ckx_get_zero, simulateQ_bind, map_bind]
    refine bind_eq_bind_support ?_ fun tVal _ => ?_
    · apply congrArg (simulateQ (primElimL hmacPrfOracle.spec P))
      simp only [caseOptV_eval, comp_ret_eval, v, Expr.eval, Env.get,
        ckx_step_wk, ckx_refl_wk, ckx_get_succ, ckx_get_zero]
      cases cont.2 with
      | none => exact queryHmacEval_ce _ _ _ _ (hmContX0E_eval_eq _ _ _ _ rfl)
      | some _ => rfl
    rw [simulateQ_liftPrimComp P (hmPostHC F.K_on _ _),
      simulateQ_liftPrimComp P (hmPostC F.K_on _),
      hmPost_elim P F.K_on _ _ _
        (by simp only [v, Expr.eval, Env.get, ckx_step_wk, ckx_refl_wk, ckx_get_succ, ckx_get_zero];
            rw [hLeaf]; exact hI0),
      embedPrim_map, bind_map_left]
    refine bind_eq_bind_support ?_ fun postVal _ => ?_
    · apply congrArg embedPrim; apply congrArg (simulateQ (primElim0 P))
      exact hmPostC_ce (ha := rfl)
    simp only [withShH, comp_ret_eval, v, Expr.eval, Env.get, ckx_step_wk, ckx_refl_wk,
      ckx_get_succ, ckx_get_zero, simulateQ_pure, map_pure, hmOutIdealS_embedVal]
    rfl

private theorem holdsOnLeaves_embedPrim_elim0 {ι : Type} {X : OracleSpec.{0, 0} ι} {α : Type}
    (P : Primitives) {Q : α → Prop} {m : OracleComp PrimBaseSpec α} (hm : HoldsOnLeaves Q m) :
    HoldsOnLeaves Q (embedPrim (spec := X) (simulateQ (primElim0 P) m)) :=
  ⟨fun F G hFG => bind_congr_support _ F G fun a ha =>
    hFG a (AllLeaves_mem_support (allLeaves_of_holdsOnLeaves hm)
      (mem_support_simulateQ (primElim0 P) m (mem_support_embedPrim _ a ha)))⟩

private theorem bind_eq_bind_leaves {ι : Type} {T : OracleSpec.{0, 0} ι} {α β : Type}
    {P : α → Prop} {x₁ x₂ : OracleComp T α} {f₁ f₂ : α → OracleComp T β}
    (hx : x₁ = x₂) (hL : HoldsOnLeaves P x₂) (hf : ∀ a, P a → f₁ a = f₂ a) :
    (x₁ >>= f₁) = (x₂ >>= f₂) := by
  rw [hx]
  exact hL.bind_congr f₁ f₂ hf

set_option linter.unusedSimpArgs false in
private theorem hmRecvOnline_pre_elim (S : Setup) (F : AuthKindFuels) (P : Primitives) (opk : Bool)
    (xv : (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.recvQTy).denote)
    (sR : (Ty.prod (embedTy hmStTy) roBothAvlTy).denote)
    (shv : shA.denote) (qv : ((authCodec S).Q).denote)
    (hInv : HmElimInv P (sR, shv)) :
    simulateQ (φHm P)
      ((AuthCoreKArmsH.liftPrfHmac1
        (letV (.fst (.fst (.var .zero))) fun s =>
         letV (.snd (.fst (.var (.succ .zero)))) fun x =>
         letV (.snd (.var (.succ (.succ .zero)))) fun sh =>
         letV (.fst (v s)) fun jt =>
         letV (.fst (.snd (v s))) fun fhst =>
         letV (.snd (.snd (v s))) fun mst =>
         bindV (liftPrimComp (AuthCoreKArmsH.hmRecvKC S F.K_on F.K_ro opk jt fhst mst x sh)) fun _pre =>
         AuthCoreKArmsH.hmPostRunC F.K_on (.succ (.succ (.succ .zero))) .zero
           (.succ (.succ (.succ (.succ .zero)))))
        (.pair (.pair (.fst .v1) .v0) .v2)).eval
        (.cons xv (.cons sR (.cons shv (.cons qv .nil))))) =
      (fun tv => (tv, embedVal idealShadowTy (shOf P (hmOutIdealS tv)))) <$>
        simulateQ (φHm P)
          ((AuthCoreKArms.liftPrfHmac1
            (letV (.fst (.var .zero)) fun s =>
             letV (.snd (.var (.succ .zero))) fun x =>
             letV (.fst (v s)) fun jt =>
             letV (.fst (.snd (v s))) fun fhst =>
             letV (.snd (.snd (v s))) fun mst =>
             bindV (liftPrimComp (AuthCoreKArms.hmRecvKC S F.K_on F.K_ro opk jt fhst mst x)) fun _pre =>
             AuthCoreKArms.hmPostRunC F.K_on (.succ (.succ (.succ .zero))) .zero)
            (.pair (.fst .v1) .v0)).eval
            (.cons xv (.cons sR (.cons qv .nil)))) := by
  rw [liftPrfHmac1H_eval, liftPrfHmac1_eval, simulateQ_map, simulateQ_map,
    simulateQ_evalPrfHmac1, simulateQ_evalPrfHmac1, toCostedHm_map, toCostedHm_map,
    toCostedHm_map, Functor.map_map]
  apply congrArg toCostedHm
  simp only [Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get,
    AuthCoreKArmsH.hmRecvKC, AuthCoreKArms.hmRecvKC]
  rw [projVal_pair (a := .prod hmStTy recvQTy) (b := idealShadowTy),
    projVal_pair (a := hmStTy) (b := recvQTy)]
  simp only [letV_eval, bindV_eval, v, Expr.eval, ckx_step_wk, ckx_refl_wk,
    ckx_get_succ, ckx_get_zero, simulateQ_bind, map_bind]
  rw [simulateQ_liftPrimComp P, simulateQ_liftPrimComp P]
  have hI0 : ShElimInv P (projVal idealShadowTy shv) (projVal hmStTy sR.1).2.1.1.2.2.2 := by
    simpa only [HmElimInv, hmIdealS_eq_projVal] using hInv
  have hSh0 : projVal idealShadowTy shv = shOf P (projVal hmStTy sR.1).2.1.1.2.2.2 := hI0
  rw [hmRecv_elim (P := P) (hI := by
      simpa only [ahsIdealSessions, ahsfHybrid, v, Expr.eval,
        ckx_step_wk, ckx_refl_wk, ckx_get_succ, ckx_get_zero] using hI0),
    embedPrim_map, bind_map_left]
  refine bind_eq_bind_leaves ?_
      (holdsOnLeaves_embedPrim_elim0 P (hmRecvKC_idealS S F.K_on F.K_ro opk _ _ _ _ _))
      fun preVal hLeaf => ?_
  · apply congrArg embedPrim; apply congrArg (simulateQ (primElim0 P))
    exact hmRecvKC_ce (hjt := rfl) (hfhst := rfl) (hmst := rfl) (hx := rfl)
  rcases preVal with res | cont
  · dsimp only [HmRecvPreLeafOk] at hLeaf
    simp only [ckx_step_wk, ckx_refl_wk, ckx_get_succ, ckx_get_zero] at hLeaf
    have hSh1 : projVal idealShadowTy shv = shOf P res.1.2.1.2.2.2 := by rw [hLeaf]; exact hSh0
    simp only [withShK, Sum.map_inl, AuthCoreKArmsH.hmPostRunC, AuthCoreKArms.hmPostRunC,
      caseSumV_eval, comp_ret_eval, v, Expr.eval, ckx_step_wk, ckx_refl_wk,
      ckx_get_succ, ckx_get_zero, simulateQ_pure, map_pure, hmOutIdealS_embedVal, hSh1]
    rfl
  · exact False.elim hLeaf

private theorem prfHmac1KeyKindProgH_init_sim (S : Setup) (b : QueryBudget) (P : Primitives)
    (x : Unit) :
    simulateQ (φHm P)
        (Prod.map id Prod.fst <$>
          ((AuthCoreKArmsH.prfHmac1KeyKindProgH S b).init.eval (.cons x .nil))) =
      simulateQ (φHm P)
        ((AuthCoreKArms.prfHmac1KeyKindProg S b).init.eval (.cons x .nil)) ∧
    ∀ as' ∈ support (simulateQ (φHm P)
        ((AuthCoreKArmsH.prfHmac1KeyKindProgH S b).init.eval (.cons x .nil))),
      HmElimInv P as'.2 := by
  dsimp only [AuthCoreKArmsH.prfHmac1KeyKindProgH, AuthCoreKArms.prfHmac1KeyKindProg]
  refine ⟨?_, ?_⟩
  · rw [shadowInitC_eval, Functor.map_map]
    have hEq : (AuthCoreKArmsH.prfHmacKindInitC S b).eval (.cons x .nil) =
        (AuthCoreKArms.prfHmacKindInitC S b).eval (.cons x .nil) := rfl
    rw [hEq]
    simp only [Prod.map, id_eq, Prod.mk.eta]
    exact congrArg (simulateQ (φHm P)) (id_map _)
  · intro as' has'
    have h0 := mem_support_simulateQ (φHm P) _ has'
    rw [shadowInitC_eval, support_map, Set.mem_image] at h0
    obtain ⟨p, hp, rfl⟩ := h0
    dsimp only [AuthCoreKArmsH.prfHmacKindInitC, Comp.eval] at hp
    rw [mem_support_bind_iff] at hp
    obtain ⟨u, hu, hp2⟩ := hp
    have huMap : u ∈ support (embedVal (.prod .unit hmStTy) <$>
        (hmInitCK S b.q_total).eval (.cons () .nil)) := by
      rwa [← mapComp_eval tlPrfHmac (hmInitCK S b.q_total)
        (comp_queries_zero_of_zero (fun _ => rfl) _) (.cons () .nil)]
    rw [support_map, Set.mem_image] at huMap
    obtain ⟨v0, hv0, rfl⟩ := huMap
    simp only [hmInitCK, bindV_eval, Comp.eval, mem_support_bind_iff,
      mem_support_pure_iff] at hv0
    rcases hv0 with ⟨jt, _, secb, _, rfl⟩
    simp only [Expr.eval, Env.get, Expr.v0, mem_support_pure_iff] at hp2
    subst hp2
    dsimp only [HmElimInv, ShElimInv, hmIdealS, Expr.eval]
    rw [embedVal_snd, embedVal_snd, embedVal_fst, projVal_embedVal]
    rfl

private abbrev HmHandleGoal (S : Setup) (b : QueryBudget) (P : Primitives)
    (sR : (Ty.prod (embedTy hmStTy) roBothAvlTy).denote) (shv : shA.denote)
    (t : AuthQuery S) : Prop :=
  let F := AuthKindFuels.ofBudget S b
  simulateQ (φHm P) (Prod.map id Prod.fst <$>
      (AuthCoreKArmsH.prfHmacKindHandleC S F).eval
        (.cons (sR, shv) (.cons ((authCodec S).qenc t) .nil))) =
    simulateQ (φHm P)
      ((AuthCoreKArms.prfHmacKindHandleC S F).eval
        (.cons sR (.cons ((authCodec S).qenc t) .nil))) ∧
  ∀ p ∈ support (simulateQ (φHm P)
      ((AuthCoreKArmsH.prfHmacKindHandleC S F).eval
        (.cons (sR, shv) (.cons ((authCodec S).qenc t) .nil)))),
    HmElimInv P p.2

private theorem prfHmHandle_roQuery_idealS (S : Setup) (F : AuthKindFuels)
    (xv : (_root_.ReductionDsl.PB 192).denote)
    (sR : (Ty.prod (embedTy hmStTy) roBothAvlTy).denote) (qv : ((authCodec S).Q).denote)
    (p : ((authCodec S).R.prod ((embedTy hmStTy).prod roBothAvlTy)).denote)
    (hp : p ∈ support (((AuthCoreK.roFixedShadowArmC aiPrfHmac F.K_cap
        (.pair (.fst (.snd (.fst .v1))) (.snd .v1)) .v0).bind
      (Comp.ret (.pair (.fst .v0) (AuthCoreKArms.hmRebuildE (.fst .v2) (.snd .v0))))).eval
        (.cons xv (.cons sR (.cons qv .nil))))) :
    hmIdealS p.2 = hmIdealS sR := by
  obtain ⟨roOut, hro, rfl⟩ := mem_support_bind_ret _ _ _ p hp
  exact roFixedShadowArmC_idealS aiPrfHmac F.K_cap _ _ _ roOut hro

private theorem prfHmHandle_roRootQuery_idealS (S : Setup) (F : AuthKindFuels)
    (xv : ((_root_.ReductionDsl.PB 32).prod (_root_.ReductionDsl.PB 32)).denote)
    (sR : (Ty.prod (embedTy hmStTy) roBothAvlTy).denote) (qv : ((authCodec S).Q).denote)
    (p : ((authCodec S).R.prod ((embedTy hmStTy).prod roBothAvlTy)).denote)
    (hp : p ∈ support (((AuthCoreK.roRootFixedShadowArmC aiPrfHmac F.K_cap
        (.pair (.fst (.snd (.fst .v1))) (.snd .v1)) .v0).bind
      (Comp.ret (.pair (.fst .v0) (AuthCoreKArms.hmRebuildE (.fst .v2) (.snd .v0))))).eval
        (.cons xv (.cons sR (.cons qv .nil))))) :
    hmIdealS p.2 = hmIdealS sR := by
  obtain ⟨roOut, hro, rfl⟩ := mem_support_bind_ret _ _ _ p hp
  exact roRootFixedShadowArmC_idealS aiPrfHmac F.K_cap _ _ _ roOut hro

set_option linter.constructorNameAsVariable false in
private theorem prfHmHandle_sess (S : Setup) (b : QueryBudget) (P : Primitives)
    (sR : (Ty.prod (embedTy hmStTy) roBothAvlTy).denote) (shv : shA.denote)
    (t : AuthQuery S)
    (hSess : match t with
      | .sendOPK .. | .sendNoOPK .. | .recvOPK .. | .recvNoOPK .. => True
      | _ => False)
    (hInv : HmElimInv P (sR, shv)) :
    HmHandleGoal S b P sR shv t := by
  let F := AuthKindFuels.ofBudget S b
  dsimp only [HmHandleGoal, AuthCoreKArmsH.prfHmacKindHandleC, AuthCoreKArms.prfHmacKindHandleC]
  refine forgetSim_dispatchAuthQ (φHm P) (HmElimInv P) sR shv t
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_
  cases t with
  | sendOPK u i bu m0 m1 =>
    obtain ⟨xv, hD⟩ := dispatchAuthQEval_sendOPK (S := S) u i bu m0 m1
    rw [hD, hD]
    dsimp only [HmElimInv, hmIdealS]
    with_reducible
      exact shadowBindC_sync_sendQ S (φHm P) P
        (fun s : (embedTy hmStTy).denote => (projVal authHybridStateFixedTy s.2.1).1.2.2.2)
        _ _ _ xv sR shv _ (hmSendOnline_pre_elim S F P true xv sR shv _ hInv)
  | sendNoOPK u i bu m0 m1 =>
    obtain ⟨xv, hD⟩ := dispatchAuthQEval_sendNoOPK (S := S) u i bu m0 m1
    rw [hD, hD]
    dsimp only [HmElimInv, hmIdealS]
    with_reducible
      exact shadowBindC_sync_sendQ S (φHm P) P
        (fun s : (embedTy hmStTy).denote => (projVal authHybridStateFixedTy s.2.1).1.2.2.2)
        _ _ _ xv sR shv _ (hmSendOnline_pre_elim S F P false xv sR shv _ hInv)
  | recvOPK k j o msg =>
    obtain ⟨xv, hD⟩ := dispatchAuthQEval_recvOPK (S := S) k j o msg
    rw [hD, hD]
    dsimp only [HmElimInv, hmIdealS]
    with_reducible
      exact shadowBindC_sync_recvQ S (φHm P) P
        (fun s : (embedTy hmStTy).denote => (projVal authHybridStateFixedTy s.2.1).1.2.2.2)
        _ _ _ xv sR shv _ (hmRecvOnline_pre_elim S F P true xv sR shv _ hInv)
  | recvNoOPK k j l msg =>
    obtain ⟨xv, hD⟩ := dispatchAuthQEval_recvNoOPK (S := S) k j l msg
    rw [hD, hD]
    dsimp only [HmElimInv, hmIdealS]
    with_reducible
      exact shadowBindC_sync_recvQ S (φHm P) P
        (fun s : (embedTy hmStTy).denote => (projVal authHybridStateFixedTy s.2.1).1.2.2.2)
        _ _ _ xv sR shv _ (hmRecvOnline_pre_elim S F P false xv sR shv _ hInv)
  | _ => exact False.elim hSess

set_option linter.constructorNameAsVariable false in
private theorem prfHmHandle_other (S : Setup) (b : QueryBudget) (P : Primitives)
    (sR : (Ty.prod (embedTy hmStTy) roBothAvlTy).denote) (shv : shA.denote)
    (t : AuthQuery S)
    (hNotSess : match t with
      | .sendOPK .. | .sendNoOPK .. | .recvOPK .. | .recvNoOPK .. => False
      | _ => True)
    (hInv : HmElimInv P (sR, shv)) :
    HmHandleGoal S b P sR shv t := by
  let F := AuthKindFuels.ofBudget S b
  dsimp only [HmHandleGoal, AuthCoreKArmsH.prfHmacKindHandleC, AuthCoreKArms.prfHmacKindHandleC]
  refine forgetSim_dispatchAuthQ (φHm P) (HmElimInv P) sR shv t
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_
  cases t with
  | sendOPK => exact False.elim hNotSess
  | sendNoOPK => exact False.elim hNotSess
  | recvOPK => exact False.elim hNotSess
  | recvNoOPK => exact False.elim hNotSess
  | initPrin u =>
    obtain ⟨xv, hD⟩ := dispatchAuthQEval_initPrin (S := S) u
    rw [hD, hD, hmBaseArmC_H_eq]
    dsimp only [HmElimInv] at hInv ⊢
    with_reducible
      refine shadowArmC_sim (φHm P) P hmIdealS _ xv sR shv _ hInv ?_
    with_reducible
      refine hmBaseArmC_idealS S (fun fhst u => initPrin1KeyFixedKB F fhst u) ?_ xv sR _
    exact fun _ _ _ h => initPrin1KeyFixedKB_idealS F _ _ _ _ h
  | corruptIK u =>
    obtain ⟨xv, hD⟩ := dispatchAuthQEval_corruptIK (S := S) u
    rw [hD, hD, hmBaseArmC_H_eq]
    dsimp only [HmElimInv] at hInv ⊢
    with_reducible
      refine shadowArmC_sim (φHm P) P hmIdealS _ xv sR shv _ hInv ?_
    with_reducible
      refine hmBaseArmC_idealS S (fun fhst u => corruptFixedKB F fhst u) ?_ xv sR _
    exact fun _ _ _ h => corruptFixedKB_idealS F _ _ _ _ h
  | genSPK u j =>
    obtain ⟨xv, hD⟩ := dispatchAuthQEval_genSPK (S := S) u j
    rw [hD, hD, hmBaseArmC_H_eq]
    dsimp only [HmElimInv] at hInv ⊢
    with_reducible
      refine shadowArmC_sim (φHm P) P hmIdealS _ xv sR shv _ hInv ?_
    with_reducible
      refine hmBaseArmC_idealS S (fun fhst x => genSpkFixedKB F fhst x) ?_ xv sR _
    exact fun _ _ _ h => genSpkFixedKB_idealS F _ _ _ _ h
  | genOPK k j o =>
    obtain ⟨xv, hD⟩ := dispatchAuthQEval_genOPK (S := S) k j o
    rw [hD, hD, hmBaseArmC_H_eq]
    dsimp only [HmElimInv] at hInv ⊢
    with_reducible
      refine shadowArmC_sim (φHm P) P hmIdealS _ xv sR shv _ hInv ?_
    with_reducible
      refine hmBaseArmC_idealS S (fun fhst x => genOpkFixedKB F fhst x) ?_ xv sR _
    exact fun _ _ _ h => genOpkFixedKB_idealS F _ _ _ _ h
  | roQuery sec =>
    obtain ⟨xv, hD⟩ := dispatchAuthQEval_roQuery (S := S) sec
    rw [hD, hD, hmRebuildE_H_eq]
    dsimp only [HmElimInv] at hInv ⊢
    with_reducible
      refine shadowArmC_sim (φHm P) P hmIdealS _ xv sR shv _ hInv ?_
    exact prfHmHandle_roQuery_idealS S F xv sR _
  | roRootQuery rk dh =>
    obtain ⟨xv, hD⟩ := dispatchAuthQEval_roRootQuery (S := S) rk dh
    rw [hD, hD, hmRebuildE_H_eq]
    dsimp only [HmElimInv] at hInv ⊢
    with_reducible
      refine shadowArmC_sim (φHm P) P hmIdealS _ xv sR shv _ hInv ?_
    exact prfHmHandle_roRootQuery_idealS S F xv sR _
  | revealDhSecrets =>
    obtain ⟨xv, hD⟩ := dispatchAuthQEval_revealDhSecrets (S := S)
    rw [hD, hD]
    dsimp only [HmElimInv] at hInv ⊢
    with_reducible
      refine shadowArmC_sim (φHm P) P hmIdealS _ xv sR shv _ hInv ?_
    intro p hp
    change p ∈ support (pure _) at hp
    rw [mem_support_pure_iff] at hp
    subst hp; rfl
  | registerKey sk =>
    obtain ⟨xv, hD⟩ := dispatchAuthQEval_registerKey (S := S) sk
    rw [hD, hD, hmBaseArmC_H_eq]
    dsimp only [HmElimInv] at hInv ⊢
    with_reducible
      refine shadowArmC_sim (φHm P) P hmIdealS _ xv sR shv _ hInv ?_
    with_reducible
      refine hmBaseArmC_idealS S (fun fhst sk => registerFixedKB fhst sk) ?_ xv sR _
    exact fun _ _ _ h => registerFixedKB_idealS _ _ _ _ h

private theorem prfHmac1KeyKindProgH_forgetSim_aux (S : Setup) (b : QueryBudget) (P : Primitives)
    (x : Unit) :
    ForgetSimUnderPhi (φHm P)
      (AuthCoreKArmsH.prfHmac1KeyKindProgH S b)
      (AuthCoreKArms.prfHmac1KeyKindProg S b)
      Prod.fst (m := 0) (fun _ _ => False) (fun _ => 0) x
      (fun _ s' => HmElimInv P s') where
  hInit := prfHmac1KeyKindProgH_init_sim S b P x
  hFinish := fun _ s' bOut _ _ => by
    rcases s' with ⟨sR, shv⟩
    dsimp only [AuthCoreKArmsH.prfHmac1KeyKindProgH, AuthCoreKArms.prfHmac1KeyKindProg]
    rw [shadowFstC_eval]
    rfl
  hHandle := fun _ s' t _ _ hInv => by
    rcases s' with ⟨sR, shv⟩
    dsimp only [AuthCoreKArmsH.prfHmac1KeyKindProgH, AuthCoreKArms.prfHmac1KeyKindProg]
    cases t with
    | sendOPK u i bu m0 m1 => exact prfHmHandle_sess S b P sR shv (.sendOPK u i bu m0 m1) trivial hInv
    | sendNoOPK u i bu m0 m1 => exact prfHmHandle_sess S b P sR shv (.sendNoOPK u i bu m0 m1) trivial hInv
    | recvOPK k j o msg => exact prfHmHandle_sess S b P sR shv (.recvOPK k j o msg) trivial hInv
    | recvNoOPK k j l msg => exact prfHmHandle_sess S b P sR shv (.recvNoOPK k j l msg) trivial hInv
    | initPrin u => exact prfHmHandle_other S b P sR shv (.initPrin u) trivial hInv
    | corruptIK u => exact prfHmHandle_other S b P sR shv (.corruptIK u) trivial hInv
    | genSPK u j => exact prfHmHandle_other S b P sR shv (.genSPK u j) trivial hInv
    | genOPK k j o => exact prfHmHandle_other S b P sR shv (.genOPK k j o) trivial hInv
    | roQuery sec => exact prfHmHandle_other S b P sR shv (.roQuery sec) trivial hInv
    | roRootQuery rk dh => exact prfHmHandle_other S b P sR shv (.roRootQuery rk dh) trivial hInv
    | revealDhSecrets => exact prfHmHandle_other S b P sR shv .revealDhSecrets trivial hInv
    | registerKey sk => exact prfHmHandle_other S b P sR shv (.registerKey sk) trivial hInv

/-- **One-stage `ForgetSimUnderPhi` witness** for `prfHmac1KeyKindProgH` over `primElimL`. -/
theorem prfHmac1KeyKindProgH_forgetSim (S : Setup) (b : QueryBudget) (P : Primitives)
    (x : Unit) :
    ForgetSimUnderPhi (primElimL prfHmacSpec P)
      (AuthCoreKArmsH.prfHmac1KeyKindProgH S b)
      (AuthCoreKArms.prfHmac1KeyKindProg S b)
      Prod.fst (m := 0) (fun _ _ => False) (fun _ => 0) x
      (fun _ s' => HmElimInv P s') :=
  prfHmac1KeyKindProgH_forgetSim_aux S b P x

/-- **Program-level `primElimL` equality** for `prfHmac1KeyKindProgH`. -/
theorem prfHmac1KeyKindProgH_elim (S : Setup) (b : QueryBudget) (P : Primitives)
    (A : Unit → OracleComp (unifSpec + authSpec S) Bool) (x : Unit) :
    simulateQ (primElimL prfHmacSpec P)
        ((AuthCoreKArmsH.prfHmac1KeyKindProgH S b).eval A x) =
      simulateQ (primElimL prfHmacSpec P)
        ((AuthCoreKArms.prfHmac1KeyKindProg S b).eval A x) :=
  (prfHmac1KeyKindProgH_forgetSim S b P x).eval_eq (primElimL prfHmacSpec P) A
    fun _ j => j.elim0

/-- **Challenger-level `simulateQ` equality** for any implementation absorbing `primElimL`. -/
theorem prfHmac1KeyKindProgH_simulateQ_eval_eq (S : Setup) (b : QueryBudget) (P : Primitives)
    {mm : Type → Type} [Monad mm] [LawfulMonad mm]
    (impl : QueryImpl (PrimBaseSpec + prfHmacSpec) mm)
    (hAbs : ∀ q, simulateQ impl (primElimL prfHmacSpec P q) = impl q)
    (A : Unit → OracleComp (unifSpec + authSpec S) Bool) (x : Unit) :
    simulateQ impl ((AuthCoreKArmsH.prfHmac1KeyKindProgH S b).eval A x) =
      simulateQ impl ((AuthCoreKArms.prfHmac1KeyKindProg S b).eval A x) :=
  (prfHmac1KeyKindProgH_forgetSim S b P x).simulateQ_eval_eq impl hAbs A fun _ j => j.elim0

/-- `prfHmacExp` agrees when the adversaries agree after `primElimL prfHmacSpec P`. -/
theorem prfHmacExp_congr_primElim (P : Primitives) (A₁ A₂ : PrfHmacAdv)
    (h : simulateQ (primElimL prfHmacSpec P) A₁.run =
      simulateQ (primElimL prfHmacSpec P) A₂.run) :
    prfHmacExp P A₁ = prfHmacExp P A₂ := by
  unfold prfHmacExp
  refine bind_congr fun secb => bind_congr fun k => ?_
  dsimp only
  rw [← simulateQ_simulateQ_of_absorb (primElimL prfHmacSpec P) _
      (absorb_primBaseImpl_liftTarget_add P _) A₁.run, h,
    simulateQ_simulateQ_of_absorb (primElimL prfHmacSpec P) _
      (absorb_primBaseImpl_liftTarget_add P _) A₂.run]

theorem prfHmac_congr_primElim (P : Primitives) (A₁ A₂ : PrfHmacAdv)
    (h : simulateQ (primElimL prfHmacSpec P) A₁.run =
      simulateQ (primElimL prfHmacSpec P) A₂.run) :
    PrfHmac P A₁ = PrfHmac P A₂ := by
  unfold PrfHmac
  rw [prfHmacExp_congr_primElim P A₁ A₂ h]

end HmProgram

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthPrfHmKHRefine
