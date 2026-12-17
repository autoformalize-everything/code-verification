/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.StepSimUnder -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfShadowRefine -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfSendShadowRefine -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArms -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimPrfBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthPrfKArmsRefine
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthPrfMkHmArmsElim
meta import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthPrfMkHmArmsElim
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthPrfMkKHRefine
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthPrfHmKHRefine
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShcrKHRefine
public meta import Lean -- shake: keep

/-!
# Program-Level Elimination Refinement for Hoisted One-Key `Auth` `PrfChainKey` and `AeadIndCpa`

Closes the pure-DSL `primElim0` refinements for the remaining two hoisted `Auth` reductions:

1. **`prfCk1KeyKindProgH` (`prfCk1KeyKindProgH_forgetSim`, `prfCk1KeyKindProgH_elim`,
   `prfCk1KeyKindProgH_simulateQ_eval_eq`):**
   One-stage `ForgetSimUnder (primElim0 P)` from `AuthCoreKArms.prfCk1KeyKindProg S b` to
   `AuthCoreKArmsH.prfCk1KeyKindProgH S b` via `liftCk P`.
2. **`aeadCpa1KeyKindProgH` (`aeadCpa1KeyKindProgH_forgetSim`, `aeadCpa1KeyKindProgH_eval1_elim`,
   `aeadCpa1KeyKindProgH_eval2_elim`, `aeadCpa1KeyKindProgH_simulateQ_eval_bind_eq`):**
   Two-stage `TwoStageForgetSimUnder (primElim0 P)` from `AuthCoreKArms.aeadCpa1KeyKindProg S b`
   to `AuthCoreKArmsH.aeadCpa1KeyKindProgH S b` via `forgetπ := id` and `forgetσ := liftCpa P`.
-/

public section

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCkCpaKHRefine

open OracleSpec OracleComp
open _root_.ReductionDsl (Comp Env Expr Iface Mid Ops PB Sig Ty Var pqAtomicOps pqAtomicSig)
open Computational.Proofs.ReductionDsl.StepSim (bind_congr_support mem_support_simulateQ)
open Computational.Proofs.ReductionDsl.StepSimTwoStage (MidSimInv forgetMid forgetPreOut)
open Computational.Proofs.ReductionDsl.StepSimUnder (ForgetSimUnder TwoStageForgetSimUnder)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiAuthPrim compRename compRename_eval
  comp_queries_zero_of_zero embedEnv embedTy embedVal embedVal_projVal exprRename exprRename_eval
  liftRen mapComp mapComp_eval mapExpr projVal projVal_embedVal tlAuthPrim)
open _root_.SignalPqxdh (AuthQuery Bytes PrimBaseSpec Primitives QueryBudget Setup authMaxAdLen
  authMaxMsgLen authMaxWireLen authSpec)
open _root_.SignalPqxdh.Costed (authCodec pqAuthPrimIface)
open _root_.SignalPqxdh.LegacyCosted (B pqPrimIface pqSig pqxdhOps)
open _root_.SignalPqxdh.Security.ReductionDsl (HoldsOnLeaves)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (Ext PT RSF aNone ahsBase ahsIdealSessions
  ahsInitKemRecs ahsMk ahsRecvKemRecs ahsUpd ahsfHybrid ahsfMk ahsfMkSlots ahsfRecvCount ahsfSlots
  ahsfUpd ahsfUpdSlots authHybridStateFixedTy authHybridStateTy authMkSaltCacheTy authRespTy
  authStateTy bindV bindV_eval caseOptV caseOptV_eval caseSumV drKeyTy emptyAuthHybridStFixedE
  finishAuthRecvCkC idealAuthSessionTy idealShadowTy letV letV_eval parFinishTag parHstDec
  preKeyBundleTy preKeyMsgTy prepareAuthHybridRecvC preparedAuthRecvTy prfCkInitDslK prfCkStTy
  recvFinishResTy recvFinishTagRunC recvFinishTagTy recvQTy sendQTy stUpd v)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthAead (cpaDefaultChC cpaFinishC cpaInitC
  cpaPayloadTy cpaPreTy cpaResumeC cpaResumeHC cpaSlotSendResTy cpaStTy finishCpaC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfShadowRefine (ShElimInv)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfSendShadowRefine (cpaResume_elim
  shOf withShF withShR)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim (primElim0)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shPostRen
  shPreRen shadowArmC shadowBind2C shadowBindC shadowFstC shadowInitC skipShadowRen)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  aNoneAtomicE authFixedAtomicTy authFixedShadowStTy authRecvQAtomicTy authRespAtomicTy
  authSendQAtomicTy corruptFixedKB dispatchAuthQ emptyRoBothAvlE fixedRoCacheE fixedRootRoCacheE
  genOpkFixedKB genSpkFixedKB initPrin1KeyFixedKB liftExpr1 registerFixedKB roBothAvlTy
  roFixedShadowArmC roListAtomicTy roRootFixedShadowArmC roRootListAtomicTy syncFixedShadowRespC
  syncRoBothC syncRoHeadB192C syncRoHeadPair32C)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase (
  dispatchAuthQEval dispatchAuthQ_eval_qenc)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimPrfBase (
  AllLeaves_mem_support allLeaves_of_holdsOnLeaves)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (shA)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShcrKHRefine (
  liftAuthPrim1H_eval liftAuthPrim1_eval)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthPrfKArmsRefine (
  authCkRecv_elim authCkSend_elim cpaRecvTailK cpaRecv_elim cpaSendSlot_elim withShC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthPrfMkHmArmsElim (
  ce_anyM ce_bind ce_caseOpt ce_caseSum ce_consumeFirstM ce_findM ce_foldM ce_ite ce_iter ce_mapM
  ce_query ce_ret ce_sample checkBundleSpkHonIdealC_ce ckx_get_succ ckx_get_zero ckx_refl_wk
  ckx_step_wk ee_add ee_and ee_anyB ee_appendL ee_caseOpt ee_caseSum ee_cons ee_divK ee_eqN
  ee_findB ee_foldrB ee_fst ee_inl ee_inr ee_ite ee_len ee_letE ee_lt ee_mapB ee_modK ee_mulK
  ee_not ee_op ee_pair ee_snd ee_some ee_sub ee_take ee_tconst ee_tget ee_tset findHonestC_ce
  finishAuthHybridSendC_ce hkdfRoC_ce isAdvRegC_ce isGameOpkC_ce isGameSpkC_ce koskBundleOkC_ce
  koskSenderOkC_ce matchIdealAuthHandshakeC_ce matchSentNoOPKC_ce matchSentOPKC_ce
  prepareAuthHybridRecvC_ce recvFinishTagRunC_ce resolveSigPkC_ce rootRoC_ce sampAtCkC_ce)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthPrfMkKHRefine (IdealList
  bind_eq_bind_support caseSumV_eval comp_ret_eval corruptFixedKB_idealS
  dispatchAuthQEval_corruptIK dispatchAuthQEval_genOPK dispatchAuthQEval_genSPK
  dispatchAuthQEval_initPrin dispatchAuthQEval_recvNoOPK dispatchAuthQEval_recvOPK
  dispatchAuthQEval_registerKey dispatchAuthQEval_revealDhSecrets dispatchAuthQEval_roQuery
  dispatchAuthQEval_roRootQuery dispatchAuthQEval_sendNoOPK dispatchAuthQEval_sendOPK embedVal_fst
  embedVal_snd genOpkFixedKB_idealS genSpkFixedKB_idealS hl_bindV' hl_bindV_leaves hl_caseOptV'
  hl_caseOptV_eq hl_caseSumV' hl_caseSumV_eq hl_ite' hl_letV' hl_letV_eq' hl_ret'
  initPrin1KeyFixedKB_idealS mem_support_bind_ret projVal_pair registerFixedKB_idealS
  roFixedShadowArmC_idealS roRootFixedShadowArmC_idealS shadowArmC_eval shadowBindC_eval
  shadowFstC_eval shadowInitC_eval)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthPrfHmKHRefine (
  checkBundleProvenanceExactC_ce spkHonIdealFromPeerC_ce)

/-! ## 1. `AuthShadowWrapH.shadowBind2C` evaluation and generic lift combinators -/

section ShadowWrapCombinators

private theorem shadowBind2C_eval {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {a σR sh t r₁ r : Ty S₀} {Γ : List (Ty S₀)}
    (pre : Comp O I (a :: σR :: sh :: Γ) (.prod t sh))
    (post1 : Comp O I (t :: a :: σR :: Γ) r₁)
    (post2 : Comp O I (r₁ :: a :: σR :: Γ) (.prod r σR))
    (xv : a.denote) (sR : σR.denote) (shv : sh.denote) (ρ : Env Γ) :
    (shadowBind2C pre post1 post2).eval (.cons xv (.cons (sR, shv) ρ)) =
      pre.eval (.cons xv (.cons sR (.cons shv ρ))) >>= fun p =>
        (post1.eval (.cons p.1 (.cons xv (.cons sR ρ))) >>= fun u =>
          post2.eval (.cons u (.cons xv (.cons sR ρ)))) >>= fun q =>
          pure (q.1, (q.2, p.2)) := by
  simp only [shadowBind2C, Comp.eval, Expr.eval, Env.get, pure_bind]
  rw [compRename_eval pre (shPreRen (σH := .prod σR sh)) (.cons xv (.cons sR (.cons shv ρ)))
    (.cons shv (.cons sR (.cons xv (.cons (sR, shv) ρ))))
    fun | .zero => rfl | .succ .zero => rfl | .succ (.succ .zero) => rfl
        | .succ (.succ (.succ _)) => rfl]
  refine bind_congr fun p => ?_
  have h12 :
      ((compRename (shPostRen (p := .prod t sh) (σH := .prod σR sh)) post1).eval
          (.cons p.1 (.cons p (.cons shv (.cons sR (.cons xv (.cons (sR, shv) ρ)))))) >>= fun u =>
        (compRename (shPostRen (p := .prod t sh) (σH := .prod σR sh)) post2).eval
          (.cons u (.cons p (.cons shv (.cons sR (.cons xv (.cons (sR, shv) ρ))))))) =
      (post1.eval (.cons p.1 (.cons xv (.cons sR ρ))) >>= fun u =>
        post2.eval (.cons u (.cons xv (.cons sR ρ)))) := by
    rw [compRename_eval post1 (shPostRen (p := .prod t sh) (σH := .prod σR sh))
      (.cons p.1 (.cons xv (.cons sR ρ)))
      (.cons p.1 (.cons p (.cons shv (.cons sR (.cons xv (.cons (sR, shv) ρ))))))
      fun | .zero => rfl | .succ .zero => rfl | .succ (.succ .zero) => rfl
          | .succ (.succ (.succ _)) => rfl]
    refine bind_congr fun u => ?_
    exact compRename_eval post2 (shPostRen (p := .prod t sh) (σH := .prod σR sh))
      (.cons u (.cons xv (.cons sR ρ)))
      (.cons u (.cons p (.cons shv (.cons sR (.cons xv (.cons (sR, shv) ρ))))))
      fun | .zero => rfl | .succ .zero => rfl | .succ (.succ .zero) => rfl
          | .succ (.succ (.succ _)) => rfl
  rw [h12]

private theorem shadowArmC_lift {ι : Type} {T : OracleSpec.{0, 0} ι} {I : Iface pqAtomicSig T}
    (φ : QueryImpl T (OracleComp T)) (P : Primitives)
    {a σR R Q : Ty pqAtomicSig}
    (idealS : σR.denote → List idealAuthSessionTy.denote)
    (lift : σR.denote → (Ty.prod σR shA).denote)
    (hLift : ∀ s, lift s = (s, embedVal idealShadowTy (shOf P (idealS s))))
    (arm : Comp pqAtomicOps I [a, σR, Q] (.prod R σR))
    (xv : a.denote) (sR : σR.denote) (qv : Q.denote)
    (hPres : ∀ p ∈ support (arm.eval (.cons xv (.cons sR (.cons qv .nil)))),
      idealS p.2 = idealS sR) :
    Prod.map id lift <$> simulateQ φ (arm.eval (.cons xv (.cons sR (.cons qv .nil)))) =
      simulateQ φ ((shadowArmC arm).eval (.cons xv (.cons (lift sR) (.cons qv .nil)))) := by
  rw [hLift sR, shadowArmC_eval, simulateQ_map, ← simulateQ_map, ← simulateQ_map]
  refine congrArg (simulateQ φ) ?_
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  refine bind_congr_support _ _ _ fun p hp => ?_
  rcases p with ⟨r, s⟩
  dsimp only [Function.comp_apply, Prod.map, id_eq]
  rw [hLift s, hPres (r, s) hp]

private theorem shadowBindC_lift {ι : Type} {T : OracleSpec.{0, 0} ι} {I : Iface pqAtomicSig T}
    (φ : QueryImpl T (OracleComp T)) (P : Primitives)
    {a σR t R Q : Ty pqAtomicSig}
    (idealS : σR.denote → List idealAuthSessionTy.denote)
    (tIdealS : t.denote → List idealAuthSessionTy.denote)
    (pre : Comp pqAtomicOps I [a, σR, shA, Q] (.prod t shA))
    (preN : Comp pqAtomicOps I [a, σR, Q] t)
    (post : Comp pqAtomicOps I [t, a, σR, Q] (.prod R σR))
    (xv : a.denote) (sR : σR.denote) (qv : Q.denote)
    (hPre : simulateQ φ
        (pre.eval (.cons xv (.cons sR (.cons (embedVal idealShadowTy (shOf P (idealS sR)))
          (.cons qv .nil))))) =
      (fun tv => (tv, embedVal idealShadowTy (shOf P (tIdealS tv)))) <$>
        simulateQ φ (preN.eval (.cons xv (.cons sR (.cons qv .nil)))))
    (hPost : ∀ (tv : t.denote) (q : (Ty.prod R σR).denote),
      q ∈ support (post.eval (.cons tv (.cons xv (.cons sR (.cons qv .nil))))) →
        idealS q.2 = tIdealS tv) :
    let lift := fun s : σR.denote => (s, embedVal idealShadowTy (shOf P (idealS s)))
    Prod.map id lift <$>
        simulateQ φ ((Comp.bind preN post).eval (.cons xv (.cons sR (.cons qv .nil)))) =
      simulateQ φ ((shadowBindC pre post).eval (.cons xv (.cons (lift sR) (.cons qv .nil)))) := by
  intro lift
  rw [shadowBindC_eval, simulateQ_bind, hPre, bind_map_left, Comp.eval, simulateQ_bind, map_bind]
  refine bind_congr fun tv => ?_
  rw [simulateQ_map, ← simulateQ_map, ← simulateQ_map]
  refine congrArg (simulateQ φ) ?_
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  refine bind_congr_support _ _ _ fun q hq => ?_
  rcases q with ⟨r, s⟩
  dsimp only [Function.comp_apply, Prod.map, id_eq, lift]
  rw [hPost tv (r, s) hq]

private theorem shadowBind2C_lift {ι : Type} {T : OracleSpec.{0, 0} ι} {I : Iface pqAtomicSig T}
    (φ : QueryImpl T (OracleComp T)) (P : Primitives)
    {a σR t r₁ R Q : Ty pqAtomicSig}
    (idealS : σR.denote → List idealAuthSessionTy.denote)
    (tIdealS : t.denote → List idealAuthSessionTy.denote)
    (pre : Comp pqAtomicOps I [a, σR, shA, Q] (.prod t shA))
    (preN : Comp pqAtomicOps I [a, σR, Q] t)
    (post1 : Comp pqAtomicOps I [t, a, σR, Q] r₁)
    (post2 : Comp pqAtomicOps I [r₁, a, σR, Q] (.prod R σR))
    (xv : a.denote) (sR : σR.denote) (qv : Q.denote)
    (hPre : simulateQ φ
        (pre.eval (.cons xv (.cons sR (.cons (embedVal idealShadowTy (shOf P (idealS sR)))
          (.cons qv .nil))))) =
      (fun tv => (tv, embedVal idealShadowTy (shOf P (tIdealS tv)))) <$>
        simulateQ φ (preN.eval (.cons xv (.cons sR (.cons qv .nil)))))
    (hPost : ∀ (tv : t.denote) (u : r₁.denote) (q : (Ty.prod R σR).denote),
      u ∈ support (post1.eval (.cons tv (.cons xv (.cons sR (.cons qv .nil))))) →
      q ∈ support (post2.eval (.cons u (.cons xv (.cons sR (.cons qv .nil))))) →
        idealS q.2 = tIdealS tv) :
    let lift := fun s : σR.denote => (s, embedVal idealShadowTy (shOf P (idealS s)))
    Prod.map id lift <$>
        simulateQ φ ((Comp.bind (Comp.bind preN post1) post2).eval
          (.cons xv (.cons sR (.cons qv .nil)))) =
      simulateQ φ
        ((shadowBind2C pre post1 post2).eval (.cons xv (.cons (lift sR) (.cons qv .nil)))) := by
  intro lift
  rw [shadowBind2C_eval, simulateQ_bind, hPre, bind_map_left, Comp.eval, Comp.eval, bind_assoc,
    simulateQ_bind, map_bind]
  refine bind_congr fun tv => ?_
  have hBind :
      ((post1.eval (.cons tv (.cons xv (.cons sR (.cons qv .nil)))) >>= fun u =>
        post2.eval (.cons u (.cons xv (.cons sR (.cons qv .nil))))) >>=
          fun q => pure (q.1, (q.2, embedVal idealShadowTy (shOf P (tIdealS tv))))) =
      Prod.map id lift <$>
        (post1.eval (.cons tv (.cons xv (.cons sR (.cons qv .nil)))) >>= fun u =>
          post2.eval (.cons u (.cons xv (.cons sR (.cons qv .nil))))) := by
    rw [map_eq_bind_pure_comp, bind_assoc, bind_assoc]
    refine bind_congr_support _ _ _ fun u hu => ?_
    refine bind_congr_support _ _ _ fun q hq => ?_
    rcases q with ⟨r, s⟩
    dsimp only [Function.comp_apply, Prod.map, id_eq, lift]
    rw [hPost tv u (r, s) hu hq]
  rw [hBind, simulateQ_map]

private theorem comp_bind_eval {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I Γ a) (k : Comp pqAtomicOps I (a :: Γ) b) (ρ : Env Γ) :
    (Comp.bind c k).eval ρ = (c.eval ρ >>= fun x => k.eval (.cons x ρ)) := rfl

private theorem comp_ret_atomic_eval {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {a : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ a) (ρ : Env Γ) :
    (Comp.ret e : Comp pqAtomicOps I Γ a).eval ρ = pure (e.eval ρ) := rfl

private theorem comp_bind_ret_eval {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    (m : Comp pqAtomicOps I Γ a) (e : Expr pqAtomicOps (a :: Γ) b) (ρ : Env Γ) :
    (Comp.bind m (.ret e)).eval ρ = (fun x => e.eval (.cons x ρ)) <$> m.eval ρ := by
  simp only [Comp.eval, map_eq_bind_pure_comp, Function.comp_def]

private theorem liftExpr1_eval {a b : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqxdhOps [a] b) (argE : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) :
    (liftExpr1 e argE).eval ρ =
      (mapExpr e : Expr pqAtomicOps [embedTy a] (embedTy b)).eval (.cons (argE.eval ρ) .nil) := by
  dsimp only [liftExpr1, Expr.eval]
  exact exprRename_eval _ _ _ _ (fun | .zero => rfl | .succ v' => nomatch v')

private theorem syncRoBothC_eval_eq {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (cap : ℕ) {Γ₁ Γ₂ : List (Ty pqAtomicSig)}
    (r1 : Expr pqAtomicOps Γ₁ roListAtomicTy)
    (rt1 : Expr pqAtomicOps Γ₁ roRootListAtomicTy)
    (rb1 : Expr pqAtomicOps Γ₁ roBothAvlTy)
    (r2 : Expr pqAtomicOps Γ₂ roListAtomicTy)
    (rt2 : Expr pqAtomicOps Γ₂ roRootListAtomicTy)
    (rb2 : Expr pqAtomicOps Γ₂ roBothAvlTy)
    (ρ₁ : Env Γ₁) (ρ₂ : Env Γ₂)
    (hr : r1.eval ρ₁ = r2.eval ρ₂)
    (hrt : rt1.eval ρ₁ = rt2.eval ρ₂)
    (hrb : rb1.eval ρ₁ = rb2.eval ρ₂) :
    (syncRoBothC (I := I) cap r1 rt1 rb1).eval ρ₁ =
      (syncRoBothC (I := I) cap r2 rt2 rb2).eval ρ₂ := by
  dsimp only [syncRoBothC]
  rw [comp_bind_eval, comp_bind_eval, comp_ret_atomic_eval, comp_ret_atomic_eval,
    pure_bind, pure_bind]
  dsimp only [Expr.eval]
  rw [hr, hrt, hrb]
  let k0 : Comp pqAtomicOps I [.prod roListAtomicTy (.prod roRootListAtomicTy roBothAvlTy)]
      roBothAvlTy :=
    .bind (syncRoHeadB192C cap (.fst .v0) (.fst (.snd (.snd .v0))))
      (.bind (syncRoHeadPair32C cap (.fst (.snd .v1)) (.snd (.snd (.snd .v1))))
        (.ret (.pair .v1 .v0)))
  have hk1 : (.bind (syncRoHeadB192C cap (.fst .v0) (.fst (.snd (.snd .v0))))
      (.bind (syncRoHeadPair32C cap (.fst (.snd .v1)) (.snd (.snd (.snd .v1))))
        (.ret (.pair .v1 .v0))) :
      Comp pqAtomicOps I (.prod roListAtomicTy (.prod roRootListAtomicTy roBothAvlTy) :: Γ₁)
        roBothAvlTy) =
    compRename AuthCoreKArms.dropShadow0 k0 := rfl
  have hk2 : (.bind (syncRoHeadB192C cap (.fst .v0) (.fst (.snd (.snd .v0))))
      (.bind (syncRoHeadPair32C cap (.fst (.snd .v1)) (.snd (.snd (.snd .v1))))
        (.ret (.pair .v1 .v0))) :
      Comp pqAtomicOps I (.prod roListAtomicTy (.prod roRootListAtomicTy roBothAvlTy) :: Γ₂)
        roBothAvlTy) =
    compRename AuthCoreKArms.dropShadow0 k0 := rfl
  rw [hk1, hk2,
    compRename_eval k0 _ (.cons (r2.eval ρ₂, (rt2.eval ρ₂, rb2.eval ρ₂)) .nil) _
      (fun | .zero => rfl),
    compRename_eval k0 _ (.cons (r2.eval ρ₂, (rt2.eval ρ₂, rb2.eval ρ₂)) .nil) _
      (fun | .zero => rfl)]

private theorem syncRoBothC_fixed_eval_eq {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (cap : ℕ) {Γ₁ Γ₂ : List (Ty pqAtomicSig)}
    (fhst1 : Expr pqAtomicOps Γ₁ authFixedAtomicTy)
    (rb1 : Expr pqAtomicOps Γ₁ roBothAvlTy)
    (fhst2 : Expr pqAtomicOps Γ₂ authFixedAtomicTy)
    (rb2 : Expr pqAtomicOps Γ₂ roBothAvlTy)
    (ρ₁ : Env Γ₁) (ρ₂ : Env Γ₂)
    (hfhst : fhst1.eval ρ₁ = fhst2.eval ρ₂)
    (hrb : rb1.eval ρ₁ = rb2.eval ρ₂) :
    (syncRoBothC (I := I) cap (fixedRoCacheE fhst1) (fixedRootRoCacheE fhst1) rb1).eval ρ₁ =
      (syncRoBothC (I := I) cap (fixedRoCacheE fhst2) (fixedRootRoCacheE fhst2) rb2).eval ρ₂ := by
  refine syncRoBothC_eval_eq cap _ _ _ _ _ _ ρ₁ ρ₂ ?_ ?_ hrb
  · rw [fixedRoCacheE, fixedRoCacheE, liftExpr1_eval, liftExpr1_eval, hfhst]
  · rw [fixedRootRoCacheE, fixedRootRoCacheE, liftExpr1_eval, liftExpr1_eval, hfhst]

private theorem dispatchAuthQ_lift_eq {ι : Type} {T : OracleSpec.{0, 0} ι}
    {I : Iface pqAtomicSig T} {S : Setup} {σR σH outR outH : Ty pqAtomicSig}
    (φ : QueryImpl T (OracleComp T)) (liftOut : outR.denote → outH.denote)
    (sR : σR.denote) (sH : σH.denote) (t : AuthQuery S)
    {a1 a2 : Comp pqAtomicOps I [.nat, σR, (authCodec S).Q] outR}
    {a3 : Comp pqAtomicOps I [.prod .nat .nat, σR, (authCodec S).Q] outR}
    {a4 : Comp pqAtomicOps I [.prod .nat (.prod .nat .nat), σR, (authCodec S).Q] outR}
    {a5 a6 : Comp pqAtomicOps I [authSendQAtomicTy, σR, (authCodec S).Q] outR}
    {a7 a8 : Comp pqAtomicOps I [authRecvQAtomicTy, σR, (authCodec S).Q] outR}
    {a9 : Comp pqAtomicOps I [PB 192, σR, (authCodec S).Q] outR}
    {a10 : Comp pqAtomicOps I [.prod (PB 32) (PB 32), σR, (authCodec S).Q] outR}
    {a11 : Comp pqAtomicOps I [.unit, σR, (authCodec S).Q] outR}
    {a12 : Comp pqAtomicOps I [PB 32, σR, (authCodec S).Q] outR}
    {a1' a2' : Comp pqAtomicOps I [.nat, σH, (authCodec S).Q] outH}
    {a3' : Comp pqAtomicOps I [.prod .nat .nat, σH, (authCodec S).Q] outH}
    {a4' : Comp pqAtomicOps I [.prod .nat (.prod .nat .nat), σH, (authCodec S).Q] outH}
    {a5' a6' : Comp pqAtomicOps I [authSendQAtomicTy, σH, (authCodec S).Q] outH}
    {a7' a8' : Comp pqAtomicOps I [authRecvQAtomicTy, σH, (authCodec S).Q] outH}
    {a9' : Comp pqAtomicOps I [PB 192, σH, (authCodec S).Q] outH}
    {a10' : Comp pqAtomicOps I [.prod (PB 32) (PB 32), σH, (authCodec S).Q] outH}
    {a11' : Comp pqAtomicOps I [.unit, σH, (authCodec S).Q] outH}
    {a12' : Comp pqAtomicOps I [PB 32, σH, (authCodec S).Q] outH}
    (h1 : ∀ xv qv, liftOut <$> simulateQ φ (a1.eval (.cons xv (.cons sR (.cons qv .nil)))) =
      simulateQ φ (a1'.eval (.cons xv (.cons sH (.cons qv .nil)))))
    (h2 : ∀ xv qv, liftOut <$> simulateQ φ (a2.eval (.cons xv (.cons sR (.cons qv .nil)))) =
      simulateQ φ (a2'.eval (.cons xv (.cons sH (.cons qv .nil)))))
    (h3 : ∀ xv qv, liftOut <$> simulateQ φ (a3.eval (.cons xv (.cons sR (.cons qv .nil)))) =
      simulateQ φ (a3'.eval (.cons xv (.cons sH (.cons qv .nil)))))
    (h4 : ∀ xv qv, liftOut <$> simulateQ φ (a4.eval (.cons xv (.cons sR (.cons qv .nil)))) =
      simulateQ φ (a4'.eval (.cons xv (.cons sH (.cons qv .nil)))))
    (h5 : ∀ xv qv, liftOut <$> simulateQ φ (a5.eval (.cons xv (.cons sR (.cons qv .nil)))) =
      simulateQ φ (a5'.eval (.cons xv (.cons sH (.cons qv .nil)))))
    (h6 : ∀ xv qv, liftOut <$> simulateQ φ (a6.eval (.cons xv (.cons sR (.cons qv .nil)))) =
      simulateQ φ (a6'.eval (.cons xv (.cons sH (.cons qv .nil)))))
    (h7 : ∀ xv qv, liftOut <$> simulateQ φ (a7.eval (.cons xv (.cons sR (.cons qv .nil)))) =
      simulateQ φ (a7'.eval (.cons xv (.cons sH (.cons qv .nil)))))
    (h8 : ∀ xv qv, liftOut <$> simulateQ φ (a8.eval (.cons xv (.cons sR (.cons qv .nil)))) =
      simulateQ φ (a8'.eval (.cons xv (.cons sH (.cons qv .nil)))))
    (h9 : ∀ xv qv, liftOut <$> simulateQ φ (a9.eval (.cons xv (.cons sR (.cons qv .nil)))) =
      simulateQ φ (a9'.eval (.cons xv (.cons sH (.cons qv .nil)))))
    (h10 : ∀ xv qv, liftOut <$> simulateQ φ (a10.eval (.cons xv (.cons sR (.cons qv .nil)))) =
      simulateQ φ (a10'.eval (.cons xv (.cons sH (.cons qv .nil)))))
    (h11 : ∀ xv qv, liftOut <$> simulateQ φ (a11.eval (.cons xv (.cons sR (.cons qv .nil)))) =
      simulateQ φ (a11'.eval (.cons xv (.cons sH (.cons qv .nil)))))
    (h12 : ∀ xv qv, liftOut <$> simulateQ φ (a12.eval (.cons xv (.cons sR (.cons qv .nil)))) =
      simulateQ φ (a12'.eval (.cons xv (.cons sH (.cons qv .nil))))) :
    simulateQ φ (liftOut <$>
      (dispatchAuthQ (.var (.succ .zero)) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12).eval
        (.cons sR (.cons ((authCodec S).qenc t) .nil))) =
    simulateQ φ
      ((dispatchAuthQ (.var (.succ .zero)) a1' a2' a3' a4' a5' a6' a7' a8' a9' a10' a11' a12').eval
        (.cons sH (.cons ((authCodec S).qenc t) .nil))) := by
  have hL := dispatchAuthQ_eval_qenc (Γ := [σR, (authCodec S).Q])
    (.var (.succ .zero)) (.cons sR (.cons ((authCodec S).qenc t) .nil)) t rfl
    a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  have hR := dispatchAuthQ_eval_qenc (Γ := [σH, (authCodec S).Q])
    (.var (.succ .zero)) (.cons sH (.cons ((authCodec S).qenc t) .nil)) t rfl
    a1' a2' a3' a4' a5' a6' a7' a8' a9' a10' a11' a12'
  rw [simulateQ_map]
  refine (congrArg (fun m => liftOut <$> simulateQ φ m) hL).trans
    (Eq.trans ?_ (congrArg (simulateQ φ) hR.symm))
  cases t with
  | initPrin u =>
    obtain ⟨xv, hD⟩ := dispatchAuthQEval_initPrin (S := S) u; rw [hD, hD]; exact h1 xv _
  | corruptIK u =>
    obtain ⟨xv, hD⟩ := dispatchAuthQEval_corruptIK (S := S) u; rw [hD, hD]; exact h2 xv _
  | genSPK u j =>
    obtain ⟨xv, hD⟩ := dispatchAuthQEval_genSPK (S := S) u j; rw [hD, hD]; exact h3 xv _
  | genOPK k j o =>
    obtain ⟨xv, hD⟩ := dispatchAuthQEval_genOPK (S := S) k j o; rw [hD, hD]; exact h4 xv _
  | sendOPK u i bu m0 m1 =>
    obtain ⟨xv, hD⟩ := dispatchAuthQEval_sendOPK (S := S) u i bu m0 m1; rw [hD, hD]; exact h5 xv _
  | sendNoOPK u i bu m0 m1 =>
    obtain ⟨xv, hD⟩ := dispatchAuthQEval_sendNoOPK (S := S) u i bu m0 m1; rw [hD, hD]; exact h6 xv _
  | recvOPK k j o msg =>
    obtain ⟨xv, hD⟩ := dispatchAuthQEval_recvOPK (S := S) k j o msg; rw [hD, hD]; exact h7 xv _
  | recvNoOPK k j l msg =>
    obtain ⟨xv, hD⟩ := dispatchAuthQEval_recvNoOPK (S := S) k j l msg; rw [hD, hD]; exact h8 xv _
  | roQuery sec =>
    obtain ⟨xv, hD⟩ := dispatchAuthQEval_roQuery (S := S) sec; rw [hD, hD]; exact h9 xv _
  | roRootQuery rk dh =>
    obtain ⟨xv, hD⟩ := dispatchAuthQEval_roRootQuery (S := S) rk dh; rw [hD, hD]; exact h10 xv _
  | revealDhSecrets =>
    obtain ⟨xv, hD⟩ := dispatchAuthQEval_revealDhSecrets (S := S); rw [hD, hD]; exact h11 xv _
  | registerKey sk =>
    obtain ⟨xv, hD⟩ := dispatchAuthQEval_registerKey (S := S) sk; rw [hD, hD]; exact h12 xv _

private theorem shadowBindC_sync_lift {ι : Type} {T : OracleSpec.{0, 0} ι}
    {I : Iface pqAtomicSig T} (S : Setup) (φ : QueryImpl T (OracleComp T)) (P : Primitives)
    {a : Ty pqAtomicSig} {stTy : Ty pqSig}
    (stIdealS : (embedTy stTy).denote → List idealAuthSessionTy.denote)
    (pre : Comp pqAtomicOps I
      [a, .prod (embedTy stTy) roBothAvlTy, shA, (authCodec S).Q]
      (.prod (embedTy (.prod authRespTy stTy)) shA))
    (preN : Comp pqAtomicOps I
      [a, .prod (embedTy stTy) roBothAvlTy, (authCodec S).Q]
      (embedTy (.prod authRespTy stTy)))
    (sync : Comp pqAtomicOps I
      [embedTy (.prod authRespTy stTy), a,
       .prod (embedTy stTy) roBothAvlTy, (authCodec S).Q]
      roBothAvlTy)
    (xv : a.denote)
    (sR : (Ty.prod (embedTy stTy) roBothAvlTy).denote)
    (qv : ((authCodec S).Q).denote)
    (hPre : simulateQ φ
        (pre.eval (.cons xv (.cons sR (.cons (embedVal idealShadowTy (shOf P (stIdealS sR.1)))
          (.cons qv .nil))))) =
      (fun tv => (tv, embedVal idealShadowTy (shOf P (stIdealS tv.2)))) <$>
        simulateQ φ (preN.eval (.cons xv (.cons sR (.cons qv .nil))))) :
    let lift := fun s : (Ty.prod (embedTy stTy) roBothAvlTy).denote =>
      (s, embedVal idealShadowTy (shOf P (stIdealS s.1)))
    Prod.map id lift <$>
      simulateQ φ ((Comp.bind preN
        (.bind sync (.ret (.pair (.fst .v1) (.pair (.snd .v1) .v0)))) :
        Comp pqAtomicOps I
          [a, .prod (embedTy stTy) roBothAvlTy, (authCodec S).Q]
          (.prod (authCodec S).R (.prod (embedTy stTy) roBothAvlTy))).eval
        (.cons xv (.cons sR (.cons qv .nil)))) =
    simulateQ φ ((shadowBindC pre
      (.bind sync (.ret (.pair (.fst .v1) (.pair (.snd .v1) .v0)))) :
      Comp pqAtomicOps I
        [a, .prod (.prod (embedTy stTy) roBothAvlTy) shA, (authCodec S).Q]
        (.prod (authCodec S).R (.prod (.prod (embedTy stTy) roBothAvlTy) shA))).eval
      (.cons xv (.cons (lift sR) (.cons qv .nil)))) := by
  refine shadowBindC_lift φ P
    (fun s : (Ty.prod (embedTy stTy) roBothAvlTy).denote => stIdealS s.1)
    (fun tv : (embedTy (.prod authRespTy stTy)).denote => stIdealS tv.2)
    pre preN _ xv sR qv hPre ?_
  intro tv q hq
  change q ∈ support (sync.eval _ >>= fun u => pure _) at hq
  rw [mem_support_bind_iff] at hq
  obtain ⟨_, _, h1⟩ := hq
  rw [mem_support_pure_iff] at h1
  subst h1
  rfl

private theorem shadowBind2C_sync_lift (S : Setup) (cap : ℕ) (P : Primitives)
    {a : Ty pqAtomicSig} {stTy : Ty pqSig}
    (idealS : (Ty.prod (embedTy stTy) roBothAvlTy).denote → List idealAuthSessionTy.denote)
    (lift : (Ty.prod (embedTy stTy) roBothAvlTy).denote →
      (Ty.prod (.prod (embedTy stTy) roBothAvlTy) shA).denote)
    (hLift : ∀ s, lift s = (s, embedVal idealShadowTy (shOf P (idealS s))))
    (rebuildN rebuildH : ∀ {Γ : List (Ty pqAtomicSig)},
      Expr pqAtomicOps Γ (embedTy stTy) → Expr pqAtomicOps Γ authFixedShadowStTy →
      Expr pqAtomicOps Γ (.prod (embedTy stTy) roBothAvlTy))
    (hRebuildEq :
      (rebuildH (.fst .v2) (.snd .v0) : Expr pqAtomicOps
        [.prod authRespAtomicTy authFixedShadowStTy, a,
          .prod (embedTy stTy) roBothAvlTy, (authCodec S).Q]
        (.prod (embedTy stTy) roBothAvlTy)) =
      rebuildN (.fst .v2) (.snd .v0))
    (hRebuild : ∀ {Γ : List (Ty pqAtomicSig)} (sE : Expr pqAtomicOps Γ (embedTy stTy))
      (fsE : Expr pqAtomicOps Γ authFixedShadowStTy) (ρ : Env Γ),
      idealS ((rebuildN sE fsE).eval ρ) = (projVal authHybridStateFixedTy (fsE.eval ρ).1).1.2.2.2)
    (pre : Comp pqAtomicOps pqAuthPrimIface
      [a, .prod (embedTy stTy) roBothAvlTy, shA, (authCodec S).Q]
      (.prod (embedTy RSF) shA))
    (preN : Comp pqAtomicOps pqAuthPrimIface
      [a, .prod (embedTy stTy) roBothAvlTy, (authCodec S).Q] (embedTy RSF))
    (xv : a.denote)
    (sR : (Ty.prod (embedTy stTy) roBothAvlTy).denote)
    (qv : ((authCodec S).Q).denote)
    (hPre : simulateQ (primElim0 P)
        (pre.eval (.cons xv (.cons sR (.cons (embedVal idealShadowTy (shOf P (idealS sR)))
          (.cons qv .nil))))) =
      (fun tv => (tv, embedVal idealShadowTy
          (shOf P (projVal authHybridStateFixedTy tv.2).1.2.2.2))) <$>
        simulateQ (primElim0 P) (preN.eval (.cons xv (.cons sR (.cons qv .nil))))) :
    Prod.map id lift <$>
      simulateQ (primElim0 P)
        ((Comp.bind (.bind preN (syncFixedShadowRespC cap .v0 (.snd .v2)))
          (.ret (.pair (.fst .v0) (rebuildN (.fst .v2) (.snd .v0)))) :
          Comp pqAtomicOps pqAuthPrimIface
            [a, .prod (embedTy stTy) roBothAvlTy, (authCodec S).Q]
            (.prod (authCodec S).R (.prod (embedTy stTy) roBothAvlTy))).eval
          (.cons xv (.cons sR (.cons qv .nil)))) =
    simulateQ (primElim0 P)
      ((shadowBind2C (t := embedTy RSF) pre (syncFixedShadowRespC cap .v0 (.snd .v2))
        (.ret (.pair (.fst .v0) (rebuildH (.fst .v2) (.snd .v0)))) :
        Comp pqAtomicOps pqAuthPrimIface
          [a, .prod (.prod (embedTy stTy) roBothAvlTy) shA, (authCodec S).Q]
          (.prod (authCodec S).R (.prod (.prod (embedTy stTy) roBothAvlTy) shA))).eval
        (.cons xv (.cons (lift sR) (.cons qv .nil)))) := by
  cases (funext hLift : lift = fun s => (s, embedVal idealShadowTy (shOf P (idealS s))))
  refine (?_ : _ = simulateQ (primElim0 P)
      ((shadowBind2C (t := embedTy RSF) pre (syncFixedShadowRespC cap .v0 (.snd .v2))
        (.ret (.pair (.fst .v0) (rebuildN (.fst .v2) (.snd .v0)))) :
        Comp pqAtomicOps pqAuthPrimIface
          [a, .prod (.prod (embedTy stTy) roBothAvlTy) shA, (authCodec S).Q]
          (.prod (authCodec S).R (.prod (.prod (embedTy stTy) roBothAvlTy) shA))).eval
        (.cons xv (.cons (sR, embedVal idealShadowTy (shOf P (idealS sR)))
          (.cons qv .nil))))).trans
    (congrArg (fun e => simulateQ (primElim0 P)
      ((shadowBind2C (t := embedTy RSF) pre (syncFixedShadowRespC cap .v0 (.snd .v2))
        (.ret (.pair (.fst .v0) e))).eval
        (.cons xv (.cons (sR, embedVal idealShadowTy (shOf P (idealS sR)))
          (.cons qv .nil))))) hRebuildEq.symm)
  refine shadowBind2C_lift (primElim0 P) P idealS
    (fun tv : (embedTy RSF).denote => (projVal authHybridStateFixedTy tv.2).1.2.2.2)
    pre preN _ _ xv sR qv hPre ?_
  intro tv u q hu hq
  change q ∈ support (pure _) at hq
  rw [mem_support_pure_iff] at hq
  subst hq
  dsimp only [syncFixedShadowRespC, Comp.eval] at hu
  rw [pure_bind, mem_support_bind_iff] at hu
  obtain ⟨_, _, hu2⟩ := hu
  simp only [Expr.eval, Env.get, Expr.v0, Expr.v1, mem_support_pure_iff] at hu2
  subst hu2
  exact hRebuild _ _ _

end ShadowWrapCombinators

/-! ## 2. Cross-context congruence (`ceAuto`) and `idealSessions` leaf preservation for `ck` & `cpa` -/

section CrossCtxAndLeaves

@[local simp] private theorem ext_step_wk {Γ Δ : List PT} {σ τ : PT} [h : Ext Γ Δ] (x : Var Γ τ) :
    (Ext.step (σ := σ) (Γ := Γ) (Δ := Δ)).wk x = .succ (h.wk x) := rfl

@[local simp] private theorem ext_refl_wk {Γ : List PT} {τ : PT} (x : Var Γ τ) :
    (Ext.refl (Γ := Γ)).wk x = x := rfl

@[local simp] private theorem env_get_succ {Γ : List PT} {σ τ : PT} (x : Var Γ τ) (a : σ.denote)
    (env : Env Γ) : Env.get (.cons a env) (.succ x) = Env.get env x := rfl

@[local simp] private theorem env_get_zero {Γ : List PT} {σ : PT} (a : σ.denote) (env : Env Γ) :
    Env.get (.cons a env) .zero = a := rfl

section CeLemmas

variable {S : Setup} {K K_on K_ro : ℕ} {opk allowPause : Bool}
  {Δ' Δ Γ₁' Γ₁ Γ₂' Γ₂ Γ₃' Γ₃ Γ₄' Γ₄ : List (Ty pqSig)} {ρ' : Env Δ'} {ρ : Env Δ}

private theorem finishAuthRecvCkC_ce
    {msg' : Var Γ₁' preKeyMsgTy} {msg : Var Γ₁ preKeyMsgTy} [Ext Γ₁' Δ'] [Ext Γ₁ Δ]
    {prep' : Var Γ₂' preparedAuthRecvTy} {prep : Var Γ₂ preparedAuthRecvTy} [Ext Γ₂' Δ'] [Ext Γ₂ Δ]
    {dk' : Expr pqxdhOps Δ' drKeyTy} {dk : Expr pqxdhOps Δ drKeyTy}
    {rk' : Expr pqxdhOps Δ' (B 32)} {rk : Expr pqxdhOps Δ (B 32)}
    {sp' : Expr pqxdhOps Δ' (.opt (B 32))} {sp : Expr pqxdhOps Δ (.opt (B 32))}
    {rc' : Expr pqxdhOps Δ' .nat} {rc : Expr pqxdhOps Δ .nat}
    {pp' : Expr pqxdhOps Δ' (.prod (B 32) (B 32))} {pp : Expr pqxdhOps Δ (.prod (B 32) (B 32))}
    (hmsg : ρ'.get (Ext.wk msg') = ρ.get (Ext.wk msg))
    (hprep : ρ'.get (Ext.wk prep') = ρ.get (Ext.wk prep))
    (hdk : dk'.eval ρ' = dk.eval ρ) (hrk : rk'.eval ρ' = rk.eval ρ)
    (hsp : sp'.eval ρ' = sp.eval ρ) (hrc : rc'.eval ρ' = rc.eval ρ)
    (hpp : pp'.eval ρ' = pp.eval ρ) :
    (finishAuthRecvCkC S K msg' prep' dk' rk' sp' rc' pp').eval ρ' =
      (finishAuthRecvCkC S K msg prep dk rk sp rc pp).eval ρ := by
  ceAuto [recvFinishTagRunC_ce]

private theorem authCkSendKB_false_ce
    {idx' : Var Γ₁' .nat} {idx : Var Γ₁ .nat} [Ext Γ₁' Δ'] [Ext Γ₁ Δ]
    {chalP' : Var Γ₂' (.prod (B 32) (B 32))} {chalP : Var Γ₂ (.prod (B 32) (B 32))}
    [Ext Γ₂' Δ'] [Ext Γ₂ Δ]
    {fhst' : Var Γ₃' authHybridStateFixedTy} {fhst : Var Γ₃ authHybridStateFixedTy}
    [Ext Γ₃' Δ'] [Ext Γ₃ Δ]
    {x' : Var Γ₄' sendQTy} {x : Var Γ₄ sendQTy} [Ext Γ₄' Δ'] [Ext Γ₄ Δ]
    (hidx : ρ'.get (Ext.wk idx') = ρ.get (Ext.wk idx))
    (hchal : ρ'.get (Ext.wk chalP') = ρ.get (Ext.wk chalP))
    (hfhst : ρ'.get (Ext.wk fhst') = ρ.get (Ext.wk fhst))
    (hx : ρ'.get (Ext.wk x') = ρ.get (Ext.wk x)) :
    (AuthCoreKArmsBase.authCkSendKB S K_on K_ro false idx' chalP' fhst' x').eval ρ' =
      (AuthCoreKArmsBase.authCkSendKB S K_on K_ro false idx chalP fhst x).eval ρ := by
  ceAuto [findHonestC_ce, isAdvRegC_ce, isGameSpkC_ce, isGameOpkC_ce,
    koskBundleOkC_ce, resolveSigPkC_ce, checkBundleSpkHonIdealC_ce, hkdfRoC_ce, rootRoC_ce,
    sampAtCkC_ce, finishAuthHybridSendC_ce]

private theorem authCkSendKB_true_ce
    {idx' : Var Γ₁' .nat} {idx : Var Γ₁ .nat} [Ext Γ₁' Δ'] [Ext Γ₁ Δ]
    {chalP' : Var Γ₂' (.prod (B 32) (B 32))} {chalP : Var Γ₂ (.prod (B 32) (B 32))}
    [Ext Γ₂' Δ'] [Ext Γ₂ Δ]
    {fhst' : Var Γ₃' authHybridStateFixedTy} {fhst : Var Γ₃ authHybridStateFixedTy}
    [Ext Γ₃' Δ'] [Ext Γ₃ Δ]
    {x' : Var Γ₄' sendQTy} {x : Var Γ₄ sendQTy} [Ext Γ₄' Δ'] [Ext Γ₄ Δ]
    (hidx : ρ'.get (Ext.wk idx') = ρ.get (Ext.wk idx))
    (hchal : ρ'.get (Ext.wk chalP') = ρ.get (Ext.wk chalP))
    (hfhst : ρ'.get (Ext.wk fhst') = ρ.get (Ext.wk fhst))
    (hx : ρ'.get (Ext.wk x') = ρ.get (Ext.wk x)) :
    (AuthCoreKArmsBase.authCkSendKB S K_on K_ro true idx' chalP' fhst' x').eval ρ' =
      (AuthCoreKArmsBase.authCkSendKB S K_on K_ro true idx chalP fhst x).eval ρ := by
  ceAuto [findHonestC_ce, isAdvRegC_ce, isGameSpkC_ce, isGameOpkC_ce,
    koskBundleOkC_ce, resolveSigPkC_ce, checkBundleSpkHonIdealC_ce, hkdfRoC_ce, rootRoC_ce,
    sampAtCkC_ce, finishAuthHybridSendC_ce]

private theorem authCkSendKB_ce
    {idx' : Var Γ₁' .nat} {idx : Var Γ₁ .nat} [Ext Γ₁' Δ'] [Ext Γ₁ Δ]
    {chalP' : Var Γ₂' (.prod (B 32) (B 32))} {chalP : Var Γ₂ (.prod (B 32) (B 32))}
    [Ext Γ₂' Δ'] [Ext Γ₂ Δ]
    {fhst' : Var Γ₃' authHybridStateFixedTy} {fhst : Var Γ₃ authHybridStateFixedTy}
    [Ext Γ₃' Δ'] [Ext Γ₃ Δ]
    {x' : Var Γ₄' sendQTy} {x : Var Γ₄ sendQTy} [Ext Γ₄' Δ'] [Ext Γ₄ Δ]
    (hidx : ρ'.get (Ext.wk idx') = ρ.get (Ext.wk idx))
    (hchal : ρ'.get (Ext.wk chalP') = ρ.get (Ext.wk chalP))
    (hfhst : ρ'.get (Ext.wk fhst') = ρ.get (Ext.wk fhst))
    (hx : ρ'.get (Ext.wk x') = ρ.get (Ext.wk x)) :
    (AuthCoreKArmsBase.authCkSendKB S K_on K_ro opk idx' chalP' fhst' x').eval ρ' =
      (AuthCoreKArmsBase.authCkSendKB S K_on K_ro opk idx chalP fhst x).eval ρ := by
  cases opk
  · exact authCkSendKB_false_ce hidx hchal hfhst hx
  · exact authCkSendKB_true_ce hidx hchal hfhst hx

private theorem authCkRecvKB_ce
    {idx' : Var Γ₁' .nat} {idx : Var Γ₁ .nat} [Ext Γ₁' Δ'] [Ext Γ₁ Δ]
    {chalP' : Var Γ₂' (.prod (B 32) (B 32))} {chalP : Var Γ₂ (.prod (B 32) (B 32))}
    [Ext Γ₂' Δ'] [Ext Γ₂ Δ]
    {fhst' : Var Γ₃' authHybridStateFixedTy} {fhst : Var Γ₃ authHybridStateFixedTy}
    [Ext Γ₃' Δ'] [Ext Γ₃ Δ]
    {x' : Var Γ₄' recvQTy} {x : Var Γ₄ recvQTy} [Ext Γ₄' Δ'] [Ext Γ₄ Δ]
    (hidx : ρ'.get (Ext.wk idx') = ρ.get (Ext.wk idx))
    (hchal : ρ'.get (Ext.wk chalP') = ρ.get (Ext.wk chalP))
    (hfhst : ρ'.get (Ext.wk fhst') = ρ.get (Ext.wk fhst))
    (hx : ρ'.get (Ext.wk x') = ρ.get (Ext.wk x)) :
    (AuthCoreKArmsBase.authCkRecvKB S K_on K_ro opk idx' chalP' fhst' x').eval ρ' =
      (AuthCoreKArmsBase.authCkRecvKB S K_on K_ro opk idx chalP fhst x).eval ρ := by
  cases opk <;> ceAuto [findHonestC_ce, isAdvRegC_ce, isGameSpkC_ce, isGameOpkC_ce,
    koskBundleOkC_ce, resolveSigPkC_ce, checkBundleSpkHonIdealC_ce, hkdfRoC_ce, rootRoC_ce,
    sampAtCkC_ce, finishAuthHybridSendC_ce, koskSenderOkC_ce, matchSentOPKC_ce,
    matchSentNoOPKC_ce, matchIdealAuthHandshakeC_ce, recvFinishTagRunC_ce,
    prepareAuthHybridRecvC_ce, finishAuthRecvCkC_ce]

private theorem finishCpaC_ce
    {fhst' : Var Γ₁' authHybridStateFixedTy} {fhst : Var Γ₁ authHybridStateFixedTy}
    [Ext Γ₁' Δ'] [Ext Γ₁ Δ]
    {fr' id' : Expr pqxdhOps Δ' .bool} {fr id : Expr pqxdhOps Δ .bool}
    {p' : Expr pqxdhOps Δ' cpaPayloadTy} {p : Expr pqxdhOps Δ cpaPayloadTy}
    {ct' : Expr pqxdhOps Δ' (B authMaxWireLen)} {ct : Expr pqxdhOps Δ (B authMaxWireLen)}
    (hfhst : ρ'.get (Ext.wk fhst') = ρ.get (Ext.wk fhst))
    (hfr : fr'.eval ρ' = fr.eval ρ) (hid : id'.eval ρ' = id.eval ρ)
    (hp : p'.eval ρ' = p.eval ρ) (hct : ct'.eval ρ' = ct.eval ρ) :
    (finishCpaC fhst' fr' id' p' ct').eval ρ' = (finishCpaC fhst fr id p ct).eval ρ := by
  ceAuto []

private theorem cpaSendSlotKB_ff_ce
    {idx' : Var Γ₁' .nat} {idx : Var Γ₁ .nat} [Ext Γ₁' Δ'] [Ext Γ₁ Δ]
    {ns' : Var Γ₂' .nat} {ns : Var Γ₂ .nat} [Ext Γ₂' Δ'] [Ext Γ₂ Δ]
    {fhst' : Var Γ₃' authHybridStateFixedTy} {fhst : Var Γ₃ authHybridStateFixedTy}
    [Ext Γ₃' Δ'] [Ext Γ₃ Δ]
    {x' : Var Γ₄' sendQTy} {x : Var Γ₄ sendQTy} [Ext Γ₄' Δ'] [Ext Γ₄ Δ]
    (hidx : ρ'.get (Ext.wk idx') = ρ.get (Ext.wk idx))
    (hns : ρ'.get (Ext.wk ns') = ρ.get (Ext.wk ns))
    (hfhst : ρ'.get (Ext.wk fhst') = ρ.get (Ext.wk fhst))
    (hx : ρ'.get (Ext.wk x') = ρ.get (Ext.wk x)) :
    (AuthCoreKArmsBase.cpaSendSlotKB S K_on K_ro false false idx' ns' fhst' x').eval ρ' =
      (AuthCoreKArmsBase.cpaSendSlotKB S K_on K_ro false false idx ns fhst x).eval ρ := by
  ceAuto [findHonestC_ce, koskBundleOkC_ce, checkBundleProvenanceExactC_ce,
    spkHonIdealFromPeerC_ce, hkdfRoC_ce, rootRoC_ce, finishCpaC_ce]

private theorem cpaSendSlotKB_ft_ce
    {idx' : Var Γ₁' .nat} {idx : Var Γ₁ .nat} [Ext Γ₁' Δ'] [Ext Γ₁ Δ]
    {ns' : Var Γ₂' .nat} {ns : Var Γ₂ .nat} [Ext Γ₂' Δ'] [Ext Γ₂ Δ]
    {fhst' : Var Γ₃' authHybridStateFixedTy} {fhst : Var Γ₃ authHybridStateFixedTy}
    [Ext Γ₃' Δ'] [Ext Γ₃ Δ]
    {x' : Var Γ₄' sendQTy} {x : Var Γ₄ sendQTy} [Ext Γ₄' Δ'] [Ext Γ₄ Δ]
    (hidx : ρ'.get (Ext.wk idx') = ρ.get (Ext.wk idx))
    (hns : ρ'.get (Ext.wk ns') = ρ.get (Ext.wk ns))
    (hfhst : ρ'.get (Ext.wk fhst') = ρ.get (Ext.wk fhst))
    (hx : ρ'.get (Ext.wk x') = ρ.get (Ext.wk x)) :
    (AuthCoreKArmsBase.cpaSendSlotKB S K_on K_ro false true idx' ns' fhst' x').eval ρ' =
      (AuthCoreKArmsBase.cpaSendSlotKB S K_on K_ro false true idx ns fhst x).eval ρ := by
  ceAuto [findHonestC_ce, koskBundleOkC_ce, checkBundleProvenanceExactC_ce,
    spkHonIdealFromPeerC_ce, hkdfRoC_ce, rootRoC_ce, finishCpaC_ce]

private theorem cpaSendSlotKB_tf_ce
    {idx' : Var Γ₁' .nat} {idx : Var Γ₁ .nat} [Ext Γ₁' Δ'] [Ext Γ₁ Δ]
    {ns' : Var Γ₂' .nat} {ns : Var Γ₂ .nat} [Ext Γ₂' Δ'] [Ext Γ₂ Δ]
    {fhst' : Var Γ₃' authHybridStateFixedTy} {fhst : Var Γ₃ authHybridStateFixedTy}
    [Ext Γ₃' Δ'] [Ext Γ₃ Δ]
    {x' : Var Γ₄' sendQTy} {x : Var Γ₄ sendQTy} [Ext Γ₄' Δ'] [Ext Γ₄ Δ]
    (hidx : ρ'.get (Ext.wk idx') = ρ.get (Ext.wk idx))
    (hns : ρ'.get (Ext.wk ns') = ρ.get (Ext.wk ns))
    (hfhst : ρ'.get (Ext.wk fhst') = ρ.get (Ext.wk fhst))
    (hx : ρ'.get (Ext.wk x') = ρ.get (Ext.wk x)) :
    (AuthCoreKArmsBase.cpaSendSlotKB S K_on K_ro true false idx' ns' fhst' x').eval ρ' =
      (AuthCoreKArmsBase.cpaSendSlotKB S K_on K_ro true false idx ns fhst x).eval ρ := by
  ceAuto [findHonestC_ce, koskBundleOkC_ce, checkBundleProvenanceExactC_ce,
    spkHonIdealFromPeerC_ce, hkdfRoC_ce, rootRoC_ce, finishCpaC_ce]

private theorem cpaSendSlotKB_tt_ce
    {idx' : Var Γ₁' .nat} {idx : Var Γ₁ .nat} [Ext Γ₁' Δ'] [Ext Γ₁ Δ]
    {ns' : Var Γ₂' .nat} {ns : Var Γ₂ .nat} [Ext Γ₂' Δ'] [Ext Γ₂ Δ]
    {fhst' : Var Γ₃' authHybridStateFixedTy} {fhst : Var Γ₃ authHybridStateFixedTy}
    [Ext Γ₃' Δ'] [Ext Γ₃ Δ]
    {x' : Var Γ₄' sendQTy} {x : Var Γ₄ sendQTy} [Ext Γ₄' Δ'] [Ext Γ₄ Δ]
    (hidx : ρ'.get (Ext.wk idx') = ρ.get (Ext.wk idx))
    (hns : ρ'.get (Ext.wk ns') = ρ.get (Ext.wk ns))
    (hfhst : ρ'.get (Ext.wk fhst') = ρ.get (Ext.wk fhst))
    (hx : ρ'.get (Ext.wk x') = ρ.get (Ext.wk x)) :
    (AuthCoreKArmsBase.cpaSendSlotKB S K_on K_ro true true idx' ns' fhst' x').eval ρ' =
      (AuthCoreKArmsBase.cpaSendSlotKB S K_on K_ro true true idx ns fhst x).eval ρ := by
  ceAuto [findHonestC_ce, koskBundleOkC_ce, checkBundleProvenanceExactC_ce,
    spkHonIdealFromPeerC_ce, hkdfRoC_ce, rootRoC_ce, finishCpaC_ce]

private theorem cpaSendSlotKB_ce
    {idx' : Var Γ₁' .nat} {idx : Var Γ₁ .nat} [Ext Γ₁' Δ'] [Ext Γ₁ Δ]
    {ns' : Var Γ₂' .nat} {ns : Var Γ₂ .nat} [Ext Γ₂' Δ'] [Ext Γ₂ Δ]
    {fhst' : Var Γ₃' authHybridStateFixedTy} {fhst : Var Γ₃ authHybridStateFixedTy}
    [Ext Γ₃' Δ'] [Ext Γ₃ Δ]
    {x' : Var Γ₄' sendQTy} {x : Var Γ₄ sendQTy} [Ext Γ₄' Δ'] [Ext Γ₄ Δ]
    (hidx : ρ'.get (Ext.wk idx') = ρ.get (Ext.wk idx))
    (hns : ρ'.get (Ext.wk ns') = ρ.get (Ext.wk ns))
    (hfhst : ρ'.get (Ext.wk fhst') = ρ.get (Ext.wk fhst))
    (hx : ρ'.get (Ext.wk x') = ρ.get (Ext.wk x)) :
    (AuthCoreKArmsBase.cpaSendSlotKB S K_on K_ro opk allowPause idx' ns' fhst' x').eval ρ' =
      (AuthCoreKArmsBase.cpaSendSlotKB S K_on K_ro opk allowPause idx ns fhst x).eval ρ := by
  cases opk <;> cases allowPause
  · exact cpaSendSlotKB_ff_ce hidx hns hfhst hx
  · exact cpaSendSlotKB_ft_ce hidx hns hfhst hx
  · exact cpaSendSlotKB_tf_ce hidx hns hfhst hx
  · exact cpaSendSlotKB_tt_ce hidx hns hfhst hx

open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (ahsfMkSaltCache asOpkEntries asPrincipals
  asSpkBundles asUsedKyberTriples asUsedRecvNoOPK asUsedRecvOPK boolOr buildSecretsE bytesLen
  eAny eCaseOpt eFind findHonestC findMV handshakeHdrTy hdrEkAPk hdrIkAPk hdrKemCt hdrOpkId?
  hdrPqspkId hdrSpkId koskSenderOkC kyberCheckE matchIdealAuthHandshakeC nat2Eq nat3Eq natEq
  oeConsumed oeOpkPk oeOpkSk opkEntryTy optU32Eq peCorrupted peIkAPk peSecIKA0 pkmEphAPk pkmHdr
  principalEntryTy queryPrim rkrMk sbPqspkPk sbPqspkSk sbSpkPk sbSpkSk spkBundleEntryTy u32Beq
  u32OfNat) in
private def cpaRecvSplitK (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (fhst : Var Γ₁ authHybridStateFixedTy) (x : Var Γ₂ recvQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] : Comp pqxdhOps pqPrimIface Δ RSF :=
  letV (ahsfHybrid (v fhst)) fun hst =>
  letV (ahsBase (v hst)) fun st =>
  letV (.add (ahsfRecvCount (v fhst)) (.nat 1)) fun rc' =>
  letV (.pair aNone (ahsfUpd (v fhst) (rc := v rc')) : Expr pqxdhOps _ RSF) fun noneRc =>
  letV (.snd (.snd (.snd (v x)))) fun msg =>
  letV (pkmHdr (v msg)) fun hdr =>
  letV (.pair (.fst (v x)) (.pair (.fst (.snd (v x))) (.fst (.snd (.snd (v x)))))) fun kjo =>
  .ite (.not (.and (.and (.and (.and (.and
      (u32Beq (hdrSpkId (v hdr)) (u32OfNat (.fst (.snd (v x)))))
      (u32Beq (hdrPqspkId (v hdr)) (u32OfNat (.fst (.snd (v x))))))
      (optU32Eq (hdrOpkId? (v hdr))
        (if opk then .some (u32OfNat (.fst (.snd (.snd (v x))))) else .none)))
      (natEq (bytesLen 32 (hdrIkAPk (v hdr))) (.nat 32)))
      (natEq (bytesLen 32 (hdrEkAPk (v hdr))) (.nat 32)))
      (natEq (bytesLen 32 (pkmEphAPk (v msg))) (.nat 32))))
    (.ret (v noneRc)) <|
  .ite (eAny K_on (if opk then asUsedRecvOPK (v st) else asUsedRecvNoOPK (v st))
      fun e => nat3Eq (v e) (v kjo))
    (.ret (v noneRc)) <|
  bindV (koskSenderOkC S K_on st (hdrIkAPk (v hdr))) fun koskOk =>
  .ite (.not (v koskOk)) (.ret (v noneRc)) <|
  caseOptV (eFind K_on (asPrincipals (v st)) fun e => natEq (.fst (v e)) (.fst (v x)))
    (.ret (v noneRc)) fun kPair =>
  caseOptV (eFind K_on (asSpkBundles (v st)) fun e =>
      nat2Eq (.fst (v e)) (.pair (.fst (v x)) (.fst (.snd (v x)))))
    (.ret (v noneRc)) fun bPair =>
  letV (.snd (v kPair)) fun kE =>
  letV (.snd (v bPair)) fun bE =>
  bindV (if opk then
      caseOptV (eFind K_on (asOpkEntries (v st)) fun e => nat3Eq (.fst (v e)) (v kjo))
        (.ret (.inl .unit)) fun oPair =>
      .ite (oeConsumed (.snd (v oPair))) (.ret (.inl .unit))
        (.ret (.inr (.some (.snd (v oPair)))))
    else .ret (.inr .none) : Comp pqxdhOps pqPrimIface _ (.sum .unit (.opt opkEntryTy))) fun oRes =>
  caseSumV (v oRes) (fun _ => .ret (v noneRc)) fun oE? =>
  letV (kyberCheckE K_on (asUsedKyberTriples (v st)) (.pair (.fst (v x)) (.pair (hdrPqspkId (v hdr))
      (.pair (hdrSpkId (v hdr)) (hdrEkAPk (v hdr)))))) fun kc =>
  bindV (queryPrim .isCanonical (hdrEkAPk (v hdr))) fun can =>
  bindV (queryPrim .isCanonical (pkmEphAPk (v msg))) fun canE =>
  .ite (boolOr (boolOr (.not (.fst (v kc))) (.not (v can))) (.not (v canE)))
    (.ret (v noneRc)) <|
  bindV (queryPrim .kemDecaps (.pair (sbPqspkSk (v bE)) (hdrKemCt (v hdr)))) fun ss? =>
  caseOptV (v ss?) (.ret (v noneRc)) fun ss =>
  letV (rkrMk (.fst (v x)) (.fst (.snd (v x))) (sbPqspkPk (v bE)) (sbPqspkSk (v bE))
      (hdrKemCt (v hdr)) (v ss)) fun rRec =>
  letV (ahsUpd (v hst) (recvR := .cons (v rRec) (ahsRecvKemRecs (v hst)))) fun hstDec =>
  bindV (queryPrim .x25519 (.pair (sbSpkSk (v bE)) (hdrIkAPk (v hdr)))) fun dh1 =>
  bindV (queryPrim .x25519 (.pair (peSecIKA0 (v kE)) (hdrEkAPk (v hdr)))) fun dh2 =>
  bindV (queryPrim .x25519 (.pair (sbSpkSk (v bE)) (hdrEkAPk (v hdr)))) fun dh3 =>
  bindV (caseOptV (v oE?) (.ret .none) fun oE =>
      bindV (queryPrim .x25519 (.pair (oeOpkSk (v oE)) (hdrEkAPk (v hdr)))) fun dh4 =>
      .ret (.some (v dh4))) fun dh4? =>
  letV (buildSecretsE (v dh1) (v dh2) (v dh3) (v dh4?) (v ss)) fun secrets =>
  letV (eCaseOpt (v oE?) .none fun oE => .some (oeOpkPk (v oE))) fun opkBPk? =>
  letV (ahsfMkSaltCache (v fhst)) fun cache =>
  letV (ahsfRecvCount (v fhst)) fun rc =>
  bindV (findHonestC S K_on st (hdrIkAPk (v hdr))) fun snd? =>
  letV (eCaseOpt (v snd?) (.bool false) fun sP => .not (peCorrupted (.snd (v sP))))
    fun isUncorr =>
  letV (peIkAPk (v kE)) fun ikBPk =>
  letV (sbSpkPk (v bE)) fun spkBPk =>
  letV (sbPqspkPk (v bE)) fun pqspkBPk =>
  bindV (findMV (min K_on S.N_sess_tot) (ahsIdealSessions (v hstDec)) fun s =>
      matchIdealAuthHandshakeC ikBPk spkBPk opkBPk? pqspkBPk hdr s) fun matched? =>
  cpaRecvTailK S K_on K_ro opk st secrets bE msg isUncorr cache rc rc' hstDec hdr kE kjo kc matched?

private theorem cpaRecvKC_eq_split {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (fhst : Var Γ₁ authHybridStateFixedTy) (x : Var Γ₂ recvQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    AuthCoreKArmsBase.cpaRecvKC (Δ := Δ) S K_on K_ro opk fhst x =
      cpaRecvSplitK (Δ := Δ) S K_on K_ro opk fhst x := by
  cases opk <;> rfl

open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (handshakeHdrTy principalEntryTy
  spkBundleEntryTy) in
private theorem cpaRecvTailK_false_ce
    {Γst' Γst Γsec' Γsec ΓbE' ΓbE Γmsg' Γmsg Γun' Γun Γca' Γca Γrc' Γrc Γrc2' Γrc2
     ΓhD' ΓhD Γhdr' Γhdr ΓkE' ΓkE Γkjo' Γkjo Γkc' Γkc Γm' Γm : List (Ty pqSig)}
    {st' : Var Γst' authStateTy} {st : Var Γst authStateTy} [Ext Γst' Δ'] [Ext Γst Δ]
    {sec' : Var Γsec' (B 192)} {sec : Var Γsec (B 192)} [Ext Γsec' Δ'] [Ext Γsec Δ]
    {bE' : Var ΓbE' spkBundleEntryTy} {bE : Var ΓbE spkBundleEntryTy} [Ext ΓbE' Δ'] [Ext ΓbE Δ]
    {msg' : Var Γmsg' preKeyMsgTy} {msg : Var Γmsg preKeyMsgTy} [Ext Γmsg' Δ'] [Ext Γmsg Δ]
    {un' : Var Γun' .bool} {un : Var Γun .bool} [Ext Γun' Δ'] [Ext Γun Δ]
    {ca' : Var Γca' authMkSaltCacheTy} {ca : Var Γca authMkSaltCacheTy} [Ext Γca' Δ'] [Ext Γca Δ]
    {rc' : Var Γrc' .nat} {rc : Var Γrc .nat} [Ext Γrc' Δ'] [Ext Γrc Δ]
    {rc2' : Var Γrc2' .nat} {rc2 : Var Γrc2 .nat} [Ext Γrc2' Δ'] [Ext Γrc2 Δ]
    {hD' : Var ΓhD' authHybridStateTy} {hD : Var ΓhD authHybridStateTy} [Ext ΓhD' Δ'] [Ext ΓhD Δ]
    {hdr' : Var Γhdr' handshakeHdrTy} {hdr : Var Γhdr handshakeHdrTy} [Ext Γhdr' Δ'] [Ext Γhdr Δ]
    {kE' : Var ΓkE' principalEntryTy} {kE : Var ΓkE principalEntryTy} [Ext ΓkE' Δ'] [Ext ΓkE Δ]
    {kjo' : Var Γkjo' (.prod .nat (.prod .nat .nat))}
    {kjo : Var Γkjo (.prod .nat (.prod .nat .nat))} [Ext Γkjo' Δ'] [Ext Γkjo Δ]
    {kc' : Var Γkc' (.prod .bool (.list (.prod .nat (.prod (.base .u32) (.prod (.base .u32) (B 32))))))}
    {kc : Var Γkc (.prod .bool (.list (.prod .nat (.prod (.base .u32) (.prod (.base .u32) (B 32))))))}
    [Ext Γkc' Δ'] [Ext Γkc Δ]
    {m' : Var Γm' (.opt idealAuthSessionTy)} {m : Var Γm (.opt idealAuthSessionTy)}
    [Ext Γm' Δ'] [Ext Γm Δ]
    (hst : ρ'.get (Ext.wk st') = ρ.get (Ext.wk st))
    (hsec : ρ'.get (Ext.wk sec') = ρ.get (Ext.wk sec))
    (hbE : ρ'.get (Ext.wk bE') = ρ.get (Ext.wk bE))
    (hmsg : ρ'.get (Ext.wk msg') = ρ.get (Ext.wk msg))
    (hun : ρ'.get (Ext.wk un') = ρ.get (Ext.wk un))
    (hca : ρ'.get (Ext.wk ca') = ρ.get (Ext.wk ca))
    (hrc : ρ'.get (Ext.wk rc') = ρ.get (Ext.wk rc))
    (hrc2 : ρ'.get (Ext.wk rc2') = ρ.get (Ext.wk rc2))
    (hhD : ρ'.get (Ext.wk hD') = ρ.get (Ext.wk hD))
    (hhdr : ρ'.get (Ext.wk hdr') = ρ.get (Ext.wk hdr))
    (hkE : ρ'.get (Ext.wk kE') = ρ.get (Ext.wk kE))
    (hkjo : ρ'.get (Ext.wk kjo') = ρ.get (Ext.wk kjo))
    (hkc : ρ'.get (Ext.wk kc') = ρ.get (Ext.wk kc))
    (hm : ρ'.get (Ext.wk m') = ρ.get (Ext.wk m)) :
    (cpaRecvTailK S K_on K_ro false st' sec' bE' msg' un' ca' rc' rc2' hD' hdr' kE' kjo' kc' m').eval ρ' =
      (cpaRecvTailK S K_on K_ro false st sec bE msg un ca rc rc2 hD hdr kE kjo kc m).eval ρ := by
  ceAuto [findHonestC_ce, hkdfRoC_ce, rootRoC_ce]

open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (handshakeHdrTy principalEntryTy
  spkBundleEntryTy) in
private theorem cpaRecvTailK_true_ce
    {Γst' Γst Γsec' Γsec ΓbE' ΓbE Γmsg' Γmsg Γun' Γun Γca' Γca Γrc' Γrc Γrc2' Γrc2
     ΓhD' ΓhD Γhdr' Γhdr ΓkE' ΓkE Γkjo' Γkjo Γkc' Γkc Γm' Γm : List (Ty pqSig)}
    {st' : Var Γst' authStateTy} {st : Var Γst authStateTy} [Ext Γst' Δ'] [Ext Γst Δ]
    {sec' : Var Γsec' (B 192)} {sec : Var Γsec (B 192)} [Ext Γsec' Δ'] [Ext Γsec Δ]
    {bE' : Var ΓbE' spkBundleEntryTy} {bE : Var ΓbE spkBundleEntryTy} [Ext ΓbE' Δ'] [Ext ΓbE Δ]
    {msg' : Var Γmsg' preKeyMsgTy} {msg : Var Γmsg preKeyMsgTy} [Ext Γmsg' Δ'] [Ext Γmsg Δ]
    {un' : Var Γun' .bool} {un : Var Γun .bool} [Ext Γun' Δ'] [Ext Γun Δ]
    {ca' : Var Γca' authMkSaltCacheTy} {ca : Var Γca authMkSaltCacheTy} [Ext Γca' Δ'] [Ext Γca Δ]
    {rc' : Var Γrc' .nat} {rc : Var Γrc .nat} [Ext Γrc' Δ'] [Ext Γrc Δ]
    {rc2' : Var Γrc2' .nat} {rc2 : Var Γrc2 .nat} [Ext Γrc2' Δ'] [Ext Γrc2 Δ]
    {hD' : Var ΓhD' authHybridStateTy} {hD : Var ΓhD authHybridStateTy} [Ext ΓhD' Δ'] [Ext ΓhD Δ]
    {hdr' : Var Γhdr' handshakeHdrTy} {hdr : Var Γhdr handshakeHdrTy} [Ext Γhdr' Δ'] [Ext Γhdr Δ]
    {kE' : Var ΓkE' principalEntryTy} {kE : Var ΓkE principalEntryTy} [Ext ΓkE' Δ'] [Ext ΓkE Δ]
    {kjo' : Var Γkjo' (.prod .nat (.prod .nat .nat))}
    {kjo : Var Γkjo (.prod .nat (.prod .nat .nat))} [Ext Γkjo' Δ'] [Ext Γkjo Δ]
    {kc' : Var Γkc' (.prod .bool (.list (.prod .nat (.prod (.base .u32) (.prod (.base .u32) (B 32))))))}
    {kc : Var Γkc (.prod .bool (.list (.prod .nat (.prod (.base .u32) (.prod (.base .u32) (B 32))))))}
    [Ext Γkc' Δ'] [Ext Γkc Δ]
    {m' : Var Γm' (.opt idealAuthSessionTy)} {m : Var Γm (.opt idealAuthSessionTy)}
    [Ext Γm' Δ'] [Ext Γm Δ]
    (hst : ρ'.get (Ext.wk st') = ρ.get (Ext.wk st))
    (hsec : ρ'.get (Ext.wk sec') = ρ.get (Ext.wk sec))
    (hbE : ρ'.get (Ext.wk bE') = ρ.get (Ext.wk bE))
    (hmsg : ρ'.get (Ext.wk msg') = ρ.get (Ext.wk msg))
    (hun : ρ'.get (Ext.wk un') = ρ.get (Ext.wk un))
    (hca : ρ'.get (Ext.wk ca') = ρ.get (Ext.wk ca))
    (hrc : ρ'.get (Ext.wk rc') = ρ.get (Ext.wk rc))
    (hrc2 : ρ'.get (Ext.wk rc2') = ρ.get (Ext.wk rc2))
    (hhD : ρ'.get (Ext.wk hD') = ρ.get (Ext.wk hD))
    (hhdr : ρ'.get (Ext.wk hdr') = ρ.get (Ext.wk hdr))
    (hkE : ρ'.get (Ext.wk kE') = ρ.get (Ext.wk kE))
    (hkjo : ρ'.get (Ext.wk kjo') = ρ.get (Ext.wk kjo))
    (hkc : ρ'.get (Ext.wk kc') = ρ.get (Ext.wk kc))
    (hm : ρ'.get (Ext.wk m') = ρ.get (Ext.wk m)) :
    (cpaRecvTailK S K_on K_ro true st' sec' bE' msg' un' ca' rc' rc2' hD' hdr' kE' kjo' kc' m').eval ρ' =
      (cpaRecvTailK S K_on K_ro true st sec bE msg un ca rc rc2 hD hdr kE kjo kc m).eval ρ := by
  ceAuto [findHonestC_ce, hkdfRoC_ce, rootRoC_ce]

private theorem cpaRecvSplitK_false_ce
    {fhst' : Var Γ₁' authHybridStateFixedTy} {fhst : Var Γ₁ authHybridStateFixedTy}
    [Ext Γ₁' Δ'] [Ext Γ₁ Δ]
    {x' : Var Γ₂' recvQTy} {x : Var Γ₂ recvQTy} [Ext Γ₂' Δ'] [Ext Γ₂ Δ]
    (hfhst : ρ'.get (Ext.wk fhst') = ρ.get (Ext.wk fhst))
    (hx : ρ'.get (Ext.wk x') = ρ.get (Ext.wk x)) :
    (cpaRecvSplitK S K_on K_ro false fhst' x').eval ρ' =
      (cpaRecvSplitK S K_on K_ro false fhst x).eval ρ := by
  ceAuto [findHonestC_ce, isAdvRegC_ce, isGameSpkC_ce, isGameOpkC_ce, koskSenderOkC_ce,
    matchIdealAuthHandshakeC_ce, cpaRecvTailK_false_ce]

private theorem cpaRecvSplitK_true_ce
    {fhst' : Var Γ₁' authHybridStateFixedTy} {fhst : Var Γ₁ authHybridStateFixedTy}
    [Ext Γ₁' Δ'] [Ext Γ₁ Δ]
    {x' : Var Γ₂' recvQTy} {x : Var Γ₂ recvQTy} [Ext Γ₂' Δ'] [Ext Γ₂ Δ]
    (hfhst : ρ'.get (Ext.wk fhst') = ρ.get (Ext.wk fhst))
    (hx : ρ'.get (Ext.wk x') = ρ.get (Ext.wk x)) :
    (cpaRecvSplitK S K_on K_ro true fhst' x').eval ρ' =
      (cpaRecvSplitK S K_on K_ro true fhst x).eval ρ := by
  ceAuto [findHonestC_ce, isAdvRegC_ce, isGameSpkC_ce, isGameOpkC_ce, koskSenderOkC_ce,
    matchIdealAuthHandshakeC_ce, cpaRecvTailK_true_ce]

private theorem cpaRecvKC_ce
    {fhst' : Var Γ₁' authHybridStateFixedTy} {fhst : Var Γ₁ authHybridStateFixedTy}
    [Ext Γ₁' Δ'] [Ext Γ₁ Δ]
    {x' : Var Γ₂' recvQTy} {x : Var Γ₂ recvQTy} [Ext Γ₂' Δ'] [Ext Γ₂ Δ]
    (hfhst : ρ'.get (Ext.wk fhst') = ρ.get (Ext.wk fhst))
    (hx : ρ'.get (Ext.wk x') = ρ.get (Ext.wk x)) :
    (AuthCoreKArmsBase.cpaRecvKC S K_on K_ro opk fhst' x').eval ρ' =
      (AuthCoreKArmsBase.cpaRecvKC S K_on K_ro opk fhst x).eval ρ := by
  rw [cpaRecvKC_eq_split (Δ := Δ'), cpaRecvKC_eq_split (Δ := Δ)]
  cases opk
  · exact cpaRecvSplitK_false_ce hfhst hx
  · exact cpaRecvSplitK_true_ce hfhst hx

end CeLemmas

private def LocalTagIdealEq (I0 : IdealList) : recvFinishTagTy.denote → Prop
  | .inl opkT => opkT.2.2.2.2.2.2.2.2.2 = I0
  | .inr noOpkT => noOpkT.2.2.2.2.2.2.2.2 = I0

private def LocalPrepIdealEq (I0 : IdealList) (prep : preparedAuthRecvTy.denote) : Prop :=
  prep.2.2.2.2.2.2.2.2.1.2.2.2 = I0 ∧ LocalTagIdealEq I0 prep.2.2.2.2.2.2.2.2.2

private theorem recvFinishTagRunC_localIdealS (S : Setup) (K : ℕ) {I0 : IdealList}
    {Γ₁ Δ : List PT} (tag : Var Γ₁ recvFinishTagTy) [h₁ : Ext Γ₁ Δ]
    (res? : Expr pqxdhOps Δ recvFinishResTy) (ρ : Env Δ)
    (hTag : LocalTagIdealEq I0 (ρ.get (h₁.wk tag))) :
    HoldsOnLeaves (fun p => p.2.2.2.2 = I0) ((recvFinishTagRunC S K tag res?).eval ρ) := by
  unfold recvFinishTagRunC
  refine hl_letV' fun rOpt => ?_
  refine hl_caseSumV_eq (fun opkT hT => ?_) (fun noOpkT hT => ?_)
  · have hT' : ρ.get (h₁.wk tag) = .inl opkT := by simpa [v, Expr.eval] using hT
    rw [hT'] at hTag
    dsimp only [LocalTagIdealEq] at hTag
    iterate 6 refine hl_letV' fun _ => ?_
    refine hl_letV_eq' fun hstDec hhst => ?_
    have hhstI : hstDec.2.2.2 = I0 := by
      have : hstDec = opkT.2.2.2.2.2.2 := by simpa [v, Expr.eval] using hhst
      rw [this]; exact hTag
    refine hl_letV' fun _ => ?_
    refine hl_caseOptV' (hl_ret' (by simpa [v, Expr.eval] using hhstI)) fun _ => ?_
    iterate 7 refine hl_letV' fun _ => ?_
    refine hl_bindV' fun _ => ?_
    refine hl_caseOptV'
      (hl_ret' (by simpa [ahsUpd, ahsMk, ahsIdealSessions, v, Expr.eval] using hhstI)) fun _ => ?_
    refine hl_ite' ?_
      (hl_ret' (by simpa [ahsUpd, ahsMk, ahsIdealSessions, v, Expr.eval] using hhstI))
    refine hl_letV' fun _ => ?_
    refine hl_bindV' fun _ => ?_
    refine hl_letV' fun _ => ?_
    exact hl_ret' (by simpa [ahsUpd, ahsMk, ahsIdealSessions, v, Expr.eval] using hhstI)
  · have hT' : ρ.get (h₁.wk tag) = .inr noOpkT := by simpa [v, Expr.eval] using hT
    rw [hT'] at hTag
    dsimp only [LocalTagIdealEq] at hTag
    iterate 5 refine hl_letV' fun _ => ?_
    refine hl_letV_eq' fun hstDec hhst => ?_
    have hhstI : hstDec.2.2.2 = I0 := by
      have : hstDec = noOpkT.2.2.2.2.2 := by simpa [v, Expr.eval] using hhst
      rw [this]; exact hTag
    refine hl_letV' fun _ => ?_
    refine hl_caseOptV' (hl_ret' (by simpa [v, Expr.eval] using hhstI)) fun _ => ?_
    iterate 6 refine hl_letV' fun _ => ?_
    refine hl_bindV' fun _ => ?_
    refine hl_caseOptV'
      (hl_ret' (by simpa [ahsUpd, ahsMk, ahsIdealSessions, v, Expr.eval] using hhstI)) fun _ => ?_
    refine hl_ite' ?_
      (hl_ret' (by simpa [ahsUpd, ahsMk, ahsIdealSessions, v, Expr.eval] using hhstI))
    refine hl_letV' fun _ => ?_
    refine hl_bindV' fun _ => ?_
    refine hl_letV' fun _ => ?_
    exact hl_ret' (by simpa [ahsUpd, ahsMk, ahsIdealSessions, v, Expr.eval] using hhstI)

private theorem hl_ret_some_localPrep {Γ : List PT} (I0 : IdealList)
    (e : Expr pqxdhOps Γ preparedAuthRecvTy) (ρ : Env Γ)
    (h : LocalPrepIdealEq I0 (e.eval ρ)) :
    HoldsOnLeaves (fun prep? => ∀ prep, prep? = some prep → LocalPrepIdealEq I0 prep)
      ((Comp.ret (I := pqPrimIface) (.some e)).eval ρ) :=
  HoldsOnLeaves.pure fun _ hp => by cases hp; exact h

local macro "hl_walk" hAb:term : tactic => `(tactic|
  repeat' first
  | (refine hl_letV' fun _ => ?_)
  | (refine hl_bindV' fun _ => ?_)
  | (refine hl_ite' $hAb ?_)
  | (refine hl_caseOptV' $hAb fun _ => ?_)
  | (refine hl_caseSumV' (fun _ => $hAb) fun _ => ?_))

private theorem prepareAuthHybridRecvC_localIdealS (S : Setup) (K : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List PT} (hst : Var Γ₁ authHybridStateTy) (x : Var Γ₂ recvQTy)
    [h₁ : Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env Δ) :
    HoldsOnLeaves (fun prep? => ∀ prep, prep? = some prep → LocalPrepIdealEq (ρ.get (h₁.wk hst)).2.2.2 prep)
      ((prepareAuthHybridRecvC S K opk hst x).eval ρ) := by
  let I0 := (ρ.get (h₁.wk hst)).2.2.2
  have hNone : ∀ {Γ' : List PT} (ρ' : Env Γ'),
      HoldsOnLeaves (fun prep? : (Ty.opt preparedAuthRecvTy).denote => ∀ prep, prep? = some prep →
        LocalPrepIdealEq I0 prep)
        ((Comp.ret (I := pqPrimIface) (Expr.none : Expr pqxdhOps Γ' (.opt preparedAuthRecvTy))).eval ρ') :=
    fun _ => HoldsOnLeaves.pure fun _ h => by cases h
  change HoldsOnLeaves (fun prep? : (Ty.opt preparedAuthRecvTy).denote => ∀ prep, prep? = some prep →
    LocalPrepIdealEq I0 prep) _
  unfold prepareAuthHybridRecvC
  hl_walk (hNone _)
  cases opk
  · rw [ite_eq_right Bool.false_ne_true]
    iterate 2 refine hl_bindV' fun _ => ?_
    refine hl_ite' (hNone _) (hl_bindV' fun _ => hl_caseOptV'
        (hNone _) fun _ => hl_letV' fun _ => hl_letV_eq' fun hstDec hhst => ?_)
    have hhstI : hstDec.2.2.2 = I0 := by
      simpa [ahsUpd, ahsMk, ahsIdealSessions, v, Expr.eval, I0] using congrArg (fun q => q.2.2.2) hhst
    iterate 3 refine hl_bindV' fun _ => ?_
    refine hl_letV' fun _ => ?_
    iterate 2 refine hl_bindV' fun _ => ?_
    iterate 5 refine hl_letV' fun _ => ?_
    iterate 2 refine hl_bindV' fun _ => ?_
    refine hl_letV_eq' fun fTag hfTag => ?_
    have hTagI : LocalTagIdealEq I0 fTag := by subst hfTag; simpa [LocalTagIdealEq, v, Expr.eval] using hhstI
    exact hl_ret_some_localPrep I0 _ _ ⟨by simpa [v, Expr.eval] using hhstI, by simpa [v, Expr.eval] using hTagI⟩
  · rw [ite_eq_left rfl]
    refine hl_caseOptV' (hNone _) fun _ => hl_letV' fun _ => hl_ite' (hNone _) ?_
    iterate 2 refine hl_bindV' fun _ => ?_
    refine hl_ite' (hNone _) (hl_bindV' fun _ => hl_caseOptV'
        (hNone _) fun _ => hl_letV' fun _ => hl_letV_eq' fun hstDec hhst => ?_)
    have hhstI : hstDec.2.2.2 = I0 := by
      simpa [ahsUpd, ahsMk, ahsIdealSessions, v, Expr.eval, I0] using congrArg (fun q => q.2.2.2) hhst
    iterate 4 refine hl_bindV' fun _ => ?_
    refine hl_letV' fun _ => ?_
    iterate 2 refine hl_bindV' fun _ => ?_
    iterate 5 refine hl_letV' fun _ => ?_
    iterate 2 refine hl_bindV' fun _ => ?_
    refine hl_letV_eq' fun fTag hfTag => ?_
    have hTagI : LocalTagIdealEq I0 fTag := by subst hfTag; simpa [LocalTagIdealEq, v, Expr.eval] using hhstI
    exact hl_ret_some_localPrep I0 _ _ ⟨by simpa [v, Expr.eval] using hhstI, by simpa [v, Expr.eval] using hTagI⟩

private theorem finishAuthRecvCkC_idealS (S : Setup) (K : ℕ) {I0 : IdealList}
    {Γ₁ Γ₂ Δ : List PT} (msg : Var Γ₁ preKeyMsgTy) (prep : Var Γ₂ preparedAuthRecvTy)
    (drKey : Expr pqxdhOps Δ drKeyTy) (rk1 : Expr pqxdhOps Δ (B 32))
    (spqrSalt? : Expr pqxdhOps Δ (.opt (B 32))) (rc' : Expr pqxdhOps Δ .nat)
    (p : Expr pqxdhOps Δ (.prod (B 32) (B 32))) [Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] (ρ : Env Δ)
    (hPrep : LocalPrepIdealEq I0 (ρ.get (h₂.wk prep))) :
    HoldsOnLeaves (fun rsf => rsf.2.1.2.2.2 = I0)
      ((finishAuthRecvCkC S K msg prep drKey rk1 spqrSalt? rc' p).eval ρ) := by
  unfold finishAuthRecvCkC
  iterate 8 refine hl_letV' fun _ => ?_
  refine hl_letV_eq' fun fTag hfTag => ?_
  have hTag : LocalTagIdealEq I0 fTag := by
    have : fTag = (ρ.get (h₂.wk prep)).2.2.2.2.2.2.2.2.2 := by simpa [parFinishTag, v, Expr.eval] using hfTag
    rw [this]; exact hPrep.2
  refine hl_bindV' fun _ => hl_letV' fun _ => hl_bindV' fun _ => hl_letV' fun _ =>
    hl_bindV_leaves (recvFinishTagRunC_localIdealS S K _ _ _ hTag) fun _ hout => HoldsOnLeaves.pure hout

private theorem authCkRecvKB_idealS (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT} (idx : Var Γ₁ .nat) (chalP : Var Γ₂ (.prod (B 32) (B 32)))
    (fhst : Var Γ₃ authHybridStateFixedTy) (x : Var Γ₄ recvQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [h₃ : Ext Γ₃ Δ] [Ext Γ₄ Δ] (ρ : Env Δ) :
    HoldsOnLeaves (fun rsf => rsf.2.1.2.2.2 = (ρ.get (h₃.wk fhst)).1.2.2.2)
      ((AuthCoreKArmsBase.authCkRecvKB S K_on K_ro opk idx chalP fhst x).eval ρ) := by
  let I0 := (ρ.get (h₃.wk fhst)).1.2.2.2
  change HoldsOnLeaves (fun rsf : (Ty.prod authRespTy authHybridStateFixedTy).denote => rsf.2.1.2.2.2 = I0) _
  unfold AuthCoreKArmsBase.authCkRecvKB
  refine hl_letV_eq' fun hst hhst => ?_
  have hhstI : hst.2.2.2 = I0 := by
    have : hst = (ρ.get (h₃.wk fhst)).1 := by simpa [ahsfHybrid, v, Expr.eval] using hhst
    rw [this]
  iterate 4 refine hl_letV' fun _ => ?_
  refine hl_bindV_leaves (prepareAuthHybridRecvC_localIdealS S K_on opk _ _ _) fun prep? hprep? =>
    hl_caseOptV_eq (fun _ => hl_ret'
        (by dsimp only [ahsfUpd, ahsfMkSlots, ahsfHybrid, v, Expr.eval, ext_step_wk, ext_refl_wk, env_get_succ, env_get_zero, I0])) fun prep hp => ?_
  have hPrep : LocalPrepIdealEq I0 prep := by simpa [hhstI] using hprep? prep (by simpa [v, Expr.eval] using hp)
  refine hl_letV' fun _ => hl_letV_eq' fun fTag hfTag => ?_
  have hTag : LocalTagIdealEq I0 fTag := by
    have : fTag = prep.2.2.2.2.2.2.2.2.2 := by simpa [parFinishTag, v, Expr.eval] using hfTag
    rw [this]; exact hPrep.2
  refine hl_letV' fun _ => hl_ite' ?_ ?_
  · refine hl_caseOptV' ?_ fun _ => ?_
    · iterate 3 refine hl_bindV' fun _ => ?_
      refine hl_caseOptV' (hl_bindV_leaves
          (recvFinishTagRunC_localIdealS S K_on _ _ _ hTag) fun _ h => HoldsOnLeaves.pure h)
        fun _ => hl_letV' fun _ => hl_bindV' fun _ => hl_bindV_leaves (finishAuthRecvCkC_idealS S K_on _ _ _ _ _ _ _ _ hPrep) fun _ h => HoldsOnLeaves.pure h
    · refine hl_ite'
        (hl_bindV' fun _ => hl_caseOptV' (hl_bindV_leaves
            (recvFinishTagRunC_localIdealS S K_on _ _ _ hTag) fun _ h => HoldsOnLeaves.pure h)
          fun _ => hl_bindV_leaves (finishAuthRecvCkC_idealS S K_on _ _ _ _ _ _ _ _ hPrep) fun _ h => HoldsOnLeaves.pure h)
        (hl_bindV' fun _ => hl_bindV' fun _ => hl_caseOptV' (hl_bindV_leaves
            (recvFinishTagRunC_localIdealS S K_on _ _ _ hTag) fun _ h => HoldsOnLeaves.pure h)
          fun _ => hl_letV' fun _ => hl_bindV' fun _ => hl_bindV_leaves (finishAuthRecvCkC_idealS S K_on _ _ _ _ _ _ _ _ hPrep) fun _ h => HoldsOnLeaves.pure h)
  · refine hl_bindV' fun _ => hl_letV' fun _ => hl_letV' fun _ => hl_bindV' fun _ =>
      hl_letV' fun _ => hl_letV' fun _ => hl_letV' fun _ => hl_bindV' fun _ => hl_bindV' fun _ => hl_bindV' fun _ =>
      hl_caseOptV' (hl_bindV_leaves (recvFinishTagRunC_localIdealS S K_on _ _ _ hTag) fun _ h => HoldsOnLeaves.pure h)
        fun _ => hl_bindV' fun _ => hl_letV' fun _ => hl_bindV' fun _ => hl_letV' fun _ =>
          hl_bindV_leaves (recvFinishTagRunC_localIdealS S K_on _ _ _ hTag) fun _ h => HoldsOnLeaves.pure h

private theorem cpaRecvKC_idealS (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List PT} (fhst : Var Γ₁ authHybridStateFixedTy) (x : Var Γ₂ recvQTy)
    [h₁ : Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env Δ) :
    HoldsOnLeaves (fun rsf => rsf.2.1.2.2.2 = (ρ.get (h₁.wk fhst)).1.2.2.2)
      ((AuthCoreKArmsBase.cpaRecvKC S K_on K_ro opk fhst x).eval ρ) := by
  let I0 := (ρ.get (h₁.wk fhst)).1.2.2.2
  change HoldsOnLeaves (fun rsf : (Ty.prod authRespTy authHybridStateFixedTy).denote => rsf.2.1.2.2.2 = I0) _
  unfold AuthCoreKArmsBase.cpaRecvKC
  refine hl_letV_eq' fun hst hhst => ?_
  have hhstI : hst.2.2.2 = I0 := by
    have : hst = (ρ.get (h₁.wk fhst)).1 := by simpa [ahsfHybrid, v, Expr.eval] using hhst
    rw [this]
  refine hl_letV' fun _ => hl_letV' fun _ => hl_letV_eq' fun noneRc hnoneRc => ?_
  have hNoneI : noneRc.2.1.2.2.2 = I0 := by
    simpa [ahsfUpd, ahsfMkSlots, ahsfHybrid, v, Expr.eval, I0] using
      congrArg (fun q : (Ty.prod authRespTy authHybridStateFixedTy).denote => q.2.1.2.2.2) hnoneRc
  iterate 3 refine hl_letV' fun _ => ?_
  refine hl_ite' (hl_ret' hNoneI) (hl_ite' (hl_ret' hNoneI) (hl_bindV' fun _ => hl_ite' (hl_ret' hNoneI)
    (hl_caseOptV' (hl_ret' hNoneI) fun _ => hl_caseOptV' (hl_ret' hNoneI) fun _ => hl_letV' fun _ => hl_letV' fun _ =>
    hl_bindV' fun _ => hl_caseSumV' (fun _ => hl_ret' hNoneI) fun _ => hl_letV' fun _ => hl_bindV' fun _ => hl_bindV' fun _ =>
    hl_ite' (hl_ret' hNoneI) (hl_bindV' fun _ => hl_caseOptV' (hl_ret' hNoneI) fun _ => hl_letV' fun _ =>
    hl_letV_eq' fun hstDec hhstDec => ?_))))
  have hhstDecI : hstDec.2.2.2 = I0 := by
    simpa [ahsUpd, ahsMk, ahsIdealSessions, v, Expr.eval] using (congrArg
        (fun q : authHybridStateTy.denote => q.2.2.2) hhstDec).trans hhstI
  iterate 4 refine hl_bindV' fun _ => ?_
  iterate 4 refine hl_letV' fun _ => ?_
  refine hl_bindV' fun _ => ?_
  iterate 4 refine hl_letV' fun _ => ?_
  iterate 2 refine hl_bindV' fun _ => ?_
  iterate 2 refine hl_letV' fun _ => ?_
  iterate 3 refine hl_bindV' fun _ => ?_
  iterate 3 refine hl_letV' fun _ => ?_
  refine hl_bindV' fun _ => hl_letV' fun _ => hl_letV' fun _ => hl_bindV' fun _ => hl_letV_eq' fun hstDecV hhstDecV => ?_
  have hhstDecVI : hstDecV.2.2.2 = I0 := by
    simpa [ahsUpd, ahsMk, ahsIdealSessions, v, Expr.eval] using (congrArg
        (fun q : authHybridStateTy.denote => q.2.2.2) hhstDecV).trans hhstDecI
  refine hl_caseOptV' (hl_ret' (by simpa [ahsfMk, ahsfMkSlots, v, Expr.eval] using hhstDecVI)) fun _ =>
    hl_letV' fun _ => hl_letV' fun _ => hl_bindV' fun _ => hl_letV' fun _ => hl_letV' fun _ => hl_letV' fun _ =>
    hl_letV_eq' fun noneDec hnoneDec => ?_
  have hNoneDecI : noneDec.2.1.2.2.2 = I0 := by
    simpa [ahsfMk, ahsfMkSlots, v, Expr.eval] using (congrArg
        (fun q : RSF.denote => q.2.1.2.2.2) hnoneDec).trans hhstDecVI
  refine hl_bindV' fun _ => hl_caseOptV' (hl_ret' hNoneDecI) fun _ => hl_bindV' fun _ =>
    hl_letV' fun _ => hl_letV' fun _ => hl_letV' fun _ =>
    hl_ret' (by simpa [ahsfMk, ahsfMkSlots, ahsUpd, ahsMk, ahsIdealSessions, v, Expr.eval] using hhstDecI)

/-- Leaf predicate for `cpaSendSlotKB`: paused `.inr` leaves preserve `fhst`'s ideal sessions `I0`
(finished `.inl` leaves recompute their own shadow via `withShC`). -/
private def CpaSendLeafOk (I0 : IdealList) : cpaSlotSendResTy.denote → Prop
  | .inl _ => True
  | .inr p => p.2.2.2.1.2.2.2 = I0

private theorem cpaSendSlotKB_pause_idealS (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT} (idx : Var Γ₁ .nat) (ns : Var Γ₂ .nat)
    (fhst : Var Γ₃ authHybridStateFixedTy) (x : Var Γ₄ sendQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [h₃ : Ext Γ₃ Δ] [Ext Γ₄ Δ] (ρ : Env Δ) :
    HoldsOnLeaves (CpaSendLeafOk (ρ.get (h₃.wk fhst)).1.2.2.2)
      ((AuthCoreKArmsBase.cpaSendSlotKB S K_on K_ro opk true idx ns fhst x).eval ρ) := by
  let I0 := (ρ.get (h₃.wk fhst)).1.2.2.2
  change HoldsOnLeaves (CpaSendLeafOk I0) _
  unfold AuthCoreKArmsBase.cpaSendSlotKB
  refine hl_letV_eq' fun noneDone hnoneDone => ?_
  have hNoneOk : CpaSendLeafOk I0 noneDone := by subst hnoneDone; trivial
  hl_walk (hl_ret' hNoneOk)
  refine hl_ite' (hl_letV' fun _ => hl_ite'
      (hl_ret' (by dsimp only [CpaSendLeafOk, v, Expr.eval, ext_step_wk, ext_refl_wk, env_get_succ, env_get_zero, I0]))
      (hl_bindV' fun _ => hl_bindV' fun _ => hl_bindV' fun _ => hl_ret' trivial))
    (hl_bindV' fun _ => hl_bindV' fun _ => hl_bindV' fun _ => hl_ret' trivial)

end CrossCtxAndLeaves

/-! ## 3. Program-level `primElim0` refinement for `prfCk1KeyKindProgH` -/

section CkProgram

@[expose] def ckIdealS (sR : (Ty.prod (embedTy prfCkStTy) roBothAvlTy).denote) :
    List idealAuthSessionTy.denote :=
  (projVal authHybridStateFixedTy sR.1.2.2.2).1.2.2.2

@[expose] def liftCk (P : Primitives) (sR : (Ty.prod (embedTy prfCkStTy) roBothAvlTy).denote) :
    (Ty.prod (.prod (embedTy prfCkStTy) roBothAvlTy) shA).denote :=
  (sR, embedVal idealShadowTy (shOf P (ckIdealS sR)))

private theorem ckIdealS_eq_projVal (sR : (Ty.prod (embedTy prfCkStTy) roBothAvlTy).denote) :
    ckIdealS sR = (projVal prfCkStTy sR.1).2.2.2.1.2.2.2 := rfl

private theorem ckBaseArmC_H_eq (S : Setup) {arg : Ty pqSig}
    (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authHybridStateFixedTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSF)
    {Γ : List (Ty pqAtomicSig)} :
    AuthCoreKArmsH.ckBaseArmC (Γ := Γ) S step = AuthCoreKArms.ckBaseArmC (Γ := Γ) S step := rfl

private theorem ckRebuildE_H_eq {Γ : List (Ty pqAtomicSig)}
    (sE : Expr pqAtomicOps Γ (embedTy prfCkStTy))
    (fsE : Expr pqAtomicOps Γ authFixedShadowStTy) :
    AuthCoreKArmsH.ckRebuildE sE fsE = AuthCoreKArms.ckRebuildE sE fsE := rfl

private theorem ckBaseArmC_idealS (S : Setup) {arg : Ty pqSig}
    (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authHybridStateFixedTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSF)
    (hStep : ∀ (fhst : authHybridStateFixedTy.denote) (x : arg.denote)
      (p : (authHybridStateFixedTy.prod arg).denote) (rsf : RSF.denote),
      rsf ∈ support ((step (Γ₁ := [authHybridStateFixedTy, .prod authHybridStateFixedTy arg])
          (Γ₂ := [arg, authHybridStateFixedTy, .prod authHybridStateFixedTy arg])
          .zero .zero).eval (.cons x (.cons fhst (.cons p .nil)))) →
        rsf.2.1.2.2.2 = fhst.1.2.2.2)
    (xv : (embedTy arg).denote)
    (sR : (Ty.prod (embedTy prfCkStTy) roBothAvlTy).denote)
    (qv : ((authCodec S).Q).denote) :
    ∀ p ∈ support ((AuthCoreKArms.ckBaseArmC S step).eval (.cons xv (.cons sR (.cons qv .nil)))),
      ckIdealS p.2 = ckIdealS sR := by
  intro p hp
  obtain ⟨u, hu, rfl⟩ := mem_support_bind_ret _ _ _ p hp
  rw [liftAuthPrim1_eval, support_map, Set.mem_image] at hu
  obtain ⟨rsf, hrsf, rfl⟩ := hu
  simp only [letV_eval, Expr.v0, Expr.v1, Expr.eval, Env.get] at hrsf
  rw [projVal_pair (a := authHybridStateFixedTy) (b := arg)] at hrsf
  have hEq := hStep _ _ _ rsf hrsf
  change (projVal authHybridStateFixedTy (embedVal authHybridStateFixedTy rsf.2)).1.2.2.2 =
    (projVal authHybridStateFixedTy sR.1.2.2.2).1.2.2.2
  rw [projVal_embedVal]
  exact hEq

private theorem prfCkInit_lift (S : Setup) (b : QueryBudget) (P : Primitives)
    (x : Bytes × Bytes) :
    Prod.map id (liftCk P) <$> (AuthCoreKArms.prfCkKindInitC S b).eval (.cons x .nil) =
      ((AuthCoreKArmsH.prfCk1KeyKindProgH S b).init).eval (.cons x .nil) := by
  dsimp only [AuthCoreKArmsH.prfCk1KeyKindProgH]
  have hInitEq : (AuthCoreKArmsH.prfCkKindInitC S b).eval (.cons x .nil) =
      (AuthCoreKArms.prfCkKindInitC S b).eval (.cons x .nil) := rfl
  rw [shadowInitC_eval, hInitEq, map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  refine bind_congr_support _ _ _ fun p hp => ?_
  dsimp only [AuthCoreKArms.prfCkKindInitC, Comp.eval] at hp
  rw [mem_support_bind_iff] at hp
  obtain ⟨u, hu, hp2⟩ := hp
  have hEnv : (Env.cons x .nil : Env [.prod (PB 32) (PB 32)]) =
      embedEnv (.cons (projVal (.prod (B 32) (B 32)) x) .nil) := by
    simp [embedEnv, embedVal_projVal]
  rw [hEnv, mapComp_eval tlAuthPrim (prfCkInitDslK S b.q_total)
    (comp_queries_zero_of_zero (fun _ => rfl) _), support_map, Set.mem_image] at hu
  obtain ⟨v0, hv0, rfl⟩ := hu
  simp only [prfCkInitDslK, bindV_eval, Comp.eval, mem_support_bind_iff,
    mem_support_pure_iff] at hv0
  rcases hv0 with ⟨idx, _, secb, _, rfl⟩
  simp only [Expr.eval, Env.get, Expr.v0, mem_support_pure_iff] at hp2
  subst hp2
  simp only [Function.comp_apply, Prod.map_apply, id_eq, liftCk, ckIdealS]
  rw [embedVal_snd, embedVal_snd, embedVal_snd, embedVal_snd, projVal_embedVal]
  rfl

private theorem ckSend_pre_elim (S : Setup) (F : AuthKindFuels) (P : Primitives) (opk : Bool)
    (xv : authSendQAtomicTy.denote)
    (sR : (Ty.prod (embedTy prfCkStTy) roBothAvlTy).denote)
    (qv : ((authCodec S).Q).denote) :
    simulateQ (primElim0 P)
      ((AuthCoreKArmsH.liftAuthPrim1
        (letV (.fst (.fst (.var .zero))) fun s =>
         letV (.snd (.fst (.var (.succ .zero)))) fun x =>
         letV (.snd (.var (.succ (.succ .zero)))) fun sh =>
         letV (.fst (.snd (v s))) fun idx =>
         letV (.fst (.snd (.snd (v s)))) fun chalP =>
         letV (.snd (.snd (.snd (v s)))) fun fhst =>
         AuthCoreKArmsH.authCkSendKB S F.K_on F.K_ro opk idx chalP fhst x sh)
        (.pair (.pair (.fst .v1) .v0) .v2)).eval
        (.cons xv (.cons sR (.cons (embedVal idealShadowTy (shOf P (ckIdealS sR)))
          (.cons qv .nil))))) =
      (fun tv => (tv, embedVal idealShadowTy
          (shOf P (projVal authHybridStateFixedTy tv.2).1.2.2.2))) <$>
        simulateQ (primElim0 P)
          ((AuthCoreKArms.liftAuthPrim1
            (letV (.fst (.var .zero)) fun s =>
             letV (.snd (.var (.succ .zero))) fun x =>
             letV (.fst (.snd (v s))) fun idx =>
             letV (.fst (.snd (.snd (v s)))) fun chalP =>
             letV (.snd (.snd (.snd (v s)))) fun fhst =>
             AuthCoreKArms.authCkSendKB S F.K_on F.K_ro opk idx chalP fhst x)
            (.pair (.fst .v1) .v0)).eval (.cons xv (.cons sR (.cons qv .nil)))) := by
  rw [liftAuthPrim1H_eval, liftAuthPrim1_eval, simulateQ_map, simulateQ_map, Functor.map_map]
  simp only [Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get,
    AuthCoreKArmsH.authCkSendKB, AuthCoreKArms.authCkSendKB]
  rw [projVal_pair (a := .prod prfCkStTy sendQTy) (b := idealShadowTy),
    projVal_pair (a := prfCkStTy) (b := sendQTy), projVal_embedVal]
  simp only [letV_eval, v, Expr.eval, ckx_step_wk, ckx_refl_wk, ckx_get_succ, ckx_get_zero]
  have hI0 : ShElimInv P (shOf P (ckIdealS sR)) (projVal prfCkStTy sR.1).2.2.2.1.2.2.2 := by
    rw [ckIdealS_eq_projVal]; rfl
  rw [authCkSend_elim S F.K_on F.K_ro opk P _ _ _ _ _ _
    (by simpa only [ahsIdealSessions, ahsfHybrid, v, Expr.eval,
      ckx_step_wk, ckx_refl_wk, ckx_get_succ, ckx_get_zero] using hI0),
    Functor.map_map, map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  refine bind_eq_bind_support (congrArg (simulateQ (primElim0 P))
    (authCkSendKB_ce (hidx := rfl) (hchal := rfl) (hfhst := rfl) (hx := rfl))) fun rsf _ => ?_
  simp only [Function.comp_apply]
  congr 1
  refine Prod.ext rfl ?_
  dsimp only [withShF]
  rw [embedVal_snd, embedVal_snd, projVal_embedVal]

private theorem ckRecv_pre_elim (S : Setup) (F : AuthKindFuels) (P : Primitives) (opk : Bool)
    (xv : authRecvQAtomicTy.denote)
    (sR : (Ty.prod (embedTy prfCkStTy) roBothAvlTy).denote)
    (qv : ((authCodec S).Q).denote) :
    simulateQ (primElim0 P)
      ((AuthCoreKArmsH.liftAuthPrim1
        (letV (.fst (.fst (.var .zero))) fun s =>
         letV (.snd (.fst (.var (.succ .zero)))) fun x =>
         letV (.snd (.var (.succ (.succ .zero)))) fun sh =>
         letV (.fst (.snd (v s))) fun idx =>
         letV (.fst (.snd (.snd (v s)))) fun chalP =>
         letV (.snd (.snd (.snd (v s)))) fun fhst =>
         bindV (AuthCoreKArmsH.authCkRecvKB S F.K_on F.K_ro opk idx chalP fhst x sh) fun r =>
         .ret (.pair (v r) (v sh)))
        (.pair (.pair (.fst .v1) .v0) .v2)).eval
        (.cons xv (.cons sR (.cons (embedVal idealShadowTy (shOf P (ckIdealS sR)))
          (.cons qv .nil))))) =
      (fun tv => (tv, embedVal idealShadowTy
          (shOf P (projVal authHybridStateFixedTy tv.2).1.2.2.2))) <$>
        simulateQ (primElim0 P)
          ((AuthCoreKArms.liftAuthPrim1
            (letV (.fst (.var .zero)) fun s =>
             letV (.snd (.var (.succ .zero))) fun x =>
             letV (.fst (.snd (v s))) fun idx =>
             letV (.fst (.snd (.snd (v s)))) fun chalP =>
             letV (.snd (.snd (.snd (v s)))) fun fhst =>
             AuthCoreKArms.authCkRecvKB S F.K_on F.K_ro opk idx chalP fhst x)
            (.pair (.fst .v1) .v0)).eval (.cons xv (.cons sR (.cons qv .nil)))) := by
  rw [liftAuthPrim1H_eval, liftAuthPrim1_eval, simulateQ_map, simulateQ_map, Functor.map_map]
  simp only [Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get,
    AuthCoreKArmsH.authCkRecvKB, AuthCoreKArms.authCkRecvKB]
  rw [projVal_pair (a := .prod prfCkStTy recvQTy) (b := idealShadowTy),
    projVal_pair (a := prfCkStTy) (b := recvQTy), projVal_embedVal]
  simp only [letV_eval, bindV_eval, v, Expr.eval, ckx_step_wk, ckx_refl_wk, ckx_get_succ,
    ckx_get_zero, simulateQ_bind, map_bind]
  have hI0 : ShElimInv P (shOf P (ckIdealS sR)) (projVal prfCkStTy sR.1).2.2.2.1.2.2.2 := by
    rw [ckIdealS_eq_projVal]; rfl
  rw [authCkRecv_elim S F.K_on F.K_ro opk P _ _ _ _ _ _
    (by simpa only [ahsIdealSessions, ahsfHybrid, v, Expr.eval,
      ckx_step_wk, ckx_refl_wk, ckx_get_succ, ckx_get_zero] using hI0)]
  rw [map_eq_bind_pure_comp]
  refine bind_eq_bind_support ?_ fun rsf hrsf => ?_
  · apply congrArg (simulateQ (primElim0 P))
    exact authCkRecvKB_ce (hidx := rfl) (hchal := rfl) (hfhst := rfl) (hx := rfl)
  have hrsfRaw := mem_support_simulateQ (primElim0 P) _ hrsf
  have hLeaf := AllLeaves_mem_support
    (allLeaves_of_holdsOnLeaves (authCkRecvKB_idealS S F.K_on F.K_ro opk _ _ _ _ _)) hrsfRaw
  dsimp only [Env.get, ckx_step_wk, ckx_refl_wk, ckx_get_succ, ckx_get_zero] at hLeaf
  simp only [Comp.eval, Expr.eval, simulateQ_pure, Function.comp_apply, map_pure]
  change pure (embedVal RSF rsf, embedVal idealShadowTy (shOf P (ckIdealS sR))) =
    pure (embedVal RSF rsf, embedVal idealShadowTy
      (shOf P (projVal authHybridStateFixedTy (embedVal RSF rsf).2).1.2.2.2))
  rw [embedVal_snd, projVal_embedVal, hLeaf, ckIdealS_eq_projVal]

private theorem ckRebuild_idealS {Γ : List (Ty pqAtomicSig)}
    (sE : Expr pqAtomicOps Γ (embedTy prfCkStTy))
    (fsE : Expr pqAtomicOps Γ authFixedShadowStTy) (ρ : Env Γ) :
    ckIdealS ((AuthCoreKArms.ckRebuildE sE fsE).eval ρ) =
      (projVal authHybridStateFixedTy (fsE.eval ρ).1).1.2.2.2 := rfl

private theorem prfCkSendArm_lift (S : Setup) (F : AuthKindFuels) (P : Primitives) (opk : Bool)
    (xv : authSendQAtomicTy.denote)
    (sR : (Ty.prod (embedTy prfCkStTy) roBothAvlTy).denote)
    (qv : ((authCodec S).Q).denote) :
    Prod.map id (liftCk P) <$>
      simulateQ (primElim0 P)
        ((Comp.bind (.bind (AuthCoreKArms.liftAuthPrim1
            (letV (.fst (.var .zero)) fun s =>
             letV (.snd (.var (.succ .zero))) fun x =>
             letV (.fst (.snd (v s))) fun idx =>
             letV (.fst (.snd (.snd (v s)))) fun chalP =>
             letV (.snd (.snd (.snd (v s)))) fun fhst =>
             AuthCoreKArms.authCkSendKB S F.K_on F.K_ro opk idx chalP fhst x)
            (.pair (.fst .v1) .v0))
          (syncFixedShadowRespC F.K_cap .v0 (.snd .v2)))
          (.ret (.pair (.fst .v0) (AuthCoreKArms.ckRebuildE (.fst .v2) (.snd .v0)))) :
          Comp pqAtomicOps pqAuthPrimIface _
            (.prod (authCodec S).R (.prod (embedTy prfCkStTy) roBothAvlTy))).eval
          (.cons xv (.cons sR (.cons qv .nil)))) =
    simulateQ (primElim0 P)
      ((shadowBind2C (t := embedTy RSF)
        (AuthCoreKArmsH.liftAuthPrim1
          (letV (.fst (.fst (.var .zero))) fun s =>
           letV (.snd (.fst (.var (.succ .zero)))) fun x =>
           letV (.snd (.var (.succ (.succ .zero)))) fun sh =>
           letV (.fst (.snd (v s))) fun idx =>
           letV (.fst (.snd (.snd (v s)))) fun chalP =>
           letV (.snd (.snd (.snd (v s)))) fun fhst =>
           AuthCoreKArmsH.authCkSendKB S F.K_on F.K_ro opk idx chalP fhst x sh)
          (.pair (.pair (.fst .v1) .v0) .v2))
        (syncFixedShadowRespC F.K_cap .v0 (.snd .v2))
        (.ret (.pair (.fst .v0) (AuthCoreKArmsH.ckRebuildE (.fst .v2) (.snd .v0)))) :
        Comp pqAtomicOps pqAuthPrimIface _
          (.prod (authCodec S).R (.prod (.prod (embedTy prfCkStTy) roBothAvlTy) shA))).eval
        (.cons xv (.cons (liftCk P sR) (.cons qv .nil)))) :=
  shadowBind2C_sync_lift (stTy := prfCkStTy) S F.K_cap P ckIdealS (liftCk P) (fun _ => rfl)
    AuthCoreKArms.ckRebuildE AuthCoreKArmsH.ckRebuildE (ckRebuildE_H_eq (.fst .v2) (.snd .v0))
    (fun _ _ _ => ckRebuild_idealS _ _ _) _ _
    xv sR qv (ckSend_pre_elim S F P opk xv sR qv)

private theorem prfCkRecvArm_lift (S : Setup) (F : AuthKindFuels) (P : Primitives) (opk : Bool)
    (xv : authRecvQAtomicTy.denote)
    (sR : (Ty.prod (embedTy prfCkStTy) roBothAvlTy).denote)
    (qv : ((authCodec S).Q).denote) :
    Prod.map id (liftCk P) <$>
      simulateQ (primElim0 P)
        ((Comp.bind (.bind (AuthCoreKArms.liftAuthPrim1
            (letV (.fst (.var .zero)) fun s =>
             letV (.snd (.var (.succ .zero))) fun x =>
             letV (.fst (.snd (v s))) fun idx =>
             letV (.fst (.snd (.snd (v s)))) fun chalP =>
             letV (.snd (.snd (.snd (v s)))) fun fhst =>
             AuthCoreKArms.authCkRecvKB S F.K_on F.K_ro opk idx chalP fhst x)
            (.pair (.fst .v1) .v0))
          (syncFixedShadowRespC F.K_cap .v0 (.snd .v2)))
          (.ret (.pair (.fst .v0) (AuthCoreKArms.ckRebuildE (.fst .v2) (.snd .v0)))) :
          Comp pqAtomicOps pqAuthPrimIface _
            (.prod (authCodec S).R (.prod (embedTy prfCkStTy) roBothAvlTy))).eval
          (.cons xv (.cons sR (.cons qv .nil)))) =
    simulateQ (primElim0 P)
      ((shadowBind2C (t := embedTy RSF)
        (AuthCoreKArmsH.liftAuthPrim1
          (letV (.fst (.fst (.var .zero))) fun s =>
           letV (.snd (.fst (.var (.succ .zero)))) fun x =>
           letV (.snd (.var (.succ (.succ .zero)))) fun sh =>
           letV (.fst (.snd (v s))) fun idx =>
           letV (.fst (.snd (.snd (v s)))) fun chalP =>
           letV (.snd (.snd (.snd (v s)))) fun fhst =>
           bindV (AuthCoreKArmsH.authCkRecvKB S F.K_on F.K_ro opk idx chalP fhst x sh) fun r =>
           .ret (.pair (v r) (v sh)))
          (.pair (.pair (.fst .v1) .v0) .v2))
        (syncFixedShadowRespC F.K_cap .v0 (.snd .v2))
        (.ret (.pair (.fst .v0) (AuthCoreKArmsH.ckRebuildE (.fst .v2) (.snd .v0)))) :
        Comp pqAtomicOps pqAuthPrimIface _
          (.prod (authCodec S).R (.prod (.prod (embedTy prfCkStTy) roBothAvlTy) shA))).eval
        (.cons xv (.cons (liftCk P sR) (.cons qv .nil)))) :=
  shadowBind2C_sync_lift (stTy := prfCkStTy) S F.K_cap P ckIdealS (liftCk P) (fun _ => rfl)
    AuthCoreKArms.ckRebuildE AuthCoreKArmsH.ckRebuildE (ckRebuildE_H_eq (.fst .v2) (.snd .v0))
    (fun _ _ _ => ckRebuild_idealS _ _ _) _ _
    xv sR qv (ckRecv_pre_elim S F P opk xv sR qv)

private theorem ckBaseArmC_lift (S : Setup) (P : Primitives) {arg : Ty pqSig}
    (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authHybridStateFixedTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSF)
    (hStep : ∀ (fhst : authHybridStateFixedTy.denote) (x : arg.denote)
      (p : (authHybridStateFixedTy.prod arg).denote) (rsf : RSF.denote),
      rsf ∈ support ((step (Γ₁ := [authHybridStateFixedTy, .prod authHybridStateFixedTy arg])
          (Γ₂ := [arg, authHybridStateFixedTy, .prod authHybridStateFixedTy arg])
          .zero .zero).eval (.cons x (.cons fhst (.cons p .nil)))) →
        rsf.2.1.2.2.2 = fhst.1.2.2.2)
    (xv : (embedTy arg).denote)
    (sR : (Ty.prod (embedTy prfCkStTy) roBothAvlTy).denote)
    (qv : ((authCodec S).Q).denote) :
    Prod.map id (liftCk P) <$>
        simulateQ (primElim0 P)
          ((AuthCoreKArms.ckBaseArmC S step).eval (.cons xv (.cons sR (.cons qv .nil)))) =
      simulateQ (primElim0 P)
        ((shadowArmC (AuthCoreKArmsH.ckBaseArmC S step)).eval
          (.cons xv (.cons (liftCk P sR) (.cons qv .nil)))) := by
  rw [ckBaseArmC_H_eq]
  exact shadowArmC_lift (primElim0 P) P ckIdealS (liftCk P) (fun _ => rfl) _ xv sR qv
    (ckBaseArmC_idealS S step hStep xv sR qv)

private theorem ckRoArm_lift (S : Setup) (F : AuthKindFuels) (P : Primitives)
    (xv : (PB 192 : Ty pqAtomicSig).denote)
    (sR : (Ty.prod (embedTy prfCkStTy) roBothAvlTy).denote)
    (qv : ((authCodec S).Q).denote) :
    Prod.map id (liftCk P) <$>
        simulateQ (primElim0 P)
          ((Comp.bind (roFixedShadowArmC aiAuthPrim F.K_cap (.pair (.snd (.snd (.snd (.fst .v1)))) (.snd .v1)) .v0)
            (.ret (.pair (.fst .v0) (AuthCoreKArms.ckRebuildE (.fst .v2) (.snd .v0)))) :
            Comp pqAtomicOps pqAuthPrimIface _
              (.prod (authCodec S).R (.prod (embedTy prfCkStTy) roBothAvlTy))).eval
            (.cons xv (.cons sR (.cons qv .nil)))) =
      simulateQ (primElim0 P)
        ((shadowArmC
          (.bind (roFixedShadowArmC aiAuthPrim F.K_cap (.pair (.snd (.snd (.snd (.fst .v1)))) (.snd .v1)) .v0)
            (.ret (.pair (.fst .v0) (AuthCoreKArmsH.ckRebuildE (.fst .v2) (.snd .v0))))) :
          Comp pqAtomicOps pqAuthPrimIface _
            (.prod (authCodec S).R (.prod (.prod (embedTy prfCkStTy) roBothAvlTy) shA))).eval
          (.cons xv (.cons (liftCk P sR) (.cons qv .nil)))) := by
  rw [ckRebuildE_H_eq]
  refine shadowArmC_lift (primElim0 P) P ckIdealS (liftCk P) (fun _ => rfl) _ xv sR qv ?_
  intro p hp
  obtain ⟨roOut, hro, rfl⟩ := mem_support_bind_ret _ _ _ p hp
  exact roFixedShadowArmC_idealS aiAuthPrim F.K_cap _ _ _ roOut (by with_reducible exact hro)

private theorem ckRoRootArm_lift (S : Setup) (F : AuthKindFuels) (P : Primitives)
    (xv : (Ty.prod (PB 32) (PB 32) : Ty pqAtomicSig).denote)
    (sR : (Ty.prod (embedTy prfCkStTy) roBothAvlTy).denote)
    (qv : ((authCodec S).Q).denote) :
    Prod.map id (liftCk P) <$>
        simulateQ (primElim0 P)
          ((Comp.bind (roRootFixedShadowArmC aiAuthPrim F.K_cap (.pair (.snd (.snd (.snd (.fst .v1)))) (.snd .v1)) .v0)
            (.ret (.pair (.fst .v0) (AuthCoreKArms.ckRebuildE (.fst .v2) (.snd .v0)))) :
            Comp pqAtomicOps pqAuthPrimIface _
              (.prod (authCodec S).R (.prod (embedTy prfCkStTy) roBothAvlTy))).eval
            (.cons xv (.cons sR (.cons qv .nil)))) =
      simulateQ (primElim0 P)
        ((shadowArmC
          (.bind (roRootFixedShadowArmC aiAuthPrim F.K_cap (.pair (.snd (.snd (.snd (.fst .v1)))) (.snd .v1)) .v0)
            (.ret (.pair (.fst .v0) (AuthCoreKArmsH.ckRebuildE (.fst .v2) (.snd .v0))))) :
          Comp pqAtomicOps pqAuthPrimIface _
            (.prod (authCodec S).R (.prod (.prod (embedTy prfCkStTy) roBothAvlTy) shA))).eval
          (.cons xv (.cons (liftCk P sR) (.cons qv .nil)))) := by
  rw [ckRebuildE_H_eq]
  refine shadowArmC_lift (primElim0 P) P ckIdealS (liftCk P) (fun _ => rfl) _ xv sR qv ?_
  intro p hp
  obtain ⟨roOut, hro, rfl⟩ := mem_support_bind_ret _ _ _ p hp
  exact roRootFixedShadowArmC_idealS aiAuthPrim F.K_cap _ _ _ roOut (by with_reducible exact hro)

private theorem prfCkKindHandle_lift (S : Setup) (F : AuthKindFuels) (P : Primitives)
    (sR : (Ty.prod (embedTy prfCkStTy) roBothAvlTy).denote) (t : AuthQuery S) :
    simulateQ (primElim0 P) (Prod.map id (liftCk P) <$> (AuthCoreKArms.prfCkKindHandleC S F).eval (.cons sR (.cons
        ((authCodec S).qenc t) .nil))) =
      simulateQ (primElim0 P) ((AuthCoreKArmsH.prfCkKindHandleC S F).eval (.cons (liftCk P sR) (.cons
          ((authCodec S).qenc t) .nil))) := by
  dsimp only [AuthCoreKArms.prfCkKindHandleC, AuthCoreKArmsH.prfCkKindHandleC]
  refine dispatchAuthQ_lift_eq
    (outR := .prod (authCodec S).R (.prod (embedTy prfCkStTy) roBothAvlTy))
    (outH := .prod (authCodec S).R (.prod (.prod (embedTy prfCkStTy) roBothAvlTy) shA))
    (primElim0 P) (Prod.map id (liftCk P)) sR (liftCk P sR) t
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro xv qv
    refine ckBaseArmC_lift S P (fun fhst u => initPrin1KeyFixedKB F fhst u) ?_ xv sR qv
    intro fhst x p rsf h
    exact initPrin1KeyFixedKB_idealS F (Γ₁ := [authHybridStateFixedTy, _]) .zero .zero
      (.cons x (.cons fhst (.cons p .nil))) rsf (by with_reducible exact h)
  · intro xv qv
    refine ckBaseArmC_lift S P (fun fhst u => corruptFixedKB F fhst u) ?_ xv sR qv
    intro fhst x p rsf h
    exact corruptFixedKB_idealS F (Γ₁ := [authHybridStateFixedTy, _]) .zero .zero
      (.cons x (.cons fhst (.cons p .nil))) rsf (by with_reducible exact h)
  · intro xv qv
    refine ckBaseArmC_lift S P (fun fhst x => genSpkFixedKB F fhst x) ?_ xv sR qv
    intro fhst x p rsf h
    exact genSpkFixedKB_idealS F (Γ₁ := [authHybridStateFixedTy, _]) .zero .zero
      (.cons x (.cons fhst (.cons p .nil))) rsf (by with_reducible exact h)
  · intro xv qv
    refine ckBaseArmC_lift S P (fun fhst x => genOpkFixedKB F fhst x) ?_ xv sR qv
    intro fhst x p rsf h
    exact genOpkFixedKB_idealS F (Γ₁ := [authHybridStateFixedTy, _]) .zero .zero
      (.cons x (.cons fhst (.cons p .nil))) rsf (by with_reducible exact h)
  · intro xv qv
    with_reducible exact prfCkSendArm_lift S F P true xv sR qv
  · intro xv qv
    with_reducible exact prfCkSendArm_lift S F P false xv sR qv
  · intro xv qv
    with_reducible exact prfCkRecvArm_lift S F P true xv sR qv
  · intro xv qv
    with_reducible exact prfCkRecvArm_lift S F P false xv sR qv
  · intro xv qv
    with_reducible exact ckRoArm_lift S F P xv sR qv
  · intro xv qv
    with_reducible exact ckRoRootArm_lift S F P xv sR qv
  · intro xv qv
    refine shadowArmC_lift (primElim0 P) P ckIdealS (liftCk P) (fun _ => rfl) _ xv sR qv ?_
    intro p hp
    change p ∈ support (pure _) at hp; rw [mem_support_pure_iff] at hp; subst hp; rfl
  · intro xv qv
    refine ckBaseArmC_lift S P (fun fhst sk => registerFixedKB fhst sk) ?_ xv sR qv
    intro fhst x p rsf h
    exact registerFixedKB_idealS (Γ₁ := [authHybridStateFixedTy, _]) .zero .zero
      (.cons x (.cons fhst (.cons p .nil))) rsf (by with_reducible exact h)

/-- One-stage `ForgetSimUnder (primElim0 P)` witness from `prfCk1KeyKindProg S b` to
`prfCk1KeyKindProgH S b` via `liftCk P`. -/
theorem prfCk1KeyKindProgH_forgetSim (S : Setup) (b : QueryBudget) (P : Primitives)
    (x : Bytes × Bytes) :
    ForgetSimUnder (primElim0 P)
      (AuthCoreKArms.prfCk1KeyKindProg S b)
      (AuthCoreKArmsH.prfCk1KeyKindProgH S b)
      (liftCk P) (m := 0) (fun _ _ => False) (fun _ => 0) x
      (fun _ _ => True) where
  hInit := ⟨congrArg (simulateQ (primElim0 P)) (prfCkInit_lift S b P x), fun _ _ => trivial⟩
  hHandle _ sR t _ _ _ := ⟨prfCkKindHandle_lift S (AuthKindFuels.ofBudget S b) P sR t, fun _ _ => trivial⟩
  hFinish _ sR bOut _ _ := by
    dsimp only [AuthCoreKArms.prfCk1KeyKindProg, AuthCoreKArmsH.prfCk1KeyKindProgH]
    rw [shadowFstC_eval]
    rfl

/-- **Program-level `primElim0 P` equality** for `prfCk1KeyKindProgH`. -/
theorem prfCk1KeyKindProgH_elim (S : Setup) (b : QueryBudget) (P : Primitives)
    (Adv : Unit → OracleComp (unifSpec + authSpec S) Bool) (x : Bytes × Bytes) :
    simulateQ (primElim0 P) ((AuthCoreKArmsH.prfCk1KeyKindProgH S b).eval Adv x) =
      simulateQ (primElim0 P) ((AuthCoreKArms.prfCk1KeyKindProg S b).eval Adv x) :=
  ((prfCk1KeyKindProgH_forgetSim S b P x).eval_eq (primElim0 P) Adv fun _ j => j.elim0).symm

/-- Challenger-level `simulateQ` equality for any implementation absorbing `primElim0 P`. -/
theorem prfCk1KeyKindProgH_simulateQ_eval_eq (S : Setup) (b : QueryBudget) (P : Primitives)
    {mm : Type → Type} [Monad mm] [LawfulMonad mm]
    (impl : QueryImpl PrimBaseSpec mm)
    (hAbs : ∀ q, simulateQ impl (primElim0 P q) = impl q)
    (Adv : Unit → OracleComp (unifSpec + authSpec S) Bool) (x : Bytes × Bytes) :
    simulateQ impl ((AuthCoreKArmsH.prfCk1KeyKindProgH S b).eval Adv x) =
      simulateQ impl ((AuthCoreKArms.prfCk1KeyKindProg S b).eval Adv x) :=
  ((prfCk1KeyKindProgH_forgetSim S b P x).simulateQ_eval_eq impl hAbs Adv
    fun _ j => j.elim0).symm

end CkProgram

/-! ## 4. Program-level two-stage `primElim0` refinement for `aeadCpa1KeyKindProgH` -/

section CpaProgram

@[expose] def cpaIdealS (sR : (Ty.prod (embedTy cpaStTy) roBothAvlTy).denote) :
    List idealAuthSessionTy.denote :=
  (projVal authHybridStateFixedTy sR.1.2.2).1.2.2.2

@[expose] def liftCpa (P : Primitives) (sR : (Ty.prod (embedTy cpaStTy) roBothAvlTy).denote) :
    (Ty.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA).denote :=
  (sR, embedVal idealShadowTy (shOf P (cpaIdealS sR)))

private theorem cpaIdealS_eq_projVal (sR : (Ty.prod (embedTy cpaStTy) roBothAvlTy).denote) :
    cpaIdealS sR = (projVal cpaStTy sR.1).2.2.1.2.2.2 := rfl

private theorem cpaBaseArmC_H_eq (S : Setup) {arg : Ty pqSig}
    (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authHybridStateFixedTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSF)
    {Γ : List (Ty pqAtomicSig)} :
    AuthCoreKArmsH.cpaBaseArmC (Γ := Γ) S step = AuthCoreKArms.cpaBaseArmC (Γ := Γ) S step := rfl

private theorem cpaRebuildE_H_eq {Γ : List (Ty pqAtomicSig)}
    (sE : Expr pqAtomicOps Γ (embedTy cpaStTy))
    (fsE : Expr pqAtomicOps Γ authFixedShadowStTy) :
    AuthCoreKArmsH.cpaRebuildE sE fsE = AuthCoreKArms.cpaRebuildE sE fsE := rfl

private theorem cpaBaseArmC_idealS (S : Setup) {arg : Ty pqSig}
    (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authHybridStateFixedTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSF)
    (hStep : ∀ (fhst : authHybridStateFixedTy.denote) (x : arg.denote)
      (p : (authHybridStateFixedTy.prod arg).denote) (rsf : RSF.denote),
      rsf ∈ support ((step (Γ₁ := [authHybridStateFixedTy, .prod authHybridStateFixedTy arg])
          (Γ₂ := [arg, authHybridStateFixedTy, .prod authHybridStateFixedTy arg])
          .zero .zero).eval (.cons x (.cons fhst (.cons p .nil)))) →
        rsf.2.1.2.2.2 = fhst.1.2.2.2)
    (xv : (embedTy arg).denote)
    (sR : (Ty.prod (embedTy cpaStTy) roBothAvlTy).denote)
    (qv : ((authCodec S).Q).denote) :
    ∀ p ∈ support ((AuthCoreKArms.cpaBaseArmC S step).eval (.cons xv (.cons sR (.cons qv .nil)))),
      cpaIdealS p.2 = cpaIdealS sR := by
  intro p hp
  obtain ⟨u, hu, rfl⟩ := mem_support_bind_ret _ _ _ p hp
  rw [liftAuthPrim1_eval, support_map, Set.mem_image] at hu
  obtain ⟨rsf, hrsf, rfl⟩ := hu
  simp only [letV_eval, Expr.v0, Expr.v1, Expr.eval, Env.get] at hrsf
  rw [projVal_pair (a := authHybridStateFixedTy) (b := arg)] at hrsf
  have hEq := hStep _ _ _ rsf hrsf
  change (projVal authHybridStateFixedTy (embedVal authHybridStateFixedTy rsf.2)).1.2.2.2 =
    (projVal authHybridStateFixedTy sR.1.2.2).1.2.2.2
  rw [projVal_embedVal]
  exact hEq

private theorem cpaInit_lift (S : Setup) (b : QueryBudget) (P : Primitives) (x : Unit) :
    Prod.map id (liftCpa P) <$> (AuthCoreKArms.cpaKindInitC S b).eval (.cons x .nil) =
      ((AuthCoreKArmsH.aeadCpa1KeyKindProgH S b).init).eval (.cons x .nil) := by
  dsimp only [AuthCoreKArmsH.aeadCpa1KeyKindProgH]
  have hInitEq : (AuthCoreKArmsH.cpaKindInitC S b).eval (.cons x .nil) =
      (AuthCoreKArms.cpaKindInitC S b).eval (.cons x .nil) := rfl
  rw [shadowInitC_eval, hInitEq, map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  refine bind_congr_support _ _ _ fun p hp => ?_
  dsimp only [AuthCoreKArms.cpaKindInitC, Comp.eval] at hp
  rw [mem_support_bind_iff] at hp
  obtain ⟨u, hu, hp2⟩ := hp
  have huMap : u ∈ support (embedVal (.prod .unit cpaStTy) <$>
      (cpaInitC S b.q_total).eval (.cons () .nil)) := by
    rwa [← mapComp_eval tlAuthPrim (cpaInitC S b.q_total)
      (comp_queries_zero_of_zero (fun _ => rfl) _) (.cons () .nil)]
  rw [support_map, Set.mem_image] at huMap
  obtain ⟨v0, hv0, rfl⟩ := huMap
  simp only [cpaInitC, bindV_eval, Comp.eval, mem_support_bind_iff,
    mem_support_pure_iff] at hv0
  rcases hv0 with ⟨idx, _, rfl⟩
  simp only [Expr.eval, Env.get, Expr.v0, mem_support_pure_iff] at hp2
  subst hp2
  simp only [Function.comp_apply, Prod.map_apply, id_eq, liftCpa, cpaIdealS]
  rw [embedVal_snd, embedVal_snd, embedVal_snd, projVal_embedVal]
  rfl

private theorem cpaRecv_pre_elim (S : Setup) (F : AuthKindFuels) (P : Primitives) (opk : Bool)
    (xv : authRecvQAtomicTy.denote)
    (sR : (Ty.prod (embedTy cpaStTy) roBothAvlTy).denote)
    (qv : ((authCodec S).Q).denote) :
    simulateQ (primElim0 P)
      ((AuthCoreKArmsH.liftAuthPrim1
        (letV (.fst (.fst (.var .zero))) fun fhst =>
         letV (.snd (.fst (.var (.succ .zero)))) fun x =>
         letV (.snd (.var (.succ (.succ .zero)))) fun sh =>
         bindV (AuthCoreKArmsH.cpaRecvKC S F.K_on F.K_ro opk fhst x sh) fun r =>
         .ret (.pair (v r) (v sh)))
        (.pair (.pair (.snd (.snd (.fst .v1))) .v0) .v2)).eval
        (.cons xv (.cons sR (.cons (embedVal idealShadowTy (shOf P (cpaIdealS sR)))
          (.cons qv .nil))))) =
      (fun tv => (tv, embedVal idealShadowTy
          (shOf P (projVal authHybridStateFixedTy tv.2).1.2.2.2))) <$>
        simulateQ (primElim0 P)
          ((AuthCoreKArms.liftAuthPrim1
            (letV (.fst (.var .zero)) fun fhst =>
             letV (.snd (.var (.succ .zero))) fun x =>
             AuthCoreKArms.cpaRecvKC S F.K_on F.K_ro opk fhst x)
            (.pair (.snd (.snd (.fst .v1))) .v0)).eval
            (.cons xv (.cons sR (.cons qv .nil)))) := by
  rw [liftAuthPrim1H_eval, liftAuthPrim1_eval, simulateQ_map, simulateQ_map, Functor.map_map]
  simp only [Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get,
    AuthCoreKArmsH.cpaRecvKC, AuthCoreKArms.cpaRecvKC]
  rw [projVal_pair (a := .prod authHybridStateFixedTy recvQTy) (b := idealShadowTy),
    projVal_pair (a := authHybridStateFixedTy) (b := recvQTy), projVal_embedVal]
  simp only [letV_eval, bindV_eval, v, Expr.eval, ckx_step_wk, ckx_refl_wk, ckx_get_succ,
    ckx_get_zero, simulateQ_bind, map_bind]
  have hI0 : ShElimInv P (shOf P (cpaIdealS sR))
      (projVal authHybridStateFixedTy sR.1.2.2).1.2.2.2 := rfl
  rw [cpaRecv_elim S F.K_on F.K_ro opk P _ _ _ _
    (by simpa only [ahsIdealSessions, ahsfHybrid, v, Expr.eval,
      ckx_step_wk, ckx_refl_wk, ckx_get_succ, ckx_get_zero] using hI0)]
  rw [map_eq_bind_pure_comp]
  refine bind_eq_bind_support ?_ fun rsf hrsf => ?_
  · apply congrArg (simulateQ (primElim0 P))
    exact cpaRecvKC_ce (hfhst := rfl) (hx := rfl)
  have hrsfRaw := mem_support_simulateQ (primElim0 P) _ hrsf
  have hLeaf := AllLeaves_mem_support
    (allLeaves_of_holdsOnLeaves (cpaRecvKC_idealS S F.K_on F.K_ro opk _ _ _)) hrsfRaw
  dsimp only [Env.get, ckx_step_wk, ckx_refl_wk, ckx_get_succ, ckx_get_zero] at hLeaf
  simp only [Comp.eval, Expr.eval, simulateQ_pure, Function.comp_apply, map_pure]
  change pure (embedVal RSF rsf, embedVal idealShadowTy (shOf P (cpaIdealS sR))) =
    pure (embedVal RSF rsf, embedVal idealShadowTy
      (shOf P (projVal authHybridStateFixedTy (embedVal RSF rsf).2).1.2.2.2))
  rw [embedVal_snd, projVal_embedVal, hLeaf]
  rfl

private theorem cpaRebuild_idealS {Γ : List (Ty pqAtomicSig)}
    (sE : Expr pqAtomicOps Γ (embedTy cpaStTy))
    (fsE : Expr pqAtomicOps Γ authFixedShadowStTy) (ρ : Env Γ) :
    cpaIdealS ((AuthCoreKArms.cpaRebuildE sE fsE).eval ρ) =
      (projVal authHybridStateFixedTy (fsE.eval ρ).1).1.2.2.2 := rfl

private theorem cpaRecvArm_body_lift (S : Setup) (F : AuthKindFuels) (P : Primitives) (opk : Bool)
    (xv : authRecvQAtomicTy.denote)
    (sR : (Ty.prod (embedTy cpaStTy) roBothAvlTy).denote)
    (qv : ((authCodec S).Q).denote) :
    Prod.map id (liftCpa P) <$>
      simulateQ (primElim0 P)
        ((Comp.bind (.bind (AuthCoreKArms.liftAuthPrim1
            (letV (.fst (.var .zero)) fun fhst =>
             letV (.snd (.var (.succ .zero))) fun x =>
             AuthCoreKArms.cpaRecvKC S F.K_on F.K_ro opk fhst x)
            (.pair (.snd (.snd (.fst .v1))) .v0))
          (syncFixedShadowRespC F.K_cap .v0 (.snd .v2)))
          (.ret (.pair (.fst .v0) (AuthCoreKArms.cpaRebuildE (.fst .v2) (.snd .v0)))) :
          Comp pqAtomicOps pqAuthPrimIface _
            (.prod (authCodec S).R (.prod (embedTy cpaStTy) roBothAvlTy))).eval
          (.cons xv (.cons sR (.cons qv .nil)))) =
    simulateQ (primElim0 P)
      ((shadowBind2C (t := embedTy RSF)
        (AuthCoreKArmsH.liftAuthPrim1
          (letV (.fst (.fst (.var .zero))) fun fhst =>
           letV (.snd (.fst (.var (.succ .zero)))) fun x =>
           letV (.snd (.var (.succ (.succ .zero)))) fun sh =>
           bindV (AuthCoreKArmsH.cpaRecvKC S F.K_on F.K_ro opk fhst x sh) fun r =>
           .ret (.pair (v r) (v sh)))
          (.pair (.pair (.snd (.snd (.fst .v1))) .v0) .v2))
        (syncFixedShadowRespC F.K_cap .v0 (.snd .v2))
        (.ret (.pair (.fst .v0) (AuthCoreKArmsH.cpaRebuildE (.fst .v2) (.snd .v0)))) :
        Comp pqAtomicOps pqAuthPrimIface _
          (.prod (authCodec S).R (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA))).eval
        (.cons xv (.cons (liftCpa P sR) (.cons qv .nil)))) :=
  shadowBind2C_sync_lift (a := authRecvQAtomicTy) (stTy := cpaStTy) S F.K_cap P
    cpaIdealS (liftCpa P) (fun _ => rfl)
    AuthCoreKArms.cpaRebuildE AuthCoreKArmsH.cpaRebuildE (cpaRebuildE_H_eq (.fst .v2) (.snd .v0))
    (fun _ _ _ => cpaRebuild_idealS _ _ _) _ _
    xv sR qv (cpaRecv_pre_elim S F P opk xv sR qv)

private theorem cpaRecvArm_lift (S : Setup) (F : AuthKindFuels) (P : Primitives) (opk : Bool)
    (xv : authRecvQAtomicTy.denote)
    (sR : (Ty.prod (embedTy cpaStTy) roBothAvlTy).denote)
    (qv : ((authCodec S).Q).denote) :
    Prod.map id (liftCpa P) <$>
        simulateQ (primElim0 P)
          ((AuthCoreKArms.cpaRecvArmC S F opk).eval (.cons xv (.cons sR (.cons qv .nil)))) =
      simulateQ (primElim0 P)
        ((AuthCoreKArmsH.cpaRecvArmC S F opk).eval
          (.cons xv (.cons (liftCpa P sR) (.cons qv .nil)))) := by
  dsimp only [AuthCoreKArms.cpaRecvArmC, AuthCoreKArmsH.cpaRecvArmC]
  exact cpaRecvArm_body_lift S F P opk xv sR qv

private theorem cpaSendPost_pre_elim (S : Setup) (F : AuthKindFuels) (P : Primitives) (opk : Bool)
    (xv : authSendQAtomicTy.denote)
    (sR : (Ty.prod (embedTy cpaStTy) roBothAvlTy).denote)
    (qv : ((authCodec S).Q).denote) :
    simulateQ (primElim0 P)
      ((AuthCoreKArmsH.liftAuthPrim1
        (letV (.fst (.fst (.var .zero))) fun s =>
         letV (.snd (.fst (.var (.succ .zero)))) fun x =>
         letV (.snd (.var (.succ (.succ .zero)))) fun sh =>
         letV (.fst (v s)) fun idx =>
         letV (.fst (.snd (v s))) fun ns =>
         letV (.snd (.snd (v s))) fun fhst =>
         bindV (AuthCoreKArmsH.cpaSendSlotKB S F.K_on F.K_ro opk false idx ns fhst x sh) fun rs =>
         letV (.fst (v rs)) fun r =>
         caseSumV (v r)
           (fun d => .ret (.pair (.pair (.fst (v d)) (.pair (v idx) (.snd (v d)))) (.snd (v rs))))
           (fun _ => .ret (.pair (.pair aNone (.pair (v idx) (.pair (v ns) (v fhst)))) (.snd (v rs)))))
        (.pair (.pair (.fst .v1) .v0) .v2)).eval
        (.cons xv (.cons sR (.cons (embedVal idealShadowTy (shOf P (cpaIdealS sR)))
          (.cons qv .nil))))) =
      (fun tv => (tv, embedVal idealShadowTy
          (shOf P (projVal authHybridStateFixedTy tv.2.2.2).1.2.2.2))) <$>
        simulateQ (primElim0 P)
          ((AuthCoreKArms.liftAuthPrim1
            (letV (.fst (.var .zero)) fun s =>
             letV (.snd (.var (.succ .zero))) fun x =>
             letV (.fst (v s)) fun idx =>
             letV (.fst (.snd (v s))) fun ns =>
             letV (.snd (.snd (v s))) fun fhst =>
             bindV (AuthCoreKArms.cpaSendSlotKB S F.K_on F.K_ro opk false idx ns fhst x) fun r =>
             caseSumV (v r)
               (fun d => .ret (.pair (.fst (v d)) (.pair (v idx) (.snd (v d)))))
               (fun _ => .ret (.pair aNone (.pair (v idx) (.pair (v ns) (v fhst))))))
            (.pair (.fst .v1) .v0)).eval (.cons xv (.cons sR (.cons qv .nil)))) := by
  rw [liftAuthPrim1H_eval, liftAuthPrim1_eval, simulateQ_map, simulateQ_map, Functor.map_map]
  simp only [Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get,
    AuthCoreKArmsH.cpaSendSlotKB, AuthCoreKArms.cpaSendSlotKB]
  rw [projVal_pair (a := .prod cpaStTy sendQTy) (b := idealShadowTy),
    projVal_pair (a := cpaStTy) (b := sendQTy), projVal_embedVal]
  simp only [letV_eval, bindV_eval, v, Expr.eval, ckx_step_wk, ckx_refl_wk, ckx_get_succ,
    ckx_get_zero, simulateQ_bind, map_bind]
  have hI0 : ShElimInv P (shOf P (cpaIdealS sR)) (projVal cpaStTy sR.1).2.2.1.2.2.2 := by
    rw [cpaIdealS_eq_projVal]; rfl
  rw [cpaSendSlot_elim S F.K_on F.K_ro opk P false _ _ _ _ _ _
    (by simpa only [ahsIdealSessions, ahsfHybrid, v, Expr.eval,
      ckx_step_wk, ckx_refl_wk, ckx_get_succ, ckx_get_zero] using hI0),
    bind_map_left]
  simp only [v, Expr.eval, ckx_step_wk, ckx_refl_wk, ckx_get_succ, ckx_get_zero]
  refine bind_eq_bind_support ?_ fun rVal _ => ?_
  · apply congrArg (simulateQ (primElim0 P))
    exact cpaSendSlotKB_ce (hidx := rfl) (hns := rfl) (hfhst := rfl) (hx := rfl)
  rcases rVal with ⟨resp, ns', fhst'⟩ | pPause
  · simp only [withShC, caseSumV_eval, comp_ret_eval, Expr.eval, Env.get,
      simulateQ_pure, map_pure]
    congr 1
    refine Prod.ext rfl ?_
    change embedVal idealShadowTy (shOf P fhst'.1.2.2.2) =
      embedVal idealShadowTy
        (shOf P (projVal authHybridStateFixedTy (embedVal authHybridStateFixedTy fhst')).1.2.2.2)
    rw [projVal_embedVal]
  · simp only [withShC, caseSumV_eval, comp_ret_eval, Expr.eval, Env.get,
      simulateQ_pure, map_pure]
    congr 1
    refine Prod.ext rfl ?_
    change embedVal idealShadowTy (shOf P (cpaIdealS sR)) =
      embedVal idealShadowTy (shOf P (projVal authHybridStateFixedTy
        (embedVal authHybridStateFixedTy (projVal cpaStTy sR.1).2.2)).1.2.2.2)
    rw [projVal_embedVal, cpaIdealS_eq_projVal]

private theorem cpaSendPre_pre_elim (S : Setup) (F : AuthKindFuels) (P : Primitives) (opk : Bool)
    {Γ₁ Γ₂ : List (Ty pqAtomicSig)}
    (xv : authSendQAtomicTy.denote)
    (sR : (Ty.prod (embedTy cpaStTy) roBothAvlTy).denote)
    (ρ₁ : Env Γ₁) (ρ₂ : Env Γ₂) :
    simulateQ (primElim0 P)
      ((AuthCoreKArmsH.liftAuthPrim1
        (letV (.fst (.fst (.var .zero))) fun s =>
         letV (.snd (.fst (.var (.succ .zero)))) fun x =>
         letV (.snd (.var (.succ (.succ .zero)))) fun sh =>
         letV (.fst (v s)) fun idx =>
         letV (.fst (.snd (v s))) fun ns =>
         letV (.snd (.snd (v s))) fun fhst =>
         bindV (AuthCoreKArmsH.cpaSendSlotKB S F.K_on F.K_ro opk true idx ns fhst x sh) fun rs =>
         letV (.fst (v rs)) fun r =>
         caseSumV (v r)
           (fun d => .ret (.pair (.inl (.pair (.fst (v d)) (.pair (v idx) (.snd (v d)))))
             (.snd (v rs))))
           (fun p => .ret (.pair (.inr (.pair (.fst (v p))
             (.pair (.fst (.snd (v p))) (.pair (v idx) (.snd (.snd (v p)))))))
             (.snd (v rs)))))
        (.pair (.pair (.fst .v1) .v2) .v0)).eval
        (.cons (embedVal idealShadowTy (shOf P (cpaIdealS sR)))
          (.cons sR (.cons xv ρ₁)))) =
      (fun preVal : (embedTy cpaPreTy).denote =>
          match preVal with
          | .inl u => (.inl u, embedVal idealShadowTy
              (shOf P (projVal authHybridStateFixedTy u.2.2.2).1.2.2.2))
          | .inr w => (.inr w, embedVal idealShadowTy
              (shOf P (projVal authHybridStateFixedTy w.2.2.2.2).1.2.2.2))) <$>
        simulateQ (primElim0 P)
          ((AuthCoreKArms.liftAuthPrim1
            (letV (.fst (.var .zero)) fun s =>
             letV (.snd (.var (.succ .zero))) fun x =>
             letV (.fst (v s)) fun idx =>
             letV (.fst (.snd (v s))) fun ns =>
             letV (.snd (.snd (v s))) fun fhst =>
             bindV (AuthCoreKArms.cpaSendSlotKB S F.K_on F.K_ro opk true idx ns fhst x) fun r =>
             caseSumV (v r)
               (fun d => .ret (.inl (.pair (.fst (v d)) (.pair (v idx) (.snd (v d))))))
               (fun p => .ret (.inr (.pair (.fst (v p))
                 (.pair (.fst (.snd (v p))) (.pair (v idx) (.snd (.snd (v p)))))))))
            (.pair (.fst .v1) .v0)).eval (.cons xv (.cons sR ρ₂))) := by
  rw [liftAuthPrim1H_eval, liftAuthPrim1_eval, simulateQ_map, simulateQ_map, Functor.map_map]
  simp only [Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get,
    AuthCoreKArmsH.cpaSendSlotKB, AuthCoreKArms.cpaSendSlotKB]
  rw [projVal_pair (a := .prod cpaStTy sendQTy) (b := idealShadowTy),
    projVal_pair (a := cpaStTy) (b := sendQTy), projVal_embedVal]
  simp only [letV_eval, bindV_eval, v, Expr.eval, ckx_step_wk, ckx_refl_wk, ckx_get_succ,
    ckx_get_zero, simulateQ_bind, map_bind]
  have hI0 : ShElimInv P (shOf P (cpaIdealS sR)) (projVal cpaStTy sR.1).2.2.1.2.2.2 := by
    rw [cpaIdealS_eq_projVal]; rfl
  rw [cpaSendSlot_elim S F.K_on F.K_ro opk P true _ _ _ _ _ _
    (by simpa only [ahsIdealSessions, ahsfHybrid, v, Expr.eval,
      ckx_step_wk, ckx_refl_wk, ckx_get_succ, ckx_get_zero] using hI0),
    bind_map_left]
  simp only [v, Expr.eval, ckx_step_wk, ckx_refl_wk, ckx_get_succ, ckx_get_zero]
  refine bind_eq_bind_support ?_ fun rVal hrVal => ?_
  · apply congrArg (simulateQ (primElim0 P))
    exact cpaSendSlotKB_ce (hidx := rfl) (hns := rfl) (hfhst := rfl) (hx := rfl)
  have hrRaw := mem_support_simulateQ (primElim0 P) _ hrVal
  have hLeaf := AllLeaves_mem_support
    (allLeaves_of_holdsOnLeaves (cpaSendSlotKB_pause_idealS S F.K_on F.K_ro opk _ _ _ _ _)) hrRaw
  rcases rVal with ⟨resp, ns', fhst'⟩ | ⟨chOut, pl, ns', fhst'⟩
  · simp only [withShC, caseSumV_eval, comp_ret_eval, Expr.eval, Env.get,
      simulateQ_pure, map_pure]
    congr 1
    refine Prod.ext rfl ?_
    change embedVal idealShadowTy (shOf P fhst'.1.2.2.2) =
      embedVal idealShadowTy
        (shOf P (projVal authHybridStateFixedTy (embedVal authHybridStateFixedTy fhst')).1.2.2.2)
    rw [projVal_embedVal]
  · dsimp only [CpaSendLeafOk, Env.get, ckx_step_wk, ckx_refl_wk, ckx_get_succ,
      ckx_get_zero] at hLeaf
    simp only [withShC, caseSumV_eval, comp_ret_eval, Expr.eval, Env.get,
      simulateQ_pure, map_pure]
    congr 1
    refine Prod.ext rfl ?_
    change embedVal idealShadowTy (shOf P (cpaIdealS sR)) =
      embedVal idealShadowTy
        (shOf P (projVal authHybridStateFixedTy (embedVal authHybridStateFixedTy fhst')).1.2.2.2)
    rw [projVal_embedVal, hLeaf, cpaIdealS_eq_projVal]

private theorem wrapInl_lift (S : Setup) (P : Primitives) {a : Ty pqAtomicSig}
    (m : Comp pqAtomicOps pqAuthPrimIface
      [a, .prod (embedTy cpaStTy) roBothAvlTy, (authCodec S).Q]
      (.prod (authCodec S).R (.prod (embedTy cpaStTy) roBothAvlTy)))
    (mH : Comp pqAtomicOps pqAuthPrimIface
      [a, .prod (.prod (embedTy cpaStTy) roBothAvlTy) shA, (authCodec S).Q]
      (.prod (authCodec S).R (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA)))
    (xv : a.denote)
    (sR : (Ty.prod (embedTy cpaStTy) roBothAvlTy).denote)
    (qv : ((authCodec S).Q).denote)
    (hm : Prod.map id (liftCpa P) <$>
        simulateQ (primElim0 P) (m.eval (.cons xv (.cons sR (.cons qv .nil)))) =
      simulateQ (primElim0 P) (mH.eval (.cons xv (.cons (liftCpa P sR) (.cons qv .nil))))) :
    forgetPreOut id (liftCpa P) <$>
        simulateQ (primElim0 P)
          ((Comp.bind m (.ret (.inl .v0)) : Comp pqAtomicOps pqAuthPrimIface _
            (.sum (.prod (authCodec S).R (.prod (embedTy cpaStTy) roBothAvlTy))
              (.prod (.prod (PB authMaxAdLen) (.prod (PB authMaxMsgLen) (PB authMaxMsgLen)))
                (.prod (embedTy cpaPayloadTy) (.prod (embedTy cpaStTy) roBothAvlTy))))).eval
            (.cons xv (.cons sR (.cons qv .nil)))) =
      simulateQ (primElim0 P)
        ((Comp.bind mH (.ret (.inl .v0)) : Comp pqAtomicOps pqAuthPrimIface _
          (.sum (.prod (authCodec S).R (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA))
            (.prod (.prod (PB authMaxAdLen) (.prod (PB authMaxMsgLen) (PB authMaxMsgLen)))
              (.prod (embedTy cpaPayloadTy)
                (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA))))).eval
          (.cons xv (.cons (liftCpa P sR) (.cons qv .nil)))) := by
  simp only [Comp.eval, simulateQ_bind, simulateQ_pure, Expr.eval, Env.get, Expr.v0, ← hm,
    bind_map_left, map_bind, map_pure]
  rfl

private theorem forgetPreOut_sim_bind_inl {ι : Type} {T : OracleSpec.{0, 0} ι}
    (φ : QueryImpl T (OracleComp T)) {α R C P₀ S₀ Sh : Type} (lift : S₀ → S₀ × Sh)
    (m₁ m₂ : OracleComp T α) (hm : m₁ = m₂) (r : R) (mkS : α → S₀) (sh : Sh)
    (hlift : ∀ a, lift (mkS a) = (mkS a, sh)) :
    (forgetPreOut (ch_den := C) (id : P₀ → P₀) lift <$>
        simulateQ φ (m₁ >>= fun a => pure (Sum.inl (r, mkS a)))) =
      simulateQ φ (m₂ >>= fun a => pure (Sum.inl (r, (mkS a, sh)))) := by
  rw [hm, simulateQ_bind, simulateQ_bind, map_bind]
  refine bind_congr fun a => ?_
  rw [simulateQ_pure, simulateQ_pure, map_pure]
  change pure (Sum.inl (r, lift (mkS a))) = pure (Sum.inl (r, (mkS a, sh)))
  rw [hlift a]

private theorem forgetPreOut_sim_pure_inr {ι : Type} {T : OracleSpec.{0, 0} ι}
    (φ : QueryImpl T (OracleComp T)) {R C P₀ S₀ Sh : Type} (lift : S₀ → S₀ × Sh)
    (c : C) (p : P₀) (s : S₀) (sh : Sh) (hlift : lift s = (s, sh)) :
    (forgetPreOut (R_den := R) id lift <$> simulateQ φ (pure (Sum.inr (c, (p, s))))) =
      simulateQ φ (pure (Sum.inr (c, (p, (s, sh))))) := by
  rw [simulateQ_pure, simulateQ_pure, map_pure]
  change pure (Sum.inr (c, p, lift s)) = pure (Sum.inr (c, p, s, sh))
  rw [hlift]

private theorem cpaSendPreArm_lift (S : Setup) (F : AuthKindFuels) (P : Primitives) (opk : Bool)
    (xv : authSendQAtomicTy.denote) (sR : (Ty.prod (embedTy cpaStTy) roBothAvlTy).denote) (qv :
        ((authCodec S).Q).denote) :
    forgetPreOut id (liftCpa P) <$> simulateQ (primElim0 P)
        ((Comp.bind (AuthCoreKArms.liftAuthPrim1
            (letV (.fst (.var .zero)) fun s => letV (.snd (.var (.succ .zero))) fun x =>
             letV (.fst (v s)) fun idx => letV (.fst (.snd (v s))) fun ns => letV (.snd (.snd (v s))) fun fhst =>
             bindV (AuthCoreKArms.cpaSendSlotKB S F.K_on F.K_ro opk true idx ns fhst x) fun r =>
             caseSumV (v r) (fun d => .ret (.inl (.pair (.fst (v d)) (.pair (v idx) (.snd (v d))))))
               (fun p => .ret (.inr (.pair (.fst (v p)) (.pair (.fst (.snd (v p))) (.pair (v idx) (.snd (.snd
                   (v p)))))))))
            (.pair (.fst .v1) .v0))
          (.caseSum .v0
            (.bind (syncRoBothC F.K_cap (fixedRoCacheE (.snd (.snd (.snd .v0)))) (fixedRootRoCacheE (.snd (.snd
                (.snd .v0)))) (.snd .v3))
              (.ret (.inl (.pair (.fst .v1) (.pair (.snd .v1) .v0)))))
            (.ret (.inr (.pair (.fst .v0) (.pair (.fst (.snd .v0)) (.pair (.snd (.snd .v0)) (.snd .v3))))))) :
          Comp pqAtomicOps pqAuthPrimIface _
            (.sum (.prod (authCodec S).R (.prod (embedTy cpaStTy) roBothAvlTy))
              (.prod (.prod (PB authMaxAdLen) (.prod (PB authMaxMsgLen) (PB authMaxMsgLen)))
                (.prod (embedTy cpaPayloadTy) (.prod (embedTy cpaStTy) roBothAvlTy))))).eval (.cons xv (.cons sR
                    (.cons qv .nil)))) =
    simulateQ (primElim0 P)
      ((Comp.bind (.ret (.fst .v1)) (.bind (.ret (.snd .v2))
          (.bind (AuthCoreKArmsH.liftAuthPrim1
              (letV (.fst (.fst (.var .zero))) fun s => letV (.snd (.fst (.var (.succ .zero)))) fun x =>
               letV (.snd (.var (.succ (.succ .zero)))) fun sh =>
               letV (.fst (v s)) fun idx => letV (.fst (.snd (v s))) fun ns => letV (.snd (.snd (v s))) fun fhst =>
               bindV (AuthCoreKArmsH.cpaSendSlotKB S F.K_on F.K_ro opk true idx ns fhst x sh) fun rs =>
               letV (.fst (v rs)) fun r =>
               caseSumV (v r) (fun d => .ret (.pair (.inl (.pair (.fst (v d)) (.pair (v idx) (.snd (v d))))) (.snd
                   (v rs))))
                 (fun p => .ret (.pair (.inr (.pair (.fst (v p)) (.pair (.fst (.snd (v p))) (.pair (v idx) (.snd (.snd
                     (v p))))))) (.snd (v rs)))))
              (.pair (.pair (.fst .v1) .v2) .v0))
            (.caseSum (.fst .v0)
              (.bind (syncRoBothC F.K_cap (fixedRoCacheE (.snd (.snd (.snd .v0)))) (fixedRootRoCacheE (.snd (.snd
                  (.snd .v0)))) (.snd .v3))
                (.ret (.inl (.pair (.fst .v1) (.pair (.pair (.snd .v1) .v0) (.snd .v2))))))
              (.ret (.inr (.pair (.fst .v0) (.pair (.fst (.snd .v0)) (.pair (.pair (.snd (.snd .v0)) (.snd .v3))
                  (.snd .v1))))))))) :
        Comp pqAtomicOps pqAuthPrimIface _
          (.sum (.prod (authCodec S).R (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA))
            (.prod (.prod (PB authMaxAdLen) (.prod (PB authMaxMsgLen) (PB authMaxMsgLen)))
              (.prod (embedTy cpaPayloadTy) (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA))))).eval
        (.cons xv (.cons (liftCpa P sR) (.cons qv .nil)))) := by
  rw [comp_bind_eval, comp_bind_eval, comp_ret_atomic_eval, pure_bind, comp_bind_eval, comp_ret_atomic_eval,
      pure_bind, comp_bind_eval]
  rw [show (Expr.fst .v1 : Expr pqAtomicOps _ _).eval (.cons xv (.cons (liftCpa P sR) (.cons qv .nil))) = sR from rfl,
    show (Expr.snd .v2 : Expr pqAtomicOps _ _).eval (.cons sR (.cons xv (.cons (liftCpa P sR)
        (.cons qv .nil)))) = embedVal idealShadowTy (shOf P (cpaIdealS sR)) from rfl,
    simulateQ_bind, simulateQ_bind, cpaSendPre_pre_elim S F P opk xv sR _ _, bind_map_left, map_bind]
  refine bind_congr fun preVal => ?_
  rcases preVal with u | w
  · let sh0 : shA.denote := embedVal idealShadowTy (shOf P (cpaIdealS sR))
    let sh1 : shA.denote := embedVal idealShadowTy (shOf P (projVal authHybridStateFixedTy u.2.2.2).1.2.2.2)
    have hSync := syncRoBothC_fixed_eval_eq (I := pqAuthPrimIface) F.K_cap (.snd (.snd (.snd .v0))) (.snd .v3) (.snd
        (.snd (.snd .v0))) (.snd .v3)
      (.cons u (.cons (t := embedTy cpaPreTy) (Sum.inl u) (.cons xv (.cons sR (.cons qv .nil)))))
      (.cons u (.cons (t := .prod (embedTy cpaPreTy) shA) (Sum.inl u, sh1) (.cons sh0 (.cons sR (.cons xv (.cons
          (liftCpa P sR) (.cons qv .nil))))))) rfl rfl
    exact forgetPreOut_sim_bind_inl (primElim0 P) (C := (Ty.prod (PB authMaxAdLen) (.prod (PB authMaxMsgLen)
        (PB authMaxMsgLen))).denote)
      (P₀ := (embedTy cpaPayloadTy).denote) (liftCpa P) _ _ hSync u.1 (fun avl' => (u.2, avl')) sh1 (fun _ => rfl)
  · let sh1 : shA.denote := embedVal idealShadowTy (shOf P (projVal authHybridStateFixedTy w.2.2.2.2).1.2.2.2)
    exact forgetPreOut_sim_pure_inr (primElim0 P) (R := (authCodec S).R.denote) (liftCpa P) w.1 w.2.1 (w.2.2,
        sR.2) sh1 rfl

private theorem cpaBaseArmC_lift (S : Setup) (P : Primitives) {arg : Ty pqSig}
    (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authHybridStateFixedTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSF)
    (hStep : ∀ (fhst : authHybridStateFixedTy.denote) (x : arg.denote)
      (p : (authHybridStateFixedTy.prod arg).denote) (rsf : RSF.denote),
      rsf ∈ support ((step (Γ₁ := [authHybridStateFixedTy, .prod authHybridStateFixedTy arg])
          (Γ₂ := [arg, authHybridStateFixedTy, .prod authHybridStateFixedTy arg])
          .zero .zero).eval (.cons x (.cons fhst (.cons p .nil)))) →
        rsf.2.1.2.2.2 = fhst.1.2.2.2)
    (xv : (embedTy arg).denote)
    (sR : (Ty.prod (embedTy cpaStTy) roBothAvlTy).denote)
    (qv : ((authCodec S).Q).denote) :
    Prod.map id (liftCpa P) <$>
        simulateQ (primElim0 P)
          ((AuthCoreKArms.cpaBaseArmC S step).eval (.cons xv (.cons sR (.cons qv .nil)))) =
      simulateQ (primElim0 P)
        ((shadowArmC (AuthCoreKArmsH.cpaBaseArmC S step)).eval
          (.cons xv (.cons (liftCpa P sR) (.cons qv .nil)))) := by
  rw [cpaBaseArmC_H_eq]
  exact shadowArmC_lift (primElim0 P) P cpaIdealS (liftCpa P) (fun _ => rfl) _ xv sR qv
    (cpaBaseArmC_idealS S step hStep xv sR qv)

private theorem cpaBaseArmC_inl_lift (S : Setup) (P : Primitives) {arg : Ty pqSig}
    (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authHybridStateFixedTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSF)
    (hStep : ∀ (fhst : authHybridStateFixedTy.denote) (x : arg.denote)
      (p : (authHybridStateFixedTy.prod arg).denote) (rsf : RSF.denote),
      rsf ∈ support ((step (Γ₁ := [authHybridStateFixedTy, .prod authHybridStateFixedTy arg])
          (Γ₂ := [arg, authHybridStateFixedTy, .prod authHybridStateFixedTy arg])
          .zero .zero).eval (.cons x (.cons fhst (.cons p .nil)))) →
        rsf.2.1.2.2.2 = fhst.1.2.2.2)
    (xv : (embedTy arg).denote)
    (sR : (Ty.prod (embedTy cpaStTy) roBothAvlTy).denote)
    (qv : ((authCodec S).Q).denote) :
    forgetPreOut id (liftCpa P) <$>
        simulateQ (primElim0 P)
          ((Comp.bind (AuthCoreKArms.cpaBaseArmC S step) (.ret (.inl .v0)) :
            Comp pqAtomicOps pqAuthPrimIface _
              (.sum (.prod (authCodec S).R (.prod (embedTy cpaStTy) roBothAvlTy))
                (.prod (.prod (PB authMaxAdLen) (.prod (PB authMaxMsgLen) (PB authMaxMsgLen)))
                  (.prod (embedTy cpaPayloadTy) (.prod (embedTy cpaStTy) roBothAvlTy))))).eval
            (.cons xv (.cons sR (.cons qv .nil)))) =
      simulateQ (primElim0 P)
        ((Comp.bind (shadowArmC (AuthCoreKArmsH.cpaBaseArmC S step)) (.ret (.inl .v0)) :
          Comp pqAtomicOps pqAuthPrimIface _
            (.sum (.prod (authCodec S).R (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA))
              (.prod (.prod (PB authMaxAdLen) (.prod (PB authMaxMsgLen) (PB authMaxMsgLen)))
                (.prod (embedTy cpaPayloadTy)
                  (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA))))).eval
          (.cons xv (.cons (liftCpa P sR) (.cons qv .nil)))) :=
  wrapInl_lift S P _ _ xv sR qv (cpaBaseArmC_lift S P step hStep xv sR qv)

private theorem cpaKindHandlePre_lift (S : Setup) (F : AuthKindFuels) (P : Primitives)
    (sR : (Ty.prod (embedTy cpaStTy) roBothAvlTy).denote) (t : AuthQuery S) :
    simulateQ (primElim0 P) (forgetPreOut id (liftCpa P) <$> (AuthCoreKArms.cpaKindHandlePreC S F).eval (.cons sR
        (.cons ((authCodec S).qenc t) .nil))) =
      simulateQ (primElim0 P) ((AuthCoreKArmsH.cpaKindHandlePreC S F).eval (.cons (liftCpa P sR) (.cons
          ((authCodec S).qenc t) .nil))) := by
  dsimp only [AuthCoreKArms.cpaKindHandlePreC, AuthCoreKArmsH.cpaKindHandlePreC]
  refine dispatchAuthQ_lift_eq
    (outR := .sum (.prod (authCodec S).R (.prod (embedTy cpaStTy) roBothAvlTy)) (.prod (.prod (PB authMaxAdLen) (.prod
        (PB authMaxMsgLen) (PB authMaxMsgLen))) (.prod (embedTy cpaPayloadTy) (.prod (embedTy cpaStTy) roBothAvlTy))))
    (outH := .sum (.prod (authCodec S).R (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA)) (.prod (.prod
        (PB authMaxAdLen) (.prod (PB authMaxMsgLen) (PB authMaxMsgLen))) (.prod (embedTy cpaPayloadTy) (.prod (.prod
            (embedTy cpaStTy) roBothAvlTy) shA))))
    (primElim0 P) (forgetPreOut id (liftCpa P)) sR (liftCpa P sR) t
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro xv qv
    refine cpaBaseArmC_inl_lift S P (fun fhst u => initPrin1KeyFixedKB F fhst u) ?_ xv sR qv
    intro fhst x p rsf h
    exact initPrin1KeyFixedKB_idealS F (Γ₁ := [authHybridStateFixedTy, _]) .zero .zero
      (.cons x (.cons fhst (.cons p .nil))) rsf (by with_reducible exact h)
  · intro xv qv
    refine cpaBaseArmC_inl_lift S P (fun fhst u => corruptFixedKB F fhst u) ?_ xv sR qv
    intro fhst x p rsf h
    exact corruptFixedKB_idealS F (Γ₁ := [authHybridStateFixedTy, _]) .zero .zero
      (.cons x (.cons fhst (.cons p .nil))) rsf (by with_reducible exact h)
  · intro xv qv
    refine cpaBaseArmC_inl_lift S P (fun fhst x => genSpkFixedKB F fhst x) ?_ xv sR qv
    intro fhst x p rsf h
    exact genSpkFixedKB_idealS F (Γ₁ := [authHybridStateFixedTy, _]) .zero .zero
      (.cons x (.cons fhst (.cons p .nil))) rsf (by with_reducible exact h)
  · intro xv qv
    refine cpaBaseArmC_inl_lift S P (fun fhst x => genOpkFixedKB F fhst x) ?_ xv sR qv
    intro fhst x p rsf h
    exact genOpkFixedKB_idealS F (Γ₁ := [authHybridStateFixedTy, _]) .zero .zero
      (.cons x (.cons fhst (.cons p .nil))) rsf (by with_reducible exact h)
  · intro xv qv
    exact cpaSendPreArm_lift S F P true xv sR qv
  · intro xv qv
    exact cpaSendPreArm_lift S F P false xv sR qv
  · intro xv qv
    exact wrapInl_lift S P _ _ xv sR qv (cpaRecvArm_lift S F P true xv sR qv)
  · intro xv qv
    exact wrapInl_lift S P _ _ xv sR qv (cpaRecvArm_lift S F P false xv sR qv)
  · intro xv qv
    rw [cpaRebuildE_H_eq]
    exact wrapInl_lift S P _ _ xv sR qv (shadowArmC_lift (primElim0 P) P cpaIdealS (liftCpa P) (fun _ => rfl) _ xv sR qv fun p hp => by
      obtain ⟨roOut, hro, rfl⟩ := mem_support_bind_ret _ _ _ p hp
      exact roFixedShadowArmC_idealS aiAuthPrim F.K_cap _ _ _ roOut hro)
  · intro xv qv
    rw [cpaRebuildE_H_eq]
    exact wrapInl_lift S P _ _ xv sR qv (shadowArmC_lift (primElim0 P) P cpaIdealS (liftCpa P) (fun _ => rfl) _ xv sR qv fun p hp => by
      obtain ⟨roOut, hro, rfl⟩ := mem_support_bind_ret _ _ _ p hp
      exact roRootFixedShadowArmC_idealS aiAuthPrim F.K_cap _ _ _ roOut hro)
  · intro xv qv
    have hRev :
        (Comp.ret (.inl (.pair aNoneAtomicE .v1)) :
          Comp pqAtomicOps pqAuthPrimIface [.unit, .prod (embedTy cpaStTy) roBothAvlTy, (authCodec S).Q]
            (.sum (.prod (authCodec S).R (.prod (embedTy cpaStTy) roBothAvlTy))
              (.prod (.prod (PB authMaxAdLen) (.prod (PB authMaxMsgLen) (PB authMaxMsgLen)))
                (.prod (embedTy cpaPayloadTy) (.prod (embedTy cpaStTy) roBothAvlTy))))).eval
          (.cons xv (.cons sR (.cons qv .nil))) =
        (Comp.bind (.ret (.pair aNoneAtomicE .v1)) (.ret (.inl .v0)) :
          Comp pqAtomicOps pqAuthPrimIface _ _).eval
          (.cons xv (.cons sR (.cons qv .nil))) := rfl
    rw [hRev]
    exact wrapInl_lift S P _ _ xv sR qv
      (shadowArmC_lift (primElim0 P) P cpaIdealS (liftCpa P) (fun _ => rfl) _ xv sR qv fun p hp => by
        change p ∈ support (pure _) at hp; rw [mem_support_pure_iff] at hp; subst hp; rfl)
  · intro xv qv
    refine cpaBaseArmC_inl_lift S P (fun fhst sk => registerFixedKB fhst sk) ?_ xv sR qv
    intro fhst x p rsf h
    exact registerFixedKB_idealS (Γ₁ := [authHybridStateFixedTy, _]) .zero .zero
      (.cons x (.cons fhst (.cons p .nil))) rsf (by with_reducible exact h)

private theorem cpaSendPostArm_lift (S : Setup) (F : AuthKindFuels) (P : Primitives) (opk : Bool)
    (xv : authSendQAtomicTy.denote) (sR : (Ty.prod (embedTy cpaStTy) roBothAvlTy).denote) (qv :
        ((authCodec S).Q).denote) :
    Prod.map id (liftCpa P) <$> simulateQ (primElim0 P)
        ((Comp.bind (AuthCoreKArms.liftAuthPrim1
            (letV (.fst (.var .zero)) fun s => letV (.snd (.var (.succ .zero))) fun x =>
             letV (.fst (v s)) fun idx => letV (.fst (.snd (v s))) fun ns => letV (.snd (.snd (v s))) fun fhst =>
             bindV (AuthCoreKArms.cpaSendSlotKB S F.K_on F.K_ro opk false idx ns fhst x) fun r =>
             caseSumV (v r) (fun d => .ret (.pair (.fst (v d)) (.pair (v idx) (.snd (v d)))))
               (fun _ => .ret (.pair aNone (.pair (v idx) (.pair (v ns) (v fhst))))))
            (.pair (.fst .v1) .v0))
          (.bind (syncRoBothC F.K_cap (fixedRoCacheE (.snd (.snd (.snd .v0)))) (fixedRootRoCacheE (.snd (.snd
              (.snd .v0)))) (.snd .v2))
            (.ret (.pair (.fst .v1) (.pair (.snd .v1) .v0)))) :
          Comp pqAtomicOps pqAuthPrimIface _ (.prod (authCodec S).R (.prod
              (embedTy cpaStTy) roBothAvlTy))).eval (.cons xv (.cons sR (.cons qv .nil)))) =
    simulateQ (primElim0 P)
      ((shadowBindC (t := embedTy (.prod authRespTy cpaStTy))
        (AuthCoreKArmsH.liftAuthPrim1
          (letV (.fst (.fst (.var .zero))) fun s => letV (.snd (.fst (.var (.succ .zero)))) fun x =>
           letV (.snd (.var (.succ (.succ .zero)))) fun sh =>
           letV (.fst (v s)) fun idx => letV (.fst (.snd (v s))) fun ns => letV (.snd (.snd (v s))) fun fhst =>
           bindV (AuthCoreKArmsH.cpaSendSlotKB S F.K_on F.K_ro opk false idx ns fhst x sh) fun rs =>
           letV (.fst (v rs)) fun r =>
           caseSumV (v r) (fun d => .ret (.pair (.pair (.fst (v d)) (.pair (v idx) (.snd (v d)))) (.snd (v rs))))
             (fun _ => .ret (.pair (.pair aNone (.pair (v idx) (.pair (v ns) (v fhst)))) (.snd (v rs)))))
          (.pair (.pair (.fst .v1) .v0) .v2))
        (.bind (syncRoBothC F.K_cap (fixedRoCacheE (.snd (.snd (.snd .v0)))) (fixedRootRoCacheE (.snd (.snd
            (.snd .v0)))) (.snd .v2))
          (.ret (.pair (.fst .v1) (.pair (.snd .v1) .v0)))) :
        Comp pqAtomicOps pqAuthPrimIface _ (.prod (authCodec S).R (.prod (.prod
            (embedTy cpaStTy) roBothAvlTy) shA))).eval (.cons xv (.cons (liftCpa P sR) (.cons qv .nil)))) :=
  shadowBindC_sync_lift S (primElim0 P) P (fun s : (embedTy cpaStTy).denote =>
      (projVal authHybridStateFixedTy s.2.2).1.2.2.2) _ _ _ xv sR qv (cpaSendPost_pre_elim S F P opk xv sR qv)

private theorem cpaKindHandlePost_lift (S : Setup) (F : AuthKindFuels) (P : Primitives)
    (sR : (Ty.prod (embedTy cpaStTy) roBothAvlTy).denote) (t : AuthQuery S) :
    simulateQ (primElim0 P) (Prod.map id (liftCpa P) <$> (AuthCoreKArms.cpaKindHandlePostC S F).eval (.cons sR (.cons
        ((authCodec S).qenc t) .nil))) =
      simulateQ (primElim0 P) ((AuthCoreKArmsH.cpaKindHandlePostC S F).eval (.cons (liftCpa P sR) (.cons
          ((authCodec S).qenc t) .nil))) := by
  dsimp only [AuthCoreKArms.cpaKindHandlePostC, AuthCoreKArmsH.cpaKindHandlePostC]
  refine dispatchAuthQ_lift_eq (outR := .prod (authCodec S).R (.prod (embedTy cpaStTy) roBothAvlTy))
    (outH := .prod (authCodec S).R (.prod (.prod (embedTy cpaStTy) roBothAvlTy) shA))
    (primElim0 P) (Prod.map id (liftCpa P)) sR (liftCpa P sR) t
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro xv qv
    refine cpaBaseArmC_lift S P (fun fhst u => initPrin1KeyFixedKB F fhst u) ?_ xv sR qv
    intro fhst x p rsf h
    exact initPrin1KeyFixedKB_idealS F (Γ₁ := [authHybridStateFixedTy, _]) .zero .zero
      (.cons x (.cons fhst (.cons p .nil))) rsf (by with_reducible exact h)
  · intro xv qv
    refine cpaBaseArmC_lift S P (fun fhst u => corruptFixedKB F fhst u) ?_ xv sR qv
    intro fhst x p rsf h
    exact corruptFixedKB_idealS F (Γ₁ := [authHybridStateFixedTy, _]) .zero .zero
      (.cons x (.cons fhst (.cons p .nil))) rsf (by with_reducible exact h)
  · intro xv qv
    refine cpaBaseArmC_lift S P (fun fhst x => genSpkFixedKB F fhst x) ?_ xv sR qv
    intro fhst x p rsf h
    exact genSpkFixedKB_idealS F (Γ₁ := [authHybridStateFixedTy, _]) .zero .zero
      (.cons x (.cons fhst (.cons p .nil))) rsf (by with_reducible exact h)
  · intro xv qv
    refine cpaBaseArmC_lift S P (fun fhst x => genOpkFixedKB F fhst x) ?_ xv sR qv
    intro fhst x p rsf h
    exact genOpkFixedKB_idealS F (Γ₁ := [authHybridStateFixedTy, _]) .zero .zero
      (.cons x (.cons fhst (.cons p .nil))) rsf (by with_reducible exact h)
  · intro xv qv
    exact cpaSendPostArm_lift S F P true xv sR qv
  · intro xv qv
    exact cpaSendPostArm_lift S F P false xv sR qv
  · intro xv qv
    exact cpaRecvArm_lift S F P true xv sR qv
  · intro xv qv
    exact cpaRecvArm_lift S F P false xv sR qv
  · intro xv qv
    rw [cpaRebuildE_H_eq]
    exact shadowArmC_lift (primElim0 P) P cpaIdealS (liftCpa P) (fun _ => rfl) _ xv sR qv fun p hp => by
      obtain ⟨roOut, hro, rfl⟩ := mem_support_bind_ret _ _ _ p hp
      exact roFixedShadowArmC_idealS aiAuthPrim F.K_cap _ _ _ roOut hro
  · intro xv qv
    rw [cpaRebuildE_H_eq]
    exact shadowArmC_lift (primElim0 P) P cpaIdealS (liftCpa P) (fun _ => rfl) _ xv sR qv fun p hp => by
      obtain ⟨roOut, hro, rfl⟩ := mem_support_bind_ret _ _ _ p hp
      exact roRootFixedShadowArmC_idealS aiAuthPrim F.K_cap _ _ _ roOut hro
  · intro xv qv
    exact shadowArmC_lift (primElim0 P) P cpaIdealS (liftCpa P) (fun _ => rfl) _ xv sR qv fun p hp => by
      change p ∈ support (pure _) at hp; rw [mem_support_pure_iff] at hp; subst hp; rfl
  · intro xv qv
    refine cpaBaseArmC_lift S P (fun fhst sk => registerFixedKB fhst sk) ?_ xv sR qv
    intro fhst x p rsf h
    exact registerFixedKB_idealS (Γ₁ := [authHybridStateFixedTy, _]) .zero .zero
      (.cons x (.cons fhst (.cons p .nil))) rsf (by with_reducible exact h)

private theorem cpaKindResume_lift (S : Setup) (P : Primitives)
    (plA : (embedTy cpaPayloadTy).denote) (sR : (Ty.prod (embedTy cpaStTy) roBothAvlTy).denote) (ctA : (Ty.opt
        (PB authMaxWireLen)).denote) :
    simulateQ (primElim0 P) (Prod.map id (liftCpa P) <$> (AuthCoreKArms.cpaKindResumeC S).eval (.cons sR (.cons plA
        (.cons ctA .nil)))) =
      simulateQ (primElim0 P) ((AuthCoreKArmsH.cpaKindResumeC S).eval (.cons (liftCpa P sR) (.cons plA
          (.cons ctA .nil)))) := by
  have hRenN : (compRename AuthCoreKArms.dropShadow1 (mapComp tlAuthPrim cpaResumeC)).eval (.cons sR.1 (.cons sR
      (.cons plA (.cons ctA .nil)))) =
      embedVal (.prod authRespTy cpaStTy) <$> cpaResumeC.eval (.cons (projVal cpaStTy sR.1) (.cons
          (projVal cpaPayloadTy plA) (.cons (projVal (.opt (B authMaxWireLen)) ctA) .nil))) := by
    refine (compRename_eval (mapComp tlAuthPrim cpaResumeC) AuthCoreKArms.dropShadow1
      (embedEnv (.cons (projVal cpaStTy sR.1) (.cons (projVal cpaPayloadTy plA) (.cons (projVal (.opt
          (B authMaxWireLen)) ctA) .nil))))
      (.cons sR.1 (.cons sR (.cons plA (.cons ctA .nil)))) ?_).trans
      (mapComp_eval tlAuthPrim cpaResumeC (comp_queries_zero_of_zero (fun _ => rfl) _) _)
    intro _ vr; cases vr with
    | zero => exact (embedVal_projVal cpaStTy sR.1).symm
    | succ vr => cases vr with
      | zero => exact (embedVal_projVal cpaPayloadTy plA).symm
      | succ vr => cases vr with
        | zero => exact (embedVal_projVal (.opt (B authMaxWireLen)) ctA).symm
        | succ vr => nomatch vr
  have hRenH : (compRename skipShadowRen (mapComp tlAuthPrim cpaResumeHC)).eval (.cons ((liftCpa P sR).1.1,
      (liftCpa P sR).2) (.cons (liftCpa P sR) (.cons plA (.cons ctA .nil)))) =
      embedVal (.prod authRespTy (.prod cpaStTy idealShadowTy)) <$> cpaResumeHC.eval (.cons (projVal cpaStTy sR.1,
          shOf P (cpaIdealS sR)) (.cons (projVal cpaPayloadTy plA) (.cons (projVal (.opt
              (B authMaxWireLen)) ctA) .nil))) := by
    refine (compRename_eval (mapComp tlAuthPrim cpaResumeHC) skipShadowRen
      (embedEnv (.cons (projVal cpaStTy sR.1, shOf P (cpaIdealS sR)) (.cons (projVal cpaPayloadTy plA) (.cons (projVal
          (.opt (B authMaxWireLen)) ctA) .nil))))
      (.cons ((liftCpa P sR).1.1, (liftCpa P sR).2) (.cons (liftCpa P sR) (.cons plA (.cons ctA .nil)))) ?_).trans
      (mapComp_eval tlAuthPrim cpaResumeHC (comp_queries_zero_of_zero (fun _ => rfl) _) _)
    intro _ vr; cases vr with
    | zero => exact Prod.ext (embedVal_projVal cpaStTy sR.1).symm rfl
    | succ vr => cases vr with
      | zero => exact (embedVal_projVal cpaPayloadTy plA).symm
      | succ vr => cases vr with
        | zero => exact (embedVal_projVal (.opt (B authMaxWireLen)) ctA).symm
        | succ vr => nomatch vr
  have hEvalN : (AuthCoreKArms.cpaKindResumeC S).eval (.cons sR (.cons plA (.cons ctA .nil))) =
      (fun r : (Ty.prod authRespTy cpaStTy).denote => ((embedVal authRespTy r.1, (embedVal cpaStTy r.2, sR.2)) :
          (Ty.prod (authCodec S).R (.prod (embedTy cpaStTy) roBothAvlTy)).denote)) <$>
        cpaResumeC.eval (.cons (projVal cpaStTy sR.1) (.cons (projVal cpaPayloadTy plA) (.cons (projVal (.opt
            (B authMaxWireLen)) ctA) .nil))) := by
    rw [AuthCoreKArms.cpaKindResumeC, comp_bind_ret_eval, comp_bind_eval, comp_ret_atomic_eval, pure_bind,
      show (Expr.fst .v0 : Expr pqAtomicOps _ _).eval (.cons sR (.cons plA
          (.cons ctA .nil))) = sR.1 from rfl, hRenN, Functor.map_map]
    exact congrArg (· <$> _) (funext fun ⟨_, _⟩ => rfl)
  have hEvalH : (AuthCoreKArmsH.cpaKindResumeC S).eval (.cons (liftCpa P sR) (.cons plA (.cons ctA .nil))) =
      (fun r : (Ty.prod authRespTy (.prod cpaStTy idealShadowTy)).denote => ((embedVal authRespTy r.1,
          ((embedVal cpaStTy r.2.1, sR.2), embedVal idealShadowTy r.2.2)) : (Ty.prod (authCodec S).R (.prod (.prod
              (embedTy cpaStTy) roBothAvlTy) shA)).denote)) <$>
        cpaResumeHC.eval (.cons (projVal cpaStTy sR.1, shOf P (cpaIdealS sR)) (.cons (projVal cpaPayloadTy plA) (.cons
            (projVal (.opt (B authMaxWireLen)) ctA) .nil))) := by
    rw [AuthCoreKArmsH.cpaKindResumeC, comp_bind_ret_eval, comp_bind_eval, comp_ret_atomic_eval, pure_bind,
      show (Expr.pair (.fst (.fst .v0)) (.snd .v0) : Expr pqAtomicOps _ _).eval (.cons (liftCpa P sR) (.cons plA
          (.cons ctA .nil))) = ((liftCpa P sR).1.1, (liftCpa P sR).2) from rfl, hRenH, Functor.map_map]
    exact congrArg (· <$> _) (funext fun ⟨_, _, _⟩ => rfl)
  rw [hEvalN, hEvalH, Functor.map_map, simulateQ_map, simulateQ_map,
    cpaResume_elim P (projVal cpaStTy sR.1) (shOf P
        (cpaIdealS sR)) _ _ (by rw [cpaIdealS_eq_projVal]; rfl), Functor.map_map]
  refine congrArg (fun f : (Ty.prod authRespTy cpaStTy).denote → _ => f <$> _) (funext fun ⟨_, _, _,
      fhst⟩ => Prod.ext rfl (Prod.ext rfl ?_))
  change embedVal idealShadowTy (shOf P (projVal authHybridStateFixedTy
      (embedVal authHybridStateFixedTy fhst)).1.2.2.2) = embedVal idealShadowTy (shOf P fhst.1.2.2.2)
  rw [projVal_embedVal]

/-- Unhoisted stage-1 outcome (`Mid`) type of `AuthCoreKArms.aeadCpa1KeyKindProg S b`. -/
abbrev AuthCpaMid (S : Setup) : Type :=
  Mid (authSpec S) (Ty.bool : Ty pqAtomicSig).denote (embedTy cpaPayloadTy).denote
    (Ty.prod (embedTy cpaStTy) roBothAvlTy).denote
    (Ty.prod (PB authMaxAdLen) (.prod (PB authMaxMsgLen) (PB authMaxMsgLen)) :
      Ty pqAtomicSig).denote

/-- Two-stage `TwoStageForgetSimUnder (primElim0 P)` witness from
`AuthCoreKArms.aeadCpa1KeyKindProg S b` to `AuthCoreKArmsH.aeadCpa1KeyKindProgH S b` via
`forgetπ := id` and `forgetσ := liftCpa P`. -/
theorem aeadCpa1KeyKindProgH_forgetSim (S : Setup) (b : QueryBudget) (P : Primitives)
    (x : Unit) :
    TwoStageForgetSimUnder (primElim0 P)
      (AuthCoreKArms.aeadCpa1KeyKindProg S b)
      (AuthCoreKArmsH.aeadCpa1KeyKindProgH S b)
      id (liftCpa P) (m := 0) (fun _ _ => False) (fun _ => 0) x
      (fun _ _ => True) (fun _ _ _ => True) where
  hInit := ⟨congrArg (simulateQ (primElim0 P)) (cpaInit_lift S b P x), fun _ _ => trivial⟩
  hPre _ sR t _ _ _ :=
    ⟨cpaKindHandlePre_lift S (AuthKindFuels.ofBudget S b) P sR t, fun _ _ _ => trivial, fun _ _ _ _ => trivial⟩
  hChDone _ sR bOut _ _ := by
    dsimp only [AuthCoreKArms.aeadCpa1KeyKindProg, AuthCoreKArmsH.aeadCpa1KeyKindProgH]
    rw [shadowFstC_eval]
    rfl
  hResume _ plA sR ctA _ _ := ⟨cpaKindResume_lift S P plA sR ctA, fun _ _ => trivial⟩
  hPost _ sR t _ _ _ := ⟨cpaKindHandlePost_lift S (AuthKindFuels.ofBudget S b) P sR t, fun _ _ => trivial⟩
  hFinish _ sR bOut ctA _ _ := by
    dsimp only [AuthCoreKArms.aeadCpa1KeyKindProg, AuthCoreKArmsH.aeadCpa1KeyKindProgH]
    rw [shadowFstC_eval]
    rfl

/-- Stage-1 `primElim0 P` equality for `aeadCpa1KeyKindProgH` up to `forgetMid id (liftCpa P)`. -/
theorem aeadCpa1KeyKindProgH_eval1_elim (S : Setup) (b : QueryBudget) (P : Primitives)
    (Adv : Unit → OracleComp (unifSpec + authSpec S) Bool)
    (x : Unit) (fuel : Nat) (dflt : Bool) :
    simulateQ (primElim0 P) ((AuthCoreKArmsH.aeadCpa1KeyKindProgH S b).eval1 Adv x fuel dflt) =
      Prod.map id (forgetMid (G := authSpec S) id (liftCpa P)) <$>
        simulateQ (primElim0 P) ((AuthCoreKArms.aeadCpa1KeyKindProg S b).eval1 Adv x fuel dflt) := by
  have h := ((aeadCpa1KeyKindProgH_forgetSim S b P x).eval1_eq Adv
    (fun _ j => j.elim0) fuel dflt).1
  exact h.symm.trans (simulateQ_map (primElim0 P) _ _)

/-- Stage-2 `primElim0 P` equality for `aeadCpa1KeyKindProgH` from any stage-1 outcome `m`. -/
theorem aeadCpa1KeyKindProgH_eval2_elim (S : Setup) (b : QueryBudget) (P : Primitives)
    (m : AuthCpaMid S)
    (y : (Ty.opt (PB authMaxWireLen) : Ty pqAtomicSig).denote) (fuel : Nat) (dflt : Bool) :
    simulateQ (primElim0 P)
        ((AuthCoreKArmsH.aeadCpa1KeyKindProgH S b).eval2
          (forgetMid (G := authSpec S) id (liftCpa P) m) y fuel dflt) =
      simulateQ (primElim0 P) ((AuthCoreKArms.aeadCpa1KeyKindProg S b).eval2 m y fuel dflt) := by
  have hm : MidSimInv (G := authSpec S) (m := 0) (fun _ _ => False) (fun _ => 0)
      (fun _ _ => True) (fun _ _ _ => True) m := by
    cases m with
    | done _ _ => exact ⟨fun j => j.elim0, fun j => j.elim0, trivial⟩
    | paused _ _ _ _ _ =>
      exact ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, trivial,
        fun _ j => j.elim0⟩
  exact ((aeadCpa1KeyKindProgH_forgetSim S b P ()).eval2_eq m hm y fuel dflt).symm

/-- Full two-stage experiment equality for any challenger `impl` absorbing `primElim0 P`. -/
theorem aeadCpa1KeyKindProgH_simulateQ_eval_bind_eq (S : Setup) (b : QueryBudget) (P : Primitives)
    {ι'' : Type} {T'' : OracleSpec ι''} {β : Type}
    (impl : QueryImpl PrimBaseSpec (OracleComp T''))
    (hAbs : ∀ q, simulateQ impl (primElim0 P q) = impl q)
    (Adv : Unit → OracleComp (unifSpec + authSpec S) Bool)
    (x : Unit) (fuel1 fuel2 : Nat) (dflt : Bool)
    (chall :
      (Ty.prod (PB authMaxAdLen) (.prod (PB authMaxMsgLen) (PB authMaxMsgLen)) :
        Ty pqAtomicSig).denote →
      ((Ty.opt (PB authMaxWireLen) : Ty pqAtomicSig).denote → OracleComp T'' Bool) →
      OracleComp T'' β) :
    (simulateQ impl ((AuthCoreKArmsH.aeadCpa1KeyKindProgH S b).eval1 Adv x fuel1 dflt) >>= fun cm =>
      chall cm.1 (fun y =>
        simulateQ impl ((AuthCoreKArmsH.aeadCpa1KeyKindProgH S b).eval2 cm.2 y fuel2 dflt))) =
    (simulateQ impl ((AuthCoreKArms.aeadCpa1KeyKindProg S b).eval1 Adv x fuel1 dflt) >>= fun cm =>
      chall cm.1 (fun y =>
        simulateQ impl ((AuthCoreKArms.aeadCpa1KeyKindProg S b).eval2 cm.2 y fuel2 dflt))) :=
  ((aeadCpa1KeyKindProgH_forgetSim S b P x).simulateQ_eval_bind_eq impl hAbs Adv
    (fun _ j => j.elim0) fuel1 fuel2 dflt chall).symm

end CpaProgram

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCkCpaKHRefine
