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
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfSendShadowRefine -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimPrfBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthPrfMkHmArmsElim
meta import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthPrfMkHmArmsElim
public meta import Lean -- shake: keep

/-!
# Program-Level Elimination Refinement for Hoisted One-Key `Auth` `PrfMsgKeys` (E8 lane A1)

Establishes `ForgetSimUnderPhi` and program-level `primElimL` / challenger-experiment equalities
between `AuthCoreKArmsH.prfMsgKeys1KeyKindProgH` and `AuthCoreKArms.prfMsgKeys1KeyKindProg`, along
with shared `AuthShadowWrapH` evaluation combinators and non-session `idealSessions` preservation
lemmas reused by `AuthPrfHmKHRefine`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthPrfMkKHRefine

open OracleSpec OracleComp
open _root_.ReductionDsl (Sig Ops Ty Var Env Expr Comp Iface pqAtomicSig pqAtomicOps PB)
open Computational.Proofs.ReductionDsl.StepSim (isGamePred mem_support_simulateQ bind_congr_support)
open Computational.Proofs.ReductionDsl.StepSimUnder (simulateQ_simulateQ_of_absorb)
open Computational.Proofs.ReductionDsl.StepSimUnderPhi (ForgetSimUnderPhi)
open Computational.Proofs.SignalPqxdh.AtomicLift
  (AtomicIface embedTy embedVal projVal embedVal_projVal projVal_embedVal embedEnv
   exprRename_eval mapExpr mapExpr_eval mapComp mapComp_eval
   compRename compRename_eval comp_queries_zero_of_zero aiPrfMk tlPrfMk authQenc_eq)
open _root_.SignalPqxdh
  (Primitives PrimQuery Setup QueryBudget AuthQuery authSpec prfMsgKeysSpec PrimBaseSpec
   primBaseImpl PrfMsgKeysAdv prfMsgKeysExp PrfMsgKeys authMaxMsgLen authMaxWireLen)
open _root_.SignalPqxdh.Costed (authCodec pqPrfMkIface)
open _root_.SignalPqxdh.LegacyCosted
  (pqSig pqxdhOps pqPrimIface B ChallengerOracle msgKeyPrfOracle)
open _root_.SignalPqxdh.Security.FgGapDh (embedPrim)
open _root_.SignalPqxdh.Security.ReductionDsl (HoldsOnLeaves)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf
  (Ext PT v letV bindV caseOptV caseSumV letV_eval bindV_eval caseOptV_eval eval_letC
   eCaseOpt eMap natEq aNone queryDeriveMk liftPrimComp eval_liftPrimComp
   idealAuthSessionTy idealShadowTy authStateTy preKeyBundleTy authHybridStateTy
   authHybridStateFixedTy authSlotStateTy recvFinishTagTy recvFinishResTy preparedAuthRecvTy
   preKeyMsgTy drKeyTy authMkSaltCacheTy msgKeysTy sendQTy recvQTy authRespTy RSF
   prfMkCoreTy prfMkStTy prfMkChalContTy prfMkStepPreTy
   ahsBase ahsInitKemRecs ahsRecvKemRecs ahsIdealSessions ahsUpd ahsMk
   ahsfHybrid ahsfRecvCount ahsfMkSaltCache ahsfSlots ahsfUpd ahsfUpdSlots ahsfMk ahsfMkSlots
   fhstSetBase stUpd stMk
   asSecb asHasWonAuth asPrincipals asSpkBundles asOpkEntries asSessions
   asUsedSendSessions asUsedRecvOPK asUsedRecvNoOPK asUsedKyberTriples
   asSentOPKEvents asSentNoOPKEvents asRecvdOPKEvents asRecvdNoOPKEvents
   asRoCache asRootRoCache asAdvKeys
   mkcSecb mkcIdx mkcSentChal mkcFhst mkcMk
   parHstDec parFinishTag
   initPrin1KeyFixedB corruptFixedB genSpkFixedB genOpkFixedB registerFixedB
   prfMsgKeysInitDslK recvFinishTagRunC prepareAuthHybridRecvC
   finishAuthSendMkC finishAuthRecvMkC finishRecvUnmatchedMkPreC
   prfMkStepPostC prfMkStepPostHC emptyAuthHybridStFixedE emptyAuthHybridStE emptyAuthStE)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfShadowRefine (ShElimInv p8e)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfSendShadowRefine
  (shOf withShM prfMkStepPost_elim_send prfMkStepPost_elim_recv)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim
  (primVal primElim0 primElimL absorb_primBaseImpl_liftTarget_add)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH
  (swapShadowRen skipShadowRen shPreRen shPostRen
   shadowArmC shadowFstC shadowInitC shadowBindC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK
  (AuthKindFuels roBothAvlTy roListAtomicTy roRootListAtomicTy
   authFixedAtomicTy authFixedShadowStTy emptyRoBothAvlE liftExpr2
   fixedRoCacheE fixedRootRoCacheE fixedHasWonE fixedSetRoCacheE fixedSetRootRoCacheE
   aNoneAtomicE aDrKeyAtomicE aRootKdfAtomicE roShadowStepC roRootShadowStepC
   roFixedShadowArmC roRootFixedShadowArmC syncRoBothC
   initPrin1KeyFixedKB corruptFixedKB genSpkFixedKB genOpkFixedKB registerFixedKB
   authSendQAtomicTy authRecvQAtomicTy dispatchAuthQ)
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
   resolveSigPkC_ce checkBundleSpkHonIdealC_ce hkdfRoC_ce rootRoC_ce sampAtCkC_ce
   finishAuthHybridSendC_ce koskSenderOkC_ce matchSentOPKC_ce matchSentNoOPKC_ce
   matchIdealAuthHandshakeC_ce recvFinishTagRunC_ce prepareAuthHybridRecvC_ce
   withShMkPre authMkSendPre_elim authMkRecvPre_elim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (shA)

/-! ## Generic `AuthShadowWrapH` evaluation and handle-arm simulation combinators -/

section ShadowWrapEval

theorem shadowInitC_eval {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {u σR sh : Ty S₀} {Γ : List (Ty S₀)}
    (c : Comp O I Γ (.prod u σR)) (sh0 : Expr O (.prod u σR :: Γ) sh) (ρ : Env Γ) :
    (shadowInitC c sh0).eval ρ =
      (fun p => (p.1, (p.2, sh0.eval (.cons p ρ)))) <$> c.eval ρ := by
  simp only [shadowInitC, Comp.eval, Expr.eval, Env.get, map_eq_bind_pure_comp, Function.comp_def]

theorem shadowFstC_eval {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {σR sh r : Ty S₀} {Γ : List (Ty S₀)}
    (c : Comp O I (σR :: Γ) r) (sR : σR.denote) (shv : sh.denote) (ρ : Env Γ) :
    (shadowFstC c).eval (.cons (sR, shv) ρ) = c.eval (.cons sR ρ) := by
  simp only [shadowFstC, Comp.eval, Expr.eval, Env.get, pure_bind]
  exact compRename_eval c (skipShadowRen (σH := .prod σR sh)) (.cons sR ρ)
    (.cons sR (.cons (sR, shv) ρ)) fun | .zero => rfl | .succ _ => rfl

theorem shadowArmC_eval {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {a σR sh r : Ty S₀} {Γ : List (Ty S₀)}
    (arm : Comp O I (a :: σR :: Γ) (.prod r σR))
    (xv : a.denote) (sR : σR.denote) (shv : sh.denote) (ρ : Env Γ) :
    (shadowArmC arm).eval (.cons xv (.cons (sR, shv) ρ)) =
      (fun p => (p.1, (p.2, shv))) <$> arm.eval (.cons xv (.cons sR ρ)) := by
  simp only [shadowArmC, Comp.eval, Expr.eval, Env.get, pure_bind, map_eq_bind_pure_comp,
    Function.comp_def]
  rw [compRename_eval arm (swapShadowRen (σH := .prod σR sh)) (.cons xv (.cons sR ρ))
    (.cons sR (.cons xv (.cons (sR, shv) ρ)))
    fun | .zero => rfl | .succ .zero => rfl | .succ (.succ _) => rfl]

theorem shadowBindC_eval {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {a σR sh t r : Ty S₀} {Γ : List (Ty S₀)}
    (pre : Comp O I (a :: σR :: sh :: Γ) (.prod t sh))
    (post : Comp O I (t :: a :: σR :: Γ) (.prod r σR))
    (xv : a.denote) (sR : σR.denote) (shv : sh.denote) (ρ : Env Γ) :
    (shadowBindC pre post).eval (.cons xv (.cons (sR, shv) ρ)) =
      pre.eval (.cons xv (.cons sR (.cons shv ρ))) >>= fun p =>
        (fun q => (q.1, (q.2, p.2))) <$> post.eval (.cons p.1 (.cons xv (.cons sR ρ))) := by
  simp only [shadowBindC, Comp.eval, Expr.eval, Env.get, pure_bind]
  rw [compRename_eval pre (shPreRen (σH := .prod σR sh)) (.cons xv (.cons sR (.cons shv ρ)))
    (.cons shv (.cons sR (.cons xv (.cons (sR, shv) ρ))))
    fun | .zero => rfl | .succ .zero => rfl | .succ (.succ .zero) => rfl
        | .succ (.succ (.succ _)) => rfl]
  refine bind_congr fun p => ?_
  simp only [map_eq_bind_pure_comp, Function.comp_def]
  rw [compRename_eval post (shPostRen (p := .prod t sh) (σH := .prod σR sh))
    (.cons p.1 (.cons xv (.cons sR ρ)))
    (.cons p.1 (.cons p (.cons shv (.cons sR (.cons xv (.cons (sR, shv) ρ))))))
    fun | .zero => rfl | .succ .zero => rfl | .succ (.succ .zero) => rfl
        | .succ (.succ (.succ _)) => rfl]

/-- Combined equality + `ShElimInv` preservation for a `shadowArmC`-wrapped non-session arm. -/
theorem shadowArmC_sim {ι : Type} {T : OracleSpec.{0, 0} ι} {I : Iface pqAtomicSig T}
    (φ : QueryImpl T (OracleComp T)) (P : Primitives)
    {a σR R Q : Ty pqAtomicSig}
    (idealS : σR.denote → List idealAuthSessionTy.denote)
    (arm : Comp pqAtomicOps I [a, σR, Q] (.prod R σR))
    (xv : a.denote) (sR : σR.denote) (shv : shA.denote) (qv : Q.denote)
    (hInv : ShElimInv P (projVal idealShadowTy shv) (idealS sR))
    (hPres : ∀ p ∈ support (arm.eval (.cons xv (.cons sR (.cons qv .nil)))),
      idealS p.2 = idealS sR) :
    Prod.map id Prod.fst <$>
        simulateQ φ ((shadowArmC arm).eval (.cons xv (.cons (sR, shv) (.cons qv .nil)))) =
      simulateQ φ (arm.eval (.cons xv (.cons sR (.cons qv .nil)))) ∧
    ∀ rs' ∈ support
        (simulateQ φ ((shadowArmC arm).eval (.cons xv (.cons (sR, shv) (.cons qv .nil))))),
      ShElimInv P (projVal idealShadowTy rs'.2.2) (idealS rs'.2.1) := by
  refine ⟨?_, ?_⟩
  · rw [shadowArmC_eval, simulateQ_map, Functor.map_map]
    exact id_map _
  · intro rs' hrs'
    have hrs := mem_support_simulateQ φ _ hrs'
    rw [shadowArmC_eval, support_map, Set.mem_image] at hrs
    obtain ⟨p, hp, rfl⟩ := hrs
    dsimp only
    rw [hPres p hp]
    exact hInv

/-- Combined equality + `ShElimInv` preservation for a `shadowBindC`-wrapped online arm. -/
theorem shadowBindC_sim {ι : Type} {T : OracleSpec.{0, 0} ι} {I : Iface pqAtomicSig T}
    (φ : QueryImpl T (OracleComp T)) (P : Primitives)
    {a σR t R Q : Ty pqAtomicSig}
    (idealS : σR.denote → List idealAuthSessionTy.denote)
    (tIdealS : t.denote → List idealAuthSessionTy.denote)
    (pre : Comp pqAtomicOps I [a, σR, shA, Q] (.prod t shA))
    (preN : Comp pqAtomicOps I [a, σR, Q] t)
    (post : Comp pqAtomicOps I [t, a, σR, Q] (.prod R σR))
    (xv : a.denote) (sR : σR.denote) (shv : shA.denote) (qv : Q.denote)
    (hPre : simulateQ φ (pre.eval (.cons xv (.cons sR (.cons shv (.cons qv .nil))))) =
      (fun tv => (tv, embedVal idealShadowTy (shOf P (tIdealS tv)))) <$>
        simulateQ φ (preN.eval (.cons xv (.cons sR (.cons qv .nil)))))
    (hPost : ∀ (tv : t.denote) (q : (Ty.prod R σR).denote),
      q ∈ support (simulateQ φ (post.eval (.cons tv (.cons xv (.cons sR (.cons qv .nil)))))) →
        idealS q.2 = tIdealS tv) :
    Prod.map id Prod.fst <$>
        simulateQ φ ((shadowBindC pre post).eval (.cons xv (.cons (sR, shv) (.cons qv .nil)))) =
      simulateQ φ ((Comp.bind preN post).eval (.cons xv (.cons sR (.cons qv .nil)))) ∧
    ∀ rs' ∈ support
        (simulateQ φ ((shadowBindC pre post).eval (.cons xv (.cons (sR, shv) (.cons qv .nil))))),
      ShElimInv P (projVal idealShadowTy rs'.2.2) (idealS rs'.2.1) := by
  have hEval :
      simulateQ φ ((shadowBindC pre post).eval (.cons xv (.cons (sR, shv) (.cons qv .nil)))) =
        simulateQ φ (preN.eval (.cons xv (.cons sR (.cons qv .nil)))) >>= fun tv =>
          (fun q => (q.1, (q.2, embedVal idealShadowTy (shOf P (tIdealS tv))))) <$>
            simulateQ φ (post.eval (.cons tv (.cons xv (.cons sR (.cons qv .nil))))) := by
    rw [shadowBindC_eval, simulateQ_bind, hPre, bind_map_left]
    exact bind_congr fun tv => simulateQ_map _ _ _
  refine ⟨?_, ?_⟩
  · rw [hEval, map_bind, Comp.eval, simulateQ_bind]
    refine bind_congr fun tv => ?_
    rw [Functor.map_map]
    exact id_map _
  · intro rs' hrs'
    rw [hEval, mem_support_bind_iff] at hrs'
    obtain ⟨tv, _, hq⟩ := hrs'
    rw [support_map, Set.mem_image] at hq
    obtain ⟨q, hqSupp, rfl⟩ := hq
    dsimp only [ShElimInv]
    rw [projVal_embedVal, hPost tv q hqSupp]
    rfl

theorem shadowBindC_sync_sim {ι : Type} {T : OracleSpec.{0, 0} ι} {I : Iface pqAtomicSig T}
    (S : Setup) (φ : QueryImpl T (OracleComp T)) (P : Primitives)
    {arg stTy : Ty pqSig}
    (stIdealS : (embedTy stTy).denote → List idealAuthSessionTy.denote)
    (pre : Comp pqAtomicOps I
      [embedTy arg, .prod (embedTy stTy) roBothAvlTy, shA, (authCodec S).Q]
      (.prod (embedTy (.prod authRespTy stTy)) shA))
    (preN : Comp pqAtomicOps I
      [embedTy arg, .prod (embedTy stTy) roBothAvlTy, (authCodec S).Q]
      (embedTy (.prod authRespTy stTy)))
    (sync : Comp pqAtomicOps I
      [embedTy (.prod authRespTy stTy), embedTy arg,
       .prod (embedTy stTy) roBothAvlTy, (authCodec S).Q]
      roBothAvlTy)
    (xv : (embedTy arg).denote)
    (sR : (Ty.prod (embedTy stTy) roBothAvlTy).denote)
    (shv : shA.denote) (qv : ((authCodec S).Q).denote)
    (hPre : simulateQ φ (pre.eval (.cons xv (.cons sR (.cons shv (.cons qv .nil))))) =
      (fun tv => (tv, embedVal idealShadowTy (shOf P (stIdealS tv.2)))) <$>
        simulateQ φ (preN.eval (.cons xv (.cons sR (.cons qv .nil))))) :
    Prod.map id Prod.fst <$>
        simulateQ φ ((shadowBindC pre
          (.bind sync (.ret (.pair (.fst .v1) (.pair (.snd .v1) .v0)))) :
          Comp pqAtomicOps I
            [embedTy arg, .prod (.prod (embedTy stTy) roBothAvlTy) shA, (authCodec S).Q]
            (.prod (authCodec S).R (.prod (.prod (embedTy stTy) roBothAvlTy) shA))).eval
          (.cons xv (.cons (sR, shv) (.cons qv .nil)))) =
      simulateQ φ ((Comp.bind preN
        (.bind sync (.ret (.pair (.fst .v1) (.pair (.snd .v1) .v0)))) :
        Comp pqAtomicOps I
          [embedTy arg, .prod (embedTy stTy) roBothAvlTy, (authCodec S).Q]
          (.prod (authCodec S).R (.prod (embedTy stTy) roBothAvlTy))).eval
        (.cons xv (.cons sR (.cons qv .nil)))) ∧
    ∀ rs' ∈ support
        (simulateQ φ ((shadowBindC pre
          (.bind sync (.ret (.pair (.fst .v1) (.pair (.snd .v1) .v0)))) :
          Comp pqAtomicOps I
            [embedTy arg, .prod (.prod (embedTy stTy) roBothAvlTy) shA, (authCodec S).Q]
            (.prod (authCodec S).R (.prod (.prod (embedTy stTy) roBothAvlTy) shA))).eval
          (.cons xv (.cons (sR, shv) (.cons qv .nil))))),
      ShElimInv P (projVal idealShadowTy rs'.2.2) (stIdealS rs'.2.1.1) := by
  refine shadowBindC_sim φ P
    (fun s : (Ty.prod (embedTy stTy) roBothAvlTy).denote => stIdealS s.1)
    (fun tv : (embedTy (.prod authRespTy stTy)).denote => stIdealS tv.2)
    pre preN _ xv sR shv qv hPre ?_
  intro tv q hq
  have h0 := mem_support_simulateQ φ _ hq
  change q ∈ support (sync.eval _ >>= fun u => pure _) at h0
  rw [mem_support_bind_iff] at h0
  obtain ⟨_, _, h1⟩ := h0
  rw [mem_support_pure_iff] at h1
  subst h1
  rfl

theorem shadowBindC_sync_sendQ {ι : Type} {T : OracleSpec.{0, 0} ι} {I : Iface pqAtomicSig T}
    (S : Setup) (φ : QueryImpl T (OracleComp T)) (P : Primitives)
    {stTy : Ty pqSig}
    (stIdealS : (embedTy stTy).denote → List idealAuthSessionTy.denote)
    (pre : Comp pqAtomicOps I
      [embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sendQTy,
       .prod (embedTy stTy) roBothAvlTy, shA, (authCodec S).Q]
      (.prod (embedTy (.prod authRespTy stTy)) shA))
    (preN : Comp pqAtomicOps I
      [embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sendQTy,
       .prod (embedTy stTy) roBothAvlTy, (authCodec S).Q]
      (embedTy (.prod authRespTy stTy)))
    (sync : Comp pqAtomicOps I
      [embedTy (.prod authRespTy stTy),
       embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sendQTy,
       .prod (embedTy stTy) roBothAvlTy, (authCodec S).Q]
      roBothAvlTy)
    (xv : (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sendQTy).denote)
    (sR : (Ty.prod (embedTy stTy) roBothAvlTy).denote)
    (shv : shA.denote) (qv : ((authCodec S).Q).denote)
    (hPre : simulateQ φ (pre.eval (.cons xv (.cons sR (.cons shv (.cons qv .nil))))) =
      (fun tv => (tv, embedVal idealShadowTy (shOf P (stIdealS tv.2)))) <$>
        simulateQ φ (preN.eval (.cons xv (.cons sR (.cons qv .nil))))) :
    Prod.map id Prod.fst <$>
        simulateQ φ (Comp.eval (Γ := [authSendQAtomicTy, .prod (.prod (embedTy stTy) roBothAvlTy) shA, (authCodec S).Q])
          (shadowBindC pre (.bind sync (.ret (.pair (.fst .v1) (.pair (.snd .v1) .v0)))) : Comp pqAtomicOps I
            [embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sendQTy,
             .prod (.prod (embedTy stTy) roBothAvlTy) shA, (authCodec S).Q]
            (.prod (authCodec S).R (.prod (.prod (embedTy stTy) roBothAvlTy) shA)))
          (Env.cons (t := authSendQAtomicTy) xv (.cons (sR, shv) (.cons qv .nil)))) =
      simulateQ φ (Comp.eval (Γ := [authSendQAtomicTy, .prod (embedTy stTy) roBothAvlTy, (authCodec S).Q])
        (Comp.bind preN (.bind sync (.ret (.pair (.fst .v1) (.pair (.snd .v1) .v0)))) : Comp pqAtomicOps I
          [embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sendQTy,
           .prod (embedTy stTy) roBothAvlTy, (authCodec S).Q]
          (.prod (authCodec S).R (.prod (embedTy stTy) roBothAvlTy)))
        (Env.cons (t := authSendQAtomicTy) xv (.cons sR (.cons qv .nil)))) ∧
    ∀ rs' ∈ support
        (simulateQ φ (Comp.eval (Γ := [authSendQAtomicTy, .prod (.prod (embedTy stTy) roBothAvlTy) shA, (authCodec S).Q])
          (shadowBindC pre (.bind sync (.ret (.pair (.fst .v1) (.pair (.snd .v1) .v0)))) : Comp pqAtomicOps I
            [embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sendQTy,
             .prod (.prod (embedTy stTy) roBothAvlTy) shA, (authCodec S).Q]
            (.prod (authCodec S).R (.prod (.prod (embedTy stTy) roBothAvlTy) shA)))
          (Env.cons (t := authSendQAtomicTy) xv (.cons (sR, shv) (.cons qv .nil))))),
      ShElimInv P (projVal idealShadowTy rs'.2.2) (stIdealS rs'.2.1.1) :=
  shadowBindC_sync_sim S φ P stIdealS pre preN sync xv sR shv qv hPre

theorem shadowBindC_sync_recvQ {ι : Type} {T : OracleSpec.{0, 0} ι} {I : Iface pqAtomicSig T}
    (S : Setup) (φ : QueryImpl T (OracleComp T)) (P : Primitives)
    {stTy : Ty pqSig}
    (stIdealS : (embedTy stTy).denote → List idealAuthSessionTy.denote)
    (pre : Comp pqAtomicOps I
      [embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.recvQTy,
       .prod (embedTy stTy) roBothAvlTy, shA, (authCodec S).Q]
      (.prod (embedTy (.prod authRespTy stTy)) shA))
    (preN : Comp pqAtomicOps I
      [embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.recvQTy,
       .prod (embedTy stTy) roBothAvlTy, (authCodec S).Q]
      (embedTy (.prod authRespTy stTy)))
    (sync : Comp pqAtomicOps I
      [embedTy (.prod authRespTy stTy),
       embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.recvQTy,
       .prod (embedTy stTy) roBothAvlTy, (authCodec S).Q]
      roBothAvlTy)
    (xv : (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.recvQTy).denote)
    (sR : (Ty.prod (embedTy stTy) roBothAvlTy).denote)
    (shv : shA.denote) (qv : ((authCodec S).Q).denote)
    (hPre : simulateQ φ (pre.eval (.cons xv (.cons sR (.cons shv (.cons qv .nil))))) =
      (fun tv => (tv, embedVal idealShadowTy (shOf P (stIdealS tv.2)))) <$>
        simulateQ φ (preN.eval (.cons xv (.cons sR (.cons qv .nil))))) :
    Prod.map id Prod.fst <$>
        simulateQ φ (Comp.eval (Γ := [authRecvQAtomicTy, .prod (.prod (embedTy stTy) roBothAvlTy) shA, (authCodec S).Q])
          (shadowBindC pre (.bind sync (.ret (.pair (.fst .v1) (.pair (.snd .v1) .v0)))) : Comp pqAtomicOps I
            [embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.recvQTy,
             .prod (.prod (embedTy stTy) roBothAvlTy) shA, (authCodec S).Q]
            (.prod (authCodec S).R (.prod (.prod (embedTy stTy) roBothAvlTy) shA)))
          (Env.cons (t := authRecvQAtomicTy) xv (.cons (sR, shv) (.cons qv .nil)))) =
      simulateQ φ (Comp.eval (Γ := [authRecvQAtomicTy, .prod (embedTy stTy) roBothAvlTy, (authCodec S).Q])
        (Comp.bind preN (.bind sync (.ret (.pair (.fst .v1) (.pair (.snd .v1) .v0)))) : Comp pqAtomicOps I
          [embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.recvQTy,
           .prod (embedTy stTy) roBothAvlTy, (authCodec S).Q]
          (.prod (authCodec S).R (.prod (embedTy stTy) roBothAvlTy)))
        (Env.cons (t := authRecvQAtomicTy) xv (.cons sR (.cons qv .nil)))) ∧
    ∀ rs' ∈ support
        (simulateQ φ (Comp.eval (Γ := [authRecvQAtomicTy, .prod (.prod (embedTy stTy) roBothAvlTy) shA, (authCodec S).Q])
          (shadowBindC pre (.bind sync (.ret (.pair (.fst .v1) (.pair (.snd .v1) .v0)))) : Comp pqAtomicOps I
            [embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.recvQTy,
             .prod (.prod (embedTy stTy) roBothAvlTy) shA, (authCodec S).Q]
            (.prod (authCodec S).R (.prod (.prod (embedTy stTy) roBothAvlTy) shA)))
          (Env.cons (t := authRecvQAtomicTy) xv (.cons (sR, shv) (.cons qv .nil))))),
      ShElimInv P (projVal idealShadowTy rs'.2.2) (stIdealS rs'.2.1.1) :=
  shadowBindC_sync_sim S φ P stIdealS pre preN sync xv sR shv qv hPre

end ShadowWrapEval

/-! ## Fast 12-arm `dispatchAuthQEval` reduction lemmas -/

section DispatchEval

theorem dispatchAuthQEval_initPrin {S : Setup} (u) :
    ∃ xv : (Ty.nat : Ty pqAtomicSig).denote,
      ∀ {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
        {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig} (ρ : Env Γ)
        (a1 a2 : Comp pqAtomicOps I (.nat :: Γ) out)
        (a3 : Comp pqAtomicOps I (.prod .nat .nat :: Γ) out)
        (a4 : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: Γ) out)
        (a5 a6 : Comp pqAtomicOps I (authSendQAtomicTy :: Γ) out)
        (a7 a8 : Comp pqAtomicOps I (authRecvQAtomicTy :: Γ) out)
        (a9 : Comp pqAtomicOps I (PB 192 :: Γ) out)
        (a10 : Comp pqAtomicOps I (.prod (PB 32) (PB 32) :: Γ) out)
        (a11 : Comp pqAtomicOps I (.unit :: Γ) out)
        (a12 : Comp pqAtomicOps I (PB 32 :: Γ) out),
        dispatchAuthQEval ρ (.initPrin (S := S) u) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 =
          a1.eval (.cons xv ρ) :=
  ⟨embedVal .nat u.val, fun _ _ _ _ _ _ _ _ _ _ _ _ _ => by
    dsimp only [dispatchAuthQEval]; rw [authQenc_eq]; rfl⟩

theorem dispatchAuthQEval_corruptIK {S : Setup} (u) :
    ∃ xv : (Ty.nat : Ty pqAtomicSig).denote,
      ∀ {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
        {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig} (ρ : Env Γ)
        (a1 a2 : Comp pqAtomicOps I (.nat :: Γ) out)
        (a3 : Comp pqAtomicOps I (.prod .nat .nat :: Γ) out)
        (a4 : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: Γ) out)
        (a5 a6 : Comp pqAtomicOps I (authSendQAtomicTy :: Γ) out)
        (a7 a8 : Comp pqAtomicOps I (authRecvQAtomicTy :: Γ) out)
        (a9 : Comp pqAtomicOps I (PB 192 :: Γ) out)
        (a10 : Comp pqAtomicOps I (.prod (PB 32) (PB 32) :: Γ) out)
        (a11 : Comp pqAtomicOps I (.unit :: Γ) out)
        (a12 : Comp pqAtomicOps I (PB 32 :: Γ) out),
        dispatchAuthQEval ρ (.corruptIK (S := S) u) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 =
          a2.eval (.cons xv ρ) :=
  ⟨embedVal .nat u.val, fun _ _ _ _ _ _ _ _ _ _ _ _ _ => by
    dsimp only [dispatchAuthQEval]; rw [authQenc_eq]; rfl⟩

theorem dispatchAuthQEval_genSPK {S : Setup} (u j) :
    ∃ xv : (Ty.prod .nat .nat : Ty pqAtomicSig).denote,
      ∀ {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
        {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig} (ρ : Env Γ)
        (a1 a2 : Comp pqAtomicOps I (.nat :: Γ) out)
        (a3 : Comp pqAtomicOps I (.prod .nat .nat :: Γ) out)
        (a4 : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: Γ) out)
        (a5 a6 : Comp pqAtomicOps I (authSendQAtomicTy :: Γ) out)
        (a7 a8 : Comp pqAtomicOps I (authRecvQAtomicTy :: Γ) out)
        (a9 : Comp pqAtomicOps I (PB 192 :: Γ) out)
        (a10 : Comp pqAtomicOps I (.prod (PB 32) (PB 32) :: Γ) out)
        (a11 : Comp pqAtomicOps I (.unit :: Γ) out)
        (a12 : Comp pqAtomicOps I (PB 32 :: Γ) out),
        dispatchAuthQEval ρ (.genSPK (S := S) u j) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 =
          a3.eval (.cons xv ρ) :=
  ⟨embedVal (.prod .nat .nat) (u.val, j.val), fun _ _ _ _ _ _ _ _ _ _ _ _ _ => by
    dsimp only [dispatchAuthQEval]; rw [authQenc_eq]; rfl⟩

theorem dispatchAuthQEval_genOPK {S : Setup} (k j o) :
    ∃ xv : (Ty.prod .nat (.prod .nat .nat) : Ty pqAtomicSig).denote,
      ∀ {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
        {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig} (ρ : Env Γ)
        (a1 a2 : Comp pqAtomicOps I (.nat :: Γ) out)
        (a3 : Comp pqAtomicOps I (.prod .nat .nat :: Γ) out)
        (a4 : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: Γ) out)
        (a5 a6 : Comp pqAtomicOps I (authSendQAtomicTy :: Γ) out)
        (a7 a8 : Comp pqAtomicOps I (authRecvQAtomicTy :: Γ) out)
        (a9 : Comp pqAtomicOps I (PB 192 :: Γ) out)
        (a10 : Comp pqAtomicOps I (.prod (PB 32) (PB 32) :: Γ) out)
        (a11 : Comp pqAtomicOps I (.unit :: Γ) out)
        (a12 : Comp pqAtomicOps I (PB 32 :: Γ) out),
        dispatchAuthQEval ρ (.genOPK (S := S) k j o) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 =
          a4.eval (.cons xv ρ) :=
  ⟨embedVal (.prod .nat (.prod .nat .nat)) (k.val, (j.val, o.val)),
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ => by dsimp only [dispatchAuthQEval]; rw [authQenc_eq]; rfl⟩

theorem dispatchAuthQEval_sendOPK {S : Setup} (u i bu m0 m1) :
    ∃ xv : authSendQAtomicTy.denote,
      ∀ {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
        {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig} (ρ : Env Γ)
        (a1 a2 : Comp pqAtomicOps I (.nat :: Γ) out)
        (a3 : Comp pqAtomicOps I (.prod .nat .nat :: Γ) out)
        (a4 : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: Γ) out)
        (a5 a6 : Comp pqAtomicOps I (authSendQAtomicTy :: Γ) out)
        (a7 a8 : Comp pqAtomicOps I (authRecvQAtomicTy :: Γ) out)
        (a9 : Comp pqAtomicOps I (PB 192 :: Γ) out)
        (a10 : Comp pqAtomicOps I (.prod (PB 32) (PB 32) :: Γ) out)
        (a11 : Comp pqAtomicOps I (.unit :: Γ) out)
        (a12 : Comp pqAtomicOps I (PB 32 :: Γ) out),
        dispatchAuthQEval ρ (.sendOPK (S := S) u i bu m0 m1) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 =
          a5.eval (.cons xv ρ) :=
  ⟨embedVal sendQTy (u.val, (i.val, (_root_.SignalPqxdh.LegacyCosted.bundleV bu, (m0, m1)))),
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ => by dsimp only [dispatchAuthQEval]; rw [authQenc_eq]; rfl⟩

theorem dispatchAuthQEval_sendNoOPK {S : Setup} (u i bu m0 m1) :
    ∃ xv : authSendQAtomicTy.denote,
      ∀ {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
        {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig} (ρ : Env Γ)
        (a1 a2 : Comp pqAtomicOps I (.nat :: Γ) out)
        (a3 : Comp pqAtomicOps I (.prod .nat .nat :: Γ) out)
        (a4 : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: Γ) out)
        (a5 a6 : Comp pqAtomicOps I (authSendQAtomicTy :: Γ) out)
        (a7 a8 : Comp pqAtomicOps I (authRecvQAtomicTy :: Γ) out)
        (a9 : Comp pqAtomicOps I (PB 192 :: Γ) out)
        (a10 : Comp pqAtomicOps I (.prod (PB 32) (PB 32) :: Γ) out)
        (a11 : Comp pqAtomicOps I (.unit :: Γ) out)
        (a12 : Comp pqAtomicOps I (PB 32 :: Γ) out),
        dispatchAuthQEval ρ (.sendNoOPK (S := S) u i bu m0 m1) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 =
          a6.eval (.cons xv ρ) :=
  ⟨embedVal sendQTy (u.val, (i.val, (_root_.SignalPqxdh.LegacyCosted.bundleV bu, (m0, m1)))),
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ => by dsimp only [dispatchAuthQEval]; rw [authQenc_eq]; rfl⟩

theorem dispatchAuthQEval_recvOPK {S : Setup} (k j o msg) :
    ∃ xv : authRecvQAtomicTy.denote,
      ∀ {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
        {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig} (ρ : Env Γ)
        (a1 a2 : Comp pqAtomicOps I (.nat :: Γ) out)
        (a3 : Comp pqAtomicOps I (.prod .nat .nat :: Γ) out)
        (a4 : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: Γ) out)
        (a5 a6 : Comp pqAtomicOps I (authSendQAtomicTy :: Γ) out)
        (a7 a8 : Comp pqAtomicOps I (authRecvQAtomicTy :: Γ) out)
        (a9 : Comp pqAtomicOps I (PB 192 :: Γ) out)
        (a10 : Comp pqAtomicOps I (.prod (PB 32) (PB 32) :: Γ) out)
        (a11 : Comp pqAtomicOps I (.unit :: Γ) out)
        (a12 : Comp pqAtomicOps I (PB 32 :: Γ) out),
        dispatchAuthQEval ρ (.recvOPK (S := S) k j o msg) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 =
          a7.eval (.cons xv ρ) :=
  ⟨embedVal recvQTy (k.val, (j.val, (o.val, _root_.SignalPqxdh.LegacyCosted.preKeyMsgV msg))),
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ => by dsimp only [dispatchAuthQEval]; rw [authQenc_eq]; rfl⟩

theorem dispatchAuthQEval_recvNoOPK {S : Setup} (k j l msg) :
    ∃ xv : authRecvQAtomicTy.denote,
      ∀ {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
        {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig} (ρ : Env Γ)
        (a1 a2 : Comp pqAtomicOps I (.nat :: Γ) out)
        (a3 : Comp pqAtomicOps I (.prod .nat .nat :: Γ) out)
        (a4 : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: Γ) out)
        (a5 a6 : Comp pqAtomicOps I (authSendQAtomicTy :: Γ) out)
        (a7 a8 : Comp pqAtomicOps I (authRecvQAtomicTy :: Γ) out)
        (a9 : Comp pqAtomicOps I (PB 192 :: Γ) out)
        (a10 : Comp pqAtomicOps I (.prod (PB 32) (PB 32) :: Γ) out)
        (a11 : Comp pqAtomicOps I (.unit :: Γ) out)
        (a12 : Comp pqAtomicOps I (PB 32 :: Γ) out),
        dispatchAuthQEval ρ (.recvNoOPK (S := S) k j l msg) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 =
          a8.eval (.cons xv ρ) :=
  ⟨embedVal recvQTy (k.val, (j.val, (l.val, _root_.SignalPqxdh.LegacyCosted.preKeyMsgV msg))),
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ => by dsimp only [dispatchAuthQEval]; rw [authQenc_eq]; rfl⟩

theorem dispatchAuthQEval_roQuery {S : Setup} (sec) :
    ∃ xv : (PB 192 : Ty pqAtomicSig).denote,
      ∀ {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
        {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig} (ρ : Env Γ)
        (a1 a2 : Comp pqAtomicOps I (.nat :: Γ) out)
        (a3 : Comp pqAtomicOps I (.prod .nat .nat :: Γ) out)
        (a4 : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: Γ) out)
        (a5 a6 : Comp pqAtomicOps I (authSendQAtomicTy :: Γ) out)
        (a7 a8 : Comp pqAtomicOps I (authRecvQAtomicTy :: Γ) out)
        (a9 : Comp pqAtomicOps I (PB 192 :: Γ) out)
        (a10 : Comp pqAtomicOps I (.prod (PB 32) (PB 32) :: Γ) out)
        (a11 : Comp pqAtomicOps I (.unit :: Γ) out)
        (a12 : Comp pqAtomicOps I (PB 32 :: Γ) out),
        dispatchAuthQEval ρ (.roQuery (S := S) sec) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 =
          a9.eval (.cons xv ρ) :=
  ⟨_, fun _ _ _ _ _ _ _ _ _ _ _ _ _ => by dsimp only [dispatchAuthQEval]; rw [authQenc_eq]; rfl⟩

theorem dispatchAuthQEval_roRootQuery {S : Setup} (rk dh) :
    ∃ xv : (Ty.prod (PB 32) (PB 32) : Ty pqAtomicSig).denote,
      ∀ {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
        {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig} (ρ : Env Γ)
        (a1 a2 : Comp pqAtomicOps I (.nat :: Γ) out)
        (a3 : Comp pqAtomicOps I (.prod .nat .nat :: Γ) out)
        (a4 : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: Γ) out)
        (a5 a6 : Comp pqAtomicOps I (authSendQAtomicTy :: Γ) out)
        (a7 a8 : Comp pqAtomicOps I (authRecvQAtomicTy :: Γ) out)
        (a9 : Comp pqAtomicOps I (PB 192 :: Γ) out)
        (a10 : Comp pqAtomicOps I (.prod (PB 32) (PB 32) :: Γ) out)
        (a11 : Comp pqAtomicOps I (.unit :: Γ) out)
        (a12 : Comp pqAtomicOps I (PB 32 :: Γ) out),
        dispatchAuthQEval ρ (.roRootQuery (S := S) rk dh) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 =
          a10.eval (.cons xv ρ) :=
  ⟨_, fun _ _ _ _ _ _ _ _ _ _ _ _ _ => by dsimp only [dispatchAuthQEval]; rw [authQenc_eq]; rfl⟩

theorem dispatchAuthQEval_revealDhSecrets {S : Setup} :
    ∃ xv : (Ty.unit : Ty pqAtomicSig).denote,
      ∀ {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
        {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig} (ρ : Env Γ)
        (a1 a2 : Comp pqAtomicOps I (.nat :: Γ) out)
        (a3 : Comp pqAtomicOps I (.prod .nat .nat :: Γ) out)
        (a4 : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: Γ) out)
        (a5 a6 : Comp pqAtomicOps I (authSendQAtomicTy :: Γ) out)
        (a7 a8 : Comp pqAtomicOps I (authRecvQAtomicTy :: Γ) out)
        (a9 : Comp pqAtomicOps I (PB 192 :: Γ) out)
        (a10 : Comp pqAtomicOps I (.prod (PB 32) (PB 32) :: Γ) out)
        (a11 : Comp pqAtomicOps I (.unit :: Γ) out)
        (a12 : Comp pqAtomicOps I (PB 32 :: Γ) out),
        dispatchAuthQEval ρ (.revealDhSecrets (S := S)) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 =
          a11.eval (.cons xv ρ) :=
  ⟨(), fun _ _ _ _ _ _ _ _ _ _ _ _ _ => by dsimp only [dispatchAuthQEval]; rw [authQenc_eq]; rfl⟩

theorem dispatchAuthQEval_registerKey {S : Setup} (sk) :
    ∃ xv : (PB 32 : Ty pqAtomicSig).denote,
      ∀ {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
        {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig} (ρ : Env Γ)
        (a1 a2 : Comp pqAtomicOps I (.nat :: Γ) out)
        (a3 : Comp pqAtomicOps I (.prod .nat .nat :: Γ) out)
        (a4 : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: Γ) out)
        (a5 a6 : Comp pqAtomicOps I (authSendQAtomicTy :: Γ) out)
        (a7 a8 : Comp pqAtomicOps I (authRecvQAtomicTy :: Γ) out)
        (a9 : Comp pqAtomicOps I (PB 192 :: Γ) out)
        (a10 : Comp pqAtomicOps I (.prod (PB 32) (PB 32) :: Γ) out)
        (a11 : Comp pqAtomicOps I (.unit :: Γ) out)
        (a12 : Comp pqAtomicOps I (PB 32 :: Γ) out),
        dispatchAuthQEval ρ (.registerKey (S := S) sk) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 =
          a12.eval (.cons xv ρ) :=
  ⟨_, fun _ _ _ _ _ _ _ _ _ _ _ _ _ => by dsimp only [dispatchAuthQEval]; rw [authQenc_eq]; rfl⟩

theorem forgetSim_dispatchAuthQ {ι : Type} {T : OracleSpec.{0, 0} ι} {I : Iface pqAtomicSig T}
    {S : Setup} {σR : Ty pqAtomicSig}
    (φ : QueryImpl T (OracleComp T)) (Inv : (Ty.prod σR shA).denote → Prop)
    (sR : σR.denote) (shv : shA.denote) (t : AuthQuery S)
    (a1' a2' : Comp pqAtomicOps I [.nat, .prod σR shA, (authCodec S).Q] (.prod (authCodec S).R (.prod σR shA)))
    (a3' : Comp pqAtomicOps I [.prod .nat .nat, .prod σR shA, (authCodec S).Q] (.prod (authCodec S).R (.prod σR shA)))
    (a4' : Comp pqAtomicOps I [.prod .nat (.prod .nat .nat), .prod σR shA, (authCodec S).Q] (.prod (authCodec S).R (.prod σR shA)))
    (a5' a6' : Comp pqAtomicOps I [authSendQAtomicTy, .prod σR shA, (authCodec S).Q] (.prod (authCodec S).R (.prod σR shA)))
    (a7' a8' : Comp pqAtomicOps I [authRecvQAtomicTy, .prod σR shA, (authCodec S).Q] (.prod (authCodec S).R (.prod σR shA)))
    (a9' : Comp pqAtomicOps I [PB 192, .prod σR shA, (authCodec S).Q] (.prod (authCodec S).R (.prod σR shA)))
    (a10' : Comp pqAtomicOps I [.prod (PB 32) (PB 32), .prod σR shA, (authCodec S).Q] (.prod (authCodec S).R (.prod σR shA)))
    (a11' : Comp pqAtomicOps I [.unit, .prod σR shA, (authCodec S).Q] (.prod (authCodec S).R (.prod σR shA)))
    (a12' : Comp pqAtomicOps I [PB 32, .prod σR shA, (authCodec S).Q] (.prod (authCodec S).R (.prod σR shA)))
    (a1 a2 : Comp pqAtomicOps I [.nat, σR, (authCodec S).Q] (.prod (authCodec S).R σR))
    (a3 : Comp pqAtomicOps I [.prod .nat .nat, σR, (authCodec S).Q] (.prod (authCodec S).R σR))
    (a4 : Comp pqAtomicOps I [.prod .nat (.prod .nat .nat), σR, (authCodec S).Q] (.prod (authCodec S).R σR))
    (a5 a6 : Comp pqAtomicOps I [authSendQAtomicTy, σR, (authCodec S).Q] (.prod (authCodec S).R σR))
    (a7 a8 : Comp pqAtomicOps I [authRecvQAtomicTy, σR, (authCodec S).Q] (.prod (authCodec S).R σR))
    (a9 : Comp pqAtomicOps I [PB 192, σR, (authCodec S).Q] (.prod (authCodec S).R σR))
    (a10 : Comp pqAtomicOps I [.prod (PB 32) (PB 32), σR, (authCodec S).Q] (.prod (authCodec S).R σR))
    (a11 : Comp pqAtomicOps I [.unit, σR, (authCodec S).Q] (.prod (authCodec S).R σR))
    (a12 : Comp pqAtomicOps I [PB 32, σR, (authCodec S).Q] (.prod (authCodec S).R σR))
    (hGoal :
      Prod.map id Prod.fst <$> simulateQ φ
        (dispatchAuthQEval (.cons (sR, shv) (.cons ((authCodec S).qenc t) .nil)) t
          a1' a2' a3' a4' a5' a6' a7' a8' a9' a10' a11' a12') =
        simulateQ φ
          (dispatchAuthQEval (.cons sR (.cons ((authCodec S).qenc t) .nil)) t
            a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) ∧
      ∀ p ∈ support (simulateQ φ
        (dispatchAuthQEval (.cons (sR, shv) (.cons ((authCodec S).qenc t) .nil)) t
          a1' a2' a3' a4' a5' a6' a7' a8' a9' a10' a11' a12')),
        Inv p.2) :
    simulateQ φ (Prod.map id Prod.fst <$>
      (dispatchAuthQ (.var (.succ .zero)) a1' a2' a3' a4' a5' a6' a7' a8' a9' a10' a11' a12').eval
        (.cons (sR, shv) (.cons ((authCodec S).qenc t) .nil))) =
      simulateQ φ
        ((dispatchAuthQ (.var (.succ .zero)) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12).eval
          (.cons sR (.cons ((authCodec S).qenc t) .nil))) ∧
    ∀ p ∈ support (simulateQ φ
      ((dispatchAuthQ (.var (.succ .zero)) a1' a2' a3' a4' a5' a6' a7' a8' a9' a10' a11' a12').eval
        (.cons (sR, shv) (.cons ((authCodec S).qenc t) .nil)))),
      Inv p.2 := by
  have h1 := dispatchAuthQ_eval_qenc (Γ := [.prod σR shA, (authCodec S).Q])
    (.var (.succ .zero)) (.cons (sR, shv) (.cons ((authCodec S).qenc t) .nil)) t rfl
    a1' a2' a3' a4' a5' a6' a7' a8' a9' a10' a11' a12'
  have h2 := dispatchAuthQ_eval_qenc (Γ := [σR, (authCodec S).Q])
    (.var (.succ .zero)) (.cons sR (.cons ((authCodec S).qenc t) .nil)) t rfl
    a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  rw [simulateQ_map]
  exact ⟨(congrArg (fun m => Prod.map id Prod.fst <$> simulateQ φ m) h1).trans
      (hGoal.1.trans (congrArg (simulateQ φ) h2.symm)),
    fun p hp => hGoal.2 p (Eq.mp (congrArg (fun m => p ∈ support (simulateQ φ m)) h1) hp)⟩

end DispatchEval

/-! ##Primitive-lift and `embedPrim` helpers -/

section PrimLiftHelpers

private theorem fgEmbedPrim_query_bind' {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}
    (q : PrimBaseSpec.Domain) (k : PrimBaseSpec.Range q → OracleComp PrimBaseSpec α) :
    embedPrim (spec := spec) (liftM (OracleSpec.query q) >>= k) =
      (liftM (OracleSpec.query (spec := PrimBaseSpec + spec) (Sum.inl q)) >>=
        fun u => embedPrim (spec := spec) (k u)) := rfl

private theorem fgEmbedPrim_elim {ι : Type} {X : OracleSpec.{0, 0} ι} (P : Primitives) {α : Type}
    (x : OracleComp PrimBaseSpec α) :
    simulateQ (primElimL X P) (embedPrim (spec := X) x) =
      embedPrim (spec := X) (simulateQ (primElim0 P) x) := by
  induction x using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind t k ih =>
    rw [fgEmbedPrim_query_bind']
    rcases t with n | q
    · simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
        monadLift_self, primElimL, primElim0, ih]
      rfl
    · simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
        monadLift_self, primElimL, primElim0, pure_bind, ih]

theorem embedPrim_map {ι : Type} {X : OracleSpec.{0, 0} ι} {α β : Type}
    (f : α → β) (x : OracleComp PrimBaseSpec α) :
    embedPrim (spec := X) (f <$> x) = f <$> embedPrim (spec := X) x := by
  induction x using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind t k ih =>
    rw [map_bind, fgEmbedPrim_query_bind', fgEmbedPrim_query_bind', map_bind]
    exact bind_congr ih

theorem mem_support_embedPrim {ι : Type} {X : OracleSpec.{0, 0} ι} {α : Type}
    (x : OracleComp PrimBaseSpec α) (a : α)
    (h : a ∈ support (embedPrim (spec := X) x)) :
    a ∈ support x := by
  induction x using OracleComp.inductionOn with
  | pure b => exact h
  | query_bind t k ih =>
    rw [fgEmbedPrim_query_bind', mem_support_bind_iff] at h
    obtain ⟨u, _, hu⟩ := h
    rw [mem_support_bind_iff]
    exact ⟨u, mem_support_query t u, ih u hu⟩

theorem simulateQ_liftPrimComp {C : ChallengerOracle} {Δ : List PT} {t : PT}
    (P : Primitives) (c : Comp pqxdhOps pqPrimIface Δ t) (ρ : Env Δ) :
    simulateQ (primElimL C.spec P) ((liftPrimComp (C := C) c).eval ρ) =
      embedPrim (spec := C.spec) (simulateQ (primElim0 P) (c.eval ρ)) := by
  rw [eval_liftPrimComp, fgEmbedPrim_elim]

@[expose] def evalPrfMk1 {a r : Ty pqSig}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface [a] r) (x : a.denote) :
    OracleComp (PrimBaseSpec + _root_.SignalPqxdh.Costed.msgKeyPrfOracle.spec) r.denote :=
  c.eval (.cons x .nil)

@[expose] def toCostedMk {α : Type}
    (m : OracleComp (PrimBaseSpec + msgKeyPrfOracle.spec) α) :
    OracleComp (PrimBaseSpec + _root_.SignalPqxdh.Costed.msgKeyPrfOracle.spec) α := m

theorem toCostedMk_map {α β : Type} (f : α → β)
    (m : OracleComp (PrimBaseSpec + msgKeyPrfOracle.spec) α) :
    f <$> toCostedMk m = toCostedMk (f <$> m) := rfl

theorem simulateQ_evalPrfMk1 (P : Primitives) {a r : Ty pqSig}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface [a] r) (x : a.denote) :
    simulateQ (primElimL _root_.SignalPqxdh.Costed.msgKeyPrfOracle.spec P) (evalPrfMk1 c x) =
      toCostedMk (simulateQ (primElimL msgKeyPrfOracle.spec P) (c.eval (.cons x .nil))) := rfl

theorem liftPrfMk1_eval {a r : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface [a] r)
    (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) :
    (AuthCoreKArms.liftPrfMk1 c e).eval ρ =
      embedVal r <$> evalPrfMk1 c (projVal a (e.eval ρ)) := by
  simp only [AuthCoreKArms.liftPrfMk1, Comp.eval, pure_bind]
  refine (compRename_eval (mapComp tlPrfMk c) AuthCoreKArms.dropShadow0
    (embedEnv (.cons (projVal a (e.eval ρ)) .nil)) (.cons (e.eval ρ) ρ) ?_).trans ?_
  · intro _ vr
    cases vr with
    | zero => exact (embedVal_projVal a (e.eval ρ)).symm
    | succ v' => nomatch v'
  · exact mapComp_eval tlPrfMk c (comp_queries_zero_of_zero (fun _ => rfl) c) _

theorem liftPrfMk1H_eval {a r : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface [a] r)
    (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) :
    (AuthCoreKArmsH.liftPrfMk1 c e).eval ρ =
      embedVal r <$> evalPrfMk1 c (projVal a (e.eval ρ)) :=
  liftPrfMk1_eval c e ρ

end PrimLiftHelpers

/-! ## Shared non-session `idealSessions` preservation (reused by `AuthPrfHmKHRefine`) -/

section BaseIdealPres

@[local simp] private theorem env_cons_get_ext_step {Γ Δ : List (Ty pqSig)} {σ τ : Ty pqSig}
    [h : Ext Γ Δ] (x : σ.denote) (env : Env Δ) (w : Var Γ τ) :
    (Env.cons x env).get ((@Ext.step Γ Δ σ h).wk w) = env.get (h.wk w) := rfl

@[local simp] private theorem env_get_ext_refl {Γ : List (Ty pqSig)} {τ : Ty pqSig}
    (env : Env Γ) (w : Var Γ τ) :
    env.get ((@Ext.refl Γ).wk w) = env.get w := rfl

private theorem supp_ret_f {Γ : List (Ty pqSig)} {t : Ty pqSig} {e : Expr pqxdhOps Γ t} {ρ : Env Γ} {P : t.denote → Prop}
    (h : P (e.eval ρ)) : ∀ x ∈ support ((Comp.ret (I := pqPrimIface) e).eval ρ), P x := fun x hx => by
  simp only [Comp.eval, mem_support_pure_iff] at hx; exact hx ▸ h

private theorem supp_letV_f {Γ : List (Ty pqSig)} {a t : Ty pqSig} {e : Expr pqxdhOps Γ a}
    {k : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) t} {ρ : Env Γ} {P : t.denote → Prop}
    (h : ∀ x ∈ support ((k .zero).eval (.cons (e.eval ρ) ρ)), P x) :
    ∀ x ∈ support ((letV e k).eval ρ), P x := fun x hx =>
  h x (by simpa only [letV_eval] using hx)

private theorem supp_bind_any_f {Γ : List (Ty pqSig)} {a t : Ty pqSig} {c : Comp pqxdhOps pqPrimIface Γ a}
    {k : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) t} {ρ : Env Γ} {P : t.denote → Prop}
    (h : ∀ u, ∀ x ∈ support ((k .zero).eval (.cons u ρ)), P x) :
    ∀ x ∈ support ((bindV c k).eval ρ), P x := fun x hx => by
  simp only [bindV_eval, mem_support_bind_iff] at hx; rcases hx with ⟨u, _, hxu⟩; exact h u x hxu

private theorem supp_ite_f {Γ : List (Ty pqSig)} {t : Ty pqSig} {b : Expr pqxdhOps Γ .bool}
    {c₁ c₂ : Comp pqxdhOps pqPrimIface Γ t} {ρ : Env Γ} {P : t.denote → Prop}
    (h₁ : ∀ x ∈ support (c₁.eval ρ), P x) (h₂ : ∀ x ∈ support (c₂.eval ρ), P x) :
    ∀ x ∈ support ((Comp.ite b c₁ c₂).eval ρ), P x := fun x hx => by
  simp only [Comp.eval] at hx; split_ifs at hx; exact h₁ x hx; exact h₂ x hx

private theorem supp_caseOptV_f {Γ : List (Ty pqSig)} {a t : Ty pqSig} {e : Expr pqxdhOps Γ (.opt a)}
    {cN : Comp pqxdhOps pqPrimIface Γ t} {cS : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) t}
    {ρ : Env Γ} {P : t.denote → Prop}
    (hN : ∀ x ∈ support (cN.eval ρ), P x) (hS : ∀ u, ∀ x ∈ support ((cS .zero).eval (.cons u ρ)), P x) :
    ∀ x ∈ support ((caseOptV e cN cS).eval ρ), P x := fun x hx => by
  simp only [caseOptV_eval] at hx
  cases he : e.eval ρ with
  | none => rw [he] at hx; exact hN x hx
  | some u => rw [he] at hx; exact hS u x hx

local macro "fixedKB_idealS_tac" d1:ident d2:ident : tactic => `(tactic| (
  unfold $d1 $d2
  repeat' (first
    | apply supp_letV_f
    | apply supp_ite_f
    | (apply supp_caseOptV_f; rotate_left; intro _)
    | (apply supp_bind_any_f; intro _)
    | (apply supp_ret_f; simp only [fhstSetBase, ahsfUpd, ahsfMkSlots, ahsUpd, ahsMk, ahsfHybrid,
        ahsIdealSessions, v, Expr.eval, env_cons_get_ext_step, env_get_ext_refl]))))

set_option linter.unusedSimpArgs false in
theorem initPrin1KeyFixedKB_idealS (F : AuthKindFuels)
    {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (fhst : Var Γ₁ authHybridStateFixedTy) (u : Var Γ₂ .nat)
    [h₁ : Ext Γ₁ Δ] [Ext Γ₂ Δ] (env : Env Δ) :
    ∀ rsf ∈ support ((initPrin1KeyFixedKB F fhst u).eval env),
      rsf.2.1.2.2.2 = (env.get (h₁.wk fhst)).1.2.2.2 := by
  fixedKB_idealS_tac initPrin1KeyFixedKB initPrin1KeyFixedB

set_option linter.unusedSimpArgs false in
theorem corruptFixedKB_idealS (F : AuthKindFuels)
    {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (fhst : Var Γ₁ authHybridStateFixedTy) (u : Var Γ₂ .nat)
    [h₁ : Ext Γ₁ Δ] [Ext Γ₂ Δ] (env : Env Δ) :
    ∀ rsf ∈ support ((corruptFixedKB F fhst u).eval env),
      rsf.2.1.2.2.2 = (env.get (h₁.wk fhst)).1.2.2.2 := by
  fixedKB_idealS_tac corruptFixedKB corruptFixedB

set_option linter.unusedSimpArgs false in
theorem genSpkFixedKB_idealS (F : AuthKindFuels)
    {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (fhst : Var Γ₁ authHybridStateFixedTy) (x : Var Γ₂ (.prod .nat .nat))
    [h₁ : Ext Γ₁ Δ] [Ext Γ₂ Δ] (env : Env Δ) :
    ∀ rsf ∈ support ((genSpkFixedKB F fhst x).eval env),
      rsf.2.1.2.2.2 = (env.get (h₁.wk fhst)).1.2.2.2 := by
  intro out hout
  simp only [genSpkFixedKB, genSpkFixedB, letV_eval, caseOptV_eval, bindV_eval, Comp.eval] at hout
  split_ifs at hout
  · simp only [v, Expr.eval, env_cons_get_ext_step, mem_support_pure_iff] at hout; subst hout; rfl
  · simp only [v, Expr.eval, env_cons_get_ext_step, mem_support_pure_iff] at hout; subst hout; rfl
  · split at hout
    · simp only [v, Expr.eval, env_cons_get_ext_step, mem_support_pure_iff] at hout; subst hout; rfl
    · simp only [mem_support_bind_iff, mem_support_pure_iff] at hout
      rcases hout with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
      simp only [fhstSetBase, ahsfUpd, ahsfMkSlots, ahsUpd, ahsMk, ahsfHybrid,
        ahsIdealSessions, v, Expr.eval, env_cons_get_ext_step, env_get_ext_refl]

set_option linter.unusedSimpArgs false in
theorem genOpkFixedKB_idealS (F : AuthKindFuels)
    {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (fhst : Var Γ₁ authHybridStateFixedTy) (x : Var Γ₂ (.prod .nat (.prod .nat .nat)))
    [h₁ : Ext Γ₁ Δ] [Ext Γ₂ Δ] (env : Env Δ) :
    ∀ rsf ∈ support ((genOpkFixedKB F fhst x).eval env),
      rsf.2.1.2.2.2 = (env.get (h₁.wk fhst)).1.2.2.2 := by
  fixedKB_idealS_tac genOpkFixedKB genOpkFixedB

set_option linter.unusedSimpArgs false in
theorem registerFixedKB_idealS
    {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (fhst : Var Γ₁ authHybridStateFixedTy) (sk : Var Γ₂ (B 32))
    [h₁ : Ext Γ₁ Δ] [Ext Γ₂ Δ] (env : Env Δ) :
    ∀ rsf ∈ support ((registerFixedKB fhst sk).eval env),
      rsf.2.1.2.2.2 = (env.get (h₁.wk fhst)).1.2.2.2 := by
  intro out hout
  simp only [registerFixedKB, registerFixedB, letV_eval, bindV_eval, Comp.eval] at hout
  split_ifs at hout
  · simp only [v, Expr.eval, env_cons_get_ext_step, mem_support_pure_iff] at hout; subst hout; rfl
  · simp only [v, Expr.eval, env_cons_get_ext_step, mem_support_pure_iff] at hout; subst hout; rfl
  · simp only [mem_support_bind_iff, mem_support_pure_iff] at hout
    rcases hout with ⟨_, _, _, _, rfl⟩
    simp only [fhstSetBase, ahsfUpd, ahsfMkSlots, ahsUpd, ahsMk, ahsfHybrid,
      ahsIdealSessions, v, Expr.eval, env_cons_get_ext_step, env_get_ext_refl]

private theorem liftExpr2_eval {a b c : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqxdhOps [a, b] c)
    (arg0 : Expr pqAtomicOps Γ (embedTy a))
    (arg1 : Expr pqAtomicOps Γ (embedTy b)) (ρ : Env Γ) :
    (liftExpr2 e arg0 arg1).eval ρ =
      (mapExpr e : Expr pqAtomicOps [embedTy a, embedTy b] (embedTy c)).eval
        (.cons (arg0.eval ρ) (.cons (arg1.eval ρ) .nil)) := by
  dsimp only [liftExpr2, Expr.eval]
  rw [show (AtomicLift.exprRename Var.succ arg0).eval (.cons (arg1.eval ρ) ρ) = arg0.eval ρ from
    exprRename_eval _ _ _ _ fun _ => rfl]
  exact exprRename_eval _ _ _ _
    fun | .zero => rfl | .succ .zero => rfl | .succ (.succ v') => nomatch v'

private theorem projVal_fhst_idealS (x : authFixedAtomicTy.denote) :
    (projVal authHybridStateFixedTy x).1.2.2.2 =
      projVal (.list idealAuthSessionTy) x.1.2.2.2 := rfl

private theorem fixedSetRoCacheE_idealS {Γ : List (Ty pqAtomicSig)}
    (fhstE : Expr pqAtomicOps Γ authFixedAtomicTy)
    (roE : Expr pqAtomicOps Γ roListAtomicTy) (ρ : Env Γ) :
    ((fixedSetRoCacheE fhstE roE).eval ρ).1.2.2.2 = (fhstE.eval ρ).1.2.2.2 := by
  rw [fixedSetRoCacheE, liftExpr2_eval]
  rfl

private theorem fixedSetRootRoCacheE_idealS {Γ : List (Ty pqAtomicSig)}
    (fhstE : Expr pqAtomicOps Γ authFixedAtomicTy)
    (rootE : Expr pqAtomicOps Γ roRootListAtomicTy) (ρ : Env Γ) :
    ((fixedSetRootRoCacheE fhstE rootE).eval ρ).1.2.2.2 = (fhstE.eval ρ).1.2.2.2 := by
  rw [fixedSetRootRoCacheE, liftExpr2_eval]
  rfl

private theorem mem_support_roShadowWrap {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {Γ : List (Ty pqAtomicSig)} {α β γ : Ty pqAtomicSig}
    (initE : Expr pqAtomicOps Γ α)
    (condE : Expr pqAtomicOps (α :: Γ) .bool)
    (r1 : Expr pqAtomicOps (α :: Γ) γ)
    (stepC : Comp pqAtomicOps I (α :: Γ) β)
    (r2 : Expr pqAtomicOps (β :: α :: Γ) γ)
    (ρ : Env Γ) (p : γ.denote)
    (hp : p ∈ support ((Comp.bind (.ret initE)
      (.ite condE (.ret r1) (.bind stepC (.ret r2)))).eval ρ)) :
    p = r1.eval (.cons (initE.eval ρ) ρ) ∨
      ∃ stepOut, p = r2.eval (.cons stepOut (.cons (initE.eval ρ) ρ)) := by
  change p ∈ support (pure (initE.eval ρ) >>= _) at hp
  rw [pure_bind] at hp
  change p ∈ support (if condE.eval (.cons (initE.eval ρ) ρ) = true then
      pure (r1.eval (.cons (initE.eval ρ) ρ))
    else stepC.eval (.cons (initE.eval ρ) ρ) >>=
      fun s => pure (r2.eval (.cons s (.cons (initE.eval ρ) ρ)))) at hp
  split_ifs at hp
  · rw [mem_support_pure_iff] at hp
    exact Or.inl hp
  · rw [mem_support_bind_iff] at hp
    obtain ⟨s, _, hs⟩ := hp
    rw [mem_support_pure_iff] at hs
    exact Or.inr ⟨s, hs⟩

theorem roFixedShadowArmC_idealS {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (fsE : Expr pqAtomicOps Γ authFixedShadowStTy)
    (secE : Expr pqAtomicOps Γ (PB 192)) (ρ : Env Γ) :
    ∀ p ∈ support ((roFixedShadowArmC A cap fsE secE).eval ρ),
      (projVal authHybridStateFixedTy p.2.1).1.2.2.2 =
        (projVal authHybridStateFixedTy (fsE.eval ρ).1).1.2.2.2 := by
  intro p hp
  unfold roFixedShadowArmC at hp
  rcases mem_support_roShadowWrap _ _ _ _ _ ρ p hp with rfl | ⟨stepOut, rfl⟩
  · rfl
  · rw [projVal_fhst_idealS, projVal_fhst_idealS]
    exact congrArg (projVal (.list idealAuthSessionTy))
      (fixedSetRoCacheE_idealS (.fst (.fst .v1)) (.fst (.snd .v0))
        (.cons stepOut (.cons (fsE.eval ρ, secE.eval ρ) ρ)))

theorem roRootFixedShadowArmC_idealS {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (fsE : Expr pqAtomicOps Γ authFixedShadowStTy)
    (inpE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32))) (ρ : Env Γ) :
    ∀ p ∈ support ((roRootFixedShadowArmC A cap fsE inpE).eval ρ),
      (projVal authHybridStateFixedTy p.2.1).1.2.2.2 =
        (projVal authHybridStateFixedTy (fsE.eval ρ).1).1.2.2.2 := by
  intro p hp
  unfold roRootFixedShadowArmC at hp
  rcases mem_support_roShadowWrap _ _ _ _ _ ρ p hp with rfl | ⟨stepOut, rfl⟩
  · rfl
  · rw [projVal_fhst_idealS, projVal_fhst_idealS]
    exact congrArg (projVal (.list idealAuthSessionTy))
      (fixedSetRootRoCacheE_idealS (.fst (.fst .v1)) (.fst (.snd .v0))
        (.cons stepOut (.cons (fsE.eval ρ, inpE.eval ρ) ρ)))

end BaseIdealPres

/-! ## `PrfMsgKeys` leaf invariants on `idealSessions` -/

section MkLeaves

abbrev IdealList := (Ty.list idealAuthSessionTy : Ty pqSig).denote

/-- `recvFinishTagTy` carries a decapsulated hybrid state with ideal sessions `I0`. -/
def TagIdealEq (I0 : IdealList) : recvFinishTagTy.denote → Prop
  | .inl opkT => opkT.2.2.2.2.2.2.2.2.2 = I0
  | .inr noOpkT => noOpkT.2.2.2.2.2.2.2.2 = I0

/-- `preparedAuthRecvTy` carries a decapsulated state and finish-tag both with ideal sessions `I0`. -/
def PrepIdealEq (I0 : IdealList) (prep : preparedAuthRecvTy.denote) : Prop :=
  prep.2.2.2.2.2.2.2.2.1.2.2.2 = I0 ∧ TagIdealEq I0 prep.2.2.2.2.2.2.2.2.2

@[local simp] private theorem ext_step_wk {Γ Δ : List PT} {σ τ : PT} [h : Ext Γ Δ] (x : Var Γ τ) :
    (Ext.step (σ := σ) (Γ := Γ) (Δ := Δ)).wk x = .succ (h.wk x) := rfl

@[local simp] private theorem ext_refl_wk {Γ : List PT} {τ : PT} (x : Var Γ τ) :
    (Ext.refl (Γ := Γ)).wk x = x := rfl

@[local simp] private theorem env_get_succ {Γ : List PT} {σ τ : PT} (x : Var Γ τ) (a : σ.denote)
    (env : Env Γ) : Env.get (.cons a env) (.succ x) = Env.get env x := rfl

@[local simp] private theorem env_get_zero {Γ : List PT} {σ : PT} (a : σ.denote) (env : Env Γ) :
    Env.get (.cons a env) .zero = a := rfl

theorem hl_letV' {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ : List PT} {α β : PT} {P : β.denote → Prop}
    {e : Expr pqxdhOps Γ α} {k : Var (α :: Γ) α → Comp pqxdhOps I (α :: Γ) β} {ρ : Env Γ}
    (hk : ∀ x : α.denote, HoldsOnLeaves P ((k .zero).eval (.cons x ρ))) :
    HoldsOnLeaves P ((letV e k).eval ρ) := by
  dsimp only [letV, Comp.eval]
  exact hk _

theorem hl_letV_eq' {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ : List PT} {α β : PT} {P : β.denote → Prop}
    {e : Expr pqxdhOps Γ α} {k : Var (α :: Γ) α → Comp pqxdhOps I (α :: Γ) β} {ρ : Env Γ}
    (hk : ∀ x : α.denote, x = e.eval ρ → HoldsOnLeaves P ((k .zero).eval (.cons x ρ))) :
    HoldsOnLeaves P ((letV e k).eval ρ) := by
  dsimp only [letV, Comp.eval]
  exact hk _ rfl

theorem hl_bindV' {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ : List PT} {α β : PT} {P : β.denote → Prop}
    {m : Comp pqxdhOps I Γ α} {k : Var (α :: Γ) α → Comp pqxdhOps I (α :: Γ) β} {ρ : Env Γ}
    (hk : ∀ x : α.denote, HoldsOnLeaves P ((k .zero).eval (.cons x ρ))) :
    HoldsOnLeaves P ((bindV m k).eval ρ) := by
  dsimp only [bindV, Comp.eval]
  refine ⟨fun F G hFG => ?_⟩
  rw [bind_assoc, bind_assoc]
  exact bind_congr fun x => (hk x).bind_congr F G hFG

theorem hl_bindV_leaves {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ : List PT} {τ₁ τ₂ : PT} {P₁ : τ₁.denote → Prop} {Q : τ₂.denote → Prop}
    {m : Comp pqxdhOps I Γ τ₁} {k : Var (τ₁ :: Γ) τ₁ → Comp pqxdhOps I (τ₁ :: Γ) τ₂}
    {ρ : Env Γ} (hm : HoldsOnLeaves P₁ (m.eval ρ))
    (hk : ∀ x : τ₁.denote, P₁ x → HoldsOnLeaves Q ((k .zero).eval (.cons x ρ))) :
    HoldsOnLeaves Q ((bindV m k).eval ρ) := by
  dsimp only [bindV, Comp.eval]
  refine ⟨fun F G hFG => ?_⟩
  rw [bind_assoc, bind_assoc]
  exact hm.bind_congr _ _ fun x hx => (hk x hx).bind_congr F G hFG

theorem hl_ite' {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ : List PT} {β : PT} {P : β.denote → Prop}
    {c : Expr pqxdhOps Γ .bool} {t f : Comp pqxdhOps I Γ β} {ρ : Env Γ}
    (ht : HoldsOnLeaves P (t.eval ρ)) (hf : HoldsOnLeaves P (f.eval ρ)) :
    HoldsOnLeaves P ((Comp.ite c t f).eval ρ) := by
  dsimp only [Comp.eval]
  split_ifs
  · exact ht
  · exact hf

private theorem hl_iteC' {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ : List PT} {β : PT} {P : β.denote → Prop}
    {c : Expr pqxdhOps Γ .bool} {t f : Comp pqxdhOps I Γ β} {ρ : Env Γ}
    (ht : HoldsOnLeaves P (t.eval ρ)) (hf : HoldsOnLeaves P (f.eval ρ)) :
    HoldsOnLeaves P ((Comp.iteC c t f).eval ρ) := hl_ite' ht hf

theorem hl_caseOptV' {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ : List PT} {α β : PT} {P : β.denote → Prop}
    {e : Expr pqxdhOps Γ (.opt α)} {n : Comp pqxdhOps I Γ β}
    {s : Var (α :: Γ) α → Comp pqxdhOps I (α :: Γ) β} {ρ : Env Γ}
    (hn : HoldsOnLeaves P (n.eval ρ))
    (hs : ∀ x : α.denote, HoldsOnLeaves P ((s .zero).eval (.cons x ρ))) :
    HoldsOnLeaves P ((caseOptV e n s).eval ρ) := by
  dsimp only [caseOptV, Comp.eval]
  cases e.eval ρ with
  | none => exact hn
  | some x => exact hs x

theorem hl_caseOptV_eq {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ : List PT} {α β : PT} {P : β.denote → Prop}
    {e : Expr pqxdhOps Γ (.opt α)} {n : Comp pqxdhOps I Γ β}
    {s : Var (α :: Γ) α → Comp pqxdhOps I (α :: Γ) β} {ρ : Env Γ}
    (hn : e.eval ρ = none → HoldsOnLeaves P (n.eval ρ))
    (hs : ∀ x : α.denote, e.eval ρ = some x → HoldsOnLeaves P ((s .zero).eval (.cons x ρ))) :
    HoldsOnLeaves P ((caseOptV e n s).eval ρ) := by
  dsimp only [caseOptV, Comp.eval]
  cases h : e.eval ρ with
  | none => exact hn h
  | some x => exact hs x h

theorem hl_caseSumV' {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ : List PT} {α β γ : PT} {P : γ.denote → Prop}
    {e : Expr pqxdhOps Γ (.sum α β)}
    {l : Var (α :: Γ) α → Comp pqxdhOps I (α :: Γ) γ}
    {r : Var (β :: Γ) β → Comp pqxdhOps I (β :: Γ) γ} {ρ : Env Γ}
    (hl : ∀ x : α.denote, HoldsOnLeaves P ((l .zero).eval (.cons x ρ)))
    (hr : ∀ y : β.denote, HoldsOnLeaves P ((r .zero).eval (.cons y ρ))) :
    HoldsOnLeaves P ((caseSumV e l r).eval ρ) := by
  dsimp only [caseSumV, Comp.eval]
  cases e.eval ρ with
  | inl x => exact hl x
  | inr y => exact hr y

theorem hl_caseSumV_eq {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ : List PT} {α β γ : PT} {P : γ.denote → Prop}
    {e : Expr pqxdhOps Γ (.sum α β)}
    {l : Var (α :: Γ) α → Comp pqxdhOps I (α :: Γ) γ}
    {r : Var (β :: Γ) β → Comp pqxdhOps I (β :: Γ) γ} {ρ : Env Γ}
    (hl : ∀ x : α.denote, e.eval ρ = .inl x → HoldsOnLeaves P ((l .zero).eval (.cons x ρ)))
    (hr : ∀ y : β.denote, e.eval ρ = .inr y → HoldsOnLeaves P ((r .zero).eval (.cons y ρ))) :
    HoldsOnLeaves P ((caseSumV e l r).eval ρ) := by
  dsimp only [caseSumV, Comp.eval]
  cases h : e.eval ρ with
  | inl x => exact hl x h
  | inr y => exact hr y h

theorem hl_ret' {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ : List PT} {β : PT} {P : β.denote → Prop}
    {e : Expr pqxdhOps Γ β} {ρ : Env Γ} (h : P (e.eval ρ)) :
    HoldsOnLeaves P ((Comp.ret e : Comp pqxdhOps I Γ β).eval ρ) :=
  HoldsOnLeaves.pure h

local macro "hl_walk_mk" : tactic => `(tactic| (
  repeat' first
    | with_reducible refine hl_letV' fun _ => ?_
    | with_reducible refine hl_bindV' fun _ => ?_
    | with_reducible refine hl_ite' ?_ ?_
    | with_reducible refine hl_caseOptV' ?_ fun _ => ?_))

theorem recvFinishTagRunC_idealS (S : Setup) (K : ℕ) {I0 : IdealList}
    {Γ₁ Δ : List PT} (tag : Var Γ₁ recvFinishTagTy) [h₁ : Ext Γ₁ Δ]
    (res? : Expr pqxdhOps Δ recvFinishResTy) (ρ : Env Δ)
    (hTag : TagIdealEq I0 (ρ.get (h₁.wk tag))) :
    HoldsOnLeaves (fun p => p.2.2.2.2 = I0) ((recvFinishTagRunC S K tag res?).eval ρ) := by
  unfold recvFinishTagRunC
  refine hl_letV' fun rOpt => hl_caseSumV_eq (fun opkT hT => ?_) (fun noOpkT hT => ?_)
  · have hT' : ρ.get (h₁.wk tag) = .inl opkT := by simpa [v, Expr.eval] using hT
    rw [hT'] at hTag; dsimp only [TagIdealEq] at hTag
    iterate 6 refine hl_letV' fun _ => ?_
    refine hl_letV_eq' fun hstDec hhst => ?_
    have hhstI : hstDec.2.2.2 = I0 := by
      have : hstDec = opkT.2.2.2.2.2.2 := by simpa [v, Expr.eval] using hhst
      rw [this]; exact hTag
    hl_walk_mk <;> exact hl_ret' (by simpa [ahsUpd, ahsMk, ahsIdealSessions, v, Expr.eval] using hhstI)
  · have hT' : ρ.get (h₁.wk tag) = .inr noOpkT := by simpa [v, Expr.eval] using hT
    rw [hT'] at hTag; dsimp only [TagIdealEq] at hTag
    iterate 5 refine hl_letV' fun _ => ?_
    refine hl_letV_eq' fun hstDec hhst => ?_
    have hhstI : hstDec.2.2.2 = I0 := by
      have : hstDec = noOpkT.2.2.2.2.2 := by simpa [v, Expr.eval] using hhst
      rw [this]; exact hTag
    hl_walk_mk <;> exact hl_ret' (by simpa [ahsUpd, ahsMk, ahsIdealSessions, v, Expr.eval] using hhstI)

private theorem hl_ret_some_prep {Γ : List PT} (I0 : IdealList)
    (e : Expr pqxdhOps Γ preparedAuthRecvTy) (ρ : Env Γ)
    (h : PrepIdealEq I0 (e.eval ρ)) :
    HoldsOnLeaves (fun prep? => ∀ prep, prep? = some prep → PrepIdealEq I0 prep)
      ((Comp.ret (I := pqPrimIface) (.some e)).eval ρ) :=
  HoldsOnLeaves.pure fun _ hp => by cases hp; exact h

theorem prepareAuthHybridRecvC_idealS (S : Setup) (K : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List PT} (hst : Var Γ₁ authHybridStateTy) (x : Var Γ₂ recvQTy)
    [h₁ : Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env Δ) :
    HoldsOnLeaves (fun prep? => ∀ prep, prep? = some prep →
        PrepIdealEq (ρ.get (h₁.wk hst)).2.2.2 prep)
      ((prepareAuthHybridRecvC S K opk hst x).eval ρ) := by
  let I0 := (ρ.get (h₁.wk hst)).2.2.2
  have hNone : ∀ {Γ' : List PT} (ρ' : Env Γ'),
      HoldsOnLeaves (fun prep? : (Ty.opt preparedAuthRecvTy).denote =>
          ∀ prep, prep? = some prep → PrepIdealEq I0 prep)
        ((Comp.ret (I := pqPrimIface) (Expr.none : Expr pqxdhOps Γ' (.opt preparedAuthRecvTy))).eval ρ') :=
    fun _ => HoldsOnLeaves.pure fun _ h => by cases h
  change HoldsOnLeaves (fun prep? : (Ty.opt preparedAuthRecvTy).denote =>
      ∀ prep, prep? = some prep → PrepIdealEq I0 prep) _
  unfold prepareAuthHybridRecvC
  refine hl_letV' fun _ => hl_ite' (hNone _) ?_
  iterate 3 refine hl_letV' fun _ => ?_
  refine hl_ite' (hNone _) (hl_ite' (hNone _) (hl_bindV' fun _ =>
    hl_ite' (hNone _) (hl_caseOptV' (hNone _) fun _ => hl_caseOptV' (hNone _) fun _ => ?_)))
  iterate 3 refine hl_letV' fun _ => ?_
  cases opk
  · rw [ite_eq_right Bool.false_ne_true]
    iterate 2 refine hl_bindV' fun _ => ?_
    refine hl_ite' (hNone _) (hl_bindV' fun _ => hl_caseOptV' (hNone _) fun _ => hl_letV' fun _ => ?_)
    refine hl_letV_eq' fun hstDec hhst => ?_
    have hhstI : hstDec.2.2.2 = I0 := by
      simpa [ahsUpd, ahsMk, ahsIdealSessions, v, Expr.eval, I0] using congrArg (fun q => q.2.2.2) hhst
    iterate 3 refine hl_bindV' fun _ => ?_
    refine hl_letV' fun _ => ?_
    iterate 2 refine hl_bindV' fun _ => ?_
    iterate 5 refine hl_letV' fun _ => ?_
    iterate 2 refine hl_bindV' fun _ => ?_
    refine hl_letV_eq' fun fTag hfTag => ?_
    have hTagI : TagIdealEq I0 fTag := by subst hfTag; simpa [TagIdealEq, v, Expr.eval] using hhstI
    exact hl_ret_some_prep I0 _ _
      ⟨by simpa [v, Expr.eval] using hhstI, by simpa [v, Expr.eval] using hTagI⟩
  · rw [ite_eq_left rfl]
    refine hl_caseOptV' (hNone _) fun _ => hl_letV' fun _ => hl_ite' (hNone _) ?_
    iterate 2 refine hl_bindV' fun _ => ?_
    refine hl_ite' (hNone _) (hl_bindV' fun _ => hl_caseOptV' (hNone _) fun _ => hl_letV' fun _ => ?_)
    refine hl_letV_eq' fun hstDec hhst => ?_
    have hhstI : hstDec.2.2.2 = I0 := by
      simpa [ahsUpd, ahsMk, ahsIdealSessions, v, Expr.eval, I0] using congrArg (fun q => q.2.2.2) hhst
    iterate 4 refine hl_bindV' fun _ => ?_
    refine hl_letV' fun _ => ?_
    iterate 2 refine hl_bindV' fun _ => ?_
    iterate 5 refine hl_letV' fun _ => ?_
    iterate 2 refine hl_bindV' fun _ => ?_
    refine hl_letV_eq' fun fTag hfTag => ?_
    have hTagI : TagIdealEq I0 fTag := by subst hfTag; simpa [TagIdealEq, v, Expr.eval] using hhstI
    exact hl_ret_some_prep I0 _ _
      ⟨by simpa [v, Expr.eval] using hhstI, by simpa [v, Expr.eval] using hTagI⟩

theorem finishAuthRecvMkC_idealS (S : Setup) (K : ℕ) {I0 : IdealList}
    {Γ₁ Γ₂ Δ : List PT}
    (msg : Var Γ₁ preKeyMsgTy) (prep : Var Γ₂ preparedAuthRecvTy)
    (drKey : Expr pqxdhOps Δ drKeyTy) (rk1 ck1_1 : Expr pqxdhOps Δ (B 32))
    (rc' : Expr pqxdhOps Δ .nat) (cache' : Expr pqxdhOps Δ authMkSaltCacheTy)
    (mks : Expr pqxdhOps Δ msgKeysTy) [Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] (ρ : Env Δ)
    (hPrep : PrepIdealEq I0 (ρ.get (h₂.wk prep))) :
    HoldsOnLeaves (fun rsf => rsf.2.1.2.2.2 = I0)
      ((finishAuthRecvMkC S K msg prep drKey rk1 ck1_1 rc' cache' mks).eval ρ) := by
  unfold finishAuthRecvMkC
  iterate 8 refine hl_letV' fun _ => ?_
  refine hl_letV_eq' fun fTag hfTag => ?_
  have hTag : TagIdealEq I0 fTag := by
    have : fTag = (ρ.get (h₂.wk prep)).2.2.2.2.2.2.2.2.2 := by
      simpa [parFinishTag, v, Expr.eval] using hfTag
    rw [this]; exact hPrep.2
  refine hl_letV' fun _ => hl_bindV' fun _ => hl_letV' fun _ =>
    hl_bindV_leaves (recvFinishTagRunC_idealS S K _ _ _ hTag) fun _ hout => HoldsOnLeaves.pure hout

/-- Leaf predicate for `authMkRecvPreKB`: finished leaves preserve `I0`, paused leaves carry a
recv continuation whose `prep` has ideal sessions `I0`. -/
def MkRecvPreLeafOk (I0 : IdealList) : prfMkStepPreTy.denote → Prop
  | .inl rc => rc.2.2.2.2.1.2.2.2 = I0
  | .inr sc => ∃ y, sc.2 = .inr y ∧ PrepIdealEq I0 y.2.2.2.2.1

private theorem hl_ret_mkRecv_slots {Γ : List PT} {I0 : IdealList}
    (r : Expr pqxdhOps Γ authRespTy)
    (secb : Expr pqxdhOps Γ .bool) (idx : Expr pqxdhOps Γ .nat) (sc : Expr pqxdhOps Γ .bool)
    (hst : Expr pqxdhOps Γ authHybridStateTy) (rc : Expr pqxdhOps Γ .nat)
    (ca : Expr pqxdhOps Γ authMkSaltCacheTy) (ss : Expr pqxdhOps Γ authSlotStateTy)
    (ρ : Env Γ) (h : (hst.eval ρ).2.2.2 = I0) :
    HoldsOnLeaves (MkRecvPreLeafOk I0)
      ((Comp.ret (I := pqPrimIface)
        (.inl (.pair r (mkcMk secb idx sc (ahsfMkSlots hst rc ca ss))))).eval ρ) :=
  HoldsOnLeaves.pure h

private theorem hl_ret_mkRecv_updSlots {Γ : List PT} {I0 : IdealList}
    (r : Expr pqxdhOps Γ authRespTy)
    (secb : Expr pqxdhOps Γ .bool) (idx : Expr pqxdhOps Γ .nat) (sc : Expr pqxdhOps Γ .bool)
    (fhst : Expr pqxdhOps Γ authHybridStateFixedTy) (ss : Expr pqxdhOps Γ authSlotStateTy)
    (ρ : Env Γ) (h : (fhst.eval ρ).1.2.2.2 = I0) :
    HoldsOnLeaves (MkRecvPreLeafOk I0)
      ((Comp.ret (I := pqPrimIface)
        (.inl (.pair r (mkcMk secb idx sc (ahsfUpdSlots fhst (slots := ss)))))).eval ρ) :=
  HoldsOnLeaves.pure h

theorem finishRecvUnmatchedMkPreC_idealS (S : Setup) (K : ℕ) {I0 : IdealList}
    {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (core : Var Γ₁ prfMkCoreTy) (msg : Var Γ₂ preKeyMsgTy) (prep : Var Γ₃ preparedAuthRecvTy)
    (drKey : Expr pqxdhOps Δ drKeyTy) (rk1 : Expr pqxdhOps Δ (B 32))
    (spqrSalt? : Expr pqxdhOps Δ (.opt (B 32))) (rSlot rc' : Expr pqxdhOps Δ .nat)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [h₃ : Ext Γ₃ Δ] (ρ : Env Δ)
    (hPrep : PrepIdealEq I0 (ρ.get (h₃.wk prep))) :
    HoldsOnLeaves (MkRecvPreLeafOk I0)
      ((finishRecvUnmatchedMkPreC S K core msg prep drKey rk1 spqrSalt? rSlot rc').eval ρ) := by
  unfold finishRecvUnmatchedMkPreC
  repeat' first
    | (with_reducible refine hl_bindV_leaves ?_ fun _ hres => hl_ret_mkRecv_updSlots _ _ _ _ _ _ _ hres
       focus (exact finishAuthRecvMkC_idealS S K _ _ _ _ _ _ _ _ _ hPrep))
    | with_reducible refine hl_letV' fun _ => ?_
    | with_reducible refine hl_bindV' fun _ => ?_
    | with_reducible refine hl_ite' ?_ ?_
  refine hl_ret' ?_
  dsimp only [MkRecvPreLeafOk, v, Expr.eval, ext_step_wk, ext_refl_wk, env_get_succ, env_get_zero]
  exact ⟨_, rfl, hPrep⟩

theorem authMkRecvPreKB_idealS (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List PT}
    (core : Var Γ₁ prfMkCoreTy) (x : Var Γ₂ recvQTy)
    [h₁ : Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env Δ) :
    HoldsOnLeaves (MkRecvPreLeafOk (ρ.get (h₁.wk core)).2.2.2.1.2.2.2)
      ((AuthCoreKArmsBase.authMkRecvPreKB S K_on K_ro opk core x).eval ρ) := by
  let I0 := (ρ.get (h₁.wk core)).2.2.2.1.2.2.2
  change HoldsOnLeaves (MkRecvPreLeafOk I0) _
  unfold AuthCoreKArmsBase.authMkRecvPreKB
  iterate 3 refine hl_letV' fun _ => ?_
  refine hl_letV_eq' fun fhst hfhst => ?_
  have hfhstI : fhst.1.2.2.2 = I0 := by
    simpa [mkcFhst, v, Expr.eval, I0] using congrArg (fun q => q.1.2.2.2) hfhst
  refine hl_letV' fun _ => hl_letV_eq' fun hst hhst => ?_
  have hhstI : hst.2.2.2 = I0 := by
    have : hst = fhst.1 := by simpa [ahsfHybrid, v, Expr.eval] using hhst
    rw [this]; exact hfhstI
  iterate 4 refine hl_letV' fun _ => ?_
  refine hl_bindV_leaves (prepareAuthHybridRecvC_idealS S K_on opk _ _ _) fun prep? hprep? => ?_
  refine hl_caseOptV_eq
    (fun _ => hl_ret' (by simpa [MkRecvPreLeafOk, mkcMk, ahsfUpd, ahsfMkSlots, ahsfHybrid, v, Expr.eval] using hfhstI))
    fun prep hp => ?_
  have hPrep : PrepIdealEq I0 prep := by
    simpa [hhstI] using hprep? prep (by simpa [v, Expr.eval] using hp)
  refine hl_letV' fun _ => hl_letV_eq' fun fTag hfTag => ?_
  have hTag : TagIdealEq I0 fTag := by
    have : fTag = prep.2.2.2.2.2.2.2.2.2 := by simpa [parFinishTag, v, Expr.eval] using hfTag
    rw [this]; exact hPrep.2
  refine hl_letV' fun _ => hl_ite' ?_ ?_
  · refine hl_caseOptV' ?_ fun _ => ?_
    · iterate 3 refine hl_bindV' fun _ => ?_
      refine hl_caseOptV'
        (hl_bindV_leaves (recvFinishTagRunC_idealS S K_on _ _ _ hTag) fun _ hout => hl_ret_mkRecv_slots _ _ _ _ _ _ _ _ _ hout)
        fun _ => hl_letV' fun _ => hl_letV' fun _ => finishRecvUnmatchedMkPreC_idealS S K_on _ _ _ _ _ _ _ _ _ hPrep
    · refine hl_ite' ?_ ?_
      · refine hl_bindV' fun _ => hl_caseOptV'
          (hl_bindV_leaves (recvFinishTagRunC_idealS S K_on _ _ _ hTag) fun _ hout => hl_ret_mkRecv_slots _ _ _ _ _ _ _ _ _ hout)
          fun _ => ?_
        iterate 3 refine hl_letV' fun _ => ?_
        refine hl_ite'
          (hl_ite'
            (hl_bindV_leaves (finishAuthRecvMkC_idealS S K_on _ _ _ _ _ _ _ _ _ hPrep) fun _ hres => hl_ret_mkRecv_updSlots _ _ _ _ _ _ _ hres)
            (hl_caseOptV'
              (hl_ret' (by dsimp only [MkRecvPreLeafOk, v, Expr.eval, ext_step_wk, ext_refl_wk, env_get_succ, env_get_zero]; exact ⟨_, rfl, hPrep⟩))
              fun _ => hl_bindV_leaves (finishAuthRecvMkC_idealS S K_on _ _ _ _ _ _ _ _ _ hPrep) fun _ hres => hl_ret_mkRecv_updSlots _ _ _ _ _ _ _ hres))
          (hl_ite'
            (hl_ite'
              (hl_bindV_leaves (finishAuthRecvMkC_idealS S K_on _ _ _ _ _ _ _ _ _ hPrep) fun _ hres => hl_ret_mkRecv_updSlots _ _ _ _ _ _ _ hres)
              (hl_caseOptV'
                (hl_bindV' fun _ => hl_letV' fun _ => hl_bindV_leaves
                    (finishAuthRecvMkC_idealS S K_on _ _ _ _ _ _ _ _ _ hPrep) fun _ hres => hl_ret_mkRecv_updSlots _ _ _ _ _ _ _ hres)
                fun _ => hl_bindV_leaves (finishAuthRecvMkC_idealS S K_on _ _ _ _ _ _ _ _ _ hPrep) fun _ hres => hl_ret_mkRecv_updSlots _ _ _ _ _ _ _ hres))
            (hl_bindV' fun _ => hl_bindV_leaves
                (finishAuthRecvMkC_idealS S K_on _ _ _ _ _ _ _ _ _ hPrep) fun _ hres => hl_ret_mkRecv_updSlots _ _ _ _ _ _ _ hres))
      · iterate 2 refine hl_bindV' fun _ => ?_
        refine hl_caseOptV'
          (hl_bindV_leaves (recvFinishTagRunC_idealS S K_on _ _ _ hTag) fun _ hout => hl_ret_mkRecv_slots _ _ _ _ _ _ _ _ _ hout)
          fun _ => hl_letV' fun _ => hl_letV' fun _ => finishRecvUnmatchedMkPreC_idealS S K_on _ _ _ _ _ _ _ _ _ hPrep
  · refine hl_bindV' fun _ => hl_letV' fun _ => hl_letV' fun _ => hl_bindV' fun _ => ?_
    iterate 3 refine hl_letV' fun _ => ?_
    iterate 3 refine hl_bindV' fun _ => ?_
    refine hl_caseOptV'
      (hl_bindV_leaves (recvFinishTagRunC_idealS S K_on _ _ _ hTag) fun _ hout => hl_ret_mkRecv_slots _ _ _ _ _ _ _ _ _ hout)
      fun _ => hl_bindV' fun _ => hl_letV' fun _ => hl_bindV' fun _ => hl_letV' fun _ =>
        hl_bindV_leaves (recvFinishTagRunC_idealS S K_on _ _ _ hTag) fun _ hout => hl_ret_mkRecv_slots _ _ _ _ _ _ _ _ _ hout

theorem prfMkStepPostC_recv_idealS (S : Setup) (K : ℕ) {I0 : IdealList}
    {Γ₁ Γ₂ Δ : List PT}
    (cont : Var Γ₁ prfMkChalContTy) (mk : Var Γ₂ msgKeysTy)
    [h₁ : Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env Δ)
    (y : _) (hc : ρ.get (h₁.wk cont) = .inr y) (hPrep : PrepIdealEq I0 y.2.2.2.2.1) :
    HoldsOnLeaves (fun post => post.2.2.2.2.1.2.2.2 = I0)
      ((prfMkStepPostC S K cont mk).eval ρ) := by
  unfold prfMkStepPostC
  refine hl_caseSumV_eq (fun s hs => ?_) (fun r hr => ?_)
  · have hs' : ρ.get (h₁.wk cont) = .inl s := by simpa [v, Expr.eval] using hs
    rw [hc] at hs'; cases hs'
  · have hr' : y = r := Sum.inr.inj (hc.symm.trans (by simpa [v, Expr.eval] using hr))
    subst hr'
    iterate 4 refine hl_letV' fun _ => ?_
    refine hl_letV_eq' fun prep hprepEq => ?_
    have hp : PrepIdealEq I0 prep := by
      have : prep = y.2.2.2.2.1 := by simpa [v, Expr.eval] using hprepEq
      rw [this]; exact hPrep
    iterate 8 refine hl_letV' fun _ => ?_
    exact hl_bindV_leaves (finishAuthRecvMkC_idealS S K _ _ _ _ _ _ _ _ _ hp) fun _ hres =>
      HoldsOnLeaves.pure hres

/-- Leaf predicate for `authMkSendPreKB`: paused leaves carry a send continuation whose `fhst`
has ideal sessions `I0` (finished `.inl` leaves already carry their own recomputed shadow). -/
def MkSendPreLeafOk (I0 : IdealList) : prfMkStepPreTy.denote → Prop
  | .inl _ => True
  | .inr sc => ∃ s, sc.2 = .inl s ∧ s.2.2.1.1.2.2.2 = I0

private theorem hl_ret_mkSend_inl {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ : List PT} (I0 : IdealList)
    (e : Expr pqxdhOps Γ (.prod authRespTy prfMkCoreTy)) (ρ : Env Γ) :
    HoldsOnLeaves (MkSendPreLeafOk I0)
      ((Comp.ret (.inl e) : Comp pqxdhOps I Γ prfMkStepPreTy).eval ρ) :=
  HoldsOnLeaves.pure trivial

theorem authMkSendPreKB_idealS (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List PT}
    (core : Var Γ₁ prfMkCoreTy) (x : Var Γ₂ sendQTy)
    [h₁ : Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env Δ) :
    HoldsOnLeaves (MkSendPreLeafOk (ρ.get (h₁.wk core)).2.2.2.1.2.2.2)
      ((AuthCoreKArmsBase.authMkSendPreKB S K_on K_ro opk core x).eval ρ) := by
  let I0 := (ρ.get (h₁.wk core)).2.2.2.1.2.2.2
  change HoldsOnLeaves (MkSendPreLeafOk I0) _
  unfold AuthCoreKArmsBase.authMkSendPreKB
  iterate 3 refine hl_letV' fun _ => ?_
  refine hl_letV_eq' fun fhst hfhst => ?_
  have hfhstI : fhst.1.2.2.2 = I0 := by
    simpa [mkcFhst, v, Expr.eval, I0] using congrArg (fun q => q.1.2.2.2) hfhst
  refine hl_letV' fun _ => hl_letV_eq' fun noneDone hnd => ?_
  have hND : MkSendPreLeafOk I0 noneDone := by subst hnd; trivial
  refine hl_ite' (hl_ret' hND) (hl_letV' fun _ => hl_letV' fun _ => hl_ite' (hl_ret' hND) ?_)
  iterate 4 refine hl_letV' fun _ => ?_
  iterate 2 refine hl_ite' (hl_ret' hND) ?_
  refine hl_caseOptV' (hl_ret' hND) fun _ => hl_letV' fun _ => hl_bindV' fun _ => hl_letV' fun _ =>
    hl_ite' (hl_ret' hND) (hl_letV' fun _ => hl_bindV' fun _ => hl_ite' (hl_ret' hND) ?_)
  iterate 7 refine hl_bindV' fun _ => ?_
  refine hl_ite' (hl_ret' hND) (hl_bindV' fun _ => hl_caseOptV' (hl_ret' hND) fun _ => ?_)
  iterate 2 refine hl_letV' fun _ => ?_
  iterate 3 refine hl_bindV' fun _ => ?_
  iterate 3 refine hl_letV' fun _ => ?_
  refine hl_ite' ?_ (by
    iterate 4 refine hl_bindV' fun _ => ?_
    refine hl_letV' fun _ => hl_bindV' fun _ => hl_letV' fun _ => hl_letV' fun _ =>
      hl_bindV' fun _ => hl_bindV' fun _ => ?_
    iterate 3 refine hl_letV' fun _ => ?_
    iterate 3 refine hl_bindV' fun _ => ?_
    refine hl_caseOptV' (hl_ret' hND) fun _ => hl_letV' fun _ => hl_letV' fun _ =>
      hl_bindV' fun _ => hl_letV' fun _ => hl_bindV' fun _ => hl_bindV' fun _ => hl_ret_mkSend_inl I0 _ _)
  iterate 3 refine hl_bindV' fun _ => ?_
  refine hl_caseOptV' (hl_ret' hND) fun _ => ?_
  iterate 4 refine hl_letV' fun _ => ?_
  refine hl_letV_eq' fun fhst' hfhst' => ?_
  have hfhst'I : fhst'.1.2.2.2 = I0 := by
    simpa [ahsfUpdSlots, ahsfMkSlots, ahsfHybrid, v, Expr.eval, hfhstI] using
      congrArg (fun q => q.1.2.2.2) hfhst'
  refine hl_ite' ?_ (hl_ite'
    (hl_bindV' fun _ => hl_bindV' fun _ => hl_bindV' fun _ => hl_ret_mkSend_inl I0 _ _)
    (hl_bindV' fun _ => hl_bindV' fun _ => hl_bindV' fun _ => hl_bindV' fun _ => hl_ret_mkSend_inl I0 _ _))
  refine hl_bindV' fun _ => hl_ret' ?_
  dsimp only [MkSendPreLeafOk, v, Expr.eval, ext_step_wk, ext_refl_wk, env_get_succ, env_get_zero]
  exact ⟨_, rfl, hfhst'I⟩

end MkLeaves

/-! ## Cross-context evaluation congruence for `PrfMsgKeys` arms -/

section MkCrossCtx

open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (sessionIdTy principalEntryTy keys6Ty)

variable {S : Setup} {K K_on K_ro : ℕ} {opk : Bool}
  {Δ' Δ Γ₁' Γ₁ Γ₂' Γ₂ Γ₃' Γ₃ : List (Ty pqSig)} {ρ' : Env Δ'} {ρ : Env Δ}

theorem finishAuthSendMkC_ce
    {fhst' : Var Γ₁' authHybridStateFixedTy} {fhst : Var Γ₁ authHybridStateFixedTy}
    [Ext Γ₁' Δ'] [Ext Γ₁ Δ]
    {sid' : Expr pqxdhOps Δ' sessionIdTy} {sid : Expr pqxdhOps Δ sessionIdTy}
    {uE' : Expr pqxdhOps Δ' principalEntryTy} {uE : Expr pqxdhOps Δ principalEntryTy}
    {pp' : Expr pqxdhOps Δ' (.opt (.prod .nat principalEntryTy))}
    {pp : Expr pqxdhOps Δ (.opt (.prod .nat principalEntryTy))}
    {isFresh' : Expr pqxdhOps Δ' .bool} {isFresh : Expr pqxdhOps Δ .bool}
    {bu' : Expr pqxdhOps Δ' preKeyBundleTy} {bu : Expr pqxdhOps Δ preKeyBundleTy}
    {m01' : Expr pqxdhOps Δ' (.prod (B authMaxMsgLen) (B authMaxMsgLen))}
    {m01 : Expr pqxdhOps Δ (.prod (B authMaxMsgLen) (B authMaxMsgLen))}
    {keys6' : Expr pqxdhOps Δ' keys6Ty} {keys6 : Expr pqxdhOps Δ keys6Ty}
    {drKey' : Expr pqxdhOps Δ' drKeyTy} {drKey : Expr pqxdhOps Δ drKeyTy}
    {rk1' mkSeed' ck1_1' : Expr pqxdhOps Δ' (B 32)}
    {rk1 mkSeed ck1_1 : Expr pqxdhOps Δ (B 32)}
    {spqrSalt?' : Expr pqxdhOps Δ' (.opt (B 32))} {spqrSalt? : Expr pqxdhOps Δ (.opt (B 32))}
    {pqMsg' : Expr pqxdhOps Δ' (B authMaxWireLen)} {pqMsg : Expr pqxdhOps Δ (B authMaxWireLen)}
    {msgPlain' : Expr pqxdhOps Δ' (B authMaxMsgLen)} {msgPlain : Expr pqxdhOps Δ (B authMaxMsgLen)}
    {mks' : Expr pqxdhOps Δ' msgKeysTy} {mks : Expr pqxdhOps Δ msgKeysTy}
    (hfhst : ρ'.get (Ext.wk fhst') = ρ.get (Ext.wk fhst))
    (hsid : sid'.eval ρ' = sid.eval ρ) (huE : uE'.eval ρ' = uE.eval ρ)
    (hpp : pp'.eval ρ' = pp.eval ρ) (hf : isFresh'.eval ρ' = isFresh.eval ρ)
    (hbu : bu'.eval ρ' = bu.eval ρ) (hm01 : m01'.eval ρ' = m01.eval ρ)
    (hk6 : keys6'.eval ρ' = keys6.eval ρ) (hdr : drKey'.eval ρ' = drKey.eval ρ)
    (hrk : rk1'.eval ρ' = rk1.eval ρ) (hms : mkSeed'.eval ρ' = mkSeed.eval ρ)
    (hck : ck1_1'.eval ρ' = ck1_1.eval ρ) (hsp : spqrSalt?'.eval ρ' = spqrSalt?.eval ρ)
    (hpq : pqMsg'.eval ρ' = pqMsg.eval ρ) (hmp : msgPlain'.eval ρ' = msgPlain.eval ρ)
    (hmks : mks'.eval ρ' = mks.eval ρ) :
    (finishAuthSendMkC S K fhst' sid' uE' pp' isFresh' bu' m01' keys6' drKey' rk1' mkSeed'
      ck1_1' spqrSalt?' pqMsg' msgPlain' mks').eval ρ' =
    (finishAuthSendMkC S K fhst sid uE pp isFresh bu m01 keys6 drKey rk1 mkSeed
      ck1_1 spqrSalt? pqMsg msgPlain mks).eval ρ := by
  ceAuto [findHonestC_ce, isAdvRegC_ce, isGameSpkC_ce, isGameOpkC_ce, koskBundleOkC_ce,
    resolveSigPkC_ce, checkBundleSpkHonIdealC_ce, hkdfRoC_ce, rootRoC_ce, sampAtCkC_ce,
    finishAuthHybridSendC_ce]

theorem finishAuthRecvMkC_ce
    {msg' : Var Γ₁' preKeyMsgTy} {msg : Var Γ₁ preKeyMsgTy}
    {prep' : Var Γ₂' preparedAuthRecvTy} {prep : Var Γ₂ preparedAuthRecvTy}
    [Ext Γ₁' Δ'] [Ext Γ₁ Δ] [Ext Γ₂' Δ'] [Ext Γ₂ Δ]
    {dk' : Expr pqxdhOps Δ' drKeyTy} {dk : Expr pqxdhOps Δ drKeyTy}
    {rk' ck' : Expr pqxdhOps Δ' (B 32)} {rk ck : Expr pqxdhOps Δ (B 32)}
    {rc' : Expr pqxdhOps Δ' .nat} {rc : Expr pqxdhOps Δ .nat}
    {ca' : Expr pqxdhOps Δ' authMkSaltCacheTy} {ca : Expr pqxdhOps Δ authMkSaltCacheTy}
    {mks' : Expr pqxdhOps Δ' msgKeysTy} {mks : Expr pqxdhOps Δ msgKeysTy}
    (hmsg : ρ'.get (Ext.wk msg') = ρ.get (Ext.wk msg))
    (hprep : ρ'.get (Ext.wk prep') = ρ.get (Ext.wk prep))
    (hdk : dk'.eval ρ' = dk.eval ρ) (hrk : rk'.eval ρ' = rk.eval ρ)
    (hck : ck'.eval ρ' = ck.eval ρ) (hrc : rc'.eval ρ' = rc.eval ρ)
    (hca : ca'.eval ρ' = ca.eval ρ) (hmks : mks'.eval ρ' = mks.eval ρ) :
    (finishAuthRecvMkC S K msg' prep' dk' rk' ck' rc' ca' mks').eval ρ' =
      (finishAuthRecvMkC S K msg prep dk rk ck rc ca mks).eval ρ := by
  ceAuto [findHonestC_ce, isAdvRegC_ce, isGameSpkC_ce, isGameOpkC_ce, koskBundleOkC_ce,
    resolveSigPkC_ce, checkBundleSpkHonIdealC_ce, hkdfRoC_ce, rootRoC_ce, sampAtCkC_ce,
    finishAuthHybridSendC_ce, koskSenderOkC_ce, matchSentOPKC_ce, matchSentNoOPKC_ce,
    matchIdealAuthHandshakeC_ce, recvFinishTagRunC_ce]

theorem finishRecvUnmatchedMkPreC_ce
    {core' : Var Γ₁' prfMkCoreTy} {core : Var Γ₁ prfMkCoreTy}
    {msg' : Var Γ₂' preKeyMsgTy} {msg : Var Γ₂ preKeyMsgTy}
    {prep' : Var Γ₃' preparedAuthRecvTy} {prep : Var Γ₃ preparedAuthRecvTy}
    [Ext Γ₁' Δ'] [Ext Γ₁ Δ] [Ext Γ₂' Δ'] [Ext Γ₂ Δ] [Ext Γ₃' Δ'] [Ext Γ₃ Δ]
    {dk' : Expr pqxdhOps Δ' drKeyTy} {dk : Expr pqxdhOps Δ drKeyTy}
    {rk' : Expr pqxdhOps Δ' (B 32)} {rk : Expr pqxdhOps Δ (B 32)}
    {sp' : Expr pqxdhOps Δ' (.opt (B 32))} {sp : Expr pqxdhOps Δ (.opt (B 32))}
    {rs' rc' : Expr pqxdhOps Δ' .nat} {rs rc : Expr pqxdhOps Δ .nat}
    (hcore : ρ'.get (Ext.wk core') = ρ.get (Ext.wk core))
    (hmsg : ρ'.get (Ext.wk msg') = ρ.get (Ext.wk msg))
    (hprep : ρ'.get (Ext.wk prep') = ρ.get (Ext.wk prep))
    (hdk : dk'.eval ρ' = dk.eval ρ) (hrk : rk'.eval ρ' = rk.eval ρ)
    (hsp : sp'.eval ρ' = sp.eval ρ) (hrs : rs'.eval ρ' = rs.eval ρ)
    (hrc : rc'.eval ρ' = rc.eval ρ) :
    (finishRecvUnmatchedMkPreC S K core' msg' prep' dk' rk' sp' rs' rc').eval ρ' =
      (finishRecvUnmatchedMkPreC S K core msg prep dk rk sp rs rc).eval ρ := by
  ceAuto [finishAuthRecvMkC_ce]

theorem prfMkStepPostC_ce
    {cont' : Var Γ₁' prfMkChalContTy} {cont : Var Γ₁ prfMkChalContTy}
    {mk' : Var Γ₂' msgKeysTy} {mk : Var Γ₂ msgKeysTy}
    [Ext Γ₁' Δ'] [Ext Γ₁ Δ] [Ext Γ₂' Δ'] [Ext Γ₂ Δ]
    (hcont : ρ'.get (Ext.wk cont') = ρ.get (Ext.wk cont))
    (hmk : ρ'.get (Ext.wk mk') = ρ.get (Ext.wk mk)) :
    (prfMkStepPostC S K cont' mk').eval ρ' = (prfMkStepPostC S K cont mk).eval ρ := by
  ceAuto [finishAuthSendMkC_ce, finishAuthRecvMkC_ce]

private theorem authMkSendPreKB_false_ce {core' : Var Γ₁' prfMkCoreTy} {core : Var Γ₁ prfMkCoreTy}
    {x' : Var Γ₂' sendQTy} {x : Var Γ₂ sendQTy} [Ext Γ₁' Δ'] [Ext Γ₁ Δ] [Ext Γ₂' Δ'] [Ext Γ₂ Δ]
    (hcore : ρ'.get (Ext.wk core') = ρ.get (Ext.wk core)) (hx : ρ'.get (Ext.wk x') = ρ.get (Ext.wk x)) :
    (AuthCoreKArmsBase.authMkSendPreKB S K_on K_ro false core' x').eval ρ' =
      (AuthCoreKArmsBase.authMkSendPreKB S K_on K_ro false core x).eval ρ := by
  ceAuto [findHonestC_ce, koskBundleOkC_ce, resolveSigPkC_ce, checkBundleSpkHonIdealC_ce,
    hkdfRoC_ce, rootRoC_ce, finishAuthHybridSendC_ce, finishAuthSendMkC_ce]

private theorem authMkSendPreKB_true_ce {core' : Var Γ₁' prfMkCoreTy} {core : Var Γ₁ prfMkCoreTy}
    {x' : Var Γ₂' sendQTy} {x : Var Γ₂ sendQTy} [Ext Γ₁' Δ'] [Ext Γ₁ Δ] [Ext Γ₂' Δ'] [Ext Γ₂ Δ]
    (hcore : ρ'.get (Ext.wk core') = ρ.get (Ext.wk core)) (hx : ρ'.get (Ext.wk x') = ρ.get (Ext.wk x)) :
    (AuthCoreKArmsBase.authMkSendPreKB S K_on K_ro true core' x').eval ρ' =
      (AuthCoreKArmsBase.authMkSendPreKB S K_on K_ro true core x).eval ρ := by
  ceAuto [findHonestC_ce, koskBundleOkC_ce, resolveSigPkC_ce, checkBundleSpkHonIdealC_ce,
    hkdfRoC_ce, rootRoC_ce, finishAuthHybridSendC_ce, finishAuthSendMkC_ce]

theorem authMkSendPreKB_ce
    {core' : Var Γ₁' prfMkCoreTy} {core : Var Γ₁ prfMkCoreTy}
    {x' : Var Γ₂' sendQTy} {x : Var Γ₂ sendQTy}
    [Ext Γ₁' Δ'] [Ext Γ₁ Δ] [Ext Γ₂' Δ'] [Ext Γ₂ Δ]
    (hcore : ρ'.get (Ext.wk core') = ρ.get (Ext.wk core))
    (hx : ρ'.get (Ext.wk x') = ρ.get (Ext.wk x)) :
    (AuthCoreKArmsBase.authMkSendPreKB S K_on K_ro opk core' x').eval ρ' =
      (AuthCoreKArmsBase.authMkSendPreKB S K_on K_ro opk core x).eval ρ := by
  cases opk
  · exact authMkSendPreKB_false_ce hcore hx
  · exact authMkSendPreKB_true_ce hcore hx

private theorem authMkRecvPreKB_false_ce {core' : Var Γ₁' prfMkCoreTy} {core : Var Γ₁ prfMkCoreTy}
    {x' : Var Γ₂' recvQTy} {x : Var Γ₂ recvQTy} [Ext Γ₁' Δ'] [Ext Γ₁ Δ] [Ext Γ₂' Δ'] [Ext Γ₂ Δ]
    (hcore : ρ'.get (Ext.wk core') = ρ.get (Ext.wk core)) (hx : ρ'.get (Ext.wk x') = ρ.get (Ext.wk x)) :
    (AuthCoreKArmsBase.authMkRecvPreKB S K_on K_ro false core' x').eval ρ' =
      (AuthCoreKArmsBase.authMkRecvPreKB S K_on K_ro false core x).eval ρ := by
  ceAuto [prepareAuthHybridRecvC_ce, recvFinishTagRunC_ce, finishRecvUnmatchedMkPreC_ce,
    finishAuthRecvMkC_ce, hkdfRoC_ce, rootRoC_ce]

private theorem authMkRecvPreKB_true_ce {core' : Var Γ₁' prfMkCoreTy} {core : Var Γ₁ prfMkCoreTy}
    {x' : Var Γ₂' recvQTy} {x : Var Γ₂ recvQTy} [Ext Γ₁' Δ'] [Ext Γ₁ Δ] [Ext Γ₂' Δ'] [Ext Γ₂ Δ]
    (hcore : ρ'.get (Ext.wk core') = ρ.get (Ext.wk core)) (hx : ρ'.get (Ext.wk x') = ρ.get (Ext.wk x)) :
    (AuthCoreKArmsBase.authMkRecvPreKB S K_on K_ro true core' x').eval ρ' =
      (AuthCoreKArmsBase.authMkRecvPreKB S K_on K_ro true core x).eval ρ := by
  ceAuto [prepareAuthHybridRecvC_ce, recvFinishTagRunC_ce, finishRecvUnmatchedMkPreC_ce,
    finishAuthRecvMkC_ce, hkdfRoC_ce, rootRoC_ce]

theorem authMkRecvPreKB_ce
    {core' : Var Γ₁' prfMkCoreTy} {core : Var Γ₁ prfMkCoreTy}
    {x' : Var Γ₂' recvQTy} {x : Var Γ₂ recvQTy}
    [Ext Γ₁' Δ'] [Ext Γ₁ Δ] [Ext Γ₂' Δ'] [Ext Γ₂ Δ]
    (hcore : ρ'.get (Ext.wk core') = ρ.get (Ext.wk core))
    (hx : ρ'.get (Ext.wk x') = ρ.get (Ext.wk x)) :
    (AuthCoreKArmsBase.authMkRecvPreKB S K_on K_ro opk core' x').eval ρ' =
      (AuthCoreKArmsBase.authMkRecvPreKB S K_on K_ro opk core x).eval ρ := by
  cases opk
  · exact authMkRecvPreKB_false_ce hcore hx
  · exact authMkRecvPreKB_true_ce hcore hx

end MkCrossCtx

/-! ## Online arms and `ForgetSimUnderPhi` for `prfMsgKeys1KeyKindProgH` -/

section MkProgram

theorem embedVal_pair {a b : Ty pqSig} (p : (Ty.prod a b).denote) :
    embedVal (.prod a b) p = (embedVal a p.1, embedVal b p.2) := rfl

theorem aNone_eval {Γ : List PT} (ρ : Env Γ) :
    (aNone : Expr pqxdhOps Γ authRespTy).eval ρ = (aNone : Expr pqxdhOps [] authRespTy).eval .nil := rfl

theorem comp_ite_eval {ι : Type} {T : OracleSpec ι} {I : _root_.ReductionDsl.Iface pqSig T}
    {Γ : List PT} {τ : PT} (c : Expr pqxdhOps Γ .bool) (t e : Comp pqxdhOps I Γ τ) (ρ : Env Γ) :
    (Comp.ite c t e).eval ρ = if c.eval ρ = true then t.eval ρ else e.eval ρ := rfl

theorem comp_ret_eval {ι : Type} {T : OracleSpec ι} {I : _root_.ReductionDsl.Iface pqSig T}
    {Γ : List PT} {τ : PT} (e : Expr pqxdhOps Γ τ) (ρ : Env Γ) :
    (Comp.ret e : Comp pqxdhOps I Γ τ).eval ρ = pure (e.eval ρ) := rfl

theorem caseSumV_eval {ι : Type} {T : OracleSpec ι} {I : _root_.ReductionDsl.Iface pqSig T}
    {Γ : List PT} {a b c : PT} (e : Expr pqxdhOps Γ (.sum a b))
    (l : Var (a :: Γ) a → Comp pqxdhOps I (a :: Γ) c)
    (r : Var (b :: Γ) b → Comp pqxdhOps I (b :: Γ) c) (ρ : Env Γ) :
    (caseSumV e l r).eval ρ =
      match e.eval ρ with
      | .inl x => (l .zero).eval (.cons x ρ)
      | .inr y => (r .zero).eval (.cons y ρ) := by
  simp only [caseSumV, Comp.eval]
  cases e.eval ρ <;> rfl

private theorem queryDeriveMk_eval_canon {Γ : List PT}
    (e : Expr pqxdhOps Γ (.opt (B 32))) (ρ : Env Γ) (x : (Ty.opt (B 32)).denote)
    (hx : e.eval ρ = x) :
    (queryDeriveMk e).eval ρ =
      (queryDeriveMk (.var .zero : Expr pqxdhOps [.opt (B 32)] (.opt (B 32)))).eval
        (.cons x .nil) := by
  unfold queryDeriveMk
  dsimp only [Comp.eval, Expr.eval, Env.get]
  subst hx
  rfl

theorem queryDeriveMk_ce {Γ₁ Γ₂ : List PT}
    (e₁ : Expr pqxdhOps Γ₁ (.opt (B 32))) (ρ₁ : Env Γ₁)
    (e₂ : Expr pqxdhOps Γ₂ (.opt (B 32))) (ρ₂ : Env Γ₂)
    (h : e₁.eval ρ₁ = e₂.eval ρ₂) :
    (queryDeriveMk e₁).eval ρ₁ = (queryDeriveMk e₂).eval ρ₂ :=
  (queryDeriveMk_eval_canon e₁ ρ₁ _ rfl).trans (queryDeriveMk_eval_canon e₂ ρ₂ _ h.symm).symm

theorem bind_eq_bind_support {ι : Type} {T : OracleSpec.{0, 0} ι} {α β : Type}
    {x₁ x₂ : OracleComp T α} {f₁ f₂ : α → OracleComp T β}
    (hx : x₁ = x₂) (hf : ∀ a ∈ support x₂, f₁ a = f₂ a) :
    (x₁ >>= f₁) = (x₂ >>= f₂) := by
  subst hx
  exact bind_congr_support x₁ f₁ f₂ hf

theorem embedVal_fst {a b : Ty pqSig} (x : (Ty.prod a b).denote) :
    (embedVal (.prod a b) x).1 = embedVal a x.1 := rfl

theorem embedVal_snd {a b : Ty pqSig} (x : (Ty.prod a b).denote) :
    (embedVal (.prod a b) x).2 = embedVal b x.2 := rfl

private theorem mkRebuildE_H_eq {Γ : List (Ty pqAtomicSig)}
    (sE : Expr pqAtomicOps Γ (embedTy prfMkStTy))
    (fsE : Expr pqAtomicOps Γ authFixedShadowStTy) :
    AuthCoreKArmsH.mkRebuildE sE fsE = AuthCoreKArms.mkRebuildE sE fsE := rfl

private theorem mkBaseArmC_H_eq (S : Setup) {arg : Ty pqSig}
    (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authHybridStateFixedTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSF)
    {Γ : List (Ty pqAtomicSig)} :
    AuthCoreKArmsH.mkBaseArmC S step (Γ := Γ) = AuthCoreKArms.mkBaseArmC S step (Γ := Γ) := rfl

theorem projVal_pair {a b : Ty pqSig} (x : (embedTy (.prod a b)).denote) :
    projVal (.prod a b) x = (projVal a x.1, projVal b x.2) := rfl

theorem embedVal_inl {a b : Ty pqSig} (x : a.denote) :
    embedVal (.sum a b) (.inl x) = .inl (embedVal a x) := rfl

theorem embedVal_inr {a b : Ty pqSig} (x : b.denote) :
    embedVal (.sum a b) (.inr x) = .inr (embedVal b x) := rfl

/-- Ideal sessions stored in the atomic non-shadow state `(embedTy prfMkStTy × roBothAvlTy)`. -/
@[expose] def mkIdealS (sR : (Ty.prod (embedTy prfMkStTy) roBothAvlTy).denote) :
    (Ty.list idealAuthSessionTy : Ty pqSig).denote :=
  (projVal authHybridStateFixedTy sR.1.2.2.2.2).1.2.2.2

/-- Ideal sessions of the `prfMkStTy` output of an online pre-step. -/
@[expose] def mkOutIdealS
    (tv : (embedTy (.prod authRespTy prfMkStTy)).denote) :
    (Ty.list idealAuthSessionTy : Ty pqSig).denote :=
  (projVal authHybridStateFixedTy tv.2.2.2.2.2).1.2.2.2

/-- Shadow invariant on the hoisted `PrfMsgKeys` state. -/
@[expose] def MkElimInv (P : Primitives)
    (s' : (Ty.prod (.prod (embedTy prfMkStTy) roBothAvlTy) shA).denote) : Prop :=
  ShElimInv P (projVal idealShadowTy s'.2) (mkIdealS s'.1)

private theorem mkIdealS_eq_projVal (sR : (Ty.prod (embedTy prfMkStTy) roBothAvlTy).denote) :
    mkIdealS sR = (projVal prfMkStTy sR.1).2.2.2.2.1.2.2.2 := rfl

private theorem mkOutIdealS_embedVal (r : (Ty.prod authRespTy prfMkStTy).denote) :
    mkOutIdealS (embedVal (.prod authRespTy prfMkStTy) r) = r.2.2.2.2.2.1.2.2.2 := by
  change (projVal authHybridStateFixedTy (embedVal authHybridStateFixedTy r.2.2.2.2.2)).1.2.2.2 = _
  rw [projVal_embedVal]

private theorem mkBaseArmC_idealS (S : Setup) {arg : Ty pqSig}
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
    (sR : (Ty.prod (embedTy prfMkStTy) roBothAvlTy).denote)
    (qv : ((authCodec S).Q).denote) :
    ∀ p ∈ support ((AuthCoreKArms.mkBaseArmC S step).eval (.cons xv (.cons sR (.cons qv .nil)))),
      mkIdealS p.2 = mkIdealS sR := by
  intro p hp
  unfold AuthCoreKArms.mkBaseArmC at hp
  change p ∈ support (_ >>= _) at hp
  rw [mem_support_bind_iff] at hp
  obtain ⟨rsfE, hrsfE, hp2⟩ := hp
  rw [liftPrfMk1_eval, support_map, Set.mem_image] at hrsfE
  obtain ⟨rsf, hrsfL, rfl⟩ := hrsfE
  dsimp only [evalPrfMk1, Expr.v0, Expr.v1, Expr.eval, Env.get] at hrsfL
  rw [projVal_pair (a := authHybridStateFixedTy) (b := arg)] at hrsfL
  obtain ⟨rsf0, hrsf, hEq⟩ := mem_support_liftPrimComp _ _ rsf hrsfL
  subst hEq
  simp only [letV_eval, Expr.eval, Env.get] at hrsf
  change p ∈ support (pure _) at hp2
  rw [mem_support_pure_iff] at hp2
  subst hp2
  dsimp only [mkIdealS, AuthCoreKArms.mkRebuildE, Expr.eval, Env.get, Expr.v0, Expr.v2]
  change (projVal authHybridStateFixedTy (embedVal authHybridStateFixedTy rsf0.2)).1.2.2.2 = _
  rw [projVal_embedVal]
  exact hStep (projVal authHybridStateFixedTy sR.1.2.2.2.2) (projVal arg xv) rsf0 hrsf

theorem bind_ret_pair_snd_fst {ι : Type} {T : OracleSpec.{0, 0} ι}
    {I : Iface pqAtomicSig T} (φ : QueryImpl T (OracleComp T))
    {R t σ X Q : Ty pqAtomicSig}
    (sync : Comp pqAtomicOps I [.prod R t, X, .prod t σ, Q] σ)
    (tv : (Ty.prod R t).denote) (xv : X.denote) (sR : (Ty.prod t σ).denote) (qv : Q.denote)
    (q : R.denote × (Ty.prod t σ).denote)
    (hq : q ∈ support (simulateQ φ
      ((Comp.bind sync (.ret (.pair (.fst .v1) (.pair (.snd .v1) .v0)))).eval
        (.cons tv (.cons xv (.cons sR (.cons qv .nil))))))) :
    q.2.1 = tv.2 := by
  have hq0 := mem_support_simulateQ φ _ hq
  change q ∈ support (sync.eval _ >>= fun u => pure (tv.1, (tv.2, u))) at hq0
  rw [mem_support_bind_iff] at hq0
  obtain ⟨_, _, hq1⟩ := hq0
  rw [mem_support_pure_iff] at hq1
  subst hq1
  rfl

theorem mem_support_bind_ret {ι : Type} {T : OracleSpec.{0, 0} ι}
    {I : Iface pqAtomicSig T} {Γ : List (Ty pqAtomicSig)} {τ β : Ty pqAtomicSig}
    (m : Comp pqAtomicOps I Γ τ) (e : Expr pqAtomicOps (τ :: Γ) β)
    (ρ : Env Γ) (p : β.denote)
    (hp : p ∈ support ((Comp.bind m (.ret e)).eval ρ)) :
    ∃ x ∈ support (m.eval ρ), p = e.eval (.cons x ρ) := by
  change p ∈ support (m.eval ρ >>= fun x => pure (e.eval (.cons x ρ))) at hp
  rw [mem_support_bind_iff] at hp
  obtain ⟨x, hx, hp2⟩ := hp
  rw [mem_support_pure_iff] at hp2
  exact ⟨x, hx, hp2⟩

private abbrev φMk (P : Primitives) :=
  primElimL _root_.SignalPqxdh.Costed.msgKeyPrfOracle.spec P

local macro "simp_ckx" : tactic => `(tactic|
  simp only [v, Expr.eval, Env.get, ckx_step_wk, ckx_refl_wk, ckx_get_succ, ckx_get_zero])

set_option linter.unusedSimpArgs false in
private theorem mkSendOnline_pre_elim (S : Setup) (F : AuthKindFuels) (P : Primitives) (opk : Bool)
    (xv : (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sendQTy).denote)
    (sR : (Ty.prod (embedTy prfMkStTy) roBothAvlTy).denote)
    (shv : shA.denote) (qv : ((authCodec S).Q).denote) (hInv : MkElimInv P (sR, shv)) :
    simulateQ (φMk P)
      ((AuthCoreKArmsH.liftPrfMk1
        (letV (.fst (.fst (.var .zero))) fun s => letV (.snd (.fst (.var (.succ .zero)))) fun x =>
         letV (.snd (.var (.succ (.succ .zero)))) fun sh => letV (.fst (v s)) fun _bud =>
         letV (.snd (v s)) fun core =>
         bindV (liftPrimComp (AuthCoreKArmsH.authMkSendPreKB S F.K_on F.K_ro opk core x sh)) fun preSh =>
         letV (.fst (v preSh)) fun _pre => letV (.snd (v preSh)) fun _sh1 =>
         AuthCoreKArmsH.mkPostRunC S F.K_on (.succ (.succ (.succ (.succ .zero))))
           (.succ (.succ (.succ .zero))) (.succ .zero) .zero)
        (.pair (.pair (.fst .v1) .v0) .v2)).eval (.cons xv (.cons sR (.cons shv (.cons qv .nil))))) =
      (fun tv => (tv, embedVal idealShadowTy (shOf P (mkOutIdealS tv)))) <$>
        simulateQ (φMk P)
          ((AuthCoreKArms.liftPrfMk1
            (letV (.fst (.var .zero)) fun s => letV (.snd (.var (.succ .zero))) fun x =>
             letV (.fst (v s)) fun _bud => letV (.snd (v s)) fun core =>
             bindV (liftPrimComp (AuthCoreKArms.authMkSendPreKB S F.K_on F.K_ro opk core x)) fun _pre =>
             AuthCoreKArms.mkPostRunC S F.K_on (.succ (.succ .zero)) (.succ .zero) .zero)
            (.pair (.fst .v1) .v0)).eval (.cons xv (.cons sR (.cons qv .nil)))) := by
  rw [liftPrfMk1H_eval, liftPrfMk1_eval, simulateQ_map, simulateQ_map,
    simulateQ_evalPrfMk1, simulateQ_evalPrfMk1, toCostedMk_map, toCostedMk_map, toCostedMk_map, Functor.map_map]
  apply congrArg toCostedMk
  simp only [Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get,
    AuthCoreKArmsH.authMkSendPreKB, AuthCoreKArms.authMkSendPreKB]
  rw [projVal_pair (a := .prod prfMkStTy sendQTy) (b := idealShadowTy),
    projVal_pair (a := prfMkStTy) (b := sendQTy)]
  simp only [letV_eval, bindV_eval, v, Expr.eval, ckx_step_wk, ckx_refl_wk,
    ckx_get_succ, ckx_get_zero, simulateQ_bind, map_bind]
  rw [simulateQ_liftPrimComp P (AuthCoreKArmsBaseH.authMkSendPreKB S F.K_on F.K_ro opk _ _ _),
    simulateQ_liftPrimComp P (AuthCoreKArmsBase.authMkSendPreKB S F.K_on F.K_ro opk _ _)]
  have hI0 : ShElimInv P (projVal idealShadowTy shv) (projVal prfMkStTy sR.1).2.2.2.2.1.2.2.2 := by
    simpa only [MkElimInv, mkIdealS_eq_projVal] using hInv
  rw [authMkSendPre_elim S F.K_on F.K_ro opk P _ _ _ _
      (by simpa only [ahsIdealSessions, ahsfHybrid, mkcFhst, v, Expr.eval,
        ckx_step_wk, ckx_refl_wk, ckx_get_succ, ckx_get_zero] using hI0),
    embedPrim_map, bind_map_left]
  refine bind_eq_bind_support
    (congrArg embedPrim (congrArg (simulateQ (primElim0 P)) (authMkSendPreKB_ce (hcore := rfl) (hx := rfl))))
    fun preVal hPreSupp => ?_
  have hLeaf := AllLeaves_mem_support (allLeaves_of_holdsOnLeaves (authMkSendPreKB_idealS S F.K_on F.K_ro opk _ _ _))
    (mem_support_simulateQ (primElim0 P) _ (mem_support_embedPrim _ _ hPreSupp))
  rcases preVal with ⟨resp, core'⟩ | ⟨salt?, cont⟩
  · simp only [withShMkPre, AuthCoreKArmsH.mkPostRunC, AuthCoreKArms.mkPostRunC,
      caseSumV_eval, comp_ret_eval, v, Expr.eval, Env.get, ckx_step_wk, ckx_refl_wk,
      ckx_get_succ, ckx_get_zero, simulateQ_pure, map_pure, mkOutIdealS_embedVal]; rfl
  · obtain ⟨sCont, hContEq, hContI⟩ := hLeaf
    simp only [Env.get, ckx_step_wk, ckx_refl_wk, ckx_get_succ, ckx_get_zero] at hContI
    simp only [withShMkPre, AuthCoreKArmsH.mkPostRunC, AuthCoreKArms.mkPostRunC,
      caseSumV_eval, comp_ite_eval, comp_ret_eval, letV_eval, bindV_eval, natEq, v, Expr.eval,
      Env.get, ckx_step_wk, ckx_refl_wk, ckx_get_succ, ckx_get_zero]
    by_cases hBud : (projVal prfMkStTy sR.1).1 = 0
    · simp only [hBud, decide_true, ↓reduceIte, aNone_eval, simulateQ_pure, map_pure,
        mkOutIdealS_embedVal, show projVal idealShadowTy shv = shOf P _ from hI0]; rfl
    · simp only [hBud, decide_false, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, map_bind]
      refine bind_eq_bind_support
        (congrArg (simulateQ (primElimL msgKeyPrfOracle.spec P)) (queryDeriveMk_ce _ _ _ _ (by simp_ckx)))
        fun mkVal _ => ?_
      rw [simulateQ_liftPrimComp P (prfMkStepPostHC S F.K_on _ _ _),
        simulateQ_liftPrimComp P (prfMkStepPostC S F.K_on _ _),
        prfMkStepPost_elim_send S F.K_on P _ _ _ _ sCont (by simp_ckx; exact hContEq)
          (by simp_ckx; rw [hContI]; exact hI0),
        embedPrim_map, bind_map_left]
      refine bind_eq_bind_support
        (congrArg embedPrim (congrArg (simulateQ (primElim0 P)) (prfMkStepPostC_ce (hcont := rfl) (hmk := rfl))))
        fun postVal _ => ?_
      simp only [withShM, comp_ret_eval, v, Expr.eval, Env.get, ckx_step_wk, ckx_refl_wk,
        ckx_get_succ, ckx_get_zero, simulateQ_pure, map_pure, mkOutIdealS_embedVal]; rfl

set_option linter.unusedSimpArgs false in
private theorem mkRecvOnline_pre_elim (S : Setup) (F : AuthKindFuels) (P : Primitives) (opk : Bool)
    (xv : (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.recvQTy).denote)
    (sR : (Ty.prod (embedTy prfMkStTy) roBothAvlTy).denote)
    (shv : shA.denote) (qv : ((authCodec S).Q).denote) (hInv : MkElimInv P (sR, shv)) :
    simulateQ (φMk P)
      ((AuthCoreKArmsH.liftPrfMk1
        (letV (.fst (.fst (.var .zero))) fun s => letV (.snd (.fst (.var (.succ .zero)))) fun x =>
         letV (.snd (.var (.succ (.succ .zero)))) fun sh => letV (.fst (v s)) fun _bud =>
         letV (.snd (v s)) fun core =>
         bindV (liftPrimComp
           (bindV (AuthCoreKArmsH.authMkRecvPreKB S F.K_on F.K_ro opk core x sh) fun r =>
             .ret (.pair (v r) (v sh)))) fun preSh =>
         letV (.fst (v preSh)) fun _pre => letV (.snd (v preSh)) fun _sh1 =>
         AuthCoreKArmsH.mkPostRunC S F.K_on (.succ (.succ (.succ (.succ .zero))))
           (.succ (.succ (.succ .zero))) (.succ .zero) .zero)
        (.pair (.pair (.fst .v1) .v0) .v2)).eval (.cons xv (.cons sR (.cons shv (.cons qv .nil))))) =
      (fun tv => (tv, embedVal idealShadowTy (shOf P (mkOutIdealS tv)))) <$>
        simulateQ (φMk P)
          ((AuthCoreKArms.liftPrfMk1
            (letV (.fst (.var .zero)) fun s => letV (.snd (.var (.succ .zero))) fun x =>
             letV (.fst (v s)) fun _bud => letV (.snd (v s)) fun core =>
             bindV (liftPrimComp (AuthCoreKArms.authMkRecvPreKB S F.K_on F.K_ro opk core x)) fun _pre =>
             AuthCoreKArms.mkPostRunC S F.K_on (.succ (.succ .zero)) (.succ .zero) .zero)
            (.pair (.fst .v1) .v0)).eval (.cons xv (.cons sR (.cons qv .nil)))) := by
  rw [liftPrfMk1H_eval, liftPrfMk1_eval, simulateQ_map, simulateQ_map,
    simulateQ_evalPrfMk1, simulateQ_evalPrfMk1, toCostedMk_map, toCostedMk_map, toCostedMk_map, Functor.map_map]
  apply congrArg toCostedMk
  simp only [Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get,
    AuthCoreKArmsH.authMkRecvPreKB, AuthCoreKArms.authMkRecvPreKB]
  rw [projVal_pair (a := .prod prfMkStTy recvQTy) (b := idealShadowTy),
    projVal_pair (a := prfMkStTy) (b := recvQTy)]
  simp only [letV_eval, bindV_eval, v, Expr.eval, ckx_step_wk, ckx_refl_wk,
    ckx_get_succ, ckx_get_zero, simulateQ_bind, map_bind]
  have hI0 : ShElimInv P (projVal idealShadowTy shv) (projVal prfMkStTy sR.1).2.2.2.2.1.2.2.2 := by
    simpa only [MkElimInv, mkIdealS_eq_projVal] using hInv
  have hSh0 : projVal idealShadowTy shv = shOf P (projVal prfMkStTy sR.1).2.2.2.2.1.2.2.2 := hI0
  rw [simulateQ_liftPrimComp P, bindV_eval, simulateQ_bind,
    simulateQ_liftPrimComp P (AuthCoreKArmsBase.authMkRecvPreKB S F.K_on F.K_ro opk _ _),
    authMkRecvPre_elim S F.K_on F.K_ro opk P _ _ _ _
      (by simpa only [ahsIdealSessions, ahsfHybrid, mkcFhst, v, Expr.eval,
        ckx_step_wk, ckx_refl_wk, ckx_get_succ, ckx_get_zero] using hI0)]
  have hBindPure : ∀ {α : Type} (m : OracleComp PrimBaseSpec α) (sh0 : idealShadowTy.denote),
      (m >>= fun x => simulateQ (primElim0 P) (pure (x, sh0))) = (fun r => (r, sh0)) <$> m := by
    intro _ _ _; simp only [simulateQ_pure, map_eq_bind_pure_comp, Function.comp_def]
  simp only [Comp.eval, v, Expr.eval, Env.get, ckx_step_wk, ckx_refl_wk, ckx_get_succ, ckx_get_zero]
  rw [hBindPure, embedPrim_map, bind_map_left]
  refine bind_eq_bind_support
    (congrArg embedPrim (congrArg (simulateQ (primElim0 P)) (authMkRecvPreKB_ce (hcore := rfl) (hx := rfl))))
    fun preVal hPreSupp => ?_
  have hLeaf := AllLeaves_mem_support (allLeaves_of_holdsOnLeaves (authMkRecvPreKB_idealS S F.K_on F.K_ro opk _ _ _))
    (mem_support_simulateQ (primElim0 P) _ (mem_support_embedPrim _ _ hPreSupp))
  rcases preVal with ⟨resp, core'⟩ | ⟨salt?, cont⟩
  · dsimp only [MkRecvPreLeafOk] at hLeaf
    simp only [Env.get, ckx_step_wk, ckx_refl_wk, ckx_get_succ, ckx_get_zero] at hLeaf
    have hSh1 : projVal idealShadowTy shv = shOf P core'.2.2.2.1.2.2.2 := by rw [hLeaf]; exact hSh0
    simp only [AuthCoreKArmsH.mkPostRunC, AuthCoreKArms.mkPostRunC,
      caseSumV_eval, comp_ret_eval, v, Expr.eval, Env.get, ckx_step_wk, ckx_refl_wk,
      ckx_get_succ, ckx_get_zero, simulateQ_pure, map_pure, mkOutIdealS_embedVal, hSh1]; rfl
  · obtain ⟨yCont, hContEq, hContPrep⟩ := hLeaf
    simp only [Env.get, ckx_step_wk, ckx_refl_wk, ckx_get_succ, ckx_get_zero] at hContPrep
    simp only [AuthCoreKArmsH.mkPostRunC, AuthCoreKArms.mkPostRunC,
      caseSumV_eval, comp_ite_eval, comp_ret_eval, letV_eval, bindV_eval, natEq, v, Expr.eval,
      Env.get, ckx_step_wk, ckx_refl_wk, ckx_get_succ, ckx_get_zero]
    by_cases hBud : (projVal prfMkStTy sR.1).1 = 0
    · simp only [hBud, decide_true, ↓reduceIte, aNone_eval, simulateQ_pure, map_pure,
        mkOutIdealS_embedVal, hSh0]; rfl
    · simp only [hBud, decide_false, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, map_bind]
      refine bind_eq_bind_support
        (congrArg (simulateQ (primElimL msgKeyPrfOracle.spec P)) (queryDeriveMk_ce _ _ _ _ (by simp_ckx)))
        fun mkVal _ => ?_
      rw [simulateQ_liftPrimComp P (prfMkStepPostHC S F.K_on _ _ _),
        simulateQ_liftPrimComp P (prfMkStepPostC S F.K_on _ _),
        prfMkStepPost_elim_recv S F.K_on P _ _ _ _ yCont (by simp_ckx; exact hContEq),
        embedPrim_map, bind_map_left]
      refine bind_eq_bind_support
        (congrArg embedPrim (congrArg (simulateQ (primElim0 P)) (prfMkStepPostC_ce (hcont := rfl) (hmk := rfl))))
        fun postVal hPostSupp => ?_
      have hPostI := AllLeaves_mem_support
        (allLeaves_of_holdsOnLeaves (prfMkStepPostC_recv_idealS S F.K_on _ _ _ yCont
          (by simp_ckx; exact hContEq) hContPrep))
        (mem_support_simulateQ (primElim0 P) _ (mem_support_embedPrim _ _ hPostSupp))
      have hSh2 : projVal idealShadowTy shv = shOf P postVal.2.2.2.2.1.2.2.2 := by rw [hPostI]; exact hSh0
      simp only [comp_ret_eval, v, Expr.eval, Env.get, ckx_step_wk, ckx_refl_wk,
        ckx_get_succ, ckx_get_zero, simulateQ_pure, map_pure, mkOutIdealS_embedVal, hSh2]; rfl

private theorem prfMsgKeys1KeyKindProgH_init_sim (S : Setup) (b : QueryBudget) (P : Primitives)
    (x : Unit) :
    simulateQ (φMk P) (Prod.map id Prod.fst <$>
          ((AuthCoreKArmsH.prfMsgKeys1KeyKindProgH S b).init.eval (.cons x .nil))) =
      simulateQ (φMk P) ((AuthCoreKArms.prfMsgKeys1KeyKindProg S b).init.eval (.cons x .nil)) ∧
    ∀ as' ∈ support (simulateQ (φMk P)
        ((AuthCoreKArmsH.prfMsgKeys1KeyKindProgH S b).init.eval (.cons x .nil))),
      MkElimInv P as'.2 := by
  dsimp only [AuthCoreKArmsH.prfMsgKeys1KeyKindProgH, AuthCoreKArms.prfMsgKeys1KeyKindProg]
  refine ⟨?_, ?_⟩
  · rw [shadowInitC_eval, Functor.map_map]
    change simulateQ (φMk P) ((fun p => (p.1, p.2)) <$> (AuthCoreKArms.prfMkKindInitC S b).eval _) = _
    simp only [Prod.mk.eta]; exact congrArg (simulateQ (φMk P)) (id_map _)
  · intro as' has'
    have h0 := mem_support_simulateQ (φMk P) _ has'
    rw [shadowInitC_eval, support_map, Set.mem_image] at h0
    obtain ⟨p, hp, rfl⟩ := h0
    dsimp only [AuthCoreKArmsH.prfMkKindInitC, Comp.eval] at hp
    rw [mem_support_bind_iff] at hp
    obtain ⟨u, hu, hp2⟩ := hp
    have huMap : u ∈ support (embedVal (.prod .unit prfMkStTy) <$>
        (prfMsgKeysInitDslK S b.q_total).eval (.cons () .nil)) := by
      rwa [← mapComp_eval tlPrfMk (prfMsgKeysInitDslK S b.q_total)
        (comp_queries_zero_of_zero (fun _ => rfl) _) (.cons () .nil)]
    rw [support_map, Set.mem_image] at huMap
    obtain ⟨v0, hv0, rfl⟩ := huMap
    simp only [prfMsgKeysInitDslK, bindV_eval, Comp.eval, mem_support_bind_iff, mem_support_pure_iff] at hv0
    rcases hv0 with ⟨_, _, _, _, rfl⟩
    simp only [Expr.eval, Env.get, Expr.v0, mem_support_pure_iff] at hp2; subst hp2
    dsimp only [MkElimInv, ShElimInv, mkIdealS]
    rw [embedVal_snd, embedVal_snd, embedVal_snd, embedVal_snd, embedVal_snd, projVal_embedVal]; rfl

private theorem prfMkHandle_roQuery_idealS (S : Setup) (F : AuthKindFuels) (xv : (PB 192).denote)
    (sR : ((embedTy prfMkStTy).prod roBothAvlTy).denote) (qv : ((authCodec S).Q).denote)
    (p : ((authCodec S).R.prod ((embedTy prfMkStTy).prod roBothAvlTy)).denote)
    (hp : p ∈ support (((roFixedShadowArmC aiPrfMk F.K_cap
        (.pair (.snd (.snd (.snd (.snd (.fst .v1))))) (.snd .v1)) .v0).bind
      (Comp.ret (.pair (.fst .v0) (AuthCoreKArms.mkRebuildE (.fst .v2) (.snd .v0))))).eval
        (.cons xv (.cons sR (.cons qv .nil))))) :
    mkIdealS p.2 = mkIdealS sR := by
  obtain ⟨roOut, hro, rfl⟩ := mem_support_bind_ret _ _ _ p hp
  exact roFixedShadowArmC_idealS aiPrfMk F.K_cap _ _ _ roOut hro

private theorem prfMkHandle_roRootQuery_idealS (S : Setup) (F : AuthKindFuels)
    (xv : ((PB 32).prod (PB 32)).denote)
    (sR : ((embedTy prfMkStTy).prod roBothAvlTy).denote) (qv : ((authCodec S).Q).denote)
    (p : ((authCodec S).R.prod ((embedTy prfMkStTy).prod roBothAvlTy)).denote)
    (hp : p ∈ support (((roRootFixedShadowArmC aiPrfMk F.K_cap
        (.pair (.snd (.snd (.snd (.snd (.fst .v1))))) (.snd .v1)) .v0).bind
      (Comp.ret (.pair (.fst .v0) (AuthCoreKArms.mkRebuildE (.fst .v2) (.snd .v0))))).eval
        (.cons xv (.cons sR (.cons qv .nil))))) :
    mkIdealS p.2 = mkIdealS sR := by
  obtain ⟨roOut, hro, rfl⟩ := mem_support_bind_ret _ _ _ p hp
  exact roRootFixedShadowArmC_idealS aiPrfMk F.K_cap _ _ _ roOut hro

set_option linter.constructorNameAsVariable false in
private theorem prfMkHandle_other (S : Setup) (b : QueryBudget) (P : Primitives)
    (sR : ((embedTy prfMkStTy).prod roBothAvlTy).denote) (shv : idealShadowTy.denote) (t : AuthQuery S)
    (hInv : MkElimInv P (sR, shv)) :
    simulateQ (φMk P) (Prod.map id Prod.fst <$>
          ((AuthCoreKArmsH.prfMsgKeys1KeyKindProgH S b).handle.eval
            (.cons (sR, shv) (.cons ((authCodec S).qenc t) .nil)))) =
      simulateQ (φMk P) ((AuthCoreKArms.prfMsgKeys1KeyKindProg S b).handle.eval
        (.cons sR (.cons ((authCodec S).qenc t) .nil))) ∧
    ∀ rs' ∈ support (simulateQ (φMk P)
        ((AuthCoreKArmsH.prfMsgKeys1KeyKindProgH S b).handle.eval
          (.cons (sR, shv) (.cons ((authCodec S).qenc t) .nil)))),
      MkElimInv P rs'.2 := by
  let F := AuthKindFuels.ofBudget S b
  dsimp only [AuthCoreKArmsH.prfMsgKeys1KeyKindProgH, AuthCoreKArms.prfMsgKeys1KeyKindProg,
    AuthCoreKArmsH.prfMkKindHandleC, AuthCoreKArms.prfMkKindHandleC]
  refine forgetSim_dispatchAuthQ (φMk P) (MkElimInv P) sR shv t
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_
  cases t with
  | sendOPK u i bu m0 m1 =>
    obtain ⟨xv, hD⟩ := dispatchAuthQEval_sendOPK (S := S) u i bu m0 m1; rw [hD, hD]
    dsimp only [MkElimInv, mkIdealS]
    with_reducible
      exact shadowBindC_sync_sendQ S (φMk P) P
        (fun s : (embedTy prfMkStTy).denote => (projVal authHybridStateFixedTy s.2.2.2.2).1.2.2.2)
        _ _ _ xv sR shv _ (mkSendOnline_pre_elim S F P true xv sR shv _ hInv)
  | sendNoOPK u i bu m0 m1 =>
    obtain ⟨xv, hD⟩ := dispatchAuthQEval_sendNoOPK (S := S) u i bu m0 m1; rw [hD, hD]
    dsimp only [MkElimInv, mkIdealS]
    with_reducible
      exact shadowBindC_sync_sendQ S (φMk P) P
        (fun s : (embedTy prfMkStTy).denote => (projVal authHybridStateFixedTy s.2.2.2.2).1.2.2.2)
        _ _ _ xv sR shv _ (mkSendOnline_pre_elim S F P false xv sR shv _ hInv)
  | recvOPK k j o msg =>
    obtain ⟨xv, hD⟩ := dispatchAuthQEval_recvOPK (S := S) k j o msg; rw [hD, hD]
    dsimp only [MkElimInv, mkIdealS]
    with_reducible
      exact shadowBindC_sync_recvQ S (φMk P) P
        (fun s : (embedTy prfMkStTy).denote => (projVal authHybridStateFixedTy s.2.2.2.2).1.2.2.2)
        _ _ _ xv sR shv _ (mkRecvOnline_pre_elim S F P true xv sR shv _ hInv)
  | recvNoOPK k j l msg =>
    obtain ⟨xv, hD⟩ := dispatchAuthQEval_recvNoOPK (S := S) k j l msg; rw [hD, hD]
    dsimp only [MkElimInv, mkIdealS]
    with_reducible
      exact shadowBindC_sync_recvQ S (φMk P) P
        (fun s : (embedTy prfMkStTy).denote => (projVal authHybridStateFixedTy s.2.2.2.2).1.2.2.2)
        _ _ _ xv sR shv _ (mkRecvOnline_pre_elim S F P false xv sR shv _ hInv)
  | initPrin u =>
    obtain ⟨xv, hD⟩ := dispatchAuthQEval_initPrin (S := S) u; rw [hD, hD, mkBaseArmC_H_eq]
    dsimp only [MkElimInv] at hInv ⊢
    with_reducible
      refine shadowArmC_sim (φMk P) P mkIdealS _ xv sR shv _ hInv ?_
    with_reducible
      refine mkBaseArmC_idealS S (fun fhst u => initPrin1KeyFixedKB F fhst u) ?_ xv sR _
    exact fun _ _ _ h => initPrin1KeyFixedKB_idealS F _ _ _ _ h
  | corruptIK u =>
    obtain ⟨xv, hD⟩ := dispatchAuthQEval_corruptIK (S := S) u; rw [hD, hD, mkBaseArmC_H_eq]
    dsimp only [MkElimInv] at hInv ⊢
    with_reducible
      refine shadowArmC_sim (φMk P) P mkIdealS _ xv sR shv _ hInv ?_
    with_reducible
      refine mkBaseArmC_idealS S (fun fhst u => corruptFixedKB F fhst u) ?_ xv sR _
    exact fun _ _ _ h => corruptFixedKB_idealS F _ _ _ _ h
  | genSPK u j =>
    obtain ⟨xv, hD⟩ := dispatchAuthQEval_genSPK (S := S) u j; rw [hD, hD, mkBaseArmC_H_eq]
    dsimp only [MkElimInv] at hInv ⊢
    with_reducible
      refine shadowArmC_sim (φMk P) P mkIdealS _ xv sR shv _ hInv ?_
    with_reducible
      refine mkBaseArmC_idealS S (fun fhst x => genSpkFixedKB F fhst x) ?_ xv sR _
    exact fun _ _ _ h => genSpkFixedKB_idealS F _ _ _ _ h
  | genOPK k j o =>
    obtain ⟨xv, hD⟩ := dispatchAuthQEval_genOPK (S := S) k j o; rw [hD, hD, mkBaseArmC_H_eq]
    dsimp only [MkElimInv] at hInv ⊢
    with_reducible
      refine shadowArmC_sim (φMk P) P mkIdealS _ xv sR shv _ hInv ?_
    with_reducible
      refine mkBaseArmC_idealS S (fun fhst x => genOpkFixedKB F fhst x) ?_ xv sR _
    exact fun _ _ _ h => genOpkFixedKB_idealS F _ _ _ _ h
  | roQuery sec =>
    obtain ⟨xv, hD⟩ := dispatchAuthQEval_roQuery (S := S) sec; rw [hD, hD, mkRebuildE_H_eq]
    dsimp only [MkElimInv] at hInv ⊢
    with_reducible
      refine shadowArmC_sim (φMk P) P mkIdealS _ xv sR shv _ hInv ?_
    exact prfMkHandle_roQuery_idealS S F xv sR _
  | roRootQuery rk dh =>
    obtain ⟨xv, hD⟩ := dispatchAuthQEval_roRootQuery (S := S) rk dh; rw [hD, hD, mkRebuildE_H_eq]
    dsimp only [MkElimInv] at hInv ⊢
    with_reducible
      refine shadowArmC_sim (φMk P) P mkIdealS _ xv sR shv _ hInv ?_
    exact prfMkHandle_roRootQuery_idealS S F xv sR _
  | revealDhSecrets =>
    obtain ⟨xv, hD⟩ := dispatchAuthQEval_revealDhSecrets (S := S); rw [hD, hD]
    dsimp only [MkElimInv] at hInv ⊢
    with_reducible
      refine shadowArmC_sim (φMk P) P mkIdealS _ xv sR shv _ hInv ?_
    intro p hp
    change p ∈ support (pure _) at hp; rw [mem_support_pure_iff] at hp; subst hp; rfl
  | registerKey sk =>
    obtain ⟨xv, hD⟩ := dispatchAuthQEval_registerKey (S := S) sk; rw [hD, hD, mkBaseArmC_H_eq]
    dsimp only [MkElimInv] at hInv ⊢
    with_reducible
      refine shadowArmC_sim (φMk P) P mkIdealS _ xv sR shv _ hInv ?_
    with_reducible
      refine mkBaseArmC_idealS S (fun fhst sk => registerFixedKB fhst sk) ?_ xv sR _
    exact fun _ _ _ h => registerFixedKB_idealS _ _ _ _ h

private theorem prfMsgKeys1KeyKindProgH_forgetSim_aux (S : Setup) (b : QueryBudget) (P : Primitives)
    (x : Unit) :
    ForgetSimUnderPhi (φMk P)
      (AuthCoreKArmsH.prfMsgKeys1KeyKindProgH S b)
      (AuthCoreKArms.prfMsgKeys1KeyKindProg S b)
      Prod.fst (m := 0) (fun _ _ => False) (fun _ => 0) x
      (fun _ s' => MkElimInv P s') where
  hInit := prfMsgKeys1KeyKindProgH_init_sim S b P x
  hFinish := fun _ s' bOut _ _ => by
    rcases s' with ⟨sR, shv⟩
    dsimp only [AuthCoreKArmsH.prfMsgKeys1KeyKindProgH, AuthCoreKArms.prfMsgKeys1KeyKindProg]
    rw [shadowFstC_eval]; rfl
  hHandle := fun _ ⟨sR, shv⟩ t _ _ hInv => prfMkHandle_other S b P sR shv t hInv

/-- **One-stage `ForgetSimUnderPhi` witness** for `prfMsgKeys1KeyKindProgH` over `primElimL`. -/
theorem prfMsgKeys1KeyKindProgH_forgetSim (S : Setup) (b : QueryBudget) (P : Primitives)
    (x : Unit) :
    ForgetSimUnderPhi (primElimL prfMsgKeysSpec P)
      (AuthCoreKArmsH.prfMsgKeys1KeyKindProgH S b)
      (AuthCoreKArms.prfMsgKeys1KeyKindProg S b)
      Prod.fst (m := 0) (fun _ _ => False) (fun _ => 0) x
      (fun _ s' => MkElimInv P s') :=
  prfMsgKeys1KeyKindProgH_forgetSim_aux S b P x

/-- **Program-level `primElimL` equality** for `prfMsgKeys1KeyKindProgH`. -/
theorem prfMsgKeys1KeyKindProgH_elim (S : Setup) (b : QueryBudget) (P : Primitives)
    (A : Unit → OracleComp (unifSpec + authSpec S) Bool) (x : Unit) :
    simulateQ (primElimL prfMsgKeysSpec P)
        ((AuthCoreKArmsH.prfMsgKeys1KeyKindProgH S b).eval A x) =
      simulateQ (primElimL prfMsgKeysSpec P)
        ((AuthCoreKArms.prfMsgKeys1KeyKindProg S b).eval A x) :=
  (prfMsgKeys1KeyKindProgH_forgetSim S b P x).eval_eq (primElimL prfMsgKeysSpec P) A
    fun _ j => j.elim0

/-- **Challenger-level `simulateQ` equality** for any implementation absorbing `primElimL`. -/
theorem prfMsgKeys1KeyKindProgH_simulateQ_eval_eq (S : Setup) (b : QueryBudget) (P : Primitives)
    {mm : Type → Type} [Monad mm] [LawfulMonad mm]
    (impl : QueryImpl (PrimBaseSpec + prfMsgKeysSpec) mm)
    (hAbs : ∀ q, simulateQ impl (primElimL prfMsgKeysSpec P q) = impl q)
    (A : Unit → OracleComp (unifSpec + authSpec S) Bool) (x : Unit) :
    simulateQ impl ((AuthCoreKArmsH.prfMsgKeys1KeyKindProgH S b).eval A x) =
      simulateQ impl ((AuthCoreKArms.prfMsgKeys1KeyKindProg S b).eval A x) :=
  (prfMsgKeys1KeyKindProgH_forgetSim S b P x).simulateQ_eval_eq impl hAbs A fun _ j => j.elim0

/-- `prfMsgKeysExp` agrees when the adversaries agree after `primElimL prfMsgKeysSpec P`. -/
theorem prfMsgKeysExp_congr_primElim (P : Primitives) (A₁ A₂ : PrfMsgKeysAdv)
    (h : simulateQ (primElimL prfMsgKeysSpec P) A₁.run =
      simulateQ (primElimL prfMsgKeysSpec P) A₂.run) :
    prfMsgKeysExp P A₁ = prfMsgKeysExp P A₂ := by
  unfold prfMsgKeysExp
  refine bind_congr fun secb => bind_congr fun mkSeed => ?_
  dsimp only
  rw [← simulateQ_simulateQ_of_absorb (primElimL prfMsgKeysSpec P) _
      (absorb_primBaseImpl_liftTarget_add P _) A₁.run, h,
    simulateQ_simulateQ_of_absorb (primElimL prfMsgKeysSpec P) _
      (absorb_primBaseImpl_liftTarget_add P _) A₂.run]

theorem prfMsgKeys_congr_primElim (P : Primitives) (A₁ A₂ : PrfMsgKeysAdv)
    (h : simulateQ (primElimL prfMsgKeysSpec P) A₁.run =
      simulateQ (primElimL prfMsgKeysSpec P) A₂.run) :
    PrfMsgKeys P A₁ = PrfMsgKeys P A₂ := by
  unfold PrfMsgKeys
  rw [prfMsgKeysExp_congr_primElim P A₁ A₂ h]

end MkProgram

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthPrfMkKHRefine
