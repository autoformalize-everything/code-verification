/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.StepSim -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArms -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfSharedEval
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeyPrfHmac
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfHmacDsl
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimArms
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimArmsFixed
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimPrfBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimPrfHm
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimRo
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthAeadCpaSend
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfHmacMu
import Computational.Proofs.GameHop.Swap
import Computational.Proofs.ReductionDsl.AtomicSizeHonest
import Computational.Proofs.SignalPqxdh.Security.AuthHopInterface
import Computational.Proofs.SignalPqxdh.Security.AuthSubHops1to3
import Computational.Proofs.SignalPqxdh.Security.AuthSubHops1to3C
import Computational.Proofs.SignalPqxdh.Security.AuthSubHops4to5
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthAeadCpaProofs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeShCrProofs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfHmacProofs

/-!
# Forgetful Step-Simulation for One-Key `Auth` `PrfHmac`

Proves `prfHmac1KeyKindProg_forgetSim`, establishing `ForgetSim` of `prfHmac1KeyKindProg` against
`prfHmacOldAtomicProg` under `forgetHm` and `AuthHmInv`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimPrfInt

open _root_.SignalPqxdh (authMaxMsgLen authMaxWireLen authMaxAdLen)

open OracleSpec OracleComp
open _root_.ReductionDsl
  (Ty Var Env Expr Comp Iface pqAtomicSig pqAtomicOps PB)
open _root_.Computational.Proofs.ReductionDsl.StepSim (ForgetSim bumpPred)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift
  (AtomicIface TagLift embedTy embedVal projVal embedVal_projVal projVal_embedVal embedEnv
   mapComp mapComp_eval compRename compRename_eval exprRename_eval comp_queries_zero_of_zero
   aiPrfHmac tlPrfHmac liftAuthHandle liftAuthHandle_eval mapExpr)
open _root_.SignalPqxdh (Setup QueryBudget AuthQuery authSpec)
open _root_.SignalPqxdh.Costed (authCodec pqPrfHmacIface)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface B hmacPrfOracle U32)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf
  (Ext PT v letV bindV caseOptV caseSumV eval_letC AllLeaves liftPrimComp sampleChal samplePrim
   emptyAuthHybridStFixedE authStateTy authRespTy sendQTy recvQTy authHybridStateFixedTy RSF
   ahsfHybrid ahsBase ahsInitKemRecs ahsIdealSessions ahsfRecvCount ahsfMkSaltCache ahsfUpd ahsfMk ahsUpd stUpd
   asUsedSendSessions asPrincipals asSessions asRoCache asRootRoCache
   eAny eFind sidEq natEq bytesBeq findHonestC koskBundleOkC
   checkBundleProvenanceExactC hkdfRoC rootRoC sendGuardE
   aNone initPrin1KeyFixedB corruptFixedB genSpkFixedB genOpkFixedB
   roFixedB roRootFixedB registerFixedB
   authHybridStateTy authMkSaltCacheTy aRecvHonest aRecvUnfresh eMap eCaseOpt findMV
   asSpkBundles asOpkEntries asUsedRecvOPK asUsedRecvNoOPK asUsedKyberTriples asSentOPKEvents
   asSentNoOPKEvents asRecvdOPKEvents asRecvdNoOPKEvents asAdvKeys ahsRecvKemRecs ahsMk stMk
   drKeyTy opkEntryTy oeConsumed oeOpkSk oeOpkPk oeUpd pkmHdr pkmEphAPk hdrSpkId hdrPqspkId
   hdrOpkId? hdrIkAPk hdrEkAPk hdrKemCt u32Beq u32OfNat optU32Eq nat2Eq nat3Eq bytesLen boolOr
   queryPrim sbPqspkSk sbPqspkPk sbSpkSk peSecIKA0 rkrMk buildSecretsE isSomeE)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthAead (spkHonIdealFromPeerC defaultMsgKeysE)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac
  (hmStTy muStTy hmPreTy hmResTy hmSendContTy encContTy encPreTy muKeyIdTy intPrepTy intFinArgsTy
   muKeys muChal muPend muBad muMk pendFilterE pendHitE
   hmKeyIdC encPostC hmEncPreIdC finishIntC intSendPrepC sendSidE hmSendTailC
   ipIdeal ipRoC ipRootC
   hmInitC hmInitCK hmFinishC hmPostC hmContX0E queryHmacEval
   hmOther hmDispatch1KeyC hmPre1KeyC hmHandle1KeyC prfHmacRedProg1Key emptyMuE
   hmSendC hmRecvC
   hmForgeIdC forgeRetIdC hmRecvDataTy schedPrepTy schedPrepArgsTy schedFinArgsTy schedArgsTy
   schedResTy schedOutTy hmRecvPrepC hmSchedPrepC hmSchedFinC hmSchedC finErasedE hmRecvTailC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK
  (AuthKindFuels roBothAvlTy authFixedShadowStTy emptyRoBothAvlE forgetAuthFixedShadow
   aNoneAtomicE liftExpr1 fixedRoCacheE fixedRootRoCacheE syncRoBothC
   roFixedShadowArmC roRootFixedShadowArmC
   authFixedAtomicTy authSendQAtomicTy authRecvQAtomicTy
   initPrin1KeyFixedKB corruptFixedKB genSpkFixedKB genOpkFixedKB registerFixedKB)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase
  (authSimPred authSimBounds AuthCounterInv
   AuthBaseValOnlineBounded AuthFixedValOnlineBounded AuthFixedAtomOnlineBounded
   valRoCache valRootRoCache atomRoCache atomRootRoCache CacheStepAtMostOne
   RoBothShadowRel AuthFixedShadowAt
   authHmShadowStTy hmShadowFixed forgetHm prfHmacOldAtomicProg AuthHmShadowAt AuthHmInv
   dispatchAuthQEval dispatchAuthQ_eval_qenc)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArms
  (dropShadow0 dropShadow1 prfHmacKindInitC prfHmacKindHandleC prfHmacKindFinishC
   hmRebuildE hmBaseArmC hmPostRunC liftPrfHmac1 intSendPrepKC hmSendKC
   hmSchedPrepKC hmSchedKC hmRecvTailKC hmRecvKC prfHmac1KeyKindProg)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimArms (hmFinishC_fuel_eq)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimArmsFixed
  (initPrinFixedShadowB_sim corruptFixedShadowB_sim genSpkFixedShadowB_sim
   genOpkFixedShadowB_sim registerFixedShadowB_sim)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimPrfBase
  (allLeaves_of_holdsOnLeaves hl_letV hl_letV_eq hl_bindV hl_ite hl_caseOptV hl_caseSumV hl_ret
   mapComp_eval_of_zero mapComp_congr_of_zero mem_support_mapComp_of_zero
   AllLeaves_mem_support liftPrimComp_eval_congr mem_support_liftPrimComp
   atomRoCache_embedVal atomRootRoCache_embedVal take_eq_of_le take_min_eq_of_le
   findHonestC_prf_fuel_eq koskBundleOkC_fuel_eq koskSenderOkC_fuel_eq
   checkBundleProvenanceExactC_fuel_eq spkHonIdealFromPeerC_fuel_eq
   kyberCheckE_fuel_eq kyberCheckE_snd_len_le
   hkdfRoC_fuel_eq hkdfRoC_step rootRoC_fuel_eq rootRoC_step
   letV_congr letV_congr_eq letV_allLeaves letV_allLeaves_eq
   bindV_congr bindV_congr_leaves bindV_allLeaves_const bindV_allLeaves
   caseSumV_congr caseSumV_congr_eq caseSumV_allLeaves caseSumV_allLeaves_eq
   caseOptV_congr caseOptV_allLeaves caseOptV_allLeaves_eq
   ite_congr_eval ite_allLeaves)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimPrfHm (lift1_eval)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimRo
  (emptyRoBothAvlE_roBothShadowRel syncRoBothC_sim
   roFixedShadowArmC_sim_hmac roRootFixedShadowArmC_sim_hmac)

private abbrev env_get_succ := @_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Env.get_succ
private abbrev env_get_zero := @_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Env.get_zero

private theorem fixedRoCacheE_eval {Γ : List (Ty pqAtomicSig)}
    (fhstE : Expr pqAtomicOps Γ authFixedAtomicTy) (ρ : Env Γ) :
    (fixedRoCacheE fhstE).eval ρ = atomRoCache (fhstE.eval ρ).1.1 := by
  dsimp only [fixedRoCacheE, liftExpr1, Expr.eval]
  rw [exprRename_eval _ _ (.cons (fhstE.eval ρ) .nil) _ (fun | .zero => rfl | .succ v' => nomatch v')]; rfl

private theorem fixedRootRoCacheE_eval {Γ : List (Ty pqAtomicSig)}
    (fhstE : Expr pqAtomicOps Γ authFixedAtomicTy) (ρ : Env Γ) :
    (fixedRootRoCacheE fhstE).eval ρ = atomRootRoCache (fhstE.eval ρ).1.1 := by
  dsimp only [fixedRootRoCacheE, liftExpr1, Expr.eval]
  rw [exprRename_eval _ _ (.cons (fhstE.eval ρ) .nil) _ (fun | .zero => rfl | .succ v' => nomatch v')]; rfl

private def ren2 {Δ : List PT} {A B : PT} (vA : Var Δ A) (vB : Var Δ B) :
    ∀ {t}, Var [A, B] t → Var Δ t
  | _, .zero => vA | _, .succ .zero => vB

private def ren4 {Δ : List PT} {A B C D : PT}
    (vA : Var Δ A) (vB : Var Δ B) (vC : Var Δ C) (vD : Var Δ D) :
    ∀ {t}, Var [A, B, C, D] t → Var Δ t
  | _, .zero => vA | _, .succ .zero => vB
  | _, .succ (.succ .zero) => vC | _, .succ (.succ (.succ .zero)) => vD

private theorem eval_ren2_eq {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {A B R : PT} {Δ : List PT} {vA : Var Δ A} {vB : Var Δ B}
    (c0 : Comp pqxdhOps I [A, B] R) {c : Comp pqxdhOps I Δ R} {env : Env Δ}
    {xA : A.denote} {xB : B.denote}
    (hEq : compRename (ren2 vA vB) c0 = c) (hA : env.get vA = xA) (hB : env.get vB = xB) :
    c.eval env = c0.eval (.cons xA (.cons xB .nil)) := by
  subst hA; subst hB; rw [← hEq]
  exact compRename_eval c0 (ren2 vA vB) _ env (fun | .zero => rfl | .succ .zero => rfl | .succ (.succ v) => nomatch v)

private theorem eval_ren4_eq {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {A B C D R : PT} {Δ : List PT} (vA : Var Δ A) (vB : Var Δ B) (vC : Var Δ C) (vD : Var Δ D)
    (c0 : Comp pqxdhOps I [A, B, C, D] R) (c : Comp pqxdhOps I Δ R) (env : Env Δ)
    (hEq : compRename (ren4 vA vB vC vD) c0 = c) :
    c.eval env = c0.eval (.cons (env.get vA) (.cons (env.get vB) (.cons (env.get vC) (.cons (env.get vD) .nil)))) := by
  rw [← hEq]
  exact compRename_eval c0 (ren4 vA vB vC vD) _ env
    (fun | .zero => rfl | .succ .zero => rfl | .succ (.succ .zero) => rfl
         | .succ (.succ (.succ .zero)) => rfl | .succ (.succ (.succ (.succ v))) => nomatch v)

private theorem bind_const_congr {m : Type → Type} [Bind m] {α β : Type}
    {x₁ x₂ : m α} {k : α → m β} (h : x₁ = x₂) : (x₁ >>= k) = (x₂ >>= k) := congrArg (· >>= k) h

private theorem liftPrfHmac1_eval {a r : Ty pqSig}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) :
    (liftPrfHmac1 c e).eval ρ = embedVal r <$> c.eval (.cons (projVal a (e.eval ρ)) .nil) :=
  lift1_eval tlPrfHmac (fun _ => rfl) c e ρ

private theorem mapComp_eval1 {a out : Ty pqSig}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface [a] out) (x : (embedTy a).denote) :
    (mapComp tlPrfHmac c).eval (.cons x .nil) = embedVal out <$> c.eval (.cons (projVal a x) .nil) := by
  conv_lhs => rw [← embedVal_projVal a x]
  exact mapComp_eval tlPrfHmac c (comp_queries_zero_of_zero (fun _ => rfl) c) (.cons (projVal a x) .nil)

private theorem mapComp_eval2 {a b out : Ty pqSig}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface [a, b] out)
    (x : (embedTy a).denote) (y : (embedTy b).denote) :
    (mapComp tlPrfHmac c).eval (.cons x (.cons y .nil)) =
      embedVal out <$> c.eval (.cons (projVal a x) (.cons (projVal b y) .nil)) := by
  conv_lhs => rw [← embedVal_projVal a x, ← embedVal_projVal b y]
  exact mapComp_eval tlPrfHmac c (comp_queries_zero_of_zero (fun _ => rfl) c) (.cons (projVal a x) (.cons
      (projVal b y) .nil))

private theorem prfHmac1KeyKindProg_init_sim (S : Setup) (b : QueryBudget) (x : Unit) :
    Prod.map id forgetHm <$> (prfHmac1KeyKindProg S b).init.eval (.cons x .nil) =
      (prfHmacOldAtomicProg S b).init.eval (.cons x .nil) ∧
    ∀ p ∈ support ((prfHmac1KeyKindProg S b).init.eval (.cons x .nil)), AuthHmInv S b 0 p.2 := by
  refine ⟨?_, ?_⟩
  · change Prod.map id forgetHm <$> (prfHmacKindInitC S b).eval (.cons x .nil) =
      (mapComp tlPrfHmac (hmInitCK S b.q_total)).eval (.cons x .nil)
    simp only [prfHmacKindInitC, Comp.eval, Expr.eval, Expr.v0, forgetHm, Prod.map, id,
      Env.get, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
    exact bind_pure _
  · change ∀ p ∈ support ((prfHmacKindInitC S b).eval (.cons x .nil)), AuthHmInv S b 0 p.2
    dsimp only [prfHmacKindInitC, Comp.eval]; intro p hp
    erw [mem_support_bind_iff] at hp; rcases hp with ⟨y, hy, hp⟩
    rw [support_pure, Set.mem_singleton_iff] at hp; subst hp
    change y ∈ support ((mapComp tlPrfHmac (hmInitCK S b.q_total)).eval (.cons x .nil)) at hy
    rw [mapComp_eval1] at hy; obtain ⟨z, hz, hzy⟩ := OracleComp.mem_support_map_peel _ _ hy
    dsimp only [hmInitCK, bindV, Comp.eval] at hz
    erw [mem_support_bind_iff] at hz; rcases hz with ⟨jt, _, hz⟩
    erw [mem_support_bind_iff] at hz; rcases hz with ⟨secb, _, hz⟩
    rw [support_pure, Set.mem_singleton_iff] at hz; subst hz
    simp only [Expr.eval, Expr.v0, Env.get]
    set empFixed := (emptyAuthHybridStFixedE (.var .zero)).eval (.cons secb (.cons jt (.cons (projVal .unit x) .nil)))
    have hy2 : y.2 = (jt, (embedVal authHybridStateFixedTy empFixed, ([], ([], ([], false))))) := by rw [hzy]; rfl
    have hRo : atomRoCache (embedVal authHybridStateFixedTy empFixed).1.1 = [] := by
      change atomRoCache (embedVal authStateTy empFixed.1.1) = []; rw [atomRoCache_embedVal]; rfl
    have hRoot : atomRootRoCache (embedVal authHybridStateFixedTy empFixed).1.1 = [] := by
      change atomRootRoCache (embedVal authStateTy empFixed.1.1) = []; rw [atomRootRoCache_embedVal]; rfl
    have hBnd : AuthFixedAtomOnlineBounded 0 (embedVal authHybridStateFixedTy empFixed) :=
      (AuthFixedAtomOnlineBounded.iff_embedVal _).mpr ⟨⟨Nat.zero_le 0, Nat.zero_le 0, Nat.zero_le 0,
        Nat.zero_le 0, Nat.zero_le 0, Nat.zero_le 0, Nat.zero_le 0, Nat.zero_le 0, Nat.zero_le 0,
        Nat.zero_le 0, Nat.zero_le 0, Nat.zero_le 0, Nat.zero_le 0⟩,
        Nat.zero_le 0, Nat.zero_le 0, Nat.zero_le 0, Nat.zero_le 0⟩
    rw [hy2]
    exact ⟨AuthCounterInv.zero b, ⟨⟨hBnd,
      by dsimp only [hmShadowFixed]; rw [hRo]; exact Nat.zero_le _,
      by dsimp only [hmShadowFixed]; rw [hRoot]; exact Nat.zero_le _,
      emptyRoBothAvlE_roBothShadowRel (AuthKindFuels.ofBudget S b).K_cap _ _ hRo hRoot⟩,
      Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩⟩

private theorem prfHmac1KeyKindProg_finish_sim (S : Setup) (b : QueryBudget)
    (c : Fin 4 → ℕ) (s' : authHmShadowStTy.denote) (bOut : Bool) (hInv : AuthHmInv S b c s') :
    (prfHmac1KeyKindProg S b).finish.eval (.cons s' (.cons bOut .nil)) =
      (prfHmacOldAtomicProg S b).finish.eval (.cons (forgetHm s') (.cons bOut .nil)) := by
  let F := AuthKindFuels.ofBudget S b
  have hBound : (projVal hmStTy s'.1).2.2.2.2.1.length ≤ F.M_on := by
    have := hInv.shadow_ok.mu_pend_le; have := hInv.counter_inv.on_le
    have hLen : (projVal hmStTy s'.1).2.2.2.2.1.length = s'.1.2.2.2.2.1.length := by simp [projVal]
    dsimp only [F, AuthKindFuels.ofBudget]; omega
  have hMK : F.M_on ≤ F.K_on := by dsimp only [F, AuthKindFuels.ofBudget, AuthKindFuels.K_on]; omega
  have hL : (prfHmacKindFinishC F).eval (.cons s' (.cons bOut .nil)) =
      embedVal .bool <$> (hmFinishC F.K_on).eval (.cons (projVal hmStTy s'.1) (.cons (projVal .bool bOut) .nil)) := by
    change (Comp.bind (I := aiPrfHmac.toIface) (.ret (.fst .v0))
      (compRename dropShadow1 (mapComp tlPrfHmac (hmFinishC F.K_on)))).eval (.cons s' (.cons bOut .nil)) = _
    dsimp only [Comp.eval, Expr.eval, Expr.v0, Env.get]
    exact (pure_bind s'.1 _).trans ((compRename_eval (mapComp tlPrfHmac (hmFinishC F.K_on)) dropShadow1
      (.cons s'.1 (.cons bOut .nil)) (.cons s'.1 (.cons s' (.cons bOut .nil)))
      (fun | .zero => rfl | .succ .zero => rfl | .succ (.succ v) => nomatch v)).trans (mapComp_eval2
          (hmFinishC F.K_on) s'.1 bOut))
  exact hL.trans ((congrArg (embedVal .bool <$> ·) (hmFinishC_fuel_eq S b (projVal hmStTy s'.1) bOut hBound hMK)).trans
    (mapComp_eval2 (hmFinishC b.q_total) s'.1 bOut).symm)

private theorem oldHandle_eval (S : Setup) (b : QueryBudget)
    (s' : authHmShadowStTy.denote) (t : AuthQuery S) :
    (prfHmacOldAtomicProg S b).handle.eval (.cons (forgetHm s') (.cons ((authCodec S).qenc t) .nil)) =
      embedVal (.prod authRespTy hmStTy) <$>
        (hmHandle1KeyC S b.q_total).eval
          (.cons (projVal hmStTy s'.1) (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc t) .nil)) := by
  change (liftAuthHandle tlPrfHmac S (hmHandle1KeyC S b.q_total)).eval (.cons s'.1 (.cons
      ((authCodec S).qenc t) .nil)) = _
  conv_lhs => rw [← embedVal_projVal hmStTy s'.1]
  exact liftAuthHandle_eval tlPrfHmac S (fun _ => rfl) (hmHandle1KeyC S b.q_total) (projVal hmStTy s'.1) t

private theorem hmOther_rhs_eq (S : Setup) (b : QueryBudget) {arg : Ty pqSig}
    (s' : authHmShadowStTy.denote) (t : AuthQuery S) (xAtom : (embedTy arg).denote)
    (m : Comp pqxdhOps pqPrimIface [authHybridStateFixedTy, arg] RSF)
    (hPre : (hmPre1KeyC S b.q_total).eval
        (.cons (projVal hmStTy s'.1) (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc t) .nil)) =
      (m.eval (.cons (projVal authHybridStateFixedTy s'.1.2.1) (.cons (projVal arg xAtom) .nil)) >>=
        fun r => pure (Sum.inl (r, projVal muStTy s'.1.2.2)))) :
    (prfHmacOldAtomicProg S b).handle.eval (.cons (forgetHm s') (.cons ((authCodec S).qenc t) .nil)) =
      ((mapComp tlPrfHmac (liftPrimComp (C := hmacPrfOracle) m)).eval (.cons s'.1.2.1 (.cons xAtom .nil)) >>=
        fun rsf => pure (rsf.1, (s'.1.1, (rsf.2, s'.1.2.2)))) := by
  rw [oldHandle_eval, mapComp_eval2]
  dsimp only [hmHandle1KeyC, bindV, letV, Comp.eval]
  simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.liftPrimComp_prfHmac_eval, hPre]
  rw [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.embedPrim_bind]
  erw [map_bind, bind_assoc]; conv_rhs => erw [map_eq_bind_pure_comp, bind_assoc]
  refine OracleComp.bind_congr_of_forall_mem_support _ fun ⟨resp, fhst1⟩ _ => ?_
  dsimp only [Function.comp_apply]
  erw [_root_.SignalPqxdh.Security.embedPrim_pure, pure_bind, eval_letC, pure_bind]
  dsimp only [caseSumV, v, Comp.eval, Expr.eval, Ext.step_wk, Ext.refl_wk]
  simp only [env_get_succ, env_get_zero]; erw [map_pure]
  change pure (embedVal authRespTy resp, (s'.1.1, (embedVal authHybridStateFixedTy fhst1, embedVal muStTy (projVal muStTy s'.1.2.2)))) = _
  rw [embedVal_projVal muStTy s'.1.2.2]; rfl

private theorem hmBaseArm_sim (S : Setup) (b : QueryBudget) {arg : Ty pqSig}
    (stepK stepOld : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authHybridStateFixedTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSF)
    (hRenK : compRename (ren2 (.succ .zero) .zero)
        (stepK (Γ₁ := [authHybridStateFixedTy, arg]) (Γ₂ := [arg]) (Δ := [authHybridStateFixedTy, arg]) .zero .zero) =
      stepK (Γ₁ := [authHybridStateFixedTy, .prod authHybridStateFixedTy arg])
        (Γ₂ := [arg, authHybridStateFixedTy, .prod authHybridStateFixedTy arg])
        (Δ := [arg, authHybridStateFixedTy, .prod authHybridStateFixedTy arg]) .zero .zero)
    (c : Fin 4 → ℕ) (s' : authHmShadowStTy.denote) (t : AuthQuery S) (xAtom : (embedTy arg).denote)
    (hOn : authSimPred S 0 t)
    (hroom : ∀ j : Fin 4, authSimPred S j t → c j + 1 ≤ authSimBounds b j) (hInv : AuthHmInv S b c s')
    (hSim :
      (mapComp tlPrfHmac (liftPrimComp (C := hmacPrfOracle)
          (stepK (Γ₁ := [authHybridStateFixedTy, arg]) (Γ₂ := [arg]) (Δ := [authHybridStateFixedTy,
              arg]) .zero .zero))).eval
        (.cons (hmShadowFixed s').1 (.cons xAtom .nil)) =
      (mapComp tlPrfHmac (liftPrimComp (C := hmacPrfOracle)
          (stepOld (Γ₁ := [authHybridStateFixedTy, arg]) (Γ₂ := [arg]) (Δ := [authHybridStateFixedTy,
              arg]) .zero .zero))).eval
        (.cons (hmShadowFixed s').1 (.cons xAtom .nil)) ∧
      ∀ rsf ∈ support ((mapComp tlPrfHmac (liftPrimComp (C := hmacPrfOracle)
          (stepK (Γ₁ := [authHybridStateFixedTy, arg]) (Γ₂ := [arg]) (Δ := [authHybridStateFixedTy,
              arg]) .zero .zero))).eval
        (.cons (hmShadowFixed s').1 (.cons xAtom .nil))),
        AuthFixedShadowAt S b (c 0 + 1) (c 0 + c 1) (c 0 + c 2) (rsf.2, (hmShadowFixed s').2))
    (hPre : (hmPre1KeyC S b.q_total).eval
        (.cons (projVal hmStTy s'.1) (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc t) .nil)) =
      ((stepOld (Γ₁ := [authHybridStateFixedTy, arg]) (Γ₂ := [arg]) (Δ := [authHybridStateFixedTy,
          arg]) .zero .zero).eval
        (.cons (projVal authHybridStateFixedTy s'.1.2.1) (.cons (projVal arg xAtom) .nil)) >>=
        fun r => pure (Sum.inl (r, projVal muStTy s'.1.2.2)))) :
    Prod.map id forgetHm <$> (hmBaseArmC S stepK).eval
        (.cons xAtom (.cons s' (.cons ((authCodec S).qenc t) .nil))) =
      (prfHmacOldAtomicProg S b).handle.eval (.cons (forgetHm s') (.cons ((authCodec S).qenc t) .nil)) ∧
    ∀ p ∈ support ((hmBaseArmC S stepK).eval
        (.cons xAtom (.cons s' (.cons ((authCodec S).qenc t) .nil)))),
      AuthHmInv S b (bumpPred (authSimPred S) c t) p.2 := by
  let ρ := Env.cons xAtom (.cons s' (.cons ((authCodec S).qenc t) .nil))
  change Prod.map id forgetHm <$> (hmBaseArmC S stepK).eval ρ = _ ∧
    ∀ p ∈ support ((hmBaseArmC S stepK).eval ρ), _
  have hLhsLift :
      (liftPrfHmac1 (liftPrimComp (C := hmacPrfOracle)
          (letV (.fst (.var .zero)) fun fhst => letV (.snd (.var (.succ .zero))) fun x => stepK fhst x))
        (.pair (.fst (.snd (.fst .v1))) .v0)).eval ρ =
      (mapComp tlPrfHmac (liftPrimComp (C := hmacPrfOracle)
        (stepK (Γ₁ := [authHybridStateFixedTy, arg]) (Γ₂ := [arg]) (Δ := [authHybridStateFixedTy,
            arg]) .zero .zero))).eval
        (.cons s'.1.2.1 (.cons xAtom .nil)) := by
    rw [liftPrfHmac1_eval, mapComp_eval2]
    simp only [Expr.eval, Expr.v0, Expr.v1, Env.get, ρ,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.liftPrimComp_prfHmac_eval]
    refine congrArg _ (congrArg _ ?_); dsimp only [letV]; rw [eval_letC, eval_letC]
    simp only [Expr.eval, env_get_zero, env_get_succ]; exact eval_ren2_eq _ hRenK rfl rfl
  refine ⟨?_, ?_⟩
  · rw [hmOther_rhs_eq S b s' t xAtom _ hPre]; dsimp only [hmShadowFixed] at hSim
    simp only [hmBaseArmC, hmRebuildE, forgetHm, Comp.eval, Expr.eval, Expr.v0, Expr.v2, Env.get, ρ,
      map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply, Prod.map, id]
    erw [hLhsLift, hSim.1]; rfl
  · dsimp only [hmBaseArmC, Comp.eval]; intro p hp
    erw [hLhsLift, mem_support_bind_iff] at hp; rcases hp with ⟨rsf, hrsf, hp⟩
    simp only [hmRebuildE, Expr.eval, Expr.v0, Expr.v2, Env.get, ρ, support_pure, Set.mem_singleton_iff] at hp; subst hp
    have hB0 : bumpPred (authSimPred S) c t 0 = c 0 + 1 := by simp [bumpPred, hOn]
    have hGe1 : c 1 ≤ bumpPred (authSimPred S) c t 1 := by dsimp only [bumpPred]; split_ifs <;> omega
    have hGe2 : c 2 ≤ bumpPred (authSimPred S) c t 2 := by dsimp only [bumpPred]; split_ifs <;> omega
    exact ⟨AuthCounterInv.bump t hInv.counter_inv hroom, ⟨(hSim.2 rsf hrsf).mono (by omega) (by omega) (by omega),
      Nat.le_trans hInv.shadow_ok.mu_keys_le (by omega), Nat.le_trans hInv.shadow_ok.mu_chal_le (by omega),
      Nat.le_trans hInv.shadow_ok.mu_pend_le (by omega)⟩⟩

private theorem hmFixedShadowArm_sim (S : Setup) (b : QueryBudget) {arg : PT}
    (c : Fin 4 → ℕ) (s' : authHmShadowStTy.denote) (t : AuthQuery S) (xAtom : (embedTy arg).denote)
    (subArm : Comp pqAtomicOps pqPrfHmacIface [embedTy arg, authHmShadowStTy, (authCodec S).Q] (.prod
        AuthCoreK.authRespAtomicTy authFixedShadowStTy))
    (mOld : Comp pqxdhOps pqPrimIface [authHybridStateFixedTy, arg] RSF)
    (hroom : ∀ j : Fin 4, authSimPred S j t → c j + 1 ≤ authSimBounds b j) (hInv : AuthHmInv S b c s')
    (hSub : let ρ := Env.cons xAtom (.cons s' (.cons ((authCodec S).qenc t) .nil))
      Prod.map id forgetAuthFixedShadow <$> subArm.eval ρ =
        (mapComp tlPrfHmac (liftPrimComp (C := hmacPrfOracle) mOld)).eval (.cons s'.1.2.1 (.cons xAtom .nil)) ∧
      ∀ q0 ∈ support (subArm.eval ρ),
        AuthFixedShadowAt S b (bumpPred (authSimPred S) c t 0)
          (bumpPred (authSimPred S) c t 0 + bumpPred (authSimPred S) c t 1)
          (bumpPred (authSimPred S) c t 0 + bumpPred (authSimPred S) c t 2) q0.2)
    (hGe0 : c 0 ≤ bumpPred (authSimPred S) c t 0)
    (hPre : (hmPre1KeyC S b.q_total).eval
        (.cons (projVal hmStTy s'.1) (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc t) .nil)) =
      (mOld.eval (.cons (projVal authHybridStateFixedTy s'.1.2.1) (.cons (projVal arg xAtom) .nil)) >>=
        fun r => pure (Sum.inl (r, projVal muStTy s'.1.2.2)))) :
    Prod.map id forgetHm <$>
        (Comp.bind subArm (.ret (.pair (.fst .v0) (hmRebuildE (.fst .v2) (.snd .v0)))) :
          Comp pqAtomicOps pqPrfHmacIface
            [embedTy arg, authHmShadowStTy, (authCodec S).Q]
            (.prod (authCodec S).R authHmShadowStTy)).eval
          (.cons xAtom (.cons s' (.cons ((authCodec S).qenc t) .nil))) =
      (prfHmacOldAtomicProg S b).handle.eval (.cons (forgetHm s') (.cons ((authCodec S).qenc t) .nil)) ∧
    ∀ p ∈ support ((Comp.bind subArm (.ret (.pair (.fst .v0) (hmRebuildE (.fst .v2) (.snd .v0)))) :
          Comp pqAtomicOps pqPrfHmacIface
            [embedTy arg, authHmShadowStTy, (authCodec S).Q]
            (.prod (authCodec S).R authHmShadowStTy)).eval
          (.cons xAtom (.cons s' (.cons ((authCodec S).qenc t) .nil)))),
      AuthHmInv S b (bumpPred (authSimPred S) c t) p.2 := by
  let ρ : Env [embedTy arg, authHmShadowStTy, (authCodec S).Q] :=
    Env.cons xAtom (.cons s' (.cons ((authCodec S).qenc t) .nil))
  let arm : Comp pqAtomicOps pqPrfHmacIface
      [embedTy arg, authHmShadowStTy, (authCodec S).Q]
      (.prod (authCodec S).R authHmShadowStTy) :=
    Comp.bind subArm (.ret (.pair (.fst .v0) (hmRebuildE (.fst .v2) (.snd .v0))))
  change Prod.map id forgetHm <$> arm.eval ρ =
      (prfHmacOldAtomicProg S b).handle.eval (.cons (forgetHm s') (.cons ((authCodec S).qenc t) .nil)) ∧
    ∀ p ∈ support (arm.eval ρ), AuthHmInv S b (bumpPred (authSimPred S) c t) p.2
  refine ⟨?_, ?_⟩
  · have hLhs : Prod.map id forgetHm <$> arm.eval ρ =
        ((Prod.map id forgetAuthFixedShadow <$> subArm.eval ρ) >>= fun rsf => pure (rsf.1, (s'.1.1, (rsf.2,
            s'.1.2.2)))) := by
      simp only [arm, hmRebuildE, forgetHm, forgetAuthFixedShadow, Comp.eval, Expr.eval, Expr.v0, Expr.v2, Env.get, ρ,
        map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind, Prod.map, id]; rfl
    exact hLhs.trans ((bind_const_congr hSub.1).trans (hmOther_rhs_eq S b s' t xAtom mOld hPre).symm)
  · dsimp only [arm, Comp.eval]; intro p hp
    erw [mem_support_bind_iff] at hp; rcases hp with ⟨q0, hq0, hp⟩
    simp only [hmRebuildE, Expr.eval, Expr.v0, Expr.v2, Env.get, ρ, support_pure, Set.mem_singleton_iff] at hp; subst hp
    exact ⟨AuthCounterInv.bump t hInv.counter_inv hroom, ⟨hSub.2 q0 hq0,
      Nat.le_trans hInv.shadow_ok.mu_keys_le hGe0, Nat.le_trans hInv.shadow_ok.mu_chal_le hGe0,
      Nat.le_trans hInv.shadow_ok.mu_pend_le hGe0⟩⟩

private theorem revealDh_sim (S : Setup) (b : QueryBudget)
    (c : Fin 4 → ℕ) (s' : authHmShadowStTy.denote)
    (hroom : ∀ j : Fin 4, authSimPred S j .revealDhSecrets → c j + 1 ≤ authSimBounds b j) (hInv : AuthHmInv S b c s') :
    Prod.map id forgetHm <$>
        (Comp.ret (I := pqPrfHmacIface) (.pair aNoneAtomicE .v1) :
          Comp pqAtomicOps pqPrfHmacIface [.unit, .prod (embedTy hmStTy) roBothAvlTy, (authCodec S).Q]
            (.prod (authCodec S).R (.prod (embedTy hmStTy) roBothAvlTy))).eval
          (.cons (() : (Ty.unit : Ty pqAtomicSig).denote) (.cons s' (.cons ((authCodec S).qenc .revealDhSecrets) .nil))) =
      (prfHmacOldAtomicProg S b).handle.eval (.cons (forgetHm s') (.cons ((authCodec S).qenc .revealDhSecrets) .nil)) ∧
    ∀ p ∈ support ((Comp.ret (I := pqPrfHmacIface) (.pair aNoneAtomicE .v1) :
          Comp pqAtomicOps pqPrfHmacIface [.unit, .prod (embedTy hmStTy) roBothAvlTy, (authCodec S).Q]
            (.prod (authCodec S).R (.prod (embedTy hmStTy) roBothAvlTy))).eval
          (.cons (() : (Ty.unit : Ty pqAtomicSig).denote) (.cons s' (.cons ((authCodec S).qenc .revealDhSecrets) .nil)))),
      AuthHmInv S b (bumpPred (authSimPred S) c .revealDhSecrets) p.2 := by
  let t := AuthQuery.revealDhSecrets (S := S)
  let ρ : Env [.unit, authHmShadowStTy, (authCodec S).Q] :=
    Env.cons (() : (Ty.unit : Ty pqAtomicSig).denote) (.cons s' (.cons ((authCodec S).qenc t) .nil))
  let arm : Comp pqAtomicOps pqPrfHmacIface [.unit, .prod (embedTy hmStTy) roBothAvlTy, (authCodec S).Q]
      (.prod (authCodec S).R (.prod (embedTy hmStTy) roBothAvlTy)) := .ret (.pair aNoneAtomicE .v1)
  change Prod.map id forgetHm <$> arm.eval ρ =
      (prfHmacOldAtomicProg S b).handle.eval (.cons (forgetHm s') (.cons ((authCodec S).qenc t) .nil)) ∧
    ∀ p ∈ support (arm.eval ρ), AuthHmInv S b (bumpPred (authSimPred S) c t) p.2
  refine ⟨?_, ?_⟩
  · rw [oldHandle_eval]
    have hRhs : ∀ (s0 : hmStTy.denote),
        (hmHandle1KeyC S b.q_total).eval (.cons s0 (.cons
            ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc t) .nil)) =
          pure (Sum.inl (), s0) := fun ⟨_, _, _⟩ => by
      simp only [hmHandle1KeyC, hmPre1KeyC, hmDispatch1KeyC, bindV, letV, eval_letC, caseSumV, v,
        _root_.SignalPqxdh.LegacyCosted.authCodec, _root_.SignalPqxdh.LegacyCosted.authQenc, aNone,
        Comp.eval, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_zero, env_get_succ,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.liftPrimComp_prfHmac_eval,
        _root_.SignalPqxdh.Security.embedPrim_pure, t]
      exact pure_bind _ _
    rw [hRhs (projVal hmStTy s'.1)]
    simp only [arm, aNoneAtomicE, forgetHm, Comp.eval, Expr.eval, Expr.v1, Env.get, ρ, map_pure, Prod.map, id]
    exact congrArg pure (Prod.ext rfl (embedVal_projVal hmStTy s'.1).symm)
  · simp only [arm, Comp.eval, Expr.eval, Expr.v1, Env.get, ρ]; intro p hp
    rw [support_pure, Set.mem_singleton_iff] at hp; subst hp
    have hGe0 : c 0 ≤ bumpPred (authSimPred S) c t 0 := by dsimp only [bumpPred]; split_ifs <;> omega
    have hGe1 : c 1 ≤ bumpPred (authSimPred S) c t 1 := by dsimp only [bumpPred]; split_ifs <;> omega
    have hGe2 : c 2 ≤ bumpPred (authSimPred S) c t 2 := by dsimp only [bumpPred]; split_ifs <;> omega
    exact ⟨AuthCounterInv.bump t hInv.counter_inv hroom, ⟨hInv.shadow_ok.fixed_ok.mono hGe0 (by omega) (by omega),
      Nat.le_trans hInv.shadow_ok.mu_keys_le hGe0, Nat.le_trans hInv.shadow_ok.mu_chal_le hGe0,
      Nat.le_trans hInv.shadow_ok.mu_pend_le hGe0⟩⟩

/-! ## Online Session-Arm Simulation -/

private theorem ret_allLeaves {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} {Γ : List PT} {τ : PT}
    {P : τ.denote → Prop} {e : Expr pqxdhOps Γ τ} {env : Env Γ} (hP : P (e.eval env)) :
    AllLeaves P ((Comp.ret (I := I) e).eval env) := AllLeaves.pure hP

private theorem AllLeaves_of_mem_support {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}
    {P : α → Prop} {oa : OracleComp spec α} (h : ∀ x ∈ support oa, P x) : AllLeaves P oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact AllLeaves.pure (h a (by simp))
  | query_bind q k ih =>
    intro u; exact ih u fun x hx => h x (by rw [mem_support_bind_iff]; exact ⟨u, mem_support_query q u, hx⟩)

private structure MuValBounded (m : ℕ) (mst : muStTy.denote) : Prop where
  keys_le : mst.1.length ≤ m
  chal_le : mst.2.1.length ≤ m
  pend_le : mst.2.2.1.length ≤ m

private theorem MuValBounded.mono {m₁ m₂ : ℕ} {mst : muStTy.denote}
    (h : MuValBounded m₁ mst) (hle : m₁ ≤ m₂) : MuValBounded m₂ mst :=
  ⟨Nat.le_trans h.keys_le hle, Nat.le_trans h.chal_le hle, Nat.le_trans h.pend_le hle⟩

private structure FixedStepPost (n : ℕ) (fhst0 fhst1 : authHybridStateFixedTy.denote) : Prop where
  bounded : AuthFixedValOnlineBounded (n + 1) fhst1
  ro_step : CacheStepAtMostOne (valRoCache fhst0.1.1) (valRoCache fhst1.1.1)
  root_step : CacheStepAtMostOne (valRootRoCache fhst0.1.1) (valRootRoCache fhst1.1.1)

private abbrev valIpRoC (p : intPrepTy.denote) := p.2.2.2.2.2.2.2.2.2.2.1
private abbrev valIpRootC (p : intPrepTy.denote) := p.2.2.2.2.2.2.2.2.2.2.2

@[reducible] private def HmPreLeafInv (n : ℕ) (fhst0 : authHybridStateFixedTy.denote) : hmPreTy.denote → Prop
  | .inl r => FixedStepPost n fhst0 r.1.2 ∧ MuValBounded (n + 1) r.2
  | .inr c => c.1.2.2.2.2.1 = fhst0 ∧
      CacheStepAtMostOne (valRoCache fhst0.1.1) (valIpRoC c.1.2.2.2.1) ∧
      CacheStepAtMostOne (valRootRoCache fhst0.1.1) (valIpRootC c.1.2.2.2.1) ∧
      c.1.2.2.2.2.2.2.2.2.2.1.length ≤ n + 1 ∧ c.1.2.2.2.2.2.2.2.2.2.2.1.length ≤ n ∧
        c.1.2.2.2.2.2.2.2.2.2.2.2.1.length ≤ n

private theorem foldr_step_len_le {α : Type} (f : α → List α → Bool) :
    ∀ xs : List α, (xs.foldr (fun x acc => if f x acc then acc else x :: acc) []).length ≤ xs.length
  | [] => Nat.le_refl 0
  | x :: xs =>
    by dsimp only [List.foldr]; split_ifs <;> simp only [List.length_cons] <;> have := foldr_step_len_le f xs <;> omega

private theorem pendFilterE_len_le {K : ℕ} {Γ₁ Γ : List PT}
    (a : Var Γ₁ (.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muPendTy (.prod .nat (B 24839))))
    [ha : Ext Γ₁ Γ] (env : Env Γ) : ((pendFilterE K a).eval env).length ≤ (env.get (ha.wk a)).1.length := by
  dsimp only [pendFilterE, v, Expr.eval]; refine Nat.le_trans (foldr_step_len_le _ _) ?_; rw [List.length_take]; omega

private theorem hmKeyIdC_fuel_eq {K₁ K₂ : ℕ} {Δ : List PT} {a₁ a₂ : Expr pqxdhOps Δ (.prod muKeyIdTy muStTy)}
    {env : Env Δ} (ha : a₁.eval env = a₂.eval env) (h₁ : (a₂.eval env).2.1.length ≤ K₁) (h₂ :
        (a₂.eval env).2.1.length ≤ K₂) :
    (hmKeyIdC K₁ a₁).eval env = (hmKeyIdC K₂ a₂).eval env := by
  unfold hmKeyIdC
  refine letV_congr_eq ha fun av hav => letV_congr rfl fun _ => letV_congr_eq rfl fun st hst => ?_
  rw [ha] at hav
  have hstEq : st = (a₂.eval env).2 := by
    simpa [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hav] using hst
  refine caseOptV_congr ?_ rfl fun _ => rfl
  simp only [eFind, muKeys, v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_zero, hstEq, take_eq_of_le h₁ h₂]

private theorem hmKeyIdC_leaves (K : ℕ) {n : ℕ} {Δ : List PT} (a : Expr pqxdhOps Δ (.prod muKeyIdTy muStTy))
    (env : Env Δ) (hKeys : (a.eval env).2.1.length ≤ n) :
    AllLeaves (fun kr => kr.2.1.length ≤ n + 1 ∧ kr.2.2.1 = (a.eval env).2.2.1 ∧ kr.2.2.2.1 = (a.eval env).2.2.2.1)
      ((hmKeyIdC K a).eval env) := by
  unfold hmKeyIdC
  refine letV_allLeaves_eq fun av hav => letV_allLeaves fun _ => letV_allLeaves_eq fun st hst => ?_
  have hstEq : st = (a.eval env).2 := by
    simpa [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hav] using hst
  refine caseOptV_allLeaves (bindV_allLeaves_const fun _ => letV_allLeaves fun _ => ret_allLeaves ?_) (fun _ => ret_allLeaves ?_)
  · exact ⟨by simp only [muKeys, v, Expr.eval, Ext.step_wk, Ext.refl_wk, List.length_cons, env_get_succ, env_get_zero, hstEq]; exact Nat.succ_le_succ hKeys,
      by simp only [muChal, v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hstEq],
      by simp only [muPend, v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hstEq]⟩
  · exact ⟨by simp only [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hstEq]; exact Nat.le_trans hKeys (Nat.le_succ n),
      by simp only [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hstEq],
      by simp only [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hstEq]⟩

private theorem encPostC_fuel_eq {K₁ K₂ : ℕ} {Δ : List PT} {a₁ a₂ : Expr pqxdhOps Δ (.prod encContTy (B 32))}
    {env : Env Δ} (ha : a₁.eval env = a₂.eval env)
    (h₁ : (a₂.eval env).1.2.2.2.2.2.2.1.length ≤ K₁) (h₂ : (a₂.eval env).1.2.2.2.2.2.2.1.length ≤ K₂) :
    (encPostC K₁ a₁).eval env = (encPostC K₂ a₂).eval env := by
  unfold encPostC
  refine letV_congr_eq ha fun av hav => letV_congr_eq rfl fun cv hcv => ?_
  rw [ha] at hav; iterate 5 refine letV_congr rfl fun _ => ?_
  refine letV_congr_eq rfl fun st hst => letV_congr rfl fun _ => letV_congr rfl fun _ =>
    letV_congr_eq rfl fun fa hfa => letV_congr_eq rfl fun ha' hha' => ?_
  have hstEq : st = (a₂.eval env).1.2.2.2.2 := by
    have hcEq : cv = (a₂.eval env).1 := by
      simpa [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hav] using hcv
    simpa [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hcEq] using hst
  have hfa1 : fa.1 = st.2.2.1 := by
    simpa [muPend, v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using congrArg Prod.fst hfa
  have hha1 : ha'.1 = st.2.2.1 := by
    simpa [muPend, v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using congrArg Prod.fst hha'
  dsimp only [Comp.eval]; congr 1
  simp only [Expr.eval, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.boolOr, pendFilterE, pendHitE, eAny, v,
    Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hfa1, hha1, hstEq, take_eq_of_le h₁ h₂]

private theorem encPostC_leaves (K : ℕ) {n : ℕ} {Δ : List PT} (a : Expr pqxdhOps Δ (.prod encContTy
    (B 32))) (env : Env Δ)
    (hK : (a.eval env).1.2.2.2.2.1.length ≤ n + 1) (hC : (a.eval env).1.2.2.2.2.2.1.length ≤ n)
    (hP : (a.eval env).1.2.2.2.2.2.2.1.length ≤ n) :
    AllLeaves (fun ep => MuValBounded (n + 1) ep.2) ((encPostC K a).eval env) := by
  unfold encPostC
  refine letV_allLeaves_eq fun av hav => letV_allLeaves_eq fun cv hcv => ?_
  iterate 5 refine letV_allLeaves fun _ => ?_
  refine letV_allLeaves_eq fun st hst => letV_allLeaves fun _ => letV_allLeaves fun _ =>
    letV_allLeaves_eq fun fa hfa => letV_allLeaves fun _ => ret_allLeaves ?_
  have hstEq : st = (a.eval env).1.2.2.2.2 := by
    have hcEq : cv = (a.eval env).1 := by
      simpa [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hav] using hcv
    simpa [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hcEq] using hst
  have hfa1 : fa.1 = st.2.2.1 := by
    simpa [muPend, v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using congrArg Prod.fst hfa
  dsimp only [muMk, muKeys, muChal, v, Expr.eval, Ext.step_wk, Ext.refl_wk, List.length_cons]
  exact ⟨by simpa [env_get_succ, env_get_zero, hstEq] using hK,
    by simpa [env_get_succ, env_get_zero, hstEq] using Nat.succ_le_succ hC,
    Nat.le_trans (pendFilterE_len_le _ _) (by simpa [env_get_succ, env_get_zero, hfa1, hstEq] using Nat.le_trans hP (Nat.le_succ n))⟩

private theorem hmEncPreIdC_fuel_eq {K₁ K₂ n : ℕ} {Δ : List PT}
    {a₁ a₂ : Expr pqxdhOps Δ (.prod .nat (.prod muKeyIdTy (.prod (B 8318) (.prod (B authMaxMsgLen) muStTy))))}
    {env : Env Δ} (ha : a₁.eval env = a₂.eval env) (hMu : MuValBounded n
        (a₂.eval env).2.2.2.2) (h₁ : n ≤ K₁) (h₂ : n ≤ K₂) :
    (hmEncPreIdC K₁ a₁).eval env = (hmEncPreIdC K₂ a₂).eval env := by
  unfold hmEncPreIdC
  refine letV_congr_eq ha fun av hav => ?_; rw [ha] at hav
  iterate 4 refine letV_congr rfl fun _ => ?_
  refine letV_congr_eq rfl fun st0 hst0 => ?_
  have hst0Eq : st0 = (a₂.eval env).2.2.2.2 := by
    simpa [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hav] using hst0
  refine caseOptV_congr
    (by simp only [eFind, muChal, v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_zero, hst0Eq,
          take_eq_of_le (Nat.le_trans hMu.chal_le h₁) (Nat.le_trans hMu.chal_le h₂)])
    (bindV_congr_leaves
      (hmKeyIdC_fuel_eq rfl
          (by simpa [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hst0Eq] using Nat.le_trans hMu.keys_le h₁)
        (by simpa [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hst0Eq] using Nat.le_trans hMu.keys_le h₂))
      (hmKeyIdC_leaves K₁ _ _ (n := n)
          (by simpa [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hst0Eq] using hMu.keys_le))
      fun _ _ => rfl) fun _ => rfl

private theorem hmEncPreIdC_leaves (K : ℕ) {n : ℕ} {Δ : List PT}
    (a : Expr pqxdhOps Δ (.prod .nat (.prod muKeyIdTy (.prod (B 8318) (.prod (B authMaxMsgLen) muStTy)))))
    (env : Env Δ) (hMu : MuValBounded n (a.eval env).2.2.2.2) :
    AllLeaves (fun (e : encPreTy.denote) => match e with
      | .inl l => MuValBounded (n + 1) l.2
      | .inr c => c.1.2.2.2.2.1.length ≤ n + 1 ∧ c.1.2.2.2.2.2.1.length ≤ n ∧ c.1.2.2.2.2.2.2.1.length ≤ n)
      ((hmEncPreIdC K a).eval env) := by
  unfold hmEncPreIdC
  refine letV_allLeaves_eq fun av hav => ?_; iterate 4 refine letV_allLeaves fun _ => ?_
  refine letV_allLeaves_eq fun st0 hst0 => ?_
  have hst0Eq : st0 = (a.eval env).2.2.2.2 := by
    simpa [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hav] using hst0
  refine caseOptV_allLeaves ?_ fun _ => ret_allLeaves (by simpa [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hst0Eq] using hMu.mono (Nat.le_succ n))
  refine bindV_allLeaves (hmKeyIdC_leaves K _ _ (n := n)
      (by simpa [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hst0Eq] using hMu.keys_le))
    fun kr ⟨hKrK, hKrC, hKrP⟩ => letV_allLeaves fun _ => letV_allLeaves fun _ => letV_allLeaves_eq fun st hst =>
    bindV_allLeaves_const fun _ => letV_allLeaves_eq fun cv hcv => ?_
  have hKrC' : kr.2.2.1 = (a.eval env).2.2.2.2.2.1 := by
    simpa [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hst0Eq] using hKrC
  have hKrP' : kr.2.2.2.1 = (a.eval env).2.2.2.2.2.2.1 := by
    simpa [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hst0Eq] using hKrP
  have hstEq : st = kr.2 := by simpa [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hst
  have hcSt : cv.2.2.2.2 = kr.2 := by
    simpa [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero,
        hstEq] using congrArg (fun x => x.2.2.2.2) hcv
  refine ite_allLeaves (bindV_allLeaves_const fun _ => ret_allLeaves ?_) (ite_allLeaves (ret_allLeaves ?_)
      (ret_allLeaves ?_))
  · simp only [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hcSt, hKrC', hKrP']
    exact ⟨hKrK, hMu.chal_le, hMu.pend_le⟩
  · simp only [v, Expr.eval, Ext.refl_wk, env_get_zero, hcSt, hKrC', hKrP']; exact ⟨hKrK, hMu.chal_le, hMu.pend_le⟩
  · simp only [muKeys, muChal, muPend, v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hstEq,
        hKrC', hKrP']
    exact ⟨hKrK, Nat.succ_le_succ hMu.chal_le, Nat.le_trans hMu.pend_le (Nat.le_succ n)⟩

private theorem finishIntC_leaves {n : ℕ} {Δ : List PT} (a : Expr pqxdhOps Δ intFinArgsTy) (env : Env Δ)
    (hb : AuthFixedValOnlineBounded n (a.eval env).1)
    (hRo : CacheStepAtMostOne (valRoCache (a.eval env).1.1.1) (valIpRoC (a.eval env).2.2.2.2.1))
    (hRoot : CacheStepAtMostOne (valRootRoCache (a.eval env).1.1.1) (valIpRootC (a.eval env).2.2.2.2.1)) :
    AllLeaves (fun r => FixedStepPost n (a.eval env).1 r.2) ((finishIntC a).eval env) := by
  unfold finishIntC
  refine letV_allLeaves_eq fun av hav => letV_allLeaves_eq fun fhst hfhst => ?_
  have hfhstEq : fhst = (a.eval env).1 := by
    simpa [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hav] using hfhst
  iterate 3 refine letV_allLeaves fun _ => ?_
  refine letV_allLeaves_eq fun pv hpv => ?_
  have hpvEq : pv = (a.eval env).2.2.2.2.1 := by
    simpa [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hav] using hpv
  iterate 2 refine letV_allLeaves fun _ => ?_
  refine letV_allLeaves_eq fun hst hhst => letV_allLeaves_eq fun st hst0 => ?_
  have hhstEq : hst = (a.eval env).1.1 := by
    simpa [ahsfHybrid, v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hfhstEq] using hhst
  have hstEq : st = (a.eval env).1.1.1 := by
    simpa [ahsBase, v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hhstEq] using hst0
  iterate 12 refine letV_allLeaves fun _ => ?_
  refine letV_allLeaves_eq fun roC hroC => letV_allLeaves_eq fun rootC hrootC => ?_
  have hroCEq : roC = valIpRoC (a.eval env).2.2.2.2.1 := by
    simpa [ipRoC, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.ipT3, valIpRoC, v, Expr.eval, Ext.step_wk,
        Ext.refl_wk, env_get_succ, env_get_zero, hpvEq] using hroC
  have hrootCEq : rootC = valIpRootC (a.eval env).2.2.2.2.1 := by
    simpa [ipRootC, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.ipT3, valIpRootC, v, Expr.eval, Ext.step_wk,
        Ext.refl_wk, env_get_succ, env_get_zero, hpvEq] using hrootC
  iterate 14 refine letV_allLeaves fun _ => ?_
  refine letV_allLeaves_eq fun idealS' hideal => letV_allLeaves_eq fun hst' hhst' => letV_allLeaves fun _ => ret_allLeaves ?_
  have hidealLen : idealS'.length ≤ n + 1 := by
    simp only [ahsIdealSessions, v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hhstEq] at hideal
    subst hideal; split_ifs
    · dsimp only [List.length_cons]; have := hb.idealSessions_le; omega
    · exact Nat.le_trans hb.idealSessions_le (Nat.le_succ n)
  dsimp only [ahsfUpd, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsfMkSlots, ahsfRecvCount, ahsfMkSaltCache,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsfSlots, v, Expr.eval, Ext.step_wk, Ext.refl_wk]
  simp only [env_get_succ, env_get_zero, hhst', hfhstEq]
  dsimp only [ahsUpd, ahsMk, stUpd, stMk, ahsBase, asSessions, asUsedSendSessions, ahsInitKemRecs,
    asPrincipals, asSpkBundles, asOpkEntries, asUsedRecvOPK, asUsedRecvNoOPK, asUsedKyberTriples,
    asSentOPKEvents, asSentNoOPKEvents, asRecvdOPKEvents, asRecvdNoOPKEvents, asAdvKeys,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asSecb, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asHasWonAuth,
    ahsRecvKemRecs, valRoCache, valRootRoCache, v, Expr.eval, Ext.step_wk, Ext.refl_wk]
  simp only [env_get_succ, env_get_zero, hhstEq, hstEq, hroCEq, hrootCEq]
  have hb1 := hb.base_le.mono (Nat.le_succ n)
  exact ⟨⟨⟨hb1.principals_le, hb1.spkBundles_le, hb1.opkEntries_le,
    by simpa only [List.length_cons] using Nat.succ_le_succ hb.base_le.sessions_le,
    by simpa only [List.length_cons] using Nat.succ_le_succ hb.base_le.usedSendSessions_le,
    hb1.usedRecvOPK_le, hb1.usedRecvNoOPK_le, hb1.seenKyberBaseKeys_le, hb1.sentOPKEvents_le,
    hb1.sentNoOPKEvents_le, hb1.recvdOPKEvents_le, hb1.recvdNoOPKEvents_le, hb1.advKeys_le⟩,
    by simpa only [List.length_cons] using Nat.succ_le_succ hb.initKemRecs_le,
    Nat.le_trans hb.recvKemRecs_le (Nat.le_succ n), hidealLen, Nat.le_trans hb.mkSaltCache_le (Nat.le_succ n)⟩, hRo, hRoot⟩

private theorem letV_eval_congr {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ₁ Γ₂ : List PT} {τ₁ τ₂ : PT}
    {e₁ : Expr pqxdhOps Γ₁ τ₁} {e₂ : Expr pqxdhOps Γ₂ τ₁}
    {k₁ : Var (τ₁ :: Γ₁) τ₁ → Comp pqxdhOps I (τ₁ :: Γ₁) τ₂}
    {k₂ : Var (τ₁ :: Γ₂) τ₁ → Comp pqxdhOps I (τ₁ :: Γ₂) τ₂}
    {env₁ : Env Γ₁} {env₂ : Env Γ₂}
    (he : e₁.eval env₁ = e₂.eval env₂)
    (hk : ∀ x : τ₁.denote, (k₁ .zero).eval (.cons x env₁) = (k₂ .zero).eval (.cons x env₂)) :
    (letV e₁ k₁).eval env₁ = (letV e₂ k₂).eval env₂ := by
  simp only [letV, eval_letC, he]; exact hk (e₂.eval env₂)

private theorem bindV_eval_congr {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ₁ Γ₂ : List PT} {τ₁ τ₂ : PT}
    {m₁ : Comp pqxdhOps I Γ₁ τ₁} {m₂ : Comp pqxdhOps I Γ₂ τ₁}
    {k₁ : Var (τ₁ :: Γ₁) τ₁ → Comp pqxdhOps I (τ₁ :: Γ₁) τ₂}
    {k₂ : Var (τ₁ :: Γ₂) τ₁ → Comp pqxdhOps I (τ₁ :: Γ₂) τ₂}
    {env₁ : Env Γ₁} {env₂ : Env Γ₂}
    (hm : m₁.eval env₁ = m₂.eval env₂)
    (hk : ∀ x : τ₁.denote, (k₁ .zero).eval (.cons x env₁) = (k₂ .zero).eval (.cons x env₂)) :
    (bindV m₁ k₁).eval env₁ = (bindV m₂ k₂).eval env₂ := by
  simp only [bindV, Comp.eval, hm]; exact congrArg _ (funext hk)

private theorem encPostC_eval_var0 (K : ℕ) {Δ : List PT}
    (a : Expr pqxdhOps Δ (.prod encContTy (B 32))) (env : Env Δ) :
    (encPostC K a).eval env =
      (encPostC K (Δ := [.prod encContTy (B 32)]) (.var .zero)).eval (.cons (a.eval env) .nil) := by
  unfold encPostC
  refine letV_eval_congr rfl fun _ => ?_
  iterate 11 refine letV_eval_congr rfl fun _ => ?_
  dsimp only [Comp.eval]; congr 1

private theorem optFst_eval_loc {Γ : List PT} {τ₁ τ₂ : PT}
    (o : Expr pqxdhOps Γ (.opt (.prod τ₁ τ₂))) (env : Env Γ) :
    (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.optFst o).eval env = (o.eval env).map Prod.fst := by
  simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.optFst, eCaseOpt, v, Expr.eval, Ext.wk, env_get_zero]
  cases o.eval env <;> rfl

private theorem finishIntC_eval_var0 {Δ : List PT}
    (a : Expr pqxdhOps Δ intFinArgsTy) (env : Env Δ) :
    (finishIntC a).eval env =
      (finishIntC (Δ := [intFinArgsTy]) (.var .zero)).eval (.cons (a.eval env) .nil) := by
  unfold finishIntC
  refine letV_eval_congr rfl fun _ => ?_
  iterate 33 refine letV_eval_congr rfl fun _ => ?_
  refine letV_eval_congr (by
    simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.peIkAPk,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbSpkId,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbOpkB?,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbPqspkId,
      optFst_eval_loc, v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_zero, env_get_succ]) fun _ => ?_
  refine letV_eval_congr rfl fun _ => ?_
  refine letV_eval_congr (by
    simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbIkB,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbSpkB,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbOpkB?,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbPqspkB,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.optSnd_eval,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesBeq_eval,
      v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_zero, env_get_succ]) fun _ => ?_
  refine letV_eval_congr rfl fun _ => ?_
  refine letV_eval_congr (by
    simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.peIkAPk,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbIkB,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbSpkB,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbOpkB?,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbPqspkB,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.optSnd_eval,
      ahsIdealSessions, v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_zero, env_get_succ]) fun _ => ?_
  refine letV_eval_congr (by
    simp only [asSessions, asUsedSendSessions, ahsInitKemRecs, ahsRecvKemRecs,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asSecb,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asHasWonAuth,
      asPrincipals, asSpkBundles, asOpkEntries, asUsedRecvOPK, asUsedRecvNoOPK,
      asUsedKyberTriples, asSentOPKEvents, asSentNoOPKEvents, asRecvdOPKEvents, asRecvdNoOPKEvents, asAdvKeys,
      v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_zero, env_get_succ]) fun _ => ?_
  refine letV_eval_congr (by
    simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.isSomeE_eval,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.aSendFresh,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.aSendUnfresh,
      v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_zero, env_get_succ]) fun _ => ?_
  simp only [Comp.eval, ahsfRecvCount, ahsfMkSaltCache,
    v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_zero, env_get_succ]

private theorem hmPostC_eval_var0 (K : ℕ) {Δ : List PT}
    (a : Expr pqxdhOps Δ (.prod hmSendContTy (B 32))) (env : Env Δ) :
    (hmPostC K a).eval env =
      (hmPostC K (Δ := [.prod hmSendContTy (B 32)]) (.var .zero)).eval (.cons (a.eval env) .nil) := by
  unfold hmPostC
  refine letV_eval_congr rfl fun _ => ?_
  iterate 8 refine letV_eval_congr rfl fun _ => ?_
  refine bindV_eval_congr (by
    conv_lhs => rw [encPostC_eval_var0]
    conv_rhs => rw [encPostC_eval_var0]
    rfl) fun _ => ?_
  refine bindV_eval_congr (by
    conv_lhs => rw [finishIntC_eval_var0]
    conv_rhs => rw [finishIntC_eval_var0]
    rfl) fun _ => ?_
  rfl

private theorem hmPostC_fuel_eq {K₁ K₂ : ℕ} {Δ : List PT} {a : Expr pqxdhOps Δ (.prod hmSendContTy (B 32))}
    {env : Env Δ} (h₁ : (a.eval env).1.2.2.2.2.2.2.2.2.2.2.2.1.length ≤ K₁) (h₂ :
        (a.eval env).1.2.2.2.2.2.2.2.2.2.2.2.1.length ≤ K₂) :
    (hmPostC K₁ a).eval env = (hmPostC K₂ a).eval env := by
  unfold hmPostC
  refine letV_congr_eq rfl fun av hav => letV_congr_eq rfl fun cv hcv => ?_
  iterate 6 refine letV_congr rfl fun _ => ?_
  refine letV_congr_eq rfl fun encv hencv => bindV_congr (encPostC_fuel_eq rfl ?_ ?_) fun _ => rfl
  all_goals
    have hcEq : cv = (a.eval env).1 := by
      simpa [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hav] using hcv
    have hencEq : encv = (a.eval env).1.2.2.2.2.2 := by
      simpa [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hcEq] using hencv
    simpa [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero,
        hencEq] using (by first | exact h₁ | exact h₂)

set_option maxHeartbeats 800000 in
private theorem hmPostC_leaves (K : ℕ) {n : ℕ} {fhst0 : authHybridStateFixedTy.denote}
    {Δ : List PT} (a : Expr pqxdhOps Δ (.prod hmSendContTy (B 32))) (env : Env Δ)
    (hb : AuthFixedValOnlineBounded n fhst0) (hCont : HmPreLeafInv n fhst0 (.inr ((a.eval env).1, none))) :
    AllLeaves (fun res => FixedStepPost n fhst0 res.1.2 ∧ MuValBounded (n + 1) res.2) ((hmPostC K a).eval env) := by
  obtain ⟨hFhst, hRo, hRoot, hK, hC, hP⟩ := hCont; unfold hmPostC
  refine letV_allLeaves_eq fun av hav => letV_allLeaves_eq fun cv hcv => ?_
  have hcEq : cv = (a.eval env).1 := by
    simpa [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hav] using hcv
  iterate 4 refine letV_allLeaves fun _ => ?_
  refine letV_allLeaves_eq fun pv hpv => letV_allLeaves_eq fun fhstv hfhstv => letV_allLeaves_eq fun encv hencv => ?_
  have hpvEq : pv = (a.eval env).1.2.2.2.1 := by
    simpa [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hcEq] using hpv
  have hfhstvEq : fhstv = fhst0 := by
    rw [← hFhst]; simpa [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hcEq] using hfhstv
  have hencEq : encv = (a.eval env).1.2.2.2.2.2 := by
    simpa [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hcEq] using hencv
  refine bindV_allLeaves (encPostC_leaves K _ _ (n := n)
      (by simpa [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hencEq] using hK)
      (by simpa [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hencEq] using hC)
      (by simpa [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hencEq] using hP)) fun ep hEp =>
    bindV_allLeaves (finishIntC_leaves _ _ (n := n)
      (by simpa [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hfhstvEq] using hb)
      (by simpa [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hfhstvEq, hpvEq] using hRo)
      (by simpa [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hfhstvEq, hpvEq] using hRoot)) fun r hR =>
    ret_allLeaves (by
      have hR' : FixedStepPost n fhst0 r.2 := by
        simpa [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hfhstvEq] using hR
      simp only [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero]; exact ⟨hR', hEp⟩)

private theorem intSendPrepKC_fuel_eq (S : Setup) {K_on K_ro K n nRo nRoot : ℕ} (opk : Bool)
    {Γ₁ Γ₂ Δ : List PT} (fhst : Var Γ₁ authHybridStateFixedTy) (x : Var Γ₂ sendQTy)
    [h₁_ext : Ext Γ₁ Δ] [Ext Γ₂ Δ] (env : Env Δ)
    (hb : AuthFixedValOnlineBounded n (env.get (h₁_ext.wk fhst)))
    (hRoB : (valRoCache (env.get (h₁_ext.wk fhst)).1.1).length ≤ nRo)
    (hRootB : (valRootRoCache (env.get (h₁_ext.wk fhst)).1.1).length ≤ nRoot)
    (hOn₁ : n ≤ K_on) (hOn₂ : n ≤ K) (hRo₁ : nRo ≤ K_ro) (hRo₂ : nRo ≤ K) (hRoot₁ : nRoot ≤ K_ro) (hRoot₂ : nRoot ≤ K) :
    (intSendPrepKC S K_on K_ro opk fhst x).eval env = (intSendPrepC S K opk fhst x).eval env := by
  unfold intSendPrepKC intSendPrepC
  refine letV_congr_eq rfl fun hst hhst => letV_congr_eq rfl fun st hstEq0 => ?_
  have hstEq : st = (env.get (h₁_ext.wk fhst)).1.1 := by
    have hhstEq : hst = (env.get (h₁_ext.wk fhst)).1 := by
      simpa [ahsfHybrid, v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hhst
    simpa [ahsBase, v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hhstEq] using hstEq0
  have hbSt : AuthBaseValOnlineBounded n st := hstEq ▸ hb.base_le
  iterate 4 refine letV_congr rfl fun _ => ?_
  refine ite_congr_eval rfl rfl (ite_congr_eval
    (by simp only [eAny, asUsedSendSessions, v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero,
          take_eq_of_le (Nat.le_trans hbSt.usedSendSessions_le hOn₁) (Nat.le_trans hbSt.usedSendSessions_le hOn₂)]) rfl
    (caseOptV_congr
      (by simp only [eFind, asPrincipals, v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero,
            take_eq_of_le (Nat.le_trans hbSt.principals_le hOn₁) (Nat.le_trans hbSt.principals_le hOn₂)]) rfl fun _ =>
      letV_congr rfl fun _ => bindV_congr (findHonestC_prf_fuel_eq S _ _ _
          (by simpa [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hbSt) hOn₁ hOn₂) fun _ =>
      letV_congr rfl fun _ => ite_congr_eval rfl rfl (letV_congr rfl fun _ =>
      bindV_congr (koskBundleOkC_fuel_eq S _ _ _
          (by simpa [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hbSt) hOn₁ hOn₂) fun _ =>
      ite_congr_eval rfl rfl ?_)))
  iterate 4 refine bindV_congr rfl fun _ => ?_
  refine letV_congr rfl fun _ => bindV_congr rfl fun _ => bindV_congr rfl fun _ =>
    ite_congr_eval rfl rfl (bindV_congr rfl fun _ => caseOptV_congr rfl rfl fun _ =>
    letV_congr rfl fun _ => letV_congr rfl fun _ => bindV_congr rfl fun _ =>
    bindV_congr (checkBundleProvenanceExactC_fuel_eq S _ _ _
        (by simpa [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hbSt) hOn₁ hOn₂) fun _ =>
    bindV_congr (spkHonIdealFromPeerC_fuel_eq S _ _ _ _
        (by simpa [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hbSt) hOn₁ hOn₂) fun _ =>
    letV_congr rfl fun _ => ?_)
  iterate 4 refine bindV_congr rfl fun _ => ?_
  iterate 2 refine letV_congr rfl fun _ => ?_
  iterate 2 refine bindV_congr rfl fun _ => ?_
  exact bindV_congr (ite_congr_eval rfl rfl (hkdfRoC_fuel_eq _ _ _
      (by simpa [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hstEq] using hRoB) hRo₁ hRo₂)) fun _ =>
    letV_congr rfl fun _ => letV_congr rfl fun _ =>
    bindV_congr (ite_congr_eval rfl rfl (rootRoC_fuel_eq _ _ _ _
        (by simpa [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hstEq] using hRootB) hRoot₁ hRoot₂)) fun _ => rfl

private theorem intSendPrepC_leaves (S : Setup) (K : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List PT} (fhst : Var Γ₁ authHybridStateFixedTy) (x : Var Γ₂ sendQTy)
    [h₁_ext : Ext Γ₁ Δ] [Ext Γ₂ Δ] (env : Env Δ)
    (hRoK : (valRoCache (env.get (h₁_ext.wk fhst)).1.1).length ≤ K)
    (hRootK : (valRootRoCache (env.get (h₁_ext.wk fhst)).1.1).length ≤ K) :
    let fhst0 := env.get (h₁_ext.wk fhst)
    AllLeaves (fun (p? : Option intPrepTy.denote) => match p? with
      | none => True | some p => CacheStepAtMostOne (valRoCache fhst0.1.1) (valIpRoC p) ∧ CacheStepAtMostOne (valRootRoCache fhst0.1.1) (valIpRootC p))
      ((intSendPrepC S K opk fhst x).eval env) := by
  intro fhst0; unfold intSendPrepC
  refine letV_allLeaves_eq fun hst hhst => letV_allLeaves_eq fun st hstEq0 => ?_
  have hstEq : st = fhst0.1.1 := by
    have hhstEq : hst = fhst0.1 := by
      simpa [ahsfHybrid, v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, fhst0] using hhst
    simpa [ahsBase, v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hhstEq] using hstEq0
  iterate 4 refine letV_allLeaves fun _ => ?_
  refine ite_allLeaves (ret_allLeaves trivial) (ite_allLeaves (ret_allLeaves trivial)
    (caseOptV_allLeaves (ret_allLeaves trivial) fun _ => letV_allLeaves fun _ => bindV_allLeaves_const fun _ =>
    letV_allLeaves fun _ => ite_allLeaves (ret_allLeaves trivial) (letV_allLeaves fun _ => bindV_allLeaves_const fun _ =>
    ite_allLeaves (ret_allLeaves trivial) ?_)))
  iterate 4 refine bindV_allLeaves_const fun _ => ?_
  refine letV_allLeaves fun _ => bindV_allLeaves_const fun _ => bindV_allLeaves_const fun _ =>
    ite_allLeaves (ret_allLeaves trivial) (bindV_allLeaves_const fun _ => caseOptV_allLeaves
        (ret_allLeaves trivial) fun _ => ?_)
  iterate 2 refine letV_allLeaves fun _ => ?_
  iterate 3 refine bindV_allLeaves_const fun _ => ?_
  refine letV_allLeaves fun _ => ?_
  iterate 4 refine bindV_allLeaves_const fun _ => ?_
  iterate 2 refine letV_allLeaves fun _ => ?_
  iterate 2 refine bindV_allLeaves_const fun _ => ?_
  refine bindV_allLeaves (ite_allLeaves (P := fun (drOut : _ × _) => CacheStepAtMostOne (valRoCache fhst0.1.1) drOut.2)
      (bindV_allLeaves_const fun _ => ret_allLeaves
          (by simpa [asRoCache, valRoCache, v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hstEq] using CacheStepAtMostOne.refl (valRoCache fhst0.1.1)))
      (AllLeaves_of_mem_support fun p hp => by
        have := hkdfRoC_step _ _ _ (by simpa [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hstEq] using hRoK) p hp
        simpa [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hstEq] using this))
    fun drOut hDrStep => letV_allLeaves fun _ => letV_allLeaves_eq fun roC' hroC' => ?_
  have hroCStep : CacheStepAtMostOne (valRoCache fhst0.1.1) roC' := by
    rwa [show roC' = drOut.2 by simpa [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hroC']
  refine bindV_allLeaves (ite_allLeaves (P := fun (rkOut : _ × _) => CacheStepAtMostOne
      (valRootRoCache fhst0.1.1) rkOut.2)
      (bindV_allLeaves_const fun _ => bindV_allLeaves_const fun _ => ret_allLeaves
          (by simpa [asRootRoCache, valRootRoCache, v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hstEq] using CacheStepAtMostOne.refl (valRootRoCache fhst0.1.1)))
      (AllLeaves_of_mem_support fun p hp => by
        have := rootRoC_step _ _ _ _ (by simpa [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hstEq] using hRootK) p hp
        simpa [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hstEq] using this))
    fun rkOut hRkStep => letV_allLeaves fun _ => letV_allLeaves fun _ => letV_allLeaves_eq fun rootC' hrootC' => ?_
  have hrootCStep : CacheStepAtMostOne (valRootRoCache fhst0.1.1) rootC' := by
    rwa [show rootC' = rkOut.2 by simpa [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hrootC']
  refine bindV_allLeaves_const fun _ => letV_allLeaves fun _ => letV_allLeaves fun _ =>
    bindV_allLeaves_const fun _ => caseOptV_allLeaves (ret_allLeaves trivial) fun _ =>
    letV_allLeaves fun _ => letV_allLeaves fun _ => letV_allLeaves fun _ => ret_allLeaves ?_
  simp only [valIpRoC, valIpRootC, v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero]
  exact ⟨hroCStep, hrootCStep⟩

private theorem hmSendKC_fuel_eq (S : Setup) {K_on K_ro K n nRo nRoot : ℕ} (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT} (jt : Var Γ₁ .nat) (fhst : Var Γ₂ authHybridStateFixedTy) (mst : Var Γ₃ muStTy) (x : Var Γ₄ sendQTy)
    [Ext Γ₁ Δ] [h₂_ext : Ext Γ₂ Δ] [h₃_ext : Ext Γ₃ Δ] [Ext Γ₄ Δ] (env : Env Δ)
    (hb : AuthFixedValOnlineBounded n (env.get (h₂_ext.wk fhst)))
    (hRoB : (valRoCache (env.get (h₂_ext.wk fhst)).1.1).length ≤ nRo)
    (hRootB : (valRootRoCache (env.get (h₂_ext.wk fhst)).1.1).length ≤ nRoot)
    (hMu : MuValBounded n (env.get (h₃_ext.wk mst)))
    (hOn₁ : n ≤ K_on) (hOn₂ : n ≤ K) (hRo₁ : nRo ≤ K_ro) (hRo₂ : nRo ≤ K) (hRoot₁ : nRoot ≤ K_ro) (hRoot₂ : nRoot ≤ K) :
    (hmSendKC S K_on K_ro opk jt fhst mst x).eval env = (hmSendC S K opk jt fhst mst x).eval env := by
  unfold hmSendKC hmSendC
  refine ite_congr_eval rfl rfl (bindV_congr
      (intSendPrepKC_fuel_eq S opk fhst x env hb hRoB hRootB hOn₁ hOn₂ hRo₁ hRo₂ hRoot₁ hRoot₂)
    fun _ => caseOptV_congr rfl rfl fun _ => ?_)
  unfold hmSendTailC; iterate 5 refine letV_congr rfl fun _ => ?_
  exact ite_congr_eval rfl (bindV_congr (hmEncPreIdC_fuel_eq rfl
      (by simpa [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hMu) hOn₁ hOn₂) fun _ => rfl) rfl

private theorem hmSendC_leaves (S : Setup) (K : ℕ) {n : ℕ} (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT} (jt : Var Γ₁ .nat) (fhst : Var Γ₂ authHybridStateFixedTy) (mst : Var Γ₃ muStTy) (x : Var Γ₄ sendQTy)
    [Ext Γ₁ Δ] [h₂_ext : Ext Γ₂ Δ] [h₃_ext : Ext Γ₃ Δ] [Ext Γ₄ Δ] (env : Env Δ)
    (hb : AuthFixedValOnlineBounded n (env.get (h₂_ext.wk fhst)))
    (hRoK : (valRoCache (env.get (h₂_ext.wk fhst)).1.1).length ≤ K)
    (hRootK : (valRootRoCache (env.get (h₂_ext.wk fhst)).1.1).length ≤ K)
    (hMu : MuValBounded n (env.get (h₃_ext.wk mst))) :
    AllLeaves (HmPreLeafInv n (env.get (h₂_ext.wk fhst))) ((hmSendC S K opk jt fhst mst x).eval env) := by
  set fhst0 := env.get (h₂_ext.wk fhst)
  have hSelfPost : FixedStepPost n fhst0 fhst0 := ⟨hb.mono (Nat.le_succ n), CacheStepAtMostOne.refl _,
      CacheStepAtMostOne.refl _⟩
  have hMu1 : MuValBounded (n + 1) (env.get (h₃_ext.wk mst)) := hMu.mono (Nat.le_succ n)
  unfold hmSendC
  refine ite_allLeaves (ret_allLeaves
      (by dsimp only [HmPreLeafInv, v, Expr.eval, Ext.step_wk, Ext.refl_wk]; exact ⟨hSelfPost, hMu1⟩))
    (bindV_allLeaves (intSendPrepC_leaves S K opk fhst x env hRoK hRootK) fun p? hp? =>
      caseOptV_allLeaves_eq (ret_allLeaves
          (by dsimp only [HmPreLeafInv, v, Expr.eval, Ext.step_wk, Ext.refl_wk]; simp only [env_get_succ]; exact ⟨hSelfPost, hMu1⟩))
        fun p hpEq => ?_)
  have hpVal : p? = some p := by simpa [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hpEq
  rw [hpVal] at hp?; rcases hp? with ⟨hpRo, hpRoot⟩
  unfold hmSendTailC; iterate 5 refine letV_allLeaves fun _ => ?_
  refine ite_allLeaves ?_ ?_
  · refine bindV_allLeaves (hmEncPreIdC_leaves K _ _ (n := n)
        (by simpa [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hMu))
      fun e he => caseSumV_allLeaves_eq (fun l hl => ?_) (fun cont hcont => ?_)
    · rw [show e = .inl l by simpa [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hl] at he
      refine bindV_allLeaves (finishIntC_leaves _ _ (n := n)
          (by simpa [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hb)
          (by simpa [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hpRo)
          (by simpa [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hpRoot)) fun r hr =>
        ret_allLeaves (by
          have hr' : FixedStepPost n fhst0 r.2 := by
            simpa [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, fhst0] using hr
          simp only [HmPreLeafInv, v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero]; exact ⟨hr', he⟩)
    · rw [show e = .inr cont by simpa [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hcont] at he
      refine ret_allLeaves (by simp only [HmPreLeafInv, v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero]; exact ⟨rfl, hpRo, hpRoot, he.1, he.2.1, he.2.2⟩)
  · refine bindV_allLeaves_const fun _ => bindV_allLeaves_const fun _ => bindV_allLeaves (finishIntC_leaves _ _ (n := n)
        (by simpa [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hb)
        (by simpa [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hpRo)
        (by simpa [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hpRoot)) fun r hr =>
      ret_allLeaves (by
        have hr' : FixedStepPost n fhst0 r.2 := by
          simpa [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, fhst0] using hr
        simp only [HmPreLeafInv, v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero]; exact ⟨hr', hMu1⟩)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
private theorem hmSendC_eval_ren4 (S : Setup) (K : ℕ) (opk : Bool) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (jt : Var Γ₁ .nat) (fhst : Var Γ₂ authHybridStateFixedTy) (mst : Var Γ₃ muStTy) (x : Var Γ₄ sendQTy)
    [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] [h₃ : Ext Γ₃ Δ] [h₄ : Ext Γ₄ Δ] (env : Env Δ) :
    (hmSendC S K opk jt fhst mst x).eval env =
      (hmSendC S K opk (Γ₁ := [.nat, authHybridStateFixedTy, muStTy, sendQTy]) (Γ₂ := [authHybridStateFixedTy, muStTy,
          sendQTy])
        (Γ₃ := [muStTy, sendQTy]) (Γ₄ := [sendQTy]) (Δ := [.nat, authHybridStateFixedTy, muStTy,
            sendQTy]) .zero .zero .zero .zero).eval
        (.cons (env.get (h₁.wk jt)) (.cons (env.get (h₂.wk fhst)) (.cons (env.get (h₃.wk mst)) (.cons (env.get
            (h₄.wk x)) .nil)))) :=
  eval_ren4_eq (h₁.wk jt) (h₂.wk fhst) (h₃.wk mst) (h₄.wk x) _ _ env (by cases opk <;> rfl)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
private theorem hmRecvC_eval_ren4 (S : Setup) (K : ℕ) (opk : Bool) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (jt : Var Γ₁ .nat) (fhst : Var Γ₂ authHybridStateFixedTy) (mst : Var Γ₃ muStTy) (x : Var Γ₄ recvQTy)
    [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] [h₃ : Ext Γ₃ Δ] [h₄ : Ext Γ₄ Δ] (env : Env Δ) :
    (hmRecvC S K opk jt fhst mst x).eval env =
      (hmRecvC S K opk (Γ₁ := [.nat, authHybridStateFixedTy, muStTy, recvQTy]) (Γ₂ := [authHybridStateFixedTy, muStTy,
          recvQTy])
        (Γ₃ := [muStTy, recvQTy]) (Γ₄ := [recvQTy]) (Δ := [.nat, authHybridStateFixedTy, muStTy,
            recvQTy]) .zero .zero .zero .zero).eval
        (.cons (env.get (h₁.wk jt)) (.cons (env.get (h₂.wk fhst)) (.cons (env.get (h₃.wk mst)) (.cons (env.get
            (h₄.wk x)) .nil)))) :=
  eval_ren4_eq (h₁.wk jt) (h₂.wk fhst) (h₃.wk mst) (h₄.wk x) _ _ env (by cases opk <;> rfl)

set_option maxHeartbeats 400000 in
set_option linter.constructorNameAsVariable false in
private theorem hmOnlineArm_sim (S : Setup) (b : QueryBudget) {arg : PT}
    (stepKC stepOldC : ∀ {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ],
      Var Γ₁ .nat → Var Γ₂ authHybridStateFixedTy → Var Γ₃ muStTy → Var Γ₄ arg → Comp pqxdhOps pqPrimIface Δ hmPreTy)
    (c : Fin 4 → ℕ) (s' : authHmShadowStTy.denote) (t : AuthQuery S) {xAtom : (embedTy arg).denote}
    (hOn : authSimPred S 0 t)
    (hPreOld : (hmPre1KeyC S b.q_total).eval
        (.cons (projVal hmStTy s'.1) (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc t) .nil)) =
      (stepOldC (Γ₁ := [.nat, authHybridStateFixedTy, muStTy, arg]) (Γ₂ := [authHybridStateFixedTy, muStTy, arg])
        (Γ₃ := [muStTy, arg]) (Γ₄ := [arg]) (Δ := [.nat, authHybridStateFixedTy, muStTy,
            arg]) .zero .zero .zero .zero).eval
        (.cons s'.1.1 (.cons (projVal authHybridStateFixedTy s'.1.2.1) (.cons (projVal muStTy s'.1.2.2) (.cons
            (projVal arg xAtom) .nil)))))
    (hEvalKC : ∀ {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT} [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] [h₃ : Ext Γ₃ Δ] [h₄ : Ext Γ₄ Δ]
      (jt : Var Γ₁ .nat) (fhst : Var Γ₂ authHybridStateFixedTy) (mst : Var Γ₃ muStTy) (x : Var Γ₄ arg) (env5 : Env Δ),
      env5.get (h₁.wk jt) = s'.1.1 → env5.get (h₂.wk fhst) = projVal authHybridStateFixedTy s'.1.2.1 →
      env5.get (h₃.wk mst) = projVal muStTy s'.1.2.2 → env5.get (h₄.wk x) = projVal arg xAtom →
      (stepKC jt fhst mst x).eval env5 =
        (stepOldC (Γ₁ := [.nat, authHybridStateFixedTy, muStTy, arg]) (Γ₂ := [authHybridStateFixedTy, muStTy, arg])
          (Γ₃ := [muStTy, arg]) (Γ₄ := [arg]) (Δ := [.nat, authHybridStateFixedTy, muStTy,
              arg]) .zero .zero .zero .zero).eval
          (.cons s'.1.1 (.cons (projVal authHybridStateFixedTy s'.1.2.1) (.cons (projVal muStTy s'.1.2.2) (.cons
              (projVal arg xAtom) .nil)))))
    (hLeaves : AllLeaves (HmPreLeafInv (c 0) (projVal authHybridStateFixedTy s'.1.2.1))
        ((stepOldC (Γ₁ := [.nat, authHybridStateFixedTy, muStTy, arg]) (Γ₂ := [authHybridStateFixedTy, muStTy, arg])
          (Γ₃ := [muStTy, arg]) (Γ₄ := [arg]) (Δ := [.nat, authHybridStateFixedTy, muStTy,
              arg]) .zero .zero .zero .zero).eval
          (.cons s'.1.1 (.cons (projVal authHybridStateFixedTy s'.1.2.1) (.cons (projVal muStTy s'.1.2.2) (.cons
              (projVal arg xAtom) .nil))))))
    (hroom : ∀ j : Fin 4, authSimPred S j t → c j + 1 ≤ authSimBounds b j) (hInv : AuthHmInv S b c s') :
    let F := AuthKindFuels.ofBudget S b
    let ρ := Env.cons xAtom (.cons s' (.cons ((authCodec S).qenc t) .nil))
    let arm : Comp pqAtomicOps pqPrfHmacIface [embedTy arg, .prod (embedTy hmStTy) roBothAvlTy, (authCodec S).Q]
        (.prod (authCodec S).R (.prod (embedTy hmStTy) roBothAvlTy)) :=
      .bind (liftPrfHmac1 (letV (.fst (.var .zero)) fun s => letV (.snd (.var (.succ .zero))) fun x =>
           letV (.fst (v s)) fun jt => letV (.fst (.snd (v s))) fun fhst => letV (.snd (.snd (v s))) fun mst =>
           bindV (liftPrimComp (stepKC jt fhst mst x)) fun _pre => hmPostRunC F.K_on (.succ (.succ
               (.succ .zero))) .zero)
          (.pair (.fst .v1) .v0))
        (.bind (syncRoBothC F.K_cap (fixedRoCacheE (.fst (.snd (.snd .v0)))) (fixedRootRoCacheE (.fst (.snd
            (.snd .v0)))) (.snd .v2))
          (.ret (.pair (.fst .v1) (.pair (.snd .v1) .v0))))
    Prod.map id forgetHm <$> arm.eval ρ =
      (prfHmacOldAtomicProg S b).handle.eval (.cons (forgetHm s') (.cons ((authCodec S).qenc t) .nil)) ∧
    ∀ p ∈ support (arm.eval ρ), AuthHmInv S b (bumpPred (authSimPred S) c t) p.2 := by
  intro F ρ arm
  have ⟨hnOn, hRoStepB, hRootStepB, hKroCap⟩ := AuthCounterInv.online_step_bounds hInv.counter_inv hOn hroom
  have hKonQ := AuthKindFuels.K_on_le_q_total S b
  set fhst0 := projVal authHybridStateFixedTy s'.1.2.1
  have hFhst0Emb : embedVal authHybridStateFixedTy fhst0 = s'.1.2.1 := embedVal_projVal authHybridStateFixedTy s'.1.2.1
  have hb0 : AuthFixedValOnlineBounded (c 0) fhst0 := by
    rw [← AuthFixedAtomOnlineBounded.iff_embedVal, hFhst0Emb]; exact hInv.shadow_ok.fixed_ok.online_le
  let innerK : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface [.prod hmStTy arg] (.prod authRespTy hmStTy) :=
    letV (.fst (.var .zero)) fun s => letV (.snd (.var (.succ .zero))) fun x =>
    letV (.fst (v s)) fun jt => letV (.fst (.snd (v s))) fun fhst => letV (.snd (.snd (v s))) fun mst =>
    bindV (liftPrimComp (stepKC jt fhst mst x)) fun _pre => hmPostRunC F.K_on (.succ (.succ (.succ .zero))) .zero
  have hInnerEq :
      innerK.eval (.cons (projVal hmStTy s'.1, projVal arg xAtom) .nil) =
        (hmHandle1KeyC S b.q_total).eval (.cons (projVal hmStTy s'.1) (.cons
            ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc t) .nil)) ∧
      ∀ z ∈ support (innerK.eval (.cons (projVal hmStTy s'.1, projVal arg xAtom) .nil)),
        FixedStepPost (c 0) fhst0 z.2.2.1 ∧ MuValBounded (c 0 + 1) z.2.2.2 := by
    dsimp only [innerK, hmHandle1KeyC, letV]; iterate 5 rw [eval_letC]
    dsimp only [bindV, Comp.eval, Expr.eval, v, Ext.step_wk, Ext.refl_wk]; simp only [env_get_succ, env_get_zero]
    have hStepEq := (hEvalKC (Γ₁ := [.nat, arg, hmStTy, .prod hmStTy arg])
      (Γ₂ := [authHybridStateFixedTy, .nat, arg, hmStTy, .prod hmStTy arg])
      (Γ₃ := [muStTy, authHybridStateFixedTy, .nat, arg, hmStTy, .prod hmStTy arg])
      (Γ₄ := [arg, hmStTy, .prod hmStTy arg])
      (Δ := [muStTy, authHybridStateFixedTy, .nat, arg, hmStTy, .prod hmStTy arg]) .zero .zero .zero .zero
      (.cons (projVal muStTy s'.1.2.2) (.cons fhst0 (.cons s'.1.1 (.cons (projVal arg xAtom) (.cons
          (projVal hmStTy s'.1) (.cons (projVal hmStTy s'.1, projVal arg xAtom) .nil))))))
      rfl rfl rfl rfl).trans hPreOld.symm
    rw [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.liftPrimComp_prfHmac_eval]
    erw [hStepEq]
    rw [← _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.liftPrimComp_prfHmac_eval]
    have hPreSupp : ∀ pre ∈ support ((liftPrimComp (C := hmacPrfOracle) (hmPre1KeyC S b.q_total)).eval
          (.cons (projVal hmStTy s'.1) (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc t) .nil))),
        HmPreLeafInv (c 0) fhst0 pre := fun pre hpre => by
      obtain ⟨pre0, hpre0, rfl⟩ := mem_support_liftPrimComp _ _ pre hpre
      rw [hPreOld] at hpre0
      exact AllLeaves_mem_support hLeaves hpre0
    refine ⟨OracleComp.bind_congr_of_forall_mem_support _ fun pre hpre => ?_, fun z hz => ?_⟩
    · have hInvPre := hPreSupp pre hpre; rw [eval_letC]
      cases pre with
      | inl r =>
        simp only [hmPostRunC, caseSumV, v, Comp.eval, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ,
            env_get_zero]
      | inr cont =>
        simp only [hmPostRunC, caseSumV, bindV, hmContX0E, queryHmacEval, v, Comp.eval, Expr.eval, Ext.step_wk,
            Ext.refl_wk, env_get_succ, env_get_zero]
        refine congrArg _ (funext fun _ => bind_const_congr ?_)
        rw [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.liftPrimComp_prfHmac_eval,
          _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.liftPrimComp_prfHmac_eval]
        apply congrArg _root_.SignalPqxdh.Security.embedPrim
        conv_lhs => rw [hmPostC_eval_var0]
        conv_rhs => rw [hmPostC_eval_var0]
        simp only [Expr.eval, env_get_zero, env_get_succ]
        refine hmPostC_fuel_eq ?_ ?_
        · simpa only [Expr.eval, Env.get] using Nat.le_trans hInvPre.2.2.2.2.2 (Nat.le_trans (Nat.le_succ _) hnOn)
        · simpa only [Expr.eval, Env.get] using Nat.le_trans hInvPre.2.2.2.2.2 (Nat.le_trans (Nat.le_succ _) (Nat.le_trans hnOn hKonQ))
    · erw [mem_support_bind_iff] at hz; rcases hz with ⟨pre, hpre, hz⟩; have hInvPre := hPreSupp pre hpre
      cases pre with
      | inl r =>
        simp only [hmPostRunC, caseSumV, v, Comp.eval, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ,
            env_get_zero, support_pure, Set.mem_singleton_iff] at hz
        subst hz; exact hInvPre
      | inr cont =>
        dsimp only [hmPostRunC, caseSumV, bindV, v, Comp.eval, Expr.eval, Ext.step_wk, Ext.refl_wk] at hz
        erw [mem_support_bind_iff] at hz; rcases hz with ⟨_, _, hz⟩
        erw [mem_support_bind_iff] at hz; rcases hz with ⟨res, hres, hz⟩
        simp only [env_get_succ, env_get_zero, support_pure, Set.mem_singleton_iff] at hz; subst hz
        obtain ⟨res0, hres0, rfl⟩ := mem_support_liftPrimComp _ _ res hres
        exact AllLeaves_mem_support (hmPostC_leaves F.K_on _ _ hb0
            (by simpa [HmPreLeafInv, v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hInvPre)) hres0
  have hLiftEval : (liftPrfHmac1 innerK (.pair (.fst .v1) .v0)).eval ρ =
      embedVal (.prod authRespTy hmStTy) <$> innerK.eval (.cons (projVal hmStTy s'.1, projVal arg xAtom) .nil) := by
    rw [liftPrfHmac1_eval]; rfl
  have hSyncEach : ∀ y ∈ support ((liftPrfHmac1 innerK (.pair (.fst .v1) .v0)).eval ρ),
      ∃ avls' : roBothAvlTy.denote,
        (syncRoBothC (I := pqPrfHmacIface) F.K_cap (fixedRoCacheE (.fst (.snd (.snd .v0)))) (fixedRootRoCacheE (.fst
            (.snd (.snd .v0)))) (.snd .v2)).eval (.cons y ρ) = pure avls' ∧
        AuthHmShadowAt S b (c 0 + 1) (c 0 + 1 + c 1) (c 0 + 1 + c 2) (y.2, avls') := fun y hy => by
    rw [hLiftEval] at hy; obtain ⟨z, hz, rfl⟩ := OracleComp.mem_support_map_peel _ _ hy
    obtain ⟨⟨hFixed1, hRoS, hRootS⟩, hMu1⟩ := hInnerEq.2 z hz
    have hPreSt : s'.1.2.1.1.1 = embedVal authStateTy fhst0.1.1 := by rw [← hFhst0Emb]; rfl
    have hRoS' : CacheStepAtMostOne (atomRoCache s'.1.2.1.1.1) (atomRoCache (embedVal
        (.prod authRespTy hmStTy) z).2.2.1.1.1) := by
      change CacheStepAtMostOne (atomRoCache s'.1.2.1.1.1) (atomRoCache (embedVal authStateTy z.2.2.1.1.1))
      rw [hPreSt, atomRoCache_embedVal, atomRoCache_embedVal]; exact hRoS
    have hRootS' : CacheStepAtMostOne (atomRootRoCache s'.1.2.1.1.1) (atomRootRoCache (embedVal
        (.prod authRespTy hmStTy) z).2.2.1.1.1) := by
      change CacheStepAtMostOne (atomRootRoCache s'.1.2.1.1.1) (atomRootRoCache (embedVal authStateTy z.2.2.1.1.1))
      rw [hPreSt, atomRootRoCache_embedVal, atomRootRoCache_embedVal]; exact hRootS
    have hRoLen1 : (atomRoCache (embedVal (.prod authRespTy hmStTy) z).2.2.1.1.1).length ≤ c 0 + 1 + c 1 := by
      have := hInv.shadow_ok.fixed_ok.ro_len_le; dsimp only [hmShadowFixed] at this; have := hRoS'.length_le; omega
    have hRootLen1 : (atomRootRoCache (embedVal (.prod authRespTy hmStTy) z).2.2.1.1.1).length ≤ c 0 + 1 + c 2 := by
      have := hInv.shadow_ok.fixed_ok.root_len_le; dsimp only [hmShadowFixed] at this; have := hRootS'.length_le; omega
    obtain ⟨avls', hSyncEv, hRel'⟩ := syncRoBothC_sim (I := pqPrfHmacIface) F.K_cap s'.1.2.1.1.1
      (embedVal (.prod authRespTy hmStTy) z).2.2.1.1.1 s'.2 (fixedRoCacheE (.fst (.snd (.snd .v0))))
      (fixedRootRoCacheE (.fst (.snd (.snd .v0)))) (.snd .v2) (.cons (embedVal (.prod authRespTy hmStTy) z) ρ)
      hInv.shadow_ok.fixed_ok.ro_shadow hRoS' hRootS'
      (Nat.le_trans hRoLen1 (Nat.le_trans hRoStepB hKroCap)) (Nat.le_trans hRootLen1 (Nat.le_trans hRootStepB hKroCap))
      (fixedRoCacheE_eval _ _) (fixedRootRoCacheE_eval _ _) rfl
    exact ⟨avls', hSyncEv, ⟨⟨(AuthFixedAtomOnlineBounded.iff_embedVal _).mpr hFixed1, hRoLen1, hRootLen1, hRel'⟩,
      by simpa [embedVal] using hMu1.keys_le, by simpa [embedVal] using hMu1.chal_le, by simpa [embedVal] using hMu1.pend_le⟩⟩
  refine ⟨?_, ?_⟩
  · rw [oldHandle_eval, ← hInnerEq.1, ← hLiftEval]; dsimp only [arm, Comp.eval]; rw [map_bind]
    conv_rhs => rw [← bind_pure ((liftPrfHmac1 innerK (.pair (.fst .v1) .v0)).eval ρ)]
    refine OracleComp.bind_congr_of_forall_mem_support _ fun y hy => ?_
    obtain ⟨avls', hSyncEv, _⟩ := hSyncEach y (by with_reducible exact hy); rw [hSyncEv, pure_bind, map_pure]; rfl
  · dsimp only [arm, Comp.eval]; intro p hp
    erw [mem_support_bind_iff] at hp; rcases hp with ⟨y, hy, hp⟩
    obtain ⟨avls', hSyncEv, hSh'⟩ := hSyncEach y (by with_reducible exact hy); erw [hSyncEv, pure_bind] at hp
    simp only [Expr.eval, Expr.v0, Expr.v1, Env.get, support_pure, Set.mem_singleton_iff] at hp; subst hp
    have hB0 : bumpPred (authSimPred S) c t 0 = c 0 + 1 := by simp [bumpPred, hOn]
    have hGe1 : c 1 ≤ bumpPred (authSimPred S) c t 1 := by dsimp only [bumpPred]; split_ifs <;> omega
    have hGe2 : c 2 ≤ bumpPred (authSimPred S) c t 2 := by dsimp only [bumpPred]; split_ifs <;> omega
    exact ⟨AuthCounterInv.bump t hInv.counter_inv hroom, ⟨hSh'.fixed_ok.mono (by omega) (by omega) (by omega),
      Nat.le_trans hSh'.mu_keys_le (by omega), Nat.le_trans hSh'.mu_chal_le (by omega), Nat.le_trans hSh'.mu_pend_le (by omega)⟩⟩

private theorem hmOnline_bounds (S : Setup) (b : QueryBudget) (c : Fin 4 → ℕ)
    (s' : authHmShadowStTy.denote) (t : AuthQuery S) (hOn : authSimPred S 0 t)
    (hroom : ∀ j : Fin 4, authSimPred S j t → c j + 1 ≤ authSimBounds b j) (hInv : AuthHmInv S b c s') :
    let F := AuthKindFuels.ofBudget S b
    let fhst0 := projVal authHybridStateFixedTy s'.1.2.1
    AuthFixedValOnlineBounded (c 0) fhst0 ∧ MuValBounded (c 0) (projVal muStTy s'.1.2.2) ∧
    (valRoCache fhst0.1.1).length ≤ c 0 + c 1 ∧ (valRootRoCache fhst0.1.1).length ≤ c 0 + c 2 ∧
    c 0 ≤ F.K_on ∧ c 0 ≤ b.q_total ∧ c 0 + c 1 ≤ F.K_ro ∧ c 0 + c 1 ≤ b.q_total ∧
    c 0 + c 2 ≤ F.K_ro ∧ c 0 + c 2 ≤ b.q_total := by
  intro F fhst0
  have ⟨hnOn, hRoStepB, hRootStepB, _⟩ := AuthCounterInv.online_step_bounds hInv.counter_inv hOn hroom
  have hKonQ := AuthKindFuels.K_on_le_q_total S b; have hKroQ := AuthKindFuels.K_ro_le_q_total S b
  dsimp only [F, AuthKindFuels.ofBudget, AuthKindFuels.K_on,
      AuthKindFuels.K_ro] at hnOn hRoStepB hRootStepB hKonQ hKroQ ⊢
  have hEmb : embedVal authHybridStateFixedTy fhst0 = s'.1.2.1 := embedVal_projVal authHybridStateFixedTy s'.1.2.1
  have hb0 : AuthFixedValOnlineBounded (c 0) fhst0 := by
    rw [← AuthFixedAtomOnlineBounded.iff_embedVal, hEmb]; exact hInv.shadow_ok.fixed_ok.online_le
  have hRo0 : (valRoCache fhst0.1.1).length ≤ c 0 + c 1 := by
    have h := hInv.shadow_ok.fixed_ok.ro_len_le; dsimp only [hmShadowFixed] at h; rw [← hEmb] at h
    change (atomRoCache (embedVal authStateTy fhst0.1.1)).length ≤ _ at h; rwa [atomRoCache_embedVal] at h
  have hRoot0 : (valRootRoCache fhst0.1.1).length ≤ c 0 + c 2 := by
    have h := hInv.shadow_ok.fixed_ok.root_len_le; dsimp only [hmShadowFixed] at h; rw [← hEmb] at h
    change (atomRootRoCache (embedVal authStateTy fhst0.1.1)).length ≤ _ at h; rwa [atomRootRoCache_embedVal] at h
  exact ⟨hb0, ⟨by simpa [projVal] using hInv.shadow_ok.mu_keys_le, by simpa [projVal] using hInv.shadow_ok.mu_chal_le,
    by simpa [projVal] using hInv.shadow_ok.mu_pend_le⟩, hRo0, hRoot0,
    by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem hmRecv_hmForgeIdC_fuel_eq {K₁ K₂ n : ℕ} {Δ : List PT}
    (a : Expr pqxdhOps Δ (.prod .nat (.prod muKeyIdTy (.prod (B 8318) (.prod (B authMaxWireLen) muStTy)))))
    (env : Env Δ) (hb : MuValBounded n (a.eval env).2.2.2.2) (h₁ : n ≤ K₁) (h₂ : n ≤ K₂) :
    (hmForgeIdC K₁ a).eval env = (hmForgeIdC K₂ a).eval env := by
  unfold hmForgeIdC
  refine letV_congr_eq rfl fun av hav => ?_; iterate 4 refine letV_congr rfl fun _ => ?_
  refine letV_congr_eq rfl fun st0 hst0 => ?_
  have hb0 : MuValBounded n st0 := (show st0 =
      (a.eval env).2.2.2.2 by simpa [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hav] using hst0) ▸ hb
  refine ite_congr_eval
    (by simp only [eCaseOpt, eFind, muChal, v, Expr.eval, Ext.refl_wk, env_get_zero, take_eq_of_le (Nat.le_trans hb0.chal_le h₁) (Nat.le_trans hb0.chal_le h₂)]) rfl
    (bindV_congr_leaves (hmKeyIdC_fuel_eq rfl
        (by simpa [v, Expr.eval, Ext.refl_wk, env_get_zero] using Nat.le_trans hb0.keys_le h₁)
        (by simpa [v, Expr.eval, Ext.refl_wk, env_get_zero] using Nat.le_trans hb0.keys_le h₂))
      (hmKeyIdC_leaves K₁ _ _ (n := n) (by simpa [v, Expr.eval, Ext.refl_wk, env_get_zero] using hb0.keys_le))
      fun kr hkr => letV_congr rfl fun _ => letV_congr rfl fun _ => letV_congr_eq rfl fun st hst => letV_congr rfl fun _ => letV_congr ?_ fun _ => rfl)
  have hChalSt : st.2.1.length ≤ n := by
    rw [show st = kr.2 by simpa [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hst,
      show kr.2.2.1 = st0.2.1 by simpa [v, Expr.eval, Ext.refl_wk, env_get_zero] using hkr.2.1]; exact hb0.chal_le
  simp only [eCaseOpt, eFind, muChal, v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero,
    take_eq_of_le (Nat.le_trans hChalSt h₁) (Nat.le_trans hChalSt h₂)]

private theorem hmRecv_hmForgeIdC_leaves (K : ℕ) {n : ℕ} {Δ : List PT}
    (a : Expr pqxdhOps Δ (.prod .nat (.prod muKeyIdTy (.prod (B 8318) (.prod (B authMaxWireLen) muStTy)))))
    (env : Env Δ) (hb : MuValBounded n (a.eval env).2.2.2.2) :
    AllLeaves (MuValBounded (n + 1)) ((hmForgeIdC K a).eval env) := by
  unfold hmForgeIdC
  refine letV_allLeaves_eq fun av hav => ?_; iterate 4 refine letV_allLeaves fun _ => ?_
  refine letV_allLeaves_eq fun st0 hst0 => ?_
  have hb0 : MuValBounded n st0 := (show st0 =
      (a.eval env).2.2.2.2 by simpa [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hav] using hst0) ▸ hb
  refine ite_allLeaves (ret_allLeaves
      (by simpa [v, Expr.eval, Ext.refl_wk, env_get_zero] using hb0.mono (Nat.le_succ n)))
    (bindV_allLeaves (hmKeyIdC_leaves K _ _ (n := n)
        (by simpa [v, Expr.eval, Ext.refl_wk, env_get_zero] using hb0.keys_le)) fun kr hkr =>
      letV_allLeaves fun _ => letV_allLeaves fun _ => letV_allLeaves_eq fun st hst => letV_allLeaves fun _ => letV_allLeaves fun _ => ?_)
  have hbSt : st.1.length ≤ n + 1 ∧ st.2.1.length ≤ n ∧ st.2.2.1.length ≤ n := by
    have hkr2 : kr.2.2.1 = st0.2.1 ∧ kr.2.2.2.1 = st0.2.2.1 := by
      simpa [v, Expr.eval, Ext.refl_wk, env_get_zero] using hkr.2
    rw [show st = kr.2 by simpa [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hst, hkr2.1, hkr2.2]
    exact ⟨hkr.1, hb0.chal_le, hb0.pend_le⟩
  refine ite_allLeaves (ite_allLeaves (ret_allLeaves ?_)
      (bindV_allLeaves_const fun _ => ret_allLeaves ?_)) (ret_allLeaves ?_)
  · simp only [muKeys, muChal, muPend, muBad, v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero]
    exact ⟨hbSt.1, Nat.le_trans hbSt.2.1 (Nat.le_succ n),
        by simpa only [List.length_cons] using Nat.add_le_add_right hbSt.2.2 1⟩
  · simp only [muKeys, muChal, muPend, muBad, v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero]
    exact ⟨hbSt.1, Nat.le_trans hbSt.2.1 (Nat.le_succ n), Nat.le_trans hbSt.2.2 (Nat.le_succ n)⟩
  · simp only [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero]
    exact ⟨hbSt.1, Nat.le_trans hbSt.2.1 (Nat.le_succ n), Nat.le_trans hbSt.2.2 (Nat.le_succ n)⟩

private structure SchedResBounded (n : ℕ) (ro0 : (Ty.list (.prod (B 192) drKeyTy)).denote)
    (root0 : (Ty.list (.prod (.prod (B 32) (B 32)) (.prod (B 32) (B 32)))).denote) (so : schedResTy.denote) : Prop where
  cache_le : so.1.2.length ≤ n + 1
  mu_le : MuValBounded (n + 1) so.2
  res_step : ∀ r, so.1.1 = some r → CacheStepAtMostOne ro0 r.2.2.2.2.1 ∧ CacheStepAtMostOne root0 r.2.2.2.2.2

private theorem hmRecv_forgeRetIdC_fuel_eq {K₁ K₂ n : ℕ} {Γ₁ Δ : List PT}
    (fc : Var Γ₁ (.prod .nat (.prod (B 8318) (.prod (B authMaxWireLen) muStTy)))) [h₁ : Ext Γ₁ Δ]
    (idx : Expr pqxdhOps Δ muKeyIdTy) (cache' : Expr pqxdhOps Δ authMkSaltCacheTy) (env : Env Δ)
    (hb : MuValBounded n (env.get (h₁.wk fc)).2.2.2) (hk₁ : n ≤ K₁) (hk₂ : n ≤ K₂) :
    (forgeRetIdC K₁ fc idx cache').eval env = (forgeRetIdC K₂ fc idx cache').eval env := by
  unfold forgeRetIdC
  exact letV_congr rfl fun _ => bindV_congr (hmRecv_hmForgeIdC_fuel_eq _ _
      (by simpa [v, Expr.eval, Ext.step_wk, env_get_succ] using hb) hk₁ hk₂) fun _ => rfl

private theorem hmRecv_forgeRetIdC_leaves (K : ℕ) {n : ℕ} {ro0 root0} {Γ₁ Δ : List PT}
    (fc : Var Γ₁ (.prod .nat (.prod (B 8318) (.prod (B authMaxWireLen) muStTy)))) [h₁ : Ext Γ₁ Δ]
    (idx : Expr pqxdhOps Δ muKeyIdTy) (cache' : Expr pqxdhOps Δ authMkSaltCacheTy) (env : Env Δ)
    (hb : MuValBounded n (env.get (h₁.wk fc)).2.2.2) (hc : (cache'.eval env).length ≤ n + 1) :
    AllLeaves (SchedResBounded n ro0 root0) ((forgeRetIdC K fc idx cache').eval env) := by
  unfold forgeRetIdC
  refine letV_allLeaves_eq fun ic hic => bindV_allLeaves (hmRecv_hmForgeIdC_leaves K _ _
      (by simpa [v, Expr.eval, Ext.step_wk, env_get_succ] using hb))
    fun mst' hmst' => ret_allLeaves ?_
  simp only [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, congrArg Prod.snd hic]
  exact ⟨hc, hmst', fun _ h => nomatch h⟩

private theorem hmRecv_hmSchedFinC_fuel_eq (S : Setup) {K₁ K₂ n : ℕ} {Δ : List PT}
    (a : Expr pqxdhOps Δ schedFinArgsTy) (env : Env Δ)
    (hc : (a.eval env).2.2.2.2.1.length ≤ n) (hb : MuValBounded n
        (a.eval env).2.2.2.2.2.2) (h₁ : n ≤ K₁) (h₂ : n ≤ K₂) :
    (hmSchedFinC S K₁ a).eval env = (hmSchedFinC S K₂ a).eval env := by
  unfold hmSchedFinC
  refine letV_congr_eq rfl fun av hav => ?_; iterate 4 refine letV_congr rfl fun _ => ?_
  refine letV_congr_eq rfl fun cache hcache => letV_congr rfl fun _ => letV_congr_eq rfl fun mst hmst => ?_
  iterate 12 refine letV_congr rfl fun _ => ?_
  refine letV_congr_eq rfl fun fc hfc => ?_
  have hcLen : cache.length ≤ n := (show cache =
      (a.eval env).2.2.2.2.1 by simpa [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hav] using hcache) ▸ hc
  have hbFc : MuValBounded n fc.2.2.2 := by
    rw [show fc.2.2.2 = mst by simpa [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using congrArg (fun p => p.2.2.2) hfc,
      show mst = (a.eval env).2.2.2.2.2.2 by simpa [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hav] using hmst]; exact hb
  refine ite_congr_eval rfl (caseOptV_congr rfl (hmRecv_forgeRetIdC_fuel_eq _ _ _ _
      (by simpa [env_get_zero] using hbFc) h₁ h₂) fun _ =>
    ite_congr_eval rfl (ite_congr_eval rfl rfl (hmRecv_forgeRetIdC_fuel_eq _ _ _ _
        (by simpa [env_get_succ, env_get_zero] using hbFc) h₁ h₂))
      (ite_congr_eval rfl
        (caseOptV_congr (by simp only [eFind, v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, take_eq_of_le (Nat.le_trans hcLen h₁) (Nat.le_trans hcLen h₂)])
          (hmRecv_forgeRetIdC_fuel_eq _ _ _ _ (by simpa [env_get_succ, env_get_zero] using hbFc) h₁ h₂)
          fun _ => hmRecv_forgeRetIdC_fuel_eq _ _ _ _ (by simpa [env_get_succ, env_get_zero] using hbFc) h₁ h₂)
        (hmRecv_forgeRetIdC_fuel_eq _ _ _ _ (by simpa [env_get_succ, env_get_zero] using hbFc) h₁ h₂))) rfl

private theorem hmRecv_hmSchedFinC_leaves (S : Setup) (K : ℕ) {n : ℕ} {ro0 root0} {Δ : List PT}
    (a : Expr pqxdhOps Δ schedFinArgsTy) (env : Env Δ)
    (hc : (a.eval env).2.2.2.2.1.length ≤ n) (hb : MuValBounded n (a.eval env).2.2.2.2.2.2)
    (hRo : CacheStepAtMostOne ro0 (a.eval env).2.2.2.2.2.1.2.2.2.2.1)
    (hRt : CacheStepAtMostOne root0 (a.eval env).2.2.2.2.2.1.2.2.2.2.2.2.2.2.1) :
    AllLeaves (SchedResBounded n ro0 root0) ((hmSchedFinC S K a).eval env) := by
  unfold hmSchedFinC
  refine letV_allLeaves_eq fun av hav => ?_; iterate 4 refine letV_allLeaves fun _ => ?_
  refine letV_allLeaves_eq fun cache hcache => letV_allLeaves_eq fun sp hsp => letV_allLeaves_eq fun mst hmst =>
    letV_allLeaves fun _ => letV_allLeaves fun _ => letV_allLeaves fun _ => letV_allLeaves_eq fun roC' hroC' =>
    letV_allLeaves fun _ => letV_allLeaves fun _ => letV_allLeaves_eq fun rootC' hrootC' => ?_
  iterate 5 refine letV_allLeaves fun _ => ?_
  refine letV_allLeaves_eq fun fc hfc => ?_
  have hspEq : sp = (a.eval env).2.2.2.2.2.1 := by
    simpa [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hav] using hsp
  have hmstEq : mst = (a.eval env).2.2.2.2.2.2 := by
    simpa [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hav] using hmst
  have hbFc : MuValBounded n fc.2.2.2 := by
    rw [show fc.2.2.2 = mst by simpa [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using congrArg (fun p => p.2.2.2) hfc, hmstEq]; exact hb
  have hcLen : cache.length ≤ n := (show cache =
      (a.eval env).2.2.2.2.1 by simpa [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hav] using hcache) ▸ hc
  have hbMst : MuValBounded (n + 1) mst := hmstEq ▸ hb.mono (Nat.le_succ n)
  have hRo' : CacheStepAtMostOne ro0 roC' := (show roC' =
      (a.eval env).2.2.2.2.2.1.2.2.2.2.1 by simpa [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hspEq] using hroC') ▸ hRo
  have hRt' : CacheStepAtMostOne root0 rootC' := (show rootC' =
      (a.eval env).2.2.2.2.2.1.2.2.2.2.2.2.2.2.1 by simpa [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hspEq] using hrootC') ▸ hRt
  refine ite_allLeaves (caseOptV_allLeaves ?_ fun _ => ite_allLeaves (ite_allLeaves (ret_allLeaves ?_) ?_)
      (ite_allLeaves (caseOptV_allLeaves ?_ fun _ => ?_) ?_))
    (bindV_allLeaves_const fun _ => bindV_allLeaves_const fun _ => caseOptV_allLeaves
        (ret_allLeaves ?_) fun _ => ret_allLeaves ?_)
  all_goals first
    | exact hmRecv_forgeRetIdC_leaves K _ _ _ _ (by simpa [env_get_succ, env_get_zero] using hbFc)
        (by dsimp only [v, Expr.eval, Ext.step_wk, Ext.refl_wk]; simp only [env_get_succ, env_get_zero, List.length_cons]; omega)
    | (simp only [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero]
       refine ⟨Nat.le_trans hcLen (Nat.le_succ n), hbMst, fun _ hr => ?_⟩
       first | (cases hr; done) | (cases hr; exact ⟨hRo', hRt'⟩))

private theorem hmRecv_hmSchedPrepKC_fuel_eq (S : Setup) {K_on K_ro K_old n nRo nRt : ℕ} {Δ : List PT}
    (a : Expr pqxdhOps Δ schedPrepArgsTy) (env : Env Δ)
    (hbBase : AuthBaseValOnlineBounded n (a.eval env).1.1) (hbIdeal : (a.eval env).1.2.2.2.length ≤ n)
    (hbRo : (valRoCache (a.eval env).1.1).length ≤ nRo) (hbRt : (valRootRoCache (a.eval env).1.1).length ≤ nRt)
    (hon₁ : n ≤ K_on) (hon₂ : n ≤ K_old) (hro₁ : nRo ≤ K_ro) (hro₂ : nRo ≤ K_old) (hrt₁ : nRt ≤ K_ro) (hrt₂ : nRt ≤ K_old) :
    (hmSchedPrepKC S K_on K_ro a).eval env = (hmSchedPrepC S K_old a).eval env := by
  unfold hmSchedPrepKC hmSchedPrepC
  refine letV_congr_eq rfl fun av hav => letV_congr_eq rfl fun hstDec hhst => ?_
  iterate 5 refine letV_congr rfl fun _ => ?_
  refine letV_congr_eq rfl fun st hst => letV_congr rfl fun _ => ?_
  have hhstEq : hstDec = (a.eval env).1 := by
    simpa only [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hav] using hhst
  have hstEq : st = (a.eval env).1.1 := by
    simpa only [ahsBase, v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hhstEq] using hst
  refine bindV_congr (findHonestC_prf_fuel_eq S _ _ _
      (by simpa only [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hstEq] using hbBase) hon₁ hon₂) fun _ => ?_
  iterate 4 refine letV_congr rfl fun _ => ?_
  refine bindV_congr (by simp only [findMV, Comp.eval, ahsIdealSessions, v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hhstEq,
      take_min_eq_of_le (Nat.le_trans hbIdeal hon₁) (Nat.le_trans hbIdeal hon₂)]) fun _ =>
    letV_congr rfl fun _ => bindV_congr (ite_congr_eval rfl rfl (hkdfRoC_fuel_eq _ _ _
        (by simpa only [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hstEq] using hbRo) hro₁ hro₂)) fun _ =>
    letV_congr rfl fun _ => letV_congr rfl fun _ => bindV_congr rfl fun _ => bindV_congr rfl fun _ =>
    bindV_congr (ite_congr_eval rfl rfl (rootRoC_fuel_eq _ _ _ _
        (by simpa only [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hstEq] using hbRt) hrt₁ hrt₂)) fun _ => rfl

private theorem hmRecv_hmSchedPrepKC_leaves (S : Setup) (K_on K_ro : ℕ) {Δ : List PT}
    (a : Expr pqxdhOps Δ schedPrepArgsTy) (env : Env Δ)
    (hRo : (valRoCache (a.eval env).1.1).length ≤ K_ro) (hRt : (valRootRoCache (a.eval env).1.1).length ≤ K_ro) :
    AllLeaves (fun sp? => ∀ sp, sp? = some sp →
      CacheStepAtMostOne (valRoCache (a.eval env).1.1) sp.2.2.2.2.1 ∧
      CacheStepAtMostOne (valRootRoCache
          (a.eval env).1.1) sp.2.2.2.2.2.2.2.2.1) ((hmSchedPrepKC S K_on K_ro a).eval env) := by
  unfold hmSchedPrepKC
  refine letV_allLeaves_eq fun av hav => letV_allLeaves_eq fun hstDec hhst => ?_
  iterate 5 refine letV_allLeaves fun _ => ?_
  refine letV_allLeaves_eq fun st hst => letV_allLeaves fun _ => ?_
  have hhstEq : hstDec = (a.eval env).1 := by
    simpa only [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hav] using hhst
  have hstEq : st = (a.eval env).1.1 := by
    simpa only [ahsBase, v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hhstEq] using hst
  refine bindV_allLeaves_const fun _ => ?_; iterate 4 refine letV_allLeaves fun _ => ?_
  refine bindV_allLeaves_const fun _ => letV_allLeaves fun _ => ?_
  refine bindV_allLeaves (ite_allLeaves (P := fun (drOut : _ × _) => CacheStepAtMostOne (valRoCache st) drOut.2)
      (caseOptV_allLeaves (bindV_allLeaves_const fun _ => ret_allLeaves
          (by simp only [asRoCache, valRoCache, v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero]; exact Or.inl rfl))
        fun _ => ret_allLeaves (by simp only [asRoCache, valRoCache, v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero]; exact Or.inl rfl))
      (AllLeaves_of_mem_support fun p hp => by
        have := hkdfRoC_step _ _ _ (by simpa only [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hstEq ▸ hRo) p hp
        simpa only [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using this))
    fun drOut hdrOut => letV_allLeaves fun _ => letV_allLeaves_eq fun roC' hroC' => bindV_allLeaves_const fun _ => bindV_allLeaves_const fun _ => ?_
  have hroStep : CacheStepAtMostOne (valRoCache (a.eval env).1.1) roC' := by
    rw [← hstEq, show roC' = drOut.2 by simpa only [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hroC']
    exact hdrOut
  refine bindV_allLeaves (ite_allLeaves (P := fun (rkOut : _ × _) => CacheStepAtMostOne (valRootRoCache st) rkOut.2)
      (caseOptV_allLeaves (bindV_allLeaves_const fun _ => bindV_allLeaves_const fun _ => ret_allLeaves
          (by simp only [asRootRoCache, valRootRoCache, v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero]; exact Or.inl rfl))
        fun _ => ite_allLeaves (ret_allLeaves
            (by simp only [asRootRoCache, valRootRoCache, v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero]; exact Or.inl rfl))
          (bindV_allLeaves_const fun _ => bindV_allLeaves_const fun _ => ret_allLeaves
              (by simp only [asRootRoCache, valRootRoCache, v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero]; exact Or.inl rfl)))
      (AllLeaves_of_mem_support fun p hp => by
        have := rootRoC_step _ _ _ _ (by simpa only [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hstEq ▸ hRt) p hp
        simpa only [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using this))
    fun rkOut hrkOut => letV_allLeaves fun _ => letV_allLeaves fun _ => letV_allLeaves_eq fun rootC' hrootC' =>
    bindV_allLeaves_const fun _ => letV_allLeaves fun _ => letV_allLeaves fun _ => bindV_allLeaves_const fun _ =>
    caseOptV_allLeaves (ret_allLeaves fun _ h => nomatch h) fun _ => ret_allLeaves ?_
  have hrtStep : CacheStepAtMostOne (valRootRoCache (a.eval env).1.1) rootC' := by
    rw [← hstEq, show rootC' = rkOut.2 by simpa only [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hrootC']
    exact hrkOut
  simp only [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero]
  intro _ h; cases h; exact ⟨hroStep, hrtStep⟩

private theorem hmRecv_hmSchedKC_fuel_eq (S : Setup) {K_on K_ro K_old n nRo nRt : ℕ} {Δ : List PT}
    (a : Expr pqxdhOps Δ schedArgsTy) (env : Env Δ) (hc : (a.eval env).2.2.1.length ≤ n)
    (hbBase : AuthBaseValOnlineBounded n (a.eval env).2.2.2.1.1.1) (hbIdeal : (a.eval env).2.2.2.1.1.2.2.2.length ≤ n)
    (hbRo : (valRoCache (a.eval env).2.2.2.1.1.1).length ≤ nRo) (hbRt : (valRootRoCache
        (a.eval env).2.2.2.1.1.1).length ≤ nRt)
    (hbMu : MuValBounded n (a.eval env).2.2.2.2)
    (hon₁ : n ≤ K_on) (hon₂ : n ≤ K_old) (hro₁ : nRo ≤ K_ro) (hro₂ : nRo ≤ K_old) (hrt₁ : nRt ≤ K_ro) (hrt₂ : nRt ≤ K_old) :
    (hmSchedKC S K_on K_ro a).eval env = (hmSchedC S K_old a).eval env := by
  unfold hmSchedKC hmSchedC
  refine letV_congr_eq rfl fun av hav => letV_congr rfl fun _ => letV_congr rfl fun _ =>
    letV_congr_eq rfl fun cache hcache => letV_congr_eq rfl fun pa hpa => letV_congr_eq rfl fun mst hmst => ?_
  have hcacheEq : cache = (a.eval env).2.2.1 := by
    simpa only [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hav] using hcache
  have hpaEq : pa = (a.eval env).2.2.2.1 := by
    simpa only [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hav] using hpa
  have hmstEq : mst = (a.eval env).2.2.2.2 := by
    simpa only [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hav] using hmst
  exact bindV_congr (hmRecv_hmSchedPrepKC_fuel_eq S _ _
      (by simpa only [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hpaEq] using hbBase)
      (by simpa only [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hpaEq] using hbIdeal)
      (by simpa only [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hpaEq] using hbRo)
      (by simpa only [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hpaEq] using hbRt)
      hon₁ hon₂ hro₁ hro₂ hrt₁ hrt₂) fun _ => caseOptV_congr rfl rfl fun _ =>
    hmRecv_hmSchedFinC_fuel_eq S _ _ (by simpa only [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hcacheEq] using hc)
      (by simpa only [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hmstEq] using hbMu) hon₁ hon₂

private theorem hmRecv_hmSchedKC_leaves (S : Setup) (K_on K_ro : ℕ) {n : ℕ} {Δ : List PT}
    (a : Expr pqxdhOps Δ schedArgsTy) (env : Env Δ) (hc : (a.eval env).2.2.1.length ≤ n)
    (hbMu : MuValBounded n (a.eval env).2.2.2.2)
    (hRo : (valRoCache (a.eval env).2.2.2.1.1.1).length ≤ K_ro) (hRt : (valRootRoCache
        (a.eval env).2.2.2.1.1.1).length ≤ K_ro) :
    AllLeaves (SchedResBounded n (valRoCache (a.eval env).2.2.2.1.1.1) (valRootRoCache (a.eval env).2.2.2.1.1.1))
      ((hmSchedKC S K_on K_ro a).eval env) := by
  unfold hmSchedKC
  refine letV_allLeaves_eq fun av hav => letV_allLeaves fun _ => letV_allLeaves fun _ =>
    letV_allLeaves_eq fun cache hcache => letV_allLeaves_eq fun pa hpa => letV_allLeaves_eq fun mst hmst => ?_
  have hcacheEq : cache = (a.eval env).2.2.1 := by
    simpa only [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hav] using hcache
  have hpaEq : pa = (a.eval env).2.2.2.1 := by
    simpa only [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hav] using hpa
  have hmstEq : mst = (a.eval env).2.2.2.2 := by
    simpa only [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hav] using hmst
  refine bindV_allLeaves (hmRecv_hmSchedPrepKC_leaves S K_on K_ro _ _
      (by simpa only [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hpaEq] using hRo)
      (by simpa only [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hpaEq] using hRt)) fun sp? hsp? =>
    caseOptV_allLeaves_eq (ret_allLeaves (by
      simp only [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hcacheEq, hmstEq]
      exact ⟨Nat.le_trans hc (Nat.le_succ n), hbMu.mono (Nat.le_succ n), fun _ h => nomatch h⟩)) fun sp hsp => ?_
  have hSteps : CacheStepAtMostOne (valRoCache (a.eval env).2.2.2.1.1.1) sp.2.2.2.2.1 ∧
      CacheStepAtMostOne (valRootRoCache (a.eval env).2.2.2.1.1.1) sp.2.2.2.2.2.2.2.2.1 := by
    simpa only [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hpaEq] using
      hsp? sp (by simpa only [v, Expr.eval, Ext.refl_wk, env_get_zero] using hsp)
  exact hmRecv_hmSchedFinC_leaves S K_on _ _
    (by simpa only [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hcacheEq] using hc)
    (by simpa only [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hmstEq] using hbMu)
    (by simpa only [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hSteps.1)
    (by simpa only [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hSteps.2)

private structure HmRecvDataBounded (n : ℕ) (fhst0 : authHybridStateFixedTy.denote) (d : hmRecvDataTy.denote) : Prop where
  base_eq : d.2.2.2.2.1.1 = fhst0.1.1
  init_eq : d.2.2.2.2.1.2.1 = fhst0.1.2.1
  recv_le : d.2.2.2.2.1.2.2.1.length ≤ n + 1
  ideal_eq : d.2.2.2.2.1.2.2.2 = fhst0.1.2.2.2
  usedT_le : d.2.2.2.2.2.1.length ≤ n + 1

private theorem hmRecv_hmRecvPrepC_fuel_eq (S : Setup) {K₁ K₂ n : ℕ} (opk : Bool)
    {Γ₁ Γ₂ Δ : List PT} (fhst : Var Γ₁ authHybridStateFixedTy) (x : Var Γ₂ recvQTy)
    [h₁_ext : Ext Γ₁ Δ] [Ext Γ₂ Δ] (env : Env Δ)
    (hb : AuthFixedValOnlineBounded n (env.get (h₁_ext.wk fhst))) (h₁ : n ≤ K₁) (h₂ : n ≤ K₂) :
    (hmRecvPrepC S K₁ opk fhst x).eval env = (hmRecvPrepC S K₂ opk fhst x).eval env := by
  unfold hmRecvPrepC
  refine letV_congr_eq rfl fun hst hhstEq => letV_congr_eq rfl fun st hstEq => ?_
  have hhstVal : hst = (env.get (h₁_ext.wk fhst)).1 := by
    simpa only [ahsfHybrid, v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hhstEq
  have hbSt : AuthBaseValOnlineBounded n st := (show st = (env.get
      (h₁_ext.wk fhst)).1.1 by simpa only [ahsBase, v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hhstVal] using hstEq) ▸ hb.base_le
  iterate 3 refine letV_congr rfl fun _ => ?_
  refine ite_congr_eval rfl rfl (ite_congr_eval
    (by cases opk
        · simp only [Bool.false_eq_true, ↓reduceIte, eAny, asUsedRecvNoOPK, v, Expr.eval, Ext.step_wk, Ext.refl_wk,
              env_get_succ, env_get_zero,
            take_eq_of_le (Nat.le_trans hbSt.usedRecvNoOPK_le h₁) (Nat.le_trans hbSt.usedRecvNoOPK_le h₂)]
        · simp only [↓reduceIte, eAny, asUsedRecvOPK, v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ,
              env_get_zero,
            take_eq_of_le (Nat.le_trans hbSt.usedRecvOPK_le h₁) (Nat.le_trans hbSt.usedRecvOPK_le h₂)]) rfl
    (bindV_congr (koskSenderOkC_fuel_eq S _ _ _
        (by simpa only [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hbSt) h₁ h₂) fun _ =>
    ite_congr_eval rfl rfl (caseOptV_congr
      (by simp only [eFind, asPrincipals, v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, take_eq_of_le (Nat.le_trans hbSt.principals_le h₁) (Nat.le_trans hbSt.principals_le h₂)]) rfl fun _ =>
    caseOptV_congr
      (by simp only [eFind, asSpkBundles, v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, take_eq_of_le (Nat.le_trans hbSt.spkBundles_le h₁) (Nat.le_trans hbSt.spkBundles_le h₂)]) rfl fun _ =>
    letV_congr rfl fun _ => letV_congr rfl fun _ => bindV_congr
      (by cases opk
          · rfl
          · simp only [↓reduceIte]; exact caseOptV_congr (by simp only [eFind, asOpkEntries, v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero,
              take_eq_of_le (Nat.le_trans hbSt.opkEntries_le h₁) (Nat.le_trans hbSt.opkEntries_le h₂)]) rfl fun _ => rfl)
      fun _ => caseSumV_congr rfl (fun _ => rfl) fun _ =>
      letV_congr (kyberCheckE_fuel_eq _ _ _
          (by simpa only [asUsedKyberTriples, v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hbSt.seenKyberBaseKeys_le) h₁ h₂) fun _ => ?_)))
  refine bindV_congr rfl fun _ => bindV_congr rfl fun _ => ite_congr_eval rfl rfl (bindV_congr rfl fun _ => caseOptV_congr rfl rfl fun _ =>
    letV_congr rfl fun _ => letV_congr rfl fun _ => ?_)
  iterate 4 refine bindV_congr rfl fun _ => ?_
  exact letV_congr rfl fun _ => bindV_congr (findHonestC_prf_fuel_eq S _ _ _
      (by simpa only [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hbSt) h₁ h₂) fun _ => rfl

private theorem hmRecv_hmRecvPrepC_leaves (S : Setup) (K : ℕ) {n : ℕ} (opk : Bool)
    {Γ₁ Γ₂ Δ : List PT} (fhst : Var Γ₁ authHybridStateFixedTy) (x : Var Γ₂ recvQTy)
    [h₁_ext : Ext Γ₁ Δ] [Ext Γ₂ Δ] (env : Env Δ) (hb : AuthFixedValOnlineBounded n (env.get (h₁_ext.wk fhst))) :
    AllLeaves (fun d? => ∀ d, d? = some d → HmRecvDataBounded n (env.get
        (h₁_ext.wk fhst)) d) ((hmRecvPrepC S K opk fhst x).eval env) := by
  refine allLeaves_of_holdsOnLeaves (P := fun (d? : Ty.denote (.opt hmRecvDataTy)) => ∀ d, d? = some d →
    HmRecvDataBounded n (env.get (h₁_ext.wk fhst)) d) ?_
  have hNone : ∀ {Γ' : List PT} (ρ : Env Γ'), _root_.SignalPqxdh.Security.ReductionDsl.HoldsOnLeaves
      (fun (d? : Ty.denote (.opt hmRecvDataTy)) => ∀ d, d? = some d → HmRecvDataBounded n (env.get (h₁_ext.wk fhst)) d)
      ((Comp.ret (I := pqPrimIface) (Expr.none : Expr pqxdhOps Γ' (.opt hmRecvDataTy))).eval ρ) :=
        fun _ => .pure (fun _ h => by cases h)
  unfold hmRecvPrepC
  refine hl_letV_eq fun hst hhstEq => hl_letV_eq fun st hstEq => ?_
  have hhstVal : hst = (env.get (h₁_ext.wk fhst)).1 := by
    simpa only [ahsfHybrid, v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hhstEq
  have hstVal : st = (env.get (h₁_ext.wk fhst)).1.1 := by
    simpa only [ahsBase, v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hhstVal] using hstEq
  iterate 3 refine hl_letV fun _ => ?_
  refine hl_ite (hNone _) (hl_ite (hNone _) (hl_bindV fun _ => hl_ite (hNone _)
    (hl_caseOptV (hNone _) fun _ => hl_caseOptV (hNone _) fun _ => hl_letV fun _ => hl_letV fun _ =>
    hl_bindV fun _ => hl_caseSumV (fun _ => hNone _) fun _ => hl_letV_eq fun kc hkcEq => ?_)))
  have hkcLen : kc.2.length ≤ n + 1 :=
    hkcEq ▸ kyberCheckE_snd_len_le K _ _ _ (by simpa only [asUsedKyberTriples, v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hstVal] using hb.base_le.seenKyberBaseKeys_le)
  refine hl_bindV fun _ => hl_bindV fun _ => hl_ite (hNone _) (hl_bindV fun _ => hl_caseOptV (hNone _) fun _ =>
    hl_letV fun _ => hl_letV_eq fun hstDec hhstDecEq => ?_)
  iterate 4 refine hl_bindV fun _ => ?_
  refine hl_letV fun _ => hl_bindV fun _ => hl_ret fun d hSome => ?_
  simp only [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] at hSome; cases hSome
  have hhstD : hstDec.1 = hst.1 ∧ hstDec.2.1 = hst.2.1 ∧ hstDec.2.2.1.length = hst.2.2.1.length + 1 ∧ hstDec.2.2.2 = hst.2.2.2 := by
    subst hhstDecEq
    dsimp only [ahsUpd, ahsMk, ahsBase, ahsInitKemRecs, ahsRecvKemRecs, ahsIdealSessions, v, Expr.eval, Ext.step_wk,
        Ext.refl_wk]
    exact ⟨by simp only [env_get_succ, env_get_zero], by simp only [env_get_succ, env_get_zero], by simp only [env_get_succ, env_get_zero, List.length_cons], by simp only [env_get_succ, env_get_zero]⟩
  rw [hhstVal] at hhstD
  exact ⟨hhstD.1, hhstD.2.1, by rw [hhstD.2.2.1]; exact Nat.add_le_add_right hb.recvKemRecs_le 1, hhstD.2.2.2, hkcLen⟩

private theorem hmRecv_finErasedE_fuel_eq {K₁ K₂ n : ℕ} (opk : Bool) {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Γ : List PT}
    (kjo : Var Γ₁ (.prod .nat (.prod .nat .nat))) (usedT' : Var Γ₂ (.list (.prod .nat (.prod U32 (.prod U32 (B 32))))))
    (sndHon : Var Γ₃ .bool) (hstDec : Var Γ₄ authHybridStateTy) (res? : Var Γ₅ schedOutTy)
    [Ext Γ₁ Γ] [Ext Γ₂ Γ] [Ext Γ₃ Γ] [h₄ : Ext Γ₄ Γ] [h₅ : Ext Γ₅ Γ]
    (env : Env Γ) (hOpk : (env.get (h₄.wk hstDec)).1.2.2.2.2.1.length ≤ n) (h₁ : n ≤ K₁) (h₂ : n ≤ K₂) :
    (finErasedE K₁ opk kjo usedT' sndHon hstDec res?).eval env = (finErasedE K₂ opk kjo usedT' sndHon hstDec res?).eval env := by
  dsimp only [finErasedE, eCaseOpt, v, Expr.eval, Ext.refl_wk]
  cases env.get (h₅.wk res?) with
  | none => rfl
  | some _ =>
    cases opk with
    | false => rfl
    | true =>
      simp only [↓reduceIte]; congr 1
      simp only [eMap, asOpkEntries, ahsBase, Expr.eval, Ext.step_wk,
        env_get_succ, env_get_zero, take_eq_of_le (Nat.le_trans hOpk h₁) (Nat.le_trans hOpk h₂)]

private theorem hmRecv_finErasedE_props {K n : ℕ} {opk : Bool} {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Γ : List PT}
    {kjo : Var Γ₁ (.prod .nat (.prod .nat .nat))} {usedT' : Var Γ₂ (.list (.prod .nat (.prod U32 (.prod U32 (B 32)))))}
    {sndHon : Var Γ₃ .bool} {hstDec : Var Γ₄ authHybridStateTy} {res? : Var Γ₅ schedOutTy}
    [Ext Γ₁ Γ] [h₂ : Ext Γ₂ Γ] [Ext Γ₃ Γ] [h₄ : Ext Γ₄ Γ] [h₅ : Ext Γ₅ Γ]
    {env : Env Γ} {fin : (Ty.prod authRespTy authHybridStateTy).denote}
    (hfin : fin = (finErasedE K opk kjo usedT' sndHon hstDec res?).eval env)
    (hbBase : AuthBaseValOnlineBounded n (env.get (h₄.wk hstDec)).1)
    (hInit : (env.get (h₄.wk hstDec)).2.1.length ≤ n) (hRecv : (env.get (h₄.wk hstDec)).2.2.1.length ≤ n + 1)
    (hIdeal : (env.get (h₄.wk hstDec)).2.2.2.length ≤ n) (hUsedT : (env.get (h₂.wk usedT')).length ≤ n + 1)
    (hStep : ∀ r, env.get (h₅.wk res?) = some r →
      CacheStepAtMostOne (valRoCache (env.get (h₄.wk hstDec)).1) r.2.2.2.2.1 ∧
      CacheStepAtMostOne (valRootRoCache (env.get (h₄.wk hstDec)).1) r.2.2.2.2.2) :
    AuthBaseValOnlineBounded (n + 1) fin.2.1 ∧ fin.2.2.1.length ≤ n + 1 ∧ fin.2.2.2.1.length ≤ n + 1 ∧
      fin.2.2.2.2.length ≤ n + 1 ∧
    CacheStepAtMostOne (valRoCache (env.get (h₄.wk hstDec)).1) (valRoCache fin.2.1) ∧
    CacheStepAtMostOne (valRootRoCache (env.get (h₄.wk hstDec)).1) (valRootRoCache fin.2.1) := by
  subst hfin; have hb1 := hbBase.mono (Nat.le_succ n)
  dsimp only [finErasedE, eCaseOpt, v, Expr.eval, Ext.refl_wk]
  cases hres : env.get (h₅.wk res?) with
  | none =>
    exact ⟨hb1, Nat.le_trans hInit (Nat.le_succ n), hRecv, Nat.le_trans hIdeal (Nat.le_succ n), Or.inl rfl,
        Or.inl rfl⟩
  | some r =>
    obtain ⟨hRoS, hRtS⟩ := hStep r hres
    cases opk <;> (
      dsimp only [ahsUpd, ahsMk, stUpd, stMk, eMap, ahsBase, ahsInitKemRecs, ahsRecvKemRecs, ahsIdealSessions,
        asPrincipals, asSpkBundles, asOpkEntries, asSessions, asUsedSendSessions, asUsedRecvOPK, asUsedRecvNoOPK,
        asSentOPKEvents, asSentNoOPKEvents, asRecvdOPKEvents, asRecvdNoOPKEvents, asAdvKeys, valRoCache, valRootRoCache,
        Expr.eval, Ext.step_wk]
      simp only [Bool.false_eq_true, ↓reduceIte, Expr.eval, env_get_succ, env_get_zero])
    · exact ⟨⟨hb1.principals_le, hb1.spkBundles_le, hb1.opkEntries_le, hb1.sessions_le, hb1.usedSendSessions_le, hb1.usedRecvOPK_le,
        by rw [List.length_cons]; exact Nat.add_le_add_right hbBase.usedRecvNoOPK_le 1, hUsedT, hb1.sentOPKEvents_le,
        hb1.sentNoOPKEvents_le, hb1.recvdOPKEvents_le, hb1.recvdNoOPKEvents_le, hb1.advKeys_le⟩,
        Nat.le_trans hInit (Nat.le_succ n), hRecv, Nat.le_trans hIdeal (Nat.le_succ n), hRoS, hRtS⟩
    · exact ⟨⟨hb1.principals_le, hb1.spkBundles_le, by rw [List.length_map, List.length_take]; have := hbBase.opkEntries_le; omega,
        hb1.sessions_le, hb1.usedSendSessions_le, by rw [List.length_cons]; exact Nat.add_le_add_right hbBase.usedRecvOPK_le 1,
        hb1.usedRecvNoOPK_le, hUsedT, hb1.sentOPKEvents_le, hb1.sentNoOPKEvents_le, hb1.recvdOPKEvents_le,
        hb1.recvdNoOPKEvents_le, hb1.advKeys_le⟩, Nat.le_trans hInit (Nat.le_succ n), hRecv, Nat.le_trans hIdeal (Nat.le_succ n), hRoS, hRtS⟩

private theorem hmRecv_hmRecvTailKC_fuel_eq (S : Setup) {K_on K_ro K_old n nRo nRt : ℕ} (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT} (jt : Var Γ₁ .nat) (fhst : Var Γ₂ authHybridStateFixedTy)
    (mst : Var Γ₃ muStTy) (x : Var Γ₄ recvQTy) (d : Var Γ₅ hmRecvDataTy)
    [Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] [h₃ : Ext Γ₃ Δ] [Ext Γ₄ Δ] [h₅ : Ext Γ₅ Δ] (env : Env Δ)
    (hbFhst : AuthFixedValOnlineBounded n (env.get (h₂.wk fhst))) (hbMu : MuValBounded n (env.get (h₃.wk mst)))
    (hd : HmRecvDataBounded n (env.get (h₂.wk fhst)) (env.get (h₅.wk d)))
    (hbRo : (valRoCache (env.get (h₂.wk fhst)).1.1).length ≤ nRo) (hbRt : (valRootRoCache (env.get (h₂.wk fhst)).1.1).length ≤ nRt)
    (hon₁ : n ≤ K_on) (hon₂ : n ≤ K_old) (hro₁ : nRo ≤ K_ro) (hro₂ : nRo ≤ K_old) (hrt₁ : nRt ≤ K_ro) (hrt₂ : nRt ≤ K_old) :
    (hmRecvTailKC S K_on K_ro opk jt fhst mst x d).eval env = (hmRecvTailC S K_old opk jt fhst mst x d).eval env := by
  unfold hmRecvTailKC hmRecvTailC; iterate 6 refine letV_congr rfl fun _ => ?_
  refine letV_congr_eq rfl fun hstDec hhstDec => letV_congr rfl fun _ => letV_congr rfl fun _ => ?_
  have hhstEq : hstDec = (env.get (h₅.wk d)).2.2.2.2.1 := by
    simpa only [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hhstDec
  have hstBaseEq : hstDec.1 = (env.get (h₂.wk fhst)).1.1 := hhstEq ▸ hd.base_eq
  have hstIdealEq : hstDec.2.2.2 = (env.get (h₂.wk fhst)).1.2.2.2 := hhstEq ▸ hd.ideal_eq
  refine bindV_congr (hmRecv_hmSchedKC_fuel_eq S _ _
      (by simpa only [ahsfMkSaltCache, v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hbFhst.mkSaltCache_le)
      (by simpa only [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hstBaseEq] using hbFhst.base_le)
      (by simpa only [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hstIdealEq] using hbFhst.idealSessions_le)
      (by simpa only [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hstBaseEq] using hbRo)
      (by simpa only [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hstBaseEq] using hbRt)
      (by simpa only [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hbMu)
      hon₁ hon₂ hro₁ hro₂ hrt₁ hrt₂) fun _ => ?_
  iterate 3 refine letV_congr rfl fun _ => ?_
  exact letV_congr (hmRecv_finErasedE_fuel_eq opk _ _ _ _ _ _
    (by simpa only [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hstBaseEq] using hbFhst.base_le.opkEntries_le) hon₁ hon₂) fun _ => rfl

private theorem hmRecv_hmRecvTailKC_leaves (S : Setup) (K_on K_ro : ℕ) {n : ℕ} (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT} (jt : Var Γ₁ .nat) (fhst : Var Γ₂ authHybridStateFixedTy)
    (mst : Var Γ₃ muStTy) (x : Var Γ₄ recvQTy) (d : Var Γ₅ hmRecvDataTy)
    [Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] [h₃ : Ext Γ₃ Δ] [Ext Γ₄ Δ] [h₅ : Ext Γ₅ Δ] (env : Env Δ)
    (hbFhst : AuthFixedValOnlineBounded n (env.get (h₂.wk fhst))) (hbMu : MuValBounded n (env.get (h₃.wk mst)))
    (hd : HmRecvDataBounded n (env.get (h₂.wk fhst)) (env.get (h₅.wk d)))
    (hRo : (valRoCache (env.get (h₂.wk fhst)).1.1).length ≤ K_ro) (hRt : (valRootRoCache (env.get
        (h₂.wk fhst)).1.1).length ≤ K_ro) :
    AllLeaves (fun r : hmResTy.denote => FixedStepPost n (env.get (h₂.wk fhst)) r.1.2 ∧ MuValBounded (n + 1) r.2)
      ((hmRecvTailKC S K_on K_ro opk jt fhst mst x d).eval env) := by
  unfold hmRecvTailKC; iterate 6 refine letV_allLeaves fun _ => ?_
  refine letV_allLeaves_eq fun hstDec hhstDec => letV_allLeaves_eq fun usedT' husedT' => letV_allLeaves fun _ => ?_
  have hhstEq : hstDec = (env.get (h₅.wk d)).2.2.2.2.1 := by
    simpa only [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hhstDec
  have hstBaseEq : hstDec.1 = (env.get (h₂.wk fhst)).1.1 := hhstEq ▸ hd.base_eq
  refine bindV_allLeaves (hmRecv_hmSchedKC_leaves S K_on K_ro _ _
      (by simpa only [ahsfMkSaltCache, v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hbFhst.mkSaltCache_le)
      (by simpa only [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hbMu)
      (by simpa only [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hstBaseEq] using hRo)
      (by simpa only [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hstBaseEq] using hRt))
    fun so hso => letV_allLeaves_eq fun res? hres? => letV_allLeaves_eq fun cache' hcache' =>
    letV_allLeaves_eq fun mst' hmst' => letV_allLeaves_eq fun fin hfin => ret_allLeaves ?_
  have hsoStep : ∀ r, so.1.1 = some r → CacheStepAtMostOne (valRoCache hstDec.1) r.2.2.2.2.1 ∧ CacheStepAtMostOne (valRootRoCache hstDec.1) r.2.2.2.2.2 := by
    simpa only [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hso.res_step
  have hFinProps := hmRecv_finErasedE_props hfin
    (by simpa only [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hstBaseEq] using hbFhst.base_le)
    (by simpa only [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hhstEq ▸ hd.init_eq] using hbFhst.initKemRecs_le)
    (by simpa only [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using (hhstEq ▸ hd.recv_le))
    (by simpa only [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hhstEq ▸ hd.ideal_eq] using hbFhst.idealSessions_le)
    (by simpa only [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using
        ((show usedT' = (env.get
            (h₅.wk d)).2.2.2.2.2.1 by simpa only [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using husedT') ▸ hd.usedT_le))
    (fun r hr => hsoStep r (by simpa only [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero,
      (show res? = so.1.1 by simpa only [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hres?)] using hr))
  simp only [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero,
    (show cache' = so.1.2 by simpa only [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hcache'),
    (show mst' = so.2 by simpa only [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hmst')]
  exact ⟨⟨⟨hFinProps.1, hFinProps.2.1, hFinProps.2.2.1, hFinProps.2.2.2.1, hso.cache_le⟩,
    hstBaseEq ▸ hFinProps.2.2.2.2.1, hstBaseEq ▸ hFinProps.2.2.2.2.2⟩, hso.mu_le⟩

private theorem hmRecvKC_fuel_eq (S : Setup) {K_on K_ro K_old n nRo nRt : ℕ} (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT} (jt : Var Γ₁ .nat) (fhst : Var Γ₂ authHybridStateFixedTy)
    (mst : Var Γ₃ muStTy) (x : Var Γ₄ recvQTy)
    [Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] [h₃ : Ext Γ₃ Δ] [Ext Γ₄ Δ] (env : Env Δ)
    (hbFhst : AuthFixedValOnlineBounded n (env.get (h₂.wk fhst))) (hbMu : MuValBounded n (env.get (h₃.wk mst)))
    (hbRo : (valRoCache (env.get (h₂.wk fhst)).1.1).length ≤ nRo) (hbRt : (valRootRoCache (env.get
        (h₂.wk fhst)).1.1).length ≤ nRt)
    (hon₁ : n ≤ K_on) (hon₂ : n ≤ K_old) (hro₁ : nRo ≤ K_ro) (hro₂ : nRo ≤ K_old) (hrt₁ : nRt ≤ K_ro) (hrt₂ : nRt ≤ K_old) :
    (hmRecvKC S K_on K_ro opk jt fhst mst x).eval env = (hmRecvC S K_old opk jt fhst mst x).eval env := by
  unfold hmRecvKC hmRecvC
  refine bindV_congr_leaves (hmRecv_hmRecvPrepC_fuel_eq S opk fhst x env hbFhst hon₁ hon₂)
    (hmRecv_hmRecvPrepC_leaves S K_on opk fhst x env hbFhst) fun d? hd? => ?_
  dsimp only [caseOptV, v, Comp.eval, Expr.eval, Ext.refl_wk, env_get_zero]
  cases d? with
  | none => rfl
  | some d => exact bindV_congr (hmRecv_hmRecvTailKC_fuel_eq S opk _ _ _ _ _ _
      (by simpa only [Ext.step_wk, env_get_succ] using hbFhst) (by simpa only [Ext.step_wk, env_get_succ] using hbMu)
      (by simpa only [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hd? d rfl)
      (by simpa only [Ext.step_wk, env_get_succ] using hbRo) (by simpa only [Ext.step_wk, env_get_succ] using hbRt)
      hon₁ hon₂ hro₁ hro₂ hrt₁ hrt₂) fun _ => rfl

set_option maxHeartbeats 400000 in
private theorem hmRecvKC_leaves (S : Setup) (K_on K_ro : ℕ) {n : ℕ} (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT} (jt : Var Γ₁ .nat) (fhst : Var Γ₂ authHybridStateFixedTy)
    (mst : Var Γ₃ muStTy) (x : Var Γ₄ recvQTy)
    [Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] [h₃ : Ext Γ₃ Δ] [Ext Γ₄ Δ] (env : Env Δ)
    (hbFhst : AuthFixedValOnlineBounded n (env.get (h₂.wk fhst))) (hbMu : MuValBounded n (env.get (h₃.wk mst)))
    (hRo : (valRoCache (env.get (h₂.wk fhst)).1.1).length ≤ K_ro) (hRt : (valRootRoCache (env.get
        (h₂.wk fhst)).1.1).length ≤ K_ro) :
    AllLeaves (HmPreLeafInv n (env.get (h₂.wk fhst))) ((hmRecvKC S K_on K_ro opk jt fhst mst x).eval env) := by
  unfold hmRecvKC
  refine bindV_allLeaves (hmRecv_hmRecvPrepC_leaves S K_on opk fhst x env hbFhst) fun d? hd? =>
    caseOptV_allLeaves_eq (ret_allLeaves (by
      simp only [HmPreLeafInv, v, Expr.eval, Ext.step_wk, env_get_succ]
      have hb1 := hbFhst.mono (Nat.le_succ n)
      exact ⟨⟨⟨hb1.base_le, hb1.initKemRecs_le, hb1.recvKemRecs_le, hb1.idealSessions_le, hb1.mkSaltCache_le⟩,
        Or.inl rfl, Or.inl rfl⟩, hbMu.mono (Nat.le_succ n)⟩)) fun d hdEq =>
    bindV_allLeaves (hmRecv_hmRecvTailKC_leaves S K_on K_ro opk _ _ _ _ _ _
      (by simpa only [Ext.step_wk, env_get_succ] using hbFhst) (by simpa only [Ext.step_wk, env_get_succ] using hbMu)
      (by simpa only [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hd? d (by simpa only [v, Expr.eval, Ext.refl_wk, env_get_zero] using hdEq))
      (by simpa only [Ext.step_wk, env_get_succ] using hRo) (by simpa only [Ext.step_wk, env_get_succ] using hRt)) fun _ hr =>
    ret_allLeaves (by simpa only [HmPreLeafInv, v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hr)

local macro "hm_base_pre" oldC:term : tactic => `(tactic| (
  simp only [hmPre1KeyC, hmDispatch1KeyC, hmOther, letV, eval_letC, caseSumV, bindV, v,
    _root_.SignalPqxdh.LegacyCosted.authCodec, _root_.SignalPqxdh.LegacyCosted.authQenc,
    Comp.eval, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_zero, env_get_succ]
  exact bind_const_congr (eval_ren2_eq $oldC rfl rfl rfl)))

private theorem hm_initPrin_pre (S : Setup) (b : QueryBudget) (s' : authHmShadowStTy.denote) (u : Fin S.N_id) :
    (hmPre1KeyC S b.q_total).eval
        (.cons (projVal hmStTy s'.1) (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc (.initPrin u)) .nil)) =
      ((initPrin1KeyFixedB b.q_total (Γ₁ := [authHybridStateFixedTy, .nat]) (Γ₂ := [.nat])
          (Δ := [authHybridStateFixedTy, .nat]) .zero .zero).eval
        (.cons (projVal authHybridStateFixedTy s'.1.2.1) (.cons (projVal .nat (u : ℕ)) .nil)) >>=
        fun r => pure (Sum.inl (r, projVal muStTy s'.1.2.2))) := by
  hm_base_pre (initPrin1KeyFixedB b.q_total (Γ₁ := [authHybridStateFixedTy, .nat]) (Γ₂ := [.nat]) (Δ := [authHybridStateFixedTy, .nat]) .zero .zero)

private theorem hm_corruptIK_pre (S : Setup) (b : QueryBudget) (s' : authHmShadowStTy.denote) (u : Fin S.N_id) :
    (hmPre1KeyC S b.q_total).eval
        (.cons (projVal hmStTy s'.1) (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc (.corruptIK u)) .nil)) =
      ((corruptFixedB b.q_total (Γ₁ := [authHybridStateFixedTy, .nat]) (Γ₂ := [.nat])
          (Δ := [authHybridStateFixedTy, .nat]) .zero .zero).eval
        (.cons (projVal authHybridStateFixedTy s'.1.2.1) (.cons (projVal .nat (u : ℕ)) .nil)) >>=
        fun r => pure (Sum.inl (r, projVal muStTy s'.1.2.2))) := by
  hm_base_pre (corruptFixedB b.q_total (Γ₁ := [authHybridStateFixedTy, .nat]) (Γ₂ := [.nat]) (Δ := [authHybridStateFixedTy, .nat]) .zero .zero)

private theorem hm_genSPK_pre (S : Setup) (b : QueryBudget) (s' : authHmShadowStTy.denote)
    (u : Fin S.N_id) (j : Fin S.N_recv) :
    (hmPre1KeyC S b.q_total).eval
        (.cons (projVal hmStTy s'.1) (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc (.genSPK u j)) .nil)) =
      ((genSpkFixedB b.q_total (Γ₁ := [authHybridStateFixedTy, .prod .nat .nat]) (Γ₂ := [.prod .nat .nat])
          (Δ := [authHybridStateFixedTy, .prod .nat .nat]) .zero .zero).eval
        (.cons (projVal authHybridStateFixedTy s'.1.2.1)
          (.cons (projVal (.prod .nat .nat) ((u : ℕ), (j : ℕ))) .nil)) >>=
        fun r => pure (Sum.inl (r, projVal muStTy s'.1.2.2))) := by
  hm_base_pre (genSpkFixedB b.q_total (Γ₁ := [authHybridStateFixedTy, .prod .nat .nat]) (Γ₂ := [.prod .nat .nat]) (Δ := [authHybridStateFixedTy, .prod .nat .nat]) .zero .zero)

private theorem hm_genOPK_pre (S : Setup) (b : QueryBudget) (s' : authHmShadowStTy.denote)
    (u : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) :
    (hmPre1KeyC S b.q_total).eval
        (.cons (projVal hmStTy s'.1) (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc (.genOPK u j o)) .nil)) =
      ((genOpkFixedB b.q_total (Γ₁ := [authHybridStateFixedTy, .prod .nat (.prod .nat .nat)])
          (Γ₂ := [.prod .nat (.prod .nat .nat)])
          (Δ := [authHybridStateFixedTy, .prod .nat (.prod .nat .nat)]) .zero .zero).eval
        (.cons (projVal authHybridStateFixedTy s'.1.2.1)
          (.cons (projVal (.prod .nat (.prod .nat .nat)) ((u : ℕ), ((j : ℕ), (o : ℕ)))) .nil)) >>=
        fun r => pure (Sum.inl (r, projVal muStTy s'.1.2.2))) := by
  hm_base_pre (genOpkFixedB b.q_total (Γ₁ := [authHybridStateFixedTy, .prod .nat (.prod .nat .nat)]) (Γ₂ := [.prod .nat (.prod .nat .nat)]) (Δ := [authHybridStateFixedTy, .prod .nat (.prod .nat .nat)]) .zero .zero)

private theorem hm_roQuery_pre (S : Setup) (b : QueryBudget) (s' : authHmShadowStTy.denote) (sec : (PB 192).denote) :
    (hmPre1KeyC S b.q_total).eval
        (.cons (projVal hmStTy s'.1) (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc (.roQuery sec)) .nil)) =
      ((roFixedB b.q_total (Γ₁ := [authHybridStateFixedTy, B 192]) (Γ₂ := [B 192])
          (Δ := [authHybridStateFixedTy, B 192]) .zero .zero).eval
        (.cons (projVal authHybridStateFixedTy s'.1.2.1) (.cons (projVal (B 192) sec) .nil)) >>=
        fun r => pure (Sum.inl (r, projVal muStTy s'.1.2.2))) := by
  hm_base_pre (roFixedB b.q_total (Γ₁ := [authHybridStateFixedTy, B 192]) (Γ₂ := [B 192]) (Δ := [authHybridStateFixedTy, B 192]) .zero .zero)

private theorem hm_roRootQuery_pre (S : Setup) (b : QueryBudget) (s' : authHmShadowStTy.denote)
    (rk dh : (PB 32).denote) :
    (hmPre1KeyC S b.q_total).eval
        (.cons (projVal hmStTy s'.1) (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc (.roRootQuery rk dh)) .nil)) =
      ((roRootFixedB b.q_total (Γ₁ := [authHybridStateFixedTy, .prod (B 32) (B 32)])
          (Γ₂ := [.prod (B 32) (B 32)])
          (Δ := [authHybridStateFixedTy, .prod (B 32) (B 32)]) .zero .zero).eval
        (.cons (projVal authHybridStateFixedTy s'.1.2.1)
          (.cons (projVal (.prod (B 32) (B 32)) (rk, dh)) .nil)) >>=
        fun r => pure (Sum.inl (r, projVal muStTy s'.1.2.2))) := by
  hm_base_pre (roRootFixedB b.q_total (Γ₁ := [authHybridStateFixedTy, .prod (B 32) (B 32)]) (Γ₂ := [.prod (B 32) (B 32)]) (Δ := [authHybridStateFixedTy, .prod (B 32) (B 32)]) .zero .zero)

private theorem hm_registerKey_pre (S : Setup) (b : QueryBudget) (s' : authHmShadowStTy.denote)
    (sk : (PB 32).denote) :
    (hmPre1KeyC S b.q_total).eval
        (.cons (projVal hmStTy s'.1) (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc (.registerKey sk)) .nil)) =
      ((registerFixedB (Γ₁ := [authHybridStateFixedTy, B 32]) (Γ₂ := [B 32])
          (Δ := [authHybridStateFixedTy, B 32]) .zero .zero).eval
        (.cons (projVal authHybridStateFixedTy s'.1.2.1) (.cons (projVal (B 32) sk) .nil)) >>=
        fun r => pure (Sum.inl (r, projVal muStTy s'.1.2.2))) := by
  hm_base_pre (registerFixedB (Γ₁ := [authHybridStateFixedTy, B 32]) (Γ₂ := [B 32]) (Δ := [authHybridStateFixedTy, B 32]) .zero .zero)

private theorem hm_sendOPK_pre (S : Setup) (b : QueryBudget) (s' : authHmShadowStTy.denote)
    (u : Fin S.N_id) (i : Fin S.N_send_opk) (bu : _root_.SignalPqxdh.PreKeyBundleInput)
    (m0 m1 : _root_.SignalPqxdh.Bytes) :
    (hmPre1KeyC S b.q_total).eval
        (.cons (projVal hmStTy s'.1) (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc (.sendOPK u i bu m0 m1)) .nil)) =
      (hmSendC S b.q_total true (Γ₁ := [.nat, authHybridStateFixedTy, muStTy, sendQTy])
          (Γ₂ := [authHybridStateFixedTy, muStTy, sendQTy]) (Γ₃ := [muStTy, sendQTy])
          (Γ₄ := [sendQTy]) (Δ := [.nat, authHybridStateFixedTy, muStTy, sendQTy]) .zero .zero .zero .zero).eval
        (.cons s'.1.1 (.cons (projVal authHybridStateFixedTy s'.1.2.1) (.cons (projVal muStTy s'.1.2.2)
          (.cons (projVal sendQTy (u.val, (i.val, (_root_.ReductionDsl.bundleV (ℓ := 0) (Pt := Empty) bu, (m0, m1))))) .nil)))) := by
  dsimp only [hmPre1KeyC, hmDispatch1KeyC, letV, caseSumV]; iterate 4 rw [eval_letC]
  dsimp only [v, _root_.SignalPqxdh.LegacyCosted.authCodec, _root_.SignalPqxdh.LegacyCosted.authQenc,
    Comp.eval, Expr.eval, Ext.step_wk, Ext.refl_wk]
  simp only [env_get_zero, env_get_succ]; rw [hmSendC_eval_ren4]; congr 1
  simp only [env_get_zero, env_get_succ, Ext.step_wk, Ext.refl_wk]; rcases bu with ⟨_, _, _, _, _ | ⟨_, _⟩, _, _, _⟩ <;> rfl

private theorem hm_sendNoOPK_pre (S : Setup) (b : QueryBudget) (s' : authHmShadowStTy.denote)
    (u : Fin S.N_id) (i : Fin S.N_send_no_opk) (bu : _root_.SignalPqxdh.PreKeyBundleInput)
    (m0 m1 : _root_.SignalPqxdh.Bytes) :
    (hmPre1KeyC S b.q_total).eval
        (.cons (projVal hmStTy s'.1) (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc (.sendNoOPK u i bu m0 m1)) .nil)) =
      (hmSendC S b.q_total false (Γ₁ := [.nat, authHybridStateFixedTy, muStTy, sendQTy])
          (Γ₂ := [authHybridStateFixedTy, muStTy, sendQTy]) (Γ₃ := [muStTy, sendQTy])
          (Γ₄ := [sendQTy]) (Δ := [.nat, authHybridStateFixedTy, muStTy, sendQTy]) .zero .zero .zero .zero).eval
        (.cons s'.1.1 (.cons (projVal authHybridStateFixedTy s'.1.2.1) (.cons (projVal muStTy s'.1.2.2)
          (.cons (projVal sendQTy (u.val, (i.val, (_root_.ReductionDsl.bundleV (ℓ := 0) (Pt := Empty) bu, (m0, m1))))) .nil)))) := by
  dsimp only [hmPre1KeyC, hmDispatch1KeyC, letV, caseSumV]; iterate 4 rw [eval_letC]
  dsimp only [v, _root_.SignalPqxdh.LegacyCosted.authCodec, _root_.SignalPqxdh.LegacyCosted.authQenc,
    Comp.eval, Expr.eval, Ext.step_wk, Ext.refl_wk]
  simp only [env_get_zero, env_get_succ]; rw [hmSendC_eval_ren4]; congr 1
  simp only [env_get_zero, env_get_succ, Ext.step_wk, Ext.refl_wk]; rcases bu with ⟨_, _, _, _, _ | ⟨_, _⟩, _, _, _⟩ <;> rfl

private theorem hm_recvOPK_pre (S : Setup) (b : QueryBudget) (s' : authHmShadowStTy.denote)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (msg : _root_.SignalPqxdh.PreKeyMsg) :
    (hmPre1KeyC S b.q_total).eval
        (.cons (projVal hmStTy s'.1) (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc (.recvOPK k j o msg)) .nil)) =
      (hmRecvC S b.q_total true (Γ₁ := [.nat, authHybridStateFixedTy, muStTy, recvQTy])
          (Γ₂ := [authHybridStateFixedTy, muStTy, recvQTy]) (Γ₃ := [muStTy, recvQTy])
          (Γ₄ := [recvQTy]) (Δ := [.nat, authHybridStateFixedTy, muStTy, recvQTy]) .zero .zero .zero .zero).eval
        (.cons s'.1.1 (.cons (projVal authHybridStateFixedTy s'.1.2.1) (.cons (projVal muStTy s'.1.2.2)
          (.cons (projVal recvQTy (k.val, (j.val, (o.val, _root_.SignalPqxdh.Costed.preKeyMsgV msg)))) .nil)))) := by
  dsimp only [hmPre1KeyC, hmDispatch1KeyC, letV, caseSumV]; iterate 4 rw [eval_letC]
  dsimp only [v, _root_.SignalPqxdh.LegacyCosted.authCodec, _root_.SignalPqxdh.LegacyCosted.authQenc,
    Comp.eval, Expr.eval, Ext.step_wk, Ext.refl_wk]
  simp only [env_get_zero, env_get_succ]; rw [hmRecvC_eval_ren4]; congr 1
  simp only [env_get_zero, env_get_succ, Ext.step_wk, Ext.refl_wk]; rcases msg with ⟨⟨_, _, _, _ | _, _, _⟩, _, _, _⟩ <;> rfl

private theorem hm_recvNoOPK_pre (S : Setup) (b : QueryBudget) (s' : authHmShadowStTy.denote)
    (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk) (msg : _root_.SignalPqxdh.PreKeyMsg) :
    (hmPre1KeyC S b.q_total).eval
        (.cons (projVal hmStTy s'.1) (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc (.recvNoOPK k j l msg)) .nil)) =
      (hmRecvC S b.q_total false (Γ₁ := [.nat, authHybridStateFixedTy, muStTy, recvQTy])
          (Γ₂ := [authHybridStateFixedTy, muStTy, recvQTy]) (Γ₃ := [muStTy, recvQTy])
          (Γ₄ := [recvQTy]) (Δ := [.nat, authHybridStateFixedTy, muStTy, recvQTy]) .zero .zero .zero .zero).eval
        (.cons s'.1.1 (.cons (projVal authHybridStateFixedTy s'.1.2.1) (.cons (projVal muStTy s'.1.2.2)
          (.cons (projVal recvQTy (k.val, (j.val, (l.val, _root_.SignalPqxdh.Costed.preKeyMsgV msg)))) .nil)))) := by
  dsimp only [hmPre1KeyC, hmDispatch1KeyC, letV, caseSumV]; iterate 4 rw [eval_letC]
  dsimp only [v, _root_.SignalPqxdh.LegacyCosted.authCodec, _root_.SignalPqxdh.LegacyCosted.authQenc,
    Comp.eval, Expr.eval, Ext.step_wk, Ext.refl_wk]
  simp only [env_get_zero, env_get_succ]; rw [hmRecvC_eval_ren4]; congr 1
  simp only [env_get_zero, env_get_succ, Ext.step_wk, Ext.refl_wk]; rcases msg with ⟨⟨_, _, _, _ | _, _, _⟩, _, _, _⟩ <;> rfl

private theorem hmSendC_leaves_std (S : Setup) (K : ℕ) {n nRo nRt : ℕ} (opk : Bool)
    (jt0 : ℕ) (fhst0 : authHybridStateFixedTy.denote) (mst0 : muStTy.denote) (x0 : sendQTy.denote)
    (hb0 : AuthFixedValOnlineBounded n fhst0) (hMu0 : MuValBounded n mst0)
    (hRo0 : (valRoCache fhst0.1.1).length ≤ nRo) (hRt0 : (valRootRoCache fhst0.1.1).length ≤ nRt)
    (hRoQ : nRo ≤ K) (hRtQ : nRt ≤ K) :
    AllLeaves (HmPreLeafInv n fhst0)
      ((hmSendC S K opk
        (Γ₁ := [.nat, authHybridStateFixedTy, muStTy, sendQTy])
        (Γ₂ := [authHybridStateFixedTy, muStTy, sendQTy])
        (Γ₃ := [muStTy, sendQTy]) (Γ₄ := [sendQTy])
        (Δ := [.nat, authHybridStateFixedTy, muStTy, sendQTy]) .zero .zero .zero .zero).eval
        (.cons jt0 (.cons fhst0 (.cons mst0 (.cons x0 .nil))))) :=
  hmSendC_leaves S K opk .zero .zero .zero .zero _
    (by simpa only [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hb0)
    (by simpa only [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using Nat.le_trans hRo0 hRoQ)
    (by simpa only [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using Nat.le_trans hRt0 hRtQ)
    (by simpa only [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hMu0)

private theorem hmRecvC_leaves_std (S : Setup) (K : ℕ) {n nRo nRt : ℕ} (opk : Bool)
    (jt0 : ℕ) (fhst0 : authHybridStateFixedTy.denote) (mst0 : muStTy.denote) (x0 : recvQTy.denote)
    (hb0 : AuthFixedValOnlineBounded n fhst0) (hMu0 : MuValBounded n mst0)
    (hRo0 : (valRoCache fhst0.1.1).length ≤ nRo) (hRt0 : (valRootRoCache fhst0.1.1).length ≤ nRt)
    (hOnQ : n ≤ K) (hRoQ : nRo ≤ K) (hRtQ : nRt ≤ K) :
    AllLeaves (HmPreLeafInv n fhst0)
      ((hmRecvC S K opk
        (Γ₁ := [.nat, authHybridStateFixedTy, muStTy, recvQTy])
        (Γ₂ := [authHybridStateFixedTy, muStTy, recvQTy])
        (Γ₃ := [muStTy, recvQTy]) (Γ₄ := [recvQTy])
        (Δ := [.nat, authHybridStateFixedTy, muStTy, recvQTy]) .zero .zero .zero .zero).eval
        (.cons jt0 (.cons fhst0 (.cons mst0 (.cons x0 .nil))))) := by
  rw [← hmRecvKC_fuel_eq S (K_on := K) (K_ro := K) opk .zero .zero .zero .zero _
    (by simpa only [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hb0)
    (by simpa only [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hMu0)
    (by simpa only [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hRo0)
    (by simpa only [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hRt0)
    hOnQ hOnQ hRoQ hRoQ hRtQ hRtQ]
  exact hmRecvKC_leaves S K K opk .zero .zero .zero .zero _
    (by simpa only [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hb0)
    (by simpa only [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hMu0)
    (by simpa only [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using Nat.le_trans hRo0 hRoQ)
    (by simpa only [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using Nat.le_trans hRt0 hRtQ)

private theorem dispatchAuthQ_eval_match {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {S : Setup} {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig}
    (qE : Expr pqAtomicOps Γ (authCodec S).Q) (ρ : Env Γ) (t : AuthQuery S)
    (hQ : qE.eval ρ = (authCodec S).qenc t)
    (a1 a2 : Comp pqAtomicOps I (.nat :: Γ) out)
    (a3 : Comp pqAtomicOps I (.prod .nat .nat :: Γ) out)
    (a4 : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: Γ) out)
    (a5 a6 : Comp pqAtomicOps I (authSendQAtomicTy :: Γ) out)
    (a7 a8 : Comp pqAtomicOps I (authRecvQAtomicTy :: Γ) out)
    (a9 : Comp pqAtomicOps I (PB 192 :: Γ) out)
    (a10 : Comp pqAtomicOps I (.prod (PB 32) (PB 32) :: Γ) out)
    (a11 : Comp pqAtomicOps I (.unit :: Γ) out)
    (a12 : Comp pqAtomicOps I (PB 32 :: Γ) out) :
    (AuthCoreK.dispatchAuthQ qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12).eval ρ =
      match t with
      | .initPrin u => a1.eval (.cons u.val ρ)
      | .corruptIK u => a2.eval (.cons u.val ρ)
      | .genSPK u j => a3.eval (.cons (u.val, j.val) ρ)
      | .genOPK u j o => a4.eval (.cons (u.val, (j.val, o.val)) ρ)
      | .sendOPK u i bu m0 m1 =>
        a5.eval (.cons (u.val, (i.val, (_root_.ReductionDsl.bundleV (ℓ := 0) (Pt := Empty) bu, (m0, m1)))) ρ)
      | .sendNoOPK u i bu m0 m1 =>
        a6.eval (.cons (u.val, (i.val, (_root_.ReductionDsl.bundleV (ℓ := 0) (Pt := Empty) bu, (m0, m1)))) ρ)
      | .recvOPK k j o msg =>
        a7.eval (.cons (k.val, (j.val, (o.val, _root_.SignalPqxdh.Costed.preKeyMsgV msg))) ρ)
      | .recvNoOPK k j l msg =>
        a8.eval (.cons (k.val, (j.val, (l.val, _root_.SignalPqxdh.Costed.preKeyMsgV msg))) ρ)
      | .roQuery sec => a9.eval (.cons sec ρ)
      | .roRootQuery rk dh => a10.eval (.cons (rk, dh) ρ)
      | .revealDhSecrets => a11.eval (.cons () ρ)
      | .registerKey sk => a12.eval (.cons sk ρ) := by
  rw [dispatchAuthQ_eval_qenc qE ρ t hQ]
  cases t <;> rfl

private theorem hmSendOPK_sim (S : Setup) (b : QueryBudget) (c : Fin 4 → ℕ)
    (s' : authHmShadowStTy.denote) (u : Fin S.N_id) (i : Fin S.N_send_opk)
    (bu : _root_.SignalPqxdh.PreKeyBundleInput) (m0 m1 : _root_.SignalPqxdh.Bytes)
    (hroom : ∀ j : Fin 4, authSimPred S j (.sendOPK u i bu m0 m1) → c j + 1 ≤ authSimBounds b j)
    (hInv : AuthHmInv S b c s') :
    let F := AuthKindFuels.ofBudget S b
    let xAtom : (embedTy sendQTy).denote :=
      (u.val, (i.val, (_root_.ReductionDsl.bundleV (ℓ := 0) (Pt := Empty) bu, (m0, m1))))
    let ρ := Env.cons xAtom (.cons s' (.cons ((authCodec S).qenc (.sendOPK u i bu m0 m1)) .nil))
    let arm : Comp pqAtomicOps pqPrfHmacIface [embedTy sendQTy, .prod (embedTy hmStTy) roBothAvlTy, (authCodec S).Q]
        (.prod (authCodec S).R (.prod (embedTy hmStTy) roBothAvlTy)) :=
      .bind (liftPrfHmac1 (letV (.fst (.var .zero)) fun s => letV (.snd (.var (.succ .zero))) fun x =>
           letV (.fst (v s)) fun jt => letV (.fst (.snd (v s))) fun fhst => letV (.snd (.snd (v s))) fun mst =>
           bindV (liftPrimComp (hmSendKC S F.K_on F.K_ro true jt fhst mst x)) fun _pre =>
             hmPostRunC F.K_on (.succ (.succ (.succ .zero))) .zero)
          (.pair (.fst .v1) .v0))
        (.bind (syncRoBothC F.K_cap (fixedRoCacheE (.fst (.snd (.snd .v0)))) (fixedRootRoCacheE (.fst (.snd
            (.snd .v0)))) (.snd .v2))
          (.ret (.pair (.fst .v1) (.pair (.snd .v1) .v0))))
    Prod.map id forgetHm <$> arm.eval ρ =
      (prfHmacOldAtomicProg S b).handle.eval (.cons (forgetHm s') (.cons ((authCodec S).qenc (.sendOPK u i bu m0 m1)) .nil)) ∧
    ∀ p ∈ support (arm.eval ρ), AuthHmInv S b (bumpPred (authSimPred S) c (.sendOPK u i bu m0 m1)) p.2 := by
  have hOn : authSimPred S 0 (.sendOPK u i bu m0 m1) := trivial
  have ⟨hb0, hMu0, hRo0, hRoot0, hOnK, hOnQ, hRoK, hRoQ, hRtK, hRtQ⟩ :=
    hmOnline_bounds S b c s' (.sendOPK u i bu m0 m1) hOn hroom hInv
  exact hmOnlineArm_sim S b (arg := sendQTy)
    (fun jt fhst mst x => hmSendKC S (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_ro true jt fhst mst x)
    (fun jt fhst mst x => hmSendC S b.q_total true jt fhst mst x) c s' (.sendOPK u i bu m0 m1)
    (xAtom := (u.val, (i.val, (_root_.ReductionDsl.bundleV (ℓ := 0) (Pt := Empty) bu, (m0, m1))))) hOn
    (hm_sendOPK_pre S b s' u i bu m0 m1)
    (fun jt fhst mst x env5 hJ hF hM hX => by
      rw [hmSendKC_fuel_eq S true jt fhst mst x env5 (hF ▸ hb0) (hF ▸ hRo0) (hF ▸ hRoot0) (hM ▸ hMu0) hOnK hOnQ hRoK hRoQ hRtK hRtQ,
        hmSendC_eval_ren4, hJ, hF, hM, hX])
    (hmSendC_leaves_std S b.q_total true s'.1.1 (projVal authHybridStateFixedTy s'.1.2.1)
      (projVal muStTy s'.1.2.2) (projVal sendQTy (u.val, (i.val, (_root_.ReductionDsl.bundleV (ℓ := 0) (Pt := Empty) bu, (m0, m1)))))
      hb0 hMu0 hRo0 hRoot0 hRoQ hRtQ) hroom hInv

private theorem hmSendNoOPK_sim (S : Setup) (b : QueryBudget) (c : Fin 4 → ℕ)
    (s' : authHmShadowStTy.denote) (u : Fin S.N_id) (i : Fin S.N_send_no_opk)
    (bu : _root_.SignalPqxdh.PreKeyBundleInput) (m0 m1 : _root_.SignalPqxdh.Bytes)
    (hroom : ∀ j : Fin 4, authSimPred S j (.sendNoOPK u i bu m0 m1) → c j + 1 ≤ authSimBounds b j)
    (hInv : AuthHmInv S b c s') :
    let F := AuthKindFuels.ofBudget S b
    let xAtom : (embedTy sendQTy).denote :=
      (u.val, (i.val, (_root_.ReductionDsl.bundleV (ℓ := 0) (Pt := Empty) bu, (m0, m1))))
    let ρ := Env.cons xAtom (.cons s' (.cons ((authCodec S).qenc (.sendNoOPK u i bu m0 m1)) .nil))
    let arm : Comp pqAtomicOps pqPrfHmacIface [embedTy sendQTy, .prod (embedTy hmStTy) roBothAvlTy, (authCodec S).Q]
        (.prod (authCodec S).R (.prod (embedTy hmStTy) roBothAvlTy)) :=
      .bind (liftPrfHmac1 (letV (.fst (.var .zero)) fun s => letV (.snd (.var (.succ .zero))) fun x =>
           letV (.fst (v s)) fun jt => letV (.fst (.snd (v s))) fun fhst => letV (.snd (.snd (v s))) fun mst =>
           bindV (liftPrimComp (hmSendKC S F.K_on F.K_ro false jt fhst mst x)) fun _pre =>
             hmPostRunC F.K_on (.succ (.succ (.succ .zero))) .zero)
          (.pair (.fst .v1) .v0))
        (.bind (syncRoBothC F.K_cap (fixedRoCacheE (.fst (.snd (.snd .v0)))) (fixedRootRoCacheE (.fst (.snd
            (.snd .v0)))) (.snd .v2))
          (.ret (.pair (.fst .v1) (.pair (.snd .v1) .v0))))
    Prod.map id forgetHm <$> arm.eval ρ =
      (prfHmacOldAtomicProg S b).handle.eval (.cons (forgetHm s') (.cons ((authCodec S).qenc (.sendNoOPK u i bu m0 m1)) .nil)) ∧
    ∀ p ∈ support (arm.eval ρ), AuthHmInv S b (bumpPred (authSimPred S) c (.sendNoOPK u i bu m0 m1)) p.2 := by
  have hOn : authSimPred S 0 (.sendNoOPK u i bu m0 m1) := trivial
  have ⟨hb0, hMu0, hRo0, hRoot0, hOnK, hOnQ, hRoK, hRoQ, hRtK, hRtQ⟩ :=
    hmOnline_bounds S b c s' (.sendNoOPK u i bu m0 m1) hOn hroom hInv
  exact hmOnlineArm_sim S b (arg := sendQTy)
    (fun jt fhst mst x => hmSendKC S (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_ro false jt fhst mst x)
    (fun jt fhst mst x => hmSendC S b.q_total false jt fhst mst x) c s' (.sendNoOPK u i bu m0 m1)
    (xAtom := (u.val, (i.val, (_root_.ReductionDsl.bundleV (ℓ := 0) (Pt := Empty) bu, (m0, m1))))) hOn
    (hm_sendNoOPK_pre S b s' u i bu m0 m1)
    (fun jt fhst mst x env5 hJ hF hM hX => by
      rw [hmSendKC_fuel_eq S false jt fhst mst x env5 (hF ▸ hb0) (hF ▸ hRo0) (hF ▸ hRoot0) (hM ▸ hMu0) hOnK hOnQ hRoK hRoQ hRtK hRtQ,
        hmSendC_eval_ren4, hJ, hF, hM, hX])
    (hmSendC_leaves_std S b.q_total false s'.1.1 (projVal authHybridStateFixedTy s'.1.2.1)
      (projVal muStTy s'.1.2.2) (projVal sendQTy (u.val, (i.val, (_root_.ReductionDsl.bundleV (ℓ := 0) (Pt := Empty) bu, (m0, m1)))))
      hb0 hMu0 hRo0 hRoot0 hRoQ hRtQ) hroom hInv

private theorem hmRecvOPK_sim (S : Setup) (b : QueryBudget) (c : Fin 4 → ℕ)
    (s' : authHmShadowStTy.denote) (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk)
    (msg : _root_.SignalPqxdh.PreKeyMsg)
    (hroom : ∀ j' : Fin 4, authSimPred S j' (.recvOPK k j o msg) → c j' + 1 ≤ authSimBounds b j')
    (hInv : AuthHmInv S b c s') :
    let F := AuthKindFuels.ofBudget S b
    let xAtom : (embedTy recvQTy).denote :=
      (k.val, (j.val, (o.val, _root_.SignalPqxdh.Costed.preKeyMsgV msg)))
    let ρ := Env.cons xAtom (.cons s' (.cons ((authCodec S).qenc (.recvOPK k j o msg)) .nil))
    let arm : Comp pqAtomicOps pqPrfHmacIface [embedTy recvQTy, .prod (embedTy hmStTy) roBothAvlTy, (authCodec S).Q]
        (.prod (authCodec S).R (.prod (embedTy hmStTy) roBothAvlTy)) :=
      .bind (liftPrfHmac1 (letV (.fst (.var .zero)) fun s => letV (.snd (.var (.succ .zero))) fun x =>
           letV (.fst (v s)) fun jt => letV (.fst (.snd (v s))) fun fhst => letV (.snd (.snd (v s))) fun mst =>
           bindV (liftPrimComp (hmRecvKC S F.K_on F.K_ro true jt fhst mst x)) fun _pre =>
             hmPostRunC F.K_on (.succ (.succ (.succ .zero))) .zero)
          (.pair (.fst .v1) .v0))
        (.bind (syncRoBothC F.K_cap (fixedRoCacheE (.fst (.snd (.snd .v0)))) (fixedRootRoCacheE (.fst (.snd
            (.snd .v0)))) (.snd .v2))
          (.ret (.pair (.fst .v1) (.pair (.snd .v1) .v0))))
    Prod.map id forgetHm <$> arm.eval ρ =
      (prfHmacOldAtomicProg S b).handle.eval (.cons (forgetHm s') (.cons ((authCodec S).qenc (.recvOPK k j o msg)) .nil)) ∧
    ∀ p ∈ support (arm.eval ρ), AuthHmInv S b (bumpPred (authSimPred S) c (.recvOPK k j o msg)) p.2 := by
  have hOn : authSimPred S 0 (.recvOPK k j o msg) := trivial
  have ⟨hb0, hMu0, hRo0, hRoot0, hOnK, hOnQ, hRoK, hRoQ, hRtK, hRtQ⟩ :=
    hmOnline_bounds S b c s' (.recvOPK k j o msg) hOn hroom hInv
  exact hmOnlineArm_sim S b (arg := recvQTy)
    (fun jt fhst mst x => hmRecvKC S (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_ro true jt fhst mst x)
    (fun jt fhst mst x => hmRecvC S b.q_total true jt fhst mst x) c s' (.recvOPK k j o msg)
    (xAtom := (k.val, (j.val, (o.val, _root_.SignalPqxdh.Costed.preKeyMsgV msg)))) hOn
    (hm_recvOPK_pre S b s' k j o msg)
    (fun jt fhst mst x env5 hJ hF hM hX => by
      rw [hmRecvKC_fuel_eq S true jt fhst mst x env5 (hF ▸ hb0) (hM ▸ hMu0) (hF ▸ hRo0) (hF ▸ hRoot0) hOnK hOnQ hRoK hRoQ hRtK hRtQ,
        hmRecvC_eval_ren4, hJ, hF, hM, hX])
    (hmRecvC_leaves_std S b.q_total true s'.1.1 (projVal authHybridStateFixedTy s'.1.2.1)
      (projVal muStTy s'.1.2.2) (projVal recvQTy (k.val, (j.val, (o.val, _root_.SignalPqxdh.Costed.preKeyMsgV msg))))
      hb0 hMu0 hRo0 hRoot0 hOnQ hRoQ hRtQ) hroom hInv

private theorem hmRecvNoOPK_sim (S : Setup) (b : QueryBudget) (c : Fin 4 → ℕ)
    (s' : authHmShadowStTy.denote) (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk)
    (msg : _root_.SignalPqxdh.PreKeyMsg)
    (hroom : ∀ j' : Fin 4, authSimPred S j' (.recvNoOPK k j l msg) → c j' + 1 ≤ authSimBounds b j')
    (hInv : AuthHmInv S b c s') :
    let F := AuthKindFuels.ofBudget S b
    let xAtom : (embedTy recvQTy).denote :=
      (k.val, (j.val, (l.val, _root_.SignalPqxdh.Costed.preKeyMsgV msg)))
    let ρ := Env.cons xAtom (.cons s' (.cons ((authCodec S).qenc (.recvNoOPK k j l msg)) .nil))
    let arm : Comp pqAtomicOps pqPrfHmacIface [embedTy recvQTy, .prod (embedTy hmStTy) roBothAvlTy, (authCodec S).Q]
        (.prod (authCodec S).R (.prod (embedTy hmStTy) roBothAvlTy)) :=
      .bind (liftPrfHmac1 (letV (.fst (.var .zero)) fun s => letV (.snd (.var (.succ .zero))) fun x =>
           letV (.fst (v s)) fun jt => letV (.fst (.snd (v s))) fun fhst => letV (.snd (.snd (v s))) fun mst =>
           bindV (liftPrimComp (hmRecvKC S F.K_on F.K_ro false jt fhst mst x)) fun _pre =>
             hmPostRunC F.K_on (.succ (.succ (.succ .zero))) .zero)
          (.pair (.fst .v1) .v0))
        (.bind (syncRoBothC F.K_cap (fixedRoCacheE (.fst (.snd (.snd .v0)))) (fixedRootRoCacheE (.fst (.snd
            (.snd .v0)))) (.snd .v2))
          (.ret (.pair (.fst .v1) (.pair (.snd .v1) .v0))))
    Prod.map id forgetHm <$> arm.eval ρ =
      (prfHmacOldAtomicProg S b).handle.eval (.cons (forgetHm s') (.cons ((authCodec S).qenc (.recvNoOPK k j l msg)) .nil)) ∧
    ∀ p ∈ support (arm.eval ρ), AuthHmInv S b (bumpPred (authSimPred S) c (.recvNoOPK k j l msg)) p.2 := by
  have hOn : authSimPred S 0 (.recvNoOPK k j l msg) := trivial
  have ⟨hb0, hMu0, hRo0, hRoot0, hOnK, hOnQ, hRoK, hRoQ, hRtK, hRtQ⟩ :=
    hmOnline_bounds S b c s' (.recvNoOPK k j l msg) hOn hroom hInv
  exact hmOnlineArm_sim S b (arg := recvQTy)
    (fun jt fhst mst x => hmRecvKC S (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_ro false jt fhst mst x)
    (fun jt fhst mst x => hmRecvC S b.q_total false jt fhst mst x) c s' (.recvNoOPK k j l msg)
    (xAtom := (k.val, (j.val, (l.val, _root_.SignalPqxdh.Costed.preKeyMsgV msg)))) hOn
    (hm_recvNoOPK_pre S b s' k j l msg)
    (fun jt fhst mst x env5 hJ hF hM hX => by
      rw [hmRecvKC_fuel_eq S false jt fhst mst x env5 (hF ▸ hb0) (hM ▸ hMu0) (hF ▸ hRo0) (hF ▸ hRoot0) hOnK hOnQ hRoK hRoQ hRtK hRtQ,
        hmRecvC_eval_ren4, hJ, hF, hM, hX])
    (hmRecvC_leaves_std S b.q_total false s'.1.1 (projVal authHybridStateFixedTy s'.1.2.1)
      (projVal muStTy s'.1.2.2) (projVal recvQTy (k.val, (j.val, (l.val, _root_.SignalPqxdh.Costed.preKeyMsgV msg))))
      hb0 hMu0 hRo0 hRoot0 hOnQ hRoQ hRtQ) hroom hInv

private theorem hmRoQuery_sim (S : Setup) (b : QueryBudget) (c : Fin 4 → ℕ)
    (s' : authHmShadowStTy.denote) (sec : (PB 192).denote)
    (hroom : ∀ j : Fin 4, authSimPred S j (.roQuery sec) → c j + 1 ≤ authSimBounds b j)
    (hInv : AuthHmInv S b c s') :
    let F := AuthKindFuels.ofBudget S b
    let ρ : Env [PB 192, authHmShadowStTy, (authCodec S).Q] :=
      Env.cons sec (.cons s' (.cons ((authCodec S).qenc (.roQuery sec)) .nil))
    let arm : Comp pqAtomicOps pqPrfHmacIface
        [PB 192, authHmShadowStTy, (authCodec S).Q]
        (.prod (authCodec S).R authHmShadowStTy) :=
      .bind (roFixedShadowArmC aiPrfHmac F.K_cap (.pair (.fst (.snd (.fst .v1))) (.snd .v1)) .v0)
        (.ret (.pair (.fst .v0) (hmRebuildE (.fst .v2) (.snd .v0))))
    Prod.map id forgetHm <$> arm.eval ρ =
      (prfHmacOldAtomicProg S b).handle.eval (.cons (forgetHm s') (.cons ((authCodec S).qenc (.roQuery sec)) .nil)) ∧
    ∀ p ∈ support (arm.eval ρ), AuthHmInv S b (bumpPred (authSimPred S) c (.roQuery sec)) p.2 := by
  intro F ρ arm
  have ⟨_, hOld, hKR⟩ := AuthCounterInv.ro_step_bounds hInv.counter_inv (t := .roQuery sec) trivial hroom
  have hSim := roFixedShadowArmC_sim_hmac S b (.pair (.fst (.snd (.fst .v1))) (.snd .v1)) .v0
    (.cons (sec : (B 192).denote) (.cons s' (.cons ((authCodec S).qenc (.roQuery sec)) .nil)))
    (hmShadowFixed s') sec rfl rfl hInv.shadow_ok.fixed_ok (by omega) (by omega)
  have hB0 : bumpPred (authSimPred S) c (.roQuery sec) 0 = c 0 := by
    simp [bumpPred, authSimPred, _root_.SignalPqxdh.isAuthOnlineQuery]
  have hB1 : bumpPred (authSimPred S) c (.roQuery sec) 1 = c 1 + 1 := by
    simp [bumpPred, authSimPred, _root_.SignalPqxdh.isAuthRoQuery]
  have hB2 : bumpPred (authSimPred S) c (.roQuery sec) 2 = c 2 := by
    simp [bumpPred, authSimPred, _root_.SignalPqxdh.isAuthRoRootQuery]
  have hGe0 : c 0 ≤ bumpPred (authSimPred S) c (.roQuery sec) 0 := by omega
  exact hmFixedShadowArm_sim S b (arg := B 192) c s' (.roQuery sec) sec _
    (roFixedB b.q_total (Γ₁ := [authHybridStateFixedTy, B 192]) (Γ₂ := [B 192]) (Δ := [authHybridStateFixedTy, B 192]) .zero .zero)
    hroom hInv ⟨hSim.1, fun q0 hq0 => (hSim.2 q0 hq0).mono (by omega) (by omega) (by omega)⟩ hGe0 (hm_roQuery_pre S b s' sec)

private theorem hmRoRootQuery_sim (S : Setup) (b : QueryBudget) (c : Fin 4 → ℕ)
    (s' : authHmShadowStTy.denote) (rk dh : (PB 32).denote)
    (hroom : ∀ j : Fin 4, authSimPred S j (.roRootQuery rk dh) → c j + 1 ≤ authSimBounds b j)
    (hInv : AuthHmInv S b c s') :
    let F := AuthKindFuels.ofBudget S b
    let ρ : Env [.prod (PB 32) (PB 32), authHmShadowStTy, (authCodec S).Q] :=
      Env.cons (rk, dh) (.cons s' (.cons ((authCodec S).qenc (.roRootQuery rk dh)) .nil))
    let arm : Comp pqAtomicOps pqPrfHmacIface
        [.prod (PB 32) (PB 32), authHmShadowStTy, (authCodec S).Q]
        (.prod (authCodec S).R authHmShadowStTy) :=
      .bind (roRootFixedShadowArmC aiPrfHmac F.K_cap (.pair (.fst (.snd (.fst .v1))) (.snd .v1)) .v0)
        (.ret (.pair (.fst .v0) (hmRebuildE (.fst .v2) (.snd .v0))))
    Prod.map id forgetHm <$> arm.eval ρ =
      (prfHmacOldAtomicProg S b).handle.eval (.cons (forgetHm s') (.cons ((authCodec S).qenc (.roRootQuery rk dh)) .nil)) ∧
    ∀ p ∈ support (arm.eval ρ), AuthHmInv S b (bumpPred (authSimPred S) c (.roRootQuery rk dh)) p.2 := by
  intro F ρ arm
  have ⟨_, hOld, hKR⟩ := AuthCounterInv.roRoot_step_bounds hInv.counter_inv (t := .roRootQuery rk dh) trivial hroom
  have hSim := roRootFixedShadowArmC_sim_hmac S b (.pair (.fst (.snd (.fst .v1))) (.snd .v1)) .v0
    (.cons ((rk, dh) : (Ty.prod (B 32) (B 32)).denote) (.cons s' (.cons ((authCodec S).qenc
        (.roRootQuery rk dh)) .nil)))
    (hmShadowFixed s') (rk, dh) rfl rfl hInv.shadow_ok.fixed_ok (by omega) (by omega)
  have hB0 : bumpPred (authSimPred S) c (.roRootQuery rk dh) 0 = c 0 := by
    simp [bumpPred, authSimPred, _root_.SignalPqxdh.isAuthOnlineQuery]
  have hB1 : bumpPred (authSimPred S) c (.roRootQuery rk dh) 1 = c 1 := by
    simp [bumpPred, authSimPred, _root_.SignalPqxdh.isAuthRoQuery]
  have hB2 : bumpPred (authSimPred S) c (.roRootQuery rk dh) 2 = c 2 + 1 := by
    simp [bumpPred, authSimPred, _root_.SignalPqxdh.isAuthRoRootQuery]
  have hGe0 : c 0 ≤ bumpPred (authSimPred S) c (.roRootQuery rk dh) 0 := by omega
  exact hmFixedShadowArm_sim S b (arg := .prod (B 32) (B 32)) c s' (.roRootQuery rk dh) (rk, dh) _
    (roRootFixedB b.q_total (Γ₁ := [authHybridStateFixedTy, .prod (B 32) (B 32)]) (Γ₂ := [.prod (B 32) (B 32)])
      (Δ := [authHybridStateFixedTy, .prod (B 32) (B 32)]) .zero .zero)
    hroom hInv ⟨hSim.1, fun q0 hq0 => (hSim.2 q0 hq0).mono (by omega) (by omega) (by omega)⟩ hGe0 (hm_roRootQuery_pre S b s' rk dh)

private theorem prfHmac1KeyKindProg_handle_sim (S : Setup) (b : QueryBudget)
    (c : Fin 4 → ℕ) (s' : authHmShadowStTy.denote) (t : AuthQuery S)
    (hroom : ∀ j : Fin 4, authSimPred S j t → c j + 1 ≤ authSimBounds b j) (hInv : AuthHmInv S b c s') :
    Prod.map id forgetHm <$> (prfHmac1KeyKindProg S b).handle.eval (.cons s' (.cons ((authCodec S).qenc t) .nil)) =
      (prfHmacOldAtomicProg S b).handle.eval (.cons (forgetHm s') (.cons ((authCodec S).qenc t) .nil)) ∧
    ∀ p ∈ support ((prfHmac1KeyKindProg S b).handle.eval (.cons s' (.cons ((authCodec S).qenc t) .nil))),
      AuthHmInv S b (bumpPred (authSimPred S) c t) p.2 := by
  let F := AuthKindFuels.ofBudget S b
  change Prod.map id forgetHm <$> (prfHmacKindHandleC S F).eval
      (.cons s' (.cons ((authCodec S).qenc t) .nil)) = _ ∧
    ∀ p ∈ support ((prfHmacKindHandleC S F).eval
      (.cons s' (.cons ((authCodec S).qenc t) .nil))), _
  dsimp only [prfHmacKindHandleC]
  erw [dispatchAuthQ_eval_match (.var (.succ .zero)) (.cons s' (.cons ((authCodec S).qenc t) .nil)) t rfl]
  cases t with
  | initPrin u =>
    dsimp only
    have hOn : authSimPred S 0 (.initPrin u) := trivial
    have ⟨hn, _, _, _⟩ := AuthCounterInv.online_step_bounds hInv.counter_inv (t := .initPrin u) hOn hroom
    with_reducible
      refine hmBaseArm_sim S b (arg := .nat)
        (fun fhst x => initPrin1KeyFixedKB F fhst x) (fun fhst x => initPrin1KeyFixedB b.q_total fhst x)
        ?_ c s' (.initPrin u) u hOn hroom hInv ?_ (hm_initPrin_pre S b s' u)
    · rfl
    · have h := initPrinFixedShadowB_sim tlPrfHmac liftPrimComp liftPrimComp_eval_congr mem_support_liftPrimComp S b
        (hmShadowFixed s') u hInv.shadow_ok.fixed_ok hn
      dsimp only at h; with_reducible exact h
  | corruptIK u =>
    dsimp only
    have hOn : authSimPred S 0 (.corruptIK u) := trivial
    have ⟨hn, _, _, _⟩ := AuthCounterInv.online_step_bounds hInv.counter_inv (t := .corruptIK u) hOn hroom
    with_reducible
      refine hmBaseArm_sim S b (arg := .nat)
        (fun fhst x => corruptFixedKB F fhst x) (fun fhst x => corruptFixedB b.q_total fhst x)
        ?_ c s' (.corruptIK u) u hOn hroom hInv ?_ (hm_corruptIK_pre S b s' u)
    · rfl
    · have h := corruptFixedShadowB_sim tlPrfHmac liftPrimComp liftPrimComp_eval_congr mem_support_liftPrimComp S b
        (hmShadowFixed s') u hInv.shadow_ok.fixed_ok hn
      dsimp only at h; with_reducible exact h
  | genSPK u j =>
    dsimp only
    have hOn : authSimPred S 0 (.genSPK u j) := trivial
    have ⟨hn, _, _, _⟩ := AuthCounterInv.online_step_bounds hInv.counter_inv (t := .genSPK u j) hOn hroom
    with_reducible
      refine hmBaseArm_sim S b (arg := .prod .nat .nat)
        (fun fhst x => genSpkFixedKB F fhst x) (fun fhst x => genSpkFixedB b.q_total fhst x)
        ?_ c s' (.genSPK u j) (u, j) hOn hroom hInv ?_ (hm_genSPK_pre S b s' u j)
    · rfl
    · have h := genSpkFixedShadowB_sim tlPrfHmac liftPrimComp liftPrimComp_eval_congr mem_support_liftPrimComp S b
        (hmShadowFixed s') (u, j) hInv.shadow_ok.fixed_ok hn
      dsimp only at h; with_reducible exact h
  | genOPK u j o =>
    dsimp only
    have hOn : authSimPred S 0 (.genOPK u j o) := trivial
    have ⟨hn, _, _, _⟩ := AuthCounterInv.online_step_bounds hInv.counter_inv (t := .genOPK u j o) hOn hroom
    with_reducible
      refine hmBaseArm_sim S b (arg := .prod .nat (.prod .nat .nat))
        (fun fhst x => genOpkFixedKB F fhst x) (fun fhst x => genOpkFixedB b.q_total fhst x)
        ?_ c s' (.genOPK u j o) (u, (j, o)) hOn hroom hInv ?_ (hm_genOPK_pre S b s' u j o)
    · rfl
    · have h := genOpkFixedShadowB_sim tlPrfHmac liftPrimComp liftPrimComp_eval_congr mem_support_liftPrimComp S b
        (hmShadowFixed s') (u, (j, o)) hInv.shadow_ok.fixed_ok hn
      dsimp only at h; with_reducible exact h
  | sendOPK u i bu m0 m1 =>
    dsimp only
    have h := hmSendOPK_sim S b c s' u i bu m0 m1 hroom hInv
    dsimp only at h; with_reducible exact h
  | sendNoOPK u i bu m0 m1 =>
    dsimp only
    have h := hmSendNoOPK_sim S b c s' u i bu m0 m1 hroom hInv
    dsimp only at h; with_reducible exact h
  | recvOPK k j o msg =>
    dsimp only
    have h := hmRecvOPK_sim S b c s' k j o msg hroom hInv
    dsimp only at h; with_reducible exact h
  | recvNoOPK k j l msg =>
    dsimp only
    have h := hmRecvNoOPK_sim S b c s' k j l msg hroom hInv
    dsimp only at h; with_reducible exact h
  | roQuery sec =>
    dsimp only
    have h := hmRoQuery_sim S b c s' sec hroom hInv
    dsimp only at h; with_reducible exact h
  | roRootQuery rk dh =>
    dsimp only
    have h := hmRoRootQuery_sim S b c s' rk dh hroom hInv
    dsimp only at h; with_reducible exact h
  | revealDhSecrets => dsimp only; with_reducible exact revealDh_sim S b c s' hroom hInv
  | registerKey sk =>
    dsimp only
    have hOn : authSimPred S 0 (.registerKey sk) := trivial
    with_reducible
      refine hmBaseArm_sim S b (arg := B 32) (fun fhst x => registerFixedKB fhst x) (fun fhst x => registerFixedB fhst x)
        ?_ c s' (.registerKey sk) sk hOn hroom hInv ?_ (hm_registerKey_pre S b s' sk)
    · rfl
    · exact ⟨rfl, registerFixedShadowB_sim tlPrfHmac liftPrimComp mem_support_liftPrimComp S b
        (hmShadowFixed s') sk hInv.shadow_ok.fixed_ok⟩

/-- Forgetful simulation bundle for `prfHmac1KeyKindProg` against `prfHmacOldAtomicProg`. -/
theorem prfHmac1KeyKindProg_forgetSim (S : Setup) (b : QueryBudget) (x : Unit) :
    ForgetSim (prfHmac1KeyKindProg S b) (prfHmacOldAtomicProg S b)
      forgetHm (authSimPred S) (authSimBounds b) x (AuthHmInv S b) where
  hInit   := prfHmac1KeyKindProg_init_sim S b x
  hHandle := fun c s' t _hc hroom hInv => prfHmac1KeyKindProg_handle_sim S b c s' t hroom hInv
  hFinish := fun c s' bOut _hc hInv => prfHmac1KeyKindProg_finish_sim S b c s' bOut hInv

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimPrfInt
