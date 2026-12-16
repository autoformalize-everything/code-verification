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
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimPrfBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimArms
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimArmsFixed
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimPrfHm
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimPrfInt
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimPrfMk
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimRo
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoCacheRefine
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfSharedEval
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfCk
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeyPrfCk
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeyPrfMk
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeyPrfHmac

/-!
# Forgetful Simulation for `Auth` Key-Schedule and HMAC PRF Reductions

Proves `ForgetSim` between the kind-split shadow-indexed reductions and their reference atomic
counterparts for the three one-stage `Auth` PRF hops (`PrfChainKey`, `PrfMsgKeys`, and `PrfHmac`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimPrf

open OracleSpec OracleComp
open _root_.ReductionDsl
  (Ty Var Env Expr Comp Iface pqAtomicSig pqAtomicOps PB)
open Computational.Proofs.ReductionDsl.StepSim
  (ForgetSim bumpPred)
open Computational.Proofs.SignalPqxdh.AtomicLift
  (AtomicIface TagLift embedTy embedVal projVal embedCtx embedEnv mapComp
   compRename compRename_eval
   comp_queries_zero_of_zero mapComp_eval liftAuthHandle_eval
   aiAuthPrim aiPrfMk aiPrfHmac tlAuthPrim tlPrfMk tlPrfHmac)
open _root_.SignalPqxdh (Setup QueryBudget AuthQuery authSpec)
open _root_.SignalPqxdh.Costed (authCodec pqAuthPrimIface pqPrfMkIface pqPrfHmacIface)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface B U32)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf
  (Ext PT v letV bindV caseOptV caseSumV findMV anyMV consumeFirstMV
   eLet eLet2 eCaseOpt eCaseSum eFind eAny eMap
   eval_letC bytesBeq bytesBeq_eval bytes2Eq kyberCheckE
   AllLeaves liftPrimComp eval_liftPrimComp samplePrim queryPrim
   authStateTy preKeyBundleTy sendQTy recvQTy authRespTy authQueryTy
   asPrincipals asSpkBundles asOpkEntries asSessions asUsedSendSessions
   asUsedRecvOPK asUsedRecvNoOPK asUsedKyberTriples asSentOPKEvents
   asSentNoOPKEvents asRecvdOPKEvents asRecvdNoOPKEvents asRoCache asRootRoCache asAdvKeys
   authHybridStateTy authHybridStateFixedTy drKeyTy preKeyMsgTy RSF prfCkStTy
   findHonestC isAdvRegC isGameSpkC isGameOpkC
   koskBundleOkC koskSenderOkC resolveSigPkC hkdfRoC rootRoC
   checkBundleProvenanceExactC checkBundleSpkHonIdealC
   recvFinishTagTy recvFinishResTy preparedAuthRecvTy finishSendArgsTy
   recvFinishTagRunC prepareAuthHybridRecvC finishAuthHybridSendC
   finishAuthRecvCkC authCkSendB authCkRecvB authCkStep1KeyC
   prfCkInitDslK prfCkHandle1KeyDsl prfCkFinishDsl prfCkRedProg1Key
   initPrin1KeyFixedB corruptFixedB genSpkFixedB genOpkFixedB
   roFixedB roRootFixedB registerFixedB aNone)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthAead (spkHonIdealFromPeerC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK
  (AuthKindFuels roBothAvlTy authBaseAtomicTy authFixedAtomicTy authRespAtomicTy
   authBaseShadowStTy authFixedShadowStTy aNoneAtomicE
   forgetAuthBaseShadow forgetAuthFixedShadow
   emptyRoBothAvlE syncFixedShadowRespC
   initPrin1KeyFixedKB corruptFixedKB genSpkFixedKB genOpkFixedKB registerFixedKB)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase
  (authSimPred authSimBounds AuthCounterInv
   AuthBaseValOnlineBounded AuthBaseAtomOnlineBounded
   AuthFixedValOnlineBounded AuthFixedAtomOnlineBounded
   valRoCache valRootRoCache atomRoCache atomRootRoCache
   RoBothShadowRel CacheStepAtMostOne
   AuthFixedShadowAt AuthHmShadowAt
   ckShadowFixed mkShadowFixed hmShadowFixed authCkShadowStTy
   forgetCk forgetMk forgetHm
   prfCkOldAtomicProg prfMkOldAtomicProg prfHmacOldAtomicProg
   AuthCkInv AuthMkInv AuthHmInv dispatchAuthQ_eval_qenc dispatchAuthQEval)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArms
  (authCkSendKB authCkRecvKB authMkSendPreKB authMkRecvPreKB
   intSendPrepKC hmSendKC hmSchedPrepKC hmSchedKC hmRecvTailKC hmRecvKC
   prfCk1KeyKindProg prfMsgKeys1KeyKindProg prfHmac1KeyKindProg
   prfCkKindInitC prfCkKindHandleC prfCkKindFinishC
   liftAuthPrim1 ckBaseArmC ckRebuildE dropShadow1)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimPrfBase
  (projEnv embedEnv_projEnv mapComp_eval_of_zero mapComp_congr_of_zero
   mem_support_mapComp_of_zero
   AllLeaves_mem_support liftPrimComp_eval_congr
   mem_support_liftPrimComp atomRoCache_embedVal atomRootRoCache_embedVal
   take_eq_of_le take_min_eq_of_le
   findHonestC_prf_fuel_eq isAdvRegC_fuel_eq isGameSpkC_fuel_eq isGameOpkC_prf_fuel_eq
   koskBundleOkC_fuel_eq koskSenderOkC_fuel_eq resolveSigPkC_fuel_eq
   checkBundleProvenanceExactC_fuel_eq checkBundleSpkHonIdealC_fuel_eq
   spkHonIdealFromPeerC_fuel_eq kyberCheckE_fuel_eq kyberCheckE_snd_len_le
   hkdfRoC_fuel_eq hkdfRoC_step rootRoC_fuel_eq rootRoC_step
   letV_congr letV_congr_eq letV_allLeaves letV_allLeaves_eq
   bindV_congr bindV_congr_leaves bindV_allLeaves_const bindV_allLeaves
   caseSumV_congr caseSumV_congr_eq caseSumV_allLeaves caseSumV_allLeaves_eq
   caseOptV_congr caseOptV_allLeaves caseOptV_allLeaves_eq
   ite_congr_eval ite_allLeaves consumeFirstML_allLeaves_len
   AuthHybridValOnlineBounded RecvTagValBounded PreparedRecvValBounded
   finishAuthHybridSendC_fuel_eq finishAuthHybridSendC_leaves
   recvFinishTagRunC_fuel_eq recvFinishTagRunC_leaves
   prepareAuthHybridRecvC_fuel_eq prepareAuthHybridRecvC_leaves)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimPrfHm
  (letV_congr₂ bindV_congr₂ caseOptV_congr₂ ite_congr₂ ret_congr₂
   hkdfRoC_eval_congr rootRoC_eval_congr prepareAuthHybridRecvC_eval_congr
   recvFinishTagRunC_eval_congr finishAuthHybridSendC_eval_congr)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimArmsFixed
  (initPrinFixedShadowB_sim corruptFixedShadowB_sim genSpkFixedShadowB_sim
   genOpkFixedShadowB_sim registerFixedShadowB_sim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimRo
  (emptyRoBothAvlE_roBothShadowRel syncFixedShadowRespC_bind_sim
   roFixedShadowArmC_sim_prim roRootFixedShadowArmC_sim_prim)

private theorem env_get_succ {sig} {t u : Ty sig} {Γ : List (Ty sig)}
    (x : u.denote) (ρ : Env Γ) (v : Var Γ t) : (Env.cons x ρ).get (.succ v) = ρ.get v := rfl
private theorem env_get_zero {sig} {t : Ty sig} {Γ : List (Ty sig)}
    (x : t.denote) (ρ : Env Γ) : (Env.cons x ρ).get .zero = x := rfl

private theorem AuthFixedValOnlineBounded.toHybrid {n : ℕ} {fhst : authHybridStateFixedTy.denote}
    (hb : AuthFixedValOnlineBounded n fhst) : AuthHybridValOnlineBounded n fhst.1 :=
  ⟨hb.base_le, hb.initKemRecs_le, hb.recvKemRecs_le, hb.idealSessions_le⟩

private theorem AllLeaves_of_mem_support {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}
    {P : α → Prop} {m : OracleComp spec α} (h : ∀ y ∈ support m, P y) : AllLeaves P m := by
  induction m using OracleComp.inductionOn with
  | pure a => exact h a (by simp)
  | query_bind q k ih =>
    exact fun u => ih u fun y hy => h y (by rw [mem_support_bind_iff]; exact ⟨u, by simp; trivial, hy⟩)

private theorem hkdfRoC_allLeaves {K : ℕ} {Γ Δ : List PT}
    (st : Var Γ authStateTy) [h : Ext Γ Δ] (sec : Expr pqxdhOps Δ (B 192)) (env : Env Δ)
    (hRo : (valRoCache (env.get (h.wk st) :)).length ≤ K) :
    AllLeaves (fun p => CacheStepAtMostOne (valRoCache (env.get (h.wk st) :)) p.2)
      ((hkdfRoC K st sec).eval env) :=
  AllLeaves_of_mem_support (hkdfRoC_step st sec env hRo)

private theorem rootRoC_allLeaves {K : ℕ} {Γ Δ : List PT}
    (st : Var Γ authStateTy) [h : Ext Γ Δ] (rk dh : Expr pqxdhOps Δ (B 32)) (env : Env Δ)
    (hRoot : (valRootRoCache (env.get (h.wk st) :)).length ≤ K) :
    AllLeaves (fun p => CacheStepAtMostOne (valRootRoCache (env.get (h.wk st) :)) p.2)
      ((rootRoC K st rk dh).eval env) :=
  AllLeaves_of_mem_support (rootRoC_step st rk dh env hRoot)

private theorem finishAuthRecvCkC_fuel_eq (S : Setup) {K₁ K₂ n : ℕ}
    {ro0 : List (List UInt8 × drKeyTy.denote)}
    {root0 : List ((List UInt8 × List UInt8) × (List UInt8 × List UInt8))}
    {Γ₁ Γ₂ Δ : List PT} (msg : Var Γ₁ preKeyMsgTy) (prep : Var Γ₂ preparedAuthRecvTy)
    [Ext Γ₁ Δ] [h₂_ext : Ext Γ₂ Δ] (drKey : Expr pqxdhOps Δ drKeyTy)
    (rk1 : Expr pqxdhOps Δ (B 32)) (spqrSalt? : Expr pqxdhOps Δ (.opt (B 32)))
    (rc' : Expr pqxdhOps Δ .nat) (p : Expr pqxdhOps Δ (.prod (B 32) (B 32)))
    (env : Env Δ) (hPrep : PreparedRecvValBounded n ro0 root0 (env.get (h₂_ext.wk prep)))
    (h₁ : n ≤ K₁) (h₂ : n ≤ K₂) :
    (finishAuthRecvCkC S K₁ msg prep drKey rk1 spqrSalt? rc' p).eval env =
      (finishAuthRecvCkC S K₂ msg prep drKey rk1 spqrSalt? rc' p).eval env := by
  unfold finishAuthRecvCkC
  iterate 8 refine letV_congr rfl fun _ => ?_
  refine letV_congr_eq rfl fun fTag hfTag => ?_
  have hbTag : RecvTagValBounded n ro0 root0 fTag := by
    have : fTag = (env.get (h₂_ext.wk prep)).2.2.2.2.2.2.2.2.2 := by
      simpa [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.parFinishTag, v, Expr.eval,
        Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hfTag
    exact this ▸ hPrep.tag_bounded
  refine bindV_congr rfl fun _ => letV_congr rfl fun _ => bindV_congr rfl fun _ => letV_congr rfl fun _ =>
    bindV_congr (recvFinishTagRunC_fuel_eq (ro0 := ro0) (root0 := root0) S _ rfl
      (by simpa [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hbTag) h₁ h₂) fun _ => rfl

private theorem finishAuthRecvCkC_leaves (S : Setup) (K : ℕ) {n : ℕ}
    {ro0 : List (List UInt8 × drKeyTy.denote)}
    {root0 : List ((List UInt8 × List UInt8) × (List UInt8 × List UInt8))}
    {Γ₁ Γ₂ Δ : List PT} (msg : Var Γ₁ preKeyMsgTy) (prep : Var Γ₂ preparedAuthRecvTy)
    [Ext Γ₁ Δ] [h₂_ext : Ext Γ₂ Δ] (drKey : Expr pqxdhOps Δ drKeyTy)
    (rk1 : Expr pqxdhOps Δ (B 32)) (spqrSalt? : Expr pqxdhOps Δ (.opt (B 32)))
    (rc' : Expr pqxdhOps Δ .nat) (p : Expr pqxdhOps Δ (.prod (B 32) (B 32)))
    (env : Env Δ) (hPrep : PreparedRecvValBounded n ro0 root0 (env.get (h₂_ext.wk prep))) :
    AllLeaves (fun res =>
      AuthFixedValOnlineBounded (n + 1) res.2 ∧
      CacheStepAtMostOne ro0 (valRoCache res.2.1.1) ∧
      CacheStepAtMostOne root0 (valRootRoCache res.2.1.1))
      ((finishAuthRecvCkC S K msg prep drKey rk1 spqrSalt? rc' p).eval env) := by
  unfold finishAuthRecvCkC
  iterate 7 refine letV_allLeaves fun _ => ?_
  refine letV_allLeaves_eq fun st hstEq => letV_allLeaves_eq fun fTag hfTag => ?_
  have hstVal : st = (env.get (h₂_ext.wk prep)).2.2.2.2.2.2.2.2.1.1 := by
    simpa [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsBase,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.parHstDec, v, Expr.eval,
      Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hstEq
  have hbTag : RecvTagValBounded n ro0 root0 fTag := by
    have : fTag = (env.get (h₂_ext.wk prep)).2.2.2.2.2.2.2.2.2 := by
      simpa [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.parFinishTag, v, Expr.eval,
        Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hfTag
    exact this ▸ hPrep.tag_bounded
  refine bindV_allLeaves_const fun _ => letV_allLeaves fun _ => bindV_allLeaves_const fun pt? =>
    letV_allLeaves_eq fun res? hResEq =>
    bindV_allLeaves (recvFinishTagRunC_leaves (n := n) (ro0 := ro0) (root0 := root0) S K _ _ _
      (by simpa [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hbTag) ?_)
      fun out ⟨hhOut, hRoOut, hRootOut⟩ =>
        AllLeaves.pure ⟨⟨hhOut.base_le, hhOut.initKemRecs_le, hhOut.recvKemRecs_le,
          hhOut.idealSessions_le, by simp [Expr.eval]⟩, hRoOut, hRootOut⟩
  intro r hr
  have hResVal : res? = some r := by
    simpa [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hr
  rw [hResVal] at hResEq
  cases pt? with
  | none => simp [eCaseOpt, v, Expr.eval, Ext.step_wk, Ext.refl_wk] at hResEq
  | some pt =>
    simp only [eCaseOpt, v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero,
      Option.some.injEq] at hResEq
    subst hResEq
    exact ⟨by simpa [asRoCache, valRoCache, v, Expr.eval, Ext.step_wk, Ext.refl_wk,
        env_get_succ, env_get_zero, hstVal] using (hPrep.ro_eq ▸ CacheStepAtMostOne.refl (valRoCache _)),
      by simpa [asRootRoCache, valRootRoCache, v, Expr.eval, Ext.step_wk, Ext.refl_wk,
        env_get_succ, env_get_zero, hstVal] using (hPrep.root_eq ▸ CacheStepAtMostOne.refl (valRootRoCache _))⟩

private abbrev CkLeafOk (n : ℕ) (ro0 : List (List UInt8 × drKeyTy.denote))
    (root0 : List ((List UInt8 × List UInt8) × (List UInt8 × List UInt8)))
    (res : RSF.denote) : Prop :=
  AuthFixedValOnlineBounded (n + 1) res.2 ∧
  CacheStepAtMostOne ro0 (valRoCache res.2.1.1) ∧
  CacheStepAtMostOne root0 (valRootRoCache res.2.1.1)

set_option maxHeartbeats 600000 in
private theorem authCkSendB_leaves (S : Setup) (K : ℕ) (opk : Bool) {n : ℕ}
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (idx : Var Γ₁ .nat) (chalP : Var Γ₂ (.prod (B 32) (B 32)))
    (fhst : Var Γ₃ authHybridStateFixedTy) (x : Var Γ₄ sendQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [h₃_ext : Ext Γ₃ Δ] [Ext Γ₄ Δ] (env : Env Δ)
    (hb : AuthFixedValOnlineBounded n (env.get (h₃_ext.wk fhst)))
    (hRoK : (valRoCache (env.get (h₃_ext.wk fhst)).1.1).length ≤ K)
    (hRootK : (valRootRoCache (env.get (h₃_ext.wk fhst)).1.1).length ≤ K) :
    AllLeaves (CkLeafOk n (valRoCache (env.get (h₃_ext.wk fhst)).1.1)
      (valRootRoCache (env.get (h₃_ext.wk fhst)).1.1))
      ((authCkSendB S K opk idx chalP fhst x).eval env) := by
  unfold authCkSendB
  refine letV_allLeaves_eq fun noneDone hNoneEq => ?_
  have hNone : CkLeafOk n (valRoCache (env.get (h₃_ext.wk fhst)).1.1)
      (valRootRoCache (env.get (h₃_ext.wk fhst)).1.1) noneDone := by
    have hnd : noneDone.2 = env.get (h₃_ext.wk fhst) := by
      simpa [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using congrArg Prod.snd hNoneEq
    dsimp only [CkLeafOk]; rw [hnd]
    exact ⟨hb.mono (Nat.le_succ n), CacheStepAtMostOne.refl _, CacheStepAtMostOne.refl _⟩
  refine ite_allLeaves (AllLeaves.pure hNone) (letV_allLeaves_eq fun hst hhstEq =>
    letV_allLeaves fun _ => letV_allLeaves_eq fun st hstEq => ?_)
  have hhstVal : hst = (env.get (h₃_ext.wk fhst)).1 := by
    simpa [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsfHybrid, v, Expr.eval,
      Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hhstEq
  have hstVal : st = (env.get (h₃_ext.wk fhst)).1.1 :=
    (by simpa [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsBase, v, Expr.eval,
      Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hstEq : st = hst.1).trans (congrArg Prod.fst hhstVal)
  refine ite_allLeaves (AllLeaves.pure hNone) ?_
  iterate 4 refine letV_allLeaves fun _ => ?_
  refine ite_allLeaves (AllLeaves.pure hNone) (ite_allLeaves (AllLeaves.pure hNone)
    (caseOptV_allLeaves (AllLeaves.pure hNone) fun _ => letV_allLeaves fun _ =>
    bindV_allLeaves_const fun _ => letV_allLeaves fun _ => ite_allLeaves (AllLeaves.pure hNone)
    (letV_allLeaves fun _ => bindV_allLeaves_const fun _ => ite_allLeaves (AllLeaves.pure hNone) ?_)))
  iterate 7 refine bindV_allLeaves_const fun _ => ?_
  refine ite_allLeaves (AllLeaves.pure hNone) (bindV_allLeaves_const fun _ =>
    caseOptV_allLeaves (AllLeaves.pure hNone) fun _ => ?_)
  iterate 2 refine letV_allLeaves fun _ => ?_
  iterate 3 refine bindV_allLeaves_const fun _ => ?_
  iterate 3 refine letV_allLeaves fun _ => ?_
  refine ite_allLeaves ?_ ?_
  · iterate 3 refine bindV_allLeaves_const fun _ => ?_
    refine caseOptV_allLeaves (AllLeaves.pure hNone) fun _ => ?_
    iterate 3 refine letV_allLeaves fun _ => ?_
    refine bindV_allLeaves_const fun _ => ?_
    iterate 2 refine letV_allLeaves fun _ => ?_
    refine bindV_allLeaves_const fun _ => letV_allLeaves fun _ => bindV_allLeaves_const fun _ => ?_
    apply bindV_allLeaves
    · apply finishAuthHybridSendC_leaves (n := n)
      · simpa [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hhstVal] using
          AuthFixedValOnlineBounded.toHybrid hb
      · simpa [asRoCache, valRoCache, v, Expr.eval, Ext.step_wk, Ext.refl_wk,
          env_get_succ, env_get_zero, hhstVal, hstVal] using CacheStepAtMostOne.refl _
      · simpa [asRootRoCache, valRootRoCache, v, Expr.eval, Ext.step_wk, Ext.refl_wk,
          env_get_succ, env_get_zero, hhstVal, hstVal] using CacheStepAtMostOne.refl _
    · rintro out ⟨hhOut, hRoOut, hRootOut⟩
      have hRoOut' : CacheStepAtMostOne (valRoCache (env.get (h₃_ext.wk fhst)).1.1) (valRoCache out.2.1) := by
        simpa [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hhstVal] using hRoOut
      have hRootOut' : CacheStepAtMostOne (valRootRoCache (env.get (h₃_ext.wk fhst)).1.1) (valRootRoCache out.2.1) := by
        simpa [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hhstVal] using hRootOut
      exact AllLeaves.pure ⟨⟨hhOut.base_le, hhOut.initKemRecs_le,
        hhOut.recvKemRecs_le, hhOut.idealSessions_le, by simp [Expr.eval]⟩, hRoOut', hRootOut'⟩
  · iterate 4 refine bindV_allLeaves_const fun _ => ?_
    refine letV_allLeaves fun _ => bindV_allLeaves (hkdfRoC_allLeaves _ _ _
      (by simpa [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hstVal] using hRoK)) fun drOut hRoStep =>
      letV_allLeaves fun _ => letV_allLeaves_eq fun roC' hRoCEq => bindV_allLeaves_const fun _ =>
      bindV_allLeaves (rootRoC_allLeaves _ _ _ _
        (by simpa [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hstVal] using hRootK)) fun rkOut hRootStep =>
      letV_allLeaves fun _ => letV_allLeaves fun _ => letV_allLeaves_eq fun rootC' hRootCEq => ?_
    have hRoCVal : roC' = drOut.2 := by
      simpa [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hRoCEq
    have hRootCVal : rootC' = rkOut.2 := by
      simpa [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hRootCEq
    iterate 3 refine bindV_allLeaves_const fun _ => ?_
    refine caseOptV_allLeaves (AllLeaves.pure hNone) fun _ => ?_
    iterate 2 refine letV_allLeaves fun _ => ?_
    refine bindV_allLeaves_const fun _ => letV_allLeaves fun _ => bindV_allLeaves_const fun _ => ?_
    apply bindV_allLeaves
    · apply finishAuthHybridSendC_leaves (n := n)
      · simpa [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hhstVal] using
          AuthFixedValOnlineBounded.toHybrid hb
      · have h1 : CacheStepAtMostOne (valRoCache (env.get (h₃_ext.wk fhst)).1.1) drOut.2 := by
          simpa [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hstVal] using hRoStep
        simpa [valRoCache, v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hhstVal, hRoCVal] using h1
      · have h1 : CacheStepAtMostOne (valRootRoCache (env.get (h₃_ext.wk fhst)).1.1) rkOut.2 := by
          simpa [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hstVal] using hRootStep
        simpa [valRootRoCache, v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hhstVal, hRootCVal] using h1
    · rintro out ⟨hhOut, hRoOut, hRootOut⟩
      have hRoOut' : CacheStepAtMostOne (valRoCache (env.get (h₃_ext.wk fhst)).1.1) (valRoCache out.2.1) := by
        simpa [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hhstVal] using hRoOut
      have hRootOut' : CacheStepAtMostOne (valRootRoCache (env.get (h₃_ext.wk fhst)).1.1) (valRootRoCache out.2.1) := by
        simpa [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hhstVal] using hRootOut
      exact AllLeaves.pure ⟨⟨hhOut.base_le, hhOut.initKemRecs_le,
        hhOut.recvKemRecs_le, hhOut.idealSessions_le, by simp [Expr.eval]⟩, hRoOut', hRootOut'⟩

set_option maxHeartbeats 600000 in
private theorem authCkRecvB_leaves (S : Setup) (K : ℕ) (opk : Bool) {n : ℕ}
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (idx : Var Γ₁ .nat) (chalP : Var Γ₂ (.prod (B 32) (B 32)))
    (fhst : Var Γ₃ authHybridStateFixedTy) (x : Var Γ₄ recvQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [h₃_ext : Ext Γ₃ Δ] [Ext Γ₄ Δ] (env : Env Δ)
    (hb : AuthFixedValOnlineBounded n (env.get (h₃_ext.wk fhst)))
    (hRoK : (valRoCache (env.get (h₃_ext.wk fhst)).1.1).length ≤ K)
    (hRootK : (valRootRoCache (env.get (h₃_ext.wk fhst)).1.1).length ≤ K) :
    AllLeaves (CkLeafOk n (valRoCache (env.get (h₃_ext.wk fhst)).1.1)
      (valRootRoCache (env.get (h₃_ext.wk fhst)).1.1))
      ((authCkRecvB S K opk idx chalP fhst x).eval env) := by
  let ro0 := valRoCache (env.get (h₃_ext.wk fhst)).1.1
  let root0 := valRootRoCache (env.get (h₃_ext.wk fhst)).1.1
  unfold authCkRecvB
  refine letV_allLeaves_eq fun hst hhstEq => ?_
  have hhstVal : hst = (env.get (h₃_ext.wk fhst)).1 := by
    simpa [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsfHybrid, v, Expr.eval,
      Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hhstEq
  iterate 4 refine letV_allLeaves fun _ => ?_
  refine bindV_allLeaves (prepareAuthHybridRecvC_leaves (n := n) S K opk _ _ _
    (by simpa [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hhstVal] using
      AuthFixedValOnlineBounded.toHybrid hb))
    fun prep? hPrepOpt => caseOptV_allLeaves_eq ?_ fun prep hSome => ?_
  · have hb1 := hb.mono (Nat.le_succ n)
    exact AllLeaves.pure ⟨⟨hb1.base_le, hb1.initKemRecs_le, hb1.recvKemRecs_le,
      hb1.idealSessions_le, hb1.mkSaltCache_le⟩, CacheStepAtMostOne.refl _, CacheStepAtMostOne.refl _⟩
  · have hPrep : PreparedRecvValBounded n ro0 root0 prep := by
      have hp : prep? = some prep := by
        simpa [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hSome
      rw [hp] at hPrepOpt; simpa [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hhstVal] using hPrepOpt prep rfl
    refine letV_allLeaves_eq fun st hstEq => letV_allLeaves_eq fun fTag hfTagEq => letV_allLeaves fun _ => ?_
    have hstVal : st = prep.2.2.2.2.2.2.2.2.1.1 := by
      simpa [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsBase,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.parHstDec, v, Expr.eval,
        Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hstEq
    have hbTag : RecvTagValBounded n ro0 root0 fTag := by
      have : fTag = prep.2.2.2.2.2.2.2.2.2 := by
        simpa [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.parFinishTag, v, Expr.eval,
          Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hfTagEq
      exact this ▸ hPrep.tag_bounded
    refine ite_allLeaves ?_ ?_
    · refine caseOptV_allLeaves ?_ (fun _ => ?_)
      · iterate 3 refine bindV_allLeaves_const fun _ => ?_
        refine caseOptV_allLeaves ?_ (fun _ => ?_)
        · refine bindV_allLeaves (recvFinishTagRunC_leaves (n := n) (ro0 := ro0) (root0 := root0)
            S K _ _ _ (by simpa [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hbTag)
            (fun _ hr => by simp [Expr.eval] at hr)) fun out ⟨hhOut, hRoOut, hRootOut⟩ => ?_
          exact AllLeaves.pure ⟨⟨hhOut.base_le, hhOut.initKemRecs_le, hhOut.recvKemRecs_le,
            hhOut.idealSessions_le, by simp [Expr.eval]⟩, hRoOut, hRootOut⟩
        · refine letV_allLeaves fun _ => bindV_allLeaves_const fun _ => ?_
          refine bindV_allLeaves (finishAuthRecvCkC_leaves (n := n) (ro0 := ro0) (root0 := root0)
            S K _ _ _ _ _ _ _ _
            (by simpa [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hPrep))
            fun res ⟨hbRes, hRoRes, hRootRes⟩ => ?_
          exact AllLeaves.pure ⟨⟨hbRes.base_le, hbRes.initKemRecs_le, hbRes.recvKemRecs_le,
            hbRes.idealSessions_le, hbRes.mkSaltCache_le⟩, hRoRes, hRootRes⟩
      · refine ite_allLeaves ?_ ?_
        · refine bindV_allLeaves_const fun _ => caseOptV_allLeaves ?_ (fun _ => ?_)
          · refine bindV_allLeaves (recvFinishTagRunC_leaves (n := n) (ro0 := ro0) (root0 := root0)
              S K _ _ _ (by simpa [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hbTag)
              (fun _ hr => by simp [Expr.eval] at hr)) fun out ⟨hhOut, hRoOut, hRootOut⟩ => ?_
            exact AllLeaves.pure ⟨⟨hhOut.base_le, hhOut.initKemRecs_le, hhOut.recvKemRecs_le,
              hhOut.idealSessions_le, by simp [Expr.eval]⟩, hRoOut, hRootOut⟩
          · refine bindV_allLeaves (finishAuthRecvCkC_leaves (n := n) (ro0 := ro0) (root0 := root0)
              S K _ _ _ _ _ _ _ _
              (by simpa [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hPrep))
              fun res ⟨hbRes, hRoRes, hRootRes⟩ => ?_
            exact AllLeaves.pure ⟨⟨hbRes.base_le, hbRes.initKemRecs_le, hbRes.recvKemRecs_le,
              hbRes.idealSessions_le, hbRes.mkSaltCache_le⟩, hRoRes, hRootRes⟩
        · iterate 2 refine bindV_allLeaves_const fun _ => ?_
          refine caseOptV_allLeaves ?_ (fun _ => ?_)
          · refine bindV_allLeaves (recvFinishTagRunC_leaves (n := n) (ro0 := ro0) (root0 := root0)
              S K _ _ _ (by simpa [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hbTag)
              (fun _ hr => by simp [Expr.eval] at hr)) fun out ⟨hhOut, hRoOut, hRootOut⟩ => ?_
            exact AllLeaves.pure ⟨⟨hhOut.base_le, hhOut.initKemRecs_le, hhOut.recvKemRecs_le,
              hhOut.idealSessions_le, by simp [Expr.eval]⟩, hRoOut, hRootOut⟩
          · refine letV_allLeaves fun _ => bindV_allLeaves_const fun _ => ?_
            refine bindV_allLeaves (finishAuthRecvCkC_leaves (n := n) (ro0 := ro0) (root0 := root0)
              S K _ _ _ _ _ _ _ _
              (by simpa [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hPrep))
              fun res ⟨hbRes, hRoRes, hRootRes⟩ => ?_
            exact AllLeaves.pure ⟨⟨hbRes.base_le, hbRes.initKemRecs_le, hbRes.recvKemRecs_le,
              hbRes.idealSessions_le, hbRes.mkSaltCache_le⟩, hRoRes, hRootRes⟩
    · refine bindV_allLeaves (hkdfRoC_allLeaves _ _ _
        (by simpa [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hstVal, hPrep.ro_eq] using hRoK))
        fun drOut hRoStep => letV_allLeaves fun _ => letV_allLeaves_eq fun roC' hRoCEq =>
        bindV_allLeaves (rootRoC_allLeaves _ _ _ _
          (by simpa [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hstVal, hPrep.root_eq] using hRootK))
        fun rkOut hRootStep => letV_allLeaves fun _ => letV_allLeaves fun _ => letV_allLeaves_eq fun rootC' hRootCEq => ?_
      have hRoCVal : roC' = drOut.2 := by
        simpa [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hRoCEq
      have hRootCVal : rootC' = rkOut.2 := by
        simpa [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hRootCEq
      iterate 3 refine bindV_allLeaves_const fun _ => ?_
      refine caseOptV_allLeaves ?_ fun _ => ?_
      · exact bindV_allLeaves (recvFinishTagRunC_leaves (n := n) (ro0 := ro0) (root0 := root0)
            S K _ _ _ (by simpa [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hbTag)
            (fun _ hr => by simp [Expr.eval] at hr))
          fun out ⟨hhOut, hRoOut, hRootOut⟩ => AllLeaves.pure ⟨⟨hhOut.base_le, hhOut.initKemRecs_le,
            hhOut.recvKemRecs_le, hhOut.idealSessions_le, by simp [Expr.eval]⟩, hRoOut, hRootOut⟩
      · refine bindV_allLeaves_const fun _ => letV_allLeaves fun _ => bindV_allLeaves_const fun pt? =>
          letV_allLeaves_eq fun res? hResEq =>
          bindV_allLeaves (recvFinishTagRunC_leaves (n := n) (ro0 := ro0) (root0 := root0)
            S K _ _ _ (by simpa [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hbTag) ?_)
            fun out ⟨hhOut, hRoOut, hRootOut⟩ => AllLeaves.pure ⟨⟨hhOut.base_le, hhOut.initKemRecs_le,
              hhOut.recvKemRecs_le, hhOut.idealSessions_le, by simp [Expr.eval]⟩, hRoOut, hRootOut⟩
        intro r hr
        have hResVal : res? = some r := by
          simpa [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hr
        rw [hResVal] at hResEq
        cases pt? with
        | none => simp [eCaseOpt, v, Expr.eval, Ext.step_wk, Ext.refl_wk] at hResEq
        | some pt =>
          simp only [eCaseOpt, v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero,
            Option.some.injEq] at hResEq
          subst hResEq
          exact ⟨by rw [← hPrep.ro_eq]; simpa [valRoCache, v, Expr.eval, Ext.step_wk, Ext.refl_wk,
              env_get_succ, env_get_zero, hstVal, hRoCVal] using hRoStep,
            by rw [← hPrep.root_eq]; simpa [valRootRoCache, v, Expr.eval, Ext.step_wk, Ext.refl_wk,
              env_get_succ, env_get_zero, hstVal, hRootCVal] using hRootStep⟩

set_option maxHeartbeats 600000 in
private theorem authCkSendKB_fuel_eq (S : Setup) {K_on K_ro K n : ℕ} (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (idx : Var Γ₁ .nat) (chalP : Var Γ₂ (.prod (B 32) (B 32)))
    (fhst : Var Γ₃ authHybridStateFixedTy) (x : Var Γ₄ sendQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [h₃_ext : Ext Γ₃ Δ] [Ext Γ₄ Δ] (env : Env Δ)
    (hb : AuthFixedValOnlineBounded n (env.get (h₃_ext.wk fhst)))
    (hOn : n ≤ K_on) (hOld : n ≤ K)
    (hRoK : (valRoCache (env.get (h₃_ext.wk fhst)).1.1).length ≤ K_ro)
    (hRoOld : (valRoCache (env.get (h₃_ext.wk fhst)).1.1).length ≤ K)
    (hRootK : (valRootRoCache (env.get (h₃_ext.wk fhst)).1.1).length ≤ K_ro)
    (hRootOld : (valRootRoCache (env.get (h₃_ext.wk fhst)).1.1).length ≤ K) :
    (authCkSendKB S K_on K_ro opk idx chalP fhst x).eval env =
      (authCkSendB S K opk idx chalP fhst x).eval env := by
  unfold authCkSendKB
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsBase.authCkSendKB authCkSendB
  refine letV_congr rfl fun _ => ite_congr_eval rfl rfl (letV_congr_eq rfl fun hst hhstEq =>
    letV_congr rfl fun _ => letV_congr_eq rfl fun st hstEq => ?_)
  have hhstVal : hst = (env.get (h₃_ext.wk fhst)).1 := by
    simpa [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsfHybrid, v, Expr.eval,
      Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hhstEq
  have hstVal : st = (env.get (h₃_ext.wk fhst)).1.1 :=
    (by simpa [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsBase, v, Expr.eval,
      Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hstEq : st = hst.1).trans (congrArg Prod.fst hhstVal)
  have hbBase : AuthBaseValOnlineBounded n st := hstVal ▸ hb.base_le
  refine ite_congr_eval rfl rfl (letV_congr rfl fun _ => letV_congr rfl fun _ =>
    letV_congr rfl fun _ => letV_congr rfl fun _ => ite_congr_eval rfl rfl (ite_congr_eval ?_ rfl ?_))
  · dsimp only [eAny, Expr.eval]
    rw [take_eq_of_le (K₁ := K_on) (K₂ := K)
      (by simpa [asUsedSendSessions, v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using Nat.le_trans hbBase.usedSendSessions_le hOn)
      (by simpa [asUsedSendSessions, v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using Nat.le_trans hbBase.usedSendSessions_le hOld)]
  refine caseOptV_congr ?_ rfl fun _ => letV_congr rfl fun _ =>
    bindV_congr (findHonestC_prf_fuel_eq (n := n) S _ _ _ (by simpa [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hbBase) hOn hOld) fun pp =>
    letV_congr rfl fun _ => ite_congr_eval rfl rfl (letV_congr rfl fun _ =>
    bindV_congr (koskBundleOkC_fuel_eq (n := n) _ _ _ _ (by simpa [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hbBase) hOn hOld) fun _ =>
    ite_congr_eval rfl rfl ?_)
  · dsimp only [eFind, Expr.eval]
    rw [take_eq_of_le (K₁ := K_on) (K₂ := K)
      (by simpa [asPrincipals, v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using Nat.le_trans hbBase.principals_le hOn)
      (by simpa [asPrincipals, v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using Nat.le_trans hbBase.principals_le hOld)]
  iterate 4 refine bindV_congr rfl fun _ => ?_
  refine bindV_congr (resolveSigPkC_fuel_eq (n := n) _ _ _ _ (by simpa [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hbBase) hOn hOld) fun _ =>
    bindV_congr rfl fun _ => bindV_congr rfl fun _ => ite_congr_eval rfl rfl (bindV_congr rfl fun _ =>
    caseOptV_congr rfl rfl fun _ => letV_congr rfl fun _ => letV_congr rfl fun _ =>
    bindV_congr rfl fun _ => bindV_congr rfl fun _ =>
    bindV_congr (checkBundleSpkHonIdealC_fuel_eq (n := n) _ _ _ _ (by simpa [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hbBase) hOn hOld) fun _ =>
    letV_congr ?_ fun _ => letV_congr rfl fun _ => letV_congr rfl fun _ => ite_congr_eval rfl ?_ ?_)
  · cases pp with
    | none => simp [eCaseOpt, v, Expr.eval, Ext.step_wk, Ext.refl_wk]
    | some _ =>
      simp only [eCaseOpt, v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero]
      simp [eAny, asSpkBundles, Expr.eval, take_eq_of_le (Nat.le_trans hbBase.spkBundles_le hOn) (Nat.le_trans hbBase.spkBundles_le hOld)]
  · iterate 3 refine bindV_congr rfl fun _ => ?_
    refine caseOptV_congr rfl rfl fun _ => ?_
    iterate 3 refine letV_congr rfl fun _ => ?_
    refine bindV_congr rfl fun _ => ?_
    iterate 2 refine letV_congr rfl fun _ => ?_
    refine bindV_congr rfl fun _ => letV_congr rfl fun _ => bindV_congr rfl fun _ => ?_
    exact bindV_congr (finishAuthHybridSendC_fuel_eq (n := n) S _ rfl
      (by simpa [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hhstVal] using
        AuthFixedValOnlineBounded.toHybrid hb) hOn hOld) fun _ => rfl
  · iterate 4 refine bindV_congr rfl fun _ => ?_
    refine letV_congr rfl fun _ =>
      bindV_congr (hkdfRoC_fuel_eq (nRo := (valRoCache (env.get (h₃_ext.wk fhst)).1.1).length) _ _ _
        (by simp only [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hstVal, le_rfl]) hRoK hRoOld) fun _ =>
      letV_congr rfl fun _ => letV_congr rfl fun _ => bindV_congr rfl fun _ =>
      bindV_congr (rootRoC_fuel_eq (nRoot := (valRootRoCache (env.get (h₃_ext.wk fhst)).1.1).length) _ _ _ _
        (by simp only [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hstVal, le_rfl]) hRootK hRootOld) fun _ => ?_
    iterate 3 refine letV_congr rfl fun _ => ?_
    iterate 3 refine bindV_congr rfl fun _ => ?_
    refine caseOptV_congr rfl rfl fun _ => ?_
    iterate 2 refine letV_congr rfl fun _ => ?_
    refine bindV_congr rfl fun _ => letV_congr rfl fun _ => bindV_congr rfl fun _ => ?_
    exact bindV_congr (finishAuthHybridSendC_fuel_eq (n := n) S _ rfl
      (by simpa [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hhstVal] using
        AuthFixedValOnlineBounded.toHybrid hb) hOn hOld) fun _ => rfl

private theorem caseOptV_congr_eq {ι : Type} {T : OracleSpec ι}
    {I : Iface pqSig T} {Γ : List PT} {τ₁ τ₂ : PT}
    {o₁ o₂ : Expr pqxdhOps Γ (.opt τ₁)} {kn₁ kn₂ : Comp pqxdhOps I Γ τ₂}
    {ks₁ ks₂ : Var (τ₁ :: Γ) τ₁ → Comp pqxdhOps I (τ₁ :: Γ) τ₂} {env : Env Γ}
    (ho : o₁.eval env = o₂.eval env) (hkn : kn₁.eval env = kn₂.eval env)
    (hks : ∀ x : τ₁.denote, o₁.eval env = some x →
      (ks₁ .zero).eval (.cons x env) = (ks₂ .zero).eval (.cons x env)) :
    (caseOptV o₁ kn₁ ks₁).eval env = (caseOptV o₂ kn₂ ks₂).eval env := by
  simp only [caseOptV, Comp.eval, ← ho]; cases h : o₁.eval env with
  | none => exact hkn
  | some x => exact hks x h

set_option maxHeartbeats 600000 in
private theorem authCkRecvKB_fuel_eq (S : Setup) {K_on K_ro K n : ℕ} (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (idx : Var Γ₁ .nat) (chalP : Var Γ₂ (.prod (B 32) (B 32)))
    (fhst : Var Γ₃ authHybridStateFixedTy) (x : Var Γ₄ recvQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [h₃_ext : Ext Γ₃ Δ] [Ext Γ₄ Δ] (env : Env Δ)
    (hb : AuthFixedValOnlineBounded n (env.get (h₃_ext.wk fhst)))
    (hOn : n ≤ K_on) (hOld : n ≤ K)
    (hRoK : (valRoCache (env.get (h₃_ext.wk fhst)).1.1).length ≤ K_ro)
    (hRoOld : (valRoCache (env.get (h₃_ext.wk fhst)).1.1).length ≤ K)
    (hRootK : (valRootRoCache (env.get (h₃_ext.wk fhst)).1.1).length ≤ K_ro)
    (hRootOld : (valRootRoCache (env.get (h₃_ext.wk fhst)).1.1).length ≤ K) :
    (authCkRecvKB S K_on K_ro opk idx chalP fhst x).eval env =
      (authCkRecvB S K opk idx chalP fhst x).eval env := by
  let ro0 := valRoCache (env.get (h₃_ext.wk fhst)).1.1
  let root0 := valRootRoCache (env.get (h₃_ext.wk fhst)).1.1
  unfold authCkRecvKB
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsBase.authCkRecvKB authCkRecvB
  refine letV_congr_eq rfl fun hst hhstEq => ?_
  have hhstVal : hst = (env.get (h₃_ext.wk fhst)).1 := by
    simpa [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsfHybrid, v, Expr.eval,
      Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hhstEq
  iterate 4 refine letV_congr rfl fun _ => ?_
  have hhstB : AuthHybridValOnlineBounded n hst := hhstVal ▸ AuthFixedValOnlineBounded.toHybrid hb
  refine bindV_congr_leaves
    (prepareAuthHybridRecvC_fuel_eq (n := n) _ _ _ _ _ (by simpa [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hhstB) hOn hOld)
    (prepareAuthHybridRecvC_leaves (n := n) _ _ _ _ _ _ (by simpa [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hhstB))
    fun prep? hPrepOpt => caseOptV_congr_eq rfl rfl fun prep hSome => ?_
  have hPrep : PreparedRecvValBounded n ro0 root0 prep := by
    have hp : prep? = some prep := by simpa [v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hSome
    rw [hp] at hPrepOpt; simpa [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hhstVal] using hPrepOpt prep rfl
  refine letV_congr_eq rfl fun st hstEq => letV_congr_eq rfl fun fTag hfTagEq => letV_congr rfl fun _ => ?_
  have hstVal : st = prep.2.2.2.2.2.2.2.2.1.1 := by
    simpa [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsBase,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.parHstDec, v, Expr.eval,
      Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hstEq
  have hbTag : RecvTagValBounded n ro0 root0 fTag := by
    have : fTag = prep.2.2.2.2.2.2.2.2.2 := by
      simpa [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.parFinishTag, v, Expr.eval,
        Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hfTagEq
    exact this ▸ hPrep.tag_bounded
  refine ite_congr_eval rfl ?_ ?_
  · repeat' first
      | (with_reducible refine bindV_congr (recvFinishTagRunC_fuel_eq (n := n) (ro0 := ro0) (root0 := root0) S _ rfl ?_ hOn hOld) fun _ => rfl;
         focus (simpa [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hbTag))
      | (with_reducible refine bindV_congr (finishAuthRecvCkC_fuel_eq (n := n) (ro0 := ro0) (root0 := root0) S _ _ _ _ _ _ _ _ ?_ hOn hOld) fun _ => rfl;
         focus (simpa [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hPrep))
      | with_reducible refine caseOptV_congr rfl ?_ fun _ => ?_
      | with_reducible refine ite_congr_eval rfl ?_ ?_
      | with_reducible refine letV_congr rfl fun _ => ?_
      | with_reducible refine bindV_congr rfl fun _ => ?_
  · refine bindV_congr (hkdfRoC_fuel_eq (nRo := ro0.length) _ _ _
      (by simp only [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hstVal, hPrep.ro_eq, le_rfl]) hRoK hRoOld) fun _ =>
      letV_congr rfl fun _ => letV_congr rfl fun _ =>
      bindV_congr (rootRoC_fuel_eq (nRoot := root0.length) _ _ _ _
        (by simp only [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hstVal, hPrep.root_eq, le_rfl]) hRootK hRootOld) fun _ => ?_
    repeat' first
      | (with_reducible refine bindV_congr (recvFinishTagRunC_fuel_eq (n := n) (ro0 := ro0) (root0 := root0) S _ rfl ?_ hOn hOld) fun _ => rfl;
         focus (simpa [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero] using hbTag))
      | with_reducible refine caseOptV_congr rfl ?_ fun _ => ?_
      | with_reducible refine letV_congr rfl fun _ => ?_
      | with_reducible refine bindV_congr rfl fun _ => ?_

private def ren2 {Δ : List PT} {A B : PT} (vA : Var Δ A) (vB : Var Δ B) :
    ∀ {t}, Var [A, B] t → Var Δ t
  | _, .zero => vA
  | _, .succ .zero => vB

private def ren4 {Δ : List PT} {A B C D : PT}
    (vA : Var Δ A) (vB : Var Δ B) (vC : Var Δ C) (vD : Var Δ D) :
    ∀ {t}, Var [A, B, C, D] t → Var Δ t
  | _, .zero => vA
  | _, .succ .zero => vB
  | _, .succ (.succ .zero) => vC
  | _, .succ (.succ (.succ .zero)) => vD

set_option maxRecDepth 4096 in
private theorem authCkSendB_eval_ren4 (S : Setup) (K : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (idx : Var Γ₁ .nat) (chalP : Var Γ₂ (.prod (B 32) (B 32)))
    (fhst : Var Γ₃ authHybridStateFixedTy) (x : Var Γ₄ sendQTy)
    [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ] [h₃ : Ext Γ₃ Δ] [h₄ : Ext Γ₄ Δ] (env : Env Δ) :
    (authCkSendB S K opk idx chalP fhst x).eval env =
      (authCkSendB S K opk
        (Γ₁ := [.nat, .prod (B 32) (B 32), authHybridStateFixedTy, sendQTy])
        (Γ₂ := [.prod (B 32) (B 32), authHybridStateFixedTy, sendQTy])
        (Γ₃ := [authHybridStateFixedTy, sendQTy]) (Γ₄ := [sendQTy]) .zero .zero .zero .zero).eval
        (.cons (env.get (h₁.wk idx)) (.cons (env.get (h₂.wk chalP))
          (.cons (env.get (h₃.wk fhst)) (.cons (env.get (h₄.wk x)) .nil)))) := by
  have hren : compRename (ren4 (h₁.wk idx) (h₂.wk chalP) (h₃.wk fhst) (h₄.wk x))
      (authCkSendB S K opk (Γ₁ := [.nat, .prod (B 32) (B 32), authHybridStateFixedTy, sendQTy])
        (Γ₂ := [.prod (B 32) (B 32), authHybridStateFixedTy, sendQTy])
        (Γ₃ := [authHybridStateFixedTy, sendQTy]) (Γ₄ := [sendQTy]) .zero .zero .zero .zero) =
      authCkSendB S K opk idx chalP fhst x := by cases opk <;> rfl
  rw [← hren]
  refine compRename_eval _ _ _ _ ?_
  intro a v
  cases v with
  | zero => rfl
  | succ v => cases v with
    | zero => rfl
    | succ v => cases v with
      | zero => rfl
      | succ v => cases v with
        | zero => rfl
        | succ v => nomatch v

private theorem queryPrim_congr₂ {Δ₁ Δ₂ : List PT} (t : _root_.SignalPqxdh.LegacyCosted.PTag)
    {e₁ : Expr pqxdhOps Δ₁ t.dom} {e₂ : Expr pqxdhOps Δ₂ t.dom} {env₁ : Env Δ₁} {env₂ : Env Δ₂}
    (he : e₁.eval env₁ = e₂.eval env₂) : (queryPrim t e₁).eval env₁ = (queryPrim t e₂).eval env₂ := by
  simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.queryPrim_eval, he]

private theorem sampAtCkC_congr₂ {Δ₁ Δ₂ : List PT}
    {idx₁ : Expr pqxdhOps Δ₁ .nat} {idx₂ : Expr pqxdhOps Δ₂ .nat}
    {chal₁ : Expr pqxdhOps Δ₁ (.prod (B 32) (B 32))} {chal₂ : Expr pqxdhOps Δ₂ (.prod (B 32) (B 32))}
    {s₁ : Expr pqxdhOps Δ₁ .nat} {s₂ : Expr pqxdhOps Δ₂ .nat} {env₁ : Env Δ₁} {env₂ : Env Δ₂}
    (hi : idx₁.eval env₁ = idx₂.eval env₂) (hc : chal₁.eval env₁ = chal₂.eval env₂)
    (hs : s₁.eval env₁ = s₂.eval env₂) :
    (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sampAtCkC idx₁ chal₁ s₁).eval env₁ =
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sampAtCkC idx₂ chal₂ s₂).eval env₂ := by
  rw [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sampAtCkC_eval,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sampAtCkC_eval, hi, hc, hs]

private theorem allocRecvSlotE_eval_congr {Δ₁ Δ₂ : List PT}
    {ss₁ : Expr pqxdhOps Δ₁ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authSlotStateTy}
    {rc₁ : Expr pqxdhOps Δ₁ .nat} {env₁ : Env Δ₁}
    {ss₂ : Expr pqxdhOps Δ₂ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authSlotStateTy}
    {rc₂ : Expr pqxdhOps Δ₂ .nat} {env₂ : Env Δ₂}
    (hss : ss₁.eval env₁ = ss₂.eval env₂) (hrc : rc₁.eval env₁ = rc₂.eval env₂) :
    (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.allocRecvSlotE ss₁ rc₁).eval env₁ =
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.allocRecvSlotE ss₂ rc₂).eval env₂ := by
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.allocRecvSlotE, eLet2, eLet,
    eCaseOpt, v, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.assRecv,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.assNext,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.assMk,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.assSendOpk,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.assSendNoOpk,
    Expr.eval, Ext.step_wk, Ext.refl_wk]
  simp only [env_get_succ, env_get_zero, hss, hrc]
  rfl

local macro "env_eq" : tactic =>
  `(tactic| (simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsBase,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.parHstDec,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.parFinishTag,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.parMatchedSess?,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.parIsUncorrSender,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.parSameEph,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.parSecrets,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.parDhRatchet,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.parKEntry,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasDrKey,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasRk1,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasMkSeed,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasCk1_1,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkmPqRatchetMsg,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkmAeadCt,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkmEphAPk,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.pkmHdr,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.hdrIkAPk,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.peIkAPk,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.boolOr,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.isSomeE,
    eCaseOpt, v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, *]; try rfl))

local macro "ret_slots_eq" : tactic =>
  `(tactic| (
    dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsfUpdSlots,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsfMkSlots,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsfMk,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsfHybrid,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsfRecvCount,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsfMkSaltCache,
      v, Expr.eval, Ext.step_wk, Ext.refl_wk]
    simp only [env_get_succ, env_get_zero]))

set_option linter.unusedSimpArgs false in
private theorem finishAuthRecvCkC_eval_congr (S : Setup) (K : ℕ)
    {Γ₁ Γ₂ Δ₁ Γ₃ Γ₄ Δ₂ : List PT}
    {msg₁ : Var Γ₁ preKeyMsgTy} {prep₁ : Var Γ₂ preparedAuthRecvTy}
    {dr₁ : Expr pqxdhOps Δ₁ drKeyTy} {rk₁ : Expr pqxdhOps Δ₁ (B 32)}
    {sp₁ : Expr pqxdhOps Δ₁ (.opt (B 32))} {rc₁ : Expr pqxdhOps Δ₁ .nat}
    {p₁ : Expr pqxdhOps Δ₁ (.prod (B 32) (B 32))} [h₁ : Ext Γ₁ Δ₁] [h₂ : Ext Γ₂ Δ₁] {env₁ : Env Δ₁}
    {msg₂ : Var Γ₃ preKeyMsgTy} {prep₂ : Var Γ₄ preparedAuthRecvTy}
    {dr₂ : Expr pqxdhOps Δ₂ drKeyTy} {rk₂ : Expr pqxdhOps Δ₂ (B 32)}
    {sp₂ : Expr pqxdhOps Δ₂ (.opt (B 32))} {rc₂ : Expr pqxdhOps Δ₂ .nat}
    {p₂ : Expr pqxdhOps Δ₂ (.prod (B 32) (B 32))} [h₃ : Ext Γ₃ Δ₂] [h₄ : Ext Γ₄ Δ₂] {env₂ : Env Δ₂}
    (hmsg : env₁.get (h₁.wk msg₁) = env₂.get (h₃.wk msg₂))
    (hprep : env₁.get (h₂.wk prep₁) = env₂.get (h₄.wk prep₂))
    (hdr : dr₁.eval env₁ = dr₂.eval env₂) (hrk : rk₁.eval env₁ = rk₂.eval env₂)
    (hsp : sp₁.eval env₁ = sp₂.eval env₂) (hrc : rc₁.eval env₁ = rc₂.eval env₂)
    (hp : p₁.eval env₁ = p₂.eval env₂) :
    (finishAuthRecvCkC S K msg₁ prep₁ dr₁ rk₁ sp₁ rc₁ p₁).eval env₁ =
      (finishAuthRecvCkC S K msg₂ prep₂ dr₂ rk₂ sp₂ rc₂ p₂).eval env₂ := by
  unfold finishAuthRecvCkC
  refine letV_congr₂ (by simp only [Expr.eval, hdr, hrk, hsp, hrc, hp]) fun _ => ?_
  iterate 8 refine letV_congr₂ (by env_eq) fun _ => ?_
  refine bindV_congr₂ (queryPrim_congr₂ _ (by env_eq)) fun _ =>
    letV_congr₂ (by rw [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.firstMsgADE_eval,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.firstMsgADE_eval]; env_eq) fun _ =>
    bindV_congr₂ (queryPrim_congr₂ _ (by env_eq)) fun _ =>
    letV_congr₂ (by dsimp only [eCaseOpt, v, Expr.eval, Ext.step_wk, Ext.refl_wk, asRoCache, asRootRoCache]; simp only [env_get_succ, env_get_zero]) fun _ =>
    bindV_congr₂ (recvFinishTagRunC_eval_congr S K _ _ _ _ _ _ (by env_eq) (by env_eq)) fun _ => ret_congr₂ (by ret_slots_eq)

set_option maxHeartbeats 600000 in
set_option linter.unusedSimpArgs false in
private theorem authCkRecvB_eval_congr (S : Setup) (K : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ₁ Γ₅ Γ₆ Γ₇ Γ₈ Δ₂ : List PT}
    (idx₁ : Var Γ₁ .nat) (chal₁ : Var Γ₂ (.prod (B 32) (B 32)))
    (fhst₁ : Var Γ₃ authHybridStateFixedTy) (x₁ : Var Γ₄ recvQTy)
    [h₁ : Ext Γ₁ Δ₁] [h₂ : Ext Γ₂ Δ₁] [h₃ : Ext Γ₃ Δ₁] [h₄ : Ext Γ₄ Δ₁] (env₁ : Env Δ₁)
    (idx₂ : Var Γ₅ .nat) (chal₂ : Var Γ₆ (.prod (B 32) (B 32)))
    (fhst₂ : Var Γ₇ authHybridStateFixedTy) (x₂ : Var Γ₈ recvQTy)
    [h₅ : Ext Γ₅ Δ₂] [h₆ : Ext Γ₆ Δ₂] [h₇ : Ext Γ₇ Δ₂] [h₈ : Ext Γ₈ Δ₂] (env₂ : Env Δ₂)
    (hidx : env₁.get (h₁.wk idx₁) = env₂.get (h₅.wk idx₂))
    (hchal : env₁.get (h₂.wk chal₁) = env₂.get (h₆.wk chal₂))
    (hfhst : env₁.get (h₃.wk fhst₁) = env₂.get (h₇.wk fhst₂))
    (hx : env₁.get (h₄.wk x₁) = env₂.get (h₈.wk x₂)) :
    (authCkRecvB S K opk idx₁ chal₁ fhst₁ x₁).eval env₁ =
      (authCkRecvB S K opk idx₂ chal₂ fhst₂ x₂).eval env₂ := by
  unfold authCkRecvB
  refine letV_congr₂ (by simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsfHybrid]; env_eq) fun _ =>
    letV_congr₂ (by simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsfRecvCount]; env_eq) fun _ =>
    letV_congr₂ (by simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsfSlots]; env_eq) fun _ =>
    letV_congr₂ (by env_eq) fun _ => letV_congr₂ (by env_eq) fun _ =>
    bindV_congr₂ (prepareAuthHybridRecvC_eval_congr S K opk _ _ _ _ _ _ (by env_eq) (by env_eq)) fun _ =>
    caseOptV_congr₂ (by env_eq) (ret_congr₂ (by
      dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsfUpd,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsfMkSlots,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsfHybrid,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsfMkSaltCache,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsfSlots, aNone,
        v, Expr.eval, Ext.step_wk, Ext.refl_wk]; simp only [env_get_succ, env_get_zero, hfhst])) fun _ => ?_
  iterate 3 refine letV_congr₂ (by env_eq) fun _ => ?_
  refine ite_congr₂ (by env_eq) ?_ ?_
  · repeat' first
      | (with_reducible refine bindV_congr₂ ?_ fun _ => ret_congr₂ (by ret_slots_eq);
         focus (first
           | exact recvFinishTagRunC_eval_congr S K _ _ _ _ _ _ (by env_eq) rfl
           | exact finishAuthRecvCkC_eval_congr S K (by env_eq) (by env_eq) (by env_eq) (by env_eq) (by env_eq) (by env_eq) (by env_eq)))
      | (with_reducible refine bindV_congr₂ ?_ fun _ => ?_;
         focus (first
           | exact queryPrim_congr₂ _ (by env_eq)
           | exact sampAtCkC_congr₂ (by env_eq) (by env_eq) (by env_eq)
           | rw [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.samplePrim_drKey96_eval, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.samplePrim_drKey96_eval]
           | rw [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.samplePrim_bytes32_eval, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.samplePrim_bytes32_eval]))
      | (with_reducible refine letV_congr₂ ?_ fun _ => ?_;
         focus (exact allocRecvSlotE_eval_congr (by env_eq) (by env_eq)))
      | (with_reducible refine caseOptV_congr₂ (by env_eq) ?_ fun _ => ?_)
      | (with_reducible refine ite_congr₂ (by env_eq) ?_ ?_)
  · refine bindV_congr₂ (hkdfRoC_eval_congr K _ _ _ _ _ _ (by env_eq) (by env_eq)) fun _ => ?_
    iterate 2 refine letV_congr₂ (by env_eq) fun _ => ?_
    refine bindV_congr₂ (rootRoC_eval_congr K _ _ _ _ _ _ _ _ (by env_eq) (by env_eq) (by env_eq)) fun _ => ?_
    iterate 3 refine letV_congr₂ (by env_eq) fun _ => ?_
    iterate 3 refine bindV_congr₂ (queryPrim_congr₂ _ (by env_eq)) fun _ => ?_
    refine caseOptV_congr₂ (by env_eq) ?_ fun _ => ?_
    · refine bindV_congr₂ ?_ fun _ => ret_congr₂ (by ret_slots_eq)
      exact recvFinishTagRunC_eval_congr S K _ _ _ _ _ _ (by env_eq) rfl
    · refine bindV_congr₂ (queryPrim_congr₂ _ (by env_eq)) fun _ => ?_
      refine letV_congr₂ (by rw [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.firstMsgADE_eval,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.firstMsgADE_eval]; env_eq) fun _ => ?_
      refine bindV_congr₂ (queryPrim_congr₂ _ (by env_eq)) fun _ => ?_
      refine letV_congr₂ (by env_eq) fun _ => ?_
      refine bindV_congr₂ ?_ fun _ => ret_congr₂ (by ret_slots_eq)
      exact recvFinishTagRunC_eval_congr S K _ _ _ _ _ _ (by env_eq) (by env_eq)

private theorem eval_ren2_loc {A B R : PT} {Δ : List PT} (vA : Var Δ A) (vB : Var Δ B)
    (c0 : Comp pqxdhOps pqPrimIface [A, B] R) (c : Comp pqxdhOps pqPrimIface Δ R) (env : Env Δ)
    (h : compRename (ren2 vA vB) c0 = c) :
    c.eval env = c0.eval (.cons (env.get vA) (.cons (env.get vB) .nil)) := by
  rw [← h]; exact compRename_eval c0 (ren2 vA vB) _ env (fun | .zero | .succ .zero => rfl | .succ (.succ v) => nomatch v)

private theorem liftAuthPrim1_eval {a r : Ty pqSig} (c : Comp pqxdhOps pqPrimIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) :
    (liftAuthPrim1 c e).eval ρ = embedVal r <$> c.eval (.cons (projVal a (e.eval ρ)) .nil) :=
  Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimPrfHm.lift1_eval
    tlAuthPrim (fun _ => rfl) c e ρ

private abbrev ckSessArmC (S : Setup) (b : QueryBudget) {XTy : PT}
    (stepK : ∀ {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ],
      Var Γ₁ .nat → Var Γ₂ (.prod (B 32) (B 32)) → Var Γ₃ authHybridStateFixedTy → Var Γ₄ XTy →
      Comp pqxdhOps pqPrimIface Δ RSF) :
    Comp pqAtomicOps pqAuthPrimIface [embedTy XTy, authCkShadowStTy, (authCodec S).Q]
      (.prod (authCodec S).R authCkShadowStTy) :=
  Comp.bind
    (Comp.bind
      (liftAuthPrim1
        (letV (.fst (.var .zero)) fun s => letV (.snd (.var (.succ .zero))) fun x =>
         letV (.fst (.snd (v s))) fun idx => letV (.fst (.snd (.snd (v s)))) fun chalP =>
         letV (.snd (.snd (.snd (v s)))) fun fhst => stepK idx chalP fhst x)
        (.pair (.fst .v1) .v0))
      (syncFixedShadowRespC (AuthKindFuels.ofBudget S b).K_cap .v0 (.snd .v2)))
    (.ret (.pair (.fst .v0) (ckRebuildE (.fst .v2) (.snd .v0))))

private theorem ckBaseArmC_sim (S : Setup) (b : QueryBudget) {arg : Ty pqSig}
    (stepK stepOld : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authHybridStateFixedTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSF)
    {Γ₁tail Γ₂tail Δleg : List PT} {hF : Ext (authHybridStateFixedTy :: Γ₁tail) Δleg}
    {hX : Ext (arg :: Γ₂tail) Δleg} (envLeg : Env Δleg)
    (c : Fin 4 → ℕ) (t : AuthQuery S) (s' : authCkShadowStTy.denote)
    (qAtom : (authCodec S).Q.denote) (x0 : arg.denote) {nOn' nRo' nRoot' : ℕ}
    (hBump : AuthCounterInv b (bumpPred (authSimPred S) c t))
    (hOnM : nOn' ≤ bumpPred (authSimPred S) c t 0)
    (hRoM : nRo' ≤ bumpPred (authSimPred S) c t 0 + bumpPred (authSimPred S) c t 1)
    (hRtM : nRoot' ≤ bumpPred (authSimPred S) c t 0 + bumpPred (authSimPred S) c t 2)
    (hRenK : compRename (ren2 (.succ .zero) .zero)
      (stepK (Γ₁ := [authHybridStateFixedTy, arg]) (Γ₂ := [arg]) (Δ := [authHybridStateFixedTy, arg]) .zero .zero) =
      stepK (Γ₁ := [authHybridStateFixedTy, .prod authHybridStateFixedTy arg])
        (Γ₂ := [arg, authHybridStateFixedTy, .prod authHybridStateFixedTy arg])
        (Δ := [arg, authHybridStateFixedTy, .prod authHybridStateFixedTy arg]) .zero .zero)
    (hRenLeg : compRename (ren2 (hF.wk .zero) (hX.wk .zero))
      (stepOld (Γ₁ := [authHybridStateFixedTy, arg]) (Γ₂ := [arg]) (Δ := [authHybridStateFixedTy, arg]) .zero .zero) =
      @stepOld (authHybridStateFixedTy :: Γ₁tail) (arg :: Γ₂tail) Δleg hF hX .zero .zero)
    (hFhstLeg : envLeg.get (hF.wk .zero) = projVal authHybridStateFixedTy s'.1.2.2.2)
    (hXLeg : envLeg.get (hX.wk .zero) = x0)
    (hSim :
      (mapComp tlAuthPrim (stepK (Γ₁ := [authHybridStateFixedTy, arg]) (Γ₂ := [arg]) (Δ := [authHybridStateFixedTy, arg]) .zero .zero)).eval
        (.cons s'.1.2.2.2 (.cons (embedVal arg x0) .nil)) =
      (mapComp tlAuthPrim (stepOld (Γ₁ := [authHybridStateFixedTy, arg]) (Γ₂ := [arg]) (Δ := [authHybridStateFixedTy, arg]) .zero .zero)).eval
        (.cons s'.1.2.2.2 (.cons (embedVal arg x0) .nil)) ∧
      ∀ rsf ∈ support ((mapComp tlAuthPrim (stepK (Γ₁ := [authHybridStateFixedTy, arg]) (Γ₂ := [arg]) (Δ := [authHybridStateFixedTy, arg]) .zero .zero)).eval
        (.cons s'.1.2.2.2 (.cons (embedVal arg x0) .nil))),
        AuthFixedShadowAt S b nOn' nRo' nRoot' (rsf.2, s'.2)) :
    Prod.map id forgetCk <$> (ckBaseArmC S (fun fhst x => stepK fhst x)).eval (.cons (embedVal arg x0) (.cons s' (.cons qAtom .nil))) =
      (fun r : RSF.denote => (embedVal authRespTy r.1, (s'.1.1, (s'.1.2.1, (s'.1.2.2.1, embedVal authHybridStateFixedTy r.2))))) <$>
        (@stepOld (authHybridStateFixedTy :: Γ₁tail) (arg :: Γ₂tail) Δleg hF hX .zero .zero).eval envLeg ∧
    ∀ p ∈ support ((ckBaseArmC S (fun fhst x => stepK fhst x)).eval (.cons (embedVal arg x0) (.cons s' (.cons qAtom .nil)))),
      AuthCkInv S b (bumpPred (authSimPred S) c t) p.2 := by
  let ρ0 : Env (embedCtx [authHybridStateFixedTy, arg]) := .cons s'.1.2.2.2 (.cons (embedVal arg x0) .nil)
  have hProj0 : projEnv ρ0 = Env.cons (projVal authHybridStateFixedTy s'.1.2.2.2) (Env.cons x0 Env.nil) := by
    change Env.cons (projVal authHybridStateFixedTy s'.1.2.2.2) (Env.cons (projVal arg (embedVal arg x0)) Env.nil) = _
    rw [AtomicLift.projVal_embedVal]
  have hLift : (liftAuthPrim1
        (letV (.fst (.var .zero)) fun fhst => letV (.snd (.var (.succ .zero))) fun x => stepK fhst x)
        (.pair (.snd (.snd (.snd (.fst .v1)))) .v0) :
        Comp pqAtomicOps _ [embedTy arg, authCkShadowStTy, (authCodec S).Q] _).eval
        (.cons (embedVal arg x0) (.cons s' (.cons qAtom .nil))) =
      (mapComp tlAuthPrim (stepK (Γ₁ := [authHybridStateFixedTy, arg]) (Γ₂ := [arg]) (Δ := [authHybridStateFixedTy, arg]) .zero .zero)).eval ρ0 := by
    rw [liftAuthPrim1_eval, mapComp_eval_of_zero tlAuthPrim (fun _ => rfl), hProj0]
    dsimp only [letV, Expr.v0, Expr.v1]; simp only [Expr.eval, env_get_succ, env_get_zero]
    rw [show projVal (.prod authHybridStateFixedTy arg) (s'.1.2.2.2, embedVal arg x0) =
      (projVal authHybridStateFixedTy s'.1.2.2.2, x0) from Prod.ext rfl (AtomicLift.projVal_embedVal arg x0),
      eval_letC, eval_letC]
    simp only [Expr.eval, env_get_succ, env_get_zero]
    exact congrArg _ (eval_ren2_loc (.succ .zero) .zero _ _ _ hRenK)
  have hOldEval : (mapComp tlAuthPrim (stepOld (Γ₁ := [authHybridStateFixedTy, arg]) (Γ₂ := [arg])
        (Δ := [authHybridStateFixedTy, arg]) .zero .zero)).eval ρ0 =
      embedVal RSF <$> (@stepOld (authHybridStateFixedTy :: Γ₁tail) (arg :: Γ₂tail) Δleg hF hX .zero .zero).eval envLeg := by
    rw [mapComp_eval_of_zero tlAuthPrim (fun _ => rfl), hProj0,
      eval_ren2_loc (hF.wk .zero) (hX.wk .zero) _ _ envLeg hRenLeg, hFhstLeg, hXLeg]
  refine ⟨?_, ?_⟩
  · dsimp only [ckBaseArmC, Comp.eval]; rw [hLift, hSim.1, hOldEval, bind_map_left, map_bind]
    conv_rhs => rw [map_eq_bind_pure_comp]
    refine OracleComp.bind_congr_of_forall_mem_support _ fun _ _ => ?_
    simp only [Function.comp_def, map_pure, Expr.eval, env_get_succ, env_get_zero, Expr.v0, Expr.v2, ckRebuildE, forgetCk, Prod.map]; rfl
  · intro p hp; dsimp only [ckBaseArmC, Comp.eval] at hp; rw [hLift, mem_support_bind_iff] at hp
    rcases hp with ⟨rsf, hrsf, hp'⟩
    simp only [Expr.eval, env_get_succ, env_get_zero, Expr.v0, Expr.v2, ckRebuildE, support_pure, Set.mem_singleton_iff] at hp'
    subst hp'; exact ⟨hBump, (hSim.2 rsf hrsf).mono hOnM hRoM hRtM⟩

set_option maxHeartbeats 400000 in
private theorem ckSessionArm_sim (S : Setup) (b : QueryBudget) {XTy : PT}
    (stepK stepOld : ∀ {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ],
      Var Γ₁ .nat → Var Γ₂ (.prod (B 32) (B 32)) → Var Γ₃ authHybridStateFixedTy → Var Γ₄ XTy →
      Comp pqxdhOps pqPrimIface Δ RSF)
    {Γ₁tail Γ₂tail Γ₃tail Γ₄tail Δleg : List PT}
    {h₁ : Ext (.nat :: Γ₁tail) Δleg} {h₂ : Ext (.prod (B 32) (B 32) :: Γ₂tail) Δleg}
    {h₃ : Ext (authHybridStateFixedTy :: Γ₃tail) Δleg} {h₄ : Ext (XTy :: Γ₄tail) Δleg}
    (envLeg : Env Δleg) (c : Fin 4 → ℕ) (t : AuthQuery S) (s' : authCkShadowStTy.denote)
    (qAtom : (authCodec S).Q.denote) (x0 : XTy.denote) {s0 : prfCkStTy.denote}
    (hs0 : projVal prfCkStTy s'.1 = s0) {nOn nRo nRoot : ℕ}
    (hBump : AuthCounterInv b (bumpPred (authSimPred S) c t))
    (hOnM : nOn + 1 ≤ bumpPred (authSimPred S) c t 0)
    (hRoM : nRo + 1 ≤ bumpPred (authSimPred S) c t 0 + bumpPred (authSimPred S) c t 1)
    (hRtM : nRoot + 1 ≤ bumpPred (authSimPred S) c t 0 + bumpPred (authSimPred S) c t 2)
    (hSh : AuthFixedShadowAt S b nOn nRo nRoot (ckShadowFixed s'))
    (hRoCap : nRo + 1 ≤ (AuthKindFuels.ofBudget S b).K_cap)
    (hRtCap : nRoot + 1 ≤ (AuthKindFuels.ofBudget S b).K_cap)
    (hEq : (stepK
        (Γ₁ := [.nat, XTy, prfCkStTy, .prod prfCkStTy XTy])
        (Γ₂ := [.prod (B 32) (B 32), .nat, XTy, prfCkStTy, .prod prfCkStTy XTy])
        (Γ₃ := [authHybridStateFixedTy, .prod (B 32) (B 32), .nat, XTy, prfCkStTy, .prod prfCkStTy XTy])
        (Γ₄ := [XTy, prfCkStTy, .prod prfCkStTy XTy])
        (Δ := [authHybridStateFixedTy, .prod (B 32) (B 32), .nat, XTy, prfCkStTy, .prod prfCkStTy XTy])
        .zero .zero .zero .zero).eval (.cons s0.2.2.2 (.cons s0.2.2.1 (.cons s0.2.1 (.cons x0 (.cons s0 (.cons (s0, x0) .nil)))))) =
      (@stepOld (.nat :: Γ₁tail) (.prod (B 32) (B 32) :: Γ₂tail) (authHybridStateFixedTy :: Γ₃tail) (XTy :: Γ₄tail) Δleg
        h₁ h₂ h₃ h₄ .zero .zero .zero .zero).eval envLeg)
    (hLeaves : AllLeaves (CkLeafOk nOn (valRoCache s0.2.2.2.1.1) (valRootRoCache s0.2.2.2.1.1))
      ((@stepOld (.nat :: Γ₁tail) (.prod (B 32) (B 32) :: Γ₂tail) (authHybridStateFixedTy :: Γ₃tail) (XTy :: Γ₄tail) Δleg
        h₁ h₂ h₃ h₄ .zero .zero .zero .zero).eval envLeg)) :
    Prod.map id forgetCk <$> (ckSessArmC S b stepK).eval (.cons (embedVal XTy x0) (.cons s' (.cons qAtom .nil))) =
      (fun r : RSF.denote => (embedVal authRespTy r.1, (s'.1.1, (s'.1.2.1, (s'.1.2.2.1, embedVal authHybridStateFixedTy r.2))))) <$>
        (@stepOld (.nat :: Γ₁tail) (.prod (B 32) (B 32) :: Γ₂tail) (authHybridStateFixedTy :: Γ₃tail) (XTy :: Γ₄tail) Δleg
          h₁ h₂ h₃ h₄ .zero .zero .zero .zero).eval envLeg ∧
    ∀ p ∈ support ((ckSessArmC S b stepK).eval (.cons (embedVal XTy x0) (.cons s' (.cons qAtom .nil)))),
      AuthCkInv S b (bumpPred (authSimPred S) c t) p.2 := by
  let F := AuthKindFuels.ofBudget S b
  let cOld_leg := @stepOld (.nat :: Γ₁tail) (.prod (B 32) (B 32) :: Γ₂tail)
    (authHybridStateFixedTy :: Γ₃tail) (XTy :: Γ₄tail) Δleg h₁ h₂ h₃ h₄ .zero .zero .zero .zero
  let c_leg : Comp pqAtomicOps pqAuthPrimIface [embedTy XTy, authCkShadowStTy, (authCodec S).Q] _ :=
    liftAuthPrim1 (letV (.fst (.var .zero)) fun s => letV (.snd (.var (.succ .zero))) fun x =>
      letV (.fst (.snd (v s))) fun idx => letV (.fst (.snd (.snd (v s)))) fun chalP =>
      letV (.snd (.snd (.snd (v s)))) fun fhst => stepK idx chalP fhst x) (.pair (.fst .v1) .v0)
  let ρ : Env [embedTy XTy, authCkShadowStTy, (authCodec S).Q] := .cons (embedVal XTy x0) (.cons s' (.cons qAtom .nil))
  have hLegEval : c_leg.eval ρ = embedVal RSF <$> cOld_leg.eval envLeg := by
    rw [liftAuthPrim1_eval]
    dsimp only [ρ, letV, v, Expr.v0, Expr.v1, Ext.step_wk, Ext.refl_wk]; simp only [Expr.eval, env_get_succ, env_get_zero]
    rw [show projVal (.prod prfCkStTy XTy) (s'.1, embedVal XTy x0) = (s0, x0) from Prod.ext hs0 (AtomicLift.projVal_embedVal XTy x0)]
    iterate 5 rw [eval_letC]
    simp only [Expr.eval, env_get_succ, env_get_zero]; exact congrArg _ hEq
  have hRoInit : atomRoCache (ckShadowFixed s').1.1.1 = valRoCache s0.2.2.2.1.1 := by
    rw [← hs0]; conv_lhs => rw [show (ckShadowFixed s').1 = s'.1.2.2.2 from rfl, ← AtomicLift.embedVal_projVal prfCkStTy s'.1]
    exact atomRoCache_embedVal _
  have hRtInit : atomRootRoCache (ckShadowFixed s').1.1.1 = valRootRoCache s0.2.2.2.1.1 := by
    rw [← hs0]; conv_lhs => rw [show (ckShadowFixed s').1 = s'.1.2.2.2 from rfl, ← AtomicLift.embedVal_projVal prfCkStTy s'.1]
    exact atomRootRoCache_embedVal _
  have hLegProps : ∀ rsf ∈ support (c_leg.eval ρ),
      AuthFixedAtomOnlineBounded (nOn + 1) rsf.2 ∧
      CacheStepAtMostOne (atomRoCache (ckShadowFixed s').1.1.1) (atomRoCache rsf.2.1.1) ∧
      CacheStepAtMostOne (atomRootRoCache (ckShadowFixed s').1.1.1) (atomRootRoCache rsf.2.1.1) ∧
      (atomRoCache rsf.2.1.1).length ≤ nRo + 1 ∧ (atomRootRoCache rsf.2.1.1).length ≤ nRoot + 1 := by
    intro rsf hrsf; rw [hLegEval, support_map, Set.mem_image] at hrsf; rcases hrsf with ⟨res, hres, rfl⟩
    obtain ⟨hOnB, hRoS, hRtS⟩ := AllLeaves_mem_support hLeaves hres
    have hRoS' : CacheStepAtMostOne (atomRoCache (ckShadowFixed s').1.1.1) (atomRoCache (embedVal RSF res).2.1.1) := by
      change CacheStepAtMostOne _ (atomRoCache (embedVal authStateTy res.2.1.1))
      rw [hRoInit, atomRoCache_embedVal]; exact hRoS
    have hRtS' : CacheStepAtMostOne (atomRootRoCache (ckShadowFixed s').1.1.1) (atomRootRoCache (embedVal RSF res).2.1.1) := by
      change CacheStepAtMostOne _ (atomRootRoCache (embedVal authStateTy res.2.1.1))
      rw [hRtInit, atomRootRoCache_embedVal]; exact hRtS
    exact ⟨(AuthFixedAtomOnlineBounded.iff_embedVal res.2).mpr hOnB, hRoS', hRtS',
      Nat.le_trans hRoS'.length_le (Nat.add_le_add_right hSh.ro_len_le 1),
      Nat.le_trans hRtS'.length_le (Nat.add_le_add_right hSh.root_len_le 1)⟩
  obtain ⟨hSyncMap, hSyncRel⟩ := syncFixedShadowRespC_bind_sim F.K_cap (ckShadowFixed s') c_leg (.snd .v1) ρ hSh.ro_shadow rfl
    (fun rsf hrsf => let ⟨_, h1, h2, h3, h4⟩ := hLegProps rsf hrsf; ⟨h1, h2, Nat.le_trans h3 hRoCap, Nat.le_trans h4 hRtCap⟩)
  refine ⟨?_, ?_⟩
  · have hArm : Prod.map id forgetCk <$> (ckSessArmC S b stepK).eval ρ =
        (fun rsf => (rsf.1, (s'.1.1, (s'.1.2.1, (s'.1.2.2.1, rsf.2))))) <$>
          (Prod.map id forgetAuthFixedShadow <$>
            (Comp.bind c_leg (syncFixedShadowRespC F.K_cap (.var .zero) (AtomicLift.exprRename Var.succ (.snd .v1)))).eval ρ) := by
      dsimp only [ckSessArmC, Comp.eval, AtomicLift.exprRename]; rw [map_bind, Functor.map_map, map_eq_bind_pure_comp]
      refine OracleComp.bind_congr_of_forall_mem_support _ fun _ _ => ?_
      simp only [Function.comp_def, map_pure, Expr.eval, env_get_succ, env_get_zero, Expr.v0, Expr.v2,
        ρ, ckRebuildE, forgetCk, forgetAuthFixedShadow, Prod.map]
      rfl
    rw [hArm, hSyncMap, hLegEval, Functor.map_map]; rfl
  · intro p hp; dsimp only [ckSessArmC, Comp.eval] at hp; rw [mem_support_bind_iff] at hp; rcases hp with ⟨q, hq, hp'⟩
    simp only [Expr.eval, Env.get, Expr.v0, Expr.v2, ckRebuildE, support_pure, Set.mem_singleton_iff] at hp'; subst hp'
    obtain ⟨hOnB, _, _, hRoL, hRtL⟩ := hLegProps (q.1, q.2.1) (by rw [← hSyncMap, support_map]; exact ⟨q, hq, rfl⟩)
    exact ⟨hBump, (AuthFixedShadowAt.mk hOnB hRoL hRtL (hSyncRel q hq)).mono hOnM hRoM hRtM⟩

private theorem ckSendArm_sim (S : Setup) (b : QueryBudget) (opk : Bool)
    {Γ₁tail Γ₂tail Γ₃tail Γ₄tail Δleg : List PT}
    {h₁ : Ext (.nat :: Γ₁tail) Δleg} {h₂ : Ext (.prod (B 32) (B 32) :: Γ₂tail) Δleg}
    {h₃ : Ext (authHybridStateFixedTy :: Γ₃tail) Δleg} {h₄ : Ext (sendQTy :: Γ₄tail) Δleg}
    (envLeg : Env Δleg) (c : Fin 4 → ℕ) (t : AuthQuery S) (s' : authCkShadowStTy.denote)
    (qAtom : (authCodec S).Q.denote) (x0 : sendQTy.denote) {s0 : prfCkStTy.denote}
    (hs0 : projVal prfCkStTy s'.1 = s0) {nOn nRo nRoot : ℕ}
    (hBump : AuthCounterInv b (bumpPred (authSimPred S) c t))
    (hOnM : nOn + 1 ≤ bumpPred (authSimPred S) c t 0)
    (hRoM : nRo + 1 ≤ bumpPred (authSimPred S) c t 0 + bumpPred (authSimPred S) c t 1)
    (hRtM : nRoot + 1 ≤ bumpPred (authSimPred S) c t 0 + bumpPred (authSimPred S) c t 2)
    (hSh : AuthFixedShadowAt S b nOn nRo nRoot (ckShadowFixed s'))
    (hRoCap : nRo + 1 ≤ (AuthKindFuels.ofBudget S b).K_cap)
    (hRtCap : nRoot + 1 ≤ (AuthKindFuels.ofBudget S b).K_cap)
    (hValOn : AuthFixedValOnlineBounded nOn s0.2.2.2)
    (hOnK : nOn ≤ (AuthKindFuels.ofBudget S b).K_on) (hTotOld : nOn ≤ b.q_total)
    (hRoK : (valRoCache s0.2.2.2.1.1).length ≤ (AuthKindFuels.ofBudget S b).K_ro)
    (hRoTotOld : (valRoCache s0.2.2.2.1.1).length ≤ b.q_total)
    (hRtK : (valRootRoCache s0.2.2.2.1.1).length ≤ (AuthKindFuels.ofBudget S b).K_ro)
    (hRtTotOld : (valRootRoCache s0.2.2.2.1.1).length ≤ b.q_total)
    (hIdxLeg : envLeg.get (h₁.wk .zero) = s0.2.1) (hChalLeg : envLeg.get (h₂.wk .zero) = s0.2.2.1)
    (hFhstLeg : envLeg.get (h₃.wk .zero) = s0.2.2.2) (hXLeg : envLeg.get (h₄.wk .zero) = x0) :
    Prod.map id forgetCk <$> (ckSessArmC S b (fun idx chalP fhst x =>
        authCkSendKB S (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_ro opk idx chalP fhst x)).eval
        (.cons (embedVal sendQTy x0) (.cons s' (.cons qAtom .nil))) =
      (fun r : RSF.denote => (embedVal authRespTy r.1, (s'.1.1, (s'.1.2.1, (s'.1.2.2.1, embedVal authHybridStateFixedTy r.2))))) <$>
        (@authCkSendB S b.q_total (.nat :: Γ₁tail) (.prod (B 32) (B 32) :: Γ₂tail)
          (authHybridStateFixedTy :: Γ₃tail) (sendQTy :: Γ₄tail) Δleg opk .zero .zero .zero .zero h₁ h₂ h₃ h₄).eval envLeg ∧
    ∀ p ∈ support ((ckSessArmC S b (fun idx chalP fhst x =>
        authCkSendKB S (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_ro opk idx chalP fhst x)).eval
        (.cons (embedVal sendQTy x0) (.cons s' (.cons qAtom .nil)))),
      AuthCkInv S b (bumpPred (authSimPred S) c t) p.2 := by
  let envK : Env [authHybridStateFixedTy, .prod (B 32) (B 32), .nat, sendQTy, prfCkStTy, .prod prfCkStTy sendQTy] :=
    .cons s0.2.2.2 (.cons s0.2.2.1 (.cons s0.2.1 (.cons x0 (.cons s0 (.cons (s0, x0) .nil)))))
  have hFK : envK.get (Ext.refl.wk .zero) = s0.2.2.2 := by simp only [envK, Ext.refl_wk, env_get_zero]
  with_reducible
    refine ckSessionArm_sim S b
      (fun idx chalP fhst x => authCkSendKB S (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_ro opk idx chalP fhst x)
      (fun idx chalP fhst x => authCkSendB S b.q_total opk idx chalP fhst x)
      (h₁ := h₁) (h₂ := h₂) (h₃ := h₃) (h₄ := h₄) envLeg c t s' qAtom x0 hs0
      hBump hOnM hRoM hRtM hSh hRoCap hRtCap ?_ ?_
  · with_reducible
      refine (authCkSendKB_fuel_eq S opk .zero .zero .zero .zero envK (hFK.symm ▸ hValOn) hOnK hTotOld
        (hFK.symm ▸ hRoK) (hFK.symm ▸ hRoTotOld) (hFK.symm ▸ hRtK) (hFK.symm ▸ hRtTotOld)).trans ?_
    rw [authCkSendB_eval_ren4, authCkSendB_eval_ren4 S b.q_total opk .zero .zero .zero .zero (h₁ := h₁) (h₂ := h₂) (h₃ := h₃) (h₄ := h₄) envLeg]
    simp only [envK, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hIdxLeg, hChalLeg, hFhstLeg, hXLeg]
  · simpa only [hFhstLeg] using @authCkSendB_leaves S b.q_total opk nOn (.nat :: Γ₁tail) (.prod (B 32) (B 32) :: Γ₂tail)
      (authHybridStateFixedTy :: Γ₃tail) (sendQTy :: Γ₄tail) Δleg .zero .zero .zero .zero h₁ h₂ h₃ h₄ envLeg
      (hFhstLeg.symm ▸ hValOn) (hFhstLeg.symm ▸ hRoTotOld) (hFhstLeg.symm ▸ hRtTotOld)

private theorem ckRecvArm_sim (S : Setup) (b : QueryBudget) (opk : Bool)
    {Γ₁tail Γ₂tail Γ₃tail Γ₄tail Δleg : List PT}
    {h₁ : Ext (.nat :: Γ₁tail) Δleg} {h₂ : Ext (.prod (B 32) (B 32) :: Γ₂tail) Δleg}
    {h₃ : Ext (authHybridStateFixedTy :: Γ₃tail) Δleg} {h₄ : Ext (recvQTy :: Γ₄tail) Δleg}
    (envLeg : Env Δleg) (c : Fin 4 → ℕ) (t : AuthQuery S) (s' : authCkShadowStTy.denote)
    (qAtom : (authCodec S).Q.denote) (x0 : recvQTy.denote) {s0 : prfCkStTy.denote}
    (hs0 : projVal prfCkStTy s'.1 = s0) {nOn nRo nRoot : ℕ}
    (hBump : AuthCounterInv b (bumpPred (authSimPred S) c t))
    (hOnM : nOn + 1 ≤ bumpPred (authSimPred S) c t 0)
    (hRoM : nRo + 1 ≤ bumpPred (authSimPred S) c t 0 + bumpPred (authSimPred S) c t 1)
    (hRtM : nRoot + 1 ≤ bumpPred (authSimPred S) c t 0 + bumpPred (authSimPred S) c t 2)
    (hSh : AuthFixedShadowAt S b nOn nRo nRoot (ckShadowFixed s'))
    (hRoCap : nRo + 1 ≤ (AuthKindFuels.ofBudget S b).K_cap)
    (hRtCap : nRoot + 1 ≤ (AuthKindFuels.ofBudget S b).K_cap)
    (hValOn : AuthFixedValOnlineBounded nOn s0.2.2.2)
    (hOnK : nOn ≤ (AuthKindFuels.ofBudget S b).K_on) (hTotOld : nOn ≤ b.q_total)
    (hRoK : (valRoCache s0.2.2.2.1.1).length ≤ (AuthKindFuels.ofBudget S b).K_ro)
    (hRoTotOld : (valRoCache s0.2.2.2.1.1).length ≤ b.q_total)
    (hRtK : (valRootRoCache s0.2.2.2.1.1).length ≤ (AuthKindFuels.ofBudget S b).K_ro)
    (hRtTotOld : (valRootRoCache s0.2.2.2.1.1).length ≤ b.q_total)
    (hIdxLeg : envLeg.get (h₁.wk .zero) = s0.2.1) (hChalLeg : envLeg.get (h₂.wk .zero) = s0.2.2.1)
    (hFhstLeg : envLeg.get (h₃.wk .zero) = s0.2.2.2) (hXLeg : envLeg.get (h₄.wk .zero) = x0) :
    Prod.map id forgetCk <$> (ckSessArmC S b (fun idx chalP fhst x =>
        authCkRecvKB S (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_ro opk idx chalP fhst x)).eval
        (.cons (embedVal recvQTy x0) (.cons s' (.cons qAtom .nil))) =
      (fun r : RSF.denote => (embedVal authRespTy r.1, (s'.1.1, (s'.1.2.1, (s'.1.2.2.1, embedVal authHybridStateFixedTy r.2))))) <$>
        (@authCkRecvB S b.q_total (.nat :: Γ₁tail) (.prod (B 32) (B 32) :: Γ₂tail)
          (authHybridStateFixedTy :: Γ₃tail) (recvQTy :: Γ₄tail) Δleg opk .zero .zero .zero .zero h₁ h₂ h₃ h₄).eval envLeg ∧
    ∀ p ∈ support ((ckSessArmC S b (fun idx chalP fhst x =>
        authCkRecvKB S (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_ro opk idx chalP fhst x)).eval
        (.cons (embedVal recvQTy x0) (.cons s' (.cons qAtom .nil)))),
      AuthCkInv S b (bumpPred (authSimPred S) c t) p.2 := by
  let envK : Env [authHybridStateFixedTy, .prod (B 32) (B 32), .nat, recvQTy, prfCkStTy, .prod prfCkStTy recvQTy] :=
    .cons s0.2.2.2 (.cons s0.2.2.1 (.cons s0.2.1 (.cons x0 (.cons s0 (.cons (s0, x0) .nil)))))
  have hFK : envK.get (Ext.refl.wk .zero) = s0.2.2.2 := by simp only [envK, Ext.refl_wk, env_get_zero]
  with_reducible
    refine ckSessionArm_sim S b
      (fun idx chalP fhst x => authCkRecvKB S (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_ro opk idx chalP fhst x)
      (fun idx chalP fhst x => authCkRecvB S b.q_total opk idx chalP fhst x)
      (h₁ := h₁) (h₂ := h₂) (h₃ := h₃) (h₄ := h₄) envLeg c t s' qAtom x0 hs0
      hBump hOnM hRoM hRtM hSh hRoCap hRtCap ?_ ?_
  · with_reducible
      refine (authCkRecvKB_fuel_eq S opk .zero .zero .zero .zero envK (hFK.symm ▸ hValOn) hOnK hTotOld
        (hFK.symm ▸ hRoK) (hFK.symm ▸ hRoTotOld) (hFK.symm ▸ hRtK) (hFK.symm ▸ hRtTotOld)).trans
        (authCkRecvB_eval_congr S b.q_total opk .zero .zero .zero .zero envK
          .zero .zero .zero .zero (h₅ := h₁) (h₆ := h₂) (h₇ := h₃) (h₈ := h₄) envLeg ?_ ?_ ?_ ?_) <;>
      simp only [envK, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, hIdxLeg, hChalLeg, hFhstLeg, hXLeg]
  · simpa only [hFhstLeg] using @authCkRecvB_leaves S b.q_total opk nOn (.nat :: Γ₁tail) (.prod (B 32) (B 32) :: Γ₂tail)
      (authHybridStateFixedTy :: Γ₃tail) (recvQTy :: Γ₄tail) Δleg .zero .zero .zero .zero h₁ h₂ h₃ h₄ envLeg
      (hFhstLeg.symm ▸ hValOn) (hFhstLeg.symm ▸ hRoTotOld) (hFhstLeg.symm ▸ hRtTotOld)

private theorem ckRoArm_sim (S : Setup) (b : QueryBudget) {arg : Ty pqSig}
    (armRo : Comp pqAtomicOps pqAuthPrimIface [embedTy arg, authCkShadowStTy, (authCodec S).Q]
      (.prod authRespAtomicTy authFixedShadowStTy))
    (stepOld : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authHybridStateFixedTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSF)
    {Γ₁tail Γ₂tail Δleg : List PT} {hF : Ext (authHybridStateFixedTy :: Γ₁tail) Δleg}
    {hX : Ext (arg :: Γ₂tail) Δleg} (envLeg : Env Δleg)
    (c : Fin 4 → ℕ) (t : AuthQuery S) (s' : authCkShadowStTy.denote)
    (qAtom : (authCodec S).Q.denote) (x0 : arg.denote) {nOn' nRo' nRoot' : ℕ}
    (hBump : AuthCounterInv b (bumpPred (authSimPred S) c t))
    (hOnM : nOn' ≤ bumpPred (authSimPred S) c t 0)
    (hRoM : nRo' ≤ bumpPred (authSimPred S) c t 0 + bumpPred (authSimPred S) c t 1)
    (hRtM : nRoot' ≤ bumpPred (authSimPred S) c t 0 + bumpPred (authSimPred S) c t 2)
    (hRenLeg : compRename (ren2 (hF.wk .zero) (hX.wk .zero))
      (stepOld (Γ₁ := [authHybridStateFixedTy, arg]) (Γ₂ := [arg]) (Δ := [authHybridStateFixedTy, arg]) .zero .zero) =
      @stepOld (authHybridStateFixedTy :: Γ₁tail) (arg :: Γ₂tail) Δleg hF hX .zero .zero)
    (hFhstLeg : envLeg.get (hF.wk .zero) = projVal authHybridStateFixedTy s'.1.2.2.2)
    (hXLeg : envLeg.get (hX.wk .zero) = x0)
    (hRoSim :
      Prod.map id forgetAuthFixedShadow <$> armRo.eval (Env.cons (embedVal arg x0) (Env.cons s' (Env.cons qAtom Env.nil))) =
        (mapComp tlAuthPrim (stepOld (Γ₁ := [authHybridStateFixedTy, arg]) (Γ₂ := [arg])
          (Δ := [authHybridStateFixedTy, arg]) .zero .zero)).eval (.cons (ckShadowFixed s').1 (.cons (embedVal arg x0) .nil)) ∧
      ∀ q ∈ support (armRo.eval (Env.cons (embedVal arg x0) (Env.cons s' (Env.cons qAtom Env.nil)))),
        AuthFixedShadowAt S b nOn' nRo' nRoot' q.2) :
    Prod.map (@id (authCodec S).R.denote) forgetCk <$>
        (Comp.bind armRo (.ret (.pair (.fst .v0) (ckRebuildE (.fst .v2) (.snd .v0)))) :
          Comp pqAtomicOps pqAuthPrimIface [embedTy arg, authCkShadowStTy, (authCodec S).Q]
            (.prod (authCodec S).R authCkShadowStTy)).eval
        (.cons (embedVal arg x0) (.cons s' (.cons qAtom .nil))) =
      (fun r : RSF.denote => (embedVal authRespTy r.1, (s'.1.1, (s'.1.2.1, (s'.1.2.2.1, embedVal authHybridStateFixedTy r.2))))) <$>
        (@stepOld (authHybridStateFixedTy :: Γ₁tail) (arg :: Γ₂tail) Δleg hF hX .zero .zero).eval envLeg ∧
    ∀ p ∈ support ((Comp.bind armRo (.ret (.pair (.fst .v0) (ckRebuildE (.fst .v2) (.snd .v0)))) :
          Comp pqAtomicOps pqAuthPrimIface [embedTy arg, authCkShadowStTy, (authCodec S).Q]
            (.prod (authCodec S).R authCkShadowStTy)).eval
        (.cons (embedVal arg x0) (.cons s' (.cons qAtom .nil)))),
      AuthCkInv S b (bumpPred (authSimPred S) c t) p.2 := by
  obtain ⟨hMap, hPres⟩ := hRoSim
  refine ⟨?_, ?_⟩
  · have hL : ∀ m : OracleComp _root_.SignalPqxdh.PrimBaseSpec (authRespAtomicTy.denote × authFixedShadowStTy.denote),
        (m >>= fun q => Prod.map (@id (authCodec S).R.denote) forgetCk <$> pure (q.1, ((s'.1.1, (s'.1.2.1, (s'.1.2.2.1, q.2.1))), q.2.2))) =
          (fun rsf => (rsf.1, (s'.1.1, (s'.1.2.1, (s'.1.2.2.1, rsf.2))))) <$> (Prod.map id forgetAuthFixedShadow <$> m) :=
      fun m => by rw [Functor.map_map, map_eq_bind_pure_comp]; rfl
    have hEq : Prod.map (@id (authCodec S).R.denote) forgetCk <$>
        (Comp.bind armRo (.ret (.pair (.fst .v0) (ckRebuildE (.fst .v2) (.snd .v0)))) :
          Comp pqAtomicOps pqAuthPrimIface [embedTy arg, authCkShadowStTy, (authCodec S).Q]
            (.prod (authCodec S).R authCkShadowStTy)).eval
        (.cons (embedVal arg x0) (.cons s' (.cons qAtom .nil))) =
        (armRo.eval (.cons (embedVal arg x0) (.cons s' (.cons qAtom .nil))) >>=
          fun q => Prod.map (@id (authCodec S).R.denote) forgetCk <$> pure (q.1, ((s'.1.1, (s'.1.2.1, (s'.1.2.2.1, q.2.1))), q.2.2))) := by
      rw [Comp.eval, map_bind]; rfl
    rw [hEq, hL, hMap, mapComp_eval_of_zero tlAuthPrim (fun _ => rfl), Functor.map_map]
    have hPE : projEnv (Γ := [authHybridStateFixedTy, arg]) (.cons (ckShadowFixed s').1 (.cons (embedVal arg x0) .nil)) =
        Env.cons (projVal authHybridStateFixedTy s'.1.2.2.2) (Env.cons x0 Env.nil) := by
      change Env.cons (projVal authHybridStateFixedTy s'.1.2.2.2) (Env.cons (projVal arg (embedVal arg x0)) Env.nil) = _
      rw [AtomicLift.projVal_embedVal]
    rw [hPE, eval_ren2_loc (hF.wk .zero) (hX.wk .zero) _ _ envLeg hRenLeg, hFhstLeg, hXLeg]; rfl
  · intro p hp; dsimp only [Comp.eval] at hp; rw [mem_support_bind_iff] at hp; rcases hp with ⟨q, hq, hp'⟩
    simp only [Expr.eval, env_get_succ, env_get_zero, Expr.v0, Expr.v2, ckRebuildE, support_pure, Set.mem_singleton_iff] at hp'
    subst hp'; exact ⟨hBump, (hPres q hq).mono hOnM hRoM hRtM⟩

private theorem eval_caseSumV {Γ : List PT} {τ₁ τ₂ τ : PT} (s : Expr pqxdhOps Γ (.sum τ₁ τ₂))
    (kl : Var (τ₁ :: Γ) τ₁ → Comp pqxdhOps pqPrimIface (τ₁ :: Γ) τ)
    (kr : Var (τ₂ :: Γ) τ₂ → Comp pqxdhOps pqPrimIface (τ₂ :: Γ) τ) (env : Env Γ) :
    (caseSumV s kl kr).eval env = match s.eval env with
      | .inl a => (kl .zero).eval (.cons a env) | .inr b => (kr .zero).eval (.cons b env) := by
  simp only [caseSumV, Comp.eval]; cases s.eval env <;> rfl

local macro "ck_rhs_simp" : tactic => `(tactic| (
  conv =>
    arg 1; rhs
    simp only [eval_caseSumV, _root_.SignalPqxdh.LegacyCosted.authCodec,
      _root_.SignalPqxdh.LegacyCosted.authQenc, authCkStep1KeyC,
      v, Expr.eval, Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero]))

private theorem dispatchAuthQ_eval_match {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {S : Setup} {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig}
    (qE : Expr pqAtomicOps Γ Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authQueryAtomicTy)
    (ρ : Env Γ) (t : AuthQuery S) (hQ : qE.eval ρ = (authCodec S).qenc t)
    (armInitPrin armCorrupt : Comp pqAtomicOps I (.nat :: Γ) out)
    (armGenSpk : Comp pqAtomicOps I (.prod .nat .nat :: Γ) out)
    (armGenOpk : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: Γ) out)
    (armSendOpk armSendNoOpk : Comp pqAtomicOps I (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authSendQAtomicTy :: Γ) out)
    (armRecvOpk armRecvNoOpk : Comp pqAtomicOps I (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authRecvQAtomicTy :: Γ) out)
    (armRo : Comp pqAtomicOps I (PB 192 :: Γ) out)
    (armRoRoot : Comp pqAtomicOps I (.prod (PB 32) (PB 32) :: Γ) out)
    (armRevealDh : Comp pqAtomicOps I (.unit :: Γ) out)
    (armRegister : Comp pqAtomicOps I (PB 32 :: Γ) out) :
    (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.dispatchAuthQ qE
      armInitPrin armCorrupt armGenSpk armGenOpk
      armSendOpk armSendNoOpk armRecvOpk armRecvNoOpk
      armRo armRoRoot armRevealDh armRegister).eval ρ =
    match (generalizing := false) t with
    | .initPrin u => armInitPrin.eval (.cons (embedVal .nat u.val) ρ)
    | .corruptIK u => armCorrupt.eval (.cons (embedVal .nat u.val) ρ)
    | .genSPK u j => armGenSpk.eval (.cons (embedVal (.prod .nat .nat) (u.val, j.val)) ρ)
    | .genOPK u j o => armGenOpk.eval (.cons (embedVal (.prod .nat (.prod .nat .nat)) (u.val, (j.val, o.val))) ρ)
    | .sendOPK u i bu m0 m1 =>
      armSendOpk.eval (.cons (embedVal sendQTy (u.val, (i.val, (_root_.SignalPqxdh.LegacyCosted.bundleV bu, (m0, m1))))) ρ)
    | .sendNoOPK u i bu m0 m1 =>
      armSendNoOpk.eval (.cons (embedVal sendQTy (u.val, (i.val, (_root_.SignalPqxdh.LegacyCosted.bundleV bu, (m0, m1))))) ρ)
    | .recvOPK k j o msg =>
      armRecvOpk.eval (.cons (embedVal recvQTy (k.val, (j.val, (o.val, _root_.SignalPqxdh.LegacyCosted.preKeyMsgV msg)))) ρ)
    | .recvNoOPK k j l msg =>
      armRecvNoOpk.eval (.cons (embedVal recvQTy (k.val, (j.val, (l.val, _root_.SignalPqxdh.LegacyCosted.preKeyMsgV msg)))) ρ)
    | .roQuery sec => armRo.eval (.cons (embedVal (B 192) sec) ρ)
    | .roRootQuery rk dh => armRoRoot.eval (.cons (embedVal (.prod (B 32) (B 32)) (rk, dh)) ρ)
    | .revealDhSecrets => armRevealDh.eval (.cons (embedVal .unit ()) ρ)
    | .registerKey sk => armRegister.eval (.cons (embedVal (B 32) sk) ρ) := by
  rw [dispatchAuthQ_eval_qenc qE ρ t hQ]
  clear hQ
  unfold dispatchAuthQEval
  cases t <;> rw [AtomicLift.authQenc_eq] <;> rfl

/-- Forgetful simulation between `prfCk1KeyKindProg` and `prfCkOldAtomicProg`. -/
theorem prfCk1KeyKindProg_forgetSim (S : Setup) (b : QueryBudget)
    (chalPair : ((.prod (PB 32) (PB 32)) : Ty pqAtomicSig).denote) :
    ForgetSim (prfCk1KeyKindProg S b) (prfCkOldAtomicProg S b)
      forgetCk (authSimPred S) (authSimBounds b) chalPair (AuthCkInv S b) := by
  let F := AuthKindFuels.ofBudget S b
  dsimp only [prfCk1KeyKindProg]
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · dsimp only [prfCkOldAtomicProg, AtomicLift.liftAuth1Stage, prfCkRedProg1Key, prfCkKindInitC, Comp.eval]
      rw [map_bind]
      conv_rhs => rw [← bind_pure ((mapComp tlAuthPrim (prfCkInitDslK S b.q_total)).eval (.cons chalPair .nil))]
      refine OracleComp.bind_congr_of_forall_mem_support _ fun _ _ => ?_
      simp only [map_pure, Expr.eval, env_get_zero, Expr.v0, forgetCk, Prod.map]
    · dsimp only [prfCkKindInitC, Comp.eval]; intro as' has'
      rw [mem_support_bind_iff] at has'; rcases has' with ⟨p, hp, has'⟩
      obtain ⟨x, hx, rfl⟩ := mem_support_mapComp_of_zero tlAuthPrim (fun _ => rfl) (prfCkInitDslK S b.q_total) (.cons chalPair .nil) hp
      simp only [Expr.eval, env_get_zero, Expr.v0, support_pure, Set.mem_singleton_iff] at has'; subst has'
      dsimp only [prfCkInitDslK, bindV, Comp.eval] at hx
      rw [mem_support_bind_iff] at hx; rcases hx with ⟨_, -, hx⟩
      rw [mem_support_bind_iff] at hx; rcases hx with ⟨_, -, hx⟩
      simp only [support_pure, Set.mem_singleton_iff] at hx
      have hRoEmpty : atomRoCache (ckShadowFixed ((embedVal (.prod .unit prfCkStTy) x).2,
          emptyRoBothAvlE.eval (.cons (embedVal (.prod .unit prfCkStTy) x) (.cons chalPair .nil)))).1.1.1 = [] := by
        change atomRoCache (embedVal authStateTy x.2.2.2.2.1.1) = []; rw [atomRoCache_embedVal, hx]; rfl
      have hRtEmpty : atomRootRoCache (ckShadowFixed ((embedVal (.prod .unit prfCkStTy) x).2,
          emptyRoBothAvlE.eval (.cons (embedVal (.prod .unit prfCkStTy) x) (.cons chalPair .nil)))).1.1.1 = [] := by
        change atomRootRoCache (embedVal authStateTy x.2.2.2.2.1.1) = []; rw [atomRootRoCache_embedVal, hx]; rfl
      refine ⟨AuthCounterInv.zero b, (AuthFixedAtomOnlineBounded.iff_embedVal x.2.2.2.2).mpr ?_,
        by rw [hRoEmpty]; exact Nat.zero_le _, by rw [hRtEmpty]; exact Nat.zero_le _,
        emptyRoBothAvlE_roBothShadowRel F.K_cap _ _ hRoEmpty hRtEmpty⟩
      rw [hx]; exact ⟨⟨by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by rfl⟩,
        by rfl, by rfl, by rfl, by rfl⟩
  · intro c s' t _ hroom hInv
    let s0 := projVal prfCkStTy s'.1
    have hs1 : s'.1 = embedVal prfCkStTy s0 := (AtomicLift.embedVal_projVal _ s'.1).symm
    have hSh1 : (ckShadowFixed s').1 = embedVal authHybridStateFixedTy s0.2.2.2 := by dsimp only [ckShadowFixed]; rw [hs1]; rfl
    have hShSt : (ckShadowFixed s').1.1.1 = embedVal authStateTy s0.2.2.2.1.1 := congrArg (fun x => x.1.1) hSh1
    have hValOn : AuthFixedValOnlineBounded (c 0) s0.2.2.2 := (AuthFixedAtomOnlineBounded.iff_embedVal s0.2.2.2).mp (hSh1 ▸ hInv.shadow_ok.online_le)
    have hRoLen : (valRoCache s0.2.2.2.1.1).length ≤ c 0 + c 1 := by rw [← atomRoCache_embedVal, ← hShSt]; exact hInv.shadow_ok.ro_len_le
    have hRtLen : (valRootRoCache s0.2.2.2.1.1).length ≤ c 0 + c 2 := by rw [← atomRootRoCache_embedVal, ← hShSt]; exact hInv.shadow_ok.root_len_le
    have hTotOld : c 0 ≤ b.q_total := Nat.le_trans hInv.counter_inv.on_le (Nat.min_le_right _ _)
    have hRoTotOld : c 0 + c 1 ≤ b.q_total := by have := hInv.counter_inv.sum_eq; have := hInv.counter_inv.tot_le; omega
    have hRtTotOld : c 0 + c 2 ≤ b.q_total := by have := hInv.counter_inv.sum_eq; have := hInv.counter_inv.tot_le; omega
    let q0 : authQueryTy.denote := (_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc t
    have hRhs : (prfCkOldAtomicProg S b).handle.eval (.cons (forgetCk s') (.cons ((authCodec S).qenc t) .nil)) =
          (fun r : RSF.denote => (embedVal authRespTy r.1, (s'.1.1, (s'.1.2.1, (s'.1.2.2.1, embedVal authHybridStateFixedTy r.2))))) <$>
          (authCkStep1KeyC S b.q_total
            (Γ₁ := [.nat, .bool, prfCkStTy, prfCkStTy, authQueryTy])
            (Γ₂ := [.prod (B 32) (B 32), .nat, .bool, prfCkStTy, prfCkStTy, authQueryTy])
            (Γ₃ := [authHybridStateFixedTy, .prod (B 32) (B 32), .nat, .bool, prfCkStTy, prfCkStTy, authQueryTy])
            (Γ₄ := [prfCkStTy, authQueryTy]) .zero .zero .zero (.succ .zero)).eval
            (.cons s0.2.2.2 (.cons s0.2.2.1 (.cons s0.2.1 (.cons s0.1 (.cons s0 (.cons s0 (.cons q0 .nil))))))) := by
      dsimp only [prfCkOldAtomicProg, AtomicLift.liftAuth1Stage, forgetCk, prfCkRedProg1Key]; rw [hs1]
      refine (liftAuthHandle_eval tlAuthPrim S (fun _ => rfl) (prfCkHandle1KeyDsl S b.q_total) s0 t).trans ?_
      dsimp only [q0, prfCkHandle1KeyDsl, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ckSecb,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ckIdx, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ckChal,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ckFhst, letV, bindV, v, Ext.step_wk, Ext.refl_wk]
      iterate 5 rw [eval_letC]
      dsimp only [Comp.eval]; rw [map_eq_bind_pure_comp, bind_assoc]; symm; rw [map_eq_bind_pure_comp]
      refine OracleComp.bind_congr_of_forall_mem_support _ fun _ _ => ?_
      simp only [pure_bind, Function.comp_def, Expr.eval, env_get_succ, env_get_zero, embedVal]
    rw [hRhs]; dsimp only [q0, prfCkKindHandleC, prfCkOldAtomicProg, AtomicLift.liftAuth1Stage, prfCkRedProg1Key]
    rw [dispatchAuthQ_eval_match (Γ := [.prod (embedTy prfCkStTy) roBothAvlTy, (authCodec S).Q])
      (.var (.succ .zero)) (.cons s' (.cons ((authCodec S).qenc t) .nil)) t rfl]
    have hBump := AuthCounterInv.bump t hInv.counter_inv hroom
    have hOnStep := fun h0 => AuthCounterInv.online_step_bounds hInv.counter_inv h0 hroom
    have hRoStep := fun h1 => AuthCounterInv.ro_step_bounds hInv.counter_inv h1 hroom
    have hRtStep := fun h2 => AuthCounterInv.roRoot_step_bounds hInv.counter_inv h2 hroom
    have hBGe : ∀ j, c j ≤ bumpPred (authSimPred S) c t j := fun j => by dsimp only [bumpPred]; split_ifs <;> omega
    cases t with
    | initPrin u =>
      dsimp only []
      obtain ⟨hOn, _, _, _⟩ := hOnStep trivial
      ck_rhs_simp
      with_reducible
        refine ckBaseArmC_sim S b
          (fun fhst x => initPrin1KeyFixedKB (AuthKindFuels.ofBudget S b) fhst x)
          (fun fhst x => initPrin1KeyFixedB b.q_total fhst x)
          _ c _ s' _ u.val (nOn' := c 0 + 1) (nRo' := c 0 + c 1) (nRoot' := c 0 + c 2)
          hBump (by simp [bumpPred, authSimPred, _root_.SignalPqxdh.isAuthOnlineQuery])
          (by have := hBGe 0; have := hBGe 1; omega) (by have := hBGe 0; have := hBGe 2; omega) ?_ ?_ ?_ ?_ ?_
      · rfl
      · rfl
      · rfl
      · rfl
      · have hSim := initPrinFixedShadowB_sim tlAuthPrim id (fun _ _ _ h => h) (fun _ _ y hy => ⟨y, hy, rfl⟩) S b (ckShadowFixed s') u.val hInv.shadow_ok hOn
        dsimp only [id, ckShadowFixed] at hSim; dsimp only [embedVal]; with_reducible exact hSim
    | corruptIK u =>
      dsimp only []
      obtain ⟨hOn, _, _, _⟩ := hOnStep trivial
      ck_rhs_simp
      with_reducible
        refine ckBaseArmC_sim S b
          (fun fhst x => corruptFixedKB (AuthKindFuels.ofBudget S b) fhst x)
          (fun fhst x => corruptFixedB b.q_total fhst x)
          _ c _ s' _ u.val (nOn' := c 0 + 1) (nRo' := c 0 + c 1) (nRoot' := c 0 + c 2)
          hBump (by simp [bumpPred, authSimPred, _root_.SignalPqxdh.isAuthOnlineQuery])
          (by have := hBGe 0; have := hBGe 1; omega) (by have := hBGe 0; have := hBGe 2; omega) ?_ ?_ ?_ ?_ ?_
      · rfl
      · rfl
      · rfl
      · rfl
      · have hSim := corruptFixedShadowB_sim tlAuthPrim id (fun _ _ _ h => h) (fun _ _ y hy => ⟨y, hy, rfl⟩) S b (ckShadowFixed s') u.val hInv.shadow_ok hOn
        dsimp only [id, ckShadowFixed] at hSim; dsimp only [embedVal]; with_reducible exact hSim
    | genSPK u j =>
      dsimp only []
      obtain ⟨hOn, _, _, _⟩ := hOnStep trivial
      ck_rhs_simp
      with_reducible
        refine ckBaseArmC_sim S b
          (fun fhst x => genSpkFixedKB (AuthKindFuels.ofBudget S b) fhst x)
          (fun fhst x => genSpkFixedB b.q_total fhst x)
          _ c _ s' _ (u.val, j.val) (nOn' := c 0 + 1) (nRo' := c 0 + c 1) (nRoot' := c 0 + c 2)
          hBump (by simp [bumpPred, authSimPred, _root_.SignalPqxdh.isAuthOnlineQuery])
          (by have := hBGe 0; have := hBGe 1; omega) (by have := hBGe 0; have := hBGe 2; omega) ?_ ?_ ?_ ?_ ?_
      · rfl
      · rfl
      · rfl
      · rfl
      · have hSim := genSpkFixedShadowB_sim tlAuthPrim id (fun _ _ _ h => h) (fun _ _ y hy => ⟨y, hy, rfl⟩) S b (ckShadowFixed s') (u.val, j.val) hInv.shadow_ok hOn
        dsimp only [id, ckShadowFixed] at hSim; dsimp only [embedVal]; with_reducible exact hSim
    | genOPK u j k =>
      dsimp only []
      obtain ⟨hOn, _, _, _⟩ := hOnStep trivial
      ck_rhs_simp
      with_reducible
        refine ckBaseArmC_sim S b
          (fun fhst x => genOpkFixedKB (AuthKindFuels.ofBudget S b) fhst x)
          (fun fhst x => genOpkFixedB b.q_total fhst x)
          _ c _ s' _ (u.val, (j.val, k.val)) (nOn' := c 0 + 1) (nRo' := c 0 + c 1) (nRoot' := c 0 + c 2)
          hBump (by simp [bumpPred, authSimPred, _root_.SignalPqxdh.isAuthOnlineQuery])
          (by have := hBGe 0; have := hBGe 1; omega) (by have := hBGe 0; have := hBGe 2; omega) ?_ ?_ ?_ ?_ ?_
      · rfl
      · rfl
      · rfl
      · rfl
      · have hSim := genOpkFixedShadowB_sim tlAuthPrim id (fun _ _ _ h => h) (fun _ _ y hy => ⟨y, hy, rfl⟩) S b (ckShadowFixed s') (u.val, (j.val, k.val)) hInv.shadow_ok hOn
        dsimp only [id, ckShadowFixed] at hSim; dsimp only [embedVal]; with_reducible exact hSim
    | sendOPK u i bu m0 m1 =>
      dsimp only []
      obtain ⟨hOn, hRoK, hRtK, hCap⟩ := hOnStep trivial
      ck_rhs_simp
      (with_reducible
        refine ckSendArm_sim S b true _ c _ s' _ _ rfl hBump
          (by simp [bumpPred, authSimPred, _root_.SignalPqxdh.isAuthOnlineQuery])
          (by have := hBGe 1; simp [bumpPred, authSimPred, _root_.SignalPqxdh.isAuthOnlineQuery]; omega)
          (by have := hBGe 2; simp [bumpPred, authSimPred, _root_.SignalPqxdh.isAuthOnlineQuery]; omega)
          hInv.shadow_ok (Nat.le_trans (by omega) hCap) (Nat.le_trans (by omega) hCap)
          hValOn (Nat.le_of_succ_le hOn) hTotOld (Nat.le_trans hRoLen (by omega)) (Nat.le_trans hRoLen hRoTotOld)
          (Nat.le_trans hRtLen (by omega)) (Nat.le_trans hRtLen hRtTotOld) ?_ ?_ ?_ ?_) <;>
        (simp only [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, s0])
    | sendNoOPK u i bu m0 m1 =>
      dsimp only []
      obtain ⟨hOn, hRoK, hRtK, hCap⟩ := hOnStep trivial
      ck_rhs_simp
      (with_reducible
        refine ckSendArm_sim S b false _ c _ s' _ _ rfl hBump
          (by simp [bumpPred, authSimPred, _root_.SignalPqxdh.isAuthOnlineQuery])
          (by have := hBGe 1; simp [bumpPred, authSimPred, _root_.SignalPqxdh.isAuthOnlineQuery]; omega)
          (by have := hBGe 2; simp [bumpPred, authSimPred, _root_.SignalPqxdh.isAuthOnlineQuery]; omega)
          hInv.shadow_ok (Nat.le_trans (by omega) hCap) (Nat.le_trans (by omega) hCap)
          hValOn (Nat.le_of_succ_le hOn) hTotOld (Nat.le_trans hRoLen (by omega)) (Nat.le_trans hRoLen hRoTotOld)
          (Nat.le_trans hRtLen (by omega)) (Nat.le_trans hRtLen hRtTotOld) ?_ ?_ ?_ ?_) <;>
        (simp only [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, s0])
    | recvOPK u i o msg =>
      dsimp only []
      obtain ⟨hOn, hRoK, hRtK, hCap⟩ := hOnStep trivial
      ck_rhs_simp
      (with_reducible
        refine ckRecvArm_sim S b true _ c _ s' _ _ rfl hBump
          (by simp [bumpPred, authSimPred, _root_.SignalPqxdh.isAuthOnlineQuery])
          (by have := hBGe 1; simp [bumpPred, authSimPred, _root_.SignalPqxdh.isAuthOnlineQuery]; omega)
          (by have := hBGe 2; simp [bumpPred, authSimPred, _root_.SignalPqxdh.isAuthOnlineQuery]; omega)
          hInv.shadow_ok (Nat.le_trans (by omega) hCap) (Nat.le_trans (by omega) hCap)
          hValOn (Nat.le_of_succ_le hOn) hTotOld (Nat.le_trans hRoLen (by omega)) (Nat.le_trans hRoLen hRoTotOld)
          (Nat.le_trans hRtLen (by omega)) (Nat.le_trans hRtLen hRtTotOld) ?_ ?_ ?_ ?_) <;>
        (simp only [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, s0])
    | recvNoOPK u i o msg =>
      dsimp only []
      obtain ⟨hOn, hRoK, hRtK, hCap⟩ := hOnStep trivial
      ck_rhs_simp
      (with_reducible
        refine ckRecvArm_sim S b false _ c _ s' _ _ rfl hBump
          (by simp [bumpPred, authSimPred, _root_.SignalPqxdh.isAuthOnlineQuery])
          (by have := hBGe 1; simp [bumpPred, authSimPred, _root_.SignalPqxdh.isAuthOnlineQuery]; omega)
          (by have := hBGe 2; simp [bumpPred, authSimPred, _root_.SignalPqxdh.isAuthOnlineQuery]; omega)
          hInv.shadow_ok (Nat.le_trans (by omega) hCap) (Nat.le_trans (by omega) hCap)
          hValOn (Nat.le_of_succ_le hOn) hTotOld (Nat.le_trans hRoLen (by omega)) (Nat.le_trans hRoLen hRoTotOld)
          (Nat.le_trans hRtLen (by omega)) (Nat.le_trans hRtLen hRtTotOld) ?_ ?_ ?_ ?_) <;>
        (simp only [Ext.step_wk, Ext.refl_wk, env_get_succ, env_get_zero, s0])
    | roQuery sec =>
      dsimp only []
      obtain ⟨hRoK, hRoOld, _⟩ := hRoStep trivial
      ck_rhs_simp
      with_reducible
        refine ckRoArm_sim S b _ (fun fhst x => roFixedB b.q_total fhst x) _ c _ s' _ sec
          (nOn' := c 0) (nRo' := c 0 + c 1 + 1) (nRoot' := c 0 + c 2) hBump (hBGe 0)
          (by simp [bumpPred, authSimPred, _root_.SignalPqxdh.isAuthOnlineQuery, _root_.SignalPqxdh.isAuthRoQuery])
          (by have := hBGe 0; have := hBGe 2; omega) ?_ ?_ ?_ ?_
      · rfl
      · rfl
      · rfl
      · dsimp only [embedVal]
        have hRoSim := roFixedShadowArmC_sim_prim S b (.pair (.snd (.snd (.snd (.fst .v1)))) (.snd .v1)) .v0
          (.cons sec (.cons s' (.cons ((authCodec S).qenc (.roQuery sec)) .nil))) (ckShadowFixed s') sec rfl rfl
          hInv.shadow_ok (by omega) (by omega)
        dsimp only at hRoSim; with_reducible exact hRoSim
    | roRootQuery rk dh =>
      dsimp only []
      obtain ⟨hRtK, hRtOld, _⟩ := hRtStep trivial
      ck_rhs_simp
      with_reducible
        refine ckRoArm_sim S b _ (fun fhst x => roRootFixedB b.q_total fhst x) _ c _ s' _ (rk, dh)
          (nOn' := c 0) (nRo' := c 0 + c 1) (nRoot' := c 0 + c 2 + 1) hBump (hBGe 0)
          (by have := hBGe 0; have := hBGe 1; omega)
          (by simp [bumpPred, authSimPred, _root_.SignalPqxdh.isAuthOnlineQuery, _root_.SignalPqxdh.isAuthRoRootQuery]) ?_ ?_ ?_ ?_
      · rfl
      · rfl
      · rfl
      · dsimp only [embedVal]
        have hRoSim := roRootFixedShadowArmC_sim_prim S b (.pair (.snd (.snd (.snd (.fst .v1)))) (.snd .v1)) .v0
          (.cons (rk, dh) (.cons s' (.cons ((authCodec S).qenc (.roRootQuery rk dh)) .nil))) (ckShadowFixed s') (rk, dh) rfl rfl
          hInv.shadow_ok (by omega) (by omega)
        dsimp only at hRoSim; with_reducible exact hRoSim
    | revealDhSecrets =>
      dsimp only [_root_.SignalPqxdh.LegacyCosted.authCodec, _root_.SignalPqxdh.LegacyCosted.authQenc,
        authCkStep1KeyC, caseSumV, v, Comp.eval, Expr.eval, Ext.step_wk, Ext.refl_wk, Expr.v1,
        aNoneAtomicE, aNone, map_pure, forgetCk, Prod.map]
      simp only [env_get_succ, env_get_zero, map_pure]
      refine ⟨by simp only [Prod.map, forgetCk, hs1, embedVal]; rfl, fun p hp => ?_⟩
      rw [support_pure, Set.mem_singleton_iff] at hp; subst hp
      exact ⟨hBump, hInv.shadow_ok.mono (hBGe 0) (by have := hBGe 0; have := hBGe 1; omega) (by have := hBGe 0; have := hBGe 2; omega)⟩
    | registerKey sk =>
      dsimp only []
      ck_rhs_simp
      with_reducible
        refine ckBaseArmC_sim S b (fun fhst x => registerFixedKB fhst x) (fun fhst x => registerFixedB fhst x)
          _ c _ s' _ sk (nOn' := c 0 + 1) (nRo' := c 0 + c 1) (nRoot' := c 0 + c 2)
          hBump (by simp [bumpPred, authSimPred, _root_.SignalPqxdh.isAuthOnlineQuery])
          (by have := hBGe 0; have := hBGe 1; omega) (by have := hBGe 0; have := hBGe 2; omega) ?_ ?_ ?_ ?_ ?_
      · rfl
      · rfl
      · rfl
      · rfl
      · have hReg := registerFixedShadowB_sim tlAuthPrim id (fun _ _ y hy => ⟨y, hy, rfl⟩) S b (ckShadowFixed s') sk hInv.shadow_ok
        dsimp only [id, ckShadowFixed] at hReg; dsimp only [embedVal]; exact ⟨rfl, by with_reducible exact hReg⟩
  · dsimp only [prfCkOldAtomicProg, AtomicLift.liftAuth1Stage, forgetCk, prfCkRedProg1Key, prfCkKindFinishC, Comp.eval]
    intro c s' bOut _ hInv; simp only [Expr.eval, env_get_zero, Expr.v0, pure_bind]
    let ρf : Env (embedCtx [prfCkStTy, .bool]) := .cons s'.1 (.cons bOut .nil)
    rw [compRename_eval (mapComp tlAuthPrim (prfCkFinishDsl S (AuthKindFuels.ofBudget S b).K_on)) dropShadow1 ρf
      (.cons s'.1 (.cons s' (.cons bOut .nil))) (fun | .zero | .succ .zero => rfl | .succ (.succ v) => nomatch v)]
    refine mapComp_congr_of_zero tlAuthPrim (fun _ => rfl) _ _ ρf ?_
    dsimp only [ρf, embedCtx, projEnv, prfCkFinishDsl, letV]; iterate 3 rw [eval_letC]
    simp only [Expr.eval, env_get_succ, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ckSecb,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ckFhst, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsfHybrid]
    let s0 := projVal prfCkStTy s'.1
    have hSh1 : (ckShadowFixed s').1 = embedVal authHybridStateFixedTy s0.2.2.2 := by
      dsimp only [ckShadowFixed]; rw [← AtomicLift.embedVal_projVal prfCkStTy s'.1]; rfl
    have hValOn : AuthFixedValOnlineBounded (c 0) s0.2.2.2 := (AuthFixedAtomOnlineBounded.iff_embedVal s0.2.2.2).mp (hSh1 ▸ hInv.shadow_ok.online_le)
    have hOnK : c 0 ≤ (AuthKindFuels.ofBudget S b).K_on := by have := hInv.counter_inv.on_le; dsimp only [AuthKindFuels.ofBudget]; omega
    exact Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimArms.finalizeAuthFixedKDsl_fuel_eq
      S b _ _ _ _ hValOn.base_le hValOn.initKemRecs_le hValOn.recvKemRecs_le hValOn.idealSessions_le hOnK

/-- Forgetful simulation between `prfMsgKeys1KeyKindProg` and `prfMkOldAtomicProg`. -/
theorem prfMsgKeys1KeyKindProg_forgetSim (S : Setup) (b : QueryBudget) (x : Unit) :
    ForgetSim (prfMsgKeys1KeyKindProg S b) (prfMkOldAtomicProg S b)
      forgetMk (authSimPred S) (authSimBounds b) x (AuthMkInv S b) := by
  exact _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimPrfMk.prfMsgKeys1KeyKindProg_forgetSim S b x

/-- Forgetful simulation between `prfHmac1KeyKindProg` and `prfHmacOldAtomicProg`. -/
theorem prfHmac1KeyKindProg_forgetSim (S : Setup) (b : QueryBudget) (x : Unit) :
    ForgetSim (prfHmac1KeyKindProg S b) (prfHmacOldAtomicProg S b)
      forgetHm (authSimPred S) (authSimBounds b) x (AuthHmInv S b) := by
  exact _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimPrfInt.prfHmac1KeyKindProg_forgetSim S b x

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimPrf
