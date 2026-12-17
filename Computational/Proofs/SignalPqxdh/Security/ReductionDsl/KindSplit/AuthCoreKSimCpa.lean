/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.StepSimTwoStage -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArms -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoCacheRefine
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimRo
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimArms
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimArmsFixed
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimPrfBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimCpaBase
import Computational.Proofs.GameHop.Swap
import Computational.Proofs.ReductionDsl.AtomicSizeHonest
import Computational.Proofs.SignalPqxdh.Security.AuthHopInterface
import Computational.Proofs.SignalPqxdh.Security.AuthSubHops1to3
import Computational.Proofs.SignalPqxdh.Security.AuthSubHops1to3C
import Computational.Proofs.SignalPqxdh.Security.AuthSubHops4to5
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthAeadCpaProofs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthAeadCpaSend
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeShCrProofs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfHmacMu
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfHmacProofs

/-!
# Two-Stage Forgetful Simulation for `AuthAeadCpa`

Proves `TwoStageForgetSim` between the kind-split shadow-indexed `aeadCpa1KeyKindProg` and the
reference atomic reduction `aeadCpaOldAtomicProg`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimCpa

open OracleSpec OracleComp
open _root_.SignalPqxdh (Setup QueryBudget AuthQuery PrimBaseSpec authMaxMsgLen authMaxWireLen authMaxAdLen)
open _root_.ReductionDsl (Ty Var Env Expr Comp Iface pqAtomicSig pqAtomicOps PB)
open Computational.Proofs.ReductionDsl.StepSim (bumpPred)
open Computational.Proofs.ReductionDsl.StepSimTwoStage (TwoStageForgetSim forgetPreOut)
open Computational.Proofs.SignalPqxdh.AtomicLift (
  embedTy embedVal projVal embedCtx embedEnv mapComp liftAuthHandle_eval aiAuthPrim tlAuthPrim
  embedVal_projVal projVal_embedVal compRename compRename_eval exprRename_eval authQenc_eq liftAuth2Stage liftAuthHandle
)
open _root_.SignalPqxdh.Costed (authCodec pqAuthPrimIface)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface B bundleV preKeyMsgV)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (
  authStateTy Ext authHybridStateFixedTy
  initPrin1KeyFixedB corruptFixedB genSpkFixedB genOpkFixedB roFixedB roRootFixedB registerFixedB
  v ahsfHybrid ahsBase ahsInitKemRecs ahsRecvKemRecs ahsIdealSessions ahsfMkSaltCache
  asSecb asHasWonAuth asPrincipals asSpkBundles asOpkEntries asSessions asUsedSendSessions
  asUsedRecvOPK asUsedRecvNoOPK asUsedKyberTriples asSentOPKEvents asSentNoOPKEvents
  asRecvdOPKEvents asRecvdNoOPKEvents asRoCache asRootRoCache asAdvKeys
  stUpd stMk eMap sendQTy recvQTy authRespTy letV bindV caseSumV RSF aNone authQueryTy
)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthAead (
  cpaStTy cpaPayloadTy cpaPreTy cpaChOutTy cpaSlotSendResTy
  cpaInitC cpaResumeC cpaRecvC cpaSendSlotB cpaFinishC cpaDefaultChC
  cpaStep1KeyC cpaPost1KeyC cpaPre1KeyC cpaNonSendSlot1KeyC wrapCpaSlot aeadCpaRedProg1Key getDBytes
)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  AuthKindFuels roBothAvlTy authFixedShadowStTy forgetAuthFixedShadow
  initPrin1KeyFixedKB corruptFixedKB genSpkFixedKB genOpkFixedKB registerFixedKB
  authSendQAtomicTy authRecvQAtomicTy authRespAtomicTy authFixedAtomicTy aNoneAtomicE
  liftExpr1 fixedRoCacheE fixedRootRoCacheE syncRoBothC syncFixedShadowRespC
  roFixedShadowArmC roRootFixedShadowArmC
)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArms (
  aeadCpa1KeyKindProg liftAuthPrim1 cpaBaseArmC cpaRecvArmC cpaRebuildE
  cpaKindInitC cpaKindChDoneC cpaKindResumeC cpaKindFinishC cpaKindHandlePostC cpaKindHandlePreC dropShadow1
)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase (
  authSimPred authSimBounds AuthCounterInv AuthBaseValOnlineBounded
  AuthFixedValOnlineBounded AuthFixedAtomOnlineBounded valRoCache valRootRoCache
  atomRoCache atomRootRoCache CacheStepAtMostOne authCpaShadowStTy forgetCpa
  aeadCpaOldAtomicProg AuthFixedShadowAt cpaShadowFixed cpaPayloadRoCache cpaPayloadRootRoCache
  CpaPausePayloadOk AuthCpaInv AuthCpaPauseInv dispatchAuthQEval dispatchAuthQ_eval_qenc
)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimCpaBase (
  projEnv embedEnv_projEnv tlAuthPrim_unsupported_zero mapComp_tlAuthPrim_eval_embed
  mapComp_tlAuthPrim_congr mem_support_mapComp_tlAuthPrim
  atomRoCache_embedVal atomRootRoCache_embedVal cpaPayloadRoCache_embedVal cpaPayloadRootRoCache_embedVal
  prf_letV_eval prf_bindV_eval prf_eFind_eq prf_eAny_eq prf_eMap_eq prf_findMV_min_eq
  prf_letV_congr prf_letV_congr_eq prf_bindV_congr prf_ite_congr prf_caseOptV_congr prf_caseSumV_congr
  findHonestC_prf_fuel_eq koskSenderOkC_fuel_eq hkdfRoC_fuel_eq hkdfRoC_step rootRoC_fuel_eq rootRoC_step
  support_prf_letV support_prf_bindV support_prf_bindV_any support_prf_ite support_prf_caseOptV
  support_prf_caseSumV support_prf_ret ext_step_wk ext_refl_wk env_get_succ env_get_zero
  cpaInitC_preserves finishCpaC_preserves cpaSendSlotKB_fuel_eq CpaSendSlotPost cpaSendSlotB_preserves
)

private abbrev PT := Ty pqSig
private abbrev AT := Ty pqAtomicSig
private abbrev E := Expr pqxdhOps
private abbrev CP := Comp pqxdhOps pqPrimIface
private abbrev CA := Comp pqAtomicOps pqAuthPrimIface
private abbrev FHT := authHybridStateFixedTy
private abbrev CSS := authCpaShadowStTy

private abbrev step2 {arg out : PT}
    (f : ∀ {Γ₁ Γ₂ Δ : List PT}, Var Γ₁ FHT → Var Γ₂ arg → [Ext Γ₁ Δ] → [Ext Γ₂ Δ] → CP Δ out) :
    CP [FHT, arg] out := f (Γ₁ := [FHT, arg]) (Γ₂ := [arg]) (Δ := [FHT, arg]) .zero .zero

private abbrev cpaSendSlotB0 (S : Setup) (K : ℕ) (opk allowPause : Bool) :
    CP [.nat, .nat, FHT, sendQTy] cpaSlotSendResTy :=
  cpaSendSlotB S K opk allowPause (Γ₁ := [.nat, .nat, FHT, sendQTy]) (Γ₂ := [.nat, FHT, sendQTy])
    (Γ₃ := [FHT, sendQTy]) (Γ₄ := [sendQTy]) (Δ := [.nat, .nat, FHT, sendQTy]) .zero .zero .zero .zero

private abbrev cpaSendSlotKB0 (S : Setup) (K_on K_ro : ℕ) (opk allowPause : Bool) :
    CP [.nat, .nat, FHT, sendQTy] cpaSlotSendResTy :=
  AuthCoreKArms.cpaSendSlotKB S K_on K_ro opk allowPause (Γ₁ := [.nat, .nat, FHT, sendQTy])
    (Γ₂ := [.nat, FHT, sendQTy]) (Γ₃ := [FHT, sendQTy]) (Γ₄ := [sendQTy]) (Δ := [.nat, .nat, FHT, sendQTy])
    .zero .zero .zero .zero

local macro "cpa_env" : tactic =>
  `(tactic| simp only [v, ahsfHybrid, ahsBase, ahsInitKemRecs, ahsRecvKemRecs, ahsIdealSessions,
    ahsfMkSaltCache, asPrincipals, asSpkBundles, asOpkEntries, asUsedKyberTriples, asRoCache,
    asRootRoCache, valRoCache, valRootRoCache, Expr.eval, ext_step_wk, ext_refl_wk, env_get_succ, env_get_zero])

local macro "cpa_env" "at" h:ident : tactic =>
  `(tactic| simp only [v, ahsfHybrid, ahsBase, ahsInitKemRecs, ahsRecvKemRecs, ahsIdealSessions,
    ahsfMkSaltCache, asPrincipals, asSpkBundles, asOpkEntries, asUsedKyberTriples, asRoCache,
    asRootRoCache, valRoCache, valRootRoCache, Expr.eval, ext_step_wk, ext_refl_wk, env_get_succ, env_get_zero] at $h:ident)

private theorem cpa_pauseInv_of_online {S : Setup} {b : QueryBudget} {c : Fin 4 → ℕ}
    {t : AuthQuery S} {p' : (embedTy cpaPayloadTy).denote} {s' s'₁ : CSS.denote}
    (hInv : AuthCpaInv S b c s') (hShEq : cpaShadowFixed s'₁ = cpaShadowFixed s')
    (hOn : authSimPred S 0 t) (hNotRo : ¬ authSimPred S 1 t) (hNotRt : ¬ authSimPred S 2 t)
    (hroom : ∀ j : Fin 4, authSimPred S j t → c j + 1 ≤ authSimBounds b j)
    (hPay : CpaPausePayloadOk (c 0) (c 1) (c 2) p' s'₁) :
    AuthCpaPauseInv S b (bumpPred (authSimPred S) c t) p' s'₁ := by
  have hc0 : bumpPred (authSimPred S) c t 0 = c 0 + 1 := by simp [bumpPred, hOn]
  have hc1 : bumpPred (authSimPred S) c t 1 = c 1 := by simp [bumpPred, hNotRo]
  have hc2 : bumpPred (authSimPred S) c t 2 = c 2 := by simp [bumpPred, hNotRt]
  refine ⟨hInv.counter_inv.bump t hroom,
      by omega, ?_, by rw [show bumpPred (authSimPred S) c t 0 - 1 = c 0 by omega, hc1, hc2]; exact hPay⟩
  rw [show bumpPred (authSimPred S) c t 0 - 1 = c 0 by omega, hc1, hc2]
  rw [hShEq]; exact hInv.shadow_ok

set_option linter.unusedSimpArgs false in
private theorem cpaRecvKC_fuel_eq (S : Setup) (K_on K_ro Q : ℕ) {n : ℕ} (opk : Bool) {Γ₁ Γ₂ Δ : List PT}
    (fhst : Var Γ₁ FHT) (x : Var Γ₂ recvQTy) [h₁ : Ext Γ₁ Δ] [Ext Γ₂ Δ] (env : Env Δ)
    (hb : AuthFixedValOnlineBounded n (env.get (h₁.wk fhst))) (hOn : n ≤ K_on) (hOnQ : K_on ≤ Q)
    (hRo : (valRoCache (env.get (h₁.wk fhst)).1.1).length ≤ K_ro)
    (hRt : (valRootRoCache (env.get (h₁.wk fhst)).1.1).length ≤ K_ro) (hRoQ : K_ro ≤ Q) :
    (AuthCoreKArms.cpaRecvKC S K_on K_ro opk fhst x).eval env = (cpaRecvC S Q opk fhst x).eval env := by
  unfold AuthCoreKArms.cpaRecvKC AuthCoreKArmsBase.cpaRecvKC cpaRecvC
  refine prf_letV_congr_eq rfl fun hstVal hhst => prf_letV_congr_eq rfl fun stVal hst => ?_
  have hhst₀ : hstVal = (env.get (h₁.wk fhst)).1 := by cpa_env at hhst; exact hhst
  have hst₀ : stVal = (env.get (h₁.wk fhst)).1.1 := by rw [hhst₀] at hst; cpa_env at hst; exact hst
  have hb_st : AuthBaseValOnlineBounded n stVal := hst₀ ▸ hb.base_le
  have hRo_st : (valRoCache stVal).length ≤ K_ro := hst₀ ▸ hRo
  have hRt_st : (valRootRoCache stVal).length ≤ K_ro := hst₀ ▸ hRt
  have hPrinOn : stVal.2.2.1.length ≤ K_on := Nat.le_trans hb_st.principals_le hOn
  have hSpkOn : stVal.2.2.2.1.length ≤ K_on := Nat.le_trans hb_st.spkBundles_le hOn
  have hOpkOn : stVal.2.2.2.2.1.length ≤ K_on := Nat.le_trans hb_st.opkEntries_le hOn
  iterate 5 refine prf_letV_congr rfl fun _ => ?_
  refine prf_ite_congr rfl rfl (prf_ite_congr ?_ rfl ?_)
  · cases opk
    · have hL := Nat.le_trans hb_st.usedRecvNoOPK_le hOn; exact prf_eAny_eq K_on Q _ _ _ hL (Nat.le_trans hL hOnQ)
    · have hL := Nat.le_trans hb_st.usedRecvOPK_le hOn; exact prf_eAny_eq K_on Q _ _ _ hL (Nat.le_trans hL hOnQ)
  refine prf_bindV_congr (koskSenderOkC_fuel_eq S K_on Q _ _ _ (by cpa_env; exact hb_st) hOn hOnQ) fun _ =>
    prf_ite_congr rfl rfl
      (prf_caseOptV_congr (prf_eFind_eq K_on Q _ _ _ (by cpa_env; exact hPrinOn)
          (by cpa_env; exact Nat.le_trans hPrinOn hOnQ)) rfl fun _ =>
       prf_caseOptV_congr (prf_eFind_eq K_on Q _ _ _ (by cpa_env; exact hSpkOn)
           (by cpa_env; exact Nat.le_trans hSpkOn hOnQ)) rfl fun _ =>
       prf_letV_congr rfl fun _ => prf_letV_congr rfl fun _ => prf_bindV_congr ?_ fun _ => ?_)
  · cases opk
    · rfl
    · simp only [↓reduceIte]
      exact prf_caseOptV_congr (prf_eFind_eq K_on Q _ _ _ (by cpa_env; exact hOpkOn)
          (by cpa_env; exact Nat.le_trans hOpkOn hOnQ)) rfl fun _ => rfl
  refine prf_caseSumV_congr rfl (fun _ => rfl) fun _ =>
    prf_letV_congr (AuthCoreKSimPrfBase.kyberCheckE_fuel_eq _ _ _ (by cpa_env; exact hb_st.seenKyberBaseKeys_le) hOn
        (Nat.le_trans hOn hOnQ)) fun _ =>
    prf_bindV_congr rfl fun _ => prf_bindV_congr rfl fun _ =>
    prf_ite_congr rfl rfl (prf_bindV_congr rfl fun _ => prf_caseOptV_congr rfl rfl fun _ =>
    prf_letV_congr rfl fun _ => prf_letV_congr_eq rfl fun hstDecVal hhstDec => ?_)
  have hIdealOn : hstDecVal.2.2.2.length ≤ K_on := by
    have hId : hstDecVal.2.2.2 = (env.get (h₁.wk fhst)).1.2.2.2 := by rw [hhstDec, hhst₀]; cpa_env
    exact hId ▸ Nat.le_trans hb.idealSessions_le hOn
  iterate 4 refine prf_bindV_congr rfl fun _ => ?_
  iterate 2 refine prf_letV_congr rfl fun _ => ?_
  refine prf_letV_congr_eq rfl fun cacheVal hcache => ?_
  have hCacheOn : cacheVal.length ≤ K_on := by
    have hC : cacheVal = (env.get (h₁.wk fhst)).2.2.1 := by cpa_env at hcache; exact hcache
    exact hC ▸ Nat.le_trans hb.mkSaltCache_le hOn
  refine prf_letV_congr rfl fun _ =>
    prf_bindV_congr (findHonestC_prf_fuel_eq S K_on Q _ _ _ (by cpa_env; exact hb_st) hOn hOnQ) fun _ =>
    prf_letV_congr rfl fun _ => prf_letV_congr rfl fun _ => prf_letV_congr rfl fun _ => prf_letV_congr rfl fun _ =>
    prf_bindV_congr (prf_findMV_min_eq K_on Q S.N_sess_tot _ _ _ (by cpa_env; exact hIdealOn) hOnQ) fun _ =>
    prf_bindV_congr (prf_caseOptV_congr rfl (prf_ite_congr rfl rfl
      (hkdfRoC_fuel_eq K_ro Q _ _ _ (by cpa_env; exact hRo_st)
          (by cpa_env; exact Nat.le_trans hRo_st hRoQ))) fun _ => rfl) fun _ =>
    prf_letV_congr rfl fun _ => prf_letV_congr rfl fun _ => prf_bindV_congr rfl fun _ => prf_bindV_congr rfl fun _ =>
    prf_bindV_congr (prf_caseOptV_congr rfl (prf_ite_congr rfl rfl
      (rootRoC_fuel_eq K_ro Q _ _ _ _ (by cpa_env; exact hRt_st)
          (by cpa_env; exact Nat.le_trans hRt_st hRoQ))) fun _ => rfl) fun _ =>
    prf_letV_congr rfl fun _ => prf_letV_congr rfl fun _ => prf_letV_congr rfl fun _ =>
    prf_bindV_congr rfl fun _ => prf_letV_congr rfl fun _ => prf_letV_congr rfl fun _ =>
    prf_bindV_congr rfl fun _ => prf_letV_congr rfl fun _ => prf_caseOptV_congr rfl rfl fun _ =>
    prf_letV_congr rfl fun _ => prf_letV_congr rfl fun _ =>
    prf_bindV_congr (prf_caseOptV_congr rfl rfl fun _ => prf_ite_congr rfl rfl (prf_ite_congr rfl
      (prf_letV_congr rfl fun _ => prf_caseOptV_congr (prf_eFind_eq K_on Q _ _ _ (by cpa_env; exact hCacheOn)
          (by cpa_env; exact Nat.le_trans hCacheOn hOnQ)) rfl fun _ => rfl) rfl)) fun _ =>
    prf_letV_congr rfl fun _ => prf_letV_congr rfl fun _ => prf_letV_congr rfl fun _ => prf_letV_congr rfl fun _ =>
    prf_bindV_congr rfl fun _ => prf_caseOptV_congr rfl rfl fun _ =>
    prf_bindV_congr (findHonestC_prf_fuel_eq S K_on Q _ _ _ (by cpa_env; exact hb_st) hOn hOnQ) fun _ =>
    prf_letV_congr rfl fun _ => prf_letV_congr rfl fun _ => prf_letV_congr ?_ fun _ => rfl
  cases opk
  · rfl
  · simp only [↓reduceIte, stUpd, stMk, Expr.eval]
    exact congrArg (fun opksV => (_, _, _, _, opksV, _))
      (prf_eMap_eq K_on Q _ _ _ (by cpa_env; exact hOpkOn) (by cpa_env; exact Nat.le_trans hOpkOn hOnQ))

set_option linter.unusedSimpArgs false in
private theorem cpaRecvC_preserves (S : Setup) (Q : ℕ) {n : ℕ} (opk : Bool) {Γ₁ Γ₂ Δ : List PT}
    (fhst : Var Γ₁ FHT) (x : Var Γ₂ recvQTy) [h₁ : Ext Γ₁ Δ] [Ext Γ₂ Δ] (env : Env Δ)
    (hb : AuthFixedValOnlineBounded n (env.get (h₁.wk fhst)))
    (hRoQ : (valRoCache (env.get (h₁.wk fhst)).1.1).length ≤ Q)
    (hRtQ : (valRootRoCache (env.get (h₁.wk fhst)).1.1).length ≤ Q) :
    ∀ out ∈ support ((cpaRecvC S Q opk fhst x).eval env),
      AuthFixedValOnlineBounded (n + 1) out.2 ∧
      CacheStepAtMostOne (valRoCache (env.get (h₁.wk fhst)).1.1) (valRoCache out.2.1.1) ∧
      CacheStepAtMostOne (valRootRoCache (env.get (h₁.wk fhst)).1.1) (valRootRoCache out.2.1.1) := by
  have hb' := hb.mono (Nat.le_succ n); unfold cpaRecvC
  apply support_prf_letV; intro hstVal hhst; apply support_prf_letV; intro stVal hst
  have hhst₀ : hstVal = (env.get (h₁.wk fhst)).1 := by cpa_env at hhst; exact hhst
  have hst₀ : stVal = (env.get (h₁.wk fhst)).1.1 := by rw [hhst₀] at hst; cpa_env at hst; exact hst
  have hb_st : AuthBaseValOnlineBounded n stVal := hst₀ ▸ hb.base_le
  apply support_prf_letV; intro _ _; apply support_prf_letV; intro noneRcVal hnoneRc
  have hAbort : AuthFixedValOnlineBounded (n + 1) noneRcVal.2 ∧
      CacheStepAtMostOne (valRoCache (env.get (h₁.wk fhst)).1.1) (valRoCache noneRcVal.2.1.1) ∧
      CacheStepAtMostOne (valRootRoCache (env.get (h₁.wk fhst)).1.1) (valRootRoCache noneRcVal.2.1.1) := by
    rw [hnoneRc]; cpa_env; exact ⟨⟨hb'.base_le, hb'.initKemRecs_le, hb'.recvKemRecs_le, hb'.idealSessions_le,
        hb'.mkSaltCache_le⟩,
      CacheStepAtMostOne.refl _, CacheStepAtMostOne.refl _⟩
  iterate 3 (apply support_prf_letV; intro _ _)
  refine support_prf_ite (fun _ => support_prf_ret (by cpa_env; exact hAbort)) fun _ =>
    support_prf_ite (fun _ => support_prf_ret (by cpa_env; exact hAbort)) fun _ =>
    support_prf_bindV_any fun _ =>
    support_prf_ite (fun _ => support_prf_ret (by cpa_env; exact hAbort)) fun _ =>
    support_prf_caseOptV (support_prf_ret (by cpa_env; exact hAbort)) fun _ =>
    support_prf_caseOptV (support_prf_ret (by cpa_env; exact hAbort)) fun _ => ?_
  iterate 2 (apply support_prf_letV; intro _ _)
  apply support_prf_bindV_any; intro _
  refine support_prf_caseSumV (fun _ => support_prf_ret (by cpa_env; exact hAbort)) fun _ => ?_
  apply support_prf_letV; intro kcVal hkc
  have hkcLen : kcVal.2.length ≤ n + 1 := by
    rw [hkc]; exact AuthCoreKSimPrfBase.kyberCheckE_snd_len_le Q _ _ _ (by cpa_env; exact hb_st.seenKyberBaseKeys_le)
  iterate 2 (apply support_prf_bindV_any; intro _)
  refine support_prf_ite (fun _ => support_prf_ret (by cpa_env; exact hAbort)) fun _ =>
    support_prf_bindV_any fun _ => support_prf_caseOptV (support_prf_ret (by cpa_env; exact hAbort)) fun _ => ?_
  apply support_prf_letV; intro _ _; apply support_prf_letV; intro hstDecVal hhstDec
  iterate 4 (apply support_prf_bindV_any; intro _)
  iterate 2 (apply support_prf_letV; intro _ _)
  apply support_prf_letV; intro cacheVal hcache
  have hcache₀ : cacheVal = (env.get (h₁.wk fhst)).2.2.1 := by cpa_env at hcache; exact hcache
  apply support_prf_letV; intro _ _; apply support_prf_bindV_any; intro _
  iterate 4 (apply support_prf_letV; intro _ _)
  apply support_prf_bindV_any; intro _
  apply support_prf_bindV; intro drOut hdrOut
  have hdr : CacheStepAtMostOne (valRoCache (env.get (h₁.wk fhst)).1.1) drOut.2 := by
    revert drOut hdrOut
    refine support_prf_caseOptV (support_prf_ite
      (fun _ => support_prf_bindV_any fun _ => support_prf_ret
          (by rw [← hst₀]; cpa_env; exact CacheStepAtMostOne.refl _))
      (fun _ d hd => by
        have hstep := fun hlen => hkdfRoC_step Q _ _ _ hlen d hd
        simpa only [hst₀, ext_step_wk, ext_refl_wk, env_get_succ, env_get_zero] using
          hstep (by simpa only [hst₀, ext_step_wk, ext_refl_wk, env_get_succ, env_get_zero] using hRoQ)))
      fun _ => support_prf_ret (by rw [← hst₀]; cpa_env; exact CacheStepAtMostOne.refl _)
  apply support_prf_letV; intro _ _; apply support_prf_letV; intro roC'Val hroC'
  have hroC'₀ : roC'Val = drOut.2 := by cpa_env at hroC'; exact hroC'
  iterate 2 (apply support_prf_bindV_any; intro _)
  apply support_prf_bindV; intro rkOut hrkOut
  have hrk : CacheStepAtMostOne (valRootRoCache (env.get (h₁.wk fhst)).1.1) rkOut.2 := by
    revert rkOut hrkOut
    refine support_prf_caseOptV (support_prf_ite
      (fun _ => support_prf_bindV_any fun _ => support_prf_bindV_any fun _ => support_prf_ret
          (by rw [← hst₀]; cpa_env; exact CacheStepAtMostOne.refl _))
      (fun _ d hd => by
        have hstep := fun hlen => rootRoC_step Q _ _ _ _ hlen d hd
        simpa only [hst₀, ext_step_wk, ext_refl_wk, env_get_succ, env_get_zero] using
          hstep (by simpa only [hst₀, ext_step_wk, ext_refl_wk, env_get_succ, env_get_zero] using hRtQ)))
      fun _ => support_prf_ite (fun _ => support_prf_ret (by rw [← hst₀]; cpa_env; exact CacheStepAtMostOne.refl _))
        (fun _ => support_prf_bindV_any fun _ => support_prf_bindV_any fun _ => support_prf_ret
            (by rw [← hst₀]; cpa_env; exact CacheStepAtMostOne.refl _))
  iterate 2 (apply support_prf_letV; intro _ _)
  apply support_prf_letV; intro rootC'Val hrootC'
  have hrootC'₀ : rootC'Val = rkOut.2 := by cpa_env at hrootC'; exact hrootC'
  apply support_prf_bindV_any; intro _; iterate 2 (apply support_prf_letV; intro _ _)
  apply support_prf_bindV_any; intro _; apply support_prf_letV; intro hstDecVVal hhstDecV
  refine support_prf_caseOptV (support_prf_ret (by
    rw [hhstDecV, hhstDec, hhst₀, hcache₀]; cpa_env
    exact ⟨⟨hb'.base_le, hb'.initKemRecs_le, Nat.succ_le_succ hb.recvKemRecs_le, hb'.idealSessions_le,
        hb'.mkSaltCache_le⟩,
      CacheStepAtMostOne.refl _, CacheStepAtMostOne.refl _⟩)) fun _ => ?_
  iterate 2 (apply support_prf_letV; intro _ _)
  apply support_prf_bindV; intro mkOut hmkOut
  have hmkLen : mkOut.2.length ≤ n + 1 := by
    have hcLen : cacheVal.length ≤ n := hcache₀ ▸ hb.mkSaltCache_le
    revert mkOut hmkOut
    refine support_prf_caseOptV
      (support_prf_ite (fun _ => support_prf_bindV_any fun _ => support_prf_ret
          (by cpa_env; exact Nat.le_succ_of_le hcLen))
        (fun _ => support_prf_bindV_any fun _ => support_prf_ret (by cpa_env; exact Nat.le_succ_of_le hcLen))) fun _ =>
      support_prf_ite (fun _ => support_prf_ret (by cpa_env; exact Nat.le_succ_of_le hcLen)) fun _ =>
      support_prf_ite (fun _ => support_prf_letV fun _ _ => support_prf_caseOptV
        (support_prf_bindV_any fun _ => support_prf_ret
            (by cpa_env; simp only [List.length_cons]; exact Nat.succ_le_succ hcLen))
        (fun _ => support_prf_ret (by cpa_env; exact Nat.le_succ_of_le hcLen)))
        (fun _ => support_prf_bindV_any fun _ => support_prf_ret (by cpa_env; exact Nat.le_succ_of_le hcLen))
  apply support_prf_letV; intro _ _; apply support_prf_letV; intro cache'Val hcache'
  have hcache'Len : cache'Val.length ≤ n + 1 := by rw [hcache']; cpa_env; exact hmkLen
  apply support_prf_letV; intro _ _; apply support_prf_letV; intro noneDecVal hnoneDec
  apply support_prf_bindV_any; intro _
  refine support_prf_caseOptV (support_prf_ret (by
    rw [hnoneDec, hhstDecV, hhstDec, hhst₀]; cpa_env
    exact ⟨⟨hb'.base_le, hb'.initKemRecs_le, Nat.succ_le_succ hb.recvKemRecs_le, hb'.idealSessions_le, hcache'Len⟩,
      CacheStepAtMostOne.refl _, CacheStepAtMostOne.refl _⟩)) fun _ => ?_
  apply support_prf_bindV_any; intro _; apply support_prf_letV; intro _ _; apply support_prf_letV; intro stDVal hstD
  apply support_prf_letV; intro base'Val hbase'; apply support_prf_ret
  cases opk <;> (
    simp only [Bool.false_eq_true, ↓reduceIte] at hbase'
    simp only [hbase', hstD, hhstDec, hhst₀, hst₀, hroC'₀, hrootC'₀, v, ahsBase, ahsInitKemRecs,
      ahsRecvKemRecs, ahsIdealSessions, asSecb, asHasWonAuth, asPrincipals, asSpkBundles, asOpkEntries,
      asSessions, asUsedSendSessions, asUsedRecvOPK, asUsedRecvNoOPK, asSentOPKEvents, asSentNoOPKEvents,
      asRecvdOPKEvents, asRecvdNoOPKEvents, asAdvKeys, valRoCache, valRootRoCache, Expr.eval, ext_step_wk,
      ext_refl_wk, env_get_succ, env_get_zero]
    exact ⟨⟨⟨hb'.base_le.principals_le, hb'.base_le.spkBundles_le,
      by first | exact hb'.base_le.opkEntries_le | (simp only [eMap, Expr.eval, List.length_map]; exact Nat.le_trans (List.length_take_le' Q _) hb'.base_le.opkEntries_le),
      hb'.base_le.sessions_le, hb'.base_le.usedSendSessions_le,
      by first | exact Nat.succ_le_succ hb.base_le.usedRecvOPK_le | exact hb'.base_le.usedRecvOPK_le,
      by first | exact Nat.succ_le_succ hb.base_le.usedRecvNoOPK_le | exact hb'.base_le.usedRecvNoOPK_le,
      hkcLen, hb'.base_le.sentOPKEvents_le, hb'.base_le.sentNoOPKEvents_le,
      hb'.base_le.recvdOPKEvents_le, hb'.base_le.recvdNoOPKEvents_le, hb'.base_le.advKeys_le⟩,
      hb'.initKemRecs_le, Nat.succ_le_succ hb.recvKemRecs_le, hb'.idealSessions_le, hcache'Len⟩, hdr, hrk⟩)

private def ren2 {Δ : List PT} {A B : PT} (vA : Var Δ A) (vB : Var Δ B) : ∀ {t}, Var [A, B] t → Var Δ t
  | _, .zero => vA | _, .succ .zero => vB

private def ren4 {Δ : List PT} {A B C D : PT} (vA : Var Δ A) (vB : Var Δ B) (vC : Var Δ C) (vD : Var Δ D) :
    ∀ {t}, Var [A, B, C, D] t → Var Δ t
  | _, .zero => vA | _, .succ .zero => vB | _, .succ (.succ .zero) => vC | _, .succ (.succ (.succ .zero)) => vD

private theorem compRename_ren2_eval {A B out : PT} {Δ : List PT} {c0 : CP [A, B] out} {c : CP Δ out}
    {vA : Var Δ A} {vB : Var Δ B} {env : Env Δ} (hRen : compRename (ren2 vA vB) c0 = c) :
    c.eval env = c0.eval (.cons (env.get vA) (.cons (env.get vB) .nil)) :=
  hRen ▸ compRename_eval c0 (ren2 vA vB) _ env fun | .zero => rfl | .succ .zero => rfl | .succ (.succ v) => nomatch v

private theorem compRename_ren4_eval {A B C D out : PT} {Δ : List PT} {c0 : CP [A, B, C, D] out} {c : CP Δ out}
    {vA : Var Δ A} {vB : Var Δ B} {vC : Var Δ C} {vD : Var Δ D} {env : Env Δ}
    (hRen : compRename (ren4 vA vB vC vD) c0 = c) :
    c.eval env = c0.eval (.cons (env.get vA) (.cons (env.get vB) (.cons (env.get vC) (.cons (env.get vD) .nil)))) :=
  hRen ▸ compRename_eval c0 (ren4 vA vB vC vD) _ env fun
    | .zero => rfl | .succ .zero => rfl | .succ (.succ .zero) => rfl | .succ (.succ (.succ .zero)) => rfl
    | .succ (.succ (.succ (.succ v))) => nomatch v

private theorem liftAuthPrim1_eval {a r : PT} (c : CP [a] r) {Γ : List AT} (e : Expr pqAtomicOps Γ
    (embedTy a)) (ρ : Env Γ) :
    (liftAuthPrim1 c e).eval ρ = (mapComp tlAuthPrim c).eval (.cons (e.eval ρ) .nil) := by
  simp only [liftAuthPrim1, Comp.eval, pure_bind]
  exact compRename_eval _ _ _ _ fun | .zero => rfl | .succ v => nomatch v

private theorem mapComp_tlAuthPrim_eval_single {A out : PT} (c : CP [A] out) (a : (embedTy A).denote) :
    (mapComp tlAuthPrim c).eval (.cons a .nil) = embedVal out <$> c.eval (.cons (projVal A a) .nil) :=
  (congrArg (mapComp tlAuthPrim c).eval (by simp only [embedEnv, embedVal_projVal] :
    (Env.cons a Env.nil : Env (embedCtx [A])) = embedEnv (.cons (projVal A a) .nil))).trans
    (mapComp_tlAuthPrim_eval_embed c (.cons (projVal A a) .nil))

private theorem mapComp_tlAuthPrim_eval_pair {A B out : PT} (c : CP [A, B] out) (a : (embedTy A).denote) (b :
    (embedTy B).denote) :
    (mapComp tlAuthPrim c).eval (.cons a (.cons b .nil)) = embedVal out <$> c.eval (.cons (projVal A a) (.cons
        (projVal B b) .nil)) :=
  (congrArg (mapComp tlAuthPrim c).eval (by simp only [embedEnv, embedVal_projVal] :
    (Env.cons a (.cons b .nil) : Env (embedCtx [A, B])) = embedEnv (.cons (projVal A a) (.cons
        (projVal B b) .nil)))).trans
    (mapComp_tlAuthPrim_eval_embed c (.cons (projVal A a) (.cons (projVal B b) .nil)))

private theorem liftAuthPrim1_let2_eval {arg out : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ], Var Γ₁ FHT → Var Γ₂ arg → CP Δ out)
    (hRen : compRename (ren2 (.succ .zero) .zero) (step2 (fun a b => step a b)) =
      step (Γ₁ := [FHT, .prod FHT arg]) (Γ₂ := [arg, FHT, .prod FHT arg]) (Δ := [arg, FHT, .prod FHT arg]) .zero .zero)
    {Γ : List AT} (s' : CSS.denote) (xA : (embedTy arg).denote) (ρ : Env Γ) :
    (liftAuthPrim1 (letV (.fst (.var .zero)) fun fhst => letV (.snd (.var (.succ .zero))) fun x => step fhst x)
      (.pair (.snd (.snd (.fst .v1))) .v0)).eval (.cons xA (.cons s' ρ)) =
    (mapComp tlAuthPrim (step2 (fun a b => step a b))).eval (.cons s'.1.2.2 (.cons xA .nil)) := by
  rw [liftAuthPrim1_eval, mapComp_tlAuthPrim_eval_single, mapComp_tlAuthPrim_eval_pair]
  dsimp only [Expr.eval, Env.get, Expr.v0, Expr.v1, projVal]; congr 1
  rw [prf_letV_eval, prf_letV_eval]; dsimp only [Expr.eval, Env.get]; exact compRename_ren2_eval hRen

private theorem shadow_val_bounds {S : Setup} {b : QueryBudget} {nOn nRo nRoot : ℕ} {s' : CSS.denote}
    (hSh : AuthFixedShadowAt S b nOn nRo nRoot (cpaShadowFixed s')) :
    AuthFixedValOnlineBounded nOn (projVal FHT s'.1.2.2) ∧
    (valRoCache (projVal FHT s'.1.2.2).1.1).length ≤ nRo ∧
    (valRootRoCache (projVal FHT s'.1.2.2).1.1).length ≤ nRoot :=
  ⟨(AuthFixedAtomOnlineBounded.iff_embedVal _).mp
      (by simpa only [cpaShadowFixed, embedVal_projVal] using hSh.online_le),
   by have h := hSh.ro_len_le; dsimp only [cpaShadowFixed] at h; rw [← embedVal_projVal FHT s'.1.2.2] at h
      exact (congrArg List.length (atomRoCache_embedVal _)).symm.trans_le h,
   by have h := hSh.root_len_le; dsimp only [cpaShadowFixed] at h; rw [← embedVal_projVal FHT s'.1.2.2] at h
      exact (congrArg List.length (atomRootRoCache_embedVal _)).symm.trans_le h⟩

private theorem cacheStep_of_val {s' : CSS.denote} {st' : authStateTy.denote}
    (hRo : CacheStepAtMostOne (valRoCache (projVal FHT s'.1.2.2).1.1) (valRoCache st'))
    (hRt : CacheStepAtMostOne (valRootRoCache (projVal FHT s'.1.2.2).1.1) (valRootRoCache st')) :
    CacheStepAtMostOne (atomRoCache s'.1.2.2.1.1) (atomRoCache (embedVal authStateTy st')) ∧
    CacheStepAtMostOne (atomRootRoCache s'.1.2.2.1.1) (atomRootRoCache (embedVal authStateTy st')) := by
  have hE : embedVal authStateTy (projVal FHT s'.1.2.2).1.1 = s'.1.2.2.1.1 := embedVal_projVal authStateTy s'.1.2.2.1.1
  exact ⟨by have h : CacheStepAtMostOne (atomRoCache (embedVal authStateTy (projVal FHT s'.1.2.2).1.1)) (atomRoCache (embedVal authStateTy st')) := by simpa only [atomRoCache_embedVal] using hRo
            rwa [hE] at h,
         by have h : CacheStepAtMostOne (atomRootRoCache (embedVal authStateTy (projVal FHT s'.1.2.2).1.1)) (atomRootRoCache (embedVal authStateTy st')) := by simpa only [atomRootRoCache_embedVal] using hRt
            rwa [hE] at h⟩

set_option maxRecDepth 4096 in
private theorem cpaRecvKC_ren2 (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    compRename (ren2 (.succ .zero) .zero) (step2 (AuthCoreKArms.cpaRecvKC S K_on K_ro opk)) =
    AuthCoreKArms.cpaRecvKC S K_on K_ro opk (Γ₁ := [FHT, .prod FHT recvQTy]) (Γ₂ := [recvQTy, FHT, .prod FHT recvQTy])
      (Δ := [recvQTy, FHT, .prod FHT recvQTy]) .zero .zero := by cases opk <;> rfl

set_option linter.constructorNameAsVariable false in
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
private theorem cpaRecvArmC_sim (S : Setup) (b : QueryBudget) (opk : Bool) {nOn nRo nRoot : ℕ} {Γ : List AT}
    (s' : CSS.denote) (xA : (embedTy recvQTy).denote) (ρ : Env Γ)
    (hSh : AuthFixedShadowAt S b nOn nRo nRoot (cpaShadowFixed s'))
    (hOn : nOn + 1 ≤ (AuthKindFuels.ofBudget S b).K_on)
    (hRo : nRo + 1 ≤ (AuthKindFuels.ofBudget S b).K_ro) (hRt : nRoot + 1 ≤ (AuthKindFuels.ofBudget S b).K_ro) :
    let F := AuthKindFuels.ofBudget S b
    Prod.map id forgetCpa <$> (cpaRecvArmC S F opk).eval (.cons xA (.cons s' ρ)) =
      (fun rsf => (rsf.1, (s'.1.1, (s'.1.2.1, rsf.2)))) <$>
        (mapComp tlAuthPrim (step2 (cpaRecvC S b.q_total opk))).eval (.cons s'.1.2.2 (.cons xA .nil)) ∧
    ∀ p ∈ support ((cpaRecvArmC S F opk).eval (.cons xA (.cons s' ρ))),
      AuthFixedShadowAt S b (nOn + 1) (nRo + 1) (nRoot + 1) (cpaShadowFixed p.2) := by
  intro F
  obtain ⟨hb0, hRo0, hRt0⟩ := shadow_val_bounds hSh
  have hRoK : (valRoCache (projVal FHT s'.1.2.2).1.1).length ≤ F.K_ro := Nat.le_trans hRo0 (Nat.le_of_succ_le hRo)
  have hRtK : (valRootRoCache (projVal FHT s'.1.2.2).1.1).length ≤ F.K_ro := Nat.le_trans hRt0 (Nat.le_of_succ_le hRt)
  have hValFuel := cpaRecvKC_fuel_eq S F.K_on F.K_ro b.q_total opk
    (Γ₁ := [FHT, recvQTy]) (Γ₂ := [recvQTy]) (Δ := [FHT, recvQTy]) .zero .zero
    (.cons (projVal FHT s'.1.2.2) (.cons (projVal recvQTy xA) .nil))
    hb0 (Nat.le_of_succ_le hOn) (AuthKindFuels.K_on_le_q_total S b) hRoK hRtK (AuthKindFuels.K_ro_le_q_total S b)
  have hValPost := cpaRecvC_preserves S b.q_total opk
    (Γ₁ := [FHT, recvQTy]) (Γ₂ := [recvQTy]) (Δ := [FHT, recvQTy]) .zero .zero
    (.cons (projVal FHT s'.1.2.2) (.cons (projVal recvQTy xA) .nil))
    hb0 (Nat.le_trans hRoK (AuthKindFuels.K_ro_le_q_total S b)) (Nat.le_trans hRtK (AuthKindFuels.K_ro_le_q_total S b))
  have hLegEq0 := liftAuthPrim1_let2_eval (fun fhst x => AuthCoreKArms.cpaRecvKC S F.K_on F.K_ro opk fhst x) (cpaRecvKC_ren2 S F.K_on F.K_ro opk) s' xA ρ
  have hOldEval0 := mapComp_tlAuthPrim_eval_pair (cpaRecvC S b.q_total opk (Γ₁ := [FHT, recvQTy]) (Γ₂ := [recvQTy])
      (Δ := [FHT, recvQTy]) .zero .zero) s'.1.2.2 xA
  have hKEval0 := mapComp_tlAuthPrim_eval_pair (AuthCoreKArms.cpaRecvKC S F.K_on F.K_ro opk (Γ₁ := [FHT, recvQTy])
      (Γ₂ := [recvQTy]) (Δ := [FHT, recvQTy]) .zero .zero) s'.1.2.2 xA
  unfold cpaRecvArmC
  dsimp only [step2] at hLegEq0 ⊢
  generalize liftAuthPrim1 (letV (.fst (.var .zero)) fun fhst => letV (.snd (.var
      (.succ .zero))) fun x => AuthCoreKArms.cpaRecvKC S F.K_on F.K_ro opk fhst x) (.pair (.snd (.snd
          (.fst .v1))) .v0) = c_leg at hLegEq0 ⊢
  generalize (cpaRecvC S b.q_total opk (Γ₁ := [FHT, recvQTy]) (Γ₂ := [recvQTy]) (Δ := [FHT,
      recvQTy]) .zero .zero) = dOld at hOldEval0 hValFuel hValPost ⊢
  generalize (AuthCoreKArms.cpaRecvKC S F.K_on F.K_ro opk (Γ₁ := [FHT, recvQTy]) (Γ₂ := [recvQTy]) (Δ := [FHT,
      recvQTy]) .zero .zero) = dK at hLegEq0 hKEval0 hValFuel
  have hLegOld : c_leg.eval (.cons xA (.cons s' ρ)) = (mapComp tlAuthPrim dOld).eval (.cons s'.1.2.2 (.cons xA .nil)) :=
    hLegEq0.trans (hKEval0.trans ((congrArg (Functor.map (embedVal RSF)) hValFuel).trans hOldEval0.symm))
  have hRoLeCap : F.K_ro ≤ F.K_cap := by dsimp only [F, AuthKindFuels.ofBudget]; omega
  have hEach : ∀ rsf ∈ support (c_leg.eval (.cons xA (.cons s' ρ))),
      AuthFixedAtomOnlineBounded (nOn + 1) rsf.2 ∧
        CacheStepAtMostOne (atomRoCache s'.1.2.2.1.1) (atomRoCache rsf.2.1.1) ∧
      CacheStepAtMostOne (atomRootRoCache s'.1.2.2.1.1) (atomRootRoCache rsf.2.1.1) ∧
      (atomRoCache rsf.2.1.1).length ≤ nRo + 1 ∧ (atomRootRoCache rsf.2.1.1).length ≤ nRoot + 1 := by
    intro rsf hrsf; rw [hLegOld, hOldEval0, support_map, Set.mem_image] at hrsf
    rcases hrsf with ⟨y, hy, rfl⟩; rcases hValPost y hy with ⟨hyOn, hyRo, hyRt⟩
    obtain ⟨hRoS, hRtS⟩ := cacheStep_of_val hyRo hyRt
    exact ⟨(AuthFixedAtomOnlineBounded.iff_embedVal y.2).mpr hyOn, hRoS, hRtS,
      Nat.le_trans hRoS.length_le (Nat.succ_le_succ hSh.ro_len_le), Nat.le_trans hRtS.length_le (Nat.succ_le_succ hSh.root_len_le)⟩
  obtain ⟨hSyncMap, hSyncRel⟩ := AuthCoreKSimRo.syncFixedShadowRespC_bind_sim (I := pqAuthPrimIface) F.K_cap
    (cpaShadowFixed s') c_leg (.snd .v1) (.cons xA (.cons s' ρ)) hSh.ro_shadow rfl fun rsf hrsf => by
      rcases hEach rsf hrsf with ⟨_, h1, h2, h3, h4⟩
      exact ⟨h1, h2, Nat.le_trans h3 (Nat.le_trans hRo hRoLeCap), Nat.le_trans h4 (Nat.le_trans hRt hRoLeCap)⟩
  let synced := Comp.bind c_leg (syncFixedShadowRespC F.K_cap .v0 (.snd .v2))
  change Prod.map id forgetAuthFixedShadow <$> synced.eval (.cons xA (.cons s' ρ)) = _ at hSyncMap
  change ∀ q ∈ support (synced.eval (.cons xA (.cons s' ρ))), _ at hSyncRel
  have hArmEval : (Comp.bind synced (.ret (.pair (.fst .v0) (cpaRebuildE (.fst .v2) (.snd .v0))))).eval (.cons xA
      (.cons s' ρ)) =
      synced.eval (.cons xA (.cons s' ρ)) >>= fun q => pure (q.1, ((s'.1.1, (s'.1.2.1, q.2.1)), q.2.2)) := rfl
  change Prod.map id forgetCpa <$> (Comp.bind synced (.ret (.pair (.fst .v0) (cpaRebuildE (.fst .v2)
      (.snd .v0))))).eval (.cons xA (.cons s' ρ)) = _ ∧
    ∀ p ∈ support ((Comp.bind synced (.ret (.pair (.fst .v0) (cpaRebuildE (.fst .v2) (.snd .v0))))).eval (.cons xA
        (.cons s' ρ))), _
  rw [hArmEval]
  refine ⟨by rw [map_bind, ← hLegOld, ← hSyncMap, Functor.map_map, map_eq_bind_pure_comp]; exact congrArg (_ >>= ·) (funext fun _ => map_pure _ _), fun p hp => ?_⟩
  rw [mem_support_bind_iff] at hp; rcases hp with ⟨q, hq, hp'⟩; rw [mem_support_pure_iff] at hp'; subst hp'
  have hRel' := hSyncRel q hq; dsimp only [synced, Comp.eval] at hq
  rw [mem_support_bind_iff] at hq; rcases hq with ⟨rsf, hrsf, hq'⟩
  have hF : q.2.1 = rsf.2 := by
    simp only [syncFixedShadowRespC, Comp.eval, Expr.eval, pure_bind, mem_support_bind_iff, mem_support_pure_iff] at hq'
    rcases hq' with ⟨_, _, rfl⟩; rfl
  rcases hEach rsf hrsf with ⟨hOn', _, _, hRo', hRt'⟩
  exact ⟨hF ▸ hOn', hF ▸ hRo', hF ▸ hRt', hRel'⟩

private theorem cpaFixedRoWrap_sim {S : Setup} {b : QueryBudget} {A : AT} {Γ : List AT} {nOn' nRo' nRoot' : ℕ}
    (inner : CA (A :: CSS :: Γ) (.prod authRespAtomicTy authFixedShadowStTy))
    (leg : OracleComp PrimBaseSpec (embedTy RSF).denote) (s' : CSS.denote) (xA : A.denote) (ρ : Env Γ)
    (hInner : Prod.map id forgetAuthFixedShadow <$> inner.eval (.cons xA (.cons s' ρ)) = leg ∧
      ∀ q ∈ support (inner.eval (.cons xA (.cons s' ρ))), AuthFixedShadowAt S b nOn' nRo' nRoot' q.2) :
    let arm : CA (A :: CSS :: Γ) (.prod (authCodec S).R CSS) := .bind inner (.ret (.pair (.fst .v0) (cpaRebuildE
        (.fst .v2) (.snd .v0))))
    Prod.map id forgetCpa <$> arm.eval (.cons xA (.cons s' ρ)) = (fun rsf => (rsf.1, (s'.1.1, (s'.1.2.1,
        rsf.2)))) <$> leg ∧
    ∀ p ∈ support (arm.eval (.cons xA (.cons s' ρ))), AuthFixedShadowAt S b nOn' nRo' nRoot' (cpaShadowFixed p.2) := by
  dsimp only [cpaRebuildE, Comp.eval]
  refine ⟨by rw [map_bind, ← hInner.1, Functor.map_map, map_eq_bind_pure_comp]; exact congrArg (_ >>= ·) (funext fun _ => map_pure _ _), fun p hp => ?_⟩
  rw [mem_support_bind_iff] at hp; rcases hp with ⟨q, hq, hp'⟩
  simp only [Expr.eval, Env.get, Expr.v0, Expr.v2, mem_support_pure_iff] at hp'; subst hp'; exact hInner.2 q hq

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
private theorem cpaSendSlotKB_ren4 (S : Setup) (K_on K_ro : ℕ) (opk allowPause : Bool) :
    compRename (ren4 (.succ (.succ .zero)) (.succ .zero) .zero (.succ (.succ
        (.succ .zero)))) (cpaSendSlotKB0 S K_on K_ro opk allowPause) =
    AuthCoreKArms.cpaSendSlotKB S K_on K_ro opk allowPause
      (Γ₁ := [.nat, sendQTy, cpaStTy, .prod cpaStTy sendQTy]) (Γ₂ := [.nat, .nat, sendQTy, cpaStTy,
          .prod cpaStTy sendQTy])
      (Γ₃ := [FHT, .nat, .nat, sendQTy, cpaStTy, .prod cpaStTy sendQTy]) (Γ₄ := [sendQTy, cpaStTy,
          .prod cpaStTy sendQTy])
      (Δ := [FHT, .nat, .nat, sendQTy, cpaStTy, .prod cpaStTy sendQTy]) .zero .zero .zero .zero := by
  cases opk <;> cases allowPause <;> rfl

private theorem fixedRoCacheE_eval {Γ : List AT} (fhstE : Expr pqAtomicOps Γ authFixedAtomicTy) (ρ : Env Γ) :
    (fixedRoCacheE fhstE).eval ρ = atomRoCache (fhstE.eval ρ).1.1 := by
  rw [fixedRoCacheE]; dsimp only [liftExpr1, Expr.eval]
  rw [exprRename_eval _ _ (.cons (fhstE.eval ρ) .nil) _ fun | .zero => rfl | .succ v' => nomatch v']; rfl

private theorem fixedRootRoCacheE_eval {Γ : List AT} (fhstE : Expr pqAtomicOps Γ authFixedAtomicTy) (ρ : Env Γ) :
    (fixedRootRoCacheE fhstE).eval ρ = atomRootRoCache (fhstE.eval ρ).1.1 := by
  rw [fixedRootRoCacheE]; dsimp only [liftExpr1, Expr.eval]
  rw [exprRename_eval _ _ (.cons (fhstE.eval ρ) .nil) _ fun | .zero => rfl | .succ v' => nomatch v']; rfl

private theorem bind_congr_of_support {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β : Type}
    (mx : OracleComp spec α) (f g : α → OracleComp spec β) (h : ∀ a ∈ support mx, f a = g a) : (mx >>= f) = (mx >>= g) := by
  induction mx using OracleComp.inductionOn with
  | pure a => simpa only [pure_bind] using h a (by simp)
  | query_bind _ _ ih =>
    simp only [bind_assoc]; congr 1; ext u; exact ih u fun a ha => h a (MonadAttach.mem_support_bind.mpr ⟨u,
        by simp, ha⟩)

set_option linter.constructorNameAsVariable false in
private theorem cpaSendInlShadow_sync (S : Setup) (b : QueryBudget) (allowPause : Bool)
    {nOn nRo nRoot : ℕ} {Γs : List AT} (s' : CSS.denote) (d0 : authRespTy.denote × (ℕ × FHT.denote))
    (roBothE : Expr pqAtomicOps (.prod (authCodec S).R (embedTy cpaStTy) :: Γs) roBothAvlTy) (ρs : Env Γs)
    (hSh : AuthFixedShadowAt S b nOn nRo nRoot (cpaShadowFixed s'))
    (hRo : nRo + 1 ≤ (AuthKindFuels.ofBudget S b).K_ro) (hRt : nRoot + 1 ≤ (AuthKindFuels.ofBudget S b).K_ro)
    (hPost : CpaSendSlotPost nOn allowPause (projVal cpaStTy s'.1).2.2 (.inl d0))
    (hBothE : roBothE.eval (.cons (embedVal (.prod authRespTy cpaStTy) (d0.1, ((projVal cpaStTy s'.1).1,
        d0.2))) ρs) = s'.2) :
    let F := AuthKindFuels.ofBudget S b
    let dA := embedVal (.prod authRespTy cpaStTy) (d0.1, ((projVal cpaStTy s'.1).1, d0.2))
    ∃ avls' : roBothAvlTy.denote,
      (syncRoBothC (I := pqAuthPrimIface) F.K_cap (fixedRoCacheE (.snd (.snd (.snd .v0))))
          (fixedRootRoCacheE (.snd (.snd (.snd .v0)))) roBothE).eval (.cons dA ρs) = pure avls' ∧
      AuthFixedShadowAt S b (nOn + 1) (nRo + 1) (nRoot + 1) (dA.2.2.2, avls') := by
  intro F dA; rcases hPost with ⟨hb', hRoStep0, hRtStep0⟩
  have hRoLeCap : F.K_ro ≤ F.K_cap := by dsimp only [F, AuthKindFuels.ofBudget]; omega
  obtain ⟨hRoS, hRtS⟩ := cacheStep_of_val (s' := s') hRoStep0 hRtStep0
  have hRoLen := Nat.le_trans hRoS.length_le (Nat.succ_le_succ hSh.ro_len_le)
  have hRtLen := Nat.le_trans hRtS.length_le (Nat.succ_le_succ hSh.root_len_le)
  obtain ⟨avls', hSyncEval, hRel'⟩ := AuthCoreKSimRo.syncRoBothC_sim (I := pqAuthPrimIface) F.K_cap
    s'.1.2.2.1.1 (embedVal FHT d0.2.2).1.1 s'.2
    (fixedRoCacheE (.snd (.snd (.snd .v0)))) (fixedRootRoCacheE (.snd (.snd (.snd .v0)))) roBothE (.cons dA ρs)
    hSh.ro_shadow hRoS hRtS (Nat.le_trans hRoLen (Nat.le_trans hRo hRoLeCap)) (Nat.le_trans hRtLen
        (Nat.le_trans hRt hRoLeCap))
    (by rw [fixedRoCacheE_eval]; rfl) (by rw [fixedRootRoCacheE_eval]; rfl) hBothE
  exact ⟨avls', hSyncEval, ⟨(AuthFixedAtomOnlineBounded.iff_embedVal d0.2.2).mpr hb', hRoLen, hRtLen, hRel'⟩⟩

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
private theorem cpaSendSlotB_opk_ren4 (S : Setup) (K : ℕ) (allowPause : Bool) {R₁ R₂ R₃ R₄ : PT} :
    let Δ := [sendQTy, R₄, R₃, R₂, R₁, FHT, .nat, .nat, cpaStTy, authQueryTy]
    compRename (ren4 (Δ := Δ) (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))
        (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))) (.succ (.succ (.succ (.succ (.succ .zero))))) .zero)
      (cpaSendSlotB0 S K true allowPause) =
    cpaSendSlotB S K true allowPause (Γ₁ := [.nat, cpaStTy, authQueryTy]) (Γ₂ := [.nat, .nat, cpaStTy, authQueryTy])
      (Γ₃ := [FHT, .nat, .nat, cpaStTy, authQueryTy]) (Γ₄ := Δ) (Δ := Δ) .zero .zero .zero .zero := by
  cases allowPause <;> rfl

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
private theorem cpaSendSlotB_noOpk_ren4 (S : Setup) (K : ℕ) (allowPause : Bool) {R₁ R₂ R₃ R₄ R₅ : PT} :
    let Δ := [sendQTy, R₅, R₄, R₃, R₂, R₁, FHT, .nat, .nat, cpaStTy, authQueryTy]
    compRename (ren4 (Δ := Δ) (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
        (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))) (.succ (.succ (.succ (.succ (.succ
            (.succ .zero)))))) .zero)
      (cpaSendSlotB0 S K false allowPause) =
    cpaSendSlotB S K false allowPause (Γ₁ := [.nat, cpaStTy, authQueryTy]) (Γ₂ := [.nat, .nat, cpaStTy, authQueryTy])
      (Γ₃ := [FHT, .nat, .nat, cpaStTy, authQueryTy]) (Γ₄ := Δ) (Δ := Δ) .zero .zero .zero .zero := by
  cases allowPause <;> rfl

attribute [local irreducible] AuthCoreKArms.cpaSendSlotKB cpaSendSlotB syncRoBothC

set_option linter.constructorNameAsVariable false in
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
private theorem cpaSendSlot_eval_step1 (S : Setup) (b : QueryBudget) (opk allowPause : Bool)
    {nOn nRo nRoot : ℕ} {outTy : PT} {Γ : List AT} (s' : CSS.denote) (xA : (embedTy sendQTy).denote) (ρ : Env Γ)
    (hSh : AuthFixedShadowAt S b nOn nRo nRoot (cpaShadowFixed s'))
    (hOn : nOn + 1 ≤ (AuthKindFuels.ofBudget S b).K_on)
    (hRo : nRo + 1 ≤ (AuthKindFuels.ofBudget S b).K_ro) (hRt : nRoot + 1 ≤ (AuthKindFuels.ofBudget S b).K_ro)
    (k : Var [.nat, sendQTy, cpaStTy, .prod cpaStTy sendQTy] .nat → Var [.nat, .nat, sendQTy, cpaStTy,
        .prod cpaStTy sendQTy] .nat →
         Var [FHT, .nat, .nat, sendQTy, cpaStTy, .prod cpaStTy sendQTy] FHT →
         Var [cpaSlotSendResTy, FHT, .nat, .nat, sendQTy, cpaStTy, .prod cpaStTy sendQTy] cpaSlotSendResTy →
         CP [cpaSlotSendResTy, FHT, .nat, .nat, sendQTy, cpaStTy, .prod cpaStTy sendQTy] outTy)
    (f : cpaSlotSendResTy.denote → outTy.denote)
    (hK : ∀ out, (k .zero .zero .zero .zero).eval (.cons out (.cons (projVal cpaStTy s'.1).2.2 (.cons
        (projVal cpaStTy s'.1).2.1
      (.cons (projVal cpaStTy s'.1).1 (.cons (projVal sendQTy xA) (.cons (projVal cpaStTy s'.1) (.cons
          (projVal cpaStTy s'.1, projVal sendQTy xA) .nil))))))) = pure (f out)) :
    let F := AuthKindFuels.ofBudget S b
    let s0 := projVal cpaStTy s'.1
    let env4 : Env [.nat, .nat, FHT, sendQTy] := .cons s0.1 (.cons s0.2.1 (.cons s0.2.2 (.cons
        (projVal sendQTy xA) .nil)))
    (liftAuthPrim1
      (letV (.fst (.var .zero)) fun s => letV (.snd (.var (.succ .zero))) fun x =>
       letV (.fst (v s)) fun idx => letV (.fst (.snd (v s))) fun ns => letV (.snd (.snd (v s))) fun fhst =>
       bindV (AuthCoreKArms.cpaSendSlotKB S F.K_on F.K_ro opk allowPause idx ns fhst x) fun r => k idx ns fhst r)
      (.pair (.fst .v1) .v0)).eval (.cons xA (.cons s' ρ)) =
      embedVal outTy <$> (f <$> (cpaSendSlotB0 S b.q_total opk allowPause).eval env4) ∧
    ∀ out ∈ support ((cpaSendSlotB0 S b.q_total opk allowPause).eval env4), CpaSendSlotPost nOn allowPause s0.2.2 out := by
  intro F s0 env4
  obtain ⟨hb0, hRo0, hRt0⟩ := shadow_val_bounds hSh
  have hRoK : (valRoCache s0.2.2.1.1).length ≤ F.K_ro := Nat.le_trans hRo0 (Nat.le_of_succ_le hRo)
  have hRtK : (valRootRoCache s0.2.2.1.1).length ≤ F.K_ro := Nat.le_trans hRt0 (Nat.le_of_succ_le hRt)
  have hValFuel := cpaSendSlotKB_fuel_eq S F.K_on F.K_ro b.q_total opk allowPause
    (Γ₁ := [.nat, .nat, FHT, sendQTy]) (Γ₂ := [.nat, FHT, sendQTy])
    (Γ₃ := [FHT, sendQTy]) (Γ₄ := [sendQTy]) (Δ := [.nat, .nat, FHT, sendQTy])
    .zero .zero .zero .zero env4 hb0
    (Nat.le_of_succ_le hOn) (AuthKindFuels.K_on_le_q_total S b) hRoK hRtK (AuthKindFuels.K_ro_le_q_total S b)
  have hValPost := cpaSendSlotB_preserves S b.q_total opk allowPause
    (Γ₁ := [.nat, .nat, FHT, sendQTy]) (Γ₂ := [.nat, FHT, sendQTy])
    (Γ₃ := [FHT, sendQTy]) (Γ₄ := [sendQTy]) (Δ := [.nat, .nat, FHT, sendQTy])
    .zero .zero .zero .zero env4 hb0
    (Nat.le_trans hRoK (AuthKindFuels.K_ro_le_q_total S b)) (Nat.le_trans hRtK (AuthKindFuels.K_ro_le_q_total S b))
  refine ⟨?_, hValPost⟩
  have hRen := cpaSendSlotKB_ren4 S F.K_on F.K_ro opk allowPause
  dsimp only [cpaSendSlotKB0, cpaSendSlotB0] at hRen ⊢
  generalize (AuthCoreKArms.cpaSendSlotKB S F.K_on F.K_ro opk allowPause
    (Γ₁ := [.nat, .nat, FHT, sendQTy]) (Γ₂ := [.nat, FHT, sendQTy])
    (Γ₃ := [FHT, sendQTy]) (Γ₄ := [sendQTy]) (Δ := [.nat, .nat, FHT,
        sendQTy]) .zero .zero .zero .zero) = cK0 at hRen hValFuel
  generalize (cpaSendSlotB S b.q_total opk allowPause
    (Γ₁ := [.nat, .nat, FHT, sendQTy]) (Γ₂ := [.nat, FHT, sendQTy])
    (Γ₃ := [FHT, sendQTy]) (Γ₄ := [sendQTy]) (Δ := [.nat, .nat, FHT,
        sendQTy]) .zero .zero .zero .zero) = cOld0 at hValFuel ⊢
  rw [liftAuthPrim1_eval]; dsimp only [Expr.eval, Env.get, Expr.v0, Expr.v1]
  rw [mapComp_tlAuthPrim_eval_single]; congr 1
  (iterate 5 rw [prf_letV_eval])
  dsimp only [v, Expr.eval, Env.get, projVal, ext_step_wk, ext_refl_wk]
  rw [prf_bindV_eval, compRename_ren4_eval hRen]
  change (cK0.eval env4 >>= _) = _; rw [hValFuel, map_eq_bind_pure_comp]
  congr 1; funext out; exact hK out

private abbrev cpaPrePauseOutAtomicTy : AT :=
  .prod (.prod (PB authMaxAdLen) (.prod (PB authMaxMsgLen) (PB authMaxMsgLen))) (.prod (embedTy cpaPayloadTy) CSS)

private abbrev cpaSendPostArmC (S : Setup) (b : QueryBudget) (opk : Bool) {Γ : List AT} :
    CA (authSendQAtomicTy :: CSS :: Γ) (.prod (authCodec S).R CSS) :=
  .bind (liftAuthPrim1
      (letV (.fst (.var .zero)) fun s => letV (.snd (.var (.succ .zero))) fun x =>
       letV (.fst (v s)) fun idx => letV (.fst (.snd (v s))) fun ns => letV (.snd (.snd (v s))) fun fhst =>
       bindV (AuthCoreKArms.cpaSendSlotKB S (AuthKindFuels.ofBudget S b).K_on
           (AuthKindFuels.ofBudget S b).K_ro opk false idx ns fhst x) fun r =>
       caseSumV (v r) (fun d => .ret (.pair (.fst (v d)) (.pair (v idx) (.snd (v d)))))
         (fun _ => .ret (.pair aNone (.pair (v idx) (.pair (v ns) (v fhst)))))) (.pair (.fst .v1) .v0))
    (.bind (syncRoBothC (AuthKindFuels.ofBudget S b).K_cap (fixedRoCacheE (.snd (.snd (.snd .v0))))
        (fixedRootRoCacheE (.snd (.snd (.snd .v0)))) (.snd .v2))
      (.ret (.pair (.fst .v1) (.pair (.snd .v1) .v0))))

private abbrev cpaSendPreArmC (S : Setup) (b : QueryBudget) (opk : Bool) {Γ : List AT} :
    CA (authSendQAtomicTy :: CSS :: Γ) (.sum (.prod (authCodec S).R CSS) cpaPrePauseOutAtomicTy) :=
  .bind (liftAuthPrim1
      (letV (.fst (.var .zero)) fun s => letV (.snd (.var (.succ .zero))) fun x =>
       letV (.fst (v s)) fun idx => letV (.fst (.snd (v s))) fun ns => letV (.snd (.snd (v s))) fun fhst =>
       bindV (AuthCoreKArms.cpaSendSlotKB S (AuthKindFuels.ofBudget S b).K_on
           (AuthKindFuels.ofBudget S b).K_ro opk true idx ns fhst x) fun r =>
       caseSumV (v r) (fun d => .ret (.inl (.pair (.fst (v d)) (.pair (v idx) (.snd (v d))))))
         (fun p => .ret (.inr (.pair (.fst (v p)) (.pair (.fst (.snd (v p))) (.pair (v idx) (.snd (.snd (v p)))))))))
      (.pair (.fst .v1) .v0))
    (.caseSum .v0
      (.bind (syncRoBothC (AuthKindFuels.ofBudget S b).K_cap (fixedRoCacheE (.snd (.snd (.snd .v0))))
          (fixedRootRoCacheE (.snd (.snd (.snd .v0)))) (.snd .v3))
        (.ret (.inl (.pair (.fst .v1) (.pair (.snd .v1) .v0)))))
      (.ret (.inr (.pair (.fst .v0) (.pair (.fst (.snd .v0)) (.pair (.snd (.snd .v0)) (.snd .v3)))))))

set_option linter.constructorNameAsVariable false in
set_option maxRecDepth 4096 in
private theorem cpaSendPostArm_sim (S : Setup) (b : QueryBudget) (opk : Bool) {nOn nRo nRoot : ℕ} {Γ : List AT}
    (s' : CSS.denote) (xA : (embedTy sendQTy).denote) (ρ : Env Γ)
    (hSh : AuthFixedShadowAt S b nOn nRo nRoot (cpaShadowFixed s'))
    (hOn : nOn + 1 ≤ (AuthKindFuels.ofBudget S b).K_on)
    (hRo : nRo + 1 ≤ (AuthKindFuels.ofBudget S b).K_ro) (hRt : nRoot + 1 ≤ (AuthKindFuels.ofBudget S b).K_ro) :
    let s0 := projVal cpaStTy s'.1
    Prod.map id forgetCpa <$> (cpaSendPostArmC S b opk).eval (.cons xA (.cons s' ρ)) =
      embedVal (.prod authRespTy cpaStTy) <$>
        ((fun out => match out with | .inl d => (d.1, (s0.1, d.2)) | .inr _ => ((aNone (Γ := [])).eval .nil, (s0.1,
            (s0.2.1, s0.2.2)))) <$>
          (cpaSendSlotB0 S b.q_total opk false).eval (.cons s0.1 (.cons s0.2.1 (.cons s0.2.2 (.cons
              (projVal sendQTy xA) .nil))))) ∧
    ∀ p ∈ support ((cpaSendPostArmC S b opk).eval (.cons xA (.cons s' ρ))),
      AuthFixedShadowAt S b (nOn + 1) (nRo + 1) (nRoot + 1) (cpaShadowFixed p.2) := by
  intro s0
  obtain ⟨hStep1, hValPost⟩ := cpaSendSlot_eval_step1 S b opk false s' xA ρ hSh hOn hRo hRt
    (fun idx ns fhst r => caseSumV (v r) (fun d => .ret (.pair (.fst (v d)) (.pair (v idx) (.snd (v d)))))
      (fun _ => .ret (.pair aNone (.pair (v idx) (.pair (v ns) (v fhst))))))
    (fun out => match out with | .inl d => (d.1, (s0.1, d.2)) | .inr _ => ((aNone (Γ := [])).eval .nil, (s0.1, (s0.2.1, s0.2.2))))
    (fun out => by cases out <;> rfl)
  dsimp only [cpaSendPostArmC, Comp.eval]; rw [hStep1]
  refine ⟨?_, fun p hp => ?_⟩
  · conv_rhs => rw [Functor.map_map, map_eq_bind_pure_comp]
    conv_lhs => rw [Functor.map_map]; erw [bind_map_left, map_bind]
    refine bind_congr_of_support _ _ _ fun out hout => ?_
    cases out with
    | inr _ => exact absurd (hValPost _ hout).1 Bool.false_ne_true
    | inl d0 =>
      obtain ⟨_, hSync, _⟩ := cpaSendInlShadow_sync S b false s' d0 (.snd .v2) (.cons xA
          (.cons s' ρ)) hSh hRo hRt (hValPost _ hout) rfl
      erw [hSync, pure_bind, map_pure]; rfl
  · rw [Functor.map_map] at hp; erw [bind_map_left, mem_support_bind_iff] at hp
    rcases hp with ⟨out, hout, hp'⟩
    cases out with
    | inr _ => exact absurd (hValPost _ hout).1 Bool.false_ne_true
    | inl d0 =>
      obtain ⟨_, hSync, hSh'⟩ := cpaSendInlShadow_sync S b false s' d0 (.snd .v2) (.cons xA
          (.cons s' ρ)) hSh hRo hRt (hValPost _ hout) rfl
      erw [hSync, pure_bind, mem_support_pure_iff] at hp'; subst hp'; exact hSh'

private theorem cpa_caseSum_v0_inl {A B R : AT} {Γ : List AT}
    (l : CA (A :: .sum A B :: Γ) R) (r : CA (B :: .sum A B :: Γ) R)
    (a : A.denote) (ρ : Env Γ) :
    (Comp.caseSum .v0 l r).eval (.cons (Sum.inl a) ρ) = l.eval (.cons a (.cons (Sum.inl a) ρ)) := rfl

private theorem cpa_caseSum_v0_inr {A B R : AT} {Γ : List AT}
    (l : CA (A :: .sum A B :: Γ) R) (r : CA (B :: .sum A B :: Γ) R)
    (b : B.denote) (ρ : Env Γ) :
    (Comp.caseSum .v0 l r).eval (.cons (Sum.inr b) ρ) = r.eval (.cons b (.cons (Sum.inr b) ρ)) := rfl

set_option linter.constructorNameAsVariable false in
set_option maxRecDepth 4096 in
private theorem cpaSendPreArm_sim (S : Setup) (b : QueryBudget) (opk : Bool) {nOn nRo nRoot : ℕ} {Γ : List AT}
    (s' : CSS.denote) (xA : (embedTy sendQTy).denote) (ρ : Env Γ)
    (hSh : AuthFixedShadowAt S b nOn nRo nRoot (cpaShadowFixed s'))
    (hOn : nOn + 1 ≤ (AuthKindFuels.ofBudget S b).K_on)
    (hRo : nRo + 1 ≤ (AuthKindFuels.ofBudget S b).K_ro) (hRt : nRoot + 1 ≤ (AuthKindFuels.ofBudget S b).K_ro) :
    let s0 := projVal cpaStTy s'.1
    forgetPreOut id forgetCpa <$> (cpaSendPreArmC S b opk).eval (.cons xA (.cons s' ρ)) =
      embedVal cpaPreTy <$>
        ((fun out => match out with | .inl d => Sum.inl (d.1, (s0.1, d.2)) | .inr p => Sum.inr (p.1, (p.2.1, (s0.1,
            p.2.2)))) <$>
          (cpaSendSlotB0 S b.q_total opk true).eval (.cons s0.1 (.cons s0.2.1 (.cons s0.2.2 (.cons
              (projVal sendQTy xA) .nil))))) ∧
    (∀ vOut s'₁, .inl (vOut, s'₁) ∈ support ((cpaSendPreArmC S b opk).eval (.cons xA (.cons s' ρ))) →
      AuthFixedShadowAt S b (nOn + 1) (nRo + 1) (nRoot + 1) (cpaShadowFixed s'₁)) ∧
    (∀ c_out p' s'₁, .inr (c_out, p', s'₁) ∈ support ((cpaSendPreArmC S b opk).eval (.cons xA (.cons s' ρ))) →
      cpaShadowFixed s'₁ = cpaShadowFixed s' ∧ CpaPausePayloadOk nOn nRo nRoot p' s'₁) := by
  intro s0
  obtain ⟨hStep1, hValPost⟩ := cpaSendSlot_eval_step1 S b opk true s' xA ρ hSh hOn hRo hRt
    (fun idx _ _ r => caseSumV (v r) (fun d => .ret (.inl (.pair (.fst (v d)) (.pair (v idx) (.snd (v d))))))
      (fun p => .ret (.inr (.pair (.fst (v p)) (.pair (.fst (.snd (v p))) (.pair (v idx) (.snd (.snd (v p)))))))))
    (fun out => match out with | .inl d => Sum.inl (d.1, (s0.1, d.2)) | .inr p => Sum.inr (p.1, (p.2.1, (s0.1, p.2.2))))
    (fun out => by cases out <;> rfl)
  have hEmbedS : embedVal FHT s0.2.2 = s'.1.2.2 := embedVal_projVal FHT s'.1.2.2
  have hBaseEq : embedVal authStateTy s0.2.2.1.1 = s'.1.2.2.1.1 := embedVal_projVal authStateTy s'.1.2.2.1.1
  let CPTy := embedTy cpaPreTy
  set m := (cpaSendSlotB0 S b.q_total opk true).eval
    (.cons s0.1 (.cons s0.2.1 (.cons s0.2.2 (.cons (projVal sendQTy xA) .nil))))
  set f : cpaSlotSendResTy.denote → cpaPreTy.denote :=
    fun out => match out with | .inl d => Sum.inl (d.1, (s0.1, d.2)) | .inr p => Sum.inr (p.1, (p.2.1, (s0.1, p.2.2)))
  set K : CA (CPTy :: authSendQAtomicTy :: CSS :: Γ) (.sum (.prod (authCodec S).R CSS) cpaPrePauseOutAtomicTy) :=
    .caseSum .v0
      (.bind (syncRoBothC (AuthKindFuels.ofBudget S b).K_cap (fixedRoCacheE (.snd (.snd (.snd .v0))))
          (fixedRootRoCacheE (.snd (.snd (.snd .v0)))) (.snd .v3))
        (.ret (.inl (.pair (.fst .v1) (.pair (.snd .v1) .v0)))))
      (.ret (.inr (.pair (.fst .v0) (.pair (.fst (.snd .v0)) (.pair (.snd (.snd .v0)) (.snd .v3))))))
  have hArmEval : (cpaSendPreArmC S b opk).eval (.cons xA (.cons s' ρ)) =
      m >>= fun out => K.eval (.cons (embedVal cpaPreTy (f out)) (.cons xA (.cons s' ρ))) := by
    dsimp only [cpaSendPreArmC, Comp.eval]
    rw [hStep1, Functor.map_map, map_eq_bind_pure_comp, bind_assoc]
    simp only [pure_bind, Function.comp_def]; rfl
  have hInlEval : ∀ d0, CpaSendSlotPost nOn true s0.2.2 (.inl d0) →
      ∃ avls' : roBothAvlTy.denote,
        K.eval (.cons (embedVal cpaPreTy (f (.inl d0))) (.cons xA (.cons s' ρ))) =
          pure (Sum.inl ((embedVal (.prod authRespTy cpaStTy) (d0.1, (s0.1, d0.2))).1,
            ((embedVal (.prod authRespTy cpaStTy) (d0.1, (s0.1, d0.2))).2, avls')) :
            (((authCodec S).R.prod CSS).sum cpaPrePauseOutAtomicTy).denote) ∧
        AuthFixedShadowAt S b (nOn + 1) (nRo + 1) (nRoot + 1)
          ((embedVal (.prod authRespTy cpaStTy) (d0.1, (s0.1, d0.2))).2.2.2, avls') := by
    intro d0 hPost
    let dA := embedVal (.prod authRespTy cpaStTy) (d0.1, (s0.1, d0.2))
    obtain ⟨avls', hSync, hSh'⟩ := cpaSendInlShadow_sync S b true s' d0 (.snd .v3)
      (.cons (t := CPTy) (Sum.inl dA) (.cons xA (.cons s' ρ))) hSh hRo hRt hPost rfl
    refine ⟨avls', ?_, hSh'⟩
    have hEmbInl : embedVal cpaPreTy (f (.inl d0)) = Sum.inl dA := rfl
    rw [hEmbInl]; dsimp only [K]; rw [cpa_caseSum_v0_inl]
    dsimp only [Comp.eval]
    have hSync' : (syncRoBothC (I := pqAuthPrimIface) (AuthKindFuels.ofBudget S b).K_cap
        (fixedRoCacheE (.snd (.snd (.snd .v0)))) (fixedRootRoCacheE (.snd (.snd (.snd .v0))))
        (.snd .v3)).eval (.cons dA (.cons (t := CPTy) (Sum.inl dA) (.cons xA (.cons s' ρ)))) = pure avls' :=
      hSync
    rw [hSync', pure_bind]; rfl
  have hInrEval : ∀ p0,
      K.eval (.cons (embedVal cpaPreTy (f (.inr p0))) (.cons xA (.cons s' ρ))) =
        pure (Sum.inr (embedVal cpaChOutTy p0.1,
          (embedVal cpaPayloadTy p0.2.1, (embedVal cpaStTy (s0.1, p0.2.2), s'.2))) :
          (((authCodec S).R.prod CSS).sum cpaPrePauseOutAtomicTy).denote) := by
    intro p0
    let pA := embedVal (.prod cpaChOutTy (.prod cpaPayloadTy cpaStTy)) (p0.1, (p0.2.1, (s0.1, p0.2.2)))
    have hEmbInr : embedVal cpaPreTy (f (.inr p0)) = Sum.inr pA := rfl
    rw [hEmbInr]; dsimp only [K]; rw [cpa_caseSum_v0_inr]; rfl
  refine ⟨?_, fun vOut s'₁ hmem => ?_, fun c_out p' s'₁ hmem => ?_⟩
  · rw [hArmEval, map_bind, Functor.map_map, map_eq_bind_pure_comp]
    refine bind_congr_of_support m _ _ fun out hout => ?_
    cases out with
    | inl d0 =>
      obtain ⟨avls', hEv, _⟩ := hInlEval d0 (hValPost _ hout)
      rw [hEv, map_pure]; rfl
    | inr p0 =>
      rw [hInrEval p0, map_pure]; rfl
  · rw [hArmEval, mem_support_bind_iff] at hmem
    rcases hmem with ⟨out, hout, hmem'⟩
    cases out with
    | inl d0 =>
      obtain ⟨avls', hEv, hSh'⟩ := hInlEval d0 (hValPost _ hout)
      rw [hEv, mem_support_pure_iff] at hmem'
      rcases Prod.mk.inj (Sum.inl.inj hmem') with ⟨_, rfl⟩; exact hSh'
    | inr p0 =>
      rw [hInrEval p0, mem_support_pure_iff] at hmem'; nomatch hmem'
  · rw [hArmEval, mem_support_bind_iff] at hmem
    rcases hmem with ⟨out, hout, hmem'⟩
    cases out with
    | inl d0 =>
      obtain ⟨avls', hEv, _⟩ := hInlEval d0 (hValPost _ hout)
      rw [hEv, mem_support_pure_iff] at hmem'; nomatch hmem'
    | inr p0 =>
      rcases hValPost _ hout with ⟨_, hFhstEq, hPlRo, hPlRt⟩
      rw [hInrEval p0, mem_support_pure_iff] at hmem'
      rcases Prod.mk.inj (Sum.inr.inj hmem') with ⟨_, hpRest⟩; rcases Prod.mk.inj hpRest with ⟨rfl, rfl⟩
      have hShEq : cpaShadowFixed (embedVal cpaStTy (s0.1, p0.2.2), s'.2) = cpaShadowFixed s' := by
        change (embedVal FHT p0.2.2.2, s'.2) = (s'.1.2.2, s'.2); rw [hFhstEq, hEmbedS]
      exact ⟨hShEq,
        by rw [cpaPayloadRoCache_embedVal, hPlRo, ← atomRoCache_embedVal, hBaseEq, hShEq]; rfl,
        by rw [cpaPayloadRootRoCache_embedVal, hPlRt, ← atomRootRoCache_embedVal, hBaseEq, hShEq]; rfl⟩

set_option linter.constructorNameAsVariable false in
private theorem cpa_hInit (S : Setup) (b : QueryBudget) (x : Ty.unit.denote) :
    Prod.map id forgetCpa <$> (aeadCpa1KeyKindProg S b).init.eval (.cons x .nil) =
      (aeadCpaOldAtomicProg S b).init.eval (.cons x .nil) ∧
    ∀ as' ∈ support ((aeadCpa1KeyKindProg S b).init.eval (.cons x .nil)), AuthCpaInv S b 0 as'.2 := by
  refine ⟨by simp only [aeadCpa1KeyKindProg, aeadCpaOldAtomicProg, forgetCpa, cpaKindInitC, liftAuth2Stage,
      aeadCpaRedProg1Key, Comp.eval, Expr.eval, Env.get, Expr.v0, map_bind, map_pure, Prod.map_apply, id_eq, Prod.mk.eta, bind_pure],
    fun as' has' => ?_⟩
  cases x; dsimp only [aeadCpa1KeyKindProg, cpaKindInitC, Comp.eval] at has'
  erw [mem_support_bind_iff] at has'; rcases has' with ⟨usA, husA, has'⟩
  simp only [Expr.eval, Env.get, Expr.v0] at has'; erw [mem_support_pure_iff] at has'; subst has'
  obtain ⟨us, hus, rfl⟩ := mem_support_mapComp_tlAuthPrim (cpaInitC S b.q_total) (.cons () .nil) usA husA
  obtain ⟨hBnd, hRo0, hRt0⟩ := cpaInitC_preserves S b.q_total us hus
  refine ⟨AuthCounterInv.zero b, (AuthFixedAtomOnlineBounded.iff_embedVal us.2.2.2).mpr hBnd,
    by change (atomRoCache (embedVal authStateTy us.2.2.2.1.1)).length ≤ _; rw [atomRoCache_embedVal, hRo0]; exact Nat.zero_le _,
    by change (atomRootRoCache (embedVal authStateTy us.2.2.2.1.1)).length ≤ _; rw [atomRootRoCache_embedVal, hRt0]; exact Nat.zero_le _,
    AuthCoreKSimRo.emptyRoBothAvlE_roBothShadowRel _ _ _
      (by change atomRoCache (embedVal authStateTy us.2.2.2.1.1) = []; rw [atomRoCache_embedVal, hRo0])
      (by change atomRootRoCache (embedVal authStateTy us.2.2.2.1.1) = []; rw [atomRootRoCache_embedVal, hRt0])⟩

set_option linter.constructorNameAsVariable false in
private theorem cpa_hChDone (S : Setup) (b : QueryBudget) (c : Fin 4 → ℕ) (s' : CSS.denote) (bOut : Bool)
    (_hc : ∀ j, c j ≤ authSimBounds b j) (_hInv : AuthCpaInv S b c s') :
    (aeadCpa1KeyKindProg S b).chDone.eval (.cons s' (.cons bOut .nil)) =
      (aeadCpaOldAtomicProg S b).chDone.eval (.cons (forgetCpa s') (.cons bOut .nil)) := by
  simp only [aeadCpa1KeyKindProg, aeadCpaOldAtomicProg, forgetCpa, cpaKindChDoneC, liftAuth2Stage,
    aeadCpaRedProg1Key, Comp.eval, Expr.eval, Env.get, Expr.v0, pure_bind]
  exact compRename_eval (mapComp tlAuthPrim cpaDefaultChC) (fun {a} => dropShadow1)
    (.cons s'.1 (.cons bOut .nil)) (.cons s'.1 (.cons s' (.cons bOut .nil)))
    fun | .zero => rfl | .succ .zero => rfl | .succ (.succ v) => nomatch v

private theorem cpaKindResumeC_eval (S : Setup) (s' : CSS.denote)
    (p' : (embedTy cpaPayloadTy).denote) (y : (Ty.opt (PB authMaxWireLen)).denote) :
    (cpaKindResumeC S).eval (.cons s' (.cons p' (.cons y .nil))) =
      ((mapComp tlAuthPrim cpaResumeC).eval (.cons s'.1 (.cons p' (.cons y .nil))) >>=
        fun r => (pure (r.1, (r.2, s'.2)) : OracleComp _ (((authCodec S).R.prod CSS).denote))) := by
  unfold cpaKindResumeC
  simp only [Comp.eval, Expr.eval, Env.get, Expr.v0, Expr.v1, pure_bind]
  refine congrArg (· >>= _) ?_
  refine compRename_eval (mapComp tlAuthPrim cpaResumeC) (fun {a} => dropShadow1)
    (.cons s'.1 (.cons p' (.cons y .nil))) (.cons s'.1 (.cons s' (.cons p' (.cons y .nil)))) ?_
  intro a v
  cases v with
  | zero => rfl
  | succ v => cases v with
    | zero => rfl
    | succ v => cases v with
      | zero => rfl
      | succ v => nomatch v

set_option linter.constructorNameAsVariable false in
set_option maxHeartbeats 600000 in
private theorem cpa_hResume (S : Setup) (b : QueryBudget) (c : Fin 4 → ℕ)
    (p' : (embedTy cpaPayloadTy).denote) (s' : CSS.denote) (y : (Ty.opt (PB authMaxWireLen)).denote)
    (_hc : ∀ j, c j ≤ authSimBounds b j) (hPause : AuthCpaPauseInv S b c p' s') :
    Prod.map id forgetCpa <$> (aeadCpa1KeyKindProg S b).resume.eval (.cons s' (.cons p' (.cons y .nil))) =
      (aeadCpaOldAtomicProg S b).resume.eval (.cons (forgetCpa s') (.cons p' (.cons y .nil))) ∧
    ∀ vs' ∈ support ((aeadCpa1KeyKindProg S b).resume.eval (.cons s' (.cons p'
        (.cons y .nil)))), AuthCpaInv S b c vs'.2 := by
  unfold aeadCpa1KeyKindProg aeadCpaOldAtomicProg liftAuth2Stage aeadCpaRedProg1Key
  let ρAtom : Env (embedCtx [cpaStTy, cpaPayloadTy, .opt (B authMaxWireLen)]) := .cons s'.1 (.cons p' (.cons y .nil))
  rw [cpaKindResumeC_eval S s' p' y]
  refine ⟨by rw [map_bind]; exact (congrArg (_ >>= ·) (funext fun ⟨_, _⟩ => by simp only [map_pure]; rfl)).trans (bind_pure _),
    fun vs' hvs => ?_⟩
  rw [mem_support_bind_iff] at hvs; rcases hvs with ⟨r, hr, hvs'⟩; rw [mem_support_pure_iff] at hvs'; subst hvs'
  obtain ⟨rv, hrv, rfl⟩ := mem_support_mapComp_tlAuthPrim cpaResumeC ρAtom r hr; clear hr
  have hs0 : embedVal cpaStTy (projVal cpaStTy s'.1) = s'.1 := embedVal_projVal cpaStTy s'.1
  have hp0 : embedVal cpaPayloadTy (projVal cpaPayloadTy p') = p' := embedVal_projVal cpaPayloadTy p'
  change rv ∈ support (cpaResumeC.eval (.cons (projVal cpaStTy s'.1) (.cons (projVal cpaPayloadTy p') (.cons (projVal
      (.opt (B authMaxWireLen)) y) .nil)))) at hrv
  generalize projVal cpaStTy s'.1 = s0 at hrv hs0; generalize projVal cpaPayloadTy p' = p0 at hrv hp0
  generalize projVal (.opt (B authMaxWireLen)) y = y0 at hrv
  have hb0 : AuthFixedValOnlineBounded (c 0 - 1) s0.2.2 :=
    (AuthFixedAtomOnlineBounded.iff_embedVal s0.2.2).mp ((show embedVal FHT s0.2.2 = s'.1.2.2 by rw [← hs0]; rfl).symm ▸ hPause.shadow_pre.online_le)
  revert rv hrv; unfold cpaResumeC
  refine support_prf_letV fun idx _ => support_prf_letV fun fhst hfhst => support_prf_bindV fun rsf hrsf => support_prf_ret ?_
  have hfhst_eq : fhst = s0.2.2 := by simp only [hfhst, Expr.eval, env_get_succ, env_get_zero]
  let ρVal : Env [FHT, .nat, cpaStTy, cpaPayloadTy, .opt (B authMaxWireLen)] := .cons fhst (.cons idx (.cons s0
      (.cons p0 (.cons y0 .nil))))
  obtain ⟨hOnVal, hRoVal, hRtVal⟩ := finishCpaC_preserves (Var.zero : Var [FHT, .nat, cpaStTy, cpaPayloadTy,
      .opt (B authMaxWireLen)] FHT)
    (.bool true) (.bool true) (.var (.succ (.succ (.succ .zero)))) (getDBytes (.var (.succ (.succ (.succ
        (.succ .zero))))))
    ρVal (hfhst_eq ▸ hb0) rsf hrsf
  have hp_eval : (Expr.var (.succ (.succ (.succ .zero))) : E [FHT, .nat, cpaStTy, cpaPayloadTy,
      .opt (B authMaxWireLen)] cpaPayloadTy).eval ρVal = p0 := rfl
  rw [hp_eval] at hRoVal hRtVal
  have hRoEq : atomRoCache (embedVal authStateTy rsf.2.1.1) = atomRoCache s'.1.2.2.1.1 := by
    rw [atomRoCache_embedVal, hRoVal, ← cpaPayloadRoCache_embedVal p0, hp0]; exact hPause.payload_ok.ro_eq
  have hRtEq : atomRootRoCache (embedVal authStateTy rsf.2.1.1) = atomRootRoCache s'.1.2.2.1.1 := by
    rw [atomRootRoCache_embedVal, hRtVal, ← cpaPayloadRootRoCache_embedVal p0, hp0]; exact hPause.payload_ok.root_eq
  have hc0 : (c 0 - 1) + 1 = c 0 := by have := hPause.one_le_on; omega
  refine ⟨hPause.counter_inv, ?_⟩
  change AuthFixedShadowAt S b (c 0) (c 0 + c 1) (c 0 + c 2) (embedVal FHT rsf.2, s'.2)
  have hBaseEq : (embedVal FHT rsf.2, s'.2).1.1.1 = embedVal authStateTy rsf.2.1.1 := rfl
  exact ⟨(AuthFixedAtomOnlineBounded.iff_embedVal rsf.2).mpr (hc0 ▸ hOnVal),
    by rw [hBaseEq, hRoEq]; exact Nat.le_trans hPause.shadow_pre.ro_len_le (by omega),
    by rw [hBaseEq, hRtEq]; exact Nat.le_trans hPause.shadow_pre.root_len_le (by omega),
    ⟨by rw [hBaseEq, hRoEq, hRtEq]; exact hPause.shadow_pre.ro_shadow.both_valid,
     by rw [hBaseEq, hRoEq]; exact hPause.shadow_pre.ro_shadow.ro_nodup,
     by rw [hBaseEq, hRtEq]; exact hPause.shadow_pre.ro_shadow.root_nodup⟩⟩

set_option linter.constructorNameAsVariable false in
private theorem cpa_hFinish (S : Setup) (b : QueryBudget) (c : Fin 4 → ℕ) (s' : CSS.denote) (bOut : Bool)
    (y : (Ty.opt (PB authMaxWireLen)).denote) (_hc : ∀ j, c j ≤ authSimBounds b j) (hInv : AuthCpaInv S b c s') :
    (aeadCpa1KeyKindProg S b).finish.eval (.cons s' (.cons bOut (.cons y .nil))) =
      (aeadCpaOldAtomicProg S b).finish.eval (.cons (forgetCpa s') (.cons bOut (.cons y .nil))) := by
  simp only [aeadCpa1KeyKindProg, aeadCpaOldAtomicProg, forgetCpa, cpaKindFinishC, liftAuth2Stage,
    aeadCpaRedProg1Key, Comp.eval, Expr.eval, Env.get, Expr.v0, pure_bind]
  rw [compRename_eval (mapComp tlAuthPrim (cpaFinishC S (AuthKindFuels.ofBudget S b).K_on)) (fun {a} => dropShadow1)
    (.cons s'.1 (.cons bOut (.cons y .nil))) (.cons s'.1 (.cons s' (.cons bOut (.cons y .nil))))
    fun | .zero => rfl | .succ .zero => rfl | .succ (.succ .zero) => rfl | .succ (.succ (.succ v)) => nomatch v]
  apply mapComp_tlAuthPrim_congr
  dsimp only [cpaFinishC, projEnv]
  simp only [prf_letV_eval, Expr.eval, Env.get, ahsfHybrid]
  obtain ⟨hVal, _, _⟩ := shadow_val_bounds hInv.shadow_ok
  exact AuthCoreKSimArms.finalizeAuthFixedKDsl_fuel_eq S b (projVal FHT s'.1.2.2).1 bOut true _
    hVal.base_le hVal.initKemRecs_le hVal.recvKemRecs_le hVal.idealSessions_le (by have := hInv.counter_inv.on_le; dsimp only [AuthKindFuels.ofBudget]; omega)

private theorem cpaNonSendRhs_bridge {arg : PT} (stepOld : CP [FHT, arg] RSF) (s' : CSS.denote) (x0 : arg.denote) :
    let s0 := projVal cpaStTy s'.1
    (fun rsf => (rsf.1, (s'.1.1, (s'.1.2.1, rsf.2)))) <$> (mapComp tlAuthPrim stepOld).eval (.cons s'.1.2.2 (.cons
        (embedVal arg x0) .nil)) =
    embedVal (.prod authRespTy cpaStTy) <$> ((fun rsf0 => (rsf0.1, (s0.1, (s0.2.1, rsf0.2)))) <$> stepOld.eval
        (.cons s0.2.2 (.cons x0 .nil))) := by
  intro s0; have hs : s'.1 = embedVal cpaStTy s0 := (embedVal_projVal cpaStTy s'.1).symm
  have hs1 : s'.1.1 = s0.1 := by rw [hs]; rfl
  have hs21 : s'.1.2.1 = s0.2.1 := by rw [hs]; rfl
  have hs22 : s'.1.2.2 = embedVal FHT s0.2.2 := by rw [hs]; rfl
  rw [hs1, hs21, hs22, mapComp_tlAuthPrim_eval_embed stepOld (.cons s0.2.2 (.cons x0 .nil)), Functor.map_map,
      Functor.map_map]
  rfl

private theorem eval_inl_wrapCpaSlot {K_ctx Γ₁ Γ₂ : List PT} [h₁ : Ext Γ₁ K_ctx] [h₂ : Ext Γ₂ K_ctx]
    (idx : Var Γ₁ .nat) (ns : Var Γ₂ .nat) (m : CP K_ctx RSF) (env : Env K_ctx) :
    (bindV (wrapCpaSlot idx ns m) fun r => .ret (.inl (v r)) : CP K_ctx cpaPreTy).eval env =
    (fun rsf => Sum.inl (rsf.1, (env.get (h₁.wk idx), (env.get (h₂.wk ns), rsf.2)))) <$> m.eval env := by
  dsimp only [wrapCpaSlot]; rw [prf_bindV_eval, prf_bindV_eval, map_eq_bind_pure_comp, bind_assoc]
  exact congrArg (_ >>= ·) (funext fun _ => pure_bind _ _)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
private theorem cpaRecvC_ren2_poly (S : Setup) (K : ℕ) (opk : Bool) {Γ₁ Γ₂ Δ : List PT} [h₁ : Ext Γ₁ Δ] [h₂ : Ext Γ₂ Δ]
    (fhst : Var Γ₁ FHT) (x : Var Γ₂ recvQTy) :
    compRename (ren2 (h₁.wk fhst) (h₂.wk x)) (step2
        (cpaRecvC S K opk)) = cpaRecvC S K opk fhst x := by cases opk <;> rfl

attribute [local irreducible] cpaRecvC cpaRecvArmC

private def cpaPostStepValEval (S : Setup) (K : ℕ) (s0 : cpaStTy.denote) (t : AuthQuery S) :
    OracleComp PrimBaseSpec (Ty.prod authRespTy cpaStTy).denote :=
  let wrapNS {arg : PT} (stepOld : CP [FHT, arg] RSF) (x0 : arg.denote) :=
    (fun rsf0 => (rsf0.1, (s0.1, (s0.2.1, rsf0.2)))) <$> stepOld.eval (.cons s0.2.2 (.cons x0 .nil))
  let wrapSend (opk : Bool) (x0 : sendQTy.denote) :=
    (fun out => match out with | .inl d => (d.1, (s0.1, d.2)) | .inr _ => ((aNone (Γ := [])).eval .nil, (s0.1, (s0.2.1, s0.2.2)))) <$>
      (cpaSendSlotB0 S K opk false).eval (.cons s0.1 (.cons s0.2.1 (.cons s0.2.2 (.cons x0 .nil))))
  match t with
  | .initPrin u => wrapNS (step2 (initPrin1KeyFixedB K)) u.val
  | .corruptIK u => wrapNS (step2 (corruptFixedB K)) u.val
  | .genSPK u j => wrapNS (step2 (genSpkFixedB K)) (u.val, j.val)
  | .genOPK u j o => wrapNS (step2 (genOpkFixedB K)) (u.val, (j.val, o.val))
  | .sendOPK u i bu m0 m1 => wrapSend true (u.val, (i.val, (bundleV bu, (m0, m1))))
  | .sendNoOPK u i bu m0 m1 => wrapSend false (u.val, (i.val, (bundleV bu, (m0, m1))))
  | .recvOPK k j o msg => wrapNS (step2 (cpaRecvC S K true)) (k.val, (j.val, (o.val, preKeyMsgV msg)))
  | .recvNoOPK k j l msg => wrapNS (step2 (cpaRecvC S K false)) (k.val, (j.val, (l.val, preKeyMsgV msg)))
  | .roQuery sec => wrapNS (step2 (roFixedB K)) sec
  | .roRootQuery rk dh => wrapNS (step2 (roRootFixedB K)) (rk, dh)
  | .revealDhSecrets => pure ((aNone (Γ := [])).eval .nil, (s0.1, (s0.2.1, s0.2.2)))
  | .registerKey sk => wrapNS (step2 registerFixedB) sk

private def cpaPreStepValEval (S : Setup) (K : ℕ) (s0 : cpaStTy.denote) (t : AuthQuery S) : OracleComp PrimBaseSpec cpaPreTy.denote :=
  let wrapSendPre (opk : Bool) (x0 : sendQTy.denote) :=
    (fun out => match out with | .inl d => Sum.inl (d.1, (s0.1, d.2)) | .inr p => Sum.inr (p.1, (p.2.1, (s0.1,
        p.2.2)))) <$>
      (cpaSendSlotB0 S K opk true).eval (.cons s0.1 (.cons s0.2.1 (.cons s0.2.2 (.cons x0 .nil))))
  match t with
  | .sendOPK u i bu m0 m1 => wrapSendPre true (u.val, (i.val, (bundleV bu, (m0, m1))))
  | .sendNoOPK u i bu m0 m1 => wrapSendPre false (u.val, (i.val, (bundleV bu, (m0, m1))))
  | _ => Sum.inl <$> cpaPostStepValEval S K s0 t

private theorem prf_caseSumV_inl {Γ : List PT} {τ₁ τ₂ τ : PT} (s : E Γ (.sum τ₁ τ₂))
    (kl : Var (τ₁ :: Γ) τ₁ → CP (τ₁ :: Γ) τ) (kr : Var (τ₂ :: Γ) τ₂ → CP (τ₂ :: Γ) τ) (env : Env Γ) {a : τ₁.denote}
    (hs : s.eval env = .inl a) : (caseSumV s kl kr).eval env = (kl .zero).eval (.cons a env) := by
  dsimp only [caseSumV, Comp.eval]; rw [hs]

private theorem prf_caseSumV_inr {Γ : List PT} {τ₁ τ₂ τ : PT} (s : E Γ (.sum τ₁ τ₂))
    (kl : Var (τ₁ :: Γ) τ₁ → CP (τ₁ :: Γ) τ) (kr : Var (τ₂ :: Γ) τ₂ → CP (τ₂ :: Γ) τ) (env : Env Γ) {b : τ₂.denote}
    (hs : s.eval env = .inr b) : (caseSumV s kl kr).eval env = (kr .zero).eval (.cons b env) := by
  dsimp only [caseSumV, Comp.eval]; rw [hs]

set_option hygiene false in
local macro "cpa_step_ns" f:term : tactic => `(tactic| (
  rw [eval_inl_wrapCpaSlot, compRename_ren2_eval (c0 := step2 $f)
    (vA := Ext.wk (Γ := [FHT, .nat, .nat, cpaStTy, authQueryTy]) .zero) (vB := .zero)]
  · cases allowPause <;> simp only [↓reduceIte, Bool.false_eq_true, cpaPreStepValEval, cpaPostStepValEval, ext_step_wk, ext_refl_wk, env_get_succ, env_get_zero, Functor.map_map]
  · rfl))

set_option maxRecDepth 4096 in
set_option linter.constructorNameAsVariable false in
private theorem cpaStep1KeyC_eval_qenc (S : Setup) (K : ℕ) (allowPause : Bool) (s0 : cpaStTy.denote) (t : AuthQuery S) :
    (cpaStep1KeyC S K allowPause).eval (.cons s0 (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc t) .nil)) =
      if allowPause then cpaPreStepValEval S K s0 t else Sum.inl <$> cpaPostStepValEval S K s0 t := by
  dsimp only [cpaStep1KeyC]; (iterate 3 rw [prf_letV_eval]); dsimp only [Expr.eval, Env.get, cpaNonSendSlot1KeyC]
  cases t with
  | initPrin _ => rw [prf_caseSumV_inl _ _ _ _ rfl]; cpa_step_ns (initPrin1KeyFixedB K)
  | corruptIK _ => rw [prf_caseSumV_inr _ _ _ _ rfl, prf_caseSumV_inl _ _ _ _ rfl]; cpa_step_ns (corruptFixedB K)
  | genSPK _ _ =>
    (iterate 2 rw [prf_caseSumV_inr _ _ _ _ rfl]); rw [prf_caseSumV_inl _ _ _ _ rfl]; cpa_step_ns (genSpkFixedB K)
  | genOPK _ _ _ =>
    (iterate 3 rw [prf_caseSumV_inr _ _ _ _ rfl]); rw [prf_caseSumV_inl _ _ _ _ rfl]; cpa_step_ns (genOpkFixedB K)
  | sendOPK _ _ _ _ _ =>
    (iterate 4 rw [prf_caseSumV_inr _ _ _ _ rfl])
    rw [prf_caseSumV_inl _ _ _ _ rfl, prf_bindV_eval, compRename_ren4_eval (cpaSendSlotB_opk_ren4 S K allowPause)]
    cases allowPause <;> (simp only [↓reduceIte, Bool.false_eq_true, cpaPreStepValEval, cpaPostStepValEval, Env.get,
        map_eq_bind_pure_comp, bind_assoc]; exact congrArg (_ >>= ·) (funext fun out => by cases out <;> rfl))
  | sendNoOPK _ _ _ _ _ =>
    (iterate 5 rw [prf_caseSumV_inr _ _ _ _ rfl])
    rw [prf_caseSumV_inl _ _ _ _ rfl, prf_bindV_eval, compRename_ren4_eval (cpaSendSlotB_noOpk_ren4 S K allowPause)]
    cases allowPause <;> (simp only [↓reduceIte, Bool.false_eq_true, cpaPreStepValEval, cpaPostStepValEval, Env.get,
        map_eq_bind_pure_comp, bind_assoc]; exact congrArg (_ >>= ·) (funext fun out => by cases out <;> rfl))
  | recvOPK _ _ _ _ =>
    (iterate 6 rw [prf_caseSumV_inr _ _ _ _ rfl])
    rw [prf_caseSumV_inl _ _ _ _ rfl, eval_inl_wrapCpaSlot, compRename_ren2_eval (cpaRecvC_ren2_poly S K true _ _)]
    cases allowPause <;> simp only [↓reduceIte, Bool.false_eq_true, cpaPreStepValEval, cpaPostStepValEval, ext_step_wk, ext_refl_wk, env_get_succ, env_get_zero, Functor.map_map]
  | recvNoOPK _ _ _ _ =>
    (iterate 7 rw [prf_caseSumV_inr _ _ _ _ rfl])
    rw [prf_caseSumV_inl _ _ _ _ rfl, eval_inl_wrapCpaSlot, compRename_ren2_eval (cpaRecvC_ren2_poly S K false _ _)]
    cases allowPause <;> simp only [↓reduceIte, Bool.false_eq_true, cpaPreStepValEval, cpaPostStepValEval, ext_step_wk, ext_refl_wk, env_get_succ, env_get_zero, Functor.map_map]
  | roQuery _ =>
    (iterate 8 rw [prf_caseSumV_inr _ _ _ _ rfl]); rw [prf_caseSumV_inl _ _ _ _ rfl]; cpa_step_ns (roFixedB K)
  | roRootQuery _ _ =>
    (iterate 9 rw [prf_caseSumV_inr _ _ _ _ rfl]); rw [prf_caseSumV_inl _ _ _ _ rfl]; cpa_step_ns (roRootFixedB K)
  | revealDhSecrets =>
    (iterate 10 rw [prf_caseSumV_inr _ _ _ _ rfl]); rw [prf_caseSumV_inl _ _ _ _ rfl, prf_bindV_eval]
    cases allowPause <;> (simp only [↓reduceIte, Bool.false_eq_true, cpaPreStepValEval, cpaPostStepValEval, Comp.eval,
        v, Expr.eval, ext_step_wk, ext_refl_wk, env_get_succ, env_get_zero, pure_bind, map_pure]; rfl)
  | registerKey _ => (iterate 11 rw [prf_caseSumV_inr _ _ _ _ rfl]); cpa_step_ns registerFixedB

private theorem cpaPost1KeyC_eval_qenc (S : Setup) (K : ℕ) (s0 : cpaStTy.denote) (t : AuthQuery S) :
    (cpaPost1KeyC S K).eval (.cons s0 (.cons
        ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc t) .nil)) = cpaPostStepValEval S K s0 t := by
  dsimp only [cpaPost1KeyC]; rw [prf_bindV_eval, cpaStep1KeyC_eval_qenc S K false]
  simp only [Bool.false_eq_true, ↓reduceIte]; erw [bind_map_left]
  simp only [caseSumV, Comp.eval, v, Expr.eval, ext_refl_wk, env_get_zero, bind_pure]

private def dispatchAuthQByQuery {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {S : Setup} {Γ : List AT} {out : AT} (ρ : Env Γ) (t : AuthQuery S)
    (aIP aC : Comp pqAtomicOps I (.nat :: Γ) out) (aGS : Comp pqAtomicOps I (.prod .nat .nat :: Γ) out)
    (aGO : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: Γ) out) (aSO aSN : Comp pqAtomicOps I
        (authSendQAtomicTy :: Γ) out)
    (aRO aRN : Comp pqAtomicOps I (authRecvQAtomicTy :: Γ) out) (aRo : Comp pqAtomicOps I (PB 192 :: Γ) out)
    (aRt : Comp pqAtomicOps I (.prod (PB 32) (PB 32) :: Γ) out) (aRev : Comp pqAtomicOps I (.unit :: Γ) out)
    (aReg : Comp pqAtomicOps I (PB 32 :: Γ) out) : OracleComp T out.denote :=
  match t with
  | .initPrin u => aIP.eval (.cons (embedVal .nat u.val) ρ)
  | .corruptIK u => aC.eval (.cons (embedVal .nat u.val) ρ)
  | .genSPK u j => aGS.eval (.cons (embedVal (.prod .nat .nat) (u.val, j.val)) ρ)
  | .genOPK u j o => aGO.eval (.cons (embedVal (.prod .nat (.prod .nat .nat)) (u.val, (j.val, o.val))) ρ)
  | .sendOPK u i bu m0 m1 => aSO.eval (.cons (embedVal sendQTy (u.val, (i.val, (bundleV bu, (m0, m1))))) ρ)
  | .sendNoOPK u i bu m0 m1 => aSN.eval (.cons (embedVal sendQTy (u.val, (i.val, (bundleV bu, (m0, m1))))) ρ)
  | .recvOPK k j o msg => aRO.eval (.cons (embedVal recvQTy (k.val, (j.val, (o.val, preKeyMsgV msg)))) ρ)
  | .recvNoOPK k j l msg => aRN.eval (.cons (embedVal recvQTy (k.val, (j.val, (l.val, preKeyMsgV msg)))) ρ)
  | .roQuery sec => aRo.eval (.cons sec ρ)
  | .roRootQuery rk dh => aRt.eval (.cons (rk, dh) ρ)
  | .revealDhSecrets => aRev.eval (.cons () ρ)
  | .registerKey sk => aReg.eval (.cons sk ρ)

private theorem dispatchAuthQEval_eq_byQuery {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {S : Setup} {Γ : List AT} {out : AT} (ρ : Env Γ) (t : AuthQuery S)
    (aIP aC : Comp pqAtomicOps I (.nat :: Γ) out) (aGS : Comp pqAtomicOps I (.prod .nat .nat :: Γ) out)
    (aGO : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: Γ) out) (aSO aSN : Comp pqAtomicOps I
        (authSendQAtomicTy :: Γ) out)
    (aRO aRN : Comp pqAtomicOps I (authRecvQAtomicTy :: Γ) out) (aRo : Comp pqAtomicOps I (PB 192 :: Γ) out)
    (aRt : Comp pqAtomicOps I (.prod (PB 32) (PB 32) :: Γ) out) (aRev : Comp pqAtomicOps I (.unit :: Γ) out)
    (aReg : Comp pqAtomicOps I (PB 32 :: Γ) out) :
    dispatchAuthQEval ρ t aIP aC aGS aGO aSO aSN aRO aRN aRo aRt aRev aReg =
    dispatchAuthQByQuery ρ t aIP aC aGS aGO aSO aSN aRO aRN aRo aRt aRev aReg := by
  dsimp only [dispatchAuthQEval, dispatchAuthQByQuery]; rw [authQenc_eq t]; cases t <;> rfl

private theorem cpa_online_step_arith {S : Setup} {b : QueryBudget} (c : Fin 4 → ℕ) (t : AuthQuery S)
    (hCnt : AuthCounterInv b c) (hOn : authSimPred S 0 t) (hNotRo : ¬ authSimPred S 1 t) (hNotRt : ¬ authSimPred S 2 t)
    (hroom : ∀ j, authSimPred S j t → c j + 1 ≤ authSimBounds b j) :
    c 0 + 1 ≤ (AuthKindFuels.ofBudget S b).K_on ∧ (c 0 + c 1) + 1 ≤ (AuthKindFuels.ofBudget S b).K_ro ∧
    (c 0 + c 2) + 1 ≤ (AuthKindFuels.ofBudget S b).K_ro ∧
    (∀ {s1 : CSS.denote}, AuthFixedShadowAt S b (c 0 + 1) (c 0 + c 1 + 1) (c 0 + c 2 + 1) (cpaShadowFixed s1) →
      AuthCpaInv S b (bumpPred (authSimPred S) c t) s1) ∧
    (∀ {s1 : CSS.denote}, AuthFixedShadowAt S b (c 0 + 1) (c 0 + c 1) (c 0 + c 2) (cpaShadowFixed s1) → AuthCpaInv S b
        (bumpPred (authSimPred S) c t) s1) ∧
    (∀ {s1 : CSS.denote}, AuthFixedShadowAt S b (c 0) (c 0 + c 1) (c 0 + c 2) (cpaShadowFixed s1) → AuthCpaInv S b
        (bumpPred (authSimPred S) c t) s1) := by
  have hCnt' := hCnt.bump t hroom
  obtain ⟨hOnB, _, _, _⟩ := hCnt.online_step_bounds hOn hroom
  have hc0 : bumpPred (authSimPred S) c t 0 = c 0 + 1 := by simp [bumpPred, hOn]
  have hc1 : bumpPred (authSimPred S) c t 1 = c 1 := by simp [bumpPred, hNotRo]
  have hc2 : bumpPred (authSimPred S) c t 2 = c 2 := by simp [bumpPred, hNotRt]
  exact ⟨hOnB, by omega, by omega,
    fun h => ⟨hCnt', h.mono (by omega) (by omega) (by omega)⟩,
    fun h => ⟨hCnt', h.mono (by omega) (by omega) (by omega)⟩,
    fun h => ⟨hCnt', h.mono (by omega) (by omega) (by omega)⟩⟩

private theorem cpa_hPost_base (S : Setup) (b : QueryBudget) {arg : PT}
    (stepK stepOld : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ], Var Γ₁ FHT → Var Γ₂ arg → CP Δ RSF)
    (hRenK : compRename (ren2 (.succ .zero) .zero) (step2 (fun a b => stepK a b)) =
      stepK (Γ₁ := [FHT, .prod FHT arg]) (Γ₂ := [arg, FHT, .prod FHT arg]) (Δ := [arg, FHT, .prod FHT arg]) .zero .zero)
    (c : Fin 4 → ℕ) (s' : CSS.denote) (t : AuthQuery S) (x0 : arg.denote) {Γ : List AT} (ρ0 : Env Γ)
    (hOn : authSimPred S 0 t) (hNotRo : ¬ authSimPred S 1 t) (hNotRt : ¬ authSimPred S 2 t)
    (hroom : ∀ j, authSimPred S j t → c j + 1 ≤ authSimBounds b j) (hInv : AuthCpaInv S b c s')
    (hSh : (c 0 + 1 ≤ (AuthKindFuels.ofBudget S b).K_on) →
      (mapComp tlAuthPrim (step2 (fun a b => stepK a b))).eval (.cons s'.1.2.2 (.cons (embedVal arg x0) .nil)) =
      (mapComp tlAuthPrim (step2 (fun a b => stepOld a b))).eval (.cons s'.1.2.2 (.cons (embedVal arg x0) .nil)) ∧
      ∀ rsf ∈ support ((mapComp tlAuthPrim (step2 (fun a b => stepK a b))).eval (.cons s'.1.2.2 (.cons
          (embedVal arg x0) .nil))),
        AuthFixedShadowAt S b (c 0 + 1) (c 0 + c 1) (c 0 + c 2) (rsf.2, s'.2)) :
    Prod.map id forgetCpa <$> (cpaBaseArmC S stepK).eval (.cons (embedVal arg x0) (.cons s' ρ0)) =
      embedVal (.prod authRespTy cpaStTy) <$>
        ((fun rsf0 => (rsf0.1, ((projVal cpaStTy s'.1).1, ((projVal cpaStTy s'.1).2.1, rsf0.2)))) <$>
          (step2 (fun a b => stepOld a b)).eval (.cons (projVal cpaStTy s'.1).2.2 (.cons x0 .nil))) ∧
    ∀ p ∈ support ((cpaBaseArmC S stepK).eval (.cons (embedVal arg x0) (.cons s' ρ0))),
      AuthCpaInv S b (bumpPred (authSimPred S) c t) p.2 := by
  obtain ⟨hOnB, _, _, _, hLift2, _⟩ := cpa_online_step_arith c t hInv.counter_inv hOn hNotRo hNotRt hroom
  obtain ⟨hEq, hPres⟩ := hSh hOnB
  dsimp only [cpaBaseArmC, cpaRebuildE, Comp.eval]; rw [liftAuthPrim1_let2_eval stepK hRenK s' (embedVal arg x0) ρ0]
  refine ⟨(by rw [hEq, map_bind, map_eq_bind_pure_comp]; exact congrArg (_ >>= ·) (funext fun _ => map_pure _ _) :
      _ = (fun (rsf : (embedTy RSF).denote) => (rsf.1, (s'.1.1, (s'.1.2.1, rsf.2)))) <$>
        (mapComp tlAuthPrim (step2 (fun a b => stepOld a b))).eval (.cons s'.1.2.2 (.cons
            (embedVal arg x0) .nil))).trans
      (cpaNonSendRhs_bridge (step2 (fun a b => stepOld a b)) s' x0),
    fun p hp => ?_⟩
  rw [mem_support_bind_iff] at hp; rcases hp with ⟨rsf, hrsf, hp'⟩
  simp only [Expr.eval, Env.get, Expr.v0, Expr.v2, mem_support_pure_iff] at hp'
  subst hp'
  exact hLift2 (hPres rsf hrsf)

private theorem cpaKindHandlePost_eval (S : Setup) (b : QueryBudget) (s' : CSS.denote) (t : AuthQuery S) :
    let F := AuthKindFuels.ofBudget S b
    (aeadCpa1KeyKindProg S b).handlePost.eval (.cons s' (.cons ((authCodec S).qenc t) .nil)) =
      dispatchAuthQByQuery (.cons s' (.cons ((authCodec S).qenc t) .nil)) t
        (cpaBaseArmC S (fun fhst u => initPrin1KeyFixedKB F fhst u)) (cpaBaseArmC S
            (fun fhst u => corruptFixedKB F fhst u))
        (cpaBaseArmC S (fun fhst x => genSpkFixedKB F fhst x)) (cpaBaseArmC S (fun fhst x => genOpkFixedKB F fhst x))
        (cpaSendPostArmC S b true) (cpaSendPostArmC S b false) (cpaRecvArmC S F true) (cpaRecvArmC S F false)
        (.bind (roFixedShadowArmC aiAuthPrim F.K_cap (.pair (.snd (.snd (.fst .v1))) (.snd .v1)) .v0) (.ret (.pair
            (.fst .v0) (cpaRebuildE (.fst .v2) (.snd .v0)))))
        (.bind (roRootFixedShadowArmC aiAuthPrim F.K_cap (.pair (.snd (.snd (.fst .v1))) (.snd .v1)) .v0) (.ret (.pair
            (.fst .v0) (cpaRebuildE (.fst .v2) (.snd .v0)))))
        (.ret (.pair aNoneAtomicE .v1)) (cpaBaseArmC S (fun fhst sk => registerFixedKB fhst sk)) := by
  dsimp only [aeadCpa1KeyKindProg, cpaKindHandlePostC]
  exact (dispatchAuthQ_eval_qenc (.var
      (.succ .zero)) _ t rfl _ _ _ _ _ _ _ _ _ _ _ _).trans (dispatchAuthQEval_eq_byQuery _ t _ _ _ _ _ _ _ _ _ _ _ _)

private theorem cpaOldHandlePost_eval (S : Setup) (b : QueryBudget) (s' : CSS.denote) (t : AuthQuery S) :
    (aeadCpaOldAtomicProg S b).handlePost.eval (.cons (forgetCpa s') (.cons ((authCodec S).qenc t) .nil)) =
      embedVal (.prod authRespTy cpaStTy) <$> cpaPostStepValEval S b.q_total (projVal cpaStTy s'.1) t := by
  change (liftAuthHandle tlAuthPrim S (cpaPost1KeyC S b.q_total)).eval (.cons s'.1 (.cons
      ((authCodec S).qenc t) .nil)) = _
  conv_lhs => rw [← embedVal_projVal cpaStTy s'.1]
  rw [liftAuthHandle_eval tlAuthPrim S tlAuthPrim_unsupported_zero (cpaPost1KeyC S b.q_total) (projVal cpaStTy s'.1) t, cpaPost1KeyC_eval_qenc]

attribute [local irreducible] roFixedShadowArmC roRootFixedShadowArmC

private theorem initPrin1KeyFixedKB_ren2 (F : AuthKindFuels) :
    compRename (ren2 (.succ .zero) .zero) (step2 (fun a b => initPrin1KeyFixedKB F a b)) =
      initPrin1KeyFixedKB F (Γ₁ := [FHT, .prod FHT .nat]) (Γ₂ := [.nat, FHT, .prod FHT .nat])
        (Δ := [.nat, FHT, .prod FHT .nat]) .zero .zero := rfl

private theorem corruptFixedKB_ren2 (F : AuthKindFuels) :
    compRename (ren2 (.succ .zero) .zero) (step2 (fun a b => corruptFixedKB F a b)) =
      corruptFixedKB F (Γ₁ := [FHT, .prod FHT .nat]) (Γ₂ := [.nat, FHT, .prod FHT .nat])
        (Δ := [.nat, FHT, .prod FHT .nat]) .zero .zero := rfl

private theorem genSpkFixedKB_ren2 (F : AuthKindFuels) :
    compRename (ren2 (.succ .zero) .zero) (step2 (fun a b => genSpkFixedKB F a b)) =
      genSpkFixedKB F (Γ₁ := [FHT, .prod FHT (.prod .nat .nat)])
        (Γ₂ := [.prod .nat .nat, FHT, .prod FHT (.prod .nat .nat)])
        (Δ := [.prod .nat .nat, FHT, .prod FHT (.prod .nat .nat)]) .zero .zero := rfl

private theorem genOpkFixedKB_ren2 (F : AuthKindFuels) :
    compRename (ren2 (.succ .zero) .zero) (step2 (fun a b => genOpkFixedKB F a b)) =
      genOpkFixedKB F (Γ₁ := [FHT, .prod FHT (.prod .nat (.prod .nat .nat))])
        (Γ₂ := [.prod .nat (.prod .nat .nat), FHT, .prod FHT (.prod .nat (.prod .nat .nat))])
        (Δ := [.prod .nat (.prod .nat .nat), FHT, .prod FHT (.prod .nat (.prod .nat .nat))]) .zero .zero := rfl

private theorem registerFixedKB_ren2 :
    compRename (ren2 (.succ .zero) .zero) (step2 (fun a b => registerFixedKB a b)) =
      registerFixedKB (Γ₁ := [FHT, .prod FHT (B 32)]) (Γ₂ := [B 32, FHT, .prod FHT (B 32)])
        (Δ := [B 32, FHT, .prod FHT (B 32)]) .zero .zero := rfl

private theorem registerFixedKB_step2_eq :
    step2 (fun a b => registerFixedKB a b) = step2 (fun a b => registerFixedB a b) := rfl

attribute [local irreducible] initPrin1KeyFixedKB corruptFixedKB genSpkFixedKB genOpkFixedKB registerFixedKB
  initPrin1KeyFixedB corruptFixedB genSpkFixedB genOpkFixedB registerFixedB roFixedB roRootFixedB cpaBaseArmC

set_option linter.constructorNameAsVariable false in
set_option maxRecDepth 4096 in
private theorem cpa_hPost (S : Setup) (b : QueryBudget) (c : Fin 4 → ℕ) (s' : CSS.denote) (t : AuthQuery S)
    (_hc : ∀ j, c j ≤ authSimBounds b j) (hroom : ∀ j, authSimPred S j t → c j + 1 ≤ authSimBounds b j)
    (hInv : AuthCpaInv S b c s') :
    Prod.map id forgetCpa <$> (aeadCpa1KeyKindProg S b).handlePost.eval (.cons s' (.cons ((authCodec S).qenc t) .nil)) =
      (aeadCpaOldAtomicProg S b).handlePost.eval (.cons (forgetCpa s') (.cons ((authCodec S).qenc t) .nil)) ∧
    ∀ p ∈ support ((aeadCpa1KeyKindProg S b).handlePost.eval (.cons s' (.cons ((authCodec S).qenc t) .nil))),
      AuthCpaInv S b (bumpPred (authSimPred S) c t) p.2 := by
  let F := AuthKindFuels.ofBudget S b
  rw [cpaOldHandlePost_eval, cpaKindHandlePost_eval]
  generalize (Env.cons ((authCodec S).qenc t) .nil : Env [(authCodec S).Q]) = ρ0
  cases t with
  | initPrin u =>
    dsimp only [dispatchAuthQByQuery, cpaPostStepValEval]
    exact cpa_hPost_base S b (fun f x => initPrin1KeyFixedKB F f x) (fun f x => initPrin1KeyFixedB b.q_total f x)
      (initPrin1KeyFixedKB_ren2 F) c s' (.initPrin u) u.val ρ0
      trivial (fun h => nomatch h) (fun h => nomatch h) hroom hInv fun hOnB =>
      AuthCoreKSimArmsFixed.initPrinFixedShadowB_sim tlAuthPrim (fun c => c) (fun _ _ _ h => h) (fun _ _ y hy => ⟨y,
          hy, rfl⟩) S b (cpaShadowFixed s') u.val hInv.shadow_ok hOnB
  | corruptIK u =>
    dsimp only [dispatchAuthQByQuery, cpaPostStepValEval]
    exact cpa_hPost_base S b (fun f x => corruptFixedKB F f x) (fun f x => corruptFixedB b.q_total f x)
      (corruptFixedKB_ren2 F) c s' (.corruptIK u) u.val ρ0
      trivial (fun h => nomatch h) (fun h => nomatch h) hroom hInv fun hOnB =>
      AuthCoreKSimArmsFixed.corruptFixedShadowB_sim tlAuthPrim (fun c => c) (fun _ _ _ h => h) (fun _ _ y hy => ⟨y, hy, rfl⟩) S b (cpaShadowFixed s') u.val hInv.shadow_ok hOnB
  | genSPK u j =>
    dsimp only [dispatchAuthQByQuery, cpaPostStepValEval]
    exact cpa_hPost_base S b (fun f x => genSpkFixedKB F f x) (fun f x => genSpkFixedB b.q_total f x)
      (genSpkFixedKB_ren2 F) c s' (.genSPK u j) (u.val, j.val) ρ0
      trivial (fun h => nomatch h) (fun h => nomatch h) hroom hInv fun hOnB =>
      AuthCoreKSimArmsFixed.genSpkFixedShadowB_sim tlAuthPrim (fun c => c) (fun _ _ _ h => h) (fun _ _ y hy => ⟨y, hy,
          rfl⟩) S b (cpaShadowFixed s') (u.val, j.val) hInv.shadow_ok hOnB
  | genOPK u j o =>
    dsimp only [dispatchAuthQByQuery, cpaPostStepValEval]
    exact cpa_hPost_base S b (fun f x => genOpkFixedKB F f x) (fun f x => genOpkFixedB b.q_total f x)
      (genOpkFixedKB_ren2 F) c s' (.genOPK u j o) (u.val, (j.val, o.val)) ρ0
      trivial (fun h => nomatch h) (fun h => nomatch h) hroom hInv fun hOnB =>
      AuthCoreKSimArmsFixed.genOpkFixedShadowB_sim tlAuthPrim (fun c => c) (fun _ _ _ h => h) (fun _ _ y hy => ⟨y, hy,
          rfl⟩) S b (cpaShadowFixed s') (u.val, (j.val, o.val)) hInv.shadow_ok hOnB
  | sendOPK u i bu m0 m1 =>
    dsimp only [dispatchAuthQByQuery, cpaPostStepValEval]
    obtain ⟨hOnB, hRoB, hRtB, hLift1, _, _⟩ :=
      cpa_online_step_arith c (.sendOPK u i bu m0 m1) hInv.counter_inv trivial (fun h => nomatch h) (fun h => nomatch h) hroom
    have hProj := projVal_embedVal sendQTy (u.val, (i.val, (bundleV bu, (m0, m1))))
    generalize embedVal sendQTy (u.val, (i.val, (bundleV bu, (m0, m1)))) = xA at hProj ⊢
    obtain ⟨hArm1, hArm2⟩ := cpaSendPostArm_sim S b true s' xA ρ0 hInv.shadow_ok hOnB hRoB hRtB
    generalize (cpaSendPostArmC S b true).eval (.cons xA (.cons s' ρ0)) = mArm at hArm1 hArm2 ⊢
    exact ⟨by rw [hProj] at hArm1; exact hArm1, fun p hp => hLift1 (hArm2 p hp)⟩
  | sendNoOPK u i bu m0 m1 =>
    dsimp only [dispatchAuthQByQuery, cpaPostStepValEval]
    obtain ⟨hOnB, hRoB, hRtB, hLift1, _, _⟩ :=
      cpa_online_step_arith c (.sendNoOPK u i bu m0 m1) hInv.counter_inv trivial (fun h => nomatch h) (fun h => nomatch h) hroom
    have hProj := projVal_embedVal sendQTy (u.val, (i.val, (bundleV bu, (m0, m1))))
    generalize embedVal sendQTy (u.val, (i.val, (bundleV bu, (m0, m1)))) = xA at hProj ⊢
    obtain ⟨hArm1, hArm2⟩ := cpaSendPostArm_sim S b false s' xA ρ0 hInv.shadow_ok hOnB hRoB hRtB
    generalize (cpaSendPostArmC S b false).eval (.cons xA (.cons s' ρ0)) = mArm at hArm1 hArm2 ⊢
    exact ⟨by rw [hProj] at hArm1; exact hArm1, fun p hp => hLift1 (hArm2 p hp)⟩
  | recvOPK k j o msg =>
    dsimp only [dispatchAuthQByQuery, cpaPostStepValEval]
    obtain ⟨hOnB, hRoB, hRtB, hLift1, _, _⟩ :=
      cpa_online_step_arith c (.recvOPK k j o msg) hInv.counter_inv trivial (fun h => nomatch h) (fun h => nomatch h) hroom
    have hSim := cpaRecvArmC_sim S b true s' (embedVal recvQTy (k.val, (j.val, (o.val,
        preKeyMsgV msg)))) ρ0 hInv.shadow_ok hOnB hRoB hRtB
    exact ⟨hSim.1.trans (cpaNonSendRhs_bridge (step2 (cpaRecvC S b.q_total true)) s' _), fun p hp => hLift1
        (hSim.2 p hp)⟩
  | recvNoOPK k j l msg =>
    dsimp only [dispatchAuthQByQuery, cpaPostStepValEval]
    obtain ⟨hOnB, hRoB, hRtB, hLift1, _, _⟩ :=
      cpa_online_step_arith c (.recvNoOPK k j l msg) hInv.counter_inv trivial (fun h => nomatch h) (fun h => nomatch h) hroom
    have hSim := cpaRecvArmC_sim S b false s' (embedVal recvQTy (k.val, (j.val, (l.val,
        preKeyMsgV msg)))) ρ0 hInv.shadow_ok hOnB hRoB hRtB
    exact ⟨hSim.1.trans (cpaNonSendRhs_bridge (step2 (cpaRecvC S b.q_total false)) s' _), fun p hp => hLift1
        (hSim.2 p hp)⟩
  | roQuery sec =>
    dsimp only [dispatchAuthQByQuery, cpaPostStepValEval]
    have hCnt' := hInv.counter_inv.bump (.roQuery sec) hroom
    obtain ⟨_, hRoOld, hCap⟩ := hInv.counter_inv.ro_step_bounds (t := .roQuery sec) trivial hroom
    obtain ⟨hM, hS⟩ := AuthCoreKSimRo.roFixedShadowArmC_sim_prim S b (.pair (.snd (.snd (.fst .v1)))
        (.snd .v1)) .v0 (.cons sec (.cons s' ρ0)) (cpaShadowFixed s') sec rfl rfl hInv.shadow_ok (by omega) (by omega)
    have hArm := cpaFixedRoWrap_sim (S := S) (b := b) (A := PB 192) (roFixedShadowArmC aiAuthPrim F.K_cap (.pair (.snd
        (.snd (.fst .v1))) (.snd .v1)) .v0) _ s' sec ρ0 ⟨hM, hS⟩
    have h0 : ¬ authSimPred S 0 (.roQuery sec) := fun h => nomatch h
    have h2 : ¬ authSimPred S 2 (.roQuery sec) := fun h => nomatch h
    have h1 : authSimPred S 1 (.roQuery sec) := trivial
    exact ⟨hArm.1.trans (cpaNonSendRhs_bridge (step2 (roFixedB b.q_total)) s' sec),
      fun p hp => ⟨hCnt', (hArm.2 p hp).mono (by simp only [bumpPred, h0, ↓reduceIte]; omega)
          (by simp only [bumpPred, h0, h1, ↓reduceIte]; omega) (by simp only [bumpPred, h0, h2, ↓reduceIte]; omega)⟩⟩
  | roRootQuery rk dh =>
    dsimp only [dispatchAuthQByQuery, cpaPostStepValEval]
    have hCnt' := hInv.counter_inv.bump (.roRootQuery rk dh) hroom
    obtain ⟨_, hRtOld, hCap⟩ := hInv.counter_inv.roRoot_step_bounds (t := .roRootQuery rk dh) trivial hroom
    obtain ⟨hM, hS⟩ := AuthCoreKSimRo.roRootFixedShadowArmC_sim_prim S b (.pair (.snd (.snd (.fst .v1)))
        (.snd .v1)) .v0 (.cons (rk, dh) (.cons s' ρ0)) (cpaShadowFixed s') (rk,
            dh) rfl rfl hInv.shadow_ok (by omega) (by omega)
    have hArm := cpaFixedRoWrap_sim (S := S) (b := b) (A := .prod (PB 32)
        (PB 32)) (roRootFixedShadowArmC aiAuthPrim F.K_cap (.pair (.snd (.snd (.fst .v1))) (.snd .v1)) .v0) _ s' (rk,
            dh) ρ0 ⟨hM, hS⟩
    have h0 : ¬ authSimPred S 0 (.roRootQuery rk dh) := fun h => nomatch h
    have h1 : ¬ authSimPred S 1 (.roRootQuery rk dh) := fun h => nomatch h
    have h2 : authSimPred S 2 (.roRootQuery rk dh) := trivial
    exact ⟨hArm.1.trans (cpaNonSendRhs_bridge (step2 (roRootFixedB b.q_total)) s' (rk, dh)),
      fun p hp => ⟨hCnt', (hArm.2 p hp).mono (by simp only [bumpPred, h0, ↓reduceIte]; omega)
          (by simp only [bumpPred, h0, h1, ↓reduceIte]; omega) (by simp only [bumpPred, h0, h2, ↓reduceIte]; omega)⟩⟩
  | revealDhSecrets =>
    dsimp only [dispatchAuthQByQuery, cpaPostStepValEval, Comp.eval, Expr.eval, Env.get, Expr.v1]
    obtain ⟨_, _, _, _, _, hLift3⟩ :=
      cpa_online_step_arith c .revealDhSecrets hInv.counter_inv trivial (fun h => nomatch h) (fun h => nomatch h) hroom
    refine ⟨by rw [map_pure, map_pure]; exact congrArg pure (Prod.ext rfl (embedVal_projVal cpaStTy s'.1).symm), fun (p : (authCodec S).R.denote × CSS.denote) hp => ?_⟩
    change p ∈ support (pure ((Sum.inl () : (authCodec S).R.denote), s') : OracleComp PrimBaseSpec _) at hp
    erw [mem_support_pure_iff] at hp; subst hp; exact hLift3 hInv.shadow_ok
  | registerKey sk =>
    dsimp only [dispatchAuthQByQuery, cpaPostStepValEval]
    exact cpa_hPost_base S b (fun f x => registerFixedKB f x) (fun f x => registerFixedB f x)
      registerFixedKB_ren2 c s' (.registerKey sk) sk ρ0
      trivial (fun h => nomatch h) (fun h => nomatch h) hroom hInv fun _ =>
      ⟨congrArg (fun c => (mapComp tlAuthPrim c).eval _) registerFixedKB_step2_eq,
        AuthCoreKSimArmsFixed.registerFixedShadowB_sim tlAuthPrim (fun c => c) (fun _ _ y hy => ⟨y, hy, rfl⟩) S b
          (cpaShadowFixed s') sk hInv.shadow_ok⟩

set_option linter.constructorNameAsVariable false in
set_option maxRecDepth 4096 in
private theorem cpa_hPre (S : Setup) (b : QueryBudget) (c : Fin 4 → ℕ) (s' : CSS.denote) (t : AuthQuery S)
    (hc : ∀ j, c j ≤ authSimBounds b j) (hroom : ∀ j, authSimPred S j t → c j + 1 ≤ authSimBounds b j)
    (hInv : AuthCpaInv S b c s') :
    forgetPreOut id forgetCpa <$> (aeadCpa1KeyKindProg S b).handlePre.eval (.cons s' (.cons
        ((authCodec S).qenc t) .nil)) =
      (aeadCpaOldAtomicProg S b).handlePre.eval (.cons (forgetCpa s') (.cons ((authCodec S).qenc t) .nil)) ∧
    (∀ vOut s'₁, .inl (vOut, s'₁) ∈ support ((aeadCpa1KeyKindProg S b).handlePre.eval (.cons s' (.cons
        ((authCodec S).qenc t) .nil))) →
      AuthCpaInv S b (bumpPred (authSimPred S) c t) s'₁) ∧
    (∀ c_out p' s'₁, .inr (c_out, p', s'₁) ∈ support ((aeadCpa1KeyKindProg S b).handlePre.eval (.cons s' (.cons
        ((authCodec S).qenc t) .nil))) →
      AuthCpaPauseInv S b (bumpPred (authSimPred S) c t) p' s'₁) := by
  let F := AuthKindFuels.ofBudget S b
  let s0 := projVal cpaStTy s'.1
  have hRhs : (aeadCpaOldAtomicProg S b).handlePre.eval (.cons (forgetCpa s') (.cons ((authCodec S).qenc t) .nil)) =
      embedVal cpaPreTy <$> cpaPreStepValEval S b.q_total s0 t := by
    change (liftAuthHandle tlAuthPrim S (cpaPre1KeyC S b.q_total)).eval (.cons s'.1 (.cons
        ((authCodec S).qenc t) .nil)) = _
    rw [← embedVal_projVal cpaStTy s'.1,
        liftAuthHandle_eval tlAuthPrim S tlAuthPrim_unsupported_zero (cpaPre1KeyC S b.q_total) s0 t]
    dsimp only [cpaPre1KeyC]; rw [cpaStep1KeyC_eval_qenc S b.q_total true]; simp only [↓reduceIte]
  have hNonSend :
      ((aeadCpa1KeyKindProg S b).handlePre.eval (.cons s' (.cons ((authCodec S).qenc t) .nil)) =
        Sum.inl <$> (aeadCpa1KeyKindProg S b).handlePost.eval (.cons s' (.cons ((authCodec S).qenc t) .nil))) →
      (cpaPreStepValEval S b.q_total s0 t = Sum.inl <$> cpaPostStepValEval S b.q_total s0 t) →
      forgetPreOut id forgetCpa <$> (aeadCpa1KeyKindProg S b).handlePre.eval (.cons s' (.cons
          ((authCodec S).qenc t) .nil)) =
        (aeadCpaOldAtomicProg S b).handlePre.eval (.cons (forgetCpa s') (.cons ((authCodec S).qenc t) .nil)) ∧
      (∀ vOut s'₁, .inl (vOut, s'₁) ∈ support ((aeadCpa1KeyKindProg S b).handlePre.eval (.cons s' (.cons
          ((authCodec S).qenc t) .nil))) →
        AuthCpaInv S b (bumpPred (authSimPred S) c t) s'₁) ∧
      (∀ c_out p' s'₁, .inr (c_out, p', s'₁) ∈ support ((aeadCpa1KeyKindProg S b).handlePre.eval (.cons s' (.cons
          ((authCodec S).qenc t) .nil))) →
        AuthCpaPauseInv S b (bumpPred (authSimPred S) c t) p' s'₁) := by
    intro hL hR
    have hPost := cpa_hPost S b c s' t hc hroom hInv
    rw [hL, hRhs, hR]; refine ⟨?_, fun vOut s'₁ hM => ?_, fun _ _ _ hM => ?_⟩
    · have h1 : forgetPreOut (ch_den := (embedTy cpaChOutTy).denote) (π :=
          (embedTy cpaPayloadTy).denote) id forgetCpa <$>
            (Sum.inl <$> (aeadCpa1KeyKindProg S b).handlePost.eval (.cons s' (.cons ((authCodec S).qenc t) .nil))) =
          (Sum.inl : _ → ((authCodec S).R.denote × (embedTy cpaStTy).denote) ⊕
              ((embedTy cpaChOutTy).denote × (embedTy cpaPayloadTy).denote × (embedTy cpaStTy).denote)) <$>
            (Prod.map id forgetCpa <$> (aeadCpa1KeyKindProg S b).handlePost.eval (.cons s' (.cons
                ((authCodec S).qenc t) .nil))) := by
        erw [Functor.map_map, Functor.map_map]; rfl
      erw [h1, hPost.1, cpaOldHandlePost_eval S b s' t, Functor.map_map, Functor.map_map]; rfl
    · rw [support_map, Set.mem_image] at hM; rcases hM with ⟨p, hp, hEq⟩; cases Sum.inl.inj hEq; exact hPost.2 (vOut,
          s'₁) hp
    · rw [support_map, Set.mem_image] at hM; rcases hM with ⟨_, _, hEq⟩; nomatch hEq
  have hPreDisp : (aeadCpa1KeyKindProg S b).handlePre.eval (.cons s' (.cons ((authCodec S).qenc t) .nil)) =
      dispatchAuthQByQuery (.cons s' (.cons ((authCodec S).qenc t) .nil)) t
        (Comp.bind (cpaBaseArmC S (fun fhst u => initPrin1KeyFixedKB F fhst u)) (.ret (.inl .v0)))
        (Comp.bind (cpaBaseArmC S (fun fhst u => corruptFixedKB F fhst u)) (.ret (.inl .v0)))
        (Comp.bind (cpaBaseArmC S (fun fhst x => genSpkFixedKB F fhst x)) (.ret (.inl .v0)))
        (Comp.bind (cpaBaseArmC S (fun fhst x => genOpkFixedKB F fhst x)) (.ret (.inl .v0)))
        (cpaSendPreArmC S b true) (cpaSendPreArmC S b false)
        (Comp.bind (cpaRecvArmC S F true) (.ret (.inl .v0))) (Comp.bind (cpaRecvArmC S F false) (.ret (.inl .v0)))
        (Comp.bind (.bind (roFixedShadowArmC aiAuthPrim F.K_cap (.pair (.snd (.snd (.fst .v1))) (.snd .v1)) .v0) (.ret
            (.pair (.fst .v0) (cpaRebuildE (.fst .v2) (.snd .v0))))) (.ret (.inl .v0)))
        (Comp.bind (.bind (roRootFixedShadowArmC aiAuthPrim F.K_cap (.pair (.snd (.snd (.fst .v1))) (.snd .v1)) .v0)
            (.ret (.pair (.fst .v0) (cpaRebuildE (.fst .v2) (.snd .v0))))) (.ret (.inl .v0)))
        (.ret (.inl (.pair aNoneAtomicE .v1)))
        (Comp.bind (cpaBaseArmC S (fun fhst sk => registerFixedKB fhst sk)) (.ret (.inl .v0))) := by
    dsimp only [aeadCpa1KeyKindProg, cpaKindHandlePreC]
    exact (dispatchAuthQ_eval_qenc (.var
        (.succ .zero)) _ t rfl _ _ _ _ _ _ _ _ _ _ _ _).trans (dispatchAuthQEval_eq_byQuery _ t _ _ _ _ _ _ _ _ _ _ _ _)
  have hPostDisp := cpaKindHandlePost_eval S b s' t
  cases t with
  | sendOPK u i bu m0 m1 =>
    obtain ⟨hOnB, hRoB, hRtB, hLift1, _, _⟩ :=
      cpa_online_step_arith c (.sendOPK u i bu m0 m1) hInv.counter_inv trivial (fun h => nomatch h) (fun h => nomatch h) hroom
    rw [hPreDisp, hRhs]; dsimp only [dispatchAuthQByQuery, cpaPreStepValEval, aeadCpa1KeyKindProg]
    have hProj := projVal_embedVal sendQTy (u.val, (i.val, (bundleV bu, (m0, m1))))
    generalize embedVal sendQTy (u.val, (i.val, (bundleV bu, (m0, m1)))) = xA at hProj ⊢
    obtain ⟨hArmEq, hInl, hInr⟩ := cpaSendPreArm_sim S b true s' xA (.cons ((authCodec S).qenc
        (.sendOPK u i bu m0 m1)) .nil) hInv.shadow_ok hOnB hRoB hRtB
    rw [hProj] at hArmEq
    generalize (cpaSendPreArmC S b true).eval (.cons xA (.cons s' (.cons ((authCodec S).qenc
        (.sendOPK u i bu m0 m1)) .nil))) = mArm at hArmEq hInl hInr ⊢
    refine ⟨hArmEq, fun vOut s'₁ hM => hLift1 (hInl vOut s'₁ hM), fun c_out p' s'₁ hM => ?_⟩
    obtain ⟨hShEq, hPay⟩ := hInr c_out p' s'₁ hM
    exact cpa_pauseInv_of_online hInv hShEq trivial (fun h => nomatch h) (fun h => nomatch h) hroom ⟨hPay.ro_eq,
        hPay.root_eq⟩
  | sendNoOPK u i bu m0 m1 =>
    obtain ⟨hOnB, hRoB, hRtB, hLift1, _, _⟩ :=
      cpa_online_step_arith c (.sendNoOPK u i bu m0 m1) hInv.counter_inv trivial (fun h => nomatch h) (fun h => nomatch h) hroom
    rw [hPreDisp, hRhs]; dsimp only [dispatchAuthQByQuery, cpaPreStepValEval, aeadCpa1KeyKindProg]
    have hProj := projVal_embedVal sendQTy (u.val, (i.val, (bundleV bu, (m0, m1))))
    generalize embedVal sendQTy (u.val, (i.val, (bundleV bu, (m0, m1)))) = xA at hProj ⊢
    obtain ⟨hArmEq, hInl, hInr⟩ := cpaSendPreArm_sim S b false s' xA (.cons ((authCodec S).qenc
        (.sendNoOPK u i bu m0 m1)) .nil) hInv.shadow_ok hOnB hRoB hRtB
    rw [hProj] at hArmEq
    generalize (cpaSendPreArmC S b false).eval (.cons xA (.cons s' (.cons ((authCodec S).qenc
        (.sendNoOPK u i bu m0 m1)) .nil))) = mArm at hArmEq hInl hInr ⊢
    refine ⟨hArmEq, fun vOut s'₁ hM => hLift1 (hInl vOut s'₁ hM), fun c_out p' s'₁ hM => ?_⟩
    obtain ⟨hShEq, hPay⟩ := hInr c_out p' s'₁ hM
    exact cpa_pauseInv_of_online hInv hShEq trivial (fun h => nomatch h) (fun h => nomatch h) hroom ⟨hPay.ro_eq,
        hPay.root_eq⟩
  | revealDhSecrets =>
    exact hNonSend (by rw [hPreDisp, hPostDisp]; dsimp only [dispatchAuthQByQuery, Comp.eval, Expr.eval, Env.get, Expr.v1]; exact (map_pure Sum.inl _).symm) rfl
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | recvOPK _ _ _ _ | recvNoOPK _ _ _ _
  | roQuery _ | roRootQuery _ _ | registerKey _ =>
    exact hNonSend (by rw [hPreDisp, hPostDisp]; dsimp only [dispatchAuthQByQuery, Comp.eval, Expr.eval, Env.get, Expr.v0]; erw [map_eq_bind_pure_comp]; rfl) rfl

/-- Two-stage forgetful simulation between `aeadCpa1KeyKindProg` and `aeadCpaOldAtomicProg`. -/
theorem aeadCpa1KeyKindProg_twoStageForgetSim
    (S : Setup) (b : QueryBudget) (x : Ty.unit.denote) :
    TwoStageForgetSim (aeadCpa1KeyKindProg S b) (aeadCpaOldAtomicProg S b)
      id forgetCpa (authSimPred S) (authSimBounds b) x
      (AuthCpaInv S b) (AuthCpaPauseInv S b) where
  hInit := cpa_hInit S b x
  hPre := cpa_hPre S b
  hChDone := cpa_hChDone S b
  hResume := cpa_hResume S b
  hPost := cpa_hPost S b
  hFinish := cpa_hFinish S b

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimCpa
