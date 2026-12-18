/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaH  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFAuthM5Base  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFTightAuth  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.LenAIRfl
import Computational.Proofs.WordRAM.Form1.PqOpsShadowAuth

/-!
# Static Node, Tight-Length, Macro-Free Op, and Query-Tag Bounds for `aeadCpaM5_1KeyKindProgH`
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqMFAuthM5CpaStats

open CompOpsBLemmas (compOpsB_bind compOpsB_caseSum)
open CompileSim2On (RedQueriesIn2)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiAuthPrim embedTy mapAuthPrimQuery tlAuthPrim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (RSM5
  authM5StateTy liftM5Comp1)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpa (cpaM5BaseArmC
  cpaM5KindChDoneC cpaM5KindFinishC cpaM5KindInitC cpaM5RoArmC cpaM5RoRootArmC
  evalRecvScheduleForcedNoneKC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaH (
  aeadCpaM5_1KeyKindProgH cpaM5KindChDoneHC cpaM5KindFinishHC cpaM5KindHandlePostHC
  cpaM5KindHandlePreHC cpaM5KindInitHC cpaM5KindResumeHC cpaM5RecvArmHC cpaM5SendPostArmHC
  cpaM5SendPreArmHC cpaM5WrapInlH m5CpaFinishNormalSendHC m5CpaFinishPreSendHC m5CpaRecvClosedHC
  m5CpaRecvHC m5CpaResumeLegHC m5CpaSendPostClosedHC m5CpaSendPostHC m5CpaSendPreClosedHC
  m5CpaSendPreHC)
open Form1.PqOpsShadowAuth (compOpsB_dispatchAuthQ compOpsB_shadowArmC compOpsB_shadowBindC
  compOpsB_shadowFstC compOpsB_shadowInitC)
open Form1.Pqxdh.CanonComp (AuthPTagInRange tightWidths)
open Form1.Pqxdh.PqCanonFuels (auPTagHmExactB)
open Form1.Pqxdh.PqCanonMFOps (redOps2B_of_sites)
open PqAuthMFTable (pqAuthMFOpB)
open PqMFAuthM5Base (ExprOk LegOk authPhaseB_liftM5Comp1_tlAuthPrim authPhaseB_roM5ShadowArmC
  authPhaseB_roRootM5ShadowArmC authPhaseB_syncM5ShadowRespC compNB_liftM5Comp1_tlAuthPrim
  compNB_roM5ShadowArmC compNB_roRootM5ShadowArmC compNB_syncM5ShadowRespC
  compOpsB_liftM5Comp1_tlAuthPrim_pqAuthMF compOpsB_roM5ShadowArmC_pqAuthMF
  compOpsB_roRootM5ShadowArmC_pqAuthMF compOpsB_syncM5ShadowRespC_pqAuthMF compQueriesB
  compQueriesB_bind compQueriesB_caseSum compQueriesB_dispatchAuthQ compQueriesB_liftM5Comp1
  compQueriesB_mapComp compQueriesB_roM5ShadowArmC compQueriesB_roRootM5ShadowArmC
  compQueriesB_shadowArmC compQueriesB_shadowBindC compQueriesB_shadowFstC compQueriesB_shadowInitC
  compQueriesB_syncM5ShadowRespC legAuthPhaseB legOk_evalIdealRootCacheKC
  legOk_finishAuthM5RecvKC legOk_finishAuthM5SendNoPHC legOk_finishRecvG3_7TailKC
  legOk_prepareAuthM5RecvHC legOk_prepareAuthM5SendHC legacyLitMFB queriesIn_of_compQueriesB
  redQueriesIn2_mono)
open PqMFNodesAuth1 (compNB_dispatchAuthQ compNB_shadowArmC compNB_shadowBindC compNB_shadowFstC
  compNB_shadowInitC)
open PqMFNodesKeyInd (compNB compNB_bind compNB_caseSum compNB_mono legMapNB)
open PqMFSampR (redOps2B)
open PqMFTightAuth (authPhaseB authPhaseB_bind authPhaseB_dispatchAuthQ authPhaseB_mono
  authPhaseB_shadowArmC authPhaseB_shadowBindC authPhaseB_shadowFstC authPhaseB_shadowInitC
  exprLenB of_exprLenB pqAuthTightCompLen)
open _root_.ReductionDsl (Comp Expr Ty Var pqAtomicOps)
open _root_.ReductionDsl.GameCodec (Q)
open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.SignalPqxdh.Costed (AuthPTag authCodec)
open _root_.SignalPqxdh.LegacyCosted (pqPrimIface pqSig pqxdhOps)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (Ext letV)

local macro "k_rfl" : tactic => `(tactic| as_aux_lemma => kernel_rfl)
local macro "eok_rfl" : tactic => `(tactic| exact ⟨rfl, rfl, rfl⟩)
local macro "lok_rfl" : tactic => `(tactic| exact ⟨rfl, rfl, rfl⟩)

@[expose] def legPrimExactB : pqPrimIface.Tag → Bool
  | .x25519 | .x25519Base | .isCanonical | .pow8 | .sigPkGen | .kemKeyGen
  | .kemEncaps | .kemDecaps | .rootCreateChain | .chainKdfSeed | .chainKdfNext => true
  | .sigSign m | .sigVerify m => decide (m.val ≤ tightWidths.sig.val)
  | .hkdfDerive96 m => decide (m.val ≤ tightWidths.hkdf.val)
  | .spqrInitSend p c => decide (tightWidths.spqrP.val ≤ p.val ∧ tightWidths.spqrC.val ≤ c.val)
  | .spqrInitRecv p c =>
      decide (tightWidths.spqrP.val ≤ p.val ∧ 1000 ≤ c.val ∧ c.val ≤ tightWidths.spqrRecvC.val)
  | .deriveMsgKeys s => decide (s.val ≤ tightWidths.dmk.val)
  | .aeadEnc a m c =>
      decide (a.val ≤ tightWidths.encA.val ∧ m.val ≤ tightWidths.encM.val ∧ tightWidths.encC.val ≤ c.val)
  | .aeadDec a c m =>
      decide (a.val ≤ tightWidths.decA.val ∧ 1000 ≤ c.val ∧ c.val ≤ tightWidths.decC.val ∧
        tightWidths.decM.val ≤ m.val)

theorem auPTagHmExactB_inRange {t : AuthPTag} (h : auPTagHmExactB t = true) :
    AuthPTagInRange tightWidths t := by
  rcases t with t | t <;> cases t <;> simp_all [auPTagHmExactB, AuthPTagInRange]

@[expose] def auPTagCpa45B : AuthPTag → Bool
  | .inr (.aeadEnc a m c) =>
      decide (1000 ≤ a.val ∧ a.val ≤ tightWidths.encA.val ∧ m.val ≤ tightWidths.encM.val ∧
        tightWidths.encC.val ≤ c.val)
  | t => auPTagHmExactB t

@[expose] def legPrimCpa45B : pqPrimIface.Tag → Bool
  | .aeadEnc a m c =>
      decide (1000 ≤ a.val ∧ a.val ≤ tightWidths.encA.val ∧ m.val ≤ tightWidths.encM.val ∧
        tightWidths.encC.val ≤ c.val)
  | t => legPrimExactB t

theorem auPTagCpa45B_imp_hmExact {t : AuthPTag} (h : auPTagCpa45B t = true) :
    auPTagHmExactB t = true := by
  rcases t with t | t <;> cases t <;> simp_all [auPTagCpa45B, auPTagHmExactB]

private theorem compQueriesB_liftM5Cpa45 {a r : Ty pqSig} (c : Comp pqxdhOps pqPrimIface [a] r)
    {Γ} (e : Expr pqAtomicOps Γ (embedTy a)) (hc : compQueriesB legPrimCpa45B c = true) :
    compQueriesB auPTagCpa45B (liftM5Comp1 tlAuthPrim c e) = true :=
  compQueriesB_liftM5Comp1 tlAuthPrim auPTagCpa45B
    (compQueriesB_mapComp tlAuthPrim auPTagCpa45B legPrimCpa45B
      (fun g {_} _ hg => by
        cases g <;> simp only [tlAuthPrim, mapAuthPrimQuery, compQueriesB, auPTagCpa45B,
          auPTagHmExactB, legPrimCpa45B, legPrimExactB] at hg ⊢ <;> exact hg) c hc)

private theorem legOk_m5CpaRecvClosedHC (S : Setup) (K_on K_ro : Nat) (opk : Bool) :
    LegOk 15000 320000 10 80 (m5CpaRecvClosedHC S K_on K_ro opk) := by
  unfold m5CpaRecvClosedHC m5CpaRecvHC evalRecvScheduleForcedNoneKC
  exact (LegOk.letV (by eok_rfl : ExprOk 10 100 _) <| LegOk.letV (by eok_rfl : ExprOk 10 100 _) <|
    LegOk.letV (by eok_rfl : ExprOk 10 100 _) <|
    LegOk.bind (legOk_prepareAuthM5RecvHC false S K_on opk _ _ _) <|
    LegOk.caseOpt (ExprOk.var _) (by lok_rfl : LegOk 40 500 0 0 _) <|
    LegOk.letV (by eok_rfl : ExprOk 40 500 _) <|
    LegOk.bind
      (LegOk.letV (by eok_rfl : ExprOk 30 300 _) <|
       LegOk.caseOpt (by eok_rfl : ExprOk 30 300 _)
         (LegOk.bind (⟨by k_rfl, by k_rfl, by k_rfl⟩ : LegOk 200 4000 3 0 _) <|
          LegOk.bind (⟨by k_rfl, by k_rfl, by k_rfl⟩ : LegOk 200 4000 2 0 _) <|
          LegOk.ite (by eok_rfl : ExprOk 30 300 _) (by lok_rfl : LegOk 60 600 0 0 _)
            (LegOk.bind (LegOk.query _ (by eok_rfl : ExprOk 20 200 _)) <|
             LegOk.bind (LegOk.query _ (by eok_rfl : ExprOk 20 200 _)) <|
             legOk_finishRecvG3_7TailKC (by eok_rfl : ExprOk 180 2500 _)))
         (LegOk.ite (by eok_rfl : ExprOk 30 300 _)
           (LegOk.bind (LegOk.query _ (by eok_rfl : ExprOk 40 500 _)) <|
            LegOk.caseOpt (ExprOk.var _) (by lok_rfl : LegOk 80 1000 0 0 _)
              (LegOk.ite (⟨by k_rfl, by k_rfl, by k_rfl⟩ : ExprOk 200 3000 _)
                (⟨by k_rfl, by k_rfl, by k_rfl⟩ : LegOk 250 3500 0 0 _) (by lok_rfl : LegOk 80 1000 0 0 _)))
           (LegOk.bind (legOk_evalIdealRootCacheKC K_on (by eok_rfl : ExprOk 60 800 _))
             (by lok_rfl : LegOk 80 1000 0 0 _)))) <|
    LegOk.letV (by eok_rfl : ExprOk 30 300 _) <|
    LegOk.bind (legOk_finishAuthM5RecvKC false S K_on _ (ExprOk.var _)) <|
    (⟨by k_rfl, by k_rfl, by k_rfl⟩ : LegOk 300 5000 0 0 _)).le

private theorem legOk_m5CpaSendPreClosedHC (S : Setup) (K_on K_ro : Nat) (opk : Bool) :
    LegOk 12000 240000 25 65 (m5CpaSendPreClosedHC S K_on K_ro opk) := by
  unfold m5CpaSendPreClosedHC m5CpaSendPreHC m5CpaFinishPreSendHC
  exact (LegOk.letV (by eok_rfl : ExprOk 10 100 _) <| LegOk.letV (by eok_rfl : ExprOk 10 100 _) <|
    LegOk.letV (by eok_rfl : ExprOk 10 100 _) <| LegOk.letV (by eok_rfl : ExprOk 10 100 _) <|
    LegOk.letV (by eok_rfl : ExprOk 10 100 _) <|
    LegOk.ite (by cases opk <;> eok_rfl : ExprOk 30 400 _) (by lok_rfl : LegOk 60 700 0 0 _) <|
    LegOk.bind (legOk_prepareAuthM5SendHC false S K_on K_ro opk (by eok_rfl : ExprOk 30 400 _) _ _) <|
    LegOk.caseOpt (ExprOk.var _) (by lok_rfl : LegOk 60 700 0 0 _) <|
    LegOk.bind (⟨by k_rfl, by k_rfl, by k_rfl⟩ : LegOk 150 4000 2 2 _) <|
    LegOk.bind (LegOk.query _ (by eok_rfl : ExprOk 40 400 _)) <|
    LegOk.caseOpt (ExprOk.var _) (⟨by k_rfl, by k_rfl, by k_rfl⟩ : LegOk 400 7000 0 0 _) <|
    LegOk.letV (⟨by k_rfl, by k_rfl, by k_rfl⟩ : ExprOk 200 4000 _) <|
    LegOk.ite (by eok_rfl : ExprOk 40 500 _) (by lok_rfl : LegOk 100 1200 0 0 _) <|
    LegOk.bind (LegOk.ite (by eok_rfl : ExprOk 30 300 _) (LegOk.samplePrim .msgKeys80)
      (LegOk.query _ (by eok_rfl : ExprOk 30 300 _))) <|
    LegOk.bind (LegOk.query _ (by eok_rfl : ExprOk 40 400 _)) <|
    LegOk.bind (legOk_finishAuthM5SendNoPHC (by eok_rfl : ExprOk 100 1500 _)) <|
    (⟨by k_rfl, by k_rfl, by k_rfl⟩ : LegOk 300 5000 0 0 _)).le

private theorem legOk_m5CpaSendPostClosedHC (S : Setup) (K_on K_ro : Nat) (opk : Bool) :
    LegOk 12000 240000 25 65 (m5CpaSendPostClosedHC S K_on K_ro opk) := by
  unfold m5CpaSendPostClosedHC m5CpaSendPostHC m5CpaFinishNormalSendHC
  exact (LegOk.letV (by eok_rfl : ExprOk 10 100 _) <| LegOk.letV (by eok_rfl : ExprOk 10 100 _) <|
    LegOk.letV (by eok_rfl : ExprOk 10 100 _) <| LegOk.letV (by eok_rfl : ExprOk 10 100 _) <|
    LegOk.letV (by eok_rfl : ExprOk 10 100 _) <|
    LegOk.ite (by cases opk <;> eok_rfl : ExprOk 30 400 _) (by lok_rfl : LegOk 60 700 0 0 _) <|
    LegOk.bind (legOk_prepareAuthM5SendHC false S K_on K_ro opk (by eok_rfl : ExprOk 30 400 _) _ _) <|
    LegOk.caseOpt (ExprOk.var _) (by lok_rfl : LegOk 60 700 0 0 _) <|
    LegOk.bind (⟨by k_rfl, by k_rfl, by k_rfl⟩ : LegOk 150 4000 2 2 _) <|
    LegOk.bind (LegOk.query _ (by eok_rfl : ExprOk 40 400 _)) <|
    LegOk.caseOpt (ExprOk.var _) (⟨by k_rfl, by k_rfl, by k_rfl⟩ : LegOk 400 7000 0 0 _) <|
    LegOk.bind (LegOk.ite (by eok_rfl : ExprOk 30 300 _) (LegOk.samplePrim .msgKeys80)
      (LegOk.query _ (by eok_rfl : ExprOk 30 300 _))) <|
    LegOk.letV (⟨by k_rfl, by k_rfl, by k_rfl⟩ : ExprOk 200 4000 _) <|
    LegOk.bind (LegOk.query _ (by eok_rfl : ExprOk 40 400 _)) <|
    LegOk.bind (legOk_finishAuthM5SendNoPHC (by eok_rfl : ExprOk 100 1500 _)) <|
    (⟨by k_rfl, by k_rfl, by k_rfl⟩ : LegOk 300 5000 0 0 _)).le

private theorem legOk_m5CpaResumeLegHC : LegOk 3000 45000 0 5 m5CpaResumeLegHC := by
  unfold m5CpaResumeLegHC
  exact (LegOk.letV (by eok_rfl : ExprOk 10 100 _) <| LegOk.letV (by eok_rfl : ExprOk 10 100 _) <|
    LegOk.letV (by eok_rfl : ExprOk 10 100 _) <| LegOk.letV (by eok_rfl : ExprOk 10 100 _) <|
    LegOk.letV (by eok_rfl : ExprOk 10 100 _) <| LegOk.letV (by eok_rfl : ExprOk 40 500 _) <|
    LegOk.letV (by eok_rfl : ExprOk 10 100 _) <| LegOk.letV (by eok_rfl : ExprOk 10 100 _) <|
    LegOk.letV (by eok_rfl : ExprOk 10 100 _) <| LegOk.letV (by eok_rfl : ExprOk 10 100 _) <|
    LegOk.letV (by eok_rfl : ExprOk 10 100 _) <| LegOk.letV (by eok_rfl : ExprOk 10 100 _) <|
    LegOk.bind (legOk_finishAuthM5SendNoPHC (by eok_rfl : ExprOk 100 1500 _)) <|
    (⟨by k_rfl, by k_rfl, by k_rfl⟩ : LegOk 300 5000 0 0 _)).le

private theorem cpaBaseArm_nb (S : Setup) {arg : Ty pqSig}
    {step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5}
    (hs : legMapNB 5900
      (letV (Γ := [.prod authM5StateTy arg]) (.fst (.var .zero)) fun mst =>
       letV (.snd (.var (.succ .zero))) fun x => step mst x) = true) :
    compNB 5969 (cpaM5BaseArmC (Γ := [(authCodec S).Q]) step) = true := by
  unfold cpaM5BaseArmC
  exact compNB_mono (K := (5900 + 20 + 5) + 40 + 1) (by decide)
    (compNB_bind (compNB_liftM5Comp1_tlAuthPrim (K := 5900) (Ke := 20) rfl hs) rfl)

private theorem cpaBaseArm_pb (S : Setup) {arg : Ty pqSig}
    {step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5}
    (hs : legAuthPhaseB 48000 14 9
      (letV (Γ := [.prod authM5StateTy arg]) (.fst (.var .zero)) fun mst =>
       letV (.snd (.var (.succ .zero))) fun x => step mst x) = true) :
    authPhaseB 48874 14 9 (cpaM5BaseArmC (Γ := [(authCodec S).Q]) step) = true := by
  unfold cpaM5BaseArmC
  exact authPhaseB_mono (L := (48000 + 200 + 10) + 500 + 6) (S := 14 + 0) (Q := 9 + 0)
    (by decide) (by decide) (by decide)
    (authPhaseB_bind (L1 := 48000 + 200 + 10) (S1 := 14) (Q1 := 9) (L2 := 500) (S2 := 0) (Q2 := 0)
      (authPhaseB_liftM5Comp1_tlAuthPrim (L := 48000) (S := 14) (Q := 9) (Le := 200) rfl hs) rfl)

private theorem cpaBaseArm_ops (S : Setup) {arg : Ty pqSig}
    {step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5}
    (hs : SitesBudgetV.compOpsB legacyLitMFB
      (letV (Γ := [.prod authM5StateTy arg]) (.fst (.var .zero)) fun mst =>
       letV (.snd (.var (.succ .zero))) fun x => step mst x) = true) :
    SitesBudgetV.compOpsB pqAuthMFOpB (cpaM5BaseArmC (Γ := [(authCodec S).Q]) step) = true := by
  unfold cpaM5BaseArmC; exact compOpsB_bind (compOpsB_liftM5Comp1_tlAuthPrim_pqAuthMF rfl hs) rfl

theorem cpaM5H_init_nb (S : Setup) (b : QueryBudget) :
    compNB (1000 + 10 + 10) (aeadCpaM5_1KeyKindProgH S b).init = true := by
  simp only [aeadCpaM5_1KeyKindProgH, cpaM5KindInitHC, cpaM5KindInitC]
  exact compNB_shadowInitC (compNB_mono (K := (700 + 10 + 5) + 280 + 1) (by decide)
    (compNB_bind (compNB_liftM5Comp1_tlAuthPrim (K := 700) (Ke := 10) rfl (by k_rfl)) rfl)) rfl

theorem cpaM5H_chDone_nb (S : Setup) (b : QueryBudget) :
    compNB (500 + 10) (aeadCpaM5_1KeyKindProgH S b).chDone = true := by
  simp only [aeadCpaM5_1KeyKindProgH, cpaM5KindChDoneHC, cpaM5KindChDoneC]
  exact compNB_shadowFstC (compNB_mono (K := 480 + 10 + 5) (by decide)
    (compNB_liftM5Comp1_tlAuthPrim (K := 480) (Ke := 10) rfl rfl))

theorem cpaM5H_resume_nb (S : Setup) (b : QueryBudget) :
    compNB 5000 (aeadCpaM5_1KeyKindProgH S b).resume = true := by
  simp only [aeadCpaM5_1KeyKindProgH, cpaM5KindResumeHC]
  exact compNB_mono (K := (3000 + 40 + 5) + 100 + 1) (by decide)
    (compNB_bind (compNB_liftM5Comp1_tlAuthPrim (K := 3000) (Ke := 40) rfl legOk_m5CpaResumeLegHC.nb) rfl)

theorem cpaM5H_finish_nb (S : Setup) (b : QueryBudget) :
    compNB (1000 + 10) (aeadCpaM5_1KeyKindProgH S b).finish = true := by
  simp only [aeadCpaM5_1KeyKindProgH, cpaM5KindFinishHC, cpaM5KindFinishC]
  exact compNB_shadowFstC (compNB_mono (K := 970 + 20 + 5) (by decide)
    (compNB_liftM5Comp1_tlAuthPrim (K := 970) (Ke := 20) rfl (by k_rfl)))

private theorem cpaM5RecvArmHC_nb (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    compNB 35989 (cpaM5RecvArmHC S F opk (Γ := [(authCodec S).Q])) = true := by
  unfold cpaM5RecvArmHC
  exact compNB_mono (K := 31959 + 4000 + 30) (by decide)
    (compNB_shadowBindC (K1 := 31959) (K2 := 4000)
      (compNB_mono (K := (15000 + 30 + 5) + 10 + 1) (by decide)
        (compNB_bind (compNB_liftM5Comp1_tlAuthPrim (K := 15000) (Ke := 30) rfl
          (legOk_m5CpaRecvClosedHC S F.K_on F.K_ro opk).nb) rfl))
      (compNB_mono (K := 3800 + 30 + 1) (by decide)
        (compNB_bind (compNB_syncM5ShadowRespC F.K_cap rfl rfl) rfl)))

theorem cpaM5H_handlePre_nb (S : Setup) (b : QueryBudget) :
    compNB (8 * 6000 + 4 * 36000 + 35) (aeadCpaM5_1KeyKindProgH S b).handlePre = true := by
  let F := AuthKindFuels.ofBudget S b
  have hS : ∀ opk, compNB 36000 (cpaM5SendPreArmHC S F opk (Γ := [(authCodec S).Q])) = true := fun opk => by
    unfold cpaM5SendPreArmHC
    exact compNB_mono (K := (12000 + 30 + 5) + (10 + (3800 + 40 + 1) + 30 + 1) + 1) (by decide)
      (compNB_bind (compNB_liftM5Comp1_tlAuthPrim (K := 12000) (Ke := 30) rfl
          (legOk_m5CpaSendPreClosedHC S F.K_on F.K_ro opk).nb)
        (compNB_caseSum (K0 := 10) rfl
          (compNB_bind (compNB_syncM5ShadowRespC F.K_cap rfl rfl) rfl) rfl))
  have hR : ∀ opk, compNB 36000 (cpaM5WrapInlH (cpaM5RecvArmHC S F opk (Γ := [(authCodec S).Q]))) = true := fun opk => by
    unfold cpaM5WrapInlH
    exact compNB_bind (K1 := 35989) (K2 := 10) (cpaM5RecvArmHC_nb S F opk) rfl
  simp only [aeadCpaM5_1KeyKindProgH, cpaM5KindHandlePreHC]
  refine compNB_dispatchAuthQ 6000 36000 rfl ?_ ?_ ?_ ?_ (hS true) (hS false) (hR true) (hR false)
    (compNB_bind (K1 := 5989) (K2 := 10) (compNB_shadowArmC (K := 5969) (by
      unfold cpaM5RoArmC; exact compNB_mono (K := 2500 + 30 + 1) (by decide)
        (compNB_bind (compNB_roM5ShadowArmC aiAuthPrim false F.K_cap rfl rfl) rfl))) rfl)
    (compNB_bind (K1 := 5989) (K2 := 10) (compNB_shadowArmC (K := 5969) (by
      unfold cpaM5RoRootArmC; exact compNB_mono (K := 2500 + 30 + 1) (by decide)
        (compNB_bind (compNB_roRootM5ShadowArmC aiAuthPrim false F.K_cap rfl rfl) rfl))) rfl)
    rfl ?_
  all_goals exact compNB_bind (K1 := 5989) (K2 := 10) (compNB_shadowArmC (K := 5969) (cpaBaseArm_nb S (by k_rfl))) rfl

theorem cpaM5H_handlePost_nb (S : Setup) (b : QueryBudget) :
    compNB (8 * 6000 + 4 * 36000 + 35) (aeadCpaM5_1KeyKindProgH S b).handlePost = true := by
  let F := AuthKindFuels.ofBudget S b
  have hS : ∀ opk, compNB 36000 (cpaM5SendPostArmHC S F opk (Γ := [(authCodec S).Q])) = true := fun opk => by
    unfold cpaM5SendPostArmHC
    exact compNB_shadowBindC (K1 := 31970) (K2 := 4000)
      (compNB_mono (K := 12000 + 30 + 5) (by decide)
        (compNB_liftM5Comp1_tlAuthPrim (K := 12000) (Ke := 30) rfl
          (legOk_m5CpaSendPostClosedHC S F.K_on F.K_ro opk).nb))
      (compNB_mono (K := 3800 + 30 + 1) (by decide)
        (compNB_bind (compNB_syncM5ShadowRespC F.K_cap rfl rfl) rfl))
  have hR : ∀ opk, compNB 36000 (cpaM5RecvArmHC S F opk (Γ := [(authCodec S).Q])) = true :=
    fun opk => compNB_mono (by decide) (cpaM5RecvArmHC_nb S F opk)
  simp only [aeadCpaM5_1KeyKindProgH, cpaM5KindHandlePostHC]
  refine compNB_dispatchAuthQ 6000 36000 rfl ?_ ?_ ?_ ?_ (hS true) (hS false) (hR true) (hR false)
    (compNB_shadowArmC (K := 5980) (by
      unfold cpaM5RoArmC; exact compNB_mono (K := 2500 + 30 + 1) (by decide)
        (compNB_bind (compNB_roM5ShadowArmC aiAuthPrim false F.K_cap rfl rfl) rfl)))
    (compNB_shadowArmC (K := 5980) (by
      unfold cpaM5RoRootArmC; exact compNB_mono (K := 2500 + 30 + 1) (by decide)
        (compNB_bind (compNB_roRootM5ShadowArmC aiAuthPrim false F.K_cap rfl rfl) rfl)))
    rfl ?_
  all_goals exact compNB_shadowArmC (K := 5980) (compNB_mono (by decide) (cpaBaseArm_nb S (by k_rfl)))

theorem cpaM5H_init_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (20000 + 200 + 80) 20 20 (aeadCpaM5_1KeyKindProgH S b).init = true := by
  simp only [aeadCpaM5_1KeyKindProgH, cpaM5KindInitHC, cpaM5KindInitC]
  exact authPhaseB_shadowInitC (authPhaseB_mono (L := (14000 + 100 + 10) + 5000 + 6) (S := 20 + 0)
    (Q := 20 + 0) (by decide) (by decide) (by decide)
    (authPhaseB_bind (L1 := 14000 + 100 + 10) (S1 := 20) (Q1 := 20) (L2 := 5000) (S2 := 0) (Q2 := 0)
      (authPhaseB_liftM5Comp1_tlAuthPrim (L := 14000) (S := 20) (Q := 20) (Le := 100) rfl (by k_rfl)) (by k_rfl))) rfl

theorem cpaM5H_chDone_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (10000 + 25) 5 5 (aeadCpaM5_1KeyKindProgH S b).chDone = true := by
  simp only [aeadCpaM5_1KeyKindProgH, cpaM5KindChDoneHC, cpaM5KindChDoneC]
  exact authPhaseB_shadowFstC (authPhaseB_mono (L := 9000 + 100 + 10) (S := 5) (Q := 5)
    (by decide) (by decide) (by decide)
    (authPhaseB_liftM5Comp1_tlAuthPrim (L := 9000) (S := 5) (Q := 5) (Le := 100) rfl rfl))

theorem cpaM5H_resume_pb (S : Setup) (b : QueryBudget) :
    authPhaseB 60000 30 30 (aeadCpaM5_1KeyKindProgH S b).resume = true := by
  simp only [aeadCpaM5_1KeyKindProgH, cpaM5KindResumeHC]
  exact authPhaseB_mono (L := (45000 + 500 + 10) + 1000 + 6) (S := 0 + 0) (Q := 5 + 0)
    (by decide) (by decide) (by decide)
    (authPhaseB_bind (L1 := 45000 + 500 + 10) (S1 := 0) (Q1 := 5) (L2 := 1000) (S2 := 0) (Q2 := 0)
      (authPhaseB_liftM5Comp1_tlAuthPrim (L := 45000) (S := 0) (Q := 5) (Le := 500) rfl legOk_m5CpaResumeLegHC.pb) rfl)

theorem cpaM5H_finish_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (20000 + 25) 5 5 (aeadCpaM5_1KeyKindProgH S b).finish = true := by
  simp only [aeadCpaM5_1KeyKindProgH, cpaM5KindFinishHC, cpaM5KindFinishC]
  exact authPhaseB_shadowFstC (authPhaseB_mono (L := 19600 + 200 + 10) (S := 5) (Q := 5)
    (by decide) (by decide) (by decide)
    (authPhaseB_liftM5Comp1_tlAuthPrim (L := 19600) (S := 5) (Q := 5) (Le := 200) rfl (by k_rfl)))

private theorem cpaM5RecvArmHC_pb (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    authPhaseB 478994 59 119 (cpaM5RecvArmHC S F opk (Γ := [(authCodec S).Q])) = true := by
  unfold cpaM5RecvArmHC
  exact authPhaseB_mono (L := 421310 + 57524 + 160) (S := 49 + 10) (Q := 106 + 13)
    (by decide) (by decide) (by decide)
    (authPhaseB_shadowBindC (L1 := 421310) (S1 := 49) (Q1 := 106) (L2 := 57524) (S2 := 10) (Q2 := 13)
      (authPhaseB_mono (L := (320000 + 300 + 10) + 500 + 6) (S := 10 + 0) (Q := 80 + 0)
        (by decide) (by decide) (by decide)
        (authPhaseB_bind (L1 := 320000 + 300 + 10) (S1 := 10) (Q1 := 80) (L2 := 500) (S2 := 0) (Q2 := 0)
          (authPhaseB_liftM5Comp1_tlAuthPrim (L := 320000) (S := 10) (Q := 80) (Le := 300) rfl
            (legOk_m5CpaRecvClosedHC S F.K_on F.K_ro opk).pb) rfl))
      (authPhaseB_mono (L := 37000 + 500 + 6) (S := 0 + 0) (Q := 0 + 0)
        (by decide) (by decide) (by decide)
        (authPhaseB_bind (L1 := 37000) (S1 := 0) (Q1 := 0) (L2 := 500) (S2 := 0) (Q2 := 0)
          (authPhaseB_syncM5ShadowRespC F.K_cap rfl rfl) rfl)))

private theorem authPhaseB_caseSum {L0 L1 S1 Q1 L2 S2 Q2 : Nat} {Γ a b t}
    {e : Expr pqAtomicOps Γ (.sum a b)} {l : Comp pqAtomicOps _root_.SignalPqxdh.Costed.pqAuthPrimIface (a :: Γ) t}
    {r : Comp pqAtomicOps _root_.SignalPqxdh.Costed.pqAuthPrimIface (b :: Γ) t}
    (he : exprLenB L0 e = true) (hl : authPhaseB L1 S1 Q1 l = true) (hr : authPhaseB L2 S2 Q2 r = true) :
    authPhaseB (L0 + L1 + L2 + 39) (S1 + S2) (Q1 + Q2) (.caseSum e l r) = true := by
  simp only [authPhaseB, Bool.and_eq_true] at hl hr ⊢
  have := of_exprLenB he
  have := Nat.le_of_ble_eq_true hl.1.1; have := Nat.le_of_ble_eq_true hl.1.2; have := Nat.le_of_ble_eq_true hl.2
  have := Nat.le_of_ble_eq_true hr.1.1; have := Nat.le_of_ble_eq_true hr.1.2; have := Nat.le_of_ble_eq_true hr.2
  exact ⟨⟨Nat.ble_eq_true_of_le (by dsimp only [pqAuthTightCompLen]; omega),
    Nat.ble_eq_true_of_le (by dsimp only [Form1.Pqxdh.Desc.compSamps]; omega)⟩,
    Nat.ble_eq_true_of_le (by dsimp only [Form1.Pqxdh.Desc.compQueries]; omega)⟩

theorem cpaM5H_handlePre_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (8 * 50000 + 2 * 480000 + 2 * 480000 + 550) (8 * 15 + 2 * 60 + 2 * 60)
      (8 * 10 + 2 * 120 + 2 * 120) (aeadCpaM5_1KeyKindProgH S b).handlePre = true := by
  let F := AuthKindFuels.ofBudget S b
  have hS : ∀ opk, authPhaseB 480000 60 120 (cpaM5SendPreArmHC S F opk (Γ := [(authCodec S).Q])) = true := fun opk => by
    unfold cpaM5SendPreArmHC
    exact authPhaseB_mono (L := (240000 + 300 + 10) + (50 + (37000 + 500 + 6) + 500 + 39) + 6)
      (S := 25 + (0 + 0)) (Q := 65 + (0 + 0)) (by decide) (by decide) (by decide)
      (authPhaseB_bind (L1 := 240000 + 300 + 10) (S1 := 25) (Q1 := 65)
        (L2 := 50 + (37000 + 500 + 6) + 500 + 39) (S2 := 0 + 0) (Q2 := 0 + 0)
        (authPhaseB_liftM5Comp1_tlAuthPrim (L := 240000) (S := 25) (Q := 65) (Le := 300) rfl
          (legOk_m5CpaSendPreClosedHC S F.K_on F.K_ro opk).pb)
        (authPhaseB_caseSum (L0 := 50) (L1 := 37000 + 500 + 6) (S1 := 0) (Q1 := 0) (L2 := 500) (S2 := 0) (Q2 := 0) rfl
          (authPhaseB_bind (L1 := 37000) (S1 := 0) (Q1 := 0) (L2 := 500) (S2 := 0) (Q2 := 0)
            (authPhaseB_syncM5ShadowRespC F.K_cap rfl rfl) rfl) rfl))
  have hR : ∀ opk, authPhaseB 480000 60 120 (cpaM5WrapInlH (cpaM5RecvArmHC S F opk (Γ := [(authCodec S).Q]))) = true := fun opk => by
    unfold cpaM5WrapInlH
    exact authPhaseB_bind (L1 := 478994) (S1 := 59) (Q1 := 119) (L2 := 1000) (S2 := 1) (Q2 := 1)
      (cpaM5RecvArmHC_pb S F opk) rfl
  have hRo : authPhaseB 48874 14 9 (cpaM5RoArmC F.K_cap (Γ := [(authCodec S).Q])) = true := by
    unfold cpaM5RoArmC
    exact authPhaseB_mono (L := 26000 + 500 + 6) (S := 3 + 0) (Q := 0 + 0) (by decide) (by decide) (by decide)
      (authPhaseB_bind (L1 := 26000) (S1 := 3) (Q1 := 0) (L2 := 500) (S2 := 0) (Q2 := 0)
        (authPhaseB_roM5ShadowArmC aiAuthPrim false F.K_cap rfl rfl) rfl)
  have hRoR : authPhaseB 48874 14 9 (cpaM5RoRootArmC F.K_cap (Γ := [(authCodec S).Q])) = true := by
    unfold cpaM5RoRootArmC
    exact authPhaseB_mono (L := 26000 + 500 + 6) (S := 3 + 0) (Q := 0 + 0) (by decide) (by decide) (by decide)
      (authPhaseB_bind (L1 := 26000) (S1 := 3) (Q1 := 0) (L2 := 500) (S2 := 0) (Q2 := 0)
        (authPhaseB_roRootM5ShadowArmC aiAuthPrim false F.K_cap rfl rfl) rfl)
  simp only [aeadCpaM5_1KeyKindProgH, cpaM5KindHandlePreHC]
  refine authPhaseB_dispatchAuthQ 50000 15 10 480000 60 120 480000 60 120 rfl ?_ ?_ ?_ ?_
    (hS true) (hS false) (hR true) (hR false)
    (by unfold cpaM5WrapInlH; exact authPhaseB_bind (L1 := 48994) (S1 := 14) (Q1 := 9) (L2 := 1000) (S2 := 1) (Q2 := 1) (authPhaseB_shadowArmC hRo) rfl)
    (by unfold cpaM5WrapInlH; exact authPhaseB_bind (L1 := 48994) (S1 := 14) (Q1 := 9) (L2 := 1000) (S2 := 1) (Q2 := 1) (authPhaseB_shadowArmC hRoR) rfl)
    rfl ?_
  all_goals (
    unfold cpaM5WrapInlH
    exact authPhaseB_bind (L1 := 48994) (S1 := 14) (Q1 := 9) (L2 := 1000) (S2 := 1) (Q2 := 1)
      (authPhaseB_shadowArmC (L := 48874) (S := 14) (Q := 9) (cpaBaseArm_pb S (by k_rfl))) rfl)

theorem cpaM5H_handlePost_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (8 * 50000 + 2 * 480000 + 2 * 480000 + 550) (8 * 15 + 2 * 60 + 2 * 60)
      (8 * 10 + 2 * 120 + 2 * 120) (aeadCpaM5_1KeyKindProgH S b).handlePost = true := by
  let F := AuthKindFuels.ofBudget S b
  have hS : ∀ opk, authPhaseB 480000 60 120 (cpaM5SendPostArmHC S F opk (Γ := [(authCodec S).Q])) = true := fun opk => by
    unfold cpaM5SendPostArmHC
    exact authPhaseB_shadowBindC (L1 := 420310) (S1 := 48) (Q1 := 105) (L2 := 59530) (S2 := 12) (Q2 := 15)
      (authPhaseB_mono (L := 240000 + 300 + 10) (S := 25) (Q := 65) (by decide) (by decide) (by decide)
        (authPhaseB_liftM5Comp1_tlAuthPrim (L := 240000) (S := 25) (Q := 65) (Le := 300) rfl
          (legOk_m5CpaSendPostClosedHC S F.K_on F.K_ro opk).pb))
      (authPhaseB_mono (L := 37000 + 500 + 6) (S := 0 + 0) (Q := 0 + 0) (by decide) (by decide) (by decide)
        (authPhaseB_bind (L1 := 37000) (S1 := 0) (Q1 := 0) (L2 := 500) (S2 := 0) (Q2 := 0)
          (authPhaseB_syncM5ShadowRespC F.K_cap rfl rfl) rfl))
  have hR : ∀ opk, authPhaseB 480000 60 120 (cpaM5RecvArmHC S F opk (Γ := [(authCodec S).Q])) = true :=
    fun opk => authPhaseB_mono (by decide) (by decide) (by decide) (cpaM5RecvArmHC_pb S F opk)
  simp only [aeadCpaM5_1KeyKindProgH, cpaM5KindHandlePostHC]
  refine authPhaseB_dispatchAuthQ 50000 15 10 480000 60 120 480000 60 120 rfl ?_ ?_ ?_ ?_
    (hS true) (hS false) (hR true) (hR false)
    (authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) (by
      unfold cpaM5RoArmC; exact authPhaseB_mono (L := 26000 + 500 + 6) (S := 3 + 0) (Q := 0 + 0)
        (by decide) (by decide) (by decide)
        (authPhaseB_bind (L1 := 26000) (S1 := 3) (Q1 := 0) (L2 := 500) (S2 := 0) (Q2 := 0)
          (authPhaseB_roM5ShadowArmC aiAuthPrim false F.K_cap rfl rfl) rfl)))
    (authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) (by
      unfold cpaM5RoRootArmC; exact authPhaseB_mono (L := 26000 + 500 + 6) (S := 3 + 0) (Q := 0 + 0)
        (by decide) (by decide) (by decide)
        (authPhaseB_bind (L1 := 26000) (S1 := 3) (Q1 := 0) (L2 := 500) (S2 := 0) (Q2 := 0)
          (authPhaseB_roRootM5ShadowArmC aiAuthPrim false F.K_cap rfl rfl) rfl)))
    rfl ?_
  all_goals
    exact authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10)
      (authPhaseB_mono (by decide) (by decide) (by decide) (cpaBaseArm_pb S (by k_rfl)))

theorem cpaM5H_pqAuthMFOpB (S : Setup) (b : QueryBudget) :
    redOps2B pqAuthMFOpB (aeadCpaM5_1KeyKindProgH S b) = true := by
  let F := AuthKindFuels.ofBudget S b
  have hR : ∀ opk, SitesBudgetV.compOpsB pqAuthMFOpB (cpaM5RecvArmHC S F opk (Γ := [(authCodec S).Q])) = true :=
    fun opk => by
      unfold cpaM5RecvArmHC
      exact compOpsB_shadowBindC
        (compOpsB_bind (compOpsB_liftM5Comp1_tlAuthPrim_pqAuthMF rfl
          (legOk_m5CpaRecvClosedHC S F.K_on F.K_ro opk).ops) rfl)
        (compOpsB_bind (compOpsB_syncM5ShadowRespC_pqAuthMF F.K_cap rfl rfl) rfl)
  have hRo : SitesBudgetV.compOpsB pqAuthMFOpB (cpaM5RoArmC F.K_cap (Γ := [(authCodec S).Q])) = true := by
    unfold cpaM5RoArmC; exact compOpsB_bind (compOpsB_roM5ShadowArmC_pqAuthMF aiAuthPrim false F.K_cap rfl rfl) rfl
  have hRoR : SitesBudgetV.compOpsB pqAuthMFOpB (cpaM5RoRootArmC F.K_cap (Γ := [(authCodec S).Q])) = true := by
    unfold cpaM5RoRootArmC; exact compOpsB_bind (compOpsB_roRootM5ShadowArmC_pqAuthMF aiAuthPrim false F.K_cap rfl rfl) rfl
  refine redOps2B_of_sites
    (by simp only [aeadCpaM5_1KeyKindProgH, cpaM5KindInitHC, cpaM5KindInitC]
        exact compOpsB_shadowInitC (compOpsB_bind (compOpsB_liftM5Comp1_tlAuthPrim_pqAuthMF rfl (by k_rfl)) rfl) rfl) ?_
    (by simp only [aeadCpaM5_1KeyKindProgH, cpaM5KindChDoneHC, cpaM5KindChDoneC]
        exact compOpsB_shadowFstC (compOpsB_liftM5Comp1_tlAuthPrim_pqAuthMF rfl rfl))
    (by simp only [aeadCpaM5_1KeyKindProgH, cpaM5KindResumeHC]
        exact compOpsB_bind (compOpsB_liftM5Comp1_tlAuthPrim_pqAuthMF rfl legOk_m5CpaResumeLegHC.ops) rfl) ?_
    (by simp only [aeadCpaM5_1KeyKindProgH, cpaM5KindFinishHC, cpaM5KindFinishC]
        exact compOpsB_shadowFstC (compOpsB_liftM5Comp1_tlAuthPrim_pqAuthMF rfl (by k_rfl)))
  · have hS : ∀ opk, SitesBudgetV.compOpsB pqAuthMFOpB (cpaM5SendPreArmHC S F opk (Γ := [(authCodec S).Q])) = true :=
      fun opk => by
        unfold cpaM5SendPreArmHC
        exact compOpsB_bind
          (compOpsB_liftM5Comp1_tlAuthPrim_pqAuthMF rfl (legOk_m5CpaSendPreClosedHC S F.K_on F.K_ro opk).ops)
          (compOpsB_caseSum rfl (compOpsB_bind (compOpsB_syncM5ShadowRespC_pqAuthMF F.K_cap rfl rfl) rfl) rfl)
    simp only [aeadCpaM5_1KeyKindProgH, cpaM5KindHandlePreHC]
    refine compOpsB_dispatchAuthQ rfl ?_ ?_ ?_ ?_ (hS true) (hS false) (compOpsB_bind (hR true) rfl)
      (compOpsB_bind (hR false) rfl) (compOpsB_bind (compOpsB_shadowArmC hRo) rfl)
      (compOpsB_bind (compOpsB_shadowArmC hRoR) rfl) rfl ?_
    all_goals exact compOpsB_bind (compOpsB_shadowArmC (cpaBaseArm_ops S (by k_rfl))) rfl
  · have hS : ∀ opk, SitesBudgetV.compOpsB pqAuthMFOpB (cpaM5SendPostArmHC S F opk (Γ := [(authCodec S).Q])) = true :=
      fun opk => by
        unfold cpaM5SendPostArmHC
        exact compOpsB_shadowBindC
          (compOpsB_liftM5Comp1_tlAuthPrim_pqAuthMF rfl (legOk_m5CpaSendPostClosedHC S F.K_on F.K_ro opk).ops)
          (compOpsB_bind (compOpsB_syncM5ShadowRespC_pqAuthMF F.K_cap rfl rfl) rfl)
    simp only [aeadCpaM5_1KeyKindProgH, cpaM5KindHandlePostHC]
    refine compOpsB_dispatchAuthQ rfl ?_ ?_ ?_ ?_ (hS true) (hS false) (hR true) (hR false)
      (compOpsB_shadowArmC hRo) (compOpsB_shadowArmC hRoR) rfl ?_
    all_goals exact compOpsB_shadowArmC (cpaBaseArm_ops S (by k_rfl))

private theorem m5CpaBaseArm_cpa45 (S : Setup) {arg : Ty pqSig}
    {step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5}
    (hs : compQueriesB legPrimCpa45B
      (letV (Γ := [.prod authM5StateTy arg]) (.fst (.var .zero)) fun mst =>
       letV (.snd (.var (.succ .zero))) fun x => step mst x) = true) :
    compQueriesB auPTagCpa45B (cpaM5BaseArmC (Γ := [(authCodec S).Q]) step) = true := by
  unfold cpaM5BaseArmC; exact compQueriesB_bind (compQueriesB_liftM5Cpa45 _ _ hs) rfl

private theorem m5CpaSendPre_cpa45 (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    compQueriesB auPTagCpa45B (cpaM5SendPreArmHC S F opk (Γ := [(authCodec S).Q])) = true := by
  unfold cpaM5SendPreArmHC
  exact compQueriesB_bind (compQueriesB_liftM5Cpa45 _ _ (by cases opk <;> k_rfl))
    (compQueriesB_caseSum (compQueriesB_bind (compQueriesB_syncM5ShadowRespC _ _ _) rfl) rfl)

private theorem m5CpaSendPost_cpa45 (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    compQueriesB auPTagCpa45B (cpaM5SendPostArmHC S F opk (Γ := [(authCodec S).Q])) = true := by
  unfold cpaM5SendPostArmHC
  exact compQueriesB_shadowBindC (compQueriesB_liftM5Cpa45 _ _ (by cases opk <;> k_rfl))
    (compQueriesB_bind (compQueriesB_syncM5ShadowRespC _ _ _) rfl)

private theorem m5CpaRecv_cpa45 (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    compQueriesB auPTagCpa45B (cpaM5RecvArmHC S F opk (Γ := [(authCodec S).Q])) = true := by
  unfold cpaM5RecvArmHC
  exact compQueriesB_shadowBindC (compQueriesB_bind (compQueriesB_liftM5Cpa45 _ _ (by cases opk <;> k_rfl)) rfl)
    (compQueriesB_bind (compQueriesB_syncM5ShadowRespC _ _ _) rfl)

theorem cpaM5H_cpa45 (S : Setup) (b : QueryBudget) :
    RedQueriesIn2 (fun t => auPTagCpa45B t = true) (aeadCpaM5_1KeyKindProgH S b) := by
  let F := AuthKindFuels.ofBudget S b
  have hRo : compQueriesB auPTagCpa45B (cpaM5RoArmC F.K_cap (Γ := [(authCodec S).Q])) = true := by
    unfold cpaM5RoArmC; exact compQueriesB_bind (compQueriesB_roM5ShadowArmC aiAuthPrim (p := auPTagCpa45B) false F.K_cap _ _) rfl
  have hRoR : compQueriesB auPTagCpa45B (cpaM5RoRootArmC F.K_cap (Γ := [(authCodec S).Q])) = true := by
    unfold cpaM5RoRootArmC; exact compQueriesB_bind (compQueriesB_roRootM5ShadowArmC aiAuthPrim (p := auPTagCpa45B) false F.K_cap _ _) rfl
  refine ⟨queriesIn_of_compQueriesB (by simp only [aeadCpaM5_1KeyKindProgH, cpaM5KindInitHC]; exact compQueriesB_shadowInitC (by k_rfl)),
    queriesIn_of_compQueriesB ?_,
    queriesIn_of_compQueriesB (by simp only [aeadCpaM5_1KeyKindProgH, cpaM5KindChDoneHC]; exact compQueriesB_shadowFstC (by k_rfl)),
    queriesIn_of_compQueriesB (by simp only [aeadCpaM5_1KeyKindProgH, cpaM5KindResumeHC]; exact compQueriesB_bind (compQueriesB_liftM5Cpa45 _ _ (by k_rfl)) rfl),
    queriesIn_of_compQueriesB ?_,
    queriesIn_of_compQueriesB (by simp only [aeadCpaM5_1KeyKindProgH, cpaM5KindFinishHC]; exact compQueriesB_shadowFstC (by unfold cpaM5KindFinishC; exact compQueriesB_liftM5Cpa45 _ _ (by k_rfl)))⟩
  · simp only [aeadCpaM5_1KeyKindProgH, cpaM5KindHandlePreHC]
    refine compQueriesB_dispatchAuthQ ?_ ?_ ?_ ?_ (m5CpaSendPre_cpa45 S F true) (m5CpaSendPre_cpa45 S F false)
      (compQueriesB_bind (m5CpaRecv_cpa45 S F true) rfl) (compQueriesB_bind (m5CpaRecv_cpa45 S F false) rfl)
      (compQueriesB_bind (compQueriesB_shadowArmC hRo) rfl)
      (compQueriesB_bind (compQueriesB_shadowArmC hRoR) rfl) rfl ?_
    all_goals exact compQueriesB_bind (compQueriesB_shadowArmC (m5CpaBaseArm_cpa45 S (by k_rfl))) rfl
  · simp only [aeadCpaM5_1KeyKindProgH, cpaM5KindHandlePostHC]
    refine compQueriesB_dispatchAuthQ ?_ ?_ ?_ ?_ (m5CpaSendPost_cpa45 S F true) (m5CpaSendPost_cpa45 S F false)
      (m5CpaRecv_cpa45 S F true) (m5CpaRecv_cpa45 S F false)
      (compQueriesB_shadowArmC hRo) (compQueriesB_shadowArmC hRoR) rfl ?_
    all_goals exact compQueriesB_shadowArmC (m5CpaBaseArm_cpa45 S (by k_rfl))

theorem cpaM5H_exact (S : Setup) (b : QueryBudget) :
    RedQueriesIn2 (fun t => auPTagHmExactB t = true) (aeadCpaM5_1KeyKindProgH S b) :=
  redQueriesIn2_mono (fun _ => auPTagCpa45B_imp_hmExact) (cpaM5H_cpa45 S b)

theorem cpaM5H_inRange (S : Setup) (b : QueryBudget) :
    RedQueriesIn2 (AuthPTagInRange tightWidths) (aeadCpaM5_1KeyKindProgH S b) :=
  redQueriesIn2_mono (fun _ => auPTagHmExactB_inRange) (cpaM5H_exact S b)

end Computational.Proofs.WordRAM.Compile.PqMFAuthM5CpaStats
