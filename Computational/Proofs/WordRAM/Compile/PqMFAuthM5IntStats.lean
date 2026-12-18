/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntH  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFAuthM5Base  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFAuthM5CpaStats  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFTightAuth  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.LenAIRfl
import Computational.Proofs.WordRAM.Form1.PqOpsShadowAuth

/-!
# Static Node, Tight-Length, Macro-Free Op, and Query-Tag Bounds for `prfHmacM5_1KeyKindProgH`
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqMFAuthM5IntStats

open CompCompileOpsOn (redOpsB)
open CompOpsBLemmas (compOpsB_bind)
open CompileSimOn (RedQueriesIn)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiPrfHmac embedTy mapAuthPrimQuery mapComp
  tlPrfHmac)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (RSM5
  authM5StateTy liftM5Comp1 liftM5PrimChal1)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt (m5IntARecvSchedC
  m5IntBRecvPreC m5IntBRecvSchedC m5IntBaseArmC m5IntSRecvSchedC prfHmacM5FinishC prfHmacM5InitC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntH (m5IntASendTailHC
  m5IntBSendTailHC m5IntRecvArmHC m5IntRecvHC m5IntSSendTailHC m5IntSendArmHC m5IntSendHC
  prfHmacM5FinishHC prfHmacM5HandleHC prfHmacM5InitHC prfHmacM5_1KeyKindProgH)
open Form1.PqOpsShadowAuth (compOpsB_dispatchAuthQ compOpsB_shadowArmC compOpsB_shadowBindC
  compOpsB_shadowFstC compOpsB_shadowInitC)
open Form1.Pqxdh.CanonComp (PrfHmacTagInRange tightWidths)
open Form1.Pqxdh.PqCanonFuels (TightPrfHmacExactTag auPTagHmExactB tightPrfHmacExactB)
open Form1.Pqxdh.PqCanonMFOps (redOpsB_of_sites)
open PqAuthMFTable (pqAuthMFOpB)
open PqMFAuthM5Base (ExprOk LegOk authPhaseB_liftM5Comp1_tlPrfHmac authPhaseB_liftM5PrimChal1_tlPrfHmac
  authPhaseB_mapComp_tlPrfHmac authPhaseB_roM5ShadowArmC authPhaseB_roRootM5ShadowArmC
  authPhaseB_syncM5ShadowRespC compNB_liftM5Comp1_tlPrfHmac compNB_liftM5PrimChal1_tlPrfHmac
  compNB_roM5ShadowArmC compNB_roRootM5ShadowArmC compNB_syncM5ShadowRespC
  compOpsB_liftM5Comp1_tlPrfHmac_pqAuthMF compOpsB_liftM5PrimChal1_tlPrfHmac_pqAuthMF
  compOpsB_mapComp_tlPrfHmac_pqAuthMF compOpsB_roM5ShadowArmC_pqAuthMF
  compOpsB_roRootM5ShadowArmC_pqAuthMF compOpsB_syncM5ShadowRespC_pqAuthMF compQueriesB
  compQueriesB_bind compQueriesB_dispatchAuthQ compQueriesB_liftM5Comp1 compQueriesB_mapComp
  compQueriesB_roM5ShadowArmC compQueriesB_roRootM5ShadowArmC compQueriesB_shadowArmC
  compQueriesB_shadowBindC compQueriesB_shadowFstC compQueriesB_shadowInitC
  compQueriesB_syncM5ShadowRespC legAuthPhaseB legOk_evalCorruptedTailKC legOk_evalIdealRootCacheKC
  legOk_finishAuthM5RecvKC legOk_finishAuthM5SendNoPHC legOk_finishNonIdealSendHC
  legOk_finishUnifSendHC legOk_prepareAuthM5RecvHC legOk_prepareAuthM5SendHC legacyLitMFB
  queriesIn_of_compQueriesB redQueriesIn_mono)
open PqMFAuthM5CpaStats (auPTagHmExactB_inRange legPrimExactB)
open PqMFNodesAuth1 (compNB_dispatchAuthQ compNB_shadowArmC compNB_shadowBindC compNB_shadowFstC
  compNB_shadowInitC)
open PqMFNodesKeyInd (compNB compNB_bind compNB_mapComp_tlPrfHmac compNB_mono legMapNB)
open PqMFTightAuth (authPhaseB authPhaseB_bind authPhaseB_dispatchAuthQ authPhaseB_mono
  authPhaseB_shadowArmC authPhaseB_shadowBindC authPhaseB_shadowFstC authPhaseB_shadowInitC)
open _root_.ReductionDsl (Comp Expr Ty Var pqAtomicOps)
open _root_.ReductionDsl.GameCodec (Q)
open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.SignalPqxdh.Costed (authCodec pqPrfHmacIface)
open _root_.SignalPqxdh.LegacyCosted (hmacPrfOracle pqPrimIface pqSig pqxdhOps)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (Ext letV liftPrimComp)

local macro "k_rfl" : tactic => `(tactic| as_aux_lemma => kernel_rfl)
local macro "eok_rfl" : tactic => `(tactic| exact ⟨rfl, rfl, rfl⟩)
local macro "lok_rfl" : tactic => `(tactic| exact ⟨rfl, rfl, rfl⟩)

private theorem legOk_m5IntSendHC (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    LegOk 31935 450000 45 100 (m5IntSendHC S F opk) := by
  unfold m5IntSendHC m5IntASendTailHC m5IntSSendTailHC m5IntBSendTailHC
  exact (LegOk.letV (by eok_rfl : ExprOk 10 100 _) <| LegOk.letV (by eok_rfl : ExprOk 10 100 _) <|
    LegOk.letV (by eok_rfl : ExprOk 10 100 _) <| LegOk.letV (by eok_rfl : ExprOk 10 100 _) <|
    LegOk.letV (by eok_rfl : ExprOk 10 100 _) <|
    LegOk.ite (by cases opk <;> eok_rfl : ExprOk 30 400 _) (by lok_rfl : LegOk 100 1200 0 0 _) <|
    LegOk.bind (LegOk.liftPrimComp (legOk_prepareAuthM5SendHC false S F.K_on F.K_ro opk
        (by eok_rfl : ExprOk 5 10 _) _ _)) <|
    LegOk.caseOpt (ExprOk.var _) (by lok_rfl : LegOk 100 1200 0 0 _) <|
    LegOk.caseSum (ExprOk.var _)
      (LegOk.bind
        (LegOk.ite (by eok_rfl : ExprOk 30 300 _)
          (LegOk.bind (by lok_rfl : LegOk 20 161 1 0 _) <|
           LegOk.bind (by lok_rfl : LegOk 20 161 1 0 _) <|
           LegOk.bind (LegOk.liftPrimComp (LegOk.query _ (by eok_rfl : ExprOk 40 400 _))) <|
           LegOk.caseOpt (ExprOk.var _) (⟨by k_rfl, by k_rfl, by k_rfl⟩ : LegOk 400 7000 0 0 _) <|
           LegOk.letV (⟨by k_rfl, by k_rfl, by k_rfl⟩ : ExprOk 200 4000 _) <|
           LegOk.letV (by eok_rfl : ExprOk 20 200 _) <|
           LegOk.bind (LegOk.liftPrimComp (⟨by k_rfl, by k_rfl, by k_rfl⟩ : LegOk 900 18000 6 4 _)) <|
           LegOk.bind
             (LegOk.caseSum (ExprOk.var _) (by lok_rfl : LegOk 10 100 0 0 _)
               (LegOk.bind (LegOk.caseOpt (by eok_rfl : ExprOk 10 100 _)
                   (LegOk.query _ (⟨by k_rfl, by k_rfl, by k_rfl⟩ : ExprOk 120 2000 _))
                   (by lok_rfl : LegOk 10 100 0 0 _)) <|
                LegOk.liftPrimComp (⟨by k_rfl, by k_rfl, by k_rfl⟩ : LegOk 500 10000 2 2 _))) <|
           LegOk.caseOpt (by eok_rfl : ExprOk 10 100 _)
             (⟨by k_rfl, by k_rfl, by k_rfl⟩ : LegOk 450 8000 0 0 _) <|
           LegOk.bind (LegOk.liftPrimComp (legOk_finishAuthM5SendNoPHC (by eok_rfl : ExprOk 100 1500 _)))
             (by lok_rfl : LegOk 100 1200 0 0 _))
          (LegOk.bind (LegOk.liftPrimComp (legOk_finishNonIdealSendHC _ _ _))
            (by lok_rfl : LegOk 30 400 0 0 _)))
        (by lok_rfl : LegOk 40 500 0 0 _))
      (LegOk.caseSum (ExprOk.var _)
        (LegOk.bind
          (LegOk.letV (by eok_rfl : ExprOk 40 500 _) <| LegOk.letV (by eok_rfl : ExprOk 30 300 _) <|
           LegOk.bind (⟨by k_rfl, by k_rfl, by k_rfl⟩ : LegOk 150 4000 2 2 _) <|
           LegOk.bind (LegOk.liftPrimComp (LegOk.query _ (by eok_rfl : ExprOk 40 400 _))) <|
           LegOk.caseOpt (ExprOk.var _) (⟨by k_rfl, by k_rfl, by k_rfl⟩ : LegOk 400 7000 0 0 _) <|
           LegOk.letV (⟨by k_rfl, by k_rfl, by k_rfl⟩ : ExprOk 200 4000 _) <|
           LegOk.ite (by eok_rfl : ExprOk 30 300 _)
             (LegOk.bind (by lok_rfl : LegOk 20 567 3 0 _) <|
              LegOk.bind (LegOk.liftPrimComp (LegOk.query _ (by eok_rfl : ExprOk 40 400 _))) <|
              LegOk.bind (⟨by k_rfl, by k_rfl, by k_rfl⟩ : LegOk 300 6000 1 1 _) <|
              LegOk.bind (LegOk.liftPrimComp (legOk_finishAuthM5SendNoPHC (by eok_rfl : ExprOk 100 1500 _)))
                (by lok_rfl : LegOk 60 800 0 0 _))
             (LegOk.bind (LegOk.liftPrimComp (LegOk.query _ (by eok_rfl : ExprOk 30 300 _))) <|
              LegOk.bind (LegOk.liftPrimComp (LegOk.query _ (by eok_rfl : ExprOk 40 400 _))) <|
              LegOk.bind (LegOk.liftPrimComp (legOk_finishAuthM5SendNoPHC (by eok_rfl : ExprOk 100 1500 _)))
                (by lok_rfl : LegOk 60 800 0 0 _)))
          (by lok_rfl : LegOk 40 500 0 0 _))
        (LegOk.bind
          (LegOk.liftPrimComp
            (LegOk.letV (by eok_rfl : ExprOk 20 200 _) <|
             LegOk.bind (legOk_finishUnifSendHC _ _ _ _) (by lok_rfl : LegOk 80 1000 0 0 _)))
          (by lok_rfl : LegOk 40 500 0 0 _)))).le

private theorem legOk_m5IntRecvHC (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    LegOk 31924 450000 45 100 (m5IntRecvHC S F opk) := by
  unfold m5IntRecvHC m5IntARecvSchedC m5IntSRecvSchedC m5IntBRecvSchedC m5IntBRecvPreC
  exact (LegOk.letV (by eok_rfl : ExprOk 10 100 _) <| LegOk.letV (by eok_rfl : ExprOk 10 100 _) <|
    LegOk.letV (by eok_rfl : ExprOk 10 100 _) <| LegOk.letV (by eok_rfl : ExprOk 10 100 _) <|
    LegOk.bind (LegOk.liftPrimComp (legOk_prepareAuthM5RecvHC false S F.K_on opk _ _ _)) <|
    LegOk.caseOpt (ExprOk.var _) (by lok_rfl : LegOk 40 500 0 0 _) <|
    LegOk.bind
      (LegOk.caseSum (ExprOk.var _)
        (LegOk.bind (LegOk.liftPrimComp
          (LegOk.letV (by eok_rfl : ExprOk 30 300 _) <|
           LegOk.caseOpt (by eok_rfl : ExprOk 30 300 _)
             (LegOk.bind (⟨by k_rfl, by k_rfl, by k_rfl⟩ : LegOk 200 4000 3 0 _) <|
              LegOk.bind (⟨by k_rfl, by k_rfl, by k_rfl⟩ : LegOk 200 4000 2 0 _) <|
              LegOk.ite (by eok_rfl : ExprOk 30 300 _) (by lok_rfl : LegOk 80 1000 0 0 _)
                (LegOk.bind (legOk_evalCorruptedTailKC (by eok_rfl : ExprOk 150 2200 _))
                  (by lok_rfl : LegOk 80 1000 0 0 _)))
             (LegOk.ite (by eok_rfl : ExprOk 30 300 _)
               (LegOk.bind (LegOk.query _ (by eok_rfl : ExprOk 40 500 _)) <|
                LegOk.caseOpt (ExprOk.var _) (by lok_rfl : LegOk 80 1000 0 0 _)
                  (LegOk.ite (⟨by k_rfl, by k_rfl, by k_rfl⟩ : ExprOk 200 3000 _)
                    (⟨by k_rfl, by k_rfl, by k_rfl⟩ : LegOk 250 3500 0 0 _)
                    (LegOk.letV (⟨by k_rfl, by k_rfl, by k_rfl⟩ : ExprOk 450 8000 _) <|
                     LegOk.caseOpt (ExprOk.var _) (by lok_rfl : LegOk 80 1000 0 0 _)
                       (LegOk.bind (⟨by k_rfl, by k_rfl, by k_rfl⟩ : LegOk 1000 20000 4 4 _)
                         (by lok_rfl : LegOk 120 1600 0 0 _)))))
               (LegOk.bind (legOk_evalIdealRootCacheKC F.K_on (by eok_rfl : ExprOk 60 800 _))
                 (by lok_rfl : LegOk 80 1000 0 0 _)))))
          (by lok_rfl : LegOk 30 300 0 0 _))
        (LegOk.caseSum (ExprOk.var _)
          (LegOk.bind (LegOk.liftPrimComp
            (LegOk.letV (by eok_rfl : ExprOk 30 300 _) <|
             LegOk.caseOpt (by eok_rfl : ExprOk 30 300 _)
               (LegOk.bind (⟨by k_rfl, by k_rfl, by k_rfl⟩ : LegOk 200 4000 3 0 _) <|
                LegOk.bind (⟨by k_rfl, by k_rfl, by k_rfl⟩ : LegOk 200 4000 2 0 _) <|
                LegOk.ite (by eok_rfl : ExprOk 30 300 _)
                  (LegOk.bind (LegOk.ite (⟨by k_rfl, by k_rfl, by k_rfl⟩ : ExprOk 100 1500 _)
                      (by lok_rfl : LegOk 10 100 0 0 _)
                      (⟨by k_rfl, by k_rfl, by k_rfl⟩ : LegOk 250 9000 0 5 _))
                    (by lok_rfl : LegOk 120 1600 0 0 _))
                  (LegOk.bind (legOk_evalCorruptedTailKC (by eok_rfl : ExprOk 150 2200 _))
                    (by lok_rfl : LegOk 120 1600 0 0 _)))
               (LegOk.ite (by eok_rfl : ExprOk 30 300 _)
                 (LegOk.bind (LegOk.query _ (by eok_rfl : ExprOk 40 500 _)) <|
                  LegOk.caseOpt (ExprOk.var _) (by lok_rfl : LegOk 80 1000 0 0 _)
                    (LegOk.ite (⟨by k_rfl, by k_rfl, by k_rfl⟩ : ExprOk 200 3000 _)
                      (⟨by k_rfl, by k_rfl, by k_rfl⟩ : LegOk 250 3500 0 0 _)
                      (by lok_rfl : LegOk 80 1000 0 0 _)))
                 (LegOk.bind (legOk_evalIdealRootCacheKC F.K_on (by eok_rfl : ExprOk 60 800 _)) <|
                  LegOk.bind (⟨by k_rfl, by k_rfl, by k_rfl⟩ : LegOk 250 9000 0 5 _)
                    (by lok_rfl : LegOk 120 1600 0 0 _)))))
            (by lok_rfl : LegOk 30 300 0 0 _))
          (LegOk.bind
            (LegOk.bind (LegOk.liftPrimComp
              (LegOk.letV (by eok_rfl : ExprOk 30 300 _) <|
               LegOk.caseOpt (by eok_rfl : ExprOk 30 300 _)
                 (LegOk.bind (⟨by k_rfl, by k_rfl, by k_rfl⟩ : LegOk 200 4000 3 0 _) <|
                  LegOk.bind (⟨by k_rfl, by k_rfl, by k_rfl⟩ : LegOk 200 4000 2 0 _) <|
                  LegOk.ite (by eok_rfl : ExprOk 30 300 _)
                    (LegOk.ite (⟨by k_rfl, by k_rfl, by k_rfl⟩ : ExprOk 100 1500 _)
                      (by lok_rfl : LegOk 100 1200 0 0 _)
                      (LegOk.bind (LegOk.query _ (by eok_rfl : ExprOk 40 500 _)) <|
                       LegOk.caseOpt (ExprOk.var _) (by lok_rfl : LegOk 100 1200 0 0 _)
                         (by lok_rfl : LegOk 140 1800 0 0 _)))
                    (LegOk.bind (legOk_evalCorruptedTailKC (by eok_rfl : ExprOk 150 2200 _))
                      (by lok_rfl : LegOk 120 1600 0 0 _)))
                 (LegOk.ite (by eok_rfl : ExprOk 30 300 _)
                   (LegOk.bind (LegOk.query _ (by eok_rfl : ExprOk 40 500 _)) <|
                    LegOk.caseOpt (ExprOk.var _) (by lok_rfl : LegOk 100 1200 0 0 _)
                      (LegOk.ite (⟨by k_rfl, by k_rfl, by k_rfl⟩ : ExprOk 200 3000 _)
                        (⟨by k_rfl, by k_rfl, by k_rfl⟩ : LegOk 280 4000 0 0 _)
                        (by lok_rfl : LegOk 100 1200 0 0 _)))
                   (LegOk.bind (legOk_evalIdealRootCacheKC F.K_on (by eok_rfl : ExprOk 60 800 _)) <|
                    LegOk.bind (LegOk.query _ (by eok_rfl : ExprOk 40 500 _)) <|
                    LegOk.caseOpt (ExprOk.var _) (by lok_rfl : LegOk 100 1200 0 0 _)
                      (by lok_rfl : LegOk 140 1800 0 0 _))))) <|
             LegOk.caseOpt (by eok_rfl : ExprOk 10 100 _) (by lok_rfl : LegOk 80 1000 0 0 _)
               (LegOk.bind (⟨by k_rfl, by k_rfl, by k_rfl⟩ : LegOk 500 10000 0 1 _)
                 (by lok_rfl : LegOk 20 200 0 0 _)))
            (by lok_rfl : LegOk 30 300 0 0 _)))) <|
    LegOk.letV (by eok_rfl : ExprOk 30 300 _) <|
    LegOk.bind (LegOk.liftPrimComp (legOk_finishAuthM5RecvKC false S F.K_on _ (by eok_rfl : ExprOk 10 100 _)))
      (by lok_rfl : LegOk 20 200 0 0 _)).le

private theorem m5IntBaseArm_nb (S : Setup) {arg : Ty pqSig}
    {step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5}
    (hs : legMapNB 5900
      (letV (Γ := [.prod authM5StateTy arg]) (.fst (.var .zero)) fun mst =>
       letV (.snd (.var (.succ .zero))) fun x => step mst x) = true) :
    compNB 5980 (m5IntBaseArmC S (Γ := [(authCodec S).Q]) step) = true := by
  unfold m5IntBaseArmC
  exact compNB_mono (K := (5900 + 20 + 5) + 50 + 1) (by decide)
    (compNB_bind (compNB_liftM5PrimChal1_tlPrfHmac (K := 5900) (Ke := 20) (by k_rfl) hs) (by k_rfl))

private theorem m5IntBaseArm_pb (S : Setup) {arg : Ty pqSig}
    {step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5}
    (hs : legAuthPhaseB 49000 15 10
      (letV (Γ := [.prod authM5StateTy arg]) (.fst (.var .zero)) fun mst =>
       letV (.snd (.var (.succ .zero))) fun x => step mst x) = true) :
    authPhaseB 49880 15 10 (m5IntBaseArmC S (Γ := [(authCodec S).Q]) step) = true := by
  unfold m5IntBaseArmC
  exact authPhaseB_mono (L := (49000 + 200 + 10) + 500 + 6) (S := 15 + 0) (Q := 10 + 0)
    (by decide) (by decide) (by decide)
    (authPhaseB_bind (L1 := 49000 + 200 + 10) (S1 := 15) (Q1 := 10) (L2 := 500) (S2 := 0) (Q2 := 0)
      (authPhaseB_liftM5PrimChal1_tlPrfHmac (L := 49000) (S := 15) (Q := 10) (Le := 200)
        (by k_rfl) hs) (by k_rfl))

private theorem m5IntBaseArm_ops (S : Setup) {arg : Ty pqSig}
    {step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5}
    (hs : SitesBudgetV.compOpsB legacyLitMFB
      (letV (Γ := [.prod authM5StateTy arg]) (.fst (.var .zero)) fun mst =>
       letV (.snd (.var (.succ .zero))) fun x => step mst x) = true) :
    SitesBudgetV.compOpsB pqAuthMFOpB (m5IntBaseArmC S (Γ := [(authCodec S).Q]) step) = true := by
  unfold m5IntBaseArmC
  exact compOpsB_bind (compOpsB_liftM5PrimChal1_tlPrfHmac_pqAuthMF rfl hs) rfl

theorem intM5H_init_nb (S : Setup) (b : QueryBudget) :
    compNB (1000 + 10 + 10) (prfHmacM5_1KeyKindProgH S b).init = true := by
  simp only [prfHmacM5_1KeyKindProgH, prfHmacM5InitHC, prfHmacM5InitC]
  exact compNB_shadowInitC (compNB_mono (K := 700 + 280 + 1) (by decide)
    (compNB_bind (compNB_mapComp_tlPrfHmac (K := 700) (by k_rfl)) (by k_rfl))) rfl

theorem intM5H_finish_nb (S : Setup) (b : QueryBudget) :
    compNB (1000 + 10) (prfHmacM5_1KeyKindProgH S b).finish = true := by
  simp only [prfHmacM5_1KeyKindProgH, prfHmacM5FinishHC, prfHmacM5FinishC]
  exact compNB_shadowFstC (compNB_mono (K := 970 + 20 + 5) (by decide)
    (compNB_liftM5Comp1_tlPrfHmac (K := 970) (Ke := 20) (by k_rfl) (by k_rfl)))

theorem intM5H_handle_nb (S : Setup) (b : QueryBudget) :
    compNB (8 * 6000 + 4 * 36000 + 35) (prfHmacM5_1KeyKindProgH S b).handle = true := by
  let F := AuthKindFuels.ofBudget S b
  have hs : ∀ opk, compNB 36000 (m5IntSendArmHC S F opk) = true := fun opk => by
    unfold m5IntSendArmHC
    exact compNB_shadowBindC (K1 := 31970) (K2 := 4000)
      (compNB_liftM5Comp1_tlPrfHmac (K := 31935) (Ke := 30) rfl (legOk_m5IntSendHC S F opk).nb)
      (compNB_mono (K := 3800 + 150 + 1) (by decide)
        (compNB_bind (compNB_syncM5ShadowRespC _ rfl rfl) rfl))
  have hr : ∀ opk, compNB 36000 (m5IntRecvArmHC S F opk) = true := fun opk => by
    unfold m5IntRecvArmHC
    exact compNB_shadowBindC (K1 := 31970) (K2 := 4000)
      (compNB_bind (K1 := 31959) (K2 := 10)
        (compNB_liftM5Comp1_tlPrfHmac (K := 31924) (Ke := 30) rfl (legOk_m5IntRecvHC S F opk).nb) rfl)
      (compNB_mono (K := 3800 + 150 + 1) (by decide)
        (compNB_bind (compNB_syncM5ShadowRespC _ rfl rfl) rfl))
  simp only [prfHmacM5_1KeyKindProgH, prfHmacM5HandleHC]
  refine compNB_dispatchAuthQ 6000 36000 rfl ?_ ?_ ?_ ?_ (hs true) (hs false) (hr true) (hr false)
    (compNB_shadowArmC (compNB_mono (K := 2500 + 100 + 1) (by decide)
      (compNB_bind (compNB_roM5ShadowArmC _ false _ rfl rfl) rfl)))
    (compNB_shadowArmC (compNB_mono (K := 2500 + 200 + 1) (by decide)
      (compNB_bind (compNB_roRootM5ShadowArmC _ false _ rfl rfl) (by k_rfl))))
    rfl ?_
  all_goals exact compNB_shadowArmC (m5IntBaseArm_nb S (by k_rfl))

theorem intM5H_init_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (20000 + 200 + 80) 20 20 (prfHmacM5_1KeyKindProgH S b).init = true := by
  simp only [prfHmacM5_1KeyKindProgH, prfHmacM5InitHC, prfHmacM5InitC]
  exact authPhaseB_shadowInitC (authPhaseB_mono (L := 16000 + 3800 + 6) (S := 20 + 0) (Q := 20 + 0)
    (by decide) (by decide) (by decide)
    (authPhaseB_bind (L1 := 16000) (S1 := 20) (Q1 := 20) (L2 := 3800) (S2 := 0) (Q2 := 0)
      (authPhaseB_mapComp_tlPrfHmac (L := 16000) (S := 20) (Q := 20) (by k_rfl)) (by k_rfl))) rfl

theorem intM5H_finish_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (20000 + 25) 10 10 (prfHmacM5_1KeyKindProgH S b).finish = true := by
  simp only [prfHmacM5_1KeyKindProgH, prfHmacM5FinishHC, prfHmacM5FinishC]
  exact authPhaseB_shadowFstC (authPhaseB_mono (L := 19600 + 200 + 10) (S := 10) (Q := 10)
    (by decide) (by decide) (by decide)
    (authPhaseB_liftM5Comp1_tlPrfHmac (L := 19600) (S := 10) (Q := 10) (Le := 200) (by k_rfl) (by k_rfl)))

theorem intM5H_handle_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (8 * 50000 + 2 * 490000 + 2 * 490000 + 550)
      (8 * 15 + 2 * 55 + 2 * 55) (8 * 10 + 2 * 115 + 2 * 115)
      (prfHmacM5_1KeyKindProgH S b).handle = true := by
  let F := AuthKindFuels.ofBudget S b
  have hs : ∀ opk, authPhaseB 490000 55 115 (m5IntSendArmHC S F opk) = true := fun opk => by
    unfold m5IntSendArmHC
    exact authPhaseB_shadowBindC (L1 := 450310) (S1 := 45) (Q1 := 100) (L2 := 39530) (S2 := 10) (Q2 := 15)
      (authPhaseB_liftM5Comp1_tlPrfHmac (L := 450000) (S := 45) (Q := 100) (Le := 300) rfl
        (legOk_m5IntSendHC S F opk).pb)
      (authPhaseB_mono (L := 37000 + 500 + 6) (S := 0 + 0) (Q := 0 + 0) (by decide) (by decide) (by decide)
        (authPhaseB_bind (L1 := 37000) (S1 := 0) (Q1 := 0) (L2 := 500) (S2 := 0) (Q2 := 0)
          (authPhaseB_syncM5ShadowRespC _ rfl rfl) rfl))
  have hr : ∀ opk, authPhaseB 490000 55 115 (m5IntRecvArmHC S F opk) = true := fun opk => by
    unfold m5IntRecvArmHC
    exact authPhaseB_shadowBindC (L1 := 451310) (S1 := 46) (Q1 := 101) (L2 := 38530) (S2 := 9) (Q2 := 14)
      (authPhaseB_bind (L1 := 450310) (S1 := 45) (Q1 := 100) (L2 := 994) (S2 := 1) (Q2 := 1)
        (authPhaseB_liftM5Comp1_tlPrfHmac (L := 450000) (S := 45) (Q := 100) (Le := 300) rfl
          (legOk_m5IntRecvHC S F opk).pb) rfl)
      (authPhaseB_mono (L := 37000 + 500 + 6) (S := 0 + 0) (Q := 0 + 0) (by decide) (by decide) (by decide)
        (authPhaseB_bind (L1 := 37000) (S1 := 0) (Q1 := 0) (L2 := 500) (S2 := 0) (Q2 := 0)
          (authPhaseB_syncM5ShadowRespC _ rfl rfl) rfl))
  simp only [prfHmacM5_1KeyKindProgH, prfHmacM5HandleHC]
  refine authPhaseB_dispatchAuthQ 50000 15 10 490000 55 115 490000 55 115 rfl ?_ ?_ ?_ ?_
    (hs true) (hs false) (hr true) (hr false)
    (authPhaseB_shadowArmC (authPhaseB_mono (L := 26000 + 500 + 6) (S := 3 + 0) (Q := 0 + 0)
      (by decide) (by decide) (by decide)
      (authPhaseB_bind (L1 := 26000) (S1 := 3) (Q1 := 0) (L2 := 500) (S2 := 0) (Q2 := 0)
        (authPhaseB_roM5ShadowArmC _ false _ rfl rfl) rfl)))
    (authPhaseB_shadowArmC (authPhaseB_mono (L := 26000 + 2500 + 6) (S := 3 + 0) (Q := 0 + 0)
      (by decide) (by decide) (by decide)
      (authPhaseB_bind (L1 := 26000) (S1 := 3) (Q1 := 0) (L2 := 2500) (S2 := 0) (Q2 := 0)
        (authPhaseB_roRootM5ShadowArmC _ false _ rfl rfl) (by k_rfl))))
    rfl ?_
  all_goals exact authPhaseB_shadowArmC (m5IntBaseArm_pb S (by k_rfl))

theorem intM5H_pqAuthMFOpB (S : Setup) (b : QueryBudget) :
    redOpsB pqAuthMFOpB (prfHmacM5_1KeyKindProgH S b) = true := by
  let F := AuthKindFuels.ofBudget S b
  have hs : ∀ opk, SitesBudgetV.compOpsB pqAuthMFOpB (m5IntSendArmHC S F opk) = true := fun opk => by
    unfold m5IntSendArmHC
    exact compOpsB_shadowBindC (compOpsB_liftM5Comp1_tlPrfHmac_pqAuthMF rfl (legOk_m5IntSendHC S F opk).ops)
      (compOpsB_bind (compOpsB_syncM5ShadowRespC_pqAuthMF _ rfl rfl) rfl)
  have hr : ∀ opk, SitesBudgetV.compOpsB pqAuthMFOpB (m5IntRecvArmHC S F opk) = true := fun opk => by
    unfold m5IntRecvArmHC
    exact compOpsB_shadowBindC
      (compOpsB_bind (compOpsB_liftM5Comp1_tlPrfHmac_pqAuthMF rfl (legOk_m5IntRecvHC S F opk).ops) rfl)
      (compOpsB_bind (compOpsB_syncM5ShadowRespC_pqAuthMF _ rfl rfl) rfl)
  refine redOpsB_of_sites
    (by simp only [prfHmacM5_1KeyKindProgH, prfHmacM5InitHC, prfHmacM5InitC]
        exact compOpsB_shadowInitC (compOpsB_bind (compOpsB_mapComp_tlPrfHmac_pqAuthMF (by k_rfl)) (by k_rfl)) rfl) ?_
    (by simp only [prfHmacM5_1KeyKindProgH, prfHmacM5FinishHC, prfHmacM5FinishC]
        exact compOpsB_shadowFstC (compOpsB_liftM5Comp1_tlPrfHmac_pqAuthMF rfl (by k_rfl)))
  simp only [prfHmacM5_1KeyKindProgH, prfHmacM5HandleHC]
  refine compOpsB_dispatchAuthQ rfl ?_ ?_ ?_ ?_ (hs true) (hs false) (hr true) (hr false)
    (compOpsB_shadowArmC (compOpsB_bind (compOpsB_roM5ShadowArmC_pqAuthMF _ false _ rfl rfl) rfl))
    (compOpsB_shadowArmC (compOpsB_bind (compOpsB_roRootM5ShadowArmC_pqAuthMF _ false _ rfl rfl) (by k_rfl)))
    rfl ?_
  all_goals exact compOpsB_shadowArmC (m5IntBaseArm_ops S (by k_rfl))

theorem tightPrfHmacExactB_inRange {g : pqPrfHmacIface.Tag} (h : TightPrfHmacExactTag g) :
    PrfHmacTagInRange tightWidths g := by
  rcases g with t | m
  · exact auPTagHmExactB_inRange h
  · simp only [TightPrfHmacExactTag, tightPrfHmacExactB, decide_eq_true_eq] at h; exact le_of_eq h

@[expose] def legHmacExactB : _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface.Tag → Bool
  | .inl t => legPrimExactB t
  | .inr m => decide (m.val = tightWidths.hmac.val)

private theorem compQueriesB_tlPrfHmac_exact {Γ t}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface Γ t)
    (h : compQueriesB legHmacExactB c = true) : compQueriesB tightPrfHmacExactB (mapComp tlPrfHmac c) = true :=
  compQueriesB_mapComp tlPrfHmac tightPrfHmacExactB legHmacExactB
    (fun g {_} _ hg => by
      rcases g with t | m
      · cases t <;> simp only [tlPrfHmac, mapAuthPrimQuery, compQueriesB, tightPrfHmacExactB,
          auPTagHmExactB, legHmacExactB, legPrimExactB] at hg ⊢ <;> exact hg
      · simp only [tlPrfHmac, compQueriesB, tightPrfHmacExactB, legHmacExactB] at hg ⊢; exact hg) c h

private theorem compQueriesB_liftM5PrfHmac1 {a r : Ty pqSig}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface [a] r)
    {Γ} (e : Expr pqAtomicOps Γ (embedTy a)) (hc : compQueriesB legHmacExactB c = true) :
    compQueriesB tightPrfHmacExactB (liftM5Comp1 tlPrfHmac c e) = true :=
  compQueriesB_liftM5Comp1 tlPrfHmac tightPrfHmacExactB (compQueriesB_tlPrfHmac_exact c hc)

private theorem compQueriesB_liftPrimComp_hm {Γ t} (c : Comp pqxdhOps pqPrimIface Γ t)
    (hc : compQueriesB legPrimExactB c = true) :
    compQueriesB legHmacExactB (liftPrimComp (C := hmacPrfOracle) c) = true := by
  induction c with
  | ret _ | sample _ _ => rfl
  | query _ _ => exact hc
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp only [compQueriesB, Bool.and_eq_true] at hc
      simp only [liftPrimComp, compQueriesB, ih1 hc.1, ih2 hc.2, Bool.and_self]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih hc

private theorem m5IntBaseArm_exact (S : Setup) {arg : Ty pqSig}
    {step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5}
    (hs : compQueriesB legPrimExactB
      (letV (Γ := [.prod authM5StateTy arg]) (.fst (.var .zero)) fun mst =>
       letV (.snd (.var (.succ .zero))) fun x => step mst x) = true) :
    compQueriesB tightPrfHmacExactB (m5IntBaseArmC S (Γ := [(authCodec S).Q]) step) = true := by
  unfold m5IntBaseArmC liftM5PrimChal1
  exact compQueriesB_bind (compQueriesB_liftM5PrfHmac1 _ _ (compQueriesB_liftPrimComp_hm _ hs)) rfl

private theorem m5IntSendArm_exact (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    compQueriesB tightPrfHmacExactB (m5IntSendArmHC S F opk) = true := by
  unfold m5IntSendArmHC
  exact compQueriesB_shadowBindC (compQueriesB_liftM5PrfHmac1 _ _ (by cases opk <;> k_rfl))
    (compQueriesB_bind (compQueriesB_syncM5ShadowRespC _ _ _) rfl)

private theorem m5IntRecvArm_exact (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    compQueriesB tightPrfHmacExactB (m5IntRecvArmHC S F opk) = true := by
  unfold m5IntRecvArmHC
  exact compQueriesB_shadowBindC (compQueriesB_bind (compQueriesB_liftM5PrfHmac1 _ _ (by cases opk <;> k_rfl)) rfl)
    (compQueriesB_bind (compQueriesB_syncM5ShadowRespC _ _ _) rfl)

theorem intM5H_exact (S : Setup) (b : QueryBudget) :
    RedQueriesIn TightPrfHmacExactTag (prfHmacM5_1KeyKindProgH S b) := by
  let F := AuthKindFuels.ofBudget S b
  refine ⟨queriesIn_of_compQueriesB (by
      simp only [prfHmacM5_1KeyKindProgH, prfHmacM5InitHC]
      exact compQueriesB_shadowInitC (by unfold prfHmacM5InitC; exact compQueriesB_bind (compQueriesB_tlPrfHmac_exact _ (by k_rfl)) rfl)),
    queriesIn_of_compQueriesB ?_,
    queriesIn_of_compQueriesB (by
      simp only [prfHmacM5_1KeyKindProgH, prfHmacM5FinishHC]
      exact compQueriesB_shadowFstC (by unfold prfHmacM5FinishC; exact compQueriesB_liftM5PrfHmac1 _ _ (by k_rfl)))⟩
  simp only [prfHmacM5_1KeyKindProgH, prfHmacM5HandleHC]
  refine compQueriesB_dispatchAuthQ ?_ ?_ ?_ ?_
    (m5IntSendArm_exact S F true) (m5IntSendArm_exact S F false)
    (m5IntRecvArm_exact S F true) (m5IntRecvArm_exact S F false)
    (compQueriesB_shadowArmC (compQueriesB_bind (compQueriesB_roM5ShadowArmC aiPrfHmac (p := tightPrfHmacExactB) false F.K_cap _ _) rfl))
    (compQueriesB_shadowArmC (compQueriesB_bind (compQueriesB_roRootM5ShadowArmC aiPrfHmac (p := tightPrfHmacExactB) false F.K_cap _ _) rfl))
    rfl ?_
  all_goals exact compQueriesB_shadowArmC (m5IntBaseArm_exact S (by k_rfl))

theorem intM5H_inRange (S : Setup) (b : QueryBudget) :
    RedQueriesIn (PrfHmacTagInRange tightWidths) (prfHmacM5_1KeyKindProgH S b) :=
  redQueriesIn_mono (fun _ => tightPrfHmacExactB_inRange) (intM5H_exact S b)

end Computational.Proofs.WordRAM.Compile.PqMFAuthM5IntStats
