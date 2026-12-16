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
  cpaM5KindFinishC cpaM5RoArmC cpaM5RoRootArmC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaH (aeadCpaM5_1KeyKindProgH
  cpaM5KindChDoneHC cpaM5KindFinishHC cpaM5KindHandlePostHC cpaM5KindHandlePreHC cpaM5KindInitHC
  cpaM5KindResumeHC cpaM5RecvArmHC cpaM5SendPostArmHC cpaM5SendPreArmHC cpaM5WrapInlH)
open Form1.PqOpsShadowAuth (compOpsB_dispatchAuthQ compOpsB_shadowArmC compOpsB_shadowBindC
  compOpsB_shadowFstC compOpsB_shadowInitC)
open Form1.Pqxdh.CanonComp (AuthPTagInRange tightWidths)
open Form1.Pqxdh.PqCanonFuels (auPTagHmExactB)
open Form1.Pqxdh.PqCanonMFOps (redOps2B_of_sites)
open PqAuthMFTable (pqAuthMFOpB)
open PqMFAuthM5Base (authPhaseB_liftM5Comp1 compNB_liftM5Comp1 compOpsB_liftM5Comp1 compQueriesB
  compQueriesB_bind compQueriesB_caseSum
  compQueriesB_dispatchAuthQ compQueriesB_liftM5Comp1 compQueriesB_mapComp
  compQueriesB_roM5ShadowArmC compQueriesB_roRootM5ShadowArmC compQueriesB_shadowArmC
  compQueriesB_shadowBindC compQueriesB_shadowFstC compQueriesB_shadowInitC
  compQueriesB_syncM5ShadowRespC queriesIn_of_compQueriesB redQueriesIn2_mono)
open PqMFNodesAuth1 (compNB_dispatchAuthQ compNB_shadowArmC compNB_shadowBindC compNB_shadowFstC
  compNB_shadowInitC)
open PqMFNodesKeyInd (compNB compNB_bind)
open PqMFSampR (redOps2B)
open PqMFTightAuth (authPhaseB authPhaseB_bind authPhaseB_dispatchAuthQ authPhaseB_shadowArmC
  authPhaseB_shadowBindC authPhaseB_shadowFstC authPhaseB_shadowInitC)
open _root_.ReductionDsl (Comp Expr Ty Var pqAtomicOps)
open _root_.ReductionDsl.GameCodec (Q)
open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.SignalPqxdh.Costed (AuthPTag authCodec)
open _root_.SignalPqxdh.LegacyCosted (pqPrimIface pqSig pqxdhOps)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (Ext letV)

local macro "k_rfl" : tactic => `(tactic| as_aux_lemma => kernel_rfl)
local macro "nb_m5_l" k:term : tactic =>
  `(tactic| exact compNB_liftM5Comp1 _ (K := $k) (Ke := 30) (by k_rfl) (by k_rfl))
local macro "pb_m5_l" : tactic =>
  `(tactic| exact authPhaseB_liftM5Comp1 _ (L := 420000) (S := 48) (Q := 105) (Le := 300) (by k_rfl) (by k_rfl))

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

theorem cpaM5H_init_nb (S : Setup) (b : QueryBudget) :
    compNB (1000 + 10 + 10) (aeadCpaM5_1KeyKindProgH S b).init = true := by
  simp only [aeadCpaM5_1KeyKindProgH, cpaM5KindInitHC]; exact compNB_shadowInitC (by k_rfl) rfl

theorem cpaM5H_chDone_nb (S : Setup) (b : QueryBudget) :
    compNB (500 + 10) (aeadCpaM5_1KeyKindProgH S b).chDone = true := by
  simp only [aeadCpaM5_1KeyKindProgH, cpaM5KindChDoneHC]; exact compNB_shadowFstC (by k_rfl)

theorem cpaM5H_resume_nb (S : Setup) (b : QueryBudget) :
    compNB 5000 (aeadCpaM5_1KeyKindProgH S b).resume = true := by k_rfl

theorem cpaM5H_finish_nb (S : Setup) (b : QueryBudget) :
    compNB (1000 + 10) (aeadCpaM5_1KeyKindProgH S b).finish = true := by
  simp only [aeadCpaM5_1KeyKindProgH, cpaM5KindFinishHC]; exact compNB_shadowFstC (by k_rfl)

theorem cpaM5H_handlePre_nb (S : Setup) (b : QueryBudget) :
    compNB (8 * 6000 + 4 * 36000 + 35) (aeadCpaM5_1KeyKindProgH S b).handlePre = true := by
  have hS : ∀ opk, compNB 36000 (cpaM5SendPreArmHC S (AuthKindFuels.ofBudget S b) opk (Γ := [(authCodec S).Q])) = true :=
    fun opk => by cases opk <;> (unfold cpaM5SendPreArmHC; exact compNB_bind (K1 := 30999) (K2 := 5000) (by nb_m5_l 30964) (by k_rfl))
  have hR : ∀ opk, compNB 36000 (cpaM5WrapInlH (cpaM5RecvArmHC S (AuthKindFuels.ofBudget S b) opk (Γ := [(authCodec S).Q]))) = true :=
    fun opk => by
      cases opk <;> (
        unfold cpaM5WrapInlH cpaM5RecvArmHC
        exact compNB_bind (K1 := 35989) (K2 := 10)
          (compNB_shadowBindC (K1 := 31959) (K2 := 4000)
            (compNB_bind (K1 := 31948) (K2 := 10) (by nb_m5_l 31913) (by k_rfl)) (by k_rfl)) (by k_rfl))
  simp only [aeadCpaM5_1KeyKindProgH, cpaM5KindHandlePreHC]
  refine compNB_dispatchAuthQ 6000 36000 rfl ?_ ?_ ?_ ?_ (hS true) (hS false) (hR true) (hR false) ?_ ?_ (by k_rfl) ?_
  all_goals exact compNB_bind (K1 := 5989) (K2 := 10) (compNB_shadowArmC (K := 5969) (by k_rfl)) (by k_rfl)

theorem cpaM5H_handlePost_nb (S : Setup) (b : QueryBudget) :
    compNB (8 * 6000 + 4 * 36000 + 35) (aeadCpaM5_1KeyKindProgH S b).handlePost = true := by
  have hS : ∀ opk, compNB 36000 (cpaM5SendPostArmHC S (AuthKindFuels.ofBudget S b) opk (Γ := [(authCodec S).Q])) = true :=
    fun opk => by cases opk <;> (unfold cpaM5SendPostArmHC; exact compNB_shadowBindC (K1 := 31970) (K2 := 4000) (by nb_m5_l 31935) (by k_rfl))
  have hR : ∀ opk, compNB 36000 (cpaM5RecvArmHC S (AuthKindFuels.ofBudget S b) opk (Γ := [(authCodec S).Q])) = true :=
    fun opk => by
      cases opk <;> (
        unfold cpaM5RecvArmHC
        exact compNB_shadowBindC (K1 := 31970) (K2 := 4000)
          (compNB_bind (K1 := 31959) (K2 := 10) (by nb_m5_l 31924) (by k_rfl)) (by k_rfl))
  simp only [aeadCpaM5_1KeyKindProgH, cpaM5KindHandlePostHC]
  refine compNB_dispatchAuthQ 6000 36000 rfl ?_ ?_ ?_ ?_ (hS true) (hS false) (hR true) (hR false) ?_ ?_ (by k_rfl) ?_
  all_goals exact compNB_shadowArmC (K := 5980) (by k_rfl)

theorem cpaM5H_init_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (20000 + 200 + 80) 20 20 (aeadCpaM5_1KeyKindProgH S b).init = true := by
  simp only [aeadCpaM5_1KeyKindProgH, cpaM5KindInitHC]; exact authPhaseB_shadowInitC (by k_rfl) rfl

theorem cpaM5H_chDone_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (10000 + 25) 5 5 (aeadCpaM5_1KeyKindProgH S b).chDone = true := by
  simp only [aeadCpaM5_1KeyKindProgH, cpaM5KindChDoneHC]; exact authPhaseB_shadowFstC (by k_rfl)

theorem cpaM5H_resume_pb (S : Setup) (b : QueryBudget) :
    authPhaseB 60000 30 30 (aeadCpaM5_1KeyKindProgH S b).resume = true := by k_rfl

theorem cpaM5H_finish_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (20000 + 25) 5 5 (aeadCpaM5_1KeyKindProgH S b).finish = true := by
  simp only [aeadCpaM5_1KeyKindProgH, cpaM5KindFinishHC]; exact authPhaseB_shadowFstC (by k_rfl)

theorem cpaM5H_handlePre_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (8 * 50000 + 2 * 480000 + 2 * 480000 + 550) (8 * 15 + 2 * 60 + 2 * 60)
      (8 * 10 + 2 * 120 + 2 * 120) (aeadCpaM5_1KeyKindProgH S b).handlePre = true := by
  have hS : ∀ opk, authPhaseB 480000 60 120 (cpaM5SendPreArmHC S (AuthKindFuels.ofBudget S b) opk (Γ := [(authCodec S).Q])) = true :=
    fun opk => by cases opk <;> (unfold cpaM5SendPreArmHC; exact authPhaseB_bind (L1 := 420310) (S1 := 48) (Q1 := 105) (L2 := 59684) (S2 := 12) (Q2 := 15) (by pb_m5_l) (by k_rfl))
  have hR : ∀ opk, authPhaseB 480000 60 120 (cpaM5WrapInlH (cpaM5RecvArmHC S (AuthKindFuels.ofBudget S b) opk (Γ := [(authCodec S).Q]))) = true :=
    fun opk => by
      cases opk <;> (
        unfold cpaM5WrapInlH cpaM5RecvArmHC
        exact authPhaseB_bind (L1 := 478994) (S1 := 59) (Q1 := 119) (L2 := 1000) (S2 := 1) (Q2 := 1)
          (authPhaseB_shadowBindC (L1 := 421310) (S1 := 49) (Q1 := 106) (L2 := 57524) (S2 := 10) (Q2 := 13)
            (authPhaseB_bind (L1 := 420310) (S1 := 48) (Q1 := 105) (L2 := 994) (S2 := 1) (Q2 := 1)
              (by pb_m5_l) (by k_rfl)) (by k_rfl)) (by k_rfl))
  simp only [aeadCpaM5_1KeyKindProgH, cpaM5KindHandlePreHC]
  refine authPhaseB_dispatchAuthQ 50000 15 10 480000 60 120 480000 60 120 rfl ?_ ?_ ?_ ?_ (hS true) (hS false) (hR true) (hR false) ?_ ?_ (by k_rfl) ?_
  all_goals (
    unfold cpaM5WrapInlH
    exact authPhaseB_bind (L1 := 48994) (S1 := 14) (Q1 := 9) (L2 := 1000) (S2 := 1) (Q2 := 1)
      (authPhaseB_shadowArmC (L := 48874) (S := 14) (Q := 9) (by k_rfl)) (by k_rfl))

theorem cpaM5H_handlePost_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (8 * 50000 + 2 * 480000 + 2 * 480000 + 550) (8 * 15 + 2 * 60 + 2 * 60)
      (8 * 10 + 2 * 120 + 2 * 120) (aeadCpaM5_1KeyKindProgH S b).handlePost = true := by
  have hS : ∀ opk, authPhaseB 480000 60 120 (cpaM5SendPostArmHC S (AuthKindFuels.ofBudget S b) opk (Γ := [(authCodec S).Q])) = true :=
    fun opk => by cases opk <;> (unfold cpaM5SendPostArmHC; exact authPhaseB_shadowBindC (L1 := 420310) (S1 := 48) (Q1 := 105) (L2 := 59530) (S2 := 12) (Q2 := 15) (by pb_m5_l) (by k_rfl))
  have hR : ∀ opk, authPhaseB 480000 60 120 (cpaM5RecvArmHC S (AuthKindFuels.ofBudget S b) opk (Γ := [(authCodec S).Q])) = true :=
    fun opk => by
      cases opk <;> (
        unfold cpaM5RecvArmHC
        exact authPhaseB_shadowBindC (L1 := 421310) (S1 := 49) (Q1 := 106) (L2 := 58530) (S2 := 11) (Q2 := 14)
          (authPhaseB_bind (L1 := 420310) (S1 := 48) (Q1 := 105) (L2 := 994) (S2 := 1) (Q2 := 1)
            (by pb_m5_l) (by k_rfl)) (by k_rfl))
  simp only [aeadCpaM5_1KeyKindProgH, cpaM5KindHandlePostHC]
  refine authPhaseB_dispatchAuthQ 50000 15 10 480000 60 120 480000 60 120 rfl ?_ ?_ ?_ ?_ (hS true) (hS false) (hR true) (hR false) ?_ ?_ (by k_rfl) ?_
  all_goals exact authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) (by k_rfl)

theorem cpaM5H_pqAuthMFOpB (S : Setup) (b : QueryBudget) :
    redOps2B pqAuthMFOpB (aeadCpaM5_1KeyKindProgH S b) = true := by
  have hR : ∀ opk, SitesBudgetV.compOpsB pqAuthMFOpB (cpaM5RecvArmHC S (AuthKindFuels.ofBudget S b) opk (Γ := [(authCodec S).Q])) = true :=
    fun opk => by cases opk <;> (unfold cpaM5RecvArmHC; exact compOpsB_shadowBindC (compOpsB_bind (compOpsB_liftM5Comp1 _ _ rfl (by k_rfl)) rfl) (by k_rfl))
  refine redOps2B_of_sites
    (by simp only [aeadCpaM5_1KeyKindProgH, cpaM5KindInitHC]; exact compOpsB_shadowInitC (by k_rfl) rfl) ?_
    (by simp only [aeadCpaM5_1KeyKindProgH, cpaM5KindChDoneHC]; exact compOpsB_shadowFstC (by k_rfl))
    (by simp only [aeadCpaM5_1KeyKindProgH, cpaM5KindResumeHC]; exact compOpsB_bind (compOpsB_liftM5Comp1 _ _ rfl (by k_rfl)) rfl) ?_
    (by simp only [aeadCpaM5_1KeyKindProgH, cpaM5KindFinishHC]; exact compOpsB_shadowFstC (by k_rfl))
  · have hS : ∀ opk, SitesBudgetV.compOpsB pqAuthMFOpB (cpaM5SendPreArmHC S (AuthKindFuels.ofBudget S b) opk (Γ := [(authCodec S).Q])) = true :=
      fun opk => by cases opk <;> (unfold cpaM5SendPreArmHC; exact compOpsB_bind (compOpsB_liftM5Comp1 _ _ rfl (by k_rfl)) (compOpsB_caseSum rfl (by k_rfl) rfl))
    simp only [aeadCpaM5_1KeyKindProgH, cpaM5KindHandlePreHC]
    refine compOpsB_dispatchAuthQ rfl ?_ ?_ ?_ ?_ (hS true) (hS false) (compOpsB_bind (hR true) rfl) (compOpsB_bind (hR false) rfl) ?_ ?_ (by k_rfl) ?_
    all_goals exact compOpsB_bind (compOpsB_shadowArmC (by k_rfl)) rfl
  · have hS : ∀ opk, SitesBudgetV.compOpsB pqAuthMFOpB (cpaM5SendPostArmHC S (AuthKindFuels.ofBudget S b) opk (Γ := [(authCodec S).Q])) = true :=
      fun opk => by cases opk <;> (unfold cpaM5SendPostArmHC; exact compOpsB_shadowBindC (compOpsB_liftM5Comp1 _ _ rfl (by k_rfl)) (by k_rfl))
    simp only [aeadCpaM5_1KeyKindProgH, cpaM5KindHandlePostHC]
    refine compOpsB_dispatchAuthQ rfl ?_ ?_ ?_ ?_ (hS true) (hS false) (hR true) (hR false) ?_ ?_ (by k_rfl) ?_
    all_goals exact compOpsB_shadowArmC (by k_rfl)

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
