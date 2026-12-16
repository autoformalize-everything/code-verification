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
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt (m5IntBaseArmC
  prfHmacM5FinishC prfHmacM5InitC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntH (m5IntRecvArmHC
  m5IntSendArmHC prfHmacM5FinishHC prfHmacM5HandleHC prfHmacM5InitHC prfHmacM5_1KeyKindProgH)
open Form1.PqOpsShadowAuth (compOpsB_dispatchAuthQ compOpsB_shadowArmC compOpsB_shadowBindC
  compOpsB_shadowFstC compOpsB_shadowInitC)
open Form1.Pqxdh.CanonComp (PrfHmacTagInRange tightWidths)
open Form1.Pqxdh.PqCanonFuels (TightPrfHmacExactTag auPTagHmExactB tightPrfHmacExactB)
open Form1.Pqxdh.PqCanonMFOps (redOpsB_of_sites)
open PqAuthMFTable (pqAuthMFOpB)
open PqMFAuthM5Base (authPhaseB_liftM5Comp1 compNB_liftM5Comp1 compOpsB_liftM5Comp1 compQueriesB
  compQueriesB_bind compQueriesB_dispatchAuthQ compQueriesB_liftM5Comp1 compQueriesB_mapComp
  compQueriesB_roM5ShadowArmC compQueriesB_roRootM5ShadowArmC compQueriesB_shadowArmC
  compQueriesB_shadowBindC compQueriesB_shadowFstC compQueriesB_shadowInitC
  compQueriesB_syncM5ShadowRespC queriesIn_of_compQueriesB redQueriesIn_mono)
open PqMFAuthM5CpaStats (auPTagHmExactB_inRange legPrimExactB)
open PqMFNodesAuth1 (compNB_dispatchAuthQ compNB_shadowArmC compNB_shadowBindC compNB_shadowFstC
  compNB_shadowInitC)
open PqMFNodesKeyInd (compNB compNB_bind)
open PqMFTightAuth (authPhaseB authPhaseB_bind authPhaseB_dispatchAuthQ authPhaseB_shadowArmC
  authPhaseB_shadowBindC authPhaseB_shadowFstC authPhaseB_shadowInitC)
open _root_.ReductionDsl (Comp Expr Ty Var pqAtomicOps)
open _root_.ReductionDsl.GameCodec (Q)
open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.SignalPqxdh.Costed (authCodec pqPrfHmacIface)
open _root_.SignalPqxdh.LegacyCosted (hmacPrfOracle pqPrimIface pqSig pqxdhOps)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (Ext letV liftPrimComp)

local macro "k_rfl" : tactic => `(tactic| as_aux_lemma => kernel_rfl)
local macro "nb_m5_l" k:term : tactic =>
  `(tactic| exact compNB_liftM5Comp1 _ (K := $k) (Ke := 30) (by k_rfl) (by k_rfl))
local macro "pb_m5_l" : tactic =>
  `(tactic| exact authPhaseB_liftM5Comp1 _ (L := 450000) (S := 45) (Q := 100) (Le := 300) (by k_rfl) (by k_rfl))

theorem intM5H_init_nb (S : Setup) (b : QueryBudget) :
    compNB (1000 + 10 + 10) (prfHmacM5_1KeyKindProgH S b).init = true := by
  simp only [prfHmacM5_1KeyKindProgH, prfHmacM5InitHC]; exact compNB_shadowInitC (by k_rfl) rfl

theorem intM5H_finish_nb (S : Setup) (b : QueryBudget) :
    compNB (1000 + 10) (prfHmacM5_1KeyKindProgH S b).finish = true := by
  simp only [prfHmacM5_1KeyKindProgH, prfHmacM5FinishHC]; exact compNB_shadowFstC (by k_rfl)

theorem intM5H_handle_nb (S : Setup) (b : QueryBudget) :
    compNB (8 * 6000 + 4 * 36000 + 35) (prfHmacM5_1KeyKindProgH S b).handle = true := by
  have hs : ∀ opk, compNB 36000 (m5IntSendArmHC S (AuthKindFuels.ofBudget S b) opk) = true := fun opk => by
    unfold m5IntSendArmHC; cases opk <;> exact compNB_shadowBindC (K1 := 31970) (K2 := 4000) (by nb_m5_l 31935) (by k_rfl)
  have hr : ∀ opk, compNB 36000 (m5IntRecvArmHC S (AuthKindFuels.ofBudget S b) opk) = true := fun opk => by
    unfold m5IntRecvArmHC; cases opk <;>
      exact compNB_shadowBindC (K1 := 31970) (K2 := 4000) (compNB_bind (K1 := 31959) (K2 := 10) (by nb_m5_l 31924) (by k_rfl)) (by k_rfl)
  simp only [prfHmacM5_1KeyKindProgH, prfHmacM5HandleHC]
  refine compNB_dispatchAuthQ 6000 36000 rfl ?_ ?_ ?_ ?_ (hs true) (hs false) (hr true) (hr false) ?_ ?_ (by k_rfl) ?_
  all_goals exact compNB_shadowArmC (K := 5980) (by k_rfl)

theorem intM5H_init_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (20000 + 200 + 80) 20 20 (prfHmacM5_1KeyKindProgH S b).init = true := by
  simp only [prfHmacM5_1KeyKindProgH, prfHmacM5InitHC]; exact authPhaseB_shadowInitC (by k_rfl) rfl

theorem intM5H_finish_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (20000 + 25) 10 10 (prfHmacM5_1KeyKindProgH S b).finish = true := by
  simp only [prfHmacM5_1KeyKindProgH, prfHmacM5FinishHC]; exact authPhaseB_shadowFstC (by k_rfl)

theorem intM5H_handle_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (8 * 50000 + 2 * 490000 + 2 * 490000 + 550)
      (8 * 15 + 2 * 55 + 2 * 55) (8 * 10 + 2 * 115 + 2 * 115)
      (prfHmacM5_1KeyKindProgH S b).handle = true := by
  have hs : ∀ opk, authPhaseB 490000 55 115 (m5IntSendArmHC S (AuthKindFuels.ofBudget S b) opk) = true := fun opk => by
    unfold m5IntSendArmHC; cases opk <;>
      exact authPhaseB_shadowBindC (L1 := 450310) (S1 := 45) (Q1 := 100) (L2 := 39530) (S2 := 10) (Q2 := 15) (by pb_m5_l) (by k_rfl)
  have hr : ∀ opk, authPhaseB 490000 55 115 (m5IntRecvArmHC S (AuthKindFuels.ofBudget S b) opk) = true := fun opk => by
    unfold m5IntRecvArmHC; cases opk <;>
      exact authPhaseB_shadowBindC (L1 := 451310) (S1 := 46) (Q1 := 101) (L2 := 38530) (S2 := 9) (Q2 := 14)
        (authPhaseB_bind (L1 := 450310) (S1 := 45) (Q1 := 100) (L2 := 994) (S2 := 1) (Q2 := 1) (by pb_m5_l) (by k_rfl)) (by k_rfl)
  simp only [prfHmacM5_1KeyKindProgH, prfHmacM5HandleHC]
  refine authPhaseB_dispatchAuthQ 50000 15 10 490000 55 115 490000 55 115 rfl ?_ ?_ ?_ ?_
    (hs true) (hs false) (hr true) (hr false) ?_ ?_ (by k_rfl) ?_
  all_goals exact authPhaseB_shadowArmC (L := 49880) (S := 15) (Q := 10) (by k_rfl)

theorem intM5H_pqAuthMFOpB (S : Setup) (b : QueryBudget) :
    redOpsB pqAuthMFOpB (prfHmacM5_1KeyKindProgH S b) = true := by
  have hs : ∀ opk, SitesBudgetV.compOpsB pqAuthMFOpB (m5IntSendArmHC S (AuthKindFuels.ofBudget S b) opk) = true := fun opk => by
    unfold m5IntSendArmHC; cases opk <;> exact compOpsB_shadowBindC (compOpsB_liftM5Comp1 _ _ rfl (by k_rfl)) (by k_rfl)
  have hr : ∀ opk, SitesBudgetV.compOpsB pqAuthMFOpB (m5IntRecvArmHC S (AuthKindFuels.ofBudget S b) opk) = true := fun opk => by
    unfold m5IntRecvArmHC; cases opk <;> exact compOpsB_shadowBindC (compOpsB_bind (compOpsB_liftM5Comp1 _ _ rfl (by k_rfl)) rfl) (by k_rfl)
  refine redOpsB_of_sites
    (by simp only [prfHmacM5_1KeyKindProgH, prfHmacM5InitHC]; exact compOpsB_shadowInitC (by k_rfl) rfl) ?_
    (by simp only [prfHmacM5_1KeyKindProgH, prfHmacM5FinishHC]; exact compOpsB_shadowFstC (by k_rfl))
  simp only [prfHmacM5_1KeyKindProgH, prfHmacM5HandleHC]
  refine compOpsB_dispatchAuthQ rfl ?_ ?_ ?_ ?_ (hs true) (hs false) (hr true) (hr false) ?_ ?_ (by k_rfl) ?_
  all_goals exact compOpsB_shadowArmC (by k_rfl)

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
