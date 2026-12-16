/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Computational.Proofs.ReductionDsl.AtomicTablesHonest
import Computational.Proofs.ReductionDsl.KindedCost
import Computational.Proofs.ReductionDsl.KindedDispatch
import Computational.Proofs.ReductionDsl.Soundness
import Computational.Proofs.SignalPqxdh.AtomicLift
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindShcrFixPre
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindShcrFixPost
import Computational.Proofs.SignalPqxdh.LegFixOkBase
import Computational.Proofs.SignalPqxdh.PqFixLift
import Computational.Proofs.WordRAM.Compile.LenAIRfl
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindProgs -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArms
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostShcr
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostShcrPost
public import Computational.Proofs.LegacySpec.Pqxdh.Security.Auth.Headline  -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.PqxdhIoFacts

/-!
# Cost, Query, Block, and Per-Kind Bounds for One-Key Auth `shcr`

Proves the `Auth1KeyCostedReductionBounds` total step-cost, primitive-query, block-size, and
per-query-kind step-cost bounds together with syntactic `KemShCrAdv.Bounded` compliance for the
two-stage shadow-indexed reduction `shcrAuth1KeyKindProg`.
-/

namespace Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindShcrBounds

public section

open Computational.Proofs.SignalPqxdh.PqxdhIoFacts (ioHonest_auth_prim)

set_option autoImplicit false

open OracleComp (IsQueryBoundP isQueryBoundP_query_iff)
open _root_.ReductionDsl (pqAtomicSamplers_sizeHonest)
open Computational.Proofs.ReductionDsl.KindedDispatch (twoStageCostBoundedByKind_fin2_of_armCosts)
open _root_.SignalPqxdh (Setup QueryBudget AuthQuery AuthAdversary BoundedAdv PrimBaseSpec isPrimQuery₀)
open _root_.SignalPqxdh.Costed (pqAuthPrimIface authCodec)
open _root_.SignalPqxdh.Security (stepCostBudget stepCostBudgetSplit primQueryBudget
  GRed2BlockBounded authQueryKind authKindCounts
  authPrimIfacePrimQueryWeight samplerZeroQueryWeight)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (
  gred2BlockBounded_atomic_of_totalCost_le one_le_authPTag_qCost one_le_pqAtomicSamplers_sCost)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArms (
  shcrKindInitC shcrKindHandlePreC shcrKindChDoneC shcrKindResumeC shcrKindHandlePostC
  shcrKindFinishC shcrAuth1KeyKindProg)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCost (
  ofBudget_bits_K_cap_le ofBudget_K_on_le ofBudget_K_on1_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostShcr (
  shcrKindInitC_cost_le shcrKindHandlePreC_costAt_kind1_le shcrKindHandlePreC_costAt_kind0_le
  shcrKindHandlePreC_cost_le shcrKindChDoneC_cost_le shcrKindFinishC_cost_le
  shcrKindInitC_queries_prim_le shcrKindHandlePreC_queries_prim_le
  shcrKindChDoneC_queries_prim_le shcrKindFinishC_queries_prim_le
  shcrAuth1KeyKindProg_size_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostShcrPost (
  shcrKindHandlePostC_costAt_kind1_le shcrKindHandlePostC_costAt_kind0_le
  shcrKindHandlePostC_cost_le shcrKindResumeC_cost_le shcrKindResumeC_queries_prim_le
  shcrKindHandlePostC_queries_prim_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase (
  avl_split_budget_twoStage_le)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindProgs (
  pqxdhAuth1KeyKindCostedSims)

private theorem shcr_totalCost_arith {q cInit cPre cPost cDone cRes cFin bCap kOn kOn1 kRo kMdh mDh mSess lDh lSess : ℕ}
    (hInit : cInit ≤ 1200 + 8 * lDh + 8 * lSess)
    (hPre : cPre ≤ 162200 + 6000 * kOn + 3200 * kMdh + 797 * kRo + (8500 * bCap + 2080))
    (hPost : cPost ≤ 162200 + 6000 * kOn + 3200 * kMdh + 797 * kRo + (8500 * bCap + 2080))
    (hDone : cDone ≤ 100) (hRes : cRes ≤ 112500 + 6000 * kOn1 + 797 * kRo + (8500 * bCap + 2100))
    (hFin : cFin ≤ 200 + 18000 * kOn) (hBits : bCap ≤ q + 3)
    (hKon : kOn ≤ q) (hKon1 : kOn1 ≤ q) (hKro : kRo ≤ q) (hMdh : kMdh ≤ mDh) :
    cInit + q * max 1 (max cPre cPost + 32) + max cDone cRes + cFin ≤
      498016 * (q + 1) * (q + 1) + 2 ^ 15 * (q + 1) * (mDh + mSess) +
      2 ^ 10 * (q + 1) * (lDh + lSess) + 2 ^ 11 * mDh ^ 2 + 2 ^ 8 * mDh * mSess := by
  have hMulH := Nat.mul_le_mul_left q (by omega : max 1 (max cPre cPost + 32) ≤ 189812 + 15297 * q + 3200 * mDh)
  have hMaxDR : max cDone cRes ≤ 140100 + 15297 * q := by omega
  have hLog : 8 * lDh + 8 * lSess ≤ 2 ^ 10 * (q + 1) * (lDh + lSess) := by nlinarith
  have := Nat.zero_le (2 ^ 8 * mDh * mSess)
  nlinarith

theorem shcrAuth1KeyKindProg_totalCost_le_stepCostBudget (S : Setup) (b : QueryBudget) :
    (shcrAuth1KeyKindProg S b).totalCost b.q_total ≤ stepCostBudget S b :=
  le_trans (shcr_totalCost_arith (q := b.q_total) (mDh := min b.q_total S.N_dh)
    (mSess := min b.q_total S.N_sess_tot) (lDh := Nat.log 2 S.N_dh) (lSess := Nat.log 2 S.N_sess_tot)
    (shcrKindInitC_cost_le S b)
    (shcrKindHandlePreC_cost_le S (AuthKindFuels.ofBudget S b))
    (shcrKindHandlePostC_cost_le S (AuthKindFuels.ofBudget S b))
    (shcrKindChDoneC_cost_le S (AuthKindFuels.ofBudget S b))
    (shcrKindResumeC_cost_le S (AuthKindFuels.ofBudget S b))
    (shcrKindFinishC_cost_le S (AuthKindFuels.ofBudget S b))
    (ofBudget_bits_K_cap_le S b)
    (ofBudget_K_on_le S b) (ofBudget_K_on1_le S b) (AuthKindFuels.K_ro_le_q_total S b)
    (by have := ofBudget_K_on_le S b; omega))
    (_root_.SignalPqxdh.Security.le_stepCostBudget_of_lead_le
      _root_.SignalPqxdh.Security.stepCostLead_floor_le _ _)

theorem shcrAuth1KeyKindProg_q_prim (S : Setup) (b : QueryBudget) :
    (shcrAuth1KeyKindProg S b).totalQueries authPrimIfacePrimQueryWeight samplerZeroQueryWeight b.q_total ≤
      primQueryBudget S b := by
  let F := AuthKindFuels.ofBudget S b
  have hInit := shcrKindInitC_queries_prim_le S b
  have hPre := shcrKindHandlePreC_queries_prim_le S F
  have hPost := shcrKindHandlePostC_queries_prim_le S F
  have hDone := shcrKindChDoneC_queries_prim_le S F
  have hRes := shcrKindResumeC_queries_prim_le S F
  have hFin := shcrKindFinishC_queries_prim_le S F
  have hKon : F.K_on ≤ b.q_total := ofBudget_K_on_le S b
  have hArith : ∀ {a0 a1 a2 a3 a4 a5 : ℕ}, a0 = 0 → a1 ≤ 40 + 30 * S.N_dh → a2 ≤ 40 + 30 * S.N_dh →
      a3 = 0 → a4 ≤ 20 → a5 ≤ b.q_total →
      a0 + b.q_total * max a1 a2 + max a3 a4 + a5 ≤ 16 * (b.q_total + 1) * (5 * S.N_dh + S.N_sess_tot + 12) := by
    intro a0 a1 a2 a3 a4 a5 h0 h1 h2 h3 h4 h5
    have := Nat.mul_le_mul_left b.q_total (max_le h1 h2)
    have : max a3 a4 ≤ 20 := by omega
    nlinarith
  exact hArith hInit (hPre.trans (by omega)) (hPost.trans (by omega)) hDone (hRes.trans (by omega)) (hFin.trans hKon)

theorem shcrAuth1KeyKindProg_blocks (S : Setup) (b : QueryBudget) (ℓ : Nat) :
    GRed2BlockBounded S b ℓ (shcrAuth1KeyKindProg S b) := by
  have hInit : (shcrKindInitC S b).allOpsE Computational.Proofs.SignalPqxdh.PqFixFacts.pqFixOkE = true := by
    simp only [shcrKindInitC, _root_.ReductionDsl.Comp.allOpsE, Bool.and_eq_true]
    refine ⟨Computational.Proofs.SignalPqxdh.PqFixLift.mapComp_allOpsE
      Computational.Proofs.SignalPqxdh.PqFixLift.queryFixOk_tlAuthPrim _ ?_, rfl⟩
    unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrInit1KeyC; split <;> kernel_rfl
  exact gred2BlockBounded_atomic_of_totalCost_le pqAtomicSamplers_sizeHonest
    one_le_authPTag_qCost one_le_pqAtomicSamplers_sCost S b ℓ (shcrAuth1KeyKindProg S b)
    (shcrAuth1KeyKindProg_totalCost_le_stepCostBudget S b)
    (shcrAuth1KeyKindProg_size_le S b) (Computational.Proofs.SignalPqxdh.PqFixFacts.pqIoF_auth_prim S)
    (Computational.Proofs.SignalPqxdh.PqFixFacts.pqAtomicSamplers_fixHonest S b)
    (Computational.Proofs.SignalPqxdh.LegFixOkBase.TwoStageCostedReduction.allOpsE_of hInit
      (Auth1KeyKindShcrFixPre.shcr_handlePre S _) (Auth1KeyKindShcrFixPost.shcr_handlePost S _)
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl))

private theorem bits_succ_le (k : ℕ) : _root_.ReductionDsl.bits (k + 1) ≤ k + 1 :=
  Nat.succ_le_of_lt (Nat.log_lt_self 2 (Nat.add_one_ne_zero k))

theorem shcrAuth1KeyKindProg_costByKind (S : Setup) (b : QueryBudget) :
    (shcrAuth1KeyKindProg S b).CostBoundedByKind authQueryKind (authKindCounts b)
      (stepCostBudgetSplit S b (b.q_ro + b.q_roRoot)) := by
  let F := AuthKindFuels.ofBudget S b
  refine twoStageCostBoundedByKind_fin2_of_armCosts (shcrAuth1KeyKindProg S b)
    authQueryKind (authKindCounts b)
    (c0 := 162200 + 6000 * F.K_on + 3200 * min F.K_on S.N_dh + 797 * F.K_ro +
      (2080 + 8500 * _root_.ReductionDsl.bits F.K_cap))
    (c1 := 1650 + 4420 * _root_.ReductionDsl.bits F.K_cap)
    (fun s q hq => (shcrKindHandlePreC_costAt_kind0_le S F s q hq).trans_eq (by rw [Nat.add_comm (8500 * _) 2080]))
    (fun s q hq => (shcrKindHandlePostC_costAt_kind0_le S F s q hq).trans_eq (by rw [Nat.add_comm (8500 * _) 2080]))
    (fun s q hq => (shcrKindHandlePreC_costAt_kind1_le S F s q hq).trans (by omega))
    (fun s q hq => (shcrKindHandlePostC_costAt_kind1_le S F s q hq).trans (by omega)) ?_
  have hSplitArith : ∀ {cInit cDone cRes cFin bCap kOn kOn1 kRo kMdh mOn mOff mDh mSess lDh lSess : ℕ},
      cInit ≤ 1200 + 8 * lDh + 8 * lSess → cDone ≤ 100 →
      cRes ≤ 112500 + 6000 * kOn1 + 797 * kRo + (8500 * bCap + 2100) →
      cFin ≤ 200 + 18000 * kOn → kOn = mOn → kOn1 ≤ mOn + 1 → kRo ≤ mOff + mOn → kMdh = mDh →
      bCap ≤ mOff + 2 * mOn + 1 →
      mOff * (1750 + 4420 * bCap) + (mOn + 1) * (2100 + 8500 * bCap) ≤
        2 ^ 13 * (mOff + mOn) * (bCap + 4) + 19100 * (mOn + 1) ^ 2 →
      cInit + mOn * max 1 (162200 + 6000 * kOn + 3200 * kMdh + 797 * kRo + (2080 + 8500 * bCap) + 32) +
        mOff * max 1 (1650 + 4420 * bCap + 32) + max cDone cRes + cFin ≤
      498016 * (mOn + 1) * (mOn + 1) + 2 ^ 15 * (mOn + 1) * (mDh + mSess) +
        2 ^ 10 * (mOn + mOff + 1) * (lDh + lSess) + 2 ^ 13 * (mOff + mOn) * (bCap + 4) +
        2 ^ 13 * mOff * mOn + 2 ^ 11 * mDh ^ 2 + 2 ^ 8 * mDh * mSess := by
    intro cInit cDone cRes cFin bCap kOn kOn1 kRo kMdh mOn mOff mDh mSess lDh lSess
      hI hD hR hF hKon hKon1 hKro hMdh hB hA
    have hMul0 := Nat.mul_le_mul_left mOn (by omega :
      max 1 (162200 + 6000 * kOn + 3200 * kMdh + 797 * kRo + (2080 + 8500 * bCap) + 32) ≤
      (162212 + 6797 * mOn + 3200 * mDh + 797 * mOff) + (2100 + 8500 * bCap))
    have hMul1 := Nat.mul_le_mul_left mOff (by omega : max 1 (1650 + 4420 * bCap + 32) ≤ 1750 + 4420 * bCap)
    have hMaxDR : max cDone cRes ≤ 118500 + 6797 * mOn + 797 * mOff + (2100 + 8500 * bCap) := by omega
    have hLog : 8 * lDh + 8 * lSess ≤ 2 ^ 10 * (mOn + mOff + 1) * (lDh + lSess) := by nlinarith
    have := Nat.zero_le (2 ^ 8 * mDh * mSess)
    rcases Nat.eq_zero_or_pos mOn with rfl | hPos
    · have := Nat.zero_le (mOff * bCap); nlinarith
    · have := Nat.le_mul_of_pos_right mOff hPos; nlinarith
  have hAvl' := avl_split_budget_twoStage_le F.M_on F.M_off
  rw [Nat.add_comm (8500 * _) 2100, Nat.add_comm (4420 * _) 1750] at hAvl'
  exact le_trans (hSplitArith (shcrKindInitC_cost_le S b) (shcrKindChDoneC_cost_le S F)
      (shcrKindResumeC_cost_le S F) (shcrKindFinishC_cost_le S F)
      (AuthKindFuels.K_on_eq_M_on S b) (Nat.min_le_right _ _) (AuthKindFuels.K_ro_le_sum S b)
      (AuthKindFuels.min_K_on_N_dh S b) (bits_succ_le (F.M_off + 2 * F.M_on)) hAvl')
    (_root_.SignalPqxdh.Security.le_stepCostBudgetSplit_of_lead_le
      _root_.SignalPqxdh.Security.stepCostLead_floor_le _ _ _)

theorem pqxdhAuth1KeyKind_shcr_bounded (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    ((pqxdhAuth1KeyKindCostedSims S).eval.shcr b A).Bounded := by
  have hTot := shcrAuth1KeyKindProg_q_prim S b
  unfold _root_.ReductionDsl.TwoStageCostedReduction.totalQueries at hTot
  have hw : ∀ g x, isPrimQuery₀ (pqAuthPrimIface.enc g x) = true →
      1 ≤ authPrimIfacePrimQueryWeight g := fun _ _ _ => Nat.le_refl 1
  have hU : ∀ n, (pqAuthPrimIface.fwdU n).IsQueryBoundP (fun q => isPrimQuery₀ q = true) 0 :=
    fun n => (isQueryBoundP_query_iff (spec := PrimBaseSpec)
      (fun q => isPrimQuery₀ q = true) (Sum.inl n) 0).2 (fun h => by cases h)
  refine ⟨fun pk sk => ((shcrAuth1KeyKindProg S b).eval1_queryBound
      (fun q => isPrimQuery₀ q = true) authPrimIfacePrimQueryWeight samplerZeroQueryWeight
      hw hU (fun _ => A.1.run) (pk, sk) b.q_total false).mono ?_,
    fun st ss ct => ((shcrAuth1KeyKindProg S b).eval2_queryBound
      (fun q => isPrimQuery₀ q = true) authPrimIfacePrimQueryWeight samplerZeroQueryWeight
      hw hU st (ss, ct) b.q_total false).mono ?_⟩
  · have := Nat.mul_le_mul_left b.q_total (le_max_left
      ((shcrAuth1KeyKindProg S b).handlePre.queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight)
      ((shcrAuth1KeyKindProg S b).handlePost.queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight))
    have := le_max_left
      ((shcrAuth1KeyKindProg S b).chDone.queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight)
      ((shcrAuth1KeyKindProg S b).resume.queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight)
    exact (by omega : _ ≤ _).trans hTot
  · have := Nat.mul_le_mul_left b.q_total (le_max_right
      ((shcrAuth1KeyKindProg S b).handlePre.queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight)
      ((shcrAuth1KeyKindProg S b).handlePost.queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight))
    have := le_max_right
      ((shcrAuth1KeyKindProg S b).chDone.queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight)
      ((shcrAuth1KeyKindProg S b).resume.queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight)
    exact (by omega : _ ≤ _).trans hTot

end

end Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindShcrBounds
