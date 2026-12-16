/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH -- proof-setup: allow-public-import
public import Computational.Proofs.LegacySpec.Pqxdh.Security.Auth.Headline -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.PqT1TightHalts -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostCpaH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostShcrH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostShcrPostH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapHCost

/-! # Total cost of the hoisted two-stage Auth programs (`PqTagCapAuth2Cost`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.PqTagCapAuth2Cost

open OracleSpec
open _root_.ReductionDsl (TwoStageCostedReduction bits)
open _root_.SignalPqxdh (Setup QueryBudget)
open _root_.SignalPqxdh.Security (stepCostBudget stepCostBudgetRAM)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (aeadCpa1KeyKindProgH shcrAuth1KeyKindProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostH
  (ofBudget_bits_K_cap_le ofBudget_K_on_le ofBudget_K_on1_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostCpaH
  (cpaKindInitC_cost_le cpaKindHandlePreC_cost_le cpaKindHandlePostC_cost_le
   cpaKindChDoneC_cost_le cpaKindResumeC_cost_le cpaKindFinishC_cost_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostShcrH
  (shcrKindInitC_cost_le shcrKindHandlePreC_cost_le shcrKindChDoneC_cost_le shcrKindFinishC_cost_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostShcrPostH
  (shcrKindHandlePostC_cost_le shcrKindResumeC_cost_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH
  (shadowInitC_cost shadowFstC_cost)

private theorem auth2_totalCost_le_stepCostBudget {Sg : _root_.ReductionDsl.Sig}
    {O : _root_.ReductionDsl.Ops Sg} {ι : Type} {T : OracleSpec ι}
    {I : _root_.ReductionDsl.Iface Sg T} {κ : Type} {G : OracleSpec κ}
    {Cd : _root_.ReductionDsl.GameCodec Sg G} {rIn aIn aOut ch rIn2 out : _root_.ReductionDsl.Ty Sg}
    (S : Setup) (b : QueryBudget)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (hCodec : Cd.codecCost = 32) (hU : I.uCost = 1)
    (hInit : R.init.cost ≤ 1200 + 8 * Nat.log 2 S.N_dh + 8 * Nat.log 2 S.N_sess_tot)
    (hPre : R.handlePre.cost ≤
      192102 + 15397 * b.q_total + 3200 * min b.q_total S.N_dh +
        11300 * min b.q_total S.N_sess_tot)
    (hPost : R.handlePost.cost ≤
      192102 + 15397 * b.q_total + 3200 * min b.q_total S.N_dh +
        11300 * min b.q_total S.N_sess_tot)
    (hDone : R.chDone.cost ≤ 149100 + 15297 * b.q_total)
    (hRes : R.resume.cost ≤ 149100 + 15297 * b.q_total)
    (hFin : R.finish.cost ≤ 204 + 620 * min b.q_total S.N_dh +
      1632 * (min b.q_total S.N_dh) ^ 2 + 18000 * b.q_total + 14267 * b.q_total ^ 2) :
    R.totalCost b.q_total ≤ stepCostBudget S b := by
  refine le_trans ?_ (_root_.SignalPqxdh.Security.le_stepCostBudget_of_lead_le
    _root_.SignalPqxdh.Security.stepCostLead_floor_le S b)
  unfold TwoStageCostedReduction.totalCost; rw [hCodec, hU]
  generalize R.init.cost = cInit at hInit ⊢
  generalize R.handlePre.cost = cPre at hPre ⊢; generalize R.handlePost.cost = cPost at hPost ⊢
  generalize R.chDone.cost = cDone at hDone ⊢; generalize R.resume.cost = cRes at hRes ⊢
  generalize R.finish.cost = cFin at hFin ⊢
  generalize min b.q_total S.N_dh = mDh at hPre hPost hFin ⊢
  generalize min b.q_total S.N_sess_tot = mSess at hPre hPost ⊢
  generalize Nat.log 2 S.N_dh = lDh at hInit ⊢; generalize Nat.log 2 S.N_sess_tot = lSess at hInit ⊢
  have hArm : max 1 (max cPre cPost + 32) ≤ 192134 + 15397 * b.q_total + 3200 * mDh + 11300 * mSess := by omega
  have hDR : max cDone cRes ≤ 149100 + 15297 * b.q_total := by omega
  have hMulH := Nat.mul_le_mul_left b.q_total hArm
  have hLog : 8 * lDh + 8 * lSess ≤ 2 ^ 10 * (b.q_total + 1) * (lDh + lSess) := by nlinarith
  have hSessNonneg : 0 ≤ 2 ^ 8 * mDh * mSess := Nat.zero_le _
  nlinarith

/-- The hoisted `cpa` reduction's total cost is within the stepwise cost budget. -/
theorem aeadCpa1KeyKindProgH_totalCost_le_stepCostBudget (S : Setup) (b : QueryBudget) :
    (aeadCpa1KeyKindProgH S b).totalCost b.q_total ≤ stepCostBudget S b := by
  let K := AuthKindFuels.ofBudget S b
  have hInit : (aeadCpa1KeyKindProgH S b).init.cost ≤ 1100 + 2 * Nat.log 2 S.N_sess_tot := by
    have h := cpaKindInitC_cost_le S b
    simp only [aeadCpa1KeyKindProgH, shadowInitC_cost, _root_.ReductionDsl.Expr.cost]; omega
  have hPre : (aeadCpa1KeyKindProgH S b).handlePre.cost ≤
      137100 + 6100 * K.K_on + 2400 * min K.K_on S.N_dh + 11300 * min K.K_on S.N_sess_tot +
        797 * K.K_ro + (8500 * bits K.K_cap + 2430) := cpaKindHandlePreC_cost_le S K
  have hPost : (aeadCpa1KeyKindProgH S b).handlePost.cost ≤
      137100 + 6100 * K.K_on + 2400 * min K.K_on S.N_dh + 11300 * min K.K_on S.N_sess_tot +
        797 * K.K_ro + (8500 * bits K.K_cap + 2430) := cpaKindHandlePostC_cost_le S K
  have hDone : (aeadCpa1KeyKindProgH S b).chDone.cost ≤ 25004 := by
    have h := cpaKindChDoneC_cost_le; simp only [aeadCpa1KeyKindProgH, shadowFstC_cost]; omega
  have hRes : (aeadCpa1KeyKindProgH S b).resume.cost ≤ 38800 := cpaKindResumeC_cost_le S
  have hFin : (aeadCpa1KeyKindProgH S b).finish.cost ≤
      204 + 620 * min K.K_on S.N_dh + 1632 * (min K.K_on S.N_dh) ^ 2 +
        150 * K.K_on + 14267 * K.K_on ^ 2 := by
    have h := cpaKindFinishC_cost_le S (AuthKindFuels.ofBudget S b)
    simp only [aeadCpa1KeyKindProgH, shadowFstC_cost]; dsimp only [K]; omega
  have hBits := ofBudget_bits_K_cap_le S b; have hKon := ofBudget_K_on_le S b
  have hKro := AuthKindFuels.K_ro_le_q_total S b
  have hMdh : min K.K_on S.N_dh ≤ min b.q_total S.N_dh := min_le_min_right _ hKon
  have hMsess : min K.K_on S.N_sess_tot ≤ min b.q_total S.N_sess_tot := min_le_min_right _ hKon
  have hMdhSq := Nat.pow_le_pow_left hMdh 2; have hKonSq := Nat.pow_le_pow_left hKon 2
  have hZ1 := Nat.zero_le (min b.q_total S.N_dh); have hZ2 := Nat.zero_le (min b.q_total S.N_sess_tot)
  have hZ3 := Nat.zero_le (min b.q_total S.N_dh ^ 2); have hZ4 := Nat.zero_le (b.q_total ^ 2)
  refine auth2_totalCost_le_stepCostBudget S b (aeadCpa1KeyKindProgH S b) rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ <;> linarith

/-- The hoisted `shcr` reduction's total cost is within the stepwise cost budget. -/
theorem shcrAuth1KeyKindProgH_totalCost_le_stepCostBudget (S : Setup) (b : QueryBudget) :
    (shcrAuth1KeyKindProgH S b).totalCost b.q_total ≤ stepCostBudget S b := by
  let K := AuthKindFuels.ofBudget S b
  have hInit : (shcrAuth1KeyKindProgH S b).init.cost ≤
      1200 + 8 * Nat.log 2 S.N_dh + 8 * Nat.log 2 S.N_sess_tot := shcrKindInitC_cost_le S b
  have hPre : (shcrAuth1KeyKindProgH S b).handlePre.cost ≤
      164522 + 6000 * K.K_on + 3200 * min K.K_on S.N_dh + 797 * K.K_ro +
        (8500 * bits K.K_cap + 2080) := shcrKindHandlePreC_cost_le S K
  have hPost : (shcrAuth1KeyKindProgH S b).handlePost.cost ≤
      162800 + 6000 * K.K_on + 3200 * min K.K_on S.N_dh + 797 * K.K_ro +
        (8500 * bits K.K_cap + 2080) := shcrKindHandlePostC_cost_le S K
  have hDone : (shcrAuth1KeyKindProgH S b).chDone.cost ≤ 100 := shcrKindChDoneC_cost_le S K
  have hRes : (shcrAuth1KeyKindProgH S b).resume.cost ≤
      121500 + 6000 * K.K_on1 + 797 * K.K_ro + (8500 * bits K.K_cap + 2100) := shcrKindResumeC_cost_le S K
  have hFin : (shcrAuth1KeyKindProgH S b).finish.cost ≤ 200 + 18000 * K.K_on := shcrKindFinishC_cost_le S K
  have hBits := ofBudget_bits_K_cap_le S b; have hKon := ofBudget_K_on_le S b
  have hKon1 := ofBudget_K_on1_le S b; have hKro := AuthKindFuels.K_ro_le_q_total S b
  have hMdh : min K.K_on S.N_dh ≤ min b.q_total S.N_dh := min_le_min_right _ hKon
  have hZ1 := Nat.zero_le (min b.q_total S.N_dh); have hZ2 := Nat.zero_le (min b.q_total S.N_sess_tot)
  have hZ3 := Nat.zero_le (min b.q_total S.N_dh ^ 2); have hZ4 := Nat.zero_le (b.q_total ^ 2)
  refine auth2_totalCost_le_stepCostBudget S b (shcrAuth1KeyKindProgH S b) rfl rfl hInit ?_ ?_ ?_ ?_ ?_ <;> linarith

theorem cpaH_totalCost_le_RAM (S : Setup) (b : QueryBudget) :
    (aeadCpa1KeyKindProgH S b).totalCost b.q_total ≤ stepCostBudgetRAM S b :=
  Computational.Proofs.WordRAM.Form1.PqT1TightHalts.stepCostBudget_eq_RAM S b ▸
    aeadCpa1KeyKindProgH_totalCost_le_stepCostBudget S b

theorem shcrH_totalCost_le_RAM (S : Setup) (b : QueryBudget) :
    (shcrAuth1KeyKindProgH S b).totalCost b.q_total ≤ stepCostBudgetRAM S b :=
  Computational.Proofs.WordRAM.Form1.PqT1TightHalts.stepCostBudget_eq_RAM S b ▸
    shcrAuth1KeyKindProgH_totalCost_le_stepCostBudget S b

end Computational.Proofs.WordRAM.Form1.PqTagCapAuth2Cost
