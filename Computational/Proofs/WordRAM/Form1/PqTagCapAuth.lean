/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.PqTagCapSig  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH  -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapHCost

/-!
# Total cost bounds for hoisted single-stage Auth reductions (`PqTagCapAuth`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.PqTagCapAuth

open _root_.ReductionDsl (CostedReduction bits)
open _root_.SignalPqxdh (Setup QueryBudget)
open _root_.SignalPqxdh.Costed (authCodec)
open _root_.SignalPqxdh.Security (stepCostBudget stepCostBudgetRAM)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (prfCk1KeyKindProgH prfCkKindHandleC prfMsgKeys1KeyKindProgH prfMkKindHandleC
   prfHmac1KeyKindProgH prfHmacKindHandleC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostH
  (ofBudget_bits_K_cap_le prfCkKindInitC_cost_le prfCkKindHandleC_cost_le prfCkKindFinishC_cost_le
   prfMkKindInitC_cost_le prfMkKindHandleC_cost_le prfMkKindFinishC_cost_le
   prfHmacKindInitC_cost_le prfHmacKindHandleC_cost_le prfHmacKindFinishC_cost_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH
  (a1s2KindProgH a1g2KindProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH
  (shadowInitC_cost shadowFstC_cost)

private theorem stepCostBudget_ge (S : Setup) (b : QueryBudget) :
    587776 * b.q_total ^ 2 + 1175552 * b.q_total + 587776 +
        32768 * (b.q_total * min b.q_total S.N_dh) + 32768 * min b.q_total S.N_dh +
        32768 * (b.q_total * min b.q_total S.N_sess_tot) +
        1024 * Nat.log 2 S.N_sess_tot +
        2048 * (min b.q_total S.N_dh) ^ 2 ≤
      stepCostBudget S b := by
  refine le_trans ?_ (_root_.SignalPqxdh.Security.le_stepCostBudget_of_lead_le
    (by decide : 587776 ≤ _root_.SignalPqxdh.Security.stepCostLead) S b)
  rw [show 587776 * (b.q_total + 1) * (b.q_total + 1) +
        2 ^ 15 * (b.q_total + 1) * (min b.q_total S.N_dh + min b.q_total S.N_sess_tot) +
        2 ^ 10 * (b.q_total + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) +
        2 ^ 11 * min b.q_total S.N_dh ^ 2 +
        2 ^ 8 * min b.q_total S.N_dh * min b.q_total S.N_sess_tot =
      (587776 * b.q_total ^ 2 + 1175552 * b.q_total + 587776 +
        32768 * (b.q_total * min b.q_total S.N_dh) + 32768 * min b.q_total S.N_dh +
        32768 * (b.q_total * min b.q_total S.N_sess_tot) +
        1024 * Nat.log 2 S.N_sess_tot + 2048 * (min b.q_total S.N_dh) ^ 2) +
      (32768 * min b.q_total S.N_sess_tot + 1024 * (b.q_total * Nat.log 2 S.N_dh) +
        1024 * Nat.log 2 S.N_dh + 1024 * (b.q_total * Nat.log 2 S.N_sess_tot) +
        256 * (min b.q_total S.N_dh * min b.q_total S.N_sess_tot)) by ring]
  exact Nat.le_add_right _ _

private theorem mul_q_step_le {q x c0 c1 c2 c3 m1 m2 : Nat}
    (h : x ≤ c0 + c1 * q + c2 * m1 + c3 * m2) :
    q * x ≤ c0 * q + c1 * q ^ 2 + c2 * (q * m1) + c3 * (q * m2) := by
  calc q * x ≤ q * (c0 + c1 * q + c2 * m1 + c3 * m2) := Nat.mul_le_mul_left q h
    _ = c0 * q + c1 * q ^ 2 + c2 * (q * m1) + c3 * (q * m2) := by ring

theorem ckH_totalCost_le_RAM (S : Setup) (b : QueryBudget) :
    (prfCk1KeyKindProgH S b).totalCost b.q_total ≤ stepCostBudgetRAM S b := by
  rw [← Computational.Proofs.WordRAM.Form1.PqT1TightHalts.stepCostBudget_eq_RAM]
  dsimp only [prfCk1KeyKindProgH, CostedReduction.totalCost]
  set F := AuthKindFuels.ofBudget S b
  have hInit := prfCkKindInitC_cost_le S b; have hH := prfCkKindHandleC_cost_le S F
  have hFin := prfCkKindFinishC_cost_le S F
  have hKon : F.K_on ≤ b.q_total := AuthKindFuels.K_on_le_q_total S b
  have hKro : F.K_ro ≤ b.q_total := AuthKindFuels.K_ro_le_q_total S b
  have hKdh : min F.K_on S.N_dh ≤ min b.q_total S.N_dh := by omega
  have hMdQ : min b.q_total S.N_dh ≤ b.q_total := Nat.min_le_left _ _
  have hCap : bits F.K_cap ≤ b.q_total + 3 := ofBudget_bits_K_cap_le S b
  have hCodec : (authCodec S).codecCost = 32 := rfl
  rw [hCodec, Nat.max_eq_right (by omega)]
  simp only [shadowInitC_cost, shadowFstC_cost, _root_.ReductionDsl.Expr.cost]
  have hMul := mul_q_step_le (q := b.q_total) (m1 := min b.q_total S.N_dh) (m2 := 0)
    (c0 := 152694) (c1 := 38829) (c2 := 32768) (c3 := 0) (by omega : (prfCkKindHandleC S F).cost + 32 ≤ _)
  have hKdhSq := Nat.pow_le_pow_left hKdh 2; have hKonSq := Nat.pow_le_pow_left hKon 2
  clear hH hKro hMdQ hCap hCodec; exact le_trans (by omega) (stepCostBudget_ge S b)

theorem mkH_totalCost_le_RAM (S : Setup) (b : QueryBudget) :
    (prfMsgKeys1KeyKindProgH S b).totalCost b.q_total ≤ stepCostBudgetRAM S b := by
  rw [← Computational.Proofs.WordRAM.Form1.PqT1TightHalts.stepCostBudget_eq_RAM]
  dsimp only [prfMsgKeys1KeyKindProgH, CostedReduction.totalCost]
  set F := AuthKindFuels.ofBudget S b
  have hInit := prfMkKindInitC_cost_le S b; have hH := prfMkKindHandleC_cost_le S F
  have hFin := prfMkKindFinishC_cost_le S F
  have hKon : F.K_on ≤ b.q_total := AuthKindFuels.K_on_le_q_total S b
  have hKro : F.K_ro ≤ b.q_total := AuthKindFuels.K_ro_le_q_total S b
  have hKdh : min F.K_on S.N_dh ≤ min b.q_total S.N_dh := by omega
  have hMdQ : min b.q_total S.N_dh ≤ b.q_total := Nat.min_le_left _ _
  have hCap : bits F.K_cap ≤ b.q_total + 3 := ofBudget_bits_K_cap_le S b
  have hCodec : (authCodec S).codecCost = 32 := rfl
  rw [hCodec, Nat.max_eq_right (by omega)]
  simp only [shadowInitC_cost, shadowFstC_cost, _root_.ReductionDsl.Expr.cost]
  have hMul := mul_q_step_le (q := b.q_total) (m1 := min b.q_total S.N_dh) (m2 := 0)
    (c0 := 237407) (c1 := 70329) (c2 := 32768) (c3 := 0) (by omega : (prfMkKindHandleC S F).cost + 32 ≤ _)
  have hKdhSq := Nat.pow_le_pow_left hKdh 2; have hKonSq := Nat.pow_le_pow_left hKon 2
  clear hH hKro hMdQ hCap hCodec; exact le_trans (by omega) (stepCostBudget_ge S b)

theorem hmH_totalCost_le_RAM (S : Setup) (b : QueryBudget) :
    (prfHmac1KeyKindProgH S b).totalCost b.q_total ≤ stepCostBudgetRAM S b := by
  rw [← Computational.Proofs.WordRAM.Form1.PqT1TightHalts.stepCostBudget_eq_RAM]
  dsimp only [prfHmac1KeyKindProgH, CostedReduction.totalCost]
  set F := AuthKindFuels.ofBudget S b
  have hInit := prfHmacKindInitC_cost_le S b; have hH := prfHmacKindHandleC_cost_le S F
  have hFin := prfHmacKindFinishC_cost_le F
  have hKon : F.K_on ≤ b.q_total := AuthKindFuels.K_on_le_q_total S b
  have hKro : F.K_ro ≤ b.q_total := AuthKindFuels.K_ro_le_q_total S b
  have hKdh : min F.K_on S.N_dh ≤ min b.q_total S.N_dh := by omega
  have hKsess : min F.K_on S.N_sess_tot ≤ min b.q_total S.N_sess_tot := by omega
  have hCap : bits F.K_cap ≤ b.q_total + 3 := ofBudget_bits_K_cap_le S b
  have hCodec : (authCodec S).codecCost = 32 := rfl
  rw [hCodec, Nat.max_eq_right (by omega)]
  simp only [shadowInitC_cost, shadowFstC_cost, _root_.ReductionDsl.Expr.cost]
  have hMul := mul_q_step_le (q := b.q_total) (m1 := min b.q_total S.N_dh)
    (m2 := min b.q_total S.N_sess_tot) (c0 := 1051612) (c1 := 171611) (c2 := 3300) (c3 := 15500)
    (by omega : (prfHmacKindHandleC S F).cost + 32 ≤ _)
  have hKonSq := Nat.pow_le_pow_left hKon 2
  clear hH hKro hKdh hKsess hCap hCodec; exact le_trans (by omega) (stepCostBudget_ge S b)

theorem a1s2H_totalCost_le_RAM (S : Setup) (b : QueryBudget) :
    (a1s2KindProgH S b).totalCost b.q_total ≤ stepCostBudgetRAM S b :=
  Computational.Proofs.WordRAM.Form1.PqT1TightHalts.stepCostBudget_eq_RAM S b ▸
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHCost.a1s2KindProgH_totalCost_le_stepCostBudget
      S b

theorem a1g2H_totalCost_le_RAM (S : Setup) (b : QueryBudget) :
    (a1g2KindProgH S b).totalCost b.q_total ≤ stepCostBudgetRAM S b :=
  Computational.Proofs.WordRAM.Form1.PqT1TightHalts.stepCostBudget_eq_RAM S b ▸
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHCost.a1g2KindProgH_totalCost_le_stepCostBudget
      S b

end Computational.Proofs.WordRAM.Form1.PqTagCapAuth
