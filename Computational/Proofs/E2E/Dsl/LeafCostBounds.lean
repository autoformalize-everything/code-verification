/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Computational.Proofs.E2E.Dsl.TablesHonest
public import Computational.Proofs.LegacySpec.Game.StatementBinaryHarnessCore  -- proof-setup: allow-public-import
public import Computational.Proofs.SpecLemmas.Pqxdh.Security.BoundProofDefs
public import Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.GRedBoundedOfBounds

/-!
# Closed-Form Cost Budgets for E2E Reductions

Defines concrete step-cost budgets for the binary-harness adapter (`e2eAdapterCostBudget`) and
end-to-end composition reductions (`bhE2ECostBudgetHonest`), and proves dominance relations and
modular `totalCost` constructors.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.E2E.Dsl.LeafCostBounds

open Nat
open OracleSpec OracleComp
open ReductionDsl (Sig Ty Ops Iface GameCodec CostedReduction)
open CryptoVerification.LibsignalSession (CostedFits)
open CryptoGames.LibsignalSession (maxForwardJumps)
open CryptoVerification.E2E.Costed (costedFits_iff_fits)

/-! ## Closed-form step-cost budgets -/

/-- Closed-form step-cost budget for the binary-harness to model-state adapter. -/
@[expose] def e2eAdapterCostBudget (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget)
    (qStart qDR ℓ : ℕ) : ℕ :=
  2 ^ 8 * (b.q_total + qStart + qDR + 1) *
    (S.N_id + S.N_spk_tot + S.N_opk_tot + S.N_send_tot + qStart + ℓ + 2 ^ 10)

abbrev bhAdapterCostBudgetHonest (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget)
    (qStart qDR ℓ : ℕ) : ℕ :=
  e2eAdapterCostBudget S b qStart qDR ℓ

/-- Pre-block-cost adapter step-cost budget covering `E2EPureOp.pbytesEq 1568 1568` unconditionally. -/
@[expose] def e2eAdapterCostBudgetPreBlock (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget)
    (qStart qDR ℓ : ℕ) : ℕ :=
  2 ^ 8 * (b.q_total + qStart + qDR + 1) *
    (S.N_id + 16 * S.N_spk_tot + S.N_opk_tot + S.N_send_tot + qStart + ℓ + 2 ^ 10)

/-- Uniform-coefficient adapter step-cost budget with leading factor `2 ^ 12`. -/
@[expose] def e2eAdapterCostBudgetUniform12 (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget)
    (qStart qDR ℓ : ℕ) : ℕ :=
  2 ^ 12 * (b.q_total + qStart + qDR + 1) *
    (S.N_id + S.N_spk_tot + S.N_opk_tot + S.N_send_tot + qStart + ℓ + 2 ^ 8)

/-- Conservative upper adapter step-cost envelope with leading factor `2 ^ 17`. -/
@[expose] def m0AdapterCostBudget (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget)
    (qStart qDR ℓ : ℕ) : ℕ :=
  2 ^ 17 * (b.q_total + qStart + qDR + 1) *
    (S.N_id + S.N_spk_tot + S.N_opk_tot + S.N_send_tot + qStart + ℓ + 2 ^ 16)

/-- Honest end-to-end composition step-cost budget covering multi-arm handshake, session-start, and
one-shot `finishPrefixCost` overhead. -/
@[expose] def bhE2ECostBudgetHonest (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget)
    (qStart qDR qep ℓ : ℕ) : ℕ :=
  2 ^ 15 * (b.q_total + qStart + qDR + S.N_send_tot + S.N_recv_tot + 1) *
    (b.q_total + qStart + S.N_id + S.N_spk_tot + S.N_opk_tot + S.N_send_tot + S.N_recv_tot +
      maxForwardJumps + ℓ + (qDR + 1) * (qDR + qep + ℓ + 1))

/-! ## Budget monotonicity and dominance -/

theorem e2eAdapterCostBudgetPreBlock_le_uniform12 (S : SignalPqxdh.Setup)
    (b : SignalPqxdh.QueryBudget) (qStart qDR ℓ : ℕ) :
    e2eAdapterCostBudgetPreBlock S b qStart qDR ℓ ≤
      e2eAdapterCostBudgetUniform12 S b qStart qDR ℓ := by
  unfold e2eAdapterCostBudgetPreBlock e2eAdapterCostBudgetUniform12
  rw [show 2 ^ 12 * (b.q_total + qStart + qDR + 1) *
        (S.N_id + S.N_spk_tot + S.N_opk_tot + S.N_send_tot + qStart + ℓ + 2 ^ 8) =
      2 ^ 8 * (b.q_total + qStart + qDR + 1) *
        (16 * (S.N_id + S.N_spk_tot + S.N_opk_tot + S.N_send_tot + qStart + ℓ + 2 ^ 8)) by ring]
  exact Nat.mul_le_mul_left _ (by omega)

theorem e2eAdapterCostBudgetUniform12_le_m0AdapterCostBudget (S : SignalPqxdh.Setup)
    (b : SignalPqxdh.QueryBudget) (qStart qDR ℓ : ℕ) :
    e2eAdapterCostBudgetUniform12 S b qStart qDR ℓ ≤ m0AdapterCostBudget S b qStart qDR ℓ := by
  unfold e2eAdapterCostBudgetUniform12 m0AdapterCostBudget
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide)) (by omega)

/-! ## Modular `totalCost` constructors -/

theorem fits_bool_two {S0 : Sig} (b : (Ty.bool (S := S0)).denote) :
    CostedFits 2 (Ty.bool (S := S0)) b := by
  rw [costedFits_iff_fits]
  simp [Ty.Fits]

/-- Per-step linear capacity of `e2eAdapterCostBudget`. -/
@[expose] def adapterPerStepBudget (S : SignalPqxdh.Setup) (qStart ℓ : ℕ) : ℕ :=
  2 ^ 8 * (S.N_id + S.N_spk_tot + S.N_opk_tot + S.N_send_tot + qStart + ℓ + 2 ^ 10)

@[expose] def adapterPerStepBudgetPreBlock (S : SignalPqxdh.Setup) (qStart ℓ : ℕ) : ℕ :=
  2 ^ 8 * (S.N_id + 16 * S.N_spk_tot + S.N_opk_tot + S.N_send_tot + qStart + ℓ + 2 ^ 10)

private theorem totalCost_le_scaled_step {S0 : Sig} {O : Ops S0} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S0 T} {G : OracleSpec κ}
    {C : GameCodec S0 G} {rIn aIn aOut out : Ty S0}
    (R : CostedReduction O I G C rIn aIn aOut out) (q stepB : ℕ)
    (hInitFin : R.init.cost + R.finish.cost ≤ stepB)
    (hU : I.uCost ≤ stepB) (hStep : R.handle.cost + C.codecCost ≤ stepB) :
    R.totalCost q ≤ (q + 1) * stepB := by
  dsimp only [CostedReduction.totalCost]
  have hMul := Nat.mul_le_mul_left q (max_le hU hStep)
  have hAdd : (q + 1) * stepB = q * stepB + stepB := by ring
  omega

theorem totalCost_le_e2eAdapterCostBudgetPreBlock_of_step {S0 : Sig} {O : Ops S0} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S0 T} {G : OracleSpec κ}
    {C : GameCodec S0 G} {rIn aIn aOut out : Ty S0}
    (R : CostedReduction O I G C rIn aIn aOut out)
    (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) (qStart qDR ℓ : ℕ)
    (hInitFin : R.init.cost + R.finish.cost ≤ adapterPerStepBudgetPreBlock S qStart ℓ)
    (hU : I.uCost ≤ adapterPerStepBudgetPreBlock S qStart ℓ)
    (hStep : R.handle.cost + C.codecCost ≤ adapterPerStepBudgetPreBlock S qStart ℓ) :
    R.totalCost (b.q_total + qStart + qDR) ≤ e2eAdapterCostBudgetPreBlock S b qStart qDR ℓ := by
  refine (totalCost_le_scaled_step R (b.q_total + qStart + qDR)
    (adapterPerStepBudgetPreBlock S qStart ℓ) hInitFin hU hStep).trans_eq ?_
  unfold e2eAdapterCostBudgetPreBlock adapterPerStepBudgetPreBlock
  ring

theorem totalCost_le_e2eAdapterCostBudget_of_step {S0 : Sig} {O : Ops S0} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S0 T} {G : OracleSpec κ}
    {C : GameCodec S0 G} {rIn aIn aOut out : Ty S0}
    (R : CostedReduction O I G C rIn aIn aOut out)
    (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) (qStart qDR ℓ : ℕ)
    (hInitFin : R.init.cost + R.finish.cost ≤ adapterPerStepBudget S qStart ℓ)
    (hU : I.uCost ≤ adapterPerStepBudget S qStart ℓ)
    (hStep : R.handle.cost + C.codecCost ≤ adapterPerStepBudget S qStart ℓ) :
    R.totalCost (b.q_total + qStart + qDR) ≤ e2eAdapterCostBudget S b qStart qDR ℓ := by
  refine (totalCost_le_scaled_step R (b.q_total + qStart + qDR)
    (adapterPerStepBudget S qStart ℓ) hInitFin hU hStep).trans_eq ?_
  unfold e2eAdapterCostBudget adapterPerStepBudget
  ring

end Computational.Proofs.E2E.Dsl.LeafCostBounds
