/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LegacySpec.Pqxdh.Security.Headline -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.SizeBudgetBridge
public import Computational.Proofs.SignalPqxdh.AtomicLift -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndSigKemBounds
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKCost
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs
public import Computational.Specifications.Pqxdh.Bound

/-!
# Shared Core and `Shcr` Cost, Query, Size, and Dispatch Helpers for `Delta/KindSplit`

Factorises the dependency-light `dispatchKeyIndQ`, `runAt*`, bit-length, payload-expression,
and `Shcr` cost/size helpers shared across the unhoisted and hoisted `Shcr`, `GapDh`, and `Sig`
kind-split bound proofs without pulling in `GapDh`/`Sig` reduction proofs.
-/

namespace Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindBoundsCommon

public section

set_option autoImplicit false

open OracleSpec OracleComp
open _root_.ReductionDsl (Expr Comp Var Ty Env Iface
  pqAtomicSig pqAtomicOps pqKeyIndCodec PB bits bits_mono bits_mul
  atomicPureOps AtomicPureOp bundleT hdrT sidT)
open _root_.SignalPqxdh (Setup QueryBudget
  activeSpkCount activeSendCount)
open _root_.SignalPqxdh.Security (stepCostBudget le_stepCostBudget_of_lead_le two_pow_16_le_stepCostLead)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface)
open _root_.Computational.Proofs.ReductionDsl.SizeBudgetBridge (bits_mul_le)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (
  bindV keyIndStateTy shcrStTy SCS emptyStE stMk scMk stRo scBase
  bits_0 bits_le_add_one bits_eq_log2_succ
  cost_v cost_sBool cost_sIndex onBase_cost initPrin1KeyB_cost_le initPrinB_cost
  corruptB_cost genOpkB_cost testB_cost revealB_cost revealDhB_true_cost
  registerB_cost revealSpkB_cost)
open Computational.Proofs.SignalPqxdh.AtomicLift (
  mapExpr mapComp tlPrimKeyInd embedTy compRename exprRename_cost compRename_cost
  exprRename_size compRename_size mapComp_cost_eleven_mul_le finSidToNatExpr)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (
  avlEmptyE avlMkE avlHeightCap aop dfltB192E dfltDrKeyE)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (
  keyIndCoreFuels keyIndSentinel keyIndSentinel_le dispatchKeyIndQ
  finPairToNatE finTripleToNatE initPayToNatE accPayToNatE
  emptyRoAvlE shcrKindStTy shcrGetRoE shcrRoListAtomicE shcrLiftLegArmK
  shcrInitPrin1KeyLeg shcrCorruptLeg shcrActiveGenSpkLeg shcrGenOpkLeg shcrTestLeg
  shcrRevDhLeg shcrRevSessLeg shcrRegKeyLeg shcrRevSpkLeg
  runAt2 runAt3 runAt4 runAt5 runAt6)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKCost (
  shcrActiveGenSpkLeg_cost_le)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (
  shcr1KeyKindBaseInit shcr1KeyKindInitC)

/-! ## Generic `compRename` & `dispatchKeyIndQ` helpers -/

theorem compRename_queries {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (wQ : I.Tag → Nat) (wS : I.smp.Samp → Nat) :
    ∀ {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (ρ : ∀ {a}, Var Γ a → Var Δ a) (c : Comp pqAtomicOps I Γ t),
      (compRename ρ c).queries wQ wS = c.queries wQ wS
  | _, _, _, _, .ret _ | _, _, _, _, .sample _ _ | _, _, _, _, .query _ _ => rfl
  | _, _, _, ρ, .bind c k | _, _, _, ρ, .ite _ c k | _, _, _, ρ, .caseOpt _ c k
  | _, _, _, ρ, .caseSum _ c k => by
    simp only [compRename, Comp.queries, compRename_queries wQ wS _ c, compRename_queries wQ wS _ k]
  | _, _, _, ρ, .iter _ _ body | _, _, _, ρ, .findM _ _ body | _, _, _, ρ, .anyM _ _ body
  | _, _, _, ρ, .mapM _ _ body | _, _, _, ρ, .consumeFirstM _ _ body _
  | _, _, _, ρ, .foldM _ _ _ body => by
    simp only [compRename, Comp.queries, compRename_queries wQ wS _ body]

theorem dispatchKeyIndQ_queries_le {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} (S : Setup) {Γ : List (Ty pqAtomicSig)} {τ : Ty pqAtomicSig}
    (qE : Expr pqAtomicOps Γ ((pqKeyIndCodec S).Q)) (wQ : I.Tag → Nat) (wS : I.smp.Samp → Nat) (M : Nat)
    (c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14)
    (h1 : c1.queries wQ wS ≤ M) (h2 : c2.queries wQ wS ≤ M) (h3 : c3.queries wQ wS ≤ M)
    (h4 : c4.queries wQ wS ≤ M) (h5 : c5.queries wQ wS ≤ M) (h6 : c6.queries wQ wS ≤ M)
    (h7 : c7.queries wQ wS ≤ M) (h8 : c8.queries wQ wS ≤ M) (h9 : c9.queries wQ wS ≤ M)
    (h10 : c10.queries wQ wS ≤ M) (h11 : c11.queries wQ wS ≤ M) (h12 : c12.queries wQ wS ≤ M)
    (h13 : c13.queries wQ wS ≤ M) (h14 : c14.queries wQ wS ≤ M) :
    (dispatchKeyIndQ S qE c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 :
      Comp pqAtomicOps I Γ τ).queries wQ wS ≤ M := by
  simp only [dispatchKeyIndQ, Comp.queries, compRename_queries]; omega

set_option linter.unusedSimpArgs false in
theorem dispatchKeyIndQ_cost_le {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} (S : Setup) {Γ : List (Ty pqAtomicSig)} {τ : Ty pqAtomicSig}
    (qE : Expr pqAtomicOps Γ ((pqKeyIndCodec S).Q)) (B : Nat)
    (c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14)
    (h1 : c1.cost ≤ B) (h2 : c2.cost ≤ B) (h3 : c3.cost ≤ B) (h4 : c4.cost ≤ B)
    (h5 : c5.cost ≤ B) (h6 : c6.cost ≤ B) (h7 : c7.cost ≤ B) (h8 : c8.cost ≤ B)
    (h9 : c9.cost ≤ B) (h10 : c10.cost ≤ B) (h11 : c11.cost ≤ B) (h12 : c12.cost ≤ B)
    (h13 : c13.cost ≤ B) (h14 : c14.cost ≤ B) :
    (dispatchKeyIndQ S qE c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 :
      Comp pqAtomicOps I Γ τ).cost ≤ qE.cost + B + 26 := by
  simp only [dispatchKeyIndQ, Comp.cost, compRename_cost, Expr.cost, Expr.v0]
  omega

theorem dispatchKeyIndQ_size_eq {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} (S : Setup) {Γ : List (Ty pqAtomicSig)} {τ : Ty pqAtomicSig}
    (qE : Expr pqAtomicOps Γ ((pqKeyIndCodec S).Q))
    (c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14) :
    (dispatchKeyIndQ S qE c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 :
      Comp pqAtomicOps I Γ τ).size =
      qE.size + 25 + c1.size + c2.size + c3.size + c4.size + c5.size + c6.size + c7.size +
        c8.size + c9.size + c10.size + c11.size + c12.size + c13.size + c14.size := by
  simp only [dispatchKeyIndQ, Comp.size, compRename_size, Expr.size, Expr.v0]
  omega

theorem dispatchKeyIndQ_size_le {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (S : Setup) {Γ : List (Ty pqAtomicSig)} {τ : Ty pqAtomicSig}
    (qE : Expr pqAtomicOps Γ ((pqKeyIndCodec S).Q)) {c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14}
    {n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 : Nat}
    (h1 : c1.size ≤ n1) (h2 : c2.size ≤ n2) (h3 : c3.size ≤ n3) (h4 : c4.size ≤ n4) (h5 : c5.size ≤ n5)
    (h6 : c6.size ≤ n6) (h7 : c7.size ≤ n7) (h8 : c8.size ≤ n8) (h9 : c9.size ≤ n9) (h10 : c10.size ≤ n10)
    (h11 : c11.size ≤ n11) (h12 : c12.size ≤ n12) (h13 : c13.size ≤ n13) (h14 : c14.size ≤ n14) :
    (dispatchKeyIndQ S qE c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 : Comp pqAtomicOps I Γ τ).size ≤
      qE.size + n1 + n2 + n3 + n4 + n5 + n6 + n7 + n8 + n9 + n10 + n11 + n12 + n13 + n14 + 40 := by
  rw [dispatchKeyIndQ_size_eq]
  omega

section RunAtHelpers
variable {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
  {Γ : List (Ty pqAtomicSig)} {A B C D E F R : Ty pqAtomicSig}

theorem runAt2_cost (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B) (c : Comp pqAtomicOps I [A, B] R) :
    (runAt2 aE bE c).cost = c.cost + aE.cost + bE.cost + 4 := by
  simp only [runAt2, Comp.cost, exprRename_cost, compRename_cost]; omega

theorem runAt3_cost (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B) (cE : Expr pqAtomicOps Γ C)
    (m : Comp pqAtomicOps I [A, B, C] R) :
    (runAt3 aE bE cE m).cost = m.cost + aE.cost + bE.cost + cE.cost + 6 := by
  simp only [runAt3, Comp.cost, exprRename_cost, compRename_cost]; omega

theorem runAt4_cost (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B) (cE : Expr pqAtomicOps Γ C)
    (dE : Expr pqAtomicOps Γ D) (m : Comp pqAtomicOps I [A, B, C, D] R) :
    (runAt4 aE bE cE dE m).cost = m.cost + aE.cost + bE.cost + cE.cost + dE.cost + 8 := by
  simp only [runAt4, Comp.cost, exprRename_cost, compRename_cost]; omega

theorem runAt5_cost (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B) (cE : Expr pqAtomicOps Γ C)
    (dE : Expr pqAtomicOps Γ D) (eE : Expr pqAtomicOps Γ E) (m : Comp pqAtomicOps I [A, B, C, D, E] R) :
    (runAt5 aE bE cE dE eE m).cost = m.cost + aE.cost + bE.cost + cE.cost + dE.cost + eE.cost + 10 := by
  simp only [runAt5, Comp.cost, exprRename_cost, compRename_cost]; omega

theorem runAt6_cost (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B) (cE : Expr pqAtomicOps Γ C)
    (dE : Expr pqAtomicOps Γ D) (eE : Expr pqAtomicOps Γ E) (fE : Expr pqAtomicOps Γ F)
    (m : Comp pqAtomicOps I [A, B, C, D, E, F] R) :
    (runAt6 aE bE cE dE eE fE m).cost = m.cost + aE.cost + bE.cost + cE.cost + dE.cost + eE.cost + fE.cost + 12 := by
  simp only [runAt6, Comp.cost, exprRename_cost, compRename_cost]; omega

theorem wrapInl_cost (c : Comp pqAtomicOps I Γ A) :
    (Comp.bind c (.ret (.inl .v0 : Expr pqAtomicOps (A :: Γ) (.sum A B)))).cost = c.cost + 4 := by
  simp only [Comp.cost, Expr.cost, Expr.v0]

theorem runAt2_size (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B) (m : Comp pqAtomicOps I [A, B] R) :
    (runAt2 aE bE m).size = m.size + aE.size + bE.size + 4 := by
  simp only [runAt2, Comp.size, exprRename_size, compRename_size]; omega

theorem runAt3_size (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B) (cE : Expr pqAtomicOps Γ C)
    (m : Comp pqAtomicOps I [A, B, C] R) :
    (runAt3 aE bE cE m).size = m.size + aE.size + bE.size + cE.size + 6 := by
  simp only [runAt3, Comp.size, exprRename_size, compRename_size]; omega

theorem runAt4_size (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B) (cE : Expr pqAtomicOps Γ C)
    (dE : Expr pqAtomicOps Γ D) (m : Comp pqAtomicOps I [A, B, C, D] R) :
    (runAt4 aE bE cE dE m).size = m.size + aE.size + bE.size + cE.size + dE.size + 8 := by
  simp only [runAt4, Comp.size, exprRename_size, compRename_size]; omega

theorem runAt5_size (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B) (cE : Expr pqAtomicOps Γ C)
    (dE : Expr pqAtomicOps Γ D) (eE : Expr pqAtomicOps Γ E) (m : Comp pqAtomicOps I [A, B, C, D, E] R) :
    (runAt5 aE bE cE dE eE m).size = m.size + aE.size + bE.size + cE.size + dE.size + eE.size + 10 := by
  simp only [runAt5, Comp.size, exprRename_size, compRename_size]; omega

theorem runAt6_size (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B) (cE : Expr pqAtomicOps Γ C)
    (dE : Expr pqAtomicOps Γ D) (eE : Expr pqAtomicOps Γ E) (fE : Expr pqAtomicOps Γ F)
    (m : Comp pqAtomicOps I [A, B, C, D, E, F] R) :
    (runAt6 aE bE cE dE eE fE m).size = m.size + aE.size + bE.size + cE.size + dE.size + eE.size + fE.size + 12 := by
  simp only [runAt6, Comp.size, exprRename_size, compRename_size]; omega

theorem runAt2_queries {w : I.Tag → ℕ} {ws : I.smp.Samp → ℕ}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B) (c : Comp pqAtomicOps I [A, B] R) :
    (runAt2 aE bE c).queries w ws = c.queries w ws := by simp [runAt2, Comp.queries]

theorem runAt3_queries {w : I.Tag → ℕ} {ws : I.smp.Samp → ℕ}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B) (cE : Expr pqAtomicOps Γ C)
    (m : Comp pqAtomicOps I [A, B, C] R) :
    (runAt3 aE bE cE m).queries w ws = m.queries w ws := by simp [runAt3, Comp.queries]

theorem runAt4_queries {w : I.Tag → ℕ} {ws : I.smp.Samp → ℕ}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B) (cE : Expr pqAtomicOps Γ C)
    (dE : Expr pqAtomicOps Γ D) (m : Comp pqAtomicOps I [A, B, C, D] R) :
    (runAt4 aE bE cE dE m).queries w ws = m.queries w ws := by simp [runAt4, Comp.queries]

theorem runAt5_queries {w : I.Tag → ℕ} {ws : I.smp.Samp → ℕ}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B) (cE : Expr pqAtomicOps Γ C)
    (dE : Expr pqAtomicOps Γ D) (eE : Expr pqAtomicOps Γ E) (m : Comp pqAtomicOps I [A, B, C, D, E] R) :
    (runAt5 aE bE cE dE eE m).queries w ws = m.queries w ws := by simp [runAt5, Comp.queries]

theorem runAt6_queries {w : I.Tag → ℕ} {ws : I.smp.Samp → ℕ}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B) (cE : Expr pqAtomicOps Γ C)
    (dE : Expr pqAtomicOps Γ D) (eE : Expr pqAtomicOps Γ E) (fE : Expr pqAtomicOps Γ F)
    (m : Comp pqAtomicOps I [A, B, C, D, E, F] R) :
    (runAt6 aE bE cE dE eE fE m).queries w ws = m.queries w ws := by simp [runAt6, Comp.queries]

end RunAtHelpers

/-! ## Bit-length and budget arithmetic helpers -/

theorem bits_le_log2_add_one (n : ℕ) : bits n ≤ Nat.log 2 n + 1 := by
  rw [bits_eq_log2_succ]

theorem bits_le_succ_self (n : Nat) : bits n ≤ n + 1 := by
  unfold bits
  have := Nat.log_le_self 2 n
  omega

theorem bits_le_log_dh_succ {n : Nat} {S : Setup} (h : n ≤ S.N_dh) :
    bits n ≤ Nat.log 2 S.N_dh + 1 := by
  rw [bits_eq_log2_succ]
  exact Nat.add_le_add_right (Nat.log_mono_right h) 1

theorem bits_le_two_log_dh_succ {n : Nat} {S : Setup} (h : n ≤ S.N_dh * S.N_dh) :
    bits n ≤ 2 * Nat.log 2 S.N_dh + 2 := by
  have h1 := bits_mono h
  have h2 := bits_mul S.N_dh S.N_dh
  have h3 := bits_eq_log2_succ S.N_dh
  omega

theorem bits_keyIndSentinel_le_split (S : Setup) (b : QueryBudget) :
    bits (keyIndSentinel S b) ≤ Nat.log 2 S.N_dh + bits (min b.q_on b.q_total + 1) + 3 := by
  have hle : keyIndSentinel S b ≤ S.N_dh + (min b.q_on b.q_total + 1) :=
    Nat.le_trans (Nat.min_le_right _ _) (by omega)
  by_cases hdh : S.N_dh = 0
  · have := bits_mono (by omega : keyIndSentinel S b ≤ min b.q_on b.q_total + 1); omega
  · have hpos := Nat.pos_of_ne_zero hdh
    have hm1 := Nat.le_mul_of_pos_right S.N_dh (by omega : 0 < min b.q_on b.q_total + 1)
    have hm2 := Nat.le_mul_of_pos_left (min b.q_on b.q_total + 1) hpos
    have hb1 := bits_mono (Nat.le_trans hle (by rw [Nat.mul_assoc]; omega :
      S.N_dh + (min b.q_on b.q_total + 1) ≤ 2 * S.N_dh * (min b.q_on b.q_total + 1)))
    have hb2 := bits_mul (2 * S.N_dh) (min b.q_on b.q_total + 1)
    have hb3 := bits_mul 2 S.N_dh
    have hb2_val : bits 2 = 2 := by decide
    have hb_dh := bits_eq_log2_succ S.N_dh; omega

theorem bits_keyIndSentinel_le_split_mon (S : Setup) (b : QueryBudget) :
    let f := keyIndCoreFuels S b
    bits (keyIndSentinel S b) ≤ Nat.log 2 S.N_dh + f.M_on + 4 := by
  intro f
  have hSent : keyIndSentinel S b ≤ S.N_dh + f.M_on + 1 := Nat.min_le_right _ _
  have hMono := bits_mono (Nat.le_trans hSent (by
    have := Nat.le_max_left 1 S.N_dh; have := Nat.le_max_right 1 S.N_dh; nlinarith :
    S.N_dh + f.M_on + 1 ≤ max 1 S.N_dh * (f.M_on + 2)))
  have hMul := bits_mul_le (max 1 S.N_dh) (f.M_on + 2)
  have hMaxBits : bits (max 1 S.N_dh) ≤ Nat.log 2 S.N_dh + 1 := by
    by_cases h0 : S.N_dh = 0
    · rw [h0]; decide
    · rw [Nat.max_eq_right (Nat.pos_of_ne_zero h0), bits_eq_log2_succ]
  have hMonBits := bits_le_add_one (f.M_on + 2); omega

theorem bits_keyIndSentinel_le_total (S : Setup) (b : QueryBudget) :
    bits (keyIndSentinel S b) ≤ b.q_total + 2 :=
  (bits_mono (keyIndSentinel_le S b)).trans (bits_le_add_one (b.q_total + 1))

theorem bits_activeSpkCount_le (S : Setup) (q_on : ℕ) :
    bits (activeSpkCount S q_on) ≤ Nat.log 2 S.N_dh + 1 :=
  Nat.le_trans (bits_mono (by unfold activeSpkCount Setup.N_dh; omega)) (bits_le_log2_add_one S.N_dh)

theorem bits_activeSendCount_le (S : Setup) (q_on : ℕ) :
    bits (activeSendCount S q_on) ≤ Nat.log 2 S.N_dh + 1 :=
  Nat.le_trans (bits_mono (by unfold activeSendCount Setup.N_dh; omega)) (bits_le_log2_add_one S.N_dh)

theorem totalCost_join_le {cInit cPre cPost cCod uC cDone cRes cFin Q BInit BArm BRes BFin : ℕ}
    (hU : uC ≤ BArm) (hi : cInit ≤ BInit) (hPre : cPre + cCod ≤ BArm) (hPost : cPost + cCod ≤ BArm)
    (hDone : cDone ≤ BRes) (hRes : cRes ≤ BRes) (hFin : cFin ≤ BFin) :
    cInit + Q * max uC (max cPre cPost + cCod) + max cDone cRes + cFin ≤
      BInit + Q * BArm + BRes + BFin := by
  have hmH : max uC (max cPre cPost + cCod) ≤ BArm := Nat.max_le.mpr ⟨hU, by omega⟩
  have hmCR : max cDone cRes ≤ BRes := Nat.max_le.mpr ⟨hDone, hRes⟩
  have := Nat.mul_le_mul_left Q hmH; omega

theorem total_budget_arith (q M_dh M_sess logDh logSess : Nat) :
    (22 * logDh + 11 * q + 2922) +
      q * (22536 * q + 25100 * M_dh + 23100 * M_sess + 102291) + 10000 ≤
      2 ^ 16 * (q + 1) * (q + 1) +
        2 ^ 15 * (q + 1) * (M_dh + M_sess) +
        2 ^ 10 * (q + 1) * (logDh + logSess) +
        2 ^ 11 * M_dh ^ 2 + 2 ^ 8 * M_dh * M_sess :=
  Nat.le.intro (k := 43000 * q ^ 2 + 28770 * q + 52614 + 7668 * q * M_dh + 32768 * M_dh +
    9668 * q * M_sess + 32768 * M_sess + 1024 * q * logDh + 1002 * logDh +
    1024 * q * logSess + 1024 * logSess + 2048 * M_dh ^ 2 + 256 * M_dh * M_sess) (by ring)

theorem split_arith_kind (q k X F : ℕ) (hk : k ≤ q) (hX : 2 ≤ X) (hF : F ≤ 16 * X) :
    0 + (q * 32 + k * (16 * X - 32)) + F ≤ 32 * (q - k) + 16 * (k + 1) * X := by
  obtain ⟨r, rfl⟩ : ∃ r, q = k + r := ⟨q - k, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d, 16 * X = 32 + d := ⟨16 * X - 32, by omega⟩
  rw [show 16 * X - 32 = d by omega, show k + r - k = r by omega,
    show 16 * (k + 1) * X = (k + 1) * (32 + d) by rw [← hd]; ring]
  nlinarith

theorem stepCostBudget_ge_six_q_total_add_four (S : Setup) (b : QueryBudget) :
    6 * b.q_total + 4 ≤ stepCostBudget S b :=
  le_trans (Nat.le.intro (k := 65536 * b.q_total ^ 2 + 131066 * b.q_total + 65532) (by ring) |>.trans
    (Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _ |>.trans
      (Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _)))))
    (le_stepCostBudget_of_lead_le two_pow_16_le_stepCostLead _ _)

theorem bits_avlHeightCap_le_stepCostBudget (S : Setup) (b : QueryBudget) {k : ℕ}
    (hk : k ≤ 3 * b.q_total + 1) : bits (avlHeightCap k) ≤ bits (stepCostBudget S b) := by
  have hb := bits_le_succ_self k
  exact bits_mono ((by unfold avlHeightCap; omega : _ ≤ 6 * b.q_total + 4).trans
    (stepCostBudget_ge_six_q_total_add_four S b))

/-! ## Payload expression cost and size helpers -/

set_option linter.unusedSimpArgs false in
theorem keyIndPayExprs_cost_le (S : Setup) {A : Ty pqAtomicSig} (N_s N_o : Nat) :
    (aop (.finVal S.N_id) (.v0 : Expr pqAtomicOps [.base (.fin S.N_id), A, (pqKeyIndCodec S).Q] _)).cost ≤ 60 ∧
    (finPairToNatE S.N_id S.N_recv
      (.v0 : Expr pqAtomicOps [.prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)), A, (pqKeyIndCodec S).Q] _)).cost ≤ 60 ∧
    (finTripleToNatE S.N_id S.N_recv S.N_opk
      (.v0 : Expr pqAtomicOps [.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv)) (.base (.fin S.N_opk))),
        A, (pqKeyIndCodec S).Q] _)).cost ≤ 60 ∧
    (finSidToNatExpr S (.v0 : Expr pqAtomicOps (sidT S :: [A, (pqKeyIndCodec S).Q]) _)).cost ≤ 60 ∧
    (initPayToNatE N_s S
      (.v0 : Expr pqAtomicOps [.prod (.base (.fin S.N_id)) (.prod (.base (.fin N_s))
        (bundleT (ℓ := 0) (Pt := Empty))), A, (pqKeyIndCodec S).Q] _)).cost ≤ 60 ∧
    (accPayToNatE N_o S
      (.v0 : Expr pqAtomicOps [.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv))
        (.prod (.base (.fin N_o)) (hdrT (ℓ := 0) (Pt := Empty)))), A, (pqKeyIndCodec S).Q] _)).cost ≤ 60 ∧
    (.v0 : Expr pqAtomicOps [PB 32, A, (pqKeyIndCodec S).Q] (PB 32)).cost ≤ 60 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [finPairToNatE, finTripleToNatE, finSidToNatExpr, initPayToNatE, accPayToNatE,
      aop, Expr.cost, Expr.v0, pqAtomicOps, atomicPureOps, AtomicPureOp.cost]; omega)

set_option linter.unusedSimpArgs false in
theorem keyIndPayExprs_size_le (S : Setup) {A : Ty pqAtomicSig} (N_s N_o : Nat) :
    (aop (.finVal S.N_id) (.v0 : Expr pqAtomicOps [.base (.fin S.N_id), A, (pqKeyIndCodec S).Q] _)).size ≤ 60 ∧
    (finPairToNatE S.N_id S.N_recv
      (.v0 : Expr pqAtomicOps [.prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)), A, (pqKeyIndCodec S).Q] _)).size ≤ 60 ∧
    (finTripleToNatE S.N_id S.N_recv S.N_opk
      (.v0 : Expr pqAtomicOps [.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv)) (.base (.fin S.N_opk))),
        A, (pqKeyIndCodec S).Q] _)).size ≤ 60 ∧
    (finSidToNatExpr S (.v0 : Expr pqAtomicOps (sidT S :: [A, (pqKeyIndCodec S).Q]) _)).size ≤ 60 ∧
    (initPayToNatE N_s S
      (.v0 : Expr pqAtomicOps [.prod (.base (.fin S.N_id)) (.prod (.base (.fin N_s))
        (bundleT (ℓ := 0) (Pt := Empty))), A, (pqKeyIndCodec S).Q] _)).size ≤ 60 ∧
    (accPayToNatE N_o S
      (.v0 : Expr pqAtomicOps [.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv))
        (.prod (.base (.fin N_o)) (hdrT (ℓ := 0) (Pt := Empty)))), A, (pqKeyIndCodec S).Q] _)).size ≤ 60 ∧
    (.v0 : Expr pqAtomicOps [PB 32, A, (pqKeyIndCodec S).Q] (PB 32)).size ≤ 60 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [finPairToNatE, finTripleToNatE, finSidToNatExpr, initPayToNatE, accPayToNatE,
      aop, Expr.size, Expr.v0, pqAtomicOps, atomicPureOps, AtomicPureOp.opSize]; omega)

theorem finSidToNatExpr_v0_cost_le (S : Setup) {Γ : List (Ty pqAtomicSig)} :
    (finSidToNatExpr S (.v0 : Expr pqAtomicOps (sidT S :: Γ) _)).cost ≤ 40 := by
  simp only [finSidToNatExpr, Expr.cost, Expr.v0, pqAtomicOps, atomicPureOps, AtomicPureOp.cost]
  norm_num [Nat.max_def]

/-! ## Shared `Shcr` cost helpers -/

theorem emptyRoAvlE_cost_le {Γ : List (Ty pqAtomicSig)} : (emptyRoAvlE (Γ := Γ)).cost ≤ 320 := by
  simp [emptyRoAvlE, avlEmptyE, avlMkE, dfltB192E, dfltDrKeyE, aop, Expr.cost, bits_0,
    pqAtomicOps, atomicPureOps, AtomicPureOp.cost]

private theorem shcr1KeyKindBaseInit_cost_le_of (S : Setup) (b : QueryBudget) {k : ℕ}
    (hSent : bits (keyIndSentinel S b) ≤ k) (hDh : 2 * Nat.log 2 S.N_dh + 2 ≤ k) :
    (shcr1KeyKindBaseInit S b).cost ≤ 56 + k := by
  have := bits_activeSpkCount_le S b.q_on; have := bits_activeSendCount_le S b.q_on
  dsimp only [shcr1KeyKindBaseInit]; split <;>
    (simp only [bindV, emptyStE, stMk, scMk, cost_sIndex, cost_sBool, cost_v, Comp.cost, Expr.cost, bits_0]; omega)

theorem shcr1KeyKindBaseInit_cost_le_split (S : Setup) (b : QueryBudget) :
    let f := keyIndCoreFuels S b
    (shcr1KeyKindBaseInit S b).cost ≤ 60 + 2 * Nat.log 2 S.N_dh + f.M_on := by
  dsimp only; have := bits_keyIndSentinel_le_split_mon S b
  exact (shcr1KeyKindBaseInit_cost_le_of S b
    (k := 2 * Nat.log 2 S.N_dh + (keyIndCoreFuels S b).M_on + 4) (by omega) (by omega)).trans (by omega)

theorem shcr1KeyKindBaseInit_cost_le_total (S : Setup) (b : QueryBudget) :
    (shcr1KeyKindBaseInit S b).cost ≤ 60 + 2 * Nat.log 2 S.N_dh + b.q_total := by
  have := bits_keyIndSentinel_le_total S b
  exact (shcr1KeyKindBaseInit_cost_le_of S b (k := 2 * Nat.log 2 S.N_dh + b.q_total + 4)
    (by omega) (by omega)).trans (by omega)

private theorem shcr1KeyKindInitC_cost_le_of (S : Setup) (b : QueryBudget) {B : ℕ}
    (hBase : (shcr1KeyKindBaseInit S b).cost ≤ B) : (shcr1KeyKindInitC S b).cost ≤ 340 + 11 * B := by
  have := mapComp_cost_eleven_mul_le tlPrimKeyInd (shcr1KeyKindBaseInit S b)
  have hAvl := emptyRoAvlE_cost_le (Γ := [.prod .unit (embedTy shcrStTy), .prod (PB 1568) (PB 3168)])
  simp only [shcr1KeyKindInitC, Comp.cost, Expr.cost] at hAvl ⊢; omega

theorem shcr1KeyKindInitC_cost_le_split (S : Setup) (b : QueryBudget) :
    let f := keyIndCoreFuels S b
    (shcr1KeyKindInitC S b).cost ≤ 1000 + 22 * Nat.log 2 S.N_dh + 11 * f.M_on :=
  (shcr1KeyKindInitC_cost_le_of S b (shcr1KeyKindBaseInit_cost_le_split S b)).trans (by omega)

theorem shcr1KeyKindInitC_cost_le_total (S : Setup) (b : QueryBudget) :
    (shcr1KeyKindInitC S b).cost ≤ 1000 + 22 * Nat.log 2 S.N_dh + 11 * b.q_total :=
  (shcr1KeyKindInitC_cost_le_of S b (shcr1KeyKindBaseInit_cost_le_total S b)).trans (by omega)

theorem shcrRoListAtomicE_cost_le {Γ : List (Ty pqAtomicSig)} (sE : Expr pqAtomicOps Γ (embedTy shcrStTy)) :
    (shcrRoListAtomicE sE).cost ≤ sE.cost + 20 := by
  simp only [shcrRoListAtomicE, shcrGetRoE, stRo, scBase, exprRename_cost, mapExpr, Expr.cost]; omega

theorem shcrLiftLegArmK_cost_le_of (S : Setup) (K_on : ℕ) {A : Ty pqAtomicSig} {P : Ty pqSig}
    (payE : Expr pqAtomicOps [A, shcrKindStTy, (pqKeyIndCodec S).Q] (embedTy P))
    (leg : Comp pqxdhOps pqPrimIface [shcrStTy, P] SCS)
    (hPay : payE.cost ≤ 40) (hLeg : leg.cost ≤ 8900 + 350 * K_on) :
    (shcrLiftLegArmK S payE leg).cost ≤ 19000 + 750 * K_on := by
  have := mapComp_cost_eleven_mul_le tlPrimKeyInd leg
  simp only [shcrLiftLegArmK, runAt2_cost, Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2]; omega

set_option linter.unusedSimpArgs false in
theorem nonSessionLegs_1Key_cost_le (S : Setup) (K : ℕ) :
    (shcrInitPrin1KeyLeg K).cost ≤ 8900 + 350 * K ∧ (shcrCorruptLeg K).cost ≤ 8900 + 350 * K ∧
    (shcrActiveGenSpkLeg S K).cost ≤ 8900 + 350 * K ∧ (shcrGenOpkLeg K).cost ≤ 8900 + 350 * K ∧
    (shcrTestLeg K).cost ≤ 8900 + 350 * K ∧ (shcrRevDhLeg K).cost ≤ 8900 + 350 * K ∧
    (shcrRevSessLeg K).cost ≤ 8900 + 350 * K ∧ shcrRegKeyLeg.cost ≤ 8900 + 350 * K ∧
    (shcrRevSpkLeg K).cost ≤ 8900 + 350 * K := by
  have h1k := initPrin1KeyB_cost_le K (Γ₁ := [keyIndStateTy, shcrStTy, .nat])
    (Γ₂ := [keyIndStateTy, shcrStTy, .nat]) (Δ := [keyIndStateTy, shcrStTy, .nat]) .zero (.succ (.succ .zero))
  have := shcrActiveGenSpkLeg_cost_le S K
  refine ⟨?_, ?_, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [shcrInitPrin1KeyLeg, shcrCorruptLeg, shcrGenOpkLeg, shcrTestLeg, shcrRevDhLeg,
      shcrRevSessLeg, shcrRegKeyLeg, shcrRevSpkLeg, onBase_cost, initPrinB_cost, corruptB_cost,
      genOpkB_cost, testB_cost, revealDhB_true_cost, revealB_cost, registerB_cost, revealSpkB_cost] at h1k ⊢; omega)

set_option linter.unusedSimpArgs false in
theorem shcrNonSessionArmsK_cost_le (S : Setup) (K : ℕ) :
    (shcrLiftLegArmK S (P := .nat) (aop (.finVal S.N_id) .v0) (shcrInitPrin1KeyLeg K)).cost ≤ 19000 + 750 * K ∧
    (shcrLiftLegArmK S (P := .nat) (aop (.finVal S.N_id) .v0) (shcrCorruptLeg K)).cost ≤ 19000 + 750 * K ∧
    (shcrLiftLegArmK S (P := .prod .nat .nat) (finPairToNatE S.N_id S.N_recv .v0) (shcrActiveGenSpkLeg S K)).cost ≤ 19000 + 750 * K ∧
    (shcrLiftLegArmK S (P := .prod .nat (.prod .nat .nat)) (finTripleToNatE S.N_id S.N_recv S.N_opk .v0) (shcrGenOpkLeg K)).cost ≤ 19000 + 750 * K ∧
    (shcrLiftLegArmK S (P := _root_.SignalPqxdh.LegacyCosted.sidT) (finSidToNatExpr S .v0) (shcrTestLeg K)).cost ≤ 19000 + 750 * K ∧
    (shcrLiftLegArmK S (A := .unit) (P := .unit) .unit (shcrRevDhLeg K)).cost ≤ 19000 + 750 * K ∧
    (shcrLiftLegArmK S (P := _root_.SignalPqxdh.LegacyCosted.sidT) (finSidToNatExpr S .v0) (shcrRevSessLeg K)).cost ≤ 19000 + 750 * K ∧
    (shcrLiftLegArmK S (P := _root_.SignalPqxdh.LegacyCosted.B 32) .v0 shcrRegKeyLeg).cost ≤ 19000 + 750 * K ∧
    (shcrLiftLegArmK S (P := .prod .nat .nat) (finPairToNatE S.N_id S.N_recv .v0) (shcrRevSpkLeg K)).cost ≤ 19000 + 750 * K := by
  rcases nonSessionLegs_1Key_cost_le S K with ⟨hL1, hL2, hL3, hL4, hL9, hL11, hL12, hL13, hL14⟩
  refine ⟨shcrLiftLegArmK_cost_le_of S K _ _ ?_ hL1, shcrLiftLegArmK_cost_le_of S K _ _ ?_ hL2,
    shcrLiftLegArmK_cost_le_of S K _ _ ?_ hL3, shcrLiftLegArmK_cost_le_of S K _ _ ?_ hL4,
    shcrLiftLegArmK_cost_le_of S K _ _ (finSidToNatExpr_v0_cost_le S) hL9,
    shcrLiftLegArmK_cost_le_of S K _ _ ?_ hL11,
    shcrLiftLegArmK_cost_le_of S K _ _ (finSidToNatExpr_v0_cost_le S) hL12,
    shcrLiftLegArmK_cost_le_of S K _ _ ?_ hL13, shcrLiftLegArmK_cost_le_of S K _ _ ?_ hL14⟩ <;>
    (simp only [finPairToNatE, finTripleToNatE, aop, Expr.cost, Expr.v0,
      pqAtomicOps, atomicPureOps, AtomicPureOp.cost]; omega)

end

end Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindBoundsCommon
