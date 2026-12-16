/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Pqxdh.Security.BoundsNative
public import Computational.Proofs.WordRAM.Form1.GenOKCAt -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH -- proof-setup: allow-public-import
import ProofLib.Solvers
import Computational.Proofs.WordRAM.Form1.KindDispatchKeyInd
import Computational.Proofs.WordRAM.Form1.SigHKindHalts
import Computational.Proofs.WordRAM.Form1.GdhHgKindTagCap
import Computational.Proofs.ReductionDsl.SizeBudgetBridge
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndSigKemBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeySigBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndGapDhProofsBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhProofs
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigBoundsCost
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindGapDhBoundsArms
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindShcrBoundsH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKHCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostCpaH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostShcrH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostShcrPostH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapHCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostRo
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHCostOn
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHCost
import Computational.Proofs.LegacySpec.Pqxdh.Security.CostedBudgets

/-!
# Per-Kind `costAtS` Split-Cost Certificates for the 10 Hoisted PQXDH Reductions (`PqCanonSplitCosts`)

Untrusted proof module (`std3` axioms only). Exports `SplitCost1Cert` and `SplitCost2Cert` together
with concrete `(cFix, cOn, cOff)` split-cost certificates at `stepCostBudgetSplitRAM S b b.q_ro`
(`KeyInd`) and `stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)` (`Auth`) for all 10 hoisted ("H")
PQXDH `ReductionDsl` programs.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSplitCosts

open OracleSpec
open _root_.ReductionDsl (Ty Expr Comp Var Iface GameCodec CostedReduction
  TwoStageCostedReduction pqAtomicSig pqAtomicOps pqPrimIface pqKeyIndCodec PB bits
  bits_mono bits_mul)
open _root_.SignalPqxdh (Setup QueryBudget KeyIndQuery AuthQuery
  activeIdCount activeSpkCount activeOpkCount activeSendCount activeSendOpkCount)
open _root_.SignalPqxdh.Costed (authCodec)
open _root_.SignalPqxdh.Security (keyIndQueryKind keyIndKindCounts authQueryKind authKindCounts
  stepCostBudgetSplit stepCostBudgetSplitRAM le_stepCostBudgetSplit_of_lead_le
  two_pow_16_le_stepCostLead stepCostLead_floor_le)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS costAtS_le_cost DispatchesToS
  costAtS_le_arm_cost_of_dispatchesToS)
open Computational.Proofs.WordRAM.Form1.KindDispatchKeyInd (dispatchKeyIndQ_ro_costAtS_le)
open Computational.Proofs.WordRAM.Form1.SigHKindHalts (sigHArmBound sigHArmBound_zero
  sigHArmBound_one_le sig1KeyKindHandleCH_costAtS_le)
open Computational.Proofs.WordRAM.Form1.GdhHgKindTagCap (gdhHArmBound gdhHArmBound_zero
  gdhHArmBound_one_le gdh1KeyKindHandleCH_costAtS_le)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
  (sigKeyInd1KeyKindAtomicProgH fgKeyInd1KeyGapDhKindAtomicProgH shcrKeyInd1KeyKindAtomicProgH
   shcr1KeyKindHandlePreCH shcr1KeyKindHandlePostCH shcr1KeyKindResumeCH gdh1KeyKindFinishCH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH
  (a1s2KindProgH a1g2KindProgH a1s2KindHandleH a1g2KindHandleH
   a1sArm_genSPKH a1gArm_genSPKH a1sArm_sendH a1gArm_sendH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (shcrAuth1KeyKindProgH prfCk1KeyKindProgH prfMsgKeys1KeyKindProgH prfHmac1KeyKindProgH
   aeadCpa1KeyKindProgH)

/-! ## 1. Split-cost certificate structures -/

/-- One-stage per-query-kind (`Fin 2`: `0` = online, `1` = offline RO) `costAtS` certificate
bounded by `cSplit`. -/
structure SplitCost1Cert {κ : Type} {G : OracleSpec κ} {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}
    (R : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out)
    (kind : G.Domain → Fin 2) (counts : Fin 2 → ℕ) (cSplit : ℕ) where
  cFix : ℕ
  cOn : ℕ
  cOff : ℕ
  fix_le : R.init.cost + R.finish.cost ≤ cFix
  on_le : ∀ (st : R.σ.denote) (t : G.Domain), kind t = 0 →
    costAtS R.handle (.cons st (.cons (Cd.qenc t) .nil)) ≤ cOn
  off_le : ∀ (st : R.σ.denote) (t : G.Domain), kind t = 1 →
    costAtS R.handle (.cons st (.cons (Cd.qenc t) .nil)) ≤ cOff
  split_le : cFix + counts 0 * cOn + counts 1 * cOff ≤ cSplit

/-- Two-stage per-query-kind (`Fin 2`: `0` = online, `1` = offline RO) `costAtS` certificate
bounded by `cSplit`. -/
structure SplitCost2Cert {κ : Type} {G : OracleSpec κ} {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}
    (R : TwoStageCostedReduction pqAtomicOps I G Cd rIn aIn aOut ch rIn2 out)
    (kind : G.Domain → Fin 2) (counts : Fin 2 → ℕ) (cSplit : ℕ) where
  cFix : ℕ
  cOn : ℕ
  cOff : ℕ
  fix_le : R.init.cost + R.chDone.cost + R.resume.cost + R.finish.cost ≤ cFix
  pre_on_le : ∀ (st : R.σ.denote) (t : G.Domain), kind t = 0 →
    costAtS R.handlePre (.cons st (.cons (Cd.qenc t) .nil)) ≤ cOn
  post_on_le : ∀ (st : R.σ.denote) (t : G.Domain), kind t = 0 →
    costAtS R.handlePost (.cons st (.cons (Cd.qenc t) .nil)) ≤ cOn
  pre_off_le : ∀ (st : R.σ.denote) (t : G.Domain), kind t = 1 →
    costAtS R.handlePre (.cons st (.cons (Cd.qenc t) .nil)) ≤ cOff
  post_off_le : ∀ (st : R.σ.denote) (t : G.Domain), kind t = 1 →
    costAtS R.handlePost (.cons st (.cons (Cd.qenc t) .nil)) ≤ cOff
  split_le : cFix + counts 0 * cOn + counts 1 * cOff ≤ cSplit

private theorem stepCostBudgetSplit_eq_RAM (S : Setup) (b : QueryBudget) (q_off : ℕ) :
    stepCostBudgetSplit S b q_off = stepCostBudgetSplitRAM S b q_off := rfl

private theorem bits_le_succ_self (n : ℕ) : bits n ≤ n + 1 := by
  unfold bits; have := Nat.log_le_self 2 n; bound_solve

/-! ## 2. `KeyInd` `sig` and `gdh` (`sigKeyInd1KeyKindAtomicProgH`, `fgKeyInd1KeyGapDhKindAtomicProgH`) -/

section KeyIndSigGdh

open _root_.SignalPqxdh.LegacyCosted (pqxdhOps B)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (Ext PT v letV bindV s1Mk s1Prim emptySimE
  smMk emptyStE stMk paMk paramsTy bernoulliRatioGdhC chooseArm2C sBool sIndex
  bits_0 bits_1 bits_2 bits_3 bits_eq_log2_succ s1Prim_costUB)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh (bindV_costUB gPrim_costUB
  sIndex_costUB sBool_costUB v_costUB)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (liftGdhComp_cost)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiSigDdh tlSigDdhKeyInd embedTy
  mapComp_cost_eleven_mul_le compRename_cost exprRename_cost)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (activeSigBudget
  fgActiveTotalIndexCount sig1KeyActiveStTy gdh1KeyActiveStateTy)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (sig1KeyKindBaseInit
  sig1KeyKindInitC sig1KeyKindFinishC initParams1KeyKindC gdh1KeyKindBaseInit gdh1KeyKindInitC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (keyIndSentinel
  runAt2)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK
  (keyIndKFuelsOfBudget gdhLift1Key emptyFgShadowE)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHCost
  (gdhFinishKH_atomic_cost_le)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigBoundsCost
  (sigOnlineArmBudget)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindGapDhBoundsArms
  (gdhOnlineArmBudget)

private theorem bits_le_log_dh_succ {n : ℕ} {S : Setup} (h : n ≤ S.N_dh) :
    bits n ≤ Nat.log 2 S.N_dh + 1 := by
  rw [bits_eq_log2_succ]; exact Nat.add_le_add_right (Nat.log_mono_right h) 1

private theorem bits_le_two_log_dh_succ {n : ℕ} {S : Setup} (h : n ≤ S.N_dh * S.N_dh) :
    bits n ≤ 2 * Nat.log 2 S.N_dh + 2 := by
  have h1 := bits_mono h
  have h2 := bits_mul S.N_dh S.N_dh
  have h3 := bits_eq_log2_succ S.N_dh
  bound_solve

private theorem bits_keyIndSentinel_le_split (S : Setup) (b : QueryBudget) :
    bits (keyIndSentinel S b) ≤ Nat.log 2 S.N_dh + bits (min b.q_on b.q_total + 1) + 3 := by
  have hle : keyIndSentinel S b ≤ S.N_dh + (min b.q_on b.q_total + 1) := by
    unfold keyIndSentinel; bound_solve
  by_cases hdh : S.N_dh = 0
  · have hb := bits_mono (by bound_solve : keyIndSentinel S b ≤ min b.q_on b.q_total + 1)
    bound_solve
  · have hpos : 1 ≤ S.N_dh := Nat.pos_of_ne_zero hdh
    have hprod : S.N_dh + (min b.q_on b.q_total + 1) ≤
        2 * S.N_dh * (min b.q_on b.q_total + 1) := by
      have h1 : S.N_dh ≤ S.N_dh * (min b.q_on b.q_total + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      have h2 : min b.q_on b.q_total + 1 ≤ S.N_dh * (min b.q_on b.q_total + 1) :=
        Nat.le_mul_of_pos_left _ hpos
      have he : 2 * S.N_dh * (min b.q_on b.q_total + 1) =
          S.N_dh * (min b.q_on b.q_total + 1) + S.N_dh * (min b.q_on b.q_total + 1) := by
        nat_ring
      bound_solve
    have hb1 := bits_mono (hle.trans hprod)
    have hb2 := bits_mul (2 * S.N_dh) (min b.q_on b.q_total + 1)
    have hb3 := bits_mul 2 S.N_dh
    have hb2_val : bits 2 = 2 := by decide
    have hb_dh := bits_eq_log2_succ S.N_dh
    bound_solve

private theorem sig1KeyKindInitC_cost_le_split (S : Setup) (b : QueryBudget) :
    (sig1KeyKindInitC S b).cost ≤
      22 * Nat.log 2 S.N_dh + 11 * bits (min b.q_on b.q_total + 1) + 2900 := by
  have hBase : (sig1KeyKindBaseInit S b).cost ≤
      2 * Nat.log 2 S.N_dh + bits (min b.q_on b.q_total + 1) + 80 := by
    refine (sig1KeyKindBaseInit S b).cost_le_costUB.trans ?_
    have b1 := bits_le_log_dh_succ (S := S) (n := activeIdCount S b.q_on) (by
      unfold activeIdCount Setup.N_dh; bound_solve)
    have b2 := bits_le_log_dh_succ (S := S) (n := activeSigBudget S b) (by
      unfold activeSigBudget Setup.N_dh; bound_solve)
    have b3 := bits_keyIndSentinel_le_split S b
    unfold sig1KeyKindBaseInit
    by_cases h0 : activeIdCount S b.q_on = 0 <;>
      (simp only [h0, ↓reduceIte, s1Mk, emptySimE, smMk, emptyStE, stMk,
        bindV_costUB, s1Prim_costUB, sIndex_costUB, sBool_costUB, v_costUB,
        Comp.costUB, Expr.costUB, bits_0]
       bound_solve)
  have hMap := mapComp_cost_eleven_mul_le tlSigDdhKeyInd (sig1KeyKindBaseInit S b)
  have hTail : (Expr.pair (Expr.fst (Expr.var
      (Γ := [embedTy (.prod .unit sig1KeyActiveStTy), PB 32]) .zero))
      (Expr.pair (Expr.snd (Expr.var .zero)) emptyFgShadowE)).cost ≤ 2000 := by decide
  unfold sig1KeyKindInitC; simp only [Comp.cost]; bound_solve

private theorem sig1KeyKindFinishC_cost_le : sig1KeyKindFinishC.cost ≤ 10000 := by decide

/-- Concrete split-cost certificate for `sigKeyInd1KeyKindAtomicProgH` (`KeyInd.sig`). -/
@[expose] def sigKeyInd1KeyKindAtomicProgH_splitCert (S : Setup) (b : QueryBudget) :
    SplitCost1Cert (sigKeyInd1KeyKindAtomicProgH S b) keyIndQueryKind (keyIndKindCounts b)
      (stepCostBudgetSplitRAM S b b.q_ro) :=
  let M_on := min b.q_on b.q_total
  let M_off := min b.q_ro b.q_total
  let M_dh := min M_on S.N_dh
  let M_sess := min M_on S.N_sess_tot
  let bAvl := bits (M_off + 2 * M_on + 1)
  { cFix := (22 * Nat.log 2 S.N_dh + 11 * M_on + 2922) + 10000
    cOn := 1336 * M_off + 22536 * M_on + 25100 * M_dh + 23100 * M_sess + 102226
    cOff := 4420 * bAvl + 1345 * M_on + 8820
    fix_le := by
      have hI := sig1KeyKindInitC_cost_le_split S b
      have hbOn := bits_le_succ_self (M_on + 1)
      have hFin := sig1KeyKindFinishC_cost_le
      dsimp only [sigKeyInd1KeyKindAtomicProgH, M_on] at hbOn ⊢; bound_solve
    on_le := fun st t ht => by
      have h := sig1KeyKindHandleCH_costAtS_le S b st t
      rw [ht, sigHArmBound_zero] at h
      have hkFg : (keyIndKFuelsOfBudget S b).kFg ≤ M_on + M_off := Nat.min_le_right _ _
      dsimp only [sigKeyInd1KeyKindAtomicProgH]
      refine h.trans ?_
      dsimp only [sigOnlineArmBudget, keyIndKFuelsOfBudget, M_on, M_off, M_dh, M_sess] at hkFg ⊢
      bound_solve
    off_le := fun st t ht => by
      have h := sig1KeyKindHandleCH_costAtS_le S b st t
      rw [ht] at h
      dsimp only [sigKeyInd1KeyKindAtomicProgH]
      refine h.trans ((sigHArmBound_one_le S b).trans ?_)
      dsimp only [keyIndKFuelsOfBudget, bAvl, M_off, M_on]; bound_solve
    split_le := by
      rw [← stepCostBudgetSplit_eq_RAM]
      refine le_trans ?_ (le_stepCostBudgetSplit_of_lead_le two_pow_16_le_stepCostLead S b b.q_ro)
      set logDh := Nat.log 2 S.N_dh; set logSess := Nat.log 2 S.N_sess_tot
      change ((22 * logDh + 11 * M_on + 2922) + 10000) +
          M_on * (1336 * M_off + 22536 * M_on + 25100 * M_dh + 23100 * M_sess + 102226) +
          M_off * (4420 * bAvl + 1345 * M_on + 8820) ≤
        2 ^ 16 * (M_on + 1) * (M_on + 1) + 2 ^ 15 * (M_on + 1) * (M_dh + M_sess) +
          2 ^ 10 * (M_on + M_off + 1) * (logDh + logSess) +
          2 ^ 13 * (M_off + M_on) * (bAvl + 4) + 2 ^ 13 * M_off * M_on +
          2 ^ 11 * M_dh ^ 2 + 2 ^ 8 * M_dh * M_sess
      exact Nat.le.intro (k := 43000 * M_on ^ 2 + 61603 * M_on + 52614 +
        7668 * M_on * M_dh + 32768 * M_dh + 9668 * M_on * M_sess + 32768 * M_sess +
        1024 * M_on * logDh + 1024 * M_off * logDh + 1002 * logDh +
        1024 * M_on * logSess + 1024 * M_off * logSess + 1024 * logSess +
        3772 * M_off * bAvl + 8192 * M_on * bAvl + 23948 * M_off +
        5511 * M_off * M_on + 2048 * M_dh ^ 2 + 256 * M_dh * M_sess) (by nat_ring) }

private theorem act_chooseArm2C_cost_le {Γ₁ Δ : List PT} [Ext Γ₁ Δ] {τ : PT}
    (w1 w2 : ℕ)
    (c1 c2 : ∀ {Δ' : List PT} [Ext Γ₁ Δ'],
      Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqGapDhIface Δ' τ)
    (B_c : ℕ)
    (hc1 : ∀ {Δ' : List PT} [Ext Γ₁ Δ'], (c1 (Δ' := Δ')).cost ≤ B_c)
    (hc2 : ∀ {Δ' : List PT} [Ext Γ₁ Δ'], (c2 (Δ' := Δ')).cost ≤ B_c) :
    (chooseArm2C (Γ₁ := Γ₁) (Δ := Δ) w1 w2 c1 c2).cost ≤ 3 * bits (w1 + w2) + B_c + 30 := by
  have hBern : (bernoulliRatioGdhC (Δ := Δ) w1 w2).cost ≤ 3 * bits (w1 + w2) + 25 := by
    refine (bernoulliRatioGdhC (Δ := Δ) w1 w2).cost_le_costUB.trans ?_
    have ha := bits_mono (Nat.le_add_right w1 w2)
    have hb := bits_mono (Nat.le_add_left w2 w1)
    unfold bernoulliRatioGdhC
    split_ifs <;> simp only [bindV_costUB, gPrim_costUB, sIndex_costUB, v_costUB,
      Comp.costUB, Expr.costUB, bits_1] <;> bound_solve
  unfold chooseArm2C
  split_ifs
  · exact (hc2 (Δ' := Δ)).trans (by bound_solve)
  · exact (hc1 (Δ' := Δ)).trans (by bound_solve)
  · have h1 := hc1 (Δ' := .bool :: Δ); have h2 := hc2 (Δ' := .bool :: Δ)
    simp only [bindV, v, Comp.cost, Expr.cost]; bound_solve

private theorem gdh1KeyKindInitC_cost_le_split (S : Setup) (b : QueryBudget) :
    (gdh1KeyKindInitC S b).cost ≤
      63 * Nat.log 2 S.N_dh + 12 * bits (min b.q_on b.q_total + 1) + 2000 := by
  have hP : ∀ {Γ₁ Δ : List PT} [Ext Γ₁ Δ] (uv : Var Γ₁ (.prod (B 32) (B 32))),
      (initParams1KeyKindC S b (Δ := Δ) uv).cost ≤
        20 * Nat.log 2 S.N_dh + 4 * bits (min b.q_on b.q_total + 1) + 200 := by
    intro Γ₁ Δ _ uv
    have hId : activeIdCount S b.q_on ≤ S.N_id := Nat.min_le_right _ _
    have hSpk : activeSpkCount S b.q_on ≤ S.N_spk_tot := Nat.min_le_right _ _
    have hOpk : activeOpkCount S b.q_on ≤ S.N_opk_tot := Nat.min_le_right _ _
    have hSend : activeSendCount S b.q_on ≤ S.N_send_tot := Nat.min_le_right _ _
    have hSendO : activeSendOpkCount S b.q_on ≤ S.N_send_opk_tot := Nat.min_le_right _ _
    have hd : S.N_dh = S.N_id + S.N_spk_tot + S.N_opk_tot + S.N_send_tot := rfl
    have hd2 : S.N_send_tot = S.N_send_opk_tot + S.N_send_no_opk_tot := rfl
    have bId := bits_le_log_dh_succ (S := S) (by bound_solve : activeIdCount S b.q_on ≤ S.N_dh)
    have bSpk := bits_le_log_dh_succ (S := S) (by bound_solve : activeSpkCount S b.q_on ≤ S.N_dh)
    have bOpk := bits_le_log_dh_succ (S := S) (by bound_solve : activeOpkCount S b.q_on ≤ S.N_dh)
    have bSend := bits_le_log_dh_succ (S := S) (by bound_solve : activeSendCount S b.q_on ≤ S.N_dh)
    have bSendO := bits_le_log_dh_succ (S := S)
      (by bound_solve : activeSendOpkCount S b.q_on ≤ S.N_dh)
    have bUnr := bits_keyIndSentinel_le_split S b
    have hmA : activeIdCount S b.q_on * activeSpkCount S b.q_on ≤ S.N_id * S.N_spk_tot := by
      bound_solve
    have hmC : activeSendCount S b.q_on * activeSpkCount S b.q_on ≤ S.N_send_tot * S.N_spk_tot := by
      bound_solve
    have hmB : activeSendCount S b.q_on * activeIdCount S b.q_on ≤ S.N_send_tot * S.N_id := by
      bound_solve
    have hmD : activeSendOpkCount S b.q_on * activeOpkCount S b.q_on ≤
        S.N_send_opk_tot * S.N_opk_tot := by bound_solve
    have hSumSq : S.N_id * S.N_spk_tot + S.N_send_tot * S.N_spk_tot +
        S.N_send_tot * S.N_id + S.N_send_opk_tot * S.N_opk_tot ≤ S.N_dh * S.N_dh := by nlinarith
    have bAC := bits_le_two_log_dh_succ (S := S) (by
      bound_solve : activeIdCount S b.q_on * activeSpkCount S b.q_on +
        activeSendCount S b.q_on * activeSpkCount S b.q_on ≤ S.N_dh * S.N_dh)
    have bBD := bits_le_two_log_dh_succ (S := S) (by
      bound_solve : activeSendCount S b.q_on * activeIdCount S b.q_on +
        activeSendOpkCount S b.q_on * activeOpkCount S b.q_on ≤ S.N_dh * S.N_dh)
    have bAll := bits_le_two_log_dh_succ (S := S) (by
      bound_solve :
        (activeIdCount S b.q_on * activeSpkCount S b.q_on +
          activeSendCount S b.q_on * activeSpkCount S b.q_on) +
        (activeSendCount S b.q_on * activeIdCount S b.q_on +
          activeSendOpkCount S b.q_on * activeOpkCount S b.q_on) ≤ S.N_dh * S.N_dh)
    let Bleaf := 4 * Nat.log 2 S.N_dh + 2 * bits (min b.q_on b.q_total + 1) + 80
    unfold initParams1KeyKindC; dsimp only
    by_cases h0 : fgActiveTotalIndexCount S b.q_on = 0
    · simp only [h0, ↓reduceIte]
      refine (Comp.cost_le_costUB _).trans ?_
      simp only [paMk, v_costUB, Comp.costUB, Expr.costUB, bits_0]; bound_solve
    · simp only [h0, ↓reduceIte]
      let Bmid := 10 * Nat.log 2 S.N_dh + 2 * bits (min b.q_on b.q_total + 1) + 116
      refine (act_chooseArm2C_cost_le (Γ₁ := Γ₁) (Δ := Δ) _ _ _ _ Bmid ?_ ?_).trans
        (by dsimp [Bmid]; bound_solve) <;>
      · intro Δ' _
        refine (act_chooseArm2C_cost_le (Γ₁ := Γ₁) (Δ := Δ') _ _ _ _ Bleaf ?_ ?_).trans
          (by dsimp [Bleaf, Bmid]; bound_solve) <;>
        · intro Δ'' _
          refine (Comp.cost_le_costUB _).trans ?_
          split_ifs <;> (simp only [paMk, bindV_costUB, gPrim_costUB, sIndex_costUB, v_costUB,
            Comp.costUB, Expr.costUB, bits_0, bits_1, bits_2, bits_3]; dsimp [Bleaf]; bound_solve)
  have hBase : (gdh1KeyKindBaseInit S b).cost ≤
      21 * Nat.log 2 S.N_dh + 4 * bits (min b.q_on b.q_total + 1) + 260 := by
    have hP0 := hP (Γ₁ := .prod (B 32) (B 32) :: [.prod (B 32) (B 32)])
      (Δ := .prod (B 32) (B 32) :: [.prod (B 32) (B 32)]) .zero
    have bSb := bits_le_log_dh_succ (S := S) (n := activeSigBudget S b) (by
      unfold activeSigBudget Setup.N_dh; bound_solve)
    have hsB : (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.gPrim
        (sBool (Γ := paramsTy :: .prod (B 32) (B 32) :: [.prod (B 32) (B 32)]))).cost ≤ 4 :=
      (Comp.cost_le_costUB _).trans (by simp [sBool_costUB])
    unfold gdh1KeyKindBaseInit
    simp only [letV, bindV, liftGdhComp_cost, emptySimE, smMk, emptyStE, stMk,
      v, Comp.cost, Expr.cost, bits_0]
    bound_solve
  have hMap := mapComp_cost_eleven_mul_le tlSigDdhKeyInd (gdh1KeyKindBaseInit S b)
  have hTail : (Expr.pair (Expr.fst (Expr.var
      (Γ := [embedTy (.prod .unit gdh1KeyActiveStateTy), .prod (PB 32) (PB 32)]) .zero))
      (Expr.pair (Expr.snd (Expr.var .zero)) emptyFgShadowE)).cost ≤ 1200 := by decide
  unfold gdh1KeyKindInitC; simp only [Comp.cost]; bound_solve

/-- Concrete split-cost certificate for `fgKeyInd1KeyGapDhKindAtomicProgH` (`KeyInd.gdh`). -/
@[expose] def fgKeyInd1KeyGapDhKindAtomicProgH_splitCert (S : Setup) (b : QueryBudget) :
    SplitCost1Cert (fgKeyInd1KeyGapDhKindAtomicProgH S b) keyIndQueryKind (keyIndKindCounts b)
      (stepCostBudgetSplitRAM S b b.q_ro) :=
  let M_on := min b.q_on b.q_total
  let M_off := min b.q_ro b.q_total
  let M_dh := min M_on S.N_dh
  let M_sess := min M_on S.N_sess_tot
  let bAvl := bits (M_off + 2 * M_on + 1)
  let logDh := Nat.log 2 S.N_dh
  { cFix := (63 * logDh + 12 * M_on + 2024) +
      (207 * M_dh ^ 2 + 207 * M_on * M_dh + 198 * M_dh * M_sess +
        1269 * M_dh + 789 * M_sess + 6396 * M_off + 1255)
    cOn := 1336 * M_off + 13836 * M_on + 25500 * M_dh + 23500 * M_sess + 102026
    cOff := 4420 * bAvl + 1345 * M_on + 8726
    fix_le := by
      have hbOn1 := bits_le_succ_self (M_on + 1)
      have hInit := gdh1KeyKindInitC_cost_le_split S b
      have hF := gdhFinishKH_atomic_cost_le gdhLift1Key S (keyIndKFuelsOfBudget S b)
      dsimp only [fgKeyInd1KeyGapDhKindAtomicProgH, gdh1KeyKindFinishCH, runAt2]
      simp only [Comp.cost, compRename_cost, exprRename_cost, Expr.cost, Expr.v0, Expr.v1]
      dsimp only [keyIndKFuelsOfBudget, M_on, M_off, M_dh, M_sess, logDh] at hbOn1 hF ⊢
      bound_solve
    on_le := fun st t ht => by
      have h := gdh1KeyKindHandleCH_costAtS_le S b st t
      rw [ht, gdhHArmBound_zero] at h
      have hkFg : (keyIndKFuelsOfBudget S b).kFg ≤ M_on + M_off := Nat.min_le_right _ _
      dsimp only [fgKeyInd1KeyGapDhKindAtomicProgH]
      refine h.trans ?_
      dsimp only [gdhOnlineArmBudget, keyIndKFuelsOfBudget, M_on, M_off, M_dh, M_sess] at hkFg ⊢
      bound_solve
    off_le := fun st t ht => by
      have h := gdh1KeyKindHandleCH_costAtS_le S b st t
      rw [ht] at h
      dsimp only [fgKeyInd1KeyGapDhKindAtomicProgH]
      refine h.trans ((gdhHArmBound_one_le S b).trans ?_)
      dsimp only [keyIndKFuelsOfBudget, bAvl, M_off, M_on]; bound_solve
    split_le := by
      rw [← stepCostBudgetSplit_eq_RAM]
      refine le_trans ?_ (le_stepCostBudgetSplit_of_lead_le two_pow_16_le_stepCostLead S b b.q_ro)
      set logSess := Nat.log 2 S.N_sess_tot
      change ((63 * logDh + 12 * M_on + 2024) +
          (207 * M_dh ^ 2 + 207 * M_on * M_dh + 198 * M_dh * M_sess +
            1269 * M_dh + 789 * M_sess + 6396 * M_off + 1255)) +
        M_on * (1336 * M_off + 13836 * M_on + 25500 * M_dh + 23500 * M_sess + 102026) +
        M_off * (4420 * bAvl + 1345 * M_on + 8726) ≤
        2 ^ 16 * (M_on + 1) * (M_on + 1) + 2 ^ 15 * (M_on + 1) * (M_dh + M_sess) +
          2 ^ 10 * (M_on + M_off + 1) * (logDh + logSess) +
          2 ^ 13 * (M_off + M_on) * (bAvl + 4) + 2 ^ 13 * M_off * M_on +
          2 ^ 11 * M_dh ^ 2 + 2 ^ 8 * M_dh * M_sess
      exact Nat.le.intro (k :=
        51700 * M_on ^ 2 + 61802 * M_on + 62257 +
        7061 * M_on * M_dh + 31499 * M_dh + 9268 * M_on * M_sess + 31979 * M_sess +
        1024 * M_on * logDh + 1024 * M_off * logDh + 961 * logDh +
        1024 * M_on * logSess + 1024 * M_off * logSess + 1024 * logSess +
        3772 * M_off * bAvl + 8192 * M_on * bAvl + 17646 * M_off +
        5511 * M_off * M_on + 1841 * M_dh ^ 2 + 58 * M_dh * M_sess) (by nat_ring) }

end KeyIndSigGdh

/-! ## 3. `KeyInd` `shcr` (`shcrKeyInd1KeyKindAtomicProgH`) -/

section KeyIndShcr

open Computational.Proofs.ReductionDsl.SizeBudgetBridge (bits_mul_le)
open Computational.Proofs.SignalPqxdh.AtomicLift (tlPrimKeyInd embedTy finSidToNatExpr
  exprRename_cost compRename_cost mapExpr mapComp mapComp_cost_eleven_mul_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs
  (aop avlEmptyE dfltB192E dfltDrKeyE)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (PT accQTy initQTy shcrStTy pauseTy
  keyIndStateTy SCS bindV emptyStE stMk scMk stRo scBase tryPauseC onBase
  initPrin1KeyB initPrinB corruptB genOpkB testB revealB revealDhB registerB revealSpkB
  bits_0 bits_1 bits_le_add_one bits_eq_log2_succ cost_v cost_sBool cost_sIndex onBase_cost
  initPrin1KeyB_cost_le initPrinB_cost corruptB_cost genOpkB_cost testB_cost revealB_cost
  revealDhB_true_cost registerB_cost revealSpkB_cost)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK
  (KeyIndCoreFuels keyIndCoreFuels keyIndSentinel shcrKindStTy emptyRoAvlE roShadowQueryC
   shcrGetRoE shcrInitMidTy shcrAccMidTy shcrResumePreRoC shcrInitPrin1KeyLeg shcrCorruptLeg
   shcrActiveGenSpkLeg shcrGenOpkLeg shcrTestLeg shcrRevDhLeg shcrRevSessLeg shcrRegKeyLeg
   shcrRevSpkLeg atomicRNoneE finPairToNatE finTripleToNatE initPayToNatE accPayToNatE
   dispatchKeyIndQ runAt2 runAt3 runAt4 runAt5 runAt6 shcrRoListAtomicE shcrLiftLegArmK
   shcrRoArmK shcrKindChDoneC shcrKindFinishC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKCost
  (roShadowQueryC_cost_le shcrActiveGenSpkLeg_cost_le shcrRoArmK_cost_le shcrOnlineArmBudget
   shcrKindChDoneC_cost_le shcrResumePreRoC_cost_le shcrKindFinishC_cost_le)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs
  (shcr1KeyKindBaseInit shcr1KeyKindInitC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH
  (tryPauseHC shcrInitiatePreRoCH shcrInitiatePostRoCH shcrAcceptPreRoCH shcrAcceptPostRoCH
   shcrResumePostRoCH shcrInitArmPostKH shcrInitArmPreKH shcrAccArmPostKH shcrKindHandlePreCH
   shcrKindHandlePostCH shcrKindResumeCH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKHCost
  (tryPauseHC_cost_le shcrInitiatePreRoCH_cost_le shcrInitiatePostRoCH_cost_le
   shcrAcceptPreRoCH_cost_le shcrAcceptPostRoCH_cost_le shcrResumePostRoCH_cost_le)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindShcrBoundsH
  (shcrOnlineArmBudgetH)

private theorem shcr1KeyKindInitC_cost_le_split' (S : Setup) (b : QueryBudget) :
    let f := keyIndCoreFuels S b
    (shcr1KeyKindInitC S b).cost ≤ 1000 + 22 * Nat.log 2 S.N_dh + 11 * f.M_on := by
  intro f
  have hSent : bits (keyIndSentinel S b) ≤ Nat.log 2 S.N_dh + f.M_on + 4 := by
    have h1 := bits_keyIndSentinel_le_split S b
    have h2 : bits (min b.q_on b.q_total + 1) ≤ min b.q_on b.q_total + 1 :=
      Nat.succ_le_of_lt (Nat.log_lt_self 2 (Nat.succ_ne_zero _))
    dsimp only [f, keyIndCoreFuels]; bound_solve
  have hSpk : bits (activeSpkCount S b.q_on) ≤ Nat.log 2 S.N_dh + 1 :=
    bits_le_log_dh_succ (by unfold activeSpkCount Setup.N_dh; bound_solve)
  have hSend : bits (activeSendCount S b.q_on) ≤ Nat.log 2 S.N_dh + 1 :=
    bits_le_log_dh_succ (by unfold activeSendCount Setup.N_dh; bound_solve)
  have hBase : (shcr1KeyKindBaseInit S b).cost ≤ 60 + 2 * Nat.log 2 S.N_dh + f.M_on := by
    dsimp only [shcr1KeyKindBaseInit]; split <;>
      (simp only [bindV, emptyStE, stMk, scMk, cost_sIndex, cost_sBool, cost_v,
        Comp.cost, Expr.cost, bits_0]; bound_solve)
  have hMap := mapComp_cost_eleven_mul_le tlPrimKeyInd (shcr1KeyKindBaseInit S b)
  have hAvl : (emptyRoAvlE
      (Γ := [.prod .unit (embedTy shcrStTy), .prod (PB 1568) (PB 3168)])).cost ≤ 320 := by
    simp [emptyRoAvlE, avlEmptyE,
      _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlMkE,
      dfltB192E, dfltDrKeyE, aop, Expr.cost, bits_0, pqAtomicOps,
      _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.cost]
  simp only [shcr1KeyKindInitC, Comp.cost, Expr.cost] at hAvl ⊢; bound_solve

private theorem shcr_caseSum_outer {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {A B R : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ (.sum A B))
    (c1 : Comp pqAtomicOps I (A :: Γ) R) (c2 : Comp pqAtomicOps I (B :: Γ) R)
    {M : ℕ} (he : e.cost ≤ 2) (h1 : c1.cost ≤ M + 24) (h2 : c2.cost ≤ M + 24) :
    (Comp.caseSum e c1 c2).cost ≤ M + 28 := by
  simp only [Comp.cost]; bound_solve

private theorem shcr_caseSum_step {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {A B R : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ (.sum A B))
    (c1 : Comp pqAtomicOps I (A :: Γ) R) (c2 : Comp pqAtomicOps I (B :: Γ) R)
    {M k : ℕ} (he : e.cost ≤ 1) (h1 : c1.cost ≤ M + k) (h2 : c2.cost ≤ M + k) :
    (Comp.caseSum e c1 c2).cost ≤ M + (k + 2) := by
  simp only [Comp.cost]; bound_solve

private theorem shcr_dispatchKeyIndQ_cost_le {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} (S : Setup) {Γ : List (Ty pqAtomicSig)} {R : Ty pqAtomicSig}
    (qE : Expr pqAtomicOps Γ ((pqKeyIndCodec S).Q)) (M : ℕ)
    (a1 a2 : Comp pqAtomicOps I (.base (.fin S.N_id) :: Γ) R)
    (a3 : Comp pqAtomicOps I (.prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)) :: Γ) R)
    (a4 : Comp pqAtomicOps I (.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv))
      (.base (.fin S.N_opk))) :: Γ) R)
    (a5 : Comp pqAtomicOps I (.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_send_opk))
      (_root_.ReductionDsl.bundleT (ℓ := 0) (Pt := Empty))) :: Γ) R)
    (a6 : Comp pqAtomicOps I (.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_send_no_opk))
      (_root_.ReductionDsl.bundleT (ℓ := 0) (Pt := Empty))) :: Γ) R)
    (a7 : Comp pqAtomicOps I (.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv))
      (.prod (.base (.fin S.N_opk)) (_root_.ReductionDsl.hdrT (ℓ := 0) (Pt := Empty)))) :: Γ) R)
    (a8 : Comp pqAtomicOps I (.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv))
      (.prod (.base (.fin S.N_no_opk)) (_root_.ReductionDsl.hdrT (ℓ := 0) (Pt := Empty)))) :: Γ) R)
    (a9 : Comp pqAtomicOps I (_root_.ReductionDsl.sidT (ℓ := 0) (Pt := Empty) S :: Γ) R)
    (a10 : Comp pqAtomicOps I (PB 192 :: Γ) R) (a11 : Comp pqAtomicOps I (.unit :: Γ) R)
    (a12 : Comp pqAtomicOps I (_root_.ReductionDsl.sidT (ℓ := 0) (Pt := Empty) S :: Γ) R)
    (a13 : Comp pqAtomicOps I (PB 32 :: Γ) R)
    (a14 : Comp pqAtomicOps I (.prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)) :: Γ) R)
    (hq : qE.cost ≤ 2) (h1 : a1.cost ≤ M) (h2 : a2.cost ≤ M) (h3 : a3.cost ≤ M) (h4 : a4.cost ≤ M)
    (h5 : a5.cost ≤ M) (h6 : a6.cost ≤ M) (h7 : a7.cost ≤ M) (h8 : a8.cost ≤ M)
    (h9 : a9.cost ≤ M) (h10 : a10.cost ≤ M) (h11 : a11.cost ≤ M) (h12 : a12.cost ≤ M)
    (h13 : a13.cost ≤ M) (h14 : a14.cost ≤ M) :
    (dispatchKeyIndQ S qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14).cost ≤ M + 28 := by
  dsimp only [dispatchKeyIndQ]
  refine shcr_caseSum_outer _ _ _ hq (by omega) ?_
  iterate 12
    refine shcr_caseSum_step _ _ _ (by simp [Expr.v0, Expr.cost])
      (by simp only [compRename_cost]; omega) ?_
  simp only [compRename_cost]; omega

private theorem shcr_wrapInl_cost {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {A B : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ A) :
    (Comp.bind c (.ret (.inl .v0 : Expr pqAtomicOps (A :: Γ) (.sum A B)))).cost = c.cost + 4 := by
  simp only [Comp.cost, Expr.cost, Expr.v0]

private theorem shcrRoListAtomicE_cost_le' {Γ : List (Ty pqAtomicSig)}
    (sE : Expr pqAtomicOps Γ (embedTy shcrStTy)) :
    (shcrRoListAtomicE sE).cost ≤ sE.cost + 20 := by
  simp only [shcrRoListAtomicE, shcrGetRoE, stRo, scBase, exprRename_cost, mapExpr, Expr.cost]
  bound_solve

private theorem shcrLiftLegArmK_cost_le_of' (S : Setup) (K_on : ℕ) {A : Ty pqAtomicSig}
    {P : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (payE : Expr pqAtomicOps [A, shcrKindStTy, (pqKeyIndCodec S).Q] (embedTy P))
    (leg : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface
      [shcrStTy, P] SCS)
    (hPay : payE.cost ≤ 40) (hLeg : leg.cost ≤ 8900 + 350 * K_on) :
    (shcrLiftLegArmK S payE leg).cost ≤ 19000 + 750 * K_on := by
  have hMap := mapComp_cost_eleven_mul_le tlPrimKeyInd leg
  simp only [shcrLiftLegArmK, runAt2, Comp.cost, exprRename_cost, compRename_cost,
    Expr.cost, Expr.v0, Expr.v1, Expr.v2]
  bound_solve

private theorem shcrInitArmPostKH_cost_le' (S : Setup) (K_on capRo N_s : ℕ) (opk : Bool) :
    (shcrInitArmPostKH S K_on capRo N_s opk).cost ≤
      37500 + 4000 * min K_on S.N_dh + 15400 * min K_on S.N_sess_tot + 7950 * K_on +
        (4420 * bits capRo + 1400) := by
  have hPre := shcrInitiatePreRoCH_cost_le S K_on opk
  have hPreMap := mapComp_cost_eleven_mul_le tlPrimKeyInd (shcrInitiatePreRoCH S K_on opk)
  have hPost := shcrInitiatePostRoCH_cost_le S K_on
  have hPostMap := mapComp_cost_eleven_mul_le tlPrimKeyInd (shcrInitiatePostRoCH S K_on)
  let G0 := embedTy shcrInitMidTy :: embedTy (.sum SCS shcrInitMidTy) ::
    .prod (.base (.fin S.N_id)) (.prod (.base (.fin N_s))
      (_root_.ReductionDsl.bundleT (ℓ := 0) (Pt := Empty))) ::
    shcrKindStTy :: (pqKeyIndCodec S).Q :: []
  have hRo := roShadowQueryC_cost_le tlPrimKeyInd capRo (Γ := G0)
    (shcrRoListAtomicE (.fst .v3)) (.snd .v3) (.fst .v0)
  have hRoList := shcrRoListAtomicE_cost_le' (Γ := G0) (.fst .v3)
  simp only [shcrInitArmPostKH, initPayToNatE, aop, runAt2, runAt4, Comp.cost,
    exprRename_cost, compRename_cost, Expr.cost, Expr.v0, Expr.v1, Expr.v3, Expr.v4,
    pqAtomicOps, _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.cost]
    at hRo hRoList ⊢
  bound_solve

private theorem shcrInitArmPreKH_cost_le' (S : Setup) (K_on capRo N_s : ℕ) (opk : Bool) :
    (shcrInitArmPreKH S K_on capRo N_s opk).cost ≤
      46300 + 5750 * min K_on S.N_dh + 15400 * min K_on S.N_sess_tot + 9200 * K_on +
        (4420 * bits capRo + 1400) := by
  let tp := tryPauseHC S K_on opk (Γ₁ := [shcrStTy, initQTy]) (Γ₂ := [initQTy])
    (Δ := [shcrStTy, initQTy]) .zero .zero
  have hTp : tp.cost ≤ 3902 + 556 * min K_on S.N_dh + 321 * K_on := tryPauseHC_cost_le S K_on opk
  have hTpMap := mapComp_cost_eleven_mul_le tlPrimKeyInd tp
  have hPost := shcrInitArmPostKH_cost_le' S K_on capRo N_s opk
  dsimp only [tp] at hTp hTpMap
  simp only [shcrInitArmPreKH, initPayToNatE, aop, runAt2, exprRename_cost, compRename_cost,
    Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v3, pqAtomicOps,
    _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.cost]
  bound_solve

private theorem shcrAccArmPostKH_cost_le' (S : Setup) (K_on capRo N_o : ℕ) (opk : Bool) :
    (shcrAccArmPostKH S K_on capRo N_o opk).cost ≤
      56100 + 16700 * min K_on S.N_dh + 960 * K_on + (4420 * bits capRo + 1400) := by
  have hPre := shcrAcceptPreRoCH_cost_le S K_on opk
  have hPreMap := mapComp_cost_eleven_mul_le tlPrimKeyInd (shcrAcceptPreRoCH S K_on opk)
  have hPost := shcrAcceptPostRoCH_cost_le S K_on opk
  have hPostMap := mapComp_cost_eleven_mul_le tlPrimKeyInd (shcrAcceptPostRoCH S K_on opk)
  let G0 := embedTy shcrAccMidTy :: embedTy (.opt shcrAccMidTy) ::
    .prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv))
      (.prod (.base (.fin N_o)) (_root_.ReductionDsl.hdrT (ℓ := 0) (Pt := Empty)))) ::
    shcrKindStTy :: (pqKeyIndCodec S).Q :: []
  have hRo := roShadowQueryC_cost_le tlPrimKeyInd capRo (Γ := G0)
    (shcrRoListAtomicE (.fst .v3)) (.snd .v3) (.fst .v0)
  have hRoList := shcrRoListAtomicE_cost_le' (Γ := G0) (.fst .v3)
  simp only [shcrAccArmPostKH, accPayToNatE, atomicRNoneE, aop, runAt2, runAt5,
    exprRename_cost, compRename_cost, Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
    Expr.v4, pqAtomicOps, _root_.ReductionDsl.atomicPureOps,
    _root_.ReductionDsl.AtomicPureOp.cost] at hRo hRoList ⊢
  omega

private theorem shcrNonSessionArmsK_cost_le' (S : Setup) (K : ℕ) :
    (shcrLiftLegArmK S (P := .nat) (aop (.finVal S.N_id) .v0) (shcrInitPrin1KeyLeg K)).cost ≤ 19000 + 750 * K ∧
    (shcrLiftLegArmK S (P := .nat) (aop (.finVal S.N_id) .v0) (shcrCorruptLeg K)).cost ≤ 19000 + 750 * K ∧
    (shcrLiftLegArmK S (P := .prod .nat .nat) (finPairToNatE S.N_id S.N_recv .v0) (shcrActiveGenSpkLeg S K)).cost ≤ 19000 + 750 * K ∧
    (shcrLiftLegArmK S (P := .prod .nat (.prod .nat .nat)) (finTripleToNatE S.N_id S.N_recv S.N_opk .v0) (shcrGenOpkLeg K)).cost ≤ 19000 + 750 * K ∧
    (shcrLiftLegArmK S (P := _root_.SignalPqxdh.LegacyCosted.sidT) (finSidToNatExpr S .v0) (shcrTestLeg K)).cost ≤ 19000 + 750 * K ∧
    (shcrLiftLegArmK S (A := .unit) (P := .unit) .unit (shcrRevDhLeg K)).cost ≤ 19000 + 750 * K ∧
    (shcrLiftLegArmK S (P := _root_.SignalPqxdh.LegacyCosted.sidT) (finSidToNatExpr S .v0) (shcrRevSessLeg K)).cost ≤ 19000 + 750 * K ∧
    (shcrLiftLegArmK S (P := _root_.SignalPqxdh.LegacyCosted.B 32) .v0 shcrRegKeyLeg).cost ≤ 19000 + 750 * K ∧
    (shcrLiftLegArmK S (P := .prod .nat .nat) (finPairToNatE S.N_id S.N_recv .v0) (shcrRevSpkLeg K)).cost ≤ 19000 + 750 * K := by
  have h1k := initPrin1KeyB_cost_le K (Γ₁ := [keyIndStateTy, shcrStTy, .nat])
    (Γ₂ := [keyIndStateTy, shcrStTy, .nat]) (Δ := [keyIndStateTy, shcrStTy, .nat])
    .zero (.succ (.succ .zero))
  have hGenAct := shcrActiveGenSpkLeg_cost_le S K
  have hSid : (finSidToNatExpr S (.v0 : Expr pqAtomicOps
      [_root_.ReductionDsl.sidT S, shcrKindStTy, (pqKeyIndCodec S).Q] _)).cost ≤ 40 := by
    simp only [finSidToNatExpr, Expr.cost, Expr.v0, pqAtomicOps, _root_.ReductionDsl.atomicPureOps,
      _root_.ReductionDsl.AtomicPureOp.cost]; norm_num [Nat.max_def]
  refine ⟨shcrLiftLegArmK_cost_le_of' S K _ _ ?_ ?_, shcrLiftLegArmK_cost_le_of' S K _ _ ?_ ?_,
    shcrLiftLegArmK_cost_le_of' S K _ _ ?_ (hGenAct.trans (by bound_solve)),
    shcrLiftLegArmK_cost_le_of' S K _ _ ?_ ?_,
    shcrLiftLegArmK_cost_le_of' S K _ _ hSid ?_, shcrLiftLegArmK_cost_le_of' S K _ _ ?_ ?_,
    shcrLiftLegArmK_cost_le_of' S K _ _ hSid ?_, shcrLiftLegArmK_cost_le_of' S K _ _ ?_ ?_,
    shcrLiftLegArmK_cost_le_of' S K _ _ ?_ ?_⟩
  all_goals first
    | (simp [finPairToNatE, finTripleToNatE, aop, Expr.cost, Expr.v0, pqAtomicOps,
        _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.cost])
    | (simp only [shcrInitPrin1KeyLeg, shcrCorruptLeg, shcrGenOpkLeg, shcrTestLeg, shcrRevDhLeg,
        shcrRevSessLeg, shcrRegKeyLeg, shcrRevSpkLeg, onBase_cost, initPrinB_cost, corruptB_cost,
        genOpkB_cost, testB_cost, revealDhB_true_cost, revealB_cost, registerB_cost,
        revealSpkB_cost] at h1k ⊢; bound_solve)

private theorem shcr1KeyKindHandlePrePostCH_cost_le' (S : Setup) (b : QueryBudget) :
    let f := keyIndCoreFuels S b
    (shcr1KeyKindHandlePreCH S b).cost ≤ shcrOnlineArmBudgetH f ∧
    (shcr1KeyKindHandlePostCH S b).cost ≤ shcrOnlineArmBudgetH f := by
  intro f
  have hMdh : min f.M_on S.N_dh = f.M_dh := rfl
  have hMsess : min f.M_on S.N_sess_tot = f.M_sess := rfl
  rcases shcrNonSessionArmsK_cost_le' S f.M_on with ⟨hA1, hA2, hA3, hA4, hA9, hA11, hA12, hA13, hA14⟩
  have hA5p := shcrInitArmPreKH_cost_le' S f.M_on f.roCap S.N_send_opk true
  have hA6p := shcrInitArmPreKH_cost_le' S f.M_on f.roCap S.N_send_no_opk false
  have hA5o := shcrInitArmPostKH_cost_le' S f.M_on f.roCap S.N_send_opk true
  have hA6o := shcrInitArmPostKH_cost_le' S f.M_on f.roCap S.N_send_no_opk false
  have hA7 := shcrAccArmPostKH_cost_le' S f.M_on f.roCap S.N_opk true
  have hA8 := shcrAccArmPostKH_cost_le' S f.M_on f.roCap S.N_no_opk false
  have hA10 := shcrRoArmK_cost_le S f.roCap
  rw [hMdh] at hA5p hA6p hA5o hA6o hA7 hA8; rw [hMsess] at hA5p hA6p hA5o hA6o
  let M := shcrOnlineArmBudgetH f - 92
  have hq : (.v1 : Expr pqAtomicOps [shcrKindStTy, (pqKeyIndCodec S).Q]
      ((pqKeyIndCodec S).Q)).cost ≤ 2 := by simp [Expr.v1, Expr.cost]
  dsimp only [f] at hA1 hA2 hA3 hA4 hA9 hA11 hA12 hA13 hA14 hA5p hA6p hA5o hA6o hA7 hA8 hA10
  constructor
  · dsimp only [shcr1KeyKindHandlePreCH, shcrKindHandlePreCH]
    refine (shcr_dispatchKeyIndQ_cost_le S .v1 M _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).trans
      (by dsimp only [M, shcrOnlineArmBudgetH, f]; omega)
    all_goals (simp only [shcr_wrapInl_cost, ite_true]; dsimp only [M, shcrOnlineArmBudgetH, f]; omega)
  · dsimp only [shcr1KeyKindHandlePostCH, shcrKindHandlePostCH]
    refine (shcr_dispatchKeyIndQ_cost_le S .v1 M _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).trans
      (by dsimp only [M, shcrOnlineArmBudgetH, f]; omega)
    all_goals (simp only [ite_true]; dsimp only [M, shcrOnlineArmBudgetH, f]; omega)

private theorem shcr1KeyKindResumeCH_cost_le' (S : Setup) (b : QueryBudget) :
    let f := keyIndCoreFuels S b
    (shcr1KeyKindResumeCH S b).cost ≤ shcrOnlineArmBudget f := by
  intro f
  have hPre := shcrResumePreRoC_cost_le
  have hPreMap := mapComp_cost_eleven_mul_le tlPrimKeyInd shcrResumePreRoC
  have hPost := shcrResumePostRoCH_cost_le S f.M_on
  have hPostMap := mapComp_cost_eleven_mul_le tlPrimKeyInd (shcrResumePostRoCH S f.M_on)
  let G0 := [embedTy (.prod (_root_.SignalPqxdh.LegacyCosted.B 192)
               (.prod (_root_.SignalPqxdh.LegacyCosted.B 32)
                      (_root_.SignalPqxdh.LegacyCosted.B 32))),
             shcrKindStTy, embedTy pauseTy, .prod (PB 32) (PB 1568)]
  have hRo := roShadowQueryC_cost_le tlPrimKeyInd f.roCap (Γ := G0)
    (shcrRoListAtomicE (.fst .v1)) (.snd .v1) (.fst .v0)
  have hRoList := shcrRoListAtomicE_cost_le' (Γ := G0) (.fst .v1)
  have hRes : (shcrKindResumeCH S f.M_on f.roCap).cost ≤
      17000 + 2200 * min f.M_on S.N_dh + 15400 * min f.M_on S.N_sess_tot + 6700 * f.M_on +
        (4420 * bits f.roCap + 1400) := by
    simp only [shcrKindResumeCH, runAt3, runAt6, exprRename_cost, compRename_cost,
      Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4] at hRo hRoList ⊢
    bound_solve
  dsimp only [shcr1KeyKindResumeCH]
  refine hRes.trans ?_
  dsimp only [shcrOnlineArmBudget, f, keyIndCoreFuels]; bound_solve

/-- Concrete split-cost certificate for `shcrKeyInd1KeyKindAtomicProgH` (`KeyInd.shcr`). -/
def shcrKeyInd1KeyKindAtomicProgH_splitCert (S : Setup) (b : QueryBudget) :
    SplitCost2Cert (shcrKeyInd1KeyKindAtomicProgH S b) keyIndQueryKind (keyIndKindCounts b)
      (stepCostBudgetSplitRAM S b b.q_ro) :=
  let f := keyIndCoreFuels S b
  { cFix := (1050 + 22 * Nat.log 2 S.N_dh + 11 * f.M_on) + shcrOnlineArmBudget f +
      (100 + 23400 * f.M_on)
    cOn := shcrOnlineArmBudgetH f
    cOff := 4420 * bits f.roCap + 1850
    fix_le := by
      have hI := shcr1KeyKindInitC_cost_le_split' S b
      have hD := shcrKindChDoneC_cost_le
      have hR := shcr1KeyKindResumeCH_cost_le' S b
      have hF := shcrKindFinishC_cost_le f.M_on
      dsimp only [shcrKeyInd1KeyKindAtomicProgH, f] at hI hR hF ⊢; bound_solve
    pre_on_le := fun _ _ _ =>
      (costAtS_le_cost _ _).trans (shcr1KeyKindHandlePrePostCH_cost_le' S b).1
    post_on_le := fun _ _ _ =>
      (costAtS_le_cost _ _).trans (shcr1KeyKindHandlePrePostCH_cost_le' S b).2
    pre_off_le := fun st t ht => by
      cases t with
      | roQuery sec =>
        dsimp only [shcrKeyInd1KeyKindAtomicProgH, shcr1KeyKindHandlePreCH, shcrKindHandlePreCH]
        refine (dispatchKeyIndQ_ro_costAtS_le S st sec _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans ?_
        simp only [Comp.cost, Expr.cost, Expr.v0, Nat.add_assoc]
        refine (Nat.add_le_add_right (shcrRoArmK_cost_le S f.roCap) _).trans ?_
        dsimp only [f]; omega
      | _ => simp [keyIndQueryKind] at ht
    post_off_le := fun st t ht => by
      cases t with
      | roQuery sec =>
        dsimp only [shcrKeyInd1KeyKindAtomicProgH, shcr1KeyKindHandlePostCH, shcrKindHandlePostCH]
        refine (dispatchKeyIndQ_ro_costAtS_le S st sec _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans ?_
        refine (Nat.add_le_add_right (shcrRoArmK_cost_le S f.roCap) _).trans ?_
        dsimp only [f]; omega
      | _ => simp [keyIndQueryKind] at ht
    split_le := by
      rw [← stepCostBudgetSplit_eq_RAM]
      have hLHS : ((1050 + 22 * Nat.log 2 S.N_dh + 11 * f.M_on) + shcrOnlineArmBudget f +
          (100 + 23400 * f.M_on)) + keyIndKindCounts b 0 * shcrOnlineArmBudgetH f +
          keyIndKindCounts b 1 * (4420 * bits f.roCap + 1850) ≤
          (1150 + 22 * Nat.log 2 S.N_dh + 23411 * f.M_on) +
            (42000 + 8000 * f.M_on + f.M_on * (58000 + 10000 * f.M_on)) +
            (f.M_on + 1) * (16700 * f.M_dh + 15400 * f.M_sess) +
            (f.M_off + f.M_on + 1) * (4420 * bits f.roCap + 1850) := by
        change ((1050 + 22 * Nat.log 2 S.N_dh + 11 * f.M_on) + shcrOnlineArmBudget f +
          (100 + 23400 * f.M_on)) + f.M_on * shcrOnlineArmBudgetH f +
          f.M_off * (4420 * bits f.roCap + 1850) ≤ _
        simp only [shcrOnlineArmBudget, shcrOnlineArmBudgetH]; nlinarith
      refine hLHS.trans (le_trans ?_
        (le_stepCostBudgetSplit_of_lead_le two_pow_16_le_stepCostLead S b b.q_ro))
      change (1150 + 22 * Nat.log 2 S.N_dh + 23411 * f.M_on) +
          (42000 + 8000 * f.M_on + f.M_on * (58000 + 10000 * f.M_on)) +
          (f.M_on + 1) * (16700 * f.M_dh + 15400 * f.M_sess) +
          (f.M_off + f.M_on + 1) * (4420 * bits f.roCap + 1850) ≤
        2 ^ 16 * (f.M_on + 1) * (f.M_on + 1) + 2 ^ 15 * (f.M_on + 1) * (f.M_dh + f.M_sess) +
          2 ^ 10 * (f.M_on + f.M_off + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) +
          2 ^ 13 * (f.M_off + f.M_on) * (bits f.roCap + 4) +
          2 ^ 13 * f.M_off * f.M_on + 2 ^ 11 * f.M_dh ^ 2 + 2 ^ 8 * f.M_dh * f.M_sess
      by_cases hZero : f.M_off + f.M_on = 0
      · have hOff0 : f.M_off = 0 := by omega
        have hOn0 : f.M_on = 0 := by omega
        have hDh0 : f.M_dh = 0 := by dsimp [f, keyIndCoreFuels] at hOn0 ⊢; omega
        have hSess0 : f.M_sess = 0 := by dsimp [f, keyIndCoreFuels] at hOn0 ⊢; omega
        have hCap1 : f.roCap = 1 := by dsimp [f, keyIndCoreFuels] at hOff0 hOn0 ⊢; omega
        rw [hOff0, hOn0, hDh0, hSess0, hCap1, bits_1]; bound_solve
      · have hPos : 1 ≤ f.M_off + f.M_on := by omega
        have hCapLe : f.roCap ≤ 3 * (f.M_off + f.M_on) := by
          dsimp [f, keyIndCoreFuels] at hPos ⊢; omega
        have hBitsLe : bits f.roCap ≤ 4 * (f.M_off + f.M_on) := by
          have := bits_le_add_one f.roCap; omega
        nlinarith }

end KeyIndShcr

/-! ## 4. Generic `costAtS` dispatch lemmas for `dispatchAuthQ` -/

section DispatchAuthQCostAtS

open Computational.Proofs.SignalPqxdh.AtomicLift (compRename_cost)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK
  (authQueryAtomicTy authSendQAtomicTy authRecvQAtomicTy dispatchAuthQ)

private theorem costAtS_le_of_disp {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ Δ : List (Ty pqAtomicSig)} {u : Ty pqAtomicSig}
    {c : Comp pqAtomicOps I Γ u} {ρ : _root_.ReductionDsl.Env Γ} {d cDisp B : ℕ}
    {arm : Comp pqAtomicOps I Δ u} {ρ' : _root_.ReductionDsl.Env Δ}
    (h : DispatchesToS c ρ d arm ρ') (hd : d ≤ cDisp) (hb : arm.cost + cDisp ≤ B) :
    costAtS c ρ ≤ B :=
  (costAtS_le_arm_cost_of_dispatchesToS h hd).trans hb

theorem dispatchAuthQ_v1_costAtS_kind1_le {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {sTy out : Ty pqAtomicSig} {S : Setup}
    (armInitPrin  : Comp pqAtomicOps I (.nat :: [sTy, authQueryAtomicTy]) out)
    (armCorrupt   : Comp pqAtomicOps I (.nat :: [sTy, authQueryAtomicTy]) out)
    (armGenSpk    : Comp pqAtomicOps I (.prod .nat .nat :: [sTy, authQueryAtomicTy]) out)
    (armGenOpk    : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: [sTy, authQueryAtomicTy]) out)
    (armSendOpk   : Comp pqAtomicOps I (authSendQAtomicTy :: [sTy, authQueryAtomicTy]) out)
    (armSendNoOpk : Comp pqAtomicOps I (authSendQAtomicTy :: [sTy, authQueryAtomicTy]) out)
    (armRecvOpk   : Comp pqAtomicOps I (authRecvQAtomicTy :: [sTy, authQueryAtomicTy]) out)
    (armRecvNoOpk : Comp pqAtomicOps I (authRecvQAtomicTy :: [sTy, authQueryAtomicTy]) out)
    (armRo        : Comp pqAtomicOps I (PB 192 :: [sTy, authQueryAtomicTy]) out)
    (armRoRoot    : Comp pqAtomicOps I (.prod (PB 32) (PB 32) :: [sTy, authQueryAtomicTy]) out)
    (armRevealDh  : Comp pqAtomicOps I (.unit :: [sTy, authQueryAtomicTy]) out)
    (armRegister  : Comp pqAtomicOps I (PB 32 :: [sTy, authQueryAtomicTy]) out)
    (s : sTy.denote) (q : AuthQuery S) {B₁ : ℕ}
    (hk : authQueryKind q = 1) (hRo : armRo.cost ≤ B₁) (hRoRoot : armRoRoot.cost ≤ B₁) :
    costAtS (dispatchAuthQ .v1 armInitPrin armCorrupt armGenSpk armGenOpk armSendOpk armSendNoOpk
      armRecvOpk armRecvNoOpk armRo armRoRoot armRevealDh armRegister)
        (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤ B₁ + 20 := by
  cases q with
  | roQuery _ | roRootQuery _ _ =>
    dsimp only [dispatchAuthQ]
    apply costAtS_le_of_disp (cDisp := 20)
    · repeat first | exact DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _)
                   | (apply DispatchesToS.caseSum_inr; · rfl)
    · dsimp only [Expr.cost, Expr.v0, Expr.v1]; omega
    · simp only [compRename_cost]; bound_solve
  | _ => simp [authQueryKind] at hk

private theorem dispatchAuthQ_v1_costAtS_kind0_le {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {sTy out : Ty pqAtomicSig} {S : Setup}
    (armInitPrin  : Comp pqAtomicOps I (.nat :: [sTy, authQueryAtomicTy]) out)
    (armCorrupt   : Comp pqAtomicOps I (.nat :: [sTy, authQueryAtomicTy]) out)
    (armGenSpk    : Comp pqAtomicOps I (.prod .nat .nat :: [sTy, authQueryAtomicTy]) out)
    (armGenOpk    : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: [sTy, authQueryAtomicTy]) out)
    (armSendOpk   : Comp pqAtomicOps I (authSendQAtomicTy :: [sTy, authQueryAtomicTy]) out)
    (armSendNoOpk : Comp pqAtomicOps I (authSendQAtomicTy :: [sTy, authQueryAtomicTy]) out)
    (armRecvOpk   : Comp pqAtomicOps I (authRecvQAtomicTy :: [sTy, authQueryAtomicTy]) out)
    (armRecvNoOpk : Comp pqAtomicOps I (authRecvQAtomicTy :: [sTy, authQueryAtomicTy]) out)
    (armRo        : Comp pqAtomicOps I (PB 192 :: [sTy, authQueryAtomicTy]) out)
    (armRoRoot    : Comp pqAtomicOps I (.prod (PB 32) (PB 32) :: [sTy, authQueryAtomicTy]) out)
    (armRevealDh  : Comp pqAtomicOps I (.unit :: [sTy, authQueryAtomicTy]) out)
    (armRegister  : Comp pqAtomicOps I (PB 32 :: [sTy, authQueryAtomicTy]) out)
    (s : sTy.denote) (q : AuthQuery S) {B₀ : ℕ}
    (hk : authQueryKind q = 0)
    (hInit : armInitPrin.cost ≤ B₀) (hCorr : armCorrupt.cost ≤ B₀)
    (hSpk : armGenSpk.cost ≤ B₀) (hOpk : armGenOpk.cost ≤ B₀)
    (hSO : armSendOpk.cost ≤ B₀) (hSN : armSendNoOpk.cost ≤ B₀)
    (hRO : armRecvOpk.cost ≤ B₀) (hRN : armRecvNoOpk.cost ≤ B₀)
    (hRev : armRevealDh.cost ≤ B₀) (hReg : armRegister.cost ≤ B₀) :
    costAtS (dispatchAuthQ .v1 armInitPrin armCorrupt armGenSpk armGenOpk armSendOpk armSendNoOpk
      armRecvOpk armRecvNoOpk armRo armRoRoot armRevealDh armRegister)
        (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤ B₀ + 22 := by
  cases q with
  | roQuery _ | roRootQuery _ _ => simp [authQueryKind] at hk
  | _ =>
    dsimp only [dispatchAuthQ]
    apply costAtS_le_of_disp (cDisp := 22)
    · repeat first | exact DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _)
                   | (apply DispatchesToS.caseSum_inr; · rfl)
      try exact DispatchesToS.refl _ _
    · dsimp only [Expr.cost, Expr.v0, Expr.v1]; omega
    · try simp only [compRename_cost]
      bound_solve

end DispatchAuthQCostAtS

/-! ## 5. `Auth` `sig` and `gdh` (`a1s2KindProgH`, `a1g2KindProgH`) -/

section AuthSigGdh

open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK
  (a1gArm_initPrin a1gArm_corrupt a1gArm_genSPK a1gArm_genOPK a1gArm_recv a1gArm_roQuery
   a1gArm_roRootQuery a1gArm_revealDh a1gArm_registerKey
   a1sArm_initPrin a1sArm_corrupt a1sArm_genSPK a1sArm_genOPK a1sArm_recv a1sArm_roQuery
   a1sArm_roRootQuery a1sArm_revealDh a1sArm_registerKey)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostRo
  (authKind1ArmCostBound a1gArm_roQuery_cost_le a1sArm_roQuery_cost_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHCost
  (a1gArm_roRootQueryH_cost_le a1sArm_roRootQueryH_cost_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn
  (a1g2Kind0ArmCostBound a1s2Kind0ArmCostBound
   a1gArm_initPrin_cost_le a1gArm_corrupt_cost_le a1gArm_genOPK_cost_le
   a1gArm_recv_cost_le a1gArm_revealDh_cost_le a1gArm_registerKey_cost_le
   a1sArm_initPrin_cost_le a1sArm_corrupt_cost_le a1sArm_genOPK_cost_le
   a1sArm_recv_cost_le a1sArm_revealDh_cost_le a1sArm_registerKey_cost_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHCostOn
  (a1g2Kind0ArmCostBoundH a1s2Kind0ArmCostBoundH
   a1gArm_genSPKH_cost_le a1sArm_genSPKH_cost_le a1gArm_sendH_cost_le a1sArm_sendH_cost_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCost
  (a1g2KindInit_cost_le a1s2KindInit_cost_le a1g2KindFinish_cost_le a1s2KindFinish_cost_le
   auth_kind_split_budget_le)

private theorem authSigGdh_split_le (S : Setup) (b : QueryBudget) {cFix : ℕ}
    (hFix : let F := AuthKindFuels.ofBudget S b
      cFix ≤ (1800 + 25 * Nat.log 2 S.N_dh) +
        (4000 + 2400 * F.M_off + 2100 * F.M_dh + 2100 * F.M_sess +
          420 * (F.M_on * F.M_dh) + 420 * (F.M_on * F.M_sess) +
          420 * F.M_dh ^ 2 + 105 * (F.M_dh * F.M_sess))) :
    let F := AuthKindFuels.ofBudget S b
    cFix + authKindCounts b 0 *
        (1800 * F.K_ro + 40000 * F.K_on + 30000 * min F.K_on S.N_dh + 200026) +
      authKindCounts b 1 * (4500 * bits F.K_cap + 1375 * F.K_on + 6026) ≤
      stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot) := by
  intro F
  rw [← stepCostBudgetSplit_eq_RAM]
  refine le_trans ?_ (auth_kind_split_budget_le S b)
  change cFix + F.M_on * _ + F.M_off * _ ≤ _
  have hOn : F.M_on * (1800 * F.K_ro + 40000 * F.K_on + 30000 * min F.K_on S.N_dh + 200026) ≤
      F.M_on * (1800 * F.K_ro + 40000 * F.K_on + 30000 * min F.K_on S.N_dh + 200000 + 58) :=
    Nat.mul_le_mul_left F.M_on (by omega)
  have hOff : F.M_off * (4500 * bits F.K_cap + 1375 * F.K_on + 6026) ≤
      F.M_off * (4500 * bits F.K_cap + 1375 * F.K_on + 6000 + 58) :=
    Nat.mul_le_mul_left F.M_off (by omega)
  dsimp only [F] at hFix hOn hOff ⊢; omega

/-- Concrete split-cost certificate for `a1s2KindProgH` (`Auth.sig`). -/
def a1s2KindProgH_splitCert (S : Setup) (b : QueryBudget) :
    SplitCost1Cert (a1s2KindProgH S b) authQueryKind (authKindCounts b)
      (stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) :=
  let F := AuthKindFuels.ofBudget S b
  { cFix := (1800 + 25 * Nat.log 2 S.N_dh) + 4000
    cOn := 1800 * F.K_ro + 40000 * F.K_on + 30000 * min F.K_on S.N_dh + 200026
    cOff := 4500 * bits F.K_cap + 1375 * F.K_on + 6026
    fix_le := Nat.add_le_add (a1s2KindInit_cost_le S b) a1s2KindFinish_cost_le
    on_le := fun st t ht => by
      have h0 : a1s2Kind0ArmCostBound S F ≤
          1800 * F.K_ro + 40000 * F.K_on + 30000 * min F.K_on S.N_dh + 200000 := by
        dsimp only [a1s2Kind0ArmCostBound]; bound_solve
      have h0H : a1s2Kind0ArmCostBoundH S F ≤
          1800 * F.K_ro + 40000 * F.K_on + 30000 * min F.K_on S.N_dh + 200000 := by
        dsimp only [a1s2Kind0ArmCostBoundH]; bound_solve
      dsimp only [a1s2KindProgH, a1s2KindHandleH]
      exact (dispatchAuthQ_v1_costAtS_kind0_le _ _ _ _ _ _ _ _ _ _ _ _ st t ht
        ((a1sArm_initPrin_cost_le S F).trans h0) ((a1sArm_corrupt_cost_le S F).trans h0)
        ((a1sArm_genSPKH_cost_le S F).trans h0H) ((a1sArm_genOPK_cost_le S F).trans h0)
        ((a1sArm_sendH_cost_le S F true).trans h0H) ((a1sArm_sendH_cost_le S F false).trans h0H)
        ((a1sArm_recv_cost_le S F true).trans h0) ((a1sArm_recv_cost_le S F false).trans h0)
        ((a1sArm_revealDh_cost_le S F).trans h0)
        ((a1sArm_registerKey_cost_le S F).trans h0)).trans (by bound_solve)
    off_le := fun st t ht => by
      have h1 : authKind1ArmCostBound F ≤ 4500 * bits F.K_cap + 1375 * F.K_on + 6000 := by
        dsimp only [authKind1ArmCostBound]; bound_solve
      dsimp only [a1s2KindProgH, a1s2KindHandleH]
      exact (dispatchAuthQ_v1_costAtS_kind1_le _ _ _ _ _ _ _ _ _ _ _ _ st t ht
        ((a1sArm_roQuery_cost_le F).trans h1)
        ((a1sArm_roRootQueryH_cost_le F).trans h1)).trans (by bound_solve)
    split_le := authSigGdh_split_le S b (by dsimp only [F]; omega) }

/-- Concrete split-cost certificate for `a1g2KindProgH` (`Auth.gdh`). -/
def a1g2KindProgH_splitCert (S : Setup) (b : QueryBudget) :
    SplitCost1Cert (a1g2KindProgH S b) authQueryKind (authKindCounts b)
      (stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) :=
  let F := AuthKindFuels.ofBudget S b
  { cFix := (1800 + 25 * Nat.log 2 S.N_dh) +
      (2400 + 2400 * F.M_off + 2100 * F.M_dh + 2100 * F.M_sess +
        420 * (F.M_on * F.M_dh) + 420 * (F.M_on * F.M_sess) +
        420 * F.M_dh ^ 2 + 105 * (F.M_dh * F.M_sess))
    cOn := 1800 * F.K_ro + 40000 * F.K_on + 30000 * min F.K_on S.N_dh + 200026
    cOff := 4500 * bits F.K_cap + 1375 * F.K_on + 6026
    fix_le := Nat.add_le_add (a1g2KindInit_cost_le S b) (a1g2KindFinish_cost_le S b)
    on_le := fun st t ht => by
      have h0 : a1g2Kind0ArmCostBound S F ≤
          1800 * F.K_ro + 40000 * F.K_on + 30000 * min F.K_on S.N_dh + 200000 := by
        dsimp only [a1g2Kind0ArmCostBound]; bound_solve
      have h0H : a1g2Kind0ArmCostBoundH S F ≤
          1800 * F.K_ro + 40000 * F.K_on + 30000 * min F.K_on S.N_dh + 200000 := by
        dsimp only [a1g2Kind0ArmCostBoundH]; bound_solve
      dsimp only [a1g2KindProgH, a1g2KindHandleH]
      exact (dispatchAuthQ_v1_costAtS_kind0_le _ _ _ _ _ _ _ _ _ _ _ _ st t ht
        ((a1gArm_initPrin_cost_le S F).trans h0) ((a1gArm_corrupt_cost_le S F).trans h0)
        ((a1gArm_genSPKH_cost_le S F).trans h0H) ((a1gArm_genOPK_cost_le S F).trans h0)
        ((a1gArm_sendH_cost_le S F true).trans h0H) ((a1gArm_sendH_cost_le S F false).trans h0H)
        ((a1gArm_recv_cost_le S F true).trans h0) ((a1gArm_recv_cost_le S F false).trans h0)
        ((a1gArm_revealDh_cost_le S F).trans h0)
        ((a1gArm_registerKey_cost_le S F).trans h0)).trans (by bound_solve)
    off_le := fun st t ht => by
      have h1 : authKind1ArmCostBound F ≤ 4500 * bits F.K_cap + 1375 * F.K_on + 6000 := by
        dsimp only [authKind1ArmCostBound]; bound_solve
      dsimp only [a1g2KindProgH, a1g2KindHandleH]
      exact (dispatchAuthQ_v1_costAtS_kind1_le _ _ _ _ _ _ _ _ _ _ _ _ st t ht
        ((a1gArm_roQuery_cost_le F).trans h1)
        ((a1gArm_roRootQueryH_cost_le F).trans h1)).trans (by bound_solve)
    split_le := authSigGdh_split_le S b (by dsimp only [F]; omega) }

/-- The concrete online constant of `a1g2KindProgH_splitCert`. -/
theorem a1g2KindProgH_splitCert_cOn (S : Setup) (b : QueryBudget) :
    (a1g2KindProgH_splitCert S b).cOn =
      1800 * (AuthKindFuels.ofBudget S b).K_ro + 40000 * (AuthKindFuels.ofBudget S b).K_on +
        30000 * min (AuthKindFuels.ofBudget S b).K_on S.N_dh + 200026 := by
  unfold a1g2KindProgH_splitCert; rfl

/-- The concrete offline constant of `a1g2KindProgH_splitCert`. -/
theorem a1g2KindProgH_splitCert_cOff (S : Setup) (b : QueryBudget) :
    (a1g2KindProgH_splitCert S b).cOff =
      4500 * bits (AuthKindFuels.ofBudget S b).K_cap +
        1375 * (AuthKindFuels.ofBudget S b).K_on + 6026 := by
  unfold a1g2KindProgH_splitCert; rfl

end AuthSigGdh

/-! ## 6. `Auth` `ck`, `mk`, `int`, `cpa`, and `shcr` -/

section AuthCoreArms

open Computational.Proofs.SignalPqxdh.AtomicLift (AtomicIface aiAuthPrim aiPrfMk aiPrfHmac)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK
  (AuthKindFuels authBaseShadowStTy authFixedShadowStTy authRespAtomicTy
   roBaseShadowArmC roRootBaseShadowArmC roFixedShadowArmC roRootFixedShadowArmC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
  (roBaseShadowArmC_cost_le roRootBaseShadowArmC_cost_le roFixedShadowArmC_cost_le
   roRootFixedShadowArmC_cost_le avl_split_budget_le avl_split_budget_twoStage_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH
  (shadowArmC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapHCost
  (shadowArmC_cost shadowInitC_cost shadowFstC_cost)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (shA ckRebuildE mkRebuildE hmRebuildE cpaRebuildE
   prfCkKindHandleC prfMkKindHandleC prfHmacKindHandleC
   cpaKindHandlePreC cpaKindHandlePostC shcrKindHandlePreC shcrKindHandlePostC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostH
  (ofBudget_M_dh_le_M_on
   prfCkKindInitC_cost_le prfCkKindHandleC_cost_le prfCkKindFinishC_cost_le
   prfMkKindInitC_cost_le prfMkKindHandleC_cost_le prfMkKindFinishC_cost_le
   prfHmacKindInitC_cost_le prfHmacKindHandleC_cost_le prfHmacKindFinishC_cost_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostCpaH
  (cpaKindInitC_cost_le cpaKindHandlePreC_cost_le cpaKindChDoneC_cost_le cpaKindResumeC_cost_le
   cpaKindHandlePostC_cost_le cpaKindFinishC_cost_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostShcrH
  (shcrKindInitC_cost_le shcrKindHandlePreC_cost_le shcrKindChDoneC_cost_le
   shcrKindFinishC_cost_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostShcrPostH
  (shcrKindHandlePostC_cost_le shcrKindResumeC_cost_le)

/-- Reusable offline-RO split-budget closer shared across all `Auth` core & Audit-M5 arms
whose offline cost is `4420 * bits F.K_cap + 1750` and whose online cost splits off
`8500 * bits F.K_cap + 2100`. -/
theorem authCore_splitBudget_le (S : Setup) (b : QueryBudget) {cFix cOn : ℕ}
    (hBound : let F := AuthKindFuels.ofBudget S b
      cFix + F.M_on * cOn ≤
        498016 * (F.M_on + 1) * (F.M_on + 1) - (924 * F.M_on ^ 2 + 308 * F.M_on) +
          2 ^ 15 * (F.M_on + 1) * (F.M_dh + F.M_sess) +
          2 ^ 10 * (F.M_on + F.M_off + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) +
          F.M_on * (8500 * bits F.K_cap + 2100) +
          2 ^ 13 * F.M_off * F.M_on + 2 ^ 11 * F.M_dh ^ 2 + 2 ^ 8 * F.M_dh * F.M_sess) :
    let F := AuthKindFuels.ofBudget S b
    cFix + authKindCounts b 0 * cOn + authKindCounts b 1 * (4420 * bits F.K_cap + 1750) ≤
      stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot) := by
  intro F
  rw [← stepCostBudgetSplit_eq_RAM]
  have hAvl : F.M_off * (4420 * bits F.K_cap + 1750) +
      F.M_on * (8500 * bits F.K_cap + 2100) ≤
    2 ^ 13 * (F.M_off + F.M_on) * (bits F.K_cap + 4) + 924 * F.M_on ^ 2 + 308 * F.M_on :=
    avl_split_budget_le F.M_on F.M_off
  have hSub : 924 * F.M_on ^ 2 + 308 * F.M_on ≤ 498016 * (F.M_on + 1) * (F.M_on + 1) := by nlinarith
  refine le_trans ?_
    (le_stepCostBudgetSplit_of_lead_le stepCostLead_floor_le S b (b.q_ro + b.q_roRoot))
  change cFix + F.M_on * cOn + F.M_off * (4420 * bits F.K_cap + 1750) ≤
    498016 * (F.M_on + 1) * (F.M_on + 1) + 2 ^ 15 * (F.M_on + 1) * (F.M_dh + F.M_sess) +
      2 ^ 10 * (F.M_on + F.M_off + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) +
      2 ^ 13 * (F.M_off + F.M_on) * (bits F.K_cap + 4) +
      2 ^ 13 * F.M_off * F.M_on + 2 ^ 11 * F.M_dh ^ 2 + 2 ^ 8 * F.M_dh * F.M_sess
  dsimp only [F] at hBound hAvl hSub ⊢
  omega

/-- Simplified `authCore_splitBudget_le` taking a direct polynomial bound after peeling
`F.M_on * (8500 * bits F.K_cap + 2100)` via `avl_split_budget_le`. -/
theorem authCore_splitBudget_poly_le (S : Setup) (b : QueryBudget) {cFix cOnRest cOn : ℕ}
    (hOn : let F := AuthKindFuels.ofBudget S b
      cOn ≤ cOnRest + (8500 * bits F.K_cap + 2100))
    (hPoly : let F := AuthKindFuels.ofBudget S b
      cFix + F.M_on * cOnRest + 924 * F.M_on ^ 2 + 308 * F.M_on ≤
        498016 * (F.M_on + 1) * (F.M_on + 1) +
          2 ^ 15 * (F.M_on + 1) * (F.M_dh + F.M_sess) +
          2 ^ 10 * (F.M_on + F.M_off + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) +
          2 ^ 13 * F.M_off * F.M_on + 2 ^ 11 * F.M_dh ^ 2 + 2 ^ 8 * F.M_dh * F.M_sess) :
    let F := AuthKindFuels.ofBudget S b
    cFix + authKindCounts b 0 * cOn + authKindCounts b 1 * (4420 * bits F.K_cap + 1750) ≤
      stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot) := by
  intro F
  refine authCore_splitBudget_le S b ?_
  have hSub : 924 * F.M_on ^ 2 + 308 * F.M_on ≤ 498016 * (F.M_on + 1) * (F.M_on + 1) := by nlinarith
  have hOnM : F.M_on * cOn ≤ F.M_on * cOnRest + F.M_on * (8500 * bits F.K_cap + 2100) := by
    have hm := Nat.mul_le_mul_left F.M_on hOn
    have he : F.M_on * (cOnRest + (8500 * bits F.K_cap + 2100)) =
        F.M_on * cOnRest + F.M_on * (8500 * bits F.K_cap + 2100) := by nat_ring
    rw [he] at hm; exact hm
  dsimp only [F] at hPoly hOnM hSub ⊢; omega

private theorem roFixed_shadow_arm_cost_le {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    (cap : ℕ) {s0 sh : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (fsE : Expr pqAtomicOps (PB 192 :: s0 :: Γ) authFixedShadowStTy)
    (rebE : Expr pqAtomicOps (.prod authRespAtomicTy authFixedShadowStTy :: PB 192 :: s0 :: Γ) s0)
    (hfs : fsE.cost ≤ 40) (hreb : rebE.cost ≤ 120) :
    (shadowArmC (sh := sh) (.bind (roFixedShadowArmC A cap fsE .v0)
      (.ret (.pair (.fst .v0) rebE)))).cost ≤ 4420 * bits cap + 1726 := by
  have h := roFixedShadowArmC_cost_le A cap fsE .v0
  simp only [shadowArmC_cost, Comp.cost, Expr.cost, Expr.v0] at h ⊢; bound_solve

private theorem roRootFixed_shadow_arm_cost_le {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    (cap : ℕ) {s0 sh : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (fsE : Expr pqAtomicOps (.prod (PB 32) (PB 32) :: s0 :: Γ) authFixedShadowStTy)
    (rebE : Expr pqAtomicOps
      (.prod authRespAtomicTy authFixedShadowStTy :: .prod (PB 32) (PB 32) :: s0 :: Γ) s0)
    (hfs : fsE.cost ≤ 40) (hreb : rebE.cost ≤ 120) :
    (shadowArmC (sh := sh) (.bind (roRootFixedShadowArmC A cap fsE .v0)
      (.ret (.pair (.fst .v0) rebE)))).cost ≤ 4420 * bits cap + 1726 := by
  have h := roRootFixedShadowArmC_cost_le A cap fsE .v0
  simp only [shadowArmC_cost, Comp.cost, Expr.cost, Expr.v0] at h ⊢; bound_solve

private theorem roBase_arm_cost_le {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    (cap : ℕ) {s0 : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (bsE : Expr pqAtomicOps (PB 192 :: s0 :: Γ) authBaseShadowStTy)
    (rebE : Expr pqAtomicOps (.prod authRespAtomicTy authBaseShadowStTy :: PB 192 :: s0 :: Γ) s0)
    (hbs : bsE.cost ≤ 40) (hreb : rebE.cost ≤ 120) :
    (Comp.bind (roBaseShadowArmC A cap bsE .v0) (.ret (.pair (.fst .v0) rebE))).cost ≤
      4420 * bits cap + 1726 := by
  have h := roBaseShadowArmC_cost_le A cap bsE .v0
  simp only [Comp.cost, Expr.cost, Expr.v0] at h ⊢; bound_solve

private theorem roRootBase_arm_cost_le {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    (cap : ℕ) {s0 : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (bsE : Expr pqAtomicOps (.prod (PB 32) (PB 32) :: s0 :: Γ) authBaseShadowStTy)
    (rebE : Expr pqAtomicOps
      (.prod authRespAtomicTy authBaseShadowStTy :: .prod (PB 32) (PB 32) :: s0 :: Γ) s0)
    (hbs : bsE.cost ≤ 40) (hreb : rebE.cost ≤ 120) :
    (Comp.bind (roRootBaseShadowArmC A cap bsE .v0) (.ret (.pair (.fst .v0) rebE))).cost ≤
      4420 * bits cap + 1726 := by
  have h := roRootBaseShadowArmC_cost_le A cap bsE .v0
  simp only [Comp.cost, Expr.cost, Expr.v0] at h ⊢; bound_solve

private theorem wrapInl_arm_cost_le {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {A B : Ty pqAtomicSig} {c : Comp pqAtomicOps I Γ A} {K : ℕ}
    (hc : c.cost ≤ K) :
    (Comp.bind c (.ret (.inl .v0 : Expr pqAtomicOps (A :: Γ) (.sum A B)))).cost ≤ K + 4 := by
  simp only [Comp.cost, Expr.cost, Expr.v0]; bound_solve

/-- Concrete split-cost certificate for `prfCk1KeyKindProgH` (`Auth.ck`). -/
def prfCk1KeyKindProgH_splitCert (S : Setup) (b : QueryBudget) :
    SplitCost1Cert (prfCk1KeyKindProgH S b) authQueryKind (authKindCounts b)
      (stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) :=
  let F := AuthKindFuels.ofBudget S b
  { cFix := (1100 + 2 * Nat.log 2 S.N_sess_tot) +
      (204 + 620 * F.M_dh + 1632 * F.M_dh ^ 2 + 150 * F.M_on + 14267 * F.M_on ^ 2)
    cOn := 125000 + 20300 * F.K_on + 42000 * min F.K_on S.N_dh + 797 * F.K_ro +
      (8500 * bits F.K_cap + 2162)
    cOff := 4420 * bits F.K_cap + 1750
    fix_le := by
      have hI := prfCkKindInitC_cost_le S b
      have hF := prfCkKindFinishC_cost_le S F
      rw [AuthKindFuels.min_K_on_N_dh S b, AuthKindFuels.K_on_eq_M_on S b] at hF
      simp only [prfCk1KeyKindProgH, shadowInitC_cost, shadowFstC_cost, Expr.cost]
      dsimp only [F] at hF ⊢; bound_solve
    on_le := fun _ _ _ => (costAtS_le_cost _ _).trans (prfCkKindHandleC_cost_le S F)
    off_le := fun _ _ ht => by
      dsimp only [prfCk1KeyKindProgH, prfCkKindHandleC]
      refine (dispatchAuthQ_v1_costAtS_kind1_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ ht
        (roFixed_shadow_arm_cost_le aiAuthPrim F.K_cap _ _ (by simp [Expr.cost, Expr.v1])
          (by simp [ckRebuildE, Expr.cost, Expr.v0, Expr.v2]))
        (roRootFixed_shadow_arm_cost_le aiAuthPrim F.K_cap _ _ (by simp [Expr.cost, Expr.v1])
          (by simp [ckRebuildE, Expr.cost, Expr.v0, Expr.v2]))).trans (by bound_solve)
    split_le := by
      refine authCore_splitBudget_poly_le S b
        (cOnRest := 125062 + 30329 * F.M_on + 32768 * F.M_dh + 797 * F.M_off) ?_ ?_
      · have hKon := AuthKindFuels.K_on_eq_M_on S b
        have hKdh := AuthKindFuels.min_K_on_N_dh S b
        have hKro := AuthKindFuels.K_ro_le_sum S b
        have hMdh := ofBudget_M_dh_le_M_on S b
        dsimp only [F] at hKon hKdh hKro hMdh ⊢; rw [hKdh, hKon]; bound_solve
      · dsimp only [F]; nlinarith }

/-- Concrete split-cost certificate for `prfMsgKeys1KeyKindProgH` (`Auth.mk`). -/
def prfMsgKeys1KeyKindProgH_splitCert (S : Setup) (b : QueryBudget) :
    SplitCost1Cert (prfMsgKeys1KeyKindProgH S b) authQueryKind (authKindCounts b)
      (stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) :=
  let F := AuthKindFuels.ofBudget S b
  { cFix := (1100 + 4 * Nat.log 2 S.N_sess_tot) +
      (204 + 620 * F.M_dh + 1632 * F.M_dh ^ 2 + 150 * F.M_on + 14267 * F.M_on ^ 2)
    cOn := 209500 + 20300 * F.K_on + 73500 * min F.K_on S.N_dh + 797 * F.K_ro +
      (8500 * bits F.K_cap + 2375)
    cOff := 4420 * bits F.K_cap + 1750
    fix_le := by
      have hI := prfMkKindInitC_cost_le S b
      have hF := prfMkKindFinishC_cost_le S F
      rw [AuthKindFuels.min_K_on_N_dh S b, AuthKindFuels.K_on_eq_M_on S b] at hF
      simp only [prfMsgKeys1KeyKindProgH, shadowInitC_cost, shadowFstC_cost, Expr.cost]
      dsimp only [F] at hF ⊢; bound_solve
    on_le := fun _ _ _ => (costAtS_le_cost _ _).trans (prfMkKindHandleC_cost_le S F)
    off_le := fun _ _ ht => by
      dsimp only [prfMsgKeys1KeyKindProgH, prfMkKindHandleC]
      refine (dispatchAuthQ_v1_costAtS_kind1_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ ht
        (roFixed_shadow_arm_cost_le aiPrfMk F.K_cap _ _ (by simp [Expr.cost, Expr.v1])
          (by simp [mkRebuildE, Expr.cost, Expr.v0, Expr.v2]))
        (roRootFixed_shadow_arm_cost_le aiPrfMk F.K_cap _ _ (by simp [Expr.cost, Expr.v1])
          (by simp [mkRebuildE, Expr.cost, Expr.v0, Expr.v2]))).trans (by bound_solve)
    split_le := by
      refine authCore_splitBudget_poly_le S b
        (cOnRest := 209775 + 61829 * F.M_on + 32768 * F.M_dh + 797 * F.M_off) ?_ ?_
      · have hKon := AuthKindFuels.K_on_eq_M_on S b
        have hKdh := AuthKindFuels.min_K_on_N_dh S b
        have hKro := AuthKindFuels.K_ro_le_sum S b
        have hMdh := ofBudget_M_dh_le_M_on S b
        dsimp only [F] at hKon hKdh hKro hMdh ⊢; rw [hKdh, hKon]; bound_solve
      · dsimp only [F]; nlinarith }

/-- Concrete split-cost certificate for `prfHmac1KeyKindProgH` (`Auth.int`). -/
def prfHmac1KeyKindProgH_splitCert (S : Setup) (b : QueryBudget) :
    SplitCost1Cert (prfHmac1KeyKindProgH S b) authQueryKind (authKindCounts b)
      (stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) :=
  let F := AuthKindFuels.ofBudget S b
  { cFix := (1100 + 4 * Nat.log 2 S.N_sess_tot) +
      (104 + 52090 * F.M_on + 208035 * F.M_on ^ 2)
    cOn := 1024000 + 162000 * F.K_on + 3300 * min F.K_on S.N_dh + 15500 * min F.K_on S.N_sess_tot +
      1111 * F.K_ro + (8500 * bits F.K_cap + 2080)
    cOff := 4420 * bits F.K_cap + 1750
    fix_le := by
      have hI := prfHmacKindInitC_cost_le S b
      have hF := prfHmacKindFinishC_cost_le F
      rw [AuthKindFuels.K_on_eq_M_on S b] at hF
      simp only [prfHmac1KeyKindProgH, shadowInitC_cost, shadowFstC_cost, Expr.cost]
      dsimp only [F] at hF ⊢; bound_solve
    on_le := fun _ _ _ => (costAtS_le_cost _ _).trans (prfHmacKindHandleC_cost_le S F)
    off_le := fun _ _ ht => by
      dsimp only [prfHmac1KeyKindProgH, prfHmacKindHandleC]
      refine (dispatchAuthQ_v1_costAtS_kind1_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ ht
        (roFixed_shadow_arm_cost_le aiPrfHmac F.K_cap _ _ (by simp [Expr.cost, Expr.v1])
          (by simp [hmRebuildE, Expr.cost, Expr.v0, Expr.v2]))
        (roRootFixed_shadow_arm_cost_le aiPrfHmac F.K_cap _ _ (by simp [Expr.cost, Expr.v1])
          (by simp [hmRebuildE, Expr.cost, Expr.v0, Expr.v2]))).trans (by bound_solve)
    split_le := by
      refine authCore_splitBudget_poly_le S b
        (cOnRest := 1024000 + 163111 * F.M_on + 3300 * F.M_dh + 15500 * F.M_sess + 1111 * F.M_off)
        ?_ ?_
      · have hKon := AuthKindFuels.K_on_eq_M_on S b
        have hKdh := AuthKindFuels.min_K_on_N_dh S b
        have hKs := AuthKindFuels.min_K_on_N_sess_tot S b
        have hKro := AuthKindFuels.K_ro_le_sum S b
        dsimp only [F] at hKon hKdh hKs hKro ⊢; rw [hKdh, hKs, hKon]; bound_solve
      · have hMM : F.M_on ≤ F.M_on ^ 2 := Nat.le_self_pow (by decide) _
        dsimp only [F] at hMM ⊢; nlinarith }

/-- Concrete split-cost certificate for `aeadCpa1KeyKindProgH` (`Auth.cpa`). -/
def aeadCpa1KeyKindProgH_splitCert (S : Setup) (b : QueryBudget) :
    SplitCost2Cert (aeadCpa1KeyKindProgH S b) authQueryKind (authKindCounts b)
      (stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) :=
  let F := AuthKindFuels.ofBudget S b
  { cFix := (1100 + 2 * Nat.log 2 S.N_sess_tot) + 25004 + 38800 +
      (204 + 620 * F.M_dh + 1632 * F.M_dh ^ 2 + 150 * F.M_on + 14267 * F.M_on ^ 2)
    cOn := 137100 + 6100 * F.K_on + 2400 * min F.K_on S.N_dh + 11300 * min F.K_on S.N_sess_tot +
      797 * F.K_ro + (8500 * bits F.K_cap + 2430)
    cOff := 4420 * bits F.K_cap + 1750
    fix_le := by
      have hI := cpaKindInitC_cost_le S b
      have hD := cpaKindChDoneC_cost_le
      have hR := cpaKindResumeC_cost_le S
      have hF := cpaKindFinishC_cost_le S F
      rw [AuthKindFuels.min_K_on_N_dh S b, AuthKindFuels.K_on_eq_M_on S b] at hF
      simp only [aeadCpa1KeyKindProgH, shadowInitC_cost, shadowFstC_cost, Expr.cost]
      dsimp only [F] at hF ⊢; bound_solve
    pre_on_le := fun _ _ _ => (costAtS_le_cost _ _).trans (cpaKindHandlePreC_cost_le S F)
    post_on_le := fun _ _ _ => (costAtS_le_cost _ _).trans (cpaKindHandlePostC_cost_le S F)
    pre_off_le := fun _ _ ht => by
      dsimp only [aeadCpa1KeyKindProgH, cpaKindHandlePreC]
      refine (dispatchAuthQ_v1_costAtS_kind1_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ ht
        (wrapInl_arm_cost_le (roFixed_shadow_arm_cost_le aiAuthPrim F.K_cap _ _
          (by simp [Expr.cost, Expr.v1]) (by simp [cpaRebuildE, Expr.cost, Expr.v0, Expr.v2])))
        (wrapInl_arm_cost_le (roRootFixed_shadow_arm_cost_le aiAuthPrim F.K_cap _ _
          (by simp [Expr.cost, Expr.v1]) (by simp [cpaRebuildE, Expr.cost, Expr.v0, Expr.v2])))).trans
        (by bound_solve)
    post_off_le := fun _ _ ht => by
      dsimp only [aeadCpa1KeyKindProgH, cpaKindHandlePostC]
      refine (dispatchAuthQ_v1_costAtS_kind1_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ ht
        (roFixed_shadow_arm_cost_le aiAuthPrim F.K_cap _ _ (by simp [Expr.cost, Expr.v1])
          (by simp [cpaRebuildE, Expr.cost, Expr.v0, Expr.v2]))
        (roRootFixed_shadow_arm_cost_le aiAuthPrim F.K_cap _ _ (by simp [Expr.cost, Expr.v1])
          (by simp [cpaRebuildE, Expr.cost, Expr.v0, Expr.v2]))).trans (by bound_solve)
    split_le := by
      refine authCore_splitBudget_poly_le S b
        (cOnRest := 137430 + 6897 * F.M_on + 2400 * F.M_dh + 11300 * F.M_sess + 797 * F.M_off)
        ?_ ?_
      · have hKon := AuthKindFuels.K_on_eq_M_on S b
        have hKdh := AuthKindFuels.min_K_on_N_dh S b
        have hKs := AuthKindFuels.min_K_on_N_sess_tot S b
        have hKro := AuthKindFuels.K_ro_le_sum S b
        dsimp only [F] at hKon hKdh hKs hKro ⊢; rw [hKdh, hKs, hKon]; bound_solve
      · dsimp only [F]; nlinarith }

/-- Concrete split-cost certificate for `shcrAuth1KeyKindProgH` (`Auth.shcr`). -/
def shcrAuth1KeyKindProgH_splitCert (S : Setup) (b : QueryBudget) :
    SplitCost2Cert (shcrAuth1KeyKindProgH S b) authQueryKind (authKindCounts b)
      (stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) :=
  let F := AuthKindFuels.ofBudget S b
  { cFix := (1200 + 8 * Nat.log 2 S.N_dh + 8 * Nat.log 2 S.N_sess_tot) + 100 +
      (121500 + 6000 * F.K_on1 + 797 * F.K_ro + (8500 * bits F.K_cap + 2100)) +
      (200 + 18000 * F.M_on)
    cOn := 164522 + 6000 * F.K_on + 3200 * min F.K_on S.N_dh + 797 * F.K_ro +
      (8500 * bits F.K_cap + 2080)
    cOff := 4420 * bits F.K_cap + 1750
    fix_le := by
      have hI := shcrKindInitC_cost_le S b
      have hD := shcrKindChDoneC_cost_le S F
      have hR := shcrKindResumeC_cost_le S F
      have hF := shcrKindFinishC_cost_le S F
      rw [AuthKindFuels.K_on_eq_M_on S b] at hF
      dsimp only [shcrAuth1KeyKindProgH, F] at hI hD hR hF ⊢; bound_solve
    pre_on_le := fun _ _ _ => (costAtS_le_cost _ _).trans (shcrKindHandlePreC_cost_le S F)
    post_on_le := fun _ _ _ =>
      (costAtS_le_cost _ _).trans ((shcrKindHandlePostC_cost_le S F).trans (by bound_solve))
    pre_off_le := fun _ _ ht => by
      dsimp only [shcrAuth1KeyKindProgH, shcrKindHandlePreC]
      refine (dispatchAuthQ_v1_costAtS_kind1_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ ht
        (wrapInl_arm_cost_le (roBase_arm_cost_le aiAuthPrim F.K_cap _ _
          (by simp [Expr.cost, Expr.v1]) (by simp [Expr.cost, Expr.v0, Expr.v2])))
        (wrapInl_arm_cost_le (roRootBase_arm_cost_le aiAuthPrim F.K_cap _ _
          (by simp [Expr.cost, Expr.v1]) (by simp [Expr.cost, Expr.v0, Expr.v2])))).trans
        (by bound_solve)
    post_off_le := fun _ _ ht => by
      dsimp only [shcrAuth1KeyKindProgH, shcrKindHandlePostC]
      refine (dispatchAuthQ_v1_costAtS_kind1_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ ht
        (roBase_arm_cost_le aiAuthPrim F.K_cap _ _
          (by simp [Expr.cost, Expr.v1]) (by simp [Expr.cost, Expr.v0, Expr.v2]))
        (roRootBase_arm_cost_le aiAuthPrim F.K_cap _ _
          (by simp [Expr.cost, Expr.v1]) (by simp [Expr.cost, Expr.v0, Expr.v2]))).trans
        (by bound_solve)
    split_le := by
      rw [← stepCostBudgetSplit_eq_RAM]
      have hKon := AuthKindFuels.K_on_eq_M_on S b
      have hKon1 : F.K_on1 ≤ F.M_on + 1 := Nat.min_le_right _ _
      have hKro := AuthKindFuels.K_ro_le_sum S b
      have hMdh := AuthKindFuels.min_K_on_N_dh S b
      have hAvl := avl_split_budget_twoStage_le F.M_on F.M_off
      have hBitsLe : bits F.K_cap ≤ F.M_off + 2 * F.M_on + 1 :=
        Nat.succ_le_of_lt (Nat.log_lt_self 2 (Nat.succ_ne_zero (F.M_off + 2 * F.M_on)))
      change _ + F.M_on * _ + F.M_off * _ ≤ _
      dsimp only [F] at hKon1 hKro hAvl hBitsLe ⊢
      rw [hMdh, hKon]
      have hOn : (AuthKindFuels.ofBudget S b).M_on *
            (164522 + 6000 * (AuthKindFuels.ofBudget S b).M_on +
              3200 * (AuthKindFuels.ofBudget S b).M_dh +
              797 * (AuthKindFuels.ofBudget S b).K_ro +
              (8500 * bits (AuthKindFuels.ofBudget S b).K_cap + 2080)) ≤
          (AuthKindFuels.ofBudget S b).M_on *
            (164522 + 6797 * (AuthKindFuels.ofBudget S b).M_on +
              3200 * (AuthKindFuels.ofBudget S b).M_dh +
              797 * (AuthKindFuels.ofBudget S b).M_off +
              (8500 * bits (AuthKindFuels.ofBudget S b).K_cap + 2100)) :=
        Nat.mul_le_mul_left _ (by omega)
      have hRes : 121500 + 6000 * (AuthKindFuels.ofBudget S b).K_on1 +
            797 * (AuthKindFuels.ofBudget S b).K_ro +
            (8500 * bits (AuthKindFuels.ofBudget S b).K_cap + 2100) ≤
          127500 + 6797 * (AuthKindFuels.ofBudget S b).M_on +
            797 * (AuthKindFuels.ofBudget S b).M_off +
            (8500 * bits (AuthKindFuels.ofBudget S b).K_cap + 2100) := by omega
      refine le_trans ?_
        (le_stepCostBudgetSplit_of_lead_le stepCostLead_floor_le S b (b.q_ro + b.q_roRoot))
      change ((1200 + 8 * Nat.log 2 S.N_dh + 8 * Nat.log 2 S.N_sess_tot) + 100 +
          (121500 + 6000 * F.K_on1 + 797 * F.K_ro + (8500 * bits F.K_cap + 2100)) +
          (200 + 18000 * F.M_on)) +
        F.M_on * (164522 + 6000 * F.M_on + 3200 * F.M_dh + 797 * F.K_ro +
          (8500 * bits F.K_cap + 2080)) + F.M_off * (4420 * bits F.K_cap + 1750) ≤
        498016 * (F.M_on + 1) * (F.M_on + 1) + 2 ^ 15 * (F.M_on + 1) * (F.M_dh + F.M_sess) +
          2 ^ 10 * (F.M_on + F.M_off + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) +
          2 ^ 13 * (F.M_off + F.M_on) * (bits F.K_cap + 4) +
          2 ^ 13 * F.M_off * F.M_on + 2 ^ 11 * F.M_dh ^ 2 + 2 ^ 8 * F.M_dh * F.M_sess
      generalize bits F.K_cap = bCap at hAvl hBitsLe hOn hRes ⊢
      generalize F.M_on = mOn at hKon1 hKro hAvl hBitsLe hOn hRes ⊢
      generalize F.M_off = mOff at hKro hAvl hBitsLe hOn hRes ⊢
      generalize F.M_dh = mDh at hOn ⊢
      generalize F.M_sess = mSess; generalize Nat.log 2 S.N_dh = lDh
      generalize Nat.log 2 S.N_sess_tot = lSess
      rcases Nat.eq_zero_or_pos mOn with rfl | hMonPos
      · simp only [Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero]
          at hAvl hOn hRes hBitsLe ⊢
        have : 0 ≤ mOff * bCap := Nat.zero_le _; nlinarith
      · have : mOff ≤ mOff * mOn := Nat.le_mul_of_pos_right mOff hMonPos; nlinarith }

/-- The `cOn` field of `prfCk1KeyKindProgH_splitCert`, exported. -/
theorem prfCk1KeyKindProgH_splitCert_cOn (S : Setup) (b : QueryBudget) :
    (prfCk1KeyKindProgH_splitCert S b).cOn =
      125000 + 20300 * (AuthKindFuels.ofBudget S b).K_on +
        42000 * min (AuthKindFuels.ofBudget S b).K_on S.N_dh +
        797 * (AuthKindFuels.ofBudget S b).K_ro +
        (8500 * bits (AuthKindFuels.ofBudget S b).K_cap + 2162) := by
  unfold prfCk1KeyKindProgH_splitCert; rfl

theorem shcrAuth1KeyKindProgH_splitCert_cOn (S : Setup) (b : QueryBudget) :
    (shcrAuth1KeyKindProgH_splitCert S b).cOn =
      164522 + 6000 * (AuthKindFuels.ofBudget S b).K_on +
        3200 * min (AuthKindFuels.ofBudget S b).K_on S.N_dh +
        797 * (AuthKindFuels.ofBudget S b).K_ro +
        (8500 * bits (AuthKindFuels.ofBudget S b).K_cap + 2080) := by
  unfold shcrAuth1KeyKindProgH_splitCert; rfl

theorem shcrAuth1KeyKindProgH_splitCert_cOff (S : Setup) (b : QueryBudget) :
    (shcrAuth1KeyKindProgH_splitCert S b).cOff =
      4420 * bits (AuthKindFuels.ofBudget S b).K_cap + 1750 := by
  unfold shcrAuth1KeyKindProgH_splitCert; rfl

theorem a1s2KindProgH_splitCert_cOn (S : Setup) (b : QueryBudget) :
    (a1s2KindProgH_splitCert S b).cOn =
      1800 * (AuthKindFuels.ofBudget S b).K_ro + 40000 * (AuthKindFuels.ofBudget S b).K_on +
        30000 * min (AuthKindFuels.ofBudget S b).K_on S.N_dh + 200026 := by
  unfold a1s2KindProgH_splitCert; rfl

theorem a1s2KindProgH_splitCert_cOff (S : Setup) (b : QueryBudget) :
    (a1s2KindProgH_splitCert S b).cOff =
      4500 * bits (AuthKindFuels.ofBudget S b).K_cap +
        1375 * (AuthKindFuels.ofBudget S b).K_on + 6026 := by
  unfold a1s2KindProgH_splitCert; rfl

end AuthCoreArms

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSplitCosts
