/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LegacySpec.Pqxdh.Security.Auth.Headline  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.Auth1KeyHeadline -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindProgs -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.AtomicSizeHonest
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKSend
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaBound
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotCost
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindShcrBounds
import Computational.Proofs.SignalPqxdh.PqxdhIoFacts
import Computational.Proofs.SignalPqxdh.AtomicLift
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeyShCrEval
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimShcr
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindEqBase
import Computational.Proofs.ReductionDsl.StepSimTwoStage
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSiggdhEq -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindCpaEq -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindPrfEq -- proof-setup: allow-public-import

/-!
# One-Key PQXDH δ `Auth` Kind-Split Reduction Bundle

Packages the per-query-kind costed reduction family `pqxdhAuth1KeyKindCostedSims` with its
syntactic resource bounds (`Auth1KeyCostedReductionBounds`), semantic query bounds
(`Auth1KeyReductionQueryBounds`), and advantage transfer lemmas into `auth1KeyKindDslFamily`.
-/

namespace Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindBundle

public section

set_option autoImplicit false

open _root_.SignalPqxdh (Setup Primitives QueryBudget BoundedAdv AuthAdversary KemShCr KemShCrAdv
  kemShCrExp sampleKemKeyGen sampleCoins32 primBaseImpl authSpec kyberCtLen kyberPkLen)
open _root_.SignalPqxdh.Security (Auth1KeyCostedReductionBounds Auth1KeyReductionQueryBounds
  Auth1KeyCostedReductionFamily shcrReductionAuth1Key primQueryBudget)
open _root_.Computational.Proofs.ReductionDsl.AtomicSizeHonest
  (pqAtomicOps_sizeHonest pqAtomicSamplers_sizeHonest)
open _root_.Computational.Proofs.ReductionDsl.StepSimTwoStage
  (twoStage_simulateQ_eval_bind_eq_of_forgetSim)
open Computational.Proofs.SignalPqxdh.AtomicLift
  (kemShCr_eq_of_state_map embedMid liftAuth2Stage_eval1 liftAuth2Stage_eval2 tlAuthPrim)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs
  (shcrAuth1KeyDslAdv shcrAuth1KeyDslProg shcrAuth1KeyDslAdv_kemShCr_eq)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase
  (shcrOldAtomicProg)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimShcr
  (shcrAuth1KeyKindProg_twoStageForgetSim)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindEqBase
  (boundedAdv_isQueryBoundP_auth)
open _root_.Proofs.SignalPqxdh.Security.PqxdhDelta (Auth1KeyDslFamily)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindProgs
  (pqxdhAuth1KeyKindCostedSims)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCost
  (a1s2KindProg_costBoundedByKind a1s2KindProg_totalCost_le_stepCostBudget
   a1s2KindProg_totalSigQueries_le a1s2KindProg_totalDdhQueries_le
   a1s2KindProg_totalPrimQueries_le a1s2KindProg_blockBounded)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKSend
  (a1g2SendKindProg_totalCost_le_stepCostBudget a1g2SendKindProg_totalSigQueries_le
   a1g2SendKindProg_totalDdhQueries_le a1g2SendKindProg_totalPrimQueries_le
   a1g2SendKindProg_blockBounded a1g2SendKindProg_costBoundedByKind)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvCost
  (a1g2RecvKindProg_costBoundedByKind a1g2RecvKindProg_totalCost_le_stepCostBudget
   a1g2RecvKindProg_totalSigQueries_le a1g2RecvKindProg_totalDdhQueries_le
   a1g2RecvKindProg_totalPrimQueries_le a1g2RecvKindProg_blockBounded)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaCost
  (aeadCpaM5_1KeyKindProg_totalCost_le_stepCostBudget aeadCpaM5_1KeyKindProg_q_prim
   aeadCpaM5_1KeyKindProg_blocks aeadCpaM5_1KeyKindProg_costByKind)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaBound
  (aeadCpaM5_1KeyKindAdv_bounded)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendCost
  (prfCkSend1KeyKindProg_totalCost_le_stepCostBudget prfCkSend1KeyKindProg_q_prim
   prfCkSend1KeyKindProg_blocks prfCkSend1KeyKindProg_costByKind
   prfMkSend1KeyKindProg_totalCost_le_stepCostBudget prfMkSend1KeyKindProg_q_prim
   prfMkSend1KeyKindProg_blocks prfMkSend1KeyKindProg_costByKind)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotCost
  (prfCkRecv1KeyKindProg_totalCost_le_stepCostBudget prfCkRecv1KeyKindProg_q_prim
   prfCkRecv1KeyKindProg_blocks prfCkRecv1KeyKindProg_costByKind
   prfMkRecv1KeyKindProg_totalCost_le_stepCostBudget prfMkRecv1KeyKindProg_q_prim
   prfMkRecv1KeyKindProg_blocks prfMkRecv1KeyKindProg_costByKind)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntCost
  (prfHmacM5_1KeyKindProg_totalCost_le_stepCostBudget prfHmacM5_1KeyKindProg_q_prim
   prfHmacM5_1KeyKindProg_blocks prfHmacM5_1KeyKindProg_costByKind)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindShcrBounds
  (shcrAuth1KeyKindProg_totalCost_le_stepCostBudget shcrAuth1KeyKindProg_q_prim
   shcrAuth1KeyKindProg_blocks shcrAuth1KeyKindProg_costByKind
   pqxdhAuth1KeyKind_shcr_bounded)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSiggdhEq
  (pqxdhAuth1KeyKind_sig_bounded pqxdhAuth1KeyKind_sig_le
   pqxdhAuth1KeyKind_gdhSend_bounded pqxdhAuth1KeyKind_gdhSend_le
   pqxdhAuth1KeyKind_gdhRecv_bounded pqxdhAuth1KeyKind_gdhRecv_le)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindCpaEq (pqxdhAuth1KeyKind_cpa_le)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindPrfEq
  (pqxdhAuth1KeyKind_ckSend_bounded pqxdhAuth1KeyKind_ckSend_le
   pqxdhAuth1KeyKind_ckRecv_bounded pqxdhAuth1KeyKind_ckRecv_le
   pqxdhAuth1KeyKind_mkSend_bounded pqxdhAuth1KeyKind_mkSend_le
   pqxdhAuth1KeyKind_mkRecv_bounded pqxdhAuth1KeyKind_mkRecv_le
   pqxdhAuth1KeyKind_int_bounded pqxdhAuth1KeyKind_int_le)

/-- Syntactic cost, query, block-size, and per-kind cost bounds for `pqxdhAuth1KeyKindCostedSims S`. -/
theorem pqxdhAuth1KeyKindCostedSims_costedBounds (S : Setup) :
    Auth1KeyCostedReductionBounds S (pqxdhAuth1KeyKindCostedSims S) where
  ops_sizeHonest      := pqAtomicOps_sizeHonest
  samp_sizeHonest     := pqAtomicSamplers_sizeHonest
  sig_ioCapSound      := Computational.Proofs.SignalPqxdh.PqxdhIoFacts.pqAtomicSig_ioCapSound
  ops_noTbl           := Computational.Proofs.SignalPqxdh.PqxdhIoFacts.pqAtomicOps_noTbl
  sig_cost            := a1s2KindProg_totalCost_le_stepCostBudget S
  shcr_cost           := shcrAuth1KeyKindProg_totalCost_le_stepCostBudget S
  gdhSend_cost        := a1g2SendKindProg_totalCost_le_stepCostBudget S
  gdhRecv_cost        := a1g2RecvKindProg_totalCost_le_stepCostBudget S
  ckSend_cost         := prfCkSend1KeyKindProg_totalCost_le_stepCostBudget S
  ckRecv_cost         := prfCkRecv1KeyKindProg_totalCost_le_stepCostBudget S
  mkSend_cost         := prfMkSend1KeyKindProg_totalCost_le_stepCostBudget S
  mkRecv_cost         := prfMkRecv1KeyKindProg_totalCost_le_stepCostBudget S
  cpa_cost            := aeadCpaM5_1KeyKindProg_totalCost_le_stepCostBudget S
  int_cost            := prfHmacM5_1KeyKindProg_totalCost_le_stepCostBudget S
  sig_q_sig           := a1s2KindProg_totalSigQueries_le S
  sig_q_ddh           := a1s2KindProg_totalDdhQueries_le S
  sig_q_prim          := a1s2KindProg_totalPrimQueries_le S
  shcr_q_prim         := shcrAuth1KeyKindProg_q_prim S
  gdhSend_q_sig       := a1g2SendKindProg_totalSigQueries_le S
  gdhSend_q_ddh       := a1g2SendKindProg_totalDdhQueries_le S
  gdhSend_q_prim      := a1g2SendKindProg_totalPrimQueries_le S
  gdhRecv_q_sig       := a1g2RecvKindProg_totalSigQueries_le S
  gdhRecv_q_ddh       := a1g2RecvKindProg_totalDdhQueries_le S
  gdhRecv_q_prim      := a1g2RecvKindProg_totalPrimQueries_le S
  ckSend_q_prim       := prfCkSend1KeyKindProg_q_prim S
  ckRecv_q_prim       := prfCkRecv1KeyKindProg_q_prim S
  mkSend_q_prim       := prfMkSend1KeyKindProg_q_prim S
  mkRecv_q_prim       := prfMkRecv1KeyKindProg_q_prim S
  cpa_q_prim          := aeadCpaM5_1KeyKindProg_q_prim S
  int_q_prim          := prfHmacM5_1KeyKindProg_q_prim S
  sig_blocks          := a1s2KindProg_blockBounded S
  shcr_blocks         := shcrAuth1KeyKindProg_blocks S
  gdhSend_blocks      := a1g2SendKindProg_blockBounded S
  gdhRecv_blocks      := a1g2RecvKindProg_blockBounded S
  ckSend_blocks       := prfCkSend1KeyKindProg_blocks S
  ckRecv_blocks       := prfCkRecv1KeyKindProg_blocks S
  mkSend_blocks       := prfMkSend1KeyKindProg_blocks S
  mkRecv_blocks       := prfMkRecv1KeyKindProg_blocks S
  cpa_blocks          := aeadCpaM5_1KeyKindProg_blocks S
  int_blocks          := prfHmacM5_1KeyKindProg_blocks S
  sig_costByKind      := a1s2KindProg_costBoundedByKind S
  shcr_costByKind     := shcrAuth1KeyKindProg_costByKind S
  gdhSend_costByKind  := a1g2SendKindProg_costBoundedByKind S
  gdhRecv_costByKind  := a1g2RecvKindProg_costBoundedByKind S
  ckSend_costByKind   := prfCkSend1KeyKindProg_costByKind S
  ckRecv_costByKind   := prfCkRecv1KeyKindProg_costByKind S
  mkSend_costByKind   := prfMkSend1KeyKindProg_costByKind S
  mkRecv_costByKind   := prfMkRecv1KeyKindProg_costByKind S
  cpa_costByKind      := aeadCpaM5_1KeyKindProg_costByKind S
  int_costByKind      := prfHmacM5_1KeyKindProg_costByKind S

/-- Semantic query bounds for `(pqxdhAuth1KeyKindCostedSims S).eval`. -/
theorem pqxdhAuth1KeyKindCostedSims_simBounds (S : Setup) :
    Auth1KeyReductionQueryBounds S (pqxdhAuth1KeyKindCostedSims S).eval where
  sig_bounded     := pqxdhAuth1KeyKind_sig_bounded S
  shcr_bounded    := pqxdhAuth1KeyKind_shcr_bounded S
  gdhSend_bounded := pqxdhAuth1KeyKind_gdhSend_bounded S
  gdhRecv_bounded := pqxdhAuth1KeyKind_gdhRecv_bounded S
  ckSend_bounded  := pqxdhAuth1KeyKind_ckSend_bounded S
  ckRecv_bounded  := pqxdhAuth1KeyKind_ckRecv_bounded S
  mkSend_bounded  := pqxdhAuth1KeyKind_mkSend_bounded S
  mkRecv_bounded  := pqxdhAuth1KeyKind_mkRecv_bounded S
  cpa_bounded     := aeadCpaM5_1KeyKindAdv_bounded S
  int_bounded     := pqxdhAuth1KeyKind_int_bounded S

theorem pqxdhAuth1KeyKind_shcr_le (Prim : Primitives) (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    KemShCr Prim (shcrReductionAuth1Key S b A) ≤
      KemShCr Prim ((pqxdhAuth1KeyKindCostedSims S).eval.shcr b A) := by
  let prog := shcrOldAtomicProg S b
  let oldAdv : KemShCrAdv := {
    State := _root_.ReductionDsl.Mid (authSpec S) Bool prog.π.denote prog.σ.denote
      (_root_.SignalPqxdh.Costed.PB 1568).denote
    choosePk pk sk := prog.eval1 (fun _ => A.1.run) (pk, sk) b.q_total false
    findCollision st ss ct := prog.eval2 st (ss, ct) b.q_total false
    q_prim := primQueryBudget S b }
  have hNew : KemShCr Prim ((pqxdhAuth1KeyKindCostedSims S).eval.shcr b A) = KemShCr Prim oldAdv := by
    have hExp : kemShCrExp Prim ((pqxdhAuth1KeyKindCostedSims S).eval.shcr b A) =
        kemShCrExp Prim oldAdv := by
      unfold kemShCrExp; dsimp only [Auth1KeyCostedReductionFamily.eval, oldAdv]
      refine congrArg (sampleKemKeyGen Prim >>= ·) (funext fun ⟨pk, sk⟩ => ?_)
      exact twoStage_simulateQ_eval_bind_eq_of_forgetSim (primBaseImpl Prim)
        (shcrAuth1KeyKindProg_twoStageForgetSim S b (pk, sk)) (fun _ => A.1.run)
        (boundedAdv_isQueryBoundP_auth S b A) b.q_total b.q_total false
        (fun pk' eval2Sim => do
          let r ← sampleCoins32
          let some (ss, ct) := Prim.kemEncaps pk' r | return false
          let ct' ← eval2Sim (ss, ct)
          return (decide (Prim.kemDecaps sk ct' = some ss) && decide (ct' ≠ ct ∨ pk' ≠ pk) &&
            decide (ct'.length = kyberCtLen ∧ pk'.length = kyberPkLen)))
    unfold KemShCr; rw [hExp]
  have hOld : KemShCr Prim oldAdv = KemShCr Prim (shcrReductionAuth1Key S b A) :=
    Eq.trans (kemShCr_eq_of_state_map Prim (shcrAuth1KeyDslAdv S b A.1) oldAdv
      (embedMid (ch := _root_.SignalPqxdh.LegacyCosted.B 1568))
      (fun pk sk => liftAuth2Stage_eval1 tlAuthPrim S (fun _ => rfl)
        (shcrAuth1KeyDslProg S b) (fun _ => A.1.run) (pk, sk) b.q_total false)
      (fun st ss ct => by
        have h2 := liftAuth2Stage_eval2 tlAuthPrim S (fun _ => rfl)
          (shcrAuth1KeyDslProg S b) st (ss, ct) b.q_total false
        change _ = id <$> _ at h2; rwa [id_map] at h2))
      (shcrAuth1KeyDslAdv_kemShCr_eq Prim S b A)
  rw [hNew, hOld]

/-- One-key `Auth` `ReductionDsl` family backed by `pqxdhAuth1KeyKindCostedSims S`. -/
@[expose] def auth1KeyKindDslFamily (S : Setup) : Auth1KeyDslFamily S where
  R              := pqxdhAuth1KeyKindCostedSims S
  bounds         := pqxdhAuth1KeyKindCostedSims_costedBounds S
  queryBounds    := pqxdhAuth1KeyKindCostedSims_simBounds S
  sig_le P b A     := pqxdhAuth1KeyKind_sig_le P S b A
  gdhSend_le P b A := pqxdhAuth1KeyKind_gdhSend_le P S b A
  gdhRecv_le P b A := pqxdhAuth1KeyKind_gdhRecv_le P S b A
  shcr_le P b A    := pqxdhAuth1KeyKind_shcr_le P S b A
  ckSend_le P b A  := pqxdhAuth1KeyKind_ckSend_le P S b A
  ckRecv_le P b A  := pqxdhAuth1KeyKind_ckRecv_le P S b A
  mkSend_le P b A  := pqxdhAuth1KeyKind_mkSend_le P S b A
  mkRecv_le P b A  := pqxdhAuth1KeyKind_mkRecv_le P S b A
  cpa_le P b A     := pqxdhAuth1KeyKind_cpa_le P S b A
  int_le P b A     := pqxdhAuth1KeyKind_int_le P S b A

end

end Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindBundle
