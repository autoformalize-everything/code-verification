/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Computational.Proofs.ReductionDsl.KindedCost
import Computational.Proofs.ReductionDsl.KindedDispatch
import Computational.Proofs.SignalPqxdh.AtomicLift
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindBoundsCommon
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigDdhBoundsCommon
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindFix
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindGapDhBoundsArms
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhProofs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndGapDhProofsBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKCost
public import Computational.Specifications.Pqxdh.Bound
public import Computational.Proofs.LegacySpec.Pqxdh.Security.Headline -- proof-setup: allow-public-import

/-!
# Syntactic Cost, Query, Size, and Block Bounds for `fgKeyInd1KeyGapDhKindAtomicProg`

Proves the syntactic total step-cost, oracle-query (`sig`, `ddh`, `prim`), program-size,
block-size, and per-query-kind step-cost bounds for `fgKeyInd1KeyGapDhKindAtomicProg` required by
`KeyIndCostedReductionBounds`.
-/

namespace Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindGapDhBounds

public section

set_option autoImplicit false

open _root_.ReductionDsl (Expr Comp CostedReduction pqSigAndDdhIface pqKeyIndCodec bits reductionSizeBudget)
open _root_.SignalPqxdh (Setup QueryBudget)
open _root_.SignalPqxdh.Security (stepCostBudget stepCostBudgetSplit primQueryBudget
  GRedBlockBounded keyIndQueryKind keyIndKindCounts
  chalIfaceSigQueryWeight chalIfaceDdhQueryWeight chalIfacePrimQueryWeight samplerZeroQueryWeight)
open _root_.SignalPqxdh.LegacyCosted (sigAndDdhOracle)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (
  wrapBase2 wrapSim2 corruptB testB revealB registerGdhB revealSpkB finishAcceptGdhC)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh (
  bindV_queries letV_queries caseOptV_queries findMV_queries foldMV_queries
  letV_queriesUB bindV_queriesUB caseOptV_queriesUB findMV_queriesUB
  gPrim_queries_wDdhGdh gPrim_queriesUB_wPrimGdh
  mkSecretPosC_chal computePosC_chal computeOptPosInitC_chal chooseInitRandC_chal
  koskBundleOkPowsC_primUB koskSenderOkPowsC_primUB
  isGameSpkC_primUB isGameOpkC_primUB partnerC_primUB
  resolveSigPkC_primUB lookupSpkSkC_primUB honestPeerC_primUB checkProvC_primUB
  findHonestC_primUB chooseInitRandC_primUB chooseRespRandC_primUB
  computePosC_primUB computeOptPosInitC_primUB mkSecretPosC_primUB mkPairPosC_primUB
  ddhEqC_primUB ddhEqOptC_primUB
  sBytes32_queriesUB sRandom64_queriesUB sDrKey96_queriesUB
  qX25519_queriesUB qX25519Base_queriesUB qIsCanonical_queriesUB qPow8_queriesUB
  qSigPkGen_queriesUB qSigSign_queriesUB qSigVerify_queriesUB
  qKemKeyGen_queriesUB qKemEncaps_queriesUB qKemDecaps_queriesUB)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (
  liftGdhComp_queries_sig liftGdhComp_queries_ddh liftGdhComp_queries_prim)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (
  initPrin1KeyActiveGdhB genSpk1KeyActiveGdhB genSpkGdhActiveB genOpkActiveGdhB)
open Computational.Proofs.SignalPqxdh.AtomicLift (
  tlSigDdhKeyInd exprRename_cost compRename_cost mapComp_queries_le samplerZeroQueryWeight_eq
  tlSigDdhKeyInd_sigW tlSigDdhKeyInd_ddhW tlSigDdhKeyInd_primW one_le_pqSigAndDdhIface_qCost)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (
  fgKeyInd1KeyGapDhKindAtomicProg gdh1KeyKindInitC gdh1KeyKindHandleC gdh1KeyKindFinishC
  gdh1KeyKindBaseInit gdhKindRoArm gdhKindInitPrinLeg gdhKindGenSpkLeg gdhKindGenOpkLeg
  gdhWrapDelegNoFgLeg gdhKindInitiateSessLeg gdhKindAcceptOpkSessLeg gdhKindAcceptNoOpkSessLeg)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (runAt2)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK (
  keyIndKFuelsOfBudget gdhLift1Key initiateGdhActiveShadowInnerB acceptOpkGdh2ShadowB
  acceptNoOpkGdhShadowB gdhFinishK extractMode0KC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKCost (
  gdhFinishK_atomic_cost_le)
open Computational.Proofs.ReductionDsl.KindedDispatch (costBoundedByKind_fin2_of_armCosts)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindGapDhBoundsArms (
  gdhOnlineArmBudget gdhKindRoArm_cost_le gdh1KeyKindHandleC_cost_le
  gdh1KeyKindHandleC_costAt_online_le gdh1KeyKindHandleC_costAt_ro_le
  fgKeyInd1KeyGapDhKindAtomicProg_size_le_aux)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindBoundsCommon (
  compRename_queries dispatchKeyIndQ_queries_le bits_le_succ_self)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigDdhBoundsCommon (
  lcSigW lcDdhW lcPrimW lcZeroWS liftSigDdhNoFgArm_queries_le liftSigDdhSessArm_queries_le
  liftSigDdhNoFgArm_primUB_le liftSigDdhSessArm_primUB_le
  liftGdhComp_primUB sigChalQ_dsl_primUB loc_wrapBase2_primUB loc_wrapSim2_primUB
  fgPatchShadowC_primUB fgPatchShadowC_chal liftGdhAtomic_sig_zero liftGdhAtomic_ddh_le liftGdhAtomic_primUB_le
  gdhKindRoArm_sigQueries gdhKindRoArm_ddhQueries_le gdhKindRoArm_primQueries_le
  initParams1KeyKindC_queries_zero gPrim_sBool_queries_wsZero
  gdh1KeyKindInitC_cost_le_split gdhProg_totalCost_le_of_bounds
  pqIoF_keyInd_sigAndDdhIface gredBlockBounded_of_cost)

private theorem gdh1KeyKindFinishC_cost_le (S : Setup) (b : QueryBudget) :
    (gdh1KeyKindFinishC S b).cost ≤
      207 * (min (keyIndKFuelsOfBudget S b).kOn S.N_dh) ^ 2 +
        207 * (keyIndKFuelsOfBudget S b).kOn * min (keyIndKFuelsOfBudget S b).kOn S.N_dh +
        198 * min (keyIndKFuelsOfBudget S b).kOn S.N_dh *
          min (keyIndKFuelsOfBudget S b).kOn S.N_sess_tot +
        1269 * min (keyIndKFuelsOfBudget S b).kOn S.N_dh +
        789 * min (keyIndKFuelsOfBudget S b).kOn S.N_sess_tot +
        6396 * (keyIndKFuelsOfBudget S b).kOff + 1255 := by
  have hF := gdhFinishK_atomic_cost_le gdhLift1Key S (keyIndKFuelsOfBudget S b)
  unfold gdh1KeyKindFinishC runAt2
  simp only [Comp.cost, compRename_cost, exprRename_cost, Expr.cost, Expr.v0, Expr.v1]
  omega

section QueryBounds
set_option allowUnsafeReducibility true
attribute [local implicit_reducible] sigAndDdhOracle
  _root_.SignalPqxdh.LegacyCosted.gapDhDdhOracle
  _root_.SignalPqxdh.LegacyCosted.pqChalIface
  _root_.SignalPqxdh.LegacyCosted.pqPrimIface
  _root_.SignalPqxdh.LegacyCosted.pqGapDhIface
  _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
  _root_.SignalPqxdh.LegacyCosted.pqSamplers

set_option linter.unusedSimpArgs false in
theorem fgKeyInd1KeyGapDhKindAtomicProg_q_sig (S : Setup) (b : QueryBudget) :
    (fgKeyInd1KeyGapDhKindAtomicProg S b).totalQueries
      chalIfaceSigQueryWeight samplerZeroQueryWeight b.q_total ≤ 2 * b.q_total := by
  have hInit : (gdh1KeyKindInitC S b).queries chalIfaceSigQueryWeight samplerZeroQueryWeight ≤ 0 := by
    unfold gdh1KeyKindInitC; simp only [Comp.queries, Nat.add_zero, samplerZeroQueryWeight_eq]
    refine (mapComp_queries_le tlSigDdhKeyInd lcSigW lcZeroWS chalIfaceSigQueryWeight tlSigDdhKeyInd_sigW _).trans ?_
    simp [gdh1KeyKindBaseInit, letV_queries, bindV_queries, liftGdhComp_queries_sig, Comp.queries]
  have hFin : (gdh1KeyKindFinishC S b).queries chalIfaceSigQueryWeight samplerZeroQueryWeight ≤ 0 := by
    unfold gdh1KeyKindFinishC runAt2; simp only [Comp.queries, compRename_queries, Nat.zero_add]
    exact (liftGdhAtomic_sig_zero (gdhFinishK S (keyIndKFuelsOfBudget S b))).le
  have hH : (gdh1KeyKindHandleC S b).queries chalIfaceSigQueryWeight samplerZeroQueryWeight ≤ 2 := by
    unfold gdh1KeyKindHandleC; dsimp only
    apply dispatchKeyIndQ_queries_le (wS := samplerZeroQueryWeight)
    case h10 => rw [gdhKindRoArm_sigQueries]; omega
    case h11 => simp [Comp.queries]
    case h5 | h6 | h7 | h8 =>
      refine (liftSigDdhSessArm_queries_le S _ _ lcSigW _ tlSigDdhKeyInd_sigW).trans ?_
      simp [gdhKindInitiateSessLeg, gdhKindAcceptOpkSessLeg, gdhKindAcceptNoOpkSessLeg,
        letV_queries, bindV_queries, liftGdhComp_queries_sig, Comp.queries]
    all_goals
      refine (liftSigDdhNoFgArm_queries_le S _ _ lcSigW _ tlSigDdhKeyInd_sigW).trans ?_
      simp [gdhKindInitPrinLeg, initPrin1KeyActiveGdhB, gdhWrapDelegNoFgLeg, gdhKindGenSpkLeg,
        genSpk1KeyActiveGdhB, gdhKindGenOpkLeg, genOpkActiveGdhB, letV_queries, bindV_queries, caseOptV_queries,
        liftGdhComp_queries_sig, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.sigChalQ_dsl_queries_sig,
        Comp.queries]
  have := Nat.mul_le_mul_left b.q_total hH
  dsimp only [CostedReduction.totalQueries, fgKeyInd1KeyGapDhKindAtomicProg]; omega

set_option linter.unusedSimpArgs false in
theorem fgKeyInd1KeyGapDhKindAtomicProg_q_ddh (S : Setup) (b : QueryBudget) :
    (fgKeyInd1KeyGapDhKindAtomicProg S b).totalQueries
      chalIfaceDdhQueryWeight samplerZeroQueryWeight b.q_total ≤
      4 * b.q_total ^ 2 + b.q_total + S.N_dh + S.N_sess_tot := by
  have hInit : (gdh1KeyKindInitC S b).queries chalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 0 := by
    unfold gdh1KeyKindInitC; simp only [Comp.queries, Nat.add_zero, samplerZeroQueryWeight_eq]
    refine (mapComp_queries_le tlSigDdhKeyInd lcDdhW lcZeroWS chalIfaceDdhQueryWeight tlSigDdhKeyInd_ddhW _).trans ?_
    simp [gdh1KeyKindBaseInit, letV_queries, bindV_queries, liftGdhComp_queries_ddh,
      initParams1KeyKindC_queries_zero, gPrim_sBool_queries_wsZero, Comp.queries]
  have hfOn : (keyIndKFuelsOfBudget S b).kOn ≤ b.q_total := Nat.min_le_right _ _
  have hfOff : (keyIndKFuelsOfBudget S b).kOff ≤ b.q_total := Nat.min_le_right _ _
  have hfFg : (keyIndKFuelsOfBudget S b).kFg ≤ b.q_total := Nat.min_le_left _ _
  have hfOnD : min (keyIndKFuelsOfBudget S b).kOn S.N_dh ≤ S.N_dh := Nat.min_le_right _ _
  have hfOnS : min (keyIndKFuelsOfBudget S b).kOn S.N_sess_tot ≤ S.N_sess_tot := Nat.min_le_right _ _
  have hFin : (gdh1KeyKindFinishC S b).queries chalIfaceDdhQueryWeight samplerZeroQueryWeight ≤
      b.q_total + S.N_dh + S.N_sess_tot := by
    unfold gdh1KeyKindFinishC runAt2; simp only [Comp.queries, compRename_queries, Nat.zero_add]
    refine (liftGdhAtomic_ddh_le (gdhFinishK S (keyIndKFuelsOfBudget S b))).trans ?_
    simp only [gdhFinishK, extractMode0KC,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.logFindC,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.spkPowsC,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.findMapStepC,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initDh1CandC,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.respDh1CandC,
      letV_queries, bindV_queries, caseOptV_queries, findMV_queries,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh.mapMV_queries, foldMV_queries,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh.ddhQ_queries_wDdhGdh,
      gPrim_queries_wDdhGdh, Comp.queries, Nat.mul_one, Nat.mul_zero,
      Nat.add_zero, Nat.zero_add, Nat.max_zero, max_self]; omega
  have hH : (gdh1KeyKindHandleC S b).queries chalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 4 * b.q_total := by
    unfold gdh1KeyKindHandleC; dsimp only
    apply dispatchKeyIndQ_queries_le (wS := samplerZeroQueryWeight)
    case h10 => exact (gdhKindRoArm_ddhQueries_le S _).trans (by omega)
    case h11 => simp [Comp.queries]
    case h5 | h6 | h7 | h8 =>
      refine (liftSigDdhSessArm_queries_le S _ _ lcDdhW _ tlSigDdhKeyInd_ddhW).trans ?_
      simp only [gdhKindInitiateSessLeg, initiateGdhActiveShadowInnerB, gdhKindAcceptOpkSessLeg,
        acceptOpkGdh2ShadowB, gdhKindAcceptNoOpkSessLeg, acceptNoOpkGdhShadowB, finishAcceptGdhC,
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.acceptOpkGdhCoreShadowB,
        letV_queries, bindV_queries, caseOptV_queries, liftGdhComp_queries_ddh, gPrim_queries_wDdhGdh,
        computePosC_chal, computeOptPosInitC_chal, mkSecretPosC_chal, fgPatchShadowC_chal,
        chooseInitRandC_chal, _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh.chooseRespRandC_chal,
        Comp.queries]; omega
    all_goals
      refine (liftSigDdhNoFgArm_queries_le S _ _ lcDdhW _ tlSigDdhKeyInd_ddhW).trans ?_
      simp only [gdhKindInitPrinLeg, initPrin1KeyActiveGdhB, gdhWrapDelegNoFgLeg, wrapBase2, wrapSim2,
        gdhKindGenSpkLeg, genSpk1KeyActiveGdhB, genSpkGdhActiveB, gdhKindGenOpkLeg, genOpkActiveGdhB,
        registerGdhB, letV_queries, bindV_queries, caseOptV_queries, liftGdhComp_queries_ddh,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.sigChalQ_dsl_queries_ddh,
        gPrim_queries_wDdhGdh, Comp.queries]; omega
  have := Nat.mul_le_mul_left b.q_total hH
  dsimp only [CostedReduction.totalQueries, fgKeyInd1KeyGapDhKindAtomicProg]; nlinarith

set_option linter.unusedSimpArgs false in
private theorem gdhSessLegs_primUB (S : Setup)
    (f : Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.KeyIndKFuels) :
    (∀ hasOpk, (gdhKindInitiateSessLeg S f hasOpk).queriesUB lcPrimW lcZeroWS ≤
      160 + 76 * min f.kOn S.N_dh + 16 * min f.kOn S.N_sess_tot) ∧
    (gdhKindAcceptOpkSessLeg S f).queriesUB lcPrimW lcZeroWS ≤
      160 + 76 * min f.kOn S.N_dh + 16 * min f.kOn S.N_sess_tot ∧
    (gdhKindAcceptNoOpkSessLeg S f).queriesUB lcPrimW lcZeroWS ≤
      160 + 76 * min f.kOn S.N_dh + 16 * min f.kOn S.N_sess_tot := by
  refine ⟨fun hasOpk => ?_, ?_, ?_⟩
  all_goals
    simp only [gdhKindInitiateSessLeg, initiateGdhActiveShadowInnerB, gdhKindAcceptOpkSessLeg, acceptOpkGdh2ShadowB,
      gdhKindAcceptNoOpkSessLeg, acceptNoOpkGdhShadowB, finishAcceptGdhC,
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.acceptOpkGdhCoreShadowB,
      letV_queriesUB, bindV_queriesUB, caseOptV_queriesUB, findMV_queriesUB, liftGdhComp_primUB,
      gPrim_queriesUB_wPrimGdh, isGameSpkC_primUB, isGameOpkC_primUB, partnerC_primUB, honestPeerC_primUB,
      koskBundleOkPowsC_primUB, koskSenderOkPowsC_primUB, resolveSigPkC_primUB, lookupSpkSkC_primUB,
      checkProvC_primUB, findHonestC_primUB, chooseInitRandC_primUB, chooseRespRandC_primUB, computePosC_primUB,
      computeOptPosInitC_primUB, mkSecretPosC_primUB, mkPairPosC_primUB, ddhEqC_primUB, ddhEqOptC_primUB,
      fgPatchShadowC_primUB, sBytes32_queriesUB, sDrKey96_queriesUB, qX25519_queriesUB, qX25519Base_queriesUB,
      qIsCanonical_queriesUB, qPow8_queriesUB, qSigVerify_queriesUB, qKemEncaps_queriesUB, qKemDecaps_queriesUB,
      Comp.queriesUB]; omega

set_option linter.unusedSimpArgs false in
theorem fgKeyInd1KeyGapDhKindAtomicProg_q_prim (S : Setup) (b : QueryBudget) :
    (fgKeyInd1KeyGapDhKindAtomicProg S b).totalQueries
      chalIfacePrimQueryWeight samplerZeroQueryWeight b.q_total ≤ primQueryBudget S b := by
  have hInit : (gdh1KeyKindInitC S b).queries chalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 0 := by
    unfold gdh1KeyKindInitC; simp only [Comp.queries, Nat.add_zero, samplerZeroQueryWeight_eq]
    refine (mapComp_queries_le tlSigDdhKeyInd lcPrimW lcZeroWS chalIfacePrimQueryWeight tlSigDdhKeyInd_primW _).trans ?_
    simp [gdh1KeyKindBaseInit, letV_queries, bindV_queries, liftGdhComp_queries_prim,
      initParams1KeyKindC_queries_zero, gPrim_sBool_queries_wsZero, Comp.queries]
  have hfOnD : min (keyIndKFuelsOfBudget S b).kOn S.N_dh ≤ S.N_dh := Nat.min_le_right _ _
  have hfOnS : min (keyIndKFuelsOfBudget S b).kOn S.N_sess_tot ≤ S.N_sess_tot := Nat.min_le_right _ _
  have hFin : (gdh1KeyKindFinishC S b).queries chalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      3 * S.N_dh + S.N_sess_tot := by
    unfold gdh1KeyKindFinishC runAt2; simp only [Comp.queries, compRename_queries, Nat.zero_add]
    refine (liftGdhAtomic_primUB_le (gdhFinishK S (keyIndKFuelsOfBudget S b))).trans ?_
    simp only [gdhFinishK, extractMode0KC,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.logFindC,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.spkPowsC,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.findMapStepC,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initDh1CandC,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.respDh1CandC,
      letV_queriesUB, bindV_queriesUB, caseOptV_queriesUB, findMV_queriesUB,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh.mapMV_queriesUB,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh.foldMV_queriesUB,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh.ddhQ_queriesUB_wPrimGdh,
      gPrim_queriesUB_wPrimGdh, qPow8_queriesUB, qX25519_queriesUB, Comp.queriesUB]; linarith
  obtain ⟨hSInit, hS7, hS8⟩ := gdhSessLegs_primUB S (keyIndKFuelsOfBudget S b)
  have hH : (gdh1KeyKindHandleC S b).queries chalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      160 + 76 * S.N_dh + 16 * S.N_sess_tot := by
    unfold gdh1KeyKindHandleC; dsimp only
    apply dispatchKeyIndQ_queries_le (wS := samplerZeroQueryWeight)
    case h10 => exact (gdhKindRoArm_primQueries_le S _).trans (by omega)
    case h11 => simp [Comp.queries]
    case h5 => exact (liftSigDdhSessArm_primUB_le S _ _).trans ((hSInit true).trans (by omega))
    case h6 => exact (liftSigDdhSessArm_primUB_le S _ _).trans ((hSInit false).trans (by omega))
    case h7 => exact (liftSigDdhSessArm_primUB_le S _ _).trans (hS7.trans (by omega))
    case h8 => exact (liftSigDdhSessArm_primUB_le S _ _).trans (hS8.trans (by omega))
    all_goals
      refine (liftSigDdhNoFgArm_primUB_le S _ _).trans ?_
      simp only [gdhKindInitPrinLeg, initPrin1KeyActiveGdhB, gdhWrapDelegNoFgLeg, gdhKindGenSpkLeg,
        genSpk1KeyActiveGdhB, genSpkGdhActiveB, gdhKindGenOpkLeg, genOpkActiveGdhB,
        corruptB, testB, revealB, registerGdhB, revealSpkB,
        loc_wrapBase2_primUB, loc_wrapSim2_primUB, letV_queriesUB, bindV_queriesUB, caseOptV_queriesUB,
        liftGdhComp_primUB, gPrim_queriesUB_wPrimGdh, sigChalQ_dsl_primUB,
        sBytes32_queriesUB, sRandom64_queriesUB, qX25519Base_queriesUB, qPow8_queriesUB,
        qSigSign_queriesUB, qKemKeyGen_queriesUB, Comp.queriesUB]; omega
  have := Nat.mul_le_mul_left b.q_total hH
  dsimp only [CostedReduction.totalQueries, fgKeyInd1KeyGapDhKindAtomicProg]
  unfold primQueryBudget; nlinarith

end QueryBounds

theorem fgKeyInd1KeyGapDhKindAtomicProg_size_le (S : Setup) (b : QueryBudget) :
    (fgKeyInd1KeyGapDhKindAtomicProg S b).size ≤ reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) :=
  fgKeyInd1KeyGapDhKindAtomicProg_size_le_aux S b

theorem fgKeyInd1KeyGapDhKindAtomicProg_totalCost_le (S : Setup) (b : QueryBudget) :
    (fgKeyInd1KeyGapDhKindAtomicProg S b).totalCost b.q_total ≤ stepCostBudget S b := by
  let q := b.q_total
  let f := keyIndKFuelsOfBudget S b
  let B := 15000 * q + 25500 * min q S.N_dh + 23500 * min q S.N_sess_tot + 102000
  have hkOn : f.kOn ≤ q := Nat.min_le_right _ _
  have hkFg : f.kFg ≤ q := Nat.min_le_left _ _
  have hmDh : min f.kOn S.N_dh ≤ min q S.N_dh := le_min ((Nat.min_le_left _ _).trans hkOn) (Nat.min_le_right _ _)
  have hmSess : min f.kOn S.N_sess_tot ≤ min q S.N_sess_tot :=
      le_min ((Nat.min_le_left _ _).trans hkOn) (Nat.min_le_right _ _)
  have hbAvl : bits f.kAvl ≤ 3 * q + 2 := (bits_le_succ_self f.kAvl).trans (by
    dsimp only [f, keyIndKFuelsOfBudget]
    linarith [Nat.min_le_right b.q_ro q, Nat.min_le_right b.q_on q])
  have hHdl : (gdh1KeyKindHandleC S b).cost ≤ B + 27 :=
    gdh1KeyKindHandleC_cost_le S b (by unfold gdhOnlineArmBudget; dsimp only [f, B] at *; omega)
      ((gdhKindRoArm_cost_le S f).trans (by dsimp only [f, B] at *; omega))
  exact gdhProg_totalCost_le_of_bounds S b hHdl (gdh1KeyKindFinishC_cost_le S b)

theorem fgKeyInd1KeyGapDhKindAtomicProg_blocks (S : Setup) (b : QueryBudget) (ℓ : Nat) :
    GRedBlockBounded S b ℓ (fgKeyInd1KeyGapDhKindAtomicProg S b) :=
  gredBlockBounded_of_cost one_le_pqSigAndDdhIface_qCost S b ℓ (fgKeyInd1KeyGapDhKindAtomicProg S b) rfl
    (fgKeyInd1KeyGapDhKindAtomicProg_totalCost_le S b) (fgKeyInd1KeyGapDhKindAtomicProg_size_le S b)
    (pqIoF_keyInd_sigAndDdhIface S)
    (KeyInd1KeyKindFix.fgKeyInd1KeyGapDhKindAtomicProg_allOpsE_pqFixOkE S b)

theorem fgKeyInd1KeyGapDhKindAtomicProg_costByKind (S : Setup) (b : QueryBudget) :
    (fgKeyInd1KeyGapDhKindAtomicProg S b).CostBoundedByKind keyIndQueryKind (keyIndKindCounts b)
      (stepCostBudgetSplit S b b.q_ro) := by
  let M_on := min b.q_on b.q_total
  let M_off := min b.q_ro b.q_total
  let M_dh := min M_on S.N_dh
  let M_sess := min M_on S.N_sess_tot
  let bAvl := bits (M_off + 2 * M_on + 1)
  let logDh := Nat.log 2 S.N_dh
  let logSess := Nat.log 2 S.N_sess_tot
  let f := keyIndKFuelsOfBudget S b
  let c0 := 1336 * M_off + 13836 * M_on + 25500 * M_dh + 23500 * M_sess + 102026
  let c1 := 4420 * bAvl + 1345 * M_on + 8726
  refine costBoundedByKind_fin2_of_armCosts (fgKeyInd1KeyGapDhKindAtomicProg S b)
    keyIndQueryKind (keyIndKindCounts b) (c0 := c0) (c1 := c1) ?_ ?_ ?_
  · intro s t ht
    dsimp only [fgKeyInd1KeyGapDhKindAtomicProg]
    refine (gdh1KeyKindHandleC_costAt_online_le S b s t ht).trans ?_
    have hkFg : f.kFg ≤ M_on + M_off := Nat.min_le_right _ _
    have hEq : f = keyIndKFuelsOfBudget S b := rfl
    rw [← hEq]
    unfold gdhOnlineArmBudget
    dsimp only [f, keyIndKFuelsOfBudget, M_on, M_off, M_dh, M_sess, c0] at hkFg ⊢
    linarith
  · intro s t ht
    match t, ht with
    | .roQuery sec, _ =>
      dsimp only [fgKeyInd1KeyGapDhKindAtomicProg]
      refine (gdh1KeyKindHandleC_costAt_ro_le S b s sec).trans ?_
      refine (Nat.add_le_add_right (gdhKindRoArm_cost_le S (keyIndKFuelsOfBudget S b)) 26).trans ?_
      dsimp only [keyIndKFuelsOfBudget, c1, bAvl, M_off, M_on]
      omega
  · have hCodec : (pqKeyIndCodec S).codecCost = 64 := rfl
    have hUCost : pqSigAndDdhIface.uCost ≤ 90 := by decide
    have hMax0 : max pqSigAndDdhIface.uCost (c0 + (pqKeyIndCodec S).codecCost) ≤ c0 + 64 :=
      max_le (hUCost.trans (by dsimp only [c0]; omega)) (by rw [hCodec])
    have hMax1 : max pqSigAndDdhIface.uCost (c1 + (pqKeyIndCodec S).codecCost) ≤ c1 + 64 :=
      max_le (hUCost.trans (by dsimp only [c1]; omega)) (by rw [hCodec])
    have hbOn1 : bits (M_on + 1) ≤ M_on + 2 := (bits_le_succ_self (M_on + 1)).trans (by linarith)
    have hInit : (gdh1KeyKindInitC S b).cost ≤ 63 * logDh + 12 * M_on + 2024 :=
      (gdh1KeyKindInitC_cost_le_split S b).trans (by dsimp only [M_on, logDh] at hbOn1 ⊢; linarith)
    have hFin := gdh1KeyKindFinishC_cost_le S b
    have hK0 : keyIndKindCounts b 0 = M_on := rfl
    have hK1 : keyIndKindCounts b 1 = M_off := rfl
    dsimp only [fgKeyInd1KeyGapDhKindAtomicProg]
    rw [hK0, hK1]
    refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hInit (Nat.mul_le_mul_left M_on hMax0))
      (Nat.mul_le_mul_left M_off hMax1)) hFin).trans (le_trans ?_
        (_root_.SignalPqxdh.Security.le_stepCostBudgetSplit_of_lead_le
          _root_.SignalPqxdh.Security.two_pow_16_le_stepCostLead _ _ _))
    dsimp only [keyIndKFuelsOfBudget, M_on, M_off, M_dh, M_sess, bAvl, logDh, logSess, c0, c1]
    exact Nat.le.intro (k :=
      51700 * M_on ^ 2 + 61738 * M_on + 62257 + 7061 * M_on * M_dh + 31499 * M_dh +
      9268 * M_on * M_sess + 31979 * M_sess + 1024 * M_on * logDh + 1024 * M_off * logDh + 961 * logDh +
      1024 * M_on * logSess + 1024 * M_off * logSess + 1024 * logSess + 3772 * M_off * bAvl +
      8192 * M_on * bAvl + 17582 * M_off + 5511 * M_off * M_on + 1841 * M_dh ^ 2 + 58 * M_dh * M_sess) (by ring)

end

end Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindGapDhBounds
