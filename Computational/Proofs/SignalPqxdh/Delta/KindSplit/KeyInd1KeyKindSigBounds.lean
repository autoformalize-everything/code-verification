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
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigBoundsCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhProofs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeySigBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndGapDhProofsBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKCost
public import Computational.Specifications.Pqxdh.Bound
public import Computational.Proofs.LegacySpec.Pqxdh.Security.Headline -- proof-setup: allow-public-import

/-!
# Cost, Query, Size, and Block Bounds for `sigKeyInd1KeyKindAtomicProg`

Proves total and per-query-kind step-cost bounds, syntactic signature/DDH/primitive query
bounds, program size bounds, and block-size bounds (`GRedBlockBounded`) for
`sigKeyInd1KeyKindAtomicProg`.
-/

namespace Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigBounds

public section

set_option autoImplicit false

open _root_.ReductionDsl (Expr Comp CostedReduction pqAtomicOps pqSigAndDdhIface pqKeyIndCodec
  bits bits_mono reductionSizeBudget)
open _root_.SignalPqxdh (Setup QueryBudget)
open _root_.SignalPqxdh.Security (stepCostBudget stepCostBudgetSplit primQueryBudget
  GRedBlockBounded keyIndQueryKind keyIndKindCounts
  chalIfaceSigQueryWeight chalIfaceDdhQueryWeight chalIfacePrimQueryWeight samplerZeroQueryWeight)
open _root_.SignalPqxdh.LegacyCosted (sigAndDdhOracle)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (
  sig1KeyTargetGenSpkB wrapBase2 wrapSim2 genSpkGdh2B genOpkGdh2B
  corruptB testB revealB registerGdhB revealSpkB finishAcceptGdhC
  bits_eq_log2_succ s1Prim_primUB qSigDdhSign_primUB liftGdhToSigDdh_primUB)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh (
  bindV_queries letV_queries caseOptV_queries letV_queriesUB bindV_queriesUB caseOptV_queriesUB
  gPrim_queries_wDdhGdh gPrim_queriesUB_wPrimGdh
  mkSecretPosC_chal computePosC_chal computeOptPosInitC_chal chooseInitRandC_chal
  koskBundleOkPowsC_primUB koskSenderOkPowsC_primUB
  resolveSigPkC_primUB lookupSpkSkC_primUB honestPeerC_primUB checkProvC_primUB
  findHonestC_primUB chooseInitRandC_primUB chooseRespRandC_primUB
  computePosC_primUB computeOptPosInitC_primUB mkSecretPosC_primUB
  sBytes32_queriesUB sRandom64_queriesUB
  qX25519_queriesUB qX25519Base_queriesUB qIsCanonical_queriesUB qPow8_queriesUB
  qSigSign_queriesUB qSigVerify_queriesUB qKemKeyGen_queriesUB qKemEncaps_queriesUB qKemDecaps_queriesUB)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (
  activeSigBudget extract1KeyActiveC sig1KeyActiveInitPrinB)
open Computational.Proofs.SignalPqxdh.AtomicLift (
  tlSigDdhKeyInd mapComp_queries_le samplerZeroQueryWeight_eq
  tlSigDdhKeyInd_sigW tlSigDdhKeyInd_ddhW tlSigDdhKeyInd_primW
  bits_le_bits_stepCostBudget one_le_pqSigAndDdhIface_qCost)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (
  sigKeyInd1KeyKindAtomicProg sig1KeyKindInitC sig1KeyKindHandleC sig1KeyKindFinishC
  sig1KeyKindBaseInit sigKindRoArm sigKindInitPrinLeg sigKindGenSpkLeg sigWrapGdh2NoFgLeg
  sigKindInitiateSessLeg sigKindAcceptOpkSessLeg sigKindAcceptNoOpkSessLeg sig1KeyActiveKindStTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (
  keyIndSentinel keyIndSentinel_le runAt2)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKCost (
  dispatchKeyIndQ_ro_costAt_le dispatchKeyIndQ_online_costAt_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK (
  keyIndKFuelsOfBudget initiateGdh2ShadowB acceptOpkGdh2ShadowB acceptNoOpkGdhShadowB)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap)
open Computational.Proofs.ReductionDsl.KindedDispatch (costBoundedByKind_fin2_of_armCosts)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigBoundsCost (
  sigInitFinish_size_le sig1KeyKindHandleC_size_le sigKindRoArm_cost_le
  dispatchKeyIndQ_cost_le sigOnlineArmBudget sigOnlineArms_all_cost_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKCost (
  keyInd_gpair_sum_eq)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindBoundsCommon (
  compRename_queries dispatchKeyIndQ_queries_le bits_avlHeightCap_le_stepCostBudget)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigDdhBoundsCommon (
  lcSigW lcDdhW lcPrimW lcZeroWS liftSigDdhNoFgArm_queries_le liftSigDdhSessArm_queries_le
  liftSigDdhNoFgArm_primUB_le liftSigDdhSessArm_primUB_le
  loc_wrapBase2_primUB loc_wrapSim2_primUB fgPatchShadowC_primUB fgPatchShadowC_chal
  sigKindRoArm_sigQueries sigKindRoArm_ddhQueries_le sigKindRoArm_primQueries_le
  sig1KeyKindInitC_cost_le_split sig1KeyKindFinishC_cost_le sigProg_totalCost_le_of_bounds
  max_uCost_codecCost_le pqIoF_keyInd_sigAndDdhIface gredBlockBounded_of_cost)

section
set_option allowUnsafeReducibility true
attribute [local implicit_reducible] sigAndDdhOracle
  _root_.SignalPqxdh.LegacyCosted.gapDhDdhOracle
  _root_.SignalPqxdh.LegacyCosted.pqChalIface
  _root_.SignalPqxdh.LegacyCosted.pqPrimIface
  _root_.SignalPqxdh.LegacyCosted.pqGapDhIface
  _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
  _root_.SignalPqxdh.LegacyCosted.pqSamplers

private theorem sigFinish_queries_zero (w : _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface.Tag → Nat)
    (w' : pqSigAndDdhIface.Tag → Nat)
    (hw : ∀ {Γ} (g : _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface.Tag)
      (e : Expr pqAtomicOps Γ (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy
        (_root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface.dom g))),
      (tlSigDdhKeyInd.mapQuery g e).queries w' (fun _ => 0) ≤ w g) :
    sig1KeyKindFinishC.queries w' samplerZeroQueryWeight ≤ 0 := by
  unfold sig1KeyKindFinishC runAt2
  simp only [Comp.queries, compRename_queries, Nat.zero_add, samplerZeroQueryWeight_eq]
  exact (mapComp_queries_le tlSigDdhKeyInd w lcZeroWS w' hw _).trans (Nat.le_of_eq rfl)

set_option linter.unusedSimpArgs false in
theorem sigKeyInd1KeyKindAtomicProg_q_sig (S : Setup) (b : QueryBudget) :
    (sigKeyInd1KeyKindAtomicProg S b).totalQueries
      chalIfaceSigQueryWeight samplerZeroQueryWeight b.q_total ≤ 2 * b.q_total := by
  have hInit : (sig1KeyKindInitC S b).queries chalIfaceSigQueryWeight samplerZeroQueryWeight ≤ 0 := by
    unfold sig1KeyKindInitC; simp only [Comp.queries, Nat.add_zero, samplerZeroQueryWeight_eq]
    refine (mapComp_queries_le tlSigDdhKeyInd lcSigW lcZeroWS chalIfaceSigQueryWeight tlSigDdhKeyInd_sigW _).trans ?_
    change Comp.queries (I := _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface)
      _root_.SignalPqxdh.LegacyCosted.chalIfaceSigQueryWeight _root_.SignalPqxdh.LegacyCosted.samplerZeroQueryWeight _ ≤ _
    simp [sig1KeyKindBaseInit, bindV_queries, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.s1Prim_sigQueries, Comp.queries]
  have hFin := sigFinish_queries_zero lcSigW chalIfaceSigQueryWeight tlSigDdhKeyInd_sigW
  have hH : (sig1KeyKindHandleC S b).queries chalIfaceSigQueryWeight samplerZeroQueryWeight ≤ 2 := by
    unfold sig1KeyKindHandleC; dsimp only
    apply dispatchKeyIndQ_queries_le (wS := samplerZeroQueryWeight)
    case h10 => rw [sigKindRoArm_sigQueries]; omega
    case h11 => simp [Comp.queries]
    case h5 | h6 | h7 | h8 =>
      refine (liftSigDdhSessArm_queries_le S _ _ lcSigW _ tlSigDdhKeyInd_sigW).trans ?_
      change Comp.queries (I := _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface)
        _root_.SignalPqxdh.LegacyCosted.chalIfaceSigQueryWeight
        _root_.SignalPqxdh.LegacyCosted.samplerZeroQueryWeight _ ≤ _
      simp [sigKindInitiateSessLeg, sigKindAcceptOpkSessLeg, sigKindAcceptNoOpkSessLeg,
        extract1KeyActiveC, letV_queries, bindV_queries, caseOptV_queries,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.s1Prim_sigQueries,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftGdhToSigDdh_sigQueries, Comp.queries]
    all_goals
      refine (liftSigDdhNoFgArm_queries_le S _ _ lcSigW _ tlSigDdhKeyInd_sigW).trans ?_
      change Comp.queries (I := _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface)
        _root_.SignalPqxdh.LegacyCosted.chalIfaceSigQueryWeight
        _root_.SignalPqxdh.LegacyCosted.samplerZeroQueryWeight _ ≤ _
      simp [sigKindInitPrinLeg, sig1KeyActiveInitPrinB, sigWrapGdh2NoFgLeg, sigKindGenSpkLeg,
        sig1KeyTargetGenSpkB, letV_queries, bindV_queries, caseOptV_queries,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.s1Prim_sigQueries,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftGdhToSigDdh_sigQueries,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.qSigDdhSign,
        _root_.SignalPqxdh.LegacyCosted.chalIfaceSigQueryWeight, Comp.queries]
  have := Nat.mul_le_mul_left b.q_total hH
  dsimp only [CostedReduction.totalQueries, sigKeyInd1KeyKindAtomicProg]; omega

set_option linter.unusedSimpArgs false in
theorem sigKeyInd1KeyKindAtomicProg_q_ddh (S : Setup) (b : QueryBudget) :
    (sigKeyInd1KeyKindAtomicProg S b).totalQueries
      chalIfaceDdhQueryWeight samplerZeroQueryWeight b.q_total ≤
        4 * b.q_total ^ 2 + b.q_total + S.N_dh + S.N_sess_tot := by
  have hInit : (sig1KeyKindInitC S b).queries chalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 0 := by
    unfold sig1KeyKindInitC; simp only [Comp.queries, Nat.add_zero, samplerZeroQueryWeight_eq]
    refine (mapComp_queries_le tlSigDdhKeyInd lcDdhW lcZeroWS chalIfaceDdhQueryWeight tlSigDdhKeyInd_ddhW _).trans ?_
    change Comp.queries (I := _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface)
      _root_.SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight _root_.SignalPqxdh.LegacyCosted.samplerZeroQueryWeight _ ≤ _
    simp [sig1KeyKindBaseInit, bindV_queries, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.s1Prim_ddhQueries, Comp.queries]
  have hFin := sigFinish_queries_zero lcDdhW chalIfaceDdhQueryWeight tlSigDdhKeyInd_ddhW
  have hfOn : (keyIndKFuelsOfBudget S b).kOn ≤ b.q_total := Nat.min_le_right _ _
  have hfFg : (keyIndKFuelsOfBudget S b).kFg ≤ b.q_total := Nat.min_le_left _ _
  have hH : (sig1KeyKindHandleC S b).queries chalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 4 * b.q_total := by
    unfold sig1KeyKindHandleC; dsimp only
    apply dispatchKeyIndQ_queries_le (wS := samplerZeroQueryWeight)
    case h10 => exact (sigKindRoArm_ddhQueries_le S _).trans (by omega)
    case h11 => simp [Comp.queries]
    case h5 | h6 | h7 | h8 =>
      refine (liftSigDdhSessArm_queries_le S _ _ lcDdhW _ tlSigDdhKeyInd_ddhW).trans ?_
      change Comp.queries (I := _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface)
        _root_.SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight
        _root_.SignalPqxdh.LegacyCosted.samplerZeroQueryWeight _ ≤ _
      simp only [sigKindInitiateSessLeg, sigKindAcceptOpkSessLeg, sigKindAcceptNoOpkSessLeg, extract1KeyActiveC,
        initiateGdh2ShadowB, acceptOpkGdh2ShadowB, acceptNoOpkGdhShadowB, finishAcceptGdhC,
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.acceptOpkGdhCoreShadowB,
        letV_queries, bindV_queries, caseOptV_queries,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.s1Prim_ddhQueries,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftGdhToSigDdh_ddhQueries,
        gPrim_queries_wDdhGdh, computePosC_chal, computeOptPosInitC_chal, mkSecretPosC_chal, fgPatchShadowC_chal,
        chooseInitRandC_chal, _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh.chooseRespRandC_chal,
        Comp.queries]; omega
    all_goals
      refine (liftSigDdhNoFgArm_queries_le S _ _ lcDdhW _ tlSigDdhKeyInd_ddhW).trans ?_
      change Comp.queries (I := _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface)
        _root_.SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight
        _root_.SignalPqxdh.LegacyCosted.samplerZeroQueryWeight _ ≤ _
      simp only [sigKindInitPrinLeg, sig1KeyActiveInitPrinB, sigWrapGdh2NoFgLeg, wrapBase2, wrapSim2,
        sigKindGenSpkLeg, sig1KeyTargetGenSpkB, genSpkGdh2B, genOpkGdh2B, registerGdhB,
        letV_queries, bindV_queries, caseOptV_queries,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.s1Prim_ddhQueries,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftGdhToSigDdh_ddhQueries,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.qSigDdhSign,
        _root_.SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight, gPrim_queries_wDdhGdh, Comp.queries]; omega
  have := Nat.mul_le_mul_left b.q_total hH
  dsimp only [CostedReduction.totalQueries, sigKeyInd1KeyKindAtomicProg]; nlinarith

set_option linter.unusedSimpArgs false in
private theorem sigSessLegs_primUB (S : Setup)
    (f : Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.KeyIndKFuels) :
    (∀ hasOpk, (sigKindInitiateSessLeg S f hasOpk).queriesUB lcPrimW lcZeroWS ≤
      160 + 76 * min f.kOn S.N_dh + 16 * min f.kOn S.N_sess_tot) ∧
    (sigKindAcceptOpkSessLeg S f).queriesUB lcPrimW lcZeroWS ≤
      160 + 76 * min f.kOn S.N_dh + 16 * min f.kOn S.N_sess_tot ∧
    (sigKindAcceptNoOpkSessLeg S f).queriesUB lcPrimW lcZeroWS ≤
      160 + 76 * min f.kOn S.N_dh + 16 * min f.kOn S.N_sess_tot := by
  refine ⟨fun hasOpk => ?_, ?_, ?_⟩
  all_goals
    change Comp.queriesUB (I := _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface)
      (_root_.SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight (C := sigAndDdhOracle))
      _root_.SignalPqxdh.LegacyCosted.samplerZeroQueryWeight _ ≤ _
    simp only [sigKindInitiateSessLeg, sigKindAcceptOpkSessLeg, sigKindAcceptNoOpkSessLeg, extract1KeyActiveC,
      initiateGdh2ShadowB, acceptOpkGdh2ShadowB, acceptNoOpkGdhShadowB, finishAcceptGdhC,
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.acceptOpkGdhCoreShadowB,
      letV_queriesUB, bindV_queriesUB, caseOptV_queriesUB, s1Prim_primUB, liftGdhToSigDdh_primUB,
      gPrim_queriesUB_wPrimGdh, honestPeerC_primUB, koskBundleOkPowsC_primUB, koskSenderOkPowsC_primUB,
      resolveSigPkC_primUB, lookupSpkSkC_primUB, checkProvC_primUB, findHonestC_primUB, chooseInitRandC_primUB,
      chooseRespRandC_primUB, computePosC_primUB, computeOptPosInitC_primUB, mkSecretPosC_primUB,
      fgPatchShadowC_primUB, sBytes32_queriesUB, qX25519_queriesUB, qX25519Base_queriesUB,
      qIsCanonical_queriesUB, qPow8_queriesUB, qSigVerify_queriesUB, qKemEncaps_queriesUB,
      qKemDecaps_queriesUB, Comp.queriesUB]; omega

set_option linter.unusedSimpArgs false in
theorem sigKeyInd1KeyKindAtomicProg_q_prim (S : Setup) (b : QueryBudget) :
    (sigKeyInd1KeyKindAtomicProg S b).totalQueries
      chalIfacePrimQueryWeight samplerZeroQueryWeight b.q_total ≤ primQueryBudget S b := by
  have hInit : (sig1KeyKindInitC S b).queries chalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 0 := by
    unfold sig1KeyKindInitC; simp only [Comp.queries, Nat.add_zero, samplerZeroQueryWeight_eq]
    refine (mapComp_queries_le tlSigDdhKeyInd lcPrimW lcZeroWS chalIfacePrimQueryWeight tlSigDdhKeyInd_primW _).trans
      ((Comp.queries_le_queriesUB lcPrimW lcZeroWS (sig1KeyKindBaseInit S b)).trans ?_)
    change Comp.queriesUB (I := _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface)
      (_root_.SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight (C := sigAndDdhOracle))
      _root_.SignalPqxdh.LegacyCosted.samplerZeroQueryWeight _ ≤ _
    simp [sig1KeyKindBaseInit, bindV_queriesUB, s1Prim_primUB,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh.sIndex_queriesUB,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh.sBool_queriesUB, Comp.queriesUB]
  have hFin := sigFinish_queries_zero lcPrimW chalIfacePrimQueryWeight tlSigDdhKeyInd_primW
  have hfOnD : min (keyIndKFuelsOfBudget S b).kOn S.N_dh ≤ S.N_dh := Nat.min_le_right _ _
  have hfOnS : min (keyIndKFuelsOfBudget S b).kOn S.N_sess_tot ≤ S.N_sess_tot := Nat.min_le_right _ _
  obtain ⟨hSInit, hS7, hS8⟩ := sigSessLegs_primUB S (keyIndKFuelsOfBudget S b)
  have hH : (sig1KeyKindHandleC S b).queries chalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      160 + 76 * S.N_dh + 16 * S.N_sess_tot := by
    unfold sig1KeyKindHandleC; dsimp only
    apply dispatchKeyIndQ_queries_le (wS := samplerZeroQueryWeight)
    case h10 => exact (sigKindRoArm_primQueries_le S _).trans (by omega)
    case h11 => simp [Comp.queries]
    case h5 => exact (liftSigDdhSessArm_primUB_le S _ _).trans ((hSInit true).trans (by omega))
    case h6 => exact (liftSigDdhSessArm_primUB_le S _ _).trans ((hSInit false).trans (by omega))
    case h7 => exact (liftSigDdhSessArm_primUB_le S _ _).trans (hS7.trans (by omega))
    case h8 => exact (liftSigDdhSessArm_primUB_le S _ _).trans (hS8.trans (by omega))
    all_goals
      refine (liftSigDdhNoFgArm_primUB_le S _ _).trans ?_
      change Comp.queriesUB (I := _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface)
        (_root_.SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight (C := sigAndDdhOracle))
        _root_.SignalPqxdh.LegacyCosted.samplerZeroQueryWeight _ ≤ _
      simp only [sigKindInitPrinLeg, sig1KeyActiveInitPrinB, sigWrapGdh2NoFgLeg, sigKindGenSpkLeg,
        sig1KeyTargetGenSpkB, genSpkGdh2B, genOpkGdh2B, corruptB, testB, revealB, registerGdhB, revealSpkB,
        loc_wrapBase2_primUB, loc_wrapSim2_primUB, letV_queriesUB, bindV_queriesUB, caseOptV_queriesUB,
        s1Prim_primUB, liftGdhToSigDdh_primUB, gPrim_queriesUB_wPrimGdh, qSigDdhSign_primUB,
        sBytes32_queriesUB, sRandom64_queriesUB, qX25519Base_queriesUB, qPow8_queriesUB, qSigSign_queriesUB,
        qKemKeyGen_queriesUB, Comp.queriesUB]; omega
  have := Nat.mul_le_mul_left b.q_total hH
  dsimp only [CostedReduction.totalQueries, sigKeyInd1KeyKindAtomicProg]
  unfold primQueryBudget; nlinarith

end

theorem sigKeyInd1KeyKindAtomicProg_size_le (S : Setup) (b : QueryBudget) :
    (sigKeyInd1KeyKindAtomicProg S b).size ≤ reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) := by
  let f := keyIndKFuelsOfBudget S b
  rcases sigInitFinish_size_le S b with ⟨hInit, hFin⟩
  have hHdl := sig1KeyKindHandleC_size_le S b
  dsimp only at hHdl
  have hbQ := bits_le_bits_stepCostBudget S b (by omega : b.q_total ≤ _)
  have hbQ1 := bits_le_bits_stepCostBudget S b (by omega : b.q_total + 1 ≤ _)
  have hbSent : bits (keyIndSentinel S b) ≤ bits (stepCostBudget S b) := (bits_mono (keyIndSentinel_le S b)).trans hbQ1
  have hbSig : bits (activeSigBudget S b) ≤ bits (stepCostBudget S b) :=
    (bits_mono (Nat.min_le_left _ _ : activeSigBudget S b ≤ b.q_total)).trans hbQ
  have hbOn : bits f.kOn ≤ bits (stepCostBudget S b) := (bits_mono (Nat.min_le_right _ _ : f.kOn ≤ b.q_total)).trans hbQ
  have hbDh : bits (min f.kOn S.N_dh) ≤ bits (stepCostBudget S b) := (bits_mono (Nat.min_le_left _ _)).trans hbOn
  have hbSess : bits (min f.kOn S.N_sess_tot) ≤ bits (stepCostBudget S b) := (bits_mono (Nat.min_le_left _ _)).trans hbOn
  have hbFg : bits f.kFg ≤ bits (stepCostBudget S b) := (bits_mono (Nat.min_le_left _ _ : f.kFg ≤ b.q_total)).trans hbQ
  have hbAvl := bits_avlHeightCap_le_stepCostBudget S b (k := f.kAvl) (by
    dsimp only [f, keyIndKFuelsOfBudget]; have := Nat.min_le_right b.q_on b.q_total; have := Nat.min_le_right b.q_ro b.q_total; omega)
  have hRedB : 256000 ≤ reductionSizeBudget := by decide
  have hMulB : 1788 * bits (stepCostBudget S b) ≤ 2 ^ 12 * bits (stepCostBudget S b) :=
    Nat.mul_le_mul_right _ (by decide)
  unfold CostedReduction.size sigKeyInd1KeyKindAtomicProg; dsimp only [f] at *; omega

theorem sigKeyInd1KeyKindAtomicProg_totalCost_le (S : Setup) (b : QueryBudget) :
    (sigKeyInd1KeyKindAtomicProg S b).totalCost b.q_total ≤ stepCostBudget S b := by
  let f := keyIndKFuelsOfBudget S b
  let B := 22536 * b.q_total + 25100 * min b.q_total S.N_dh + 23100 * min b.q_total S.N_sess_tot + 102200
  have hkOn : f.kOn ≤ b.q_total := Nat.min_le_right _ _
  have hkFg : f.kFg ≤ b.q_total := Nat.min_le_left _ _
  have hmDh : min f.kOn S.N_dh ≤ min b.q_total S.N_dh := le_min ((Nat.min_le_left _ _).trans hkOn) (Nat.min_le_right _ _)
  have hmSess : min f.kOn S.N_sess_tot ≤ min b.q_total S.N_sess_tot := le_min ((Nat.min_le_left _ _).trans hkOn) (Nat.min_le_right _ _)
  have hOnLeB : sigOnlineArmBudget S f ≤ B := by dsimp only [sigOnlineArmBudget, B]; omega
  have hAvlLe : bits f.kAvl ≤ 3 * b.q_total + 2 := by
    have : f.kAvl ≤ 3 * b.q_total + 1 := by
      dsimp only [f, keyIndKFuelsOfBudget]; have := Nat.min_le_right b.q_on b.q_total; have := Nat.min_le_right b.q_ro b.q_total; omega
    rw [bits_eq_log2_succ]; have := Nat.log_le_self 2 f.kAvl; omega
  have hRoLeB : (sigKindRoArm S f).cost ≤ B := (sigKindRoArm_cost_le S f).trans (by dsimp only [B]; omega)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h11, h12, h13, h14⟩ := sigOnlineArms_all_cost_le S f
  have hHandle : (sig1KeyKindHandleC S b).cost ≤ B + 27 := by
    unfold sig1KeyKindHandleC; dsimp only
    refine (dispatchKeyIndQ_cost_le S .v1 B _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (h1.trans hOnLeB) (h2.trans hOnLeB) (h3.trans hOnLeB) (h4.trans hOnLeB)
      (h5.trans hOnLeB) (h6.trans hOnLeB) (h7.trans hOnLeB) (h8.trans hOnLeB)
      (h9.trans hOnLeB) hRoLeB (h11.trans hOnLeB) (h12.trans hOnLeB)
      (h13.trans hOnLeB) (h14.trans hOnLeB)).trans ?_
    have hv1 : (.v1 : Expr pqAtomicOps [sig1KeyActiveKindStTy, (pqKeyIndCodec S).Q] _).cost = 1 := rfl
    omega
  exact sigProg_totalCost_le_of_bounds S b hHandle

theorem sigKeyInd1KeyKindAtomicProg_blocks (S : Setup) (b : QueryBudget) (ℓ : Nat) :
    GRedBlockBounded S b ℓ (sigKeyInd1KeyKindAtomicProg S b) :=
  gredBlockBounded_of_cost one_le_pqSigAndDdhIface_qCost S b ℓ (sigKeyInd1KeyKindAtomicProg S b) rfl
    (sigKeyInd1KeyKindAtomicProg_totalCost_le S b) (sigKeyInd1KeyKindAtomicProg_size_le S b)
    (pqIoF_keyInd_sigAndDdhIface S)
    (KeyInd1KeyKindFix.sigKeyInd1KeyKindAtomicProg_allOpsE_pqFixOkE S b)

theorem sigKeyInd1KeyKindAtomicProg_costByKind (S : Setup) (b : QueryBudget) :
    (sigKeyInd1KeyKindAtomicProg S b).CostBoundedByKind keyIndQueryKind (keyIndKindCounts b)
      (stepCostBudgetSplit S b b.q_ro) := by
  let f := keyIndKFuelsOfBudget S b
  let M_on := min b.q_on b.q_total
  let M_off := min b.q_ro b.q_total
  let M_dh := min M_on S.N_dh
  let M_sess := min M_on S.N_sess_tot
  let bAvl := bits (M_off + 2 * M_on + 1)
  let c0 := 1336 * M_off + 22536 * M_on + 25100 * M_dh + 23100 * M_sess + 102226
  let c1 := 4420 * bAvl + 1345 * M_on + 8820
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h11, h12, h13, h14⟩ := sigOnlineArms_all_cost_le S f
  refine costBoundedByKind_fin2_of_armCosts (sigKeyInd1KeyKindAtomicProg S b)
    keyIndQueryKind (keyIndKindCounts b) (c0 := c0) (c1 := c1) (fun s q hq => ?_) (fun s q hq => ?_) ?_
  · dsimp only [sigKeyInd1KeyKindAtomicProg]
    unfold sig1KeyKindHandleC
    dsimp only
    refine (dispatchKeyIndQ_online_costAt_le S (sigOnlineArmBudget S f) s q hq
      _ _ _ _ _ _ _ _ _ (sigKindRoArm S f) _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 h12 h13 h14).trans ?_
    have hkFg : f.kFg ≤ M_on + M_off := Nat.min_le_right _ _
    dsimp only [sigOnlineArmBudget, c0, f, keyIndKFuelsOfBudget, M_on, M_off, M_dh, M_sess] at hkFg ⊢
    omega
  · cases q with
    | roQuery sec =>
      dsimp only [sigKeyInd1KeyKindAtomicProg]
      unfold sig1KeyKindHandleC
      dsimp only
      refine (dispatchKeyIndQ_ro_costAt_le S s sec _ _ _ _ _ _ _ _ _ (sigKindRoArm S (keyIndKFuelsOfBudget S b)) _
          _ _ _).trans ?_
      refine (Nat.add_le_add_right (sigKindRoArm_cost_le S (keyIndKFuelsOfBudget S b)) 20).trans ?_
      dsimp only [c1, bAvl, M_on, M_off, keyIndKFuelsOfBudget]
      omega
    | _ => simp [keyIndQueryKind] at hq
  · dsimp only [sigKeyInd1KeyKindAtomicProg]
    have hInit : (sig1KeyKindInitC S b).cost ≤ 22 * Nat.log 2 S.N_dh + 11 * M_on + 2922 := by
      have hI := sig1KeyKindInitC_cost_le_split S b
      have hbOn : bits (M_on + 1) ≤ M_on + 2 := by
        rw [bits_eq_log2_succ]
        exact Nat.succ_le_succ (Nat.log_le_self 2 (M_on + 1))
      dsimp only [M_on] at hbOn ⊢
      omega
    have hK0 : keyIndKindCounts b 0 = M_on := rfl
    have hK1 : keyIndKindCounts b 1 = M_off := rfl
    have hM0 := max_uCost_codecCost_le S (le_refl c0)
    have hM1 := max_uCost_codecCost_le S (le_refl c1)
    rw [hK0, hK1]
    refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hInit (Nat.mul_le_mul_left M_on hM0))
      (Nat.mul_le_mul_left M_off hM1)) sig1KeyKindFinishC_cost_le).trans (le_trans ?_
        (_root_.SignalPqxdh.Security.le_stepCostBudgetSplit_of_lead_le
          _root_.SignalPqxdh.Security.two_pow_16_le_stepCostLead S b b.q_ro))
    have _hGpair := keyInd_gpair_sum_eq (A := Computational.Proofs.SignalPqxdh.AtomicLift.aiSigDdh)
    exact Nat.le.intro (k := 43000 * M_on ^ 2 + 61539 * M_on + 52614 +
      7668 * M_on * M_dh + 32768 * M_dh + 9668 * M_on * M_sess + 32768 * M_sess +
      1024 * M_on * Nat.log 2 S.N_dh + 1024 * M_off * Nat.log 2 S.N_dh + 1002 * Nat.log 2 S.N_dh +
      1024 * M_on * Nat.log 2 S.N_sess_tot + 1024 * M_off * Nat.log 2 S.N_sess_tot + 1024 *
          Nat.log 2 S.N_sess_tot +
      3772 * M_off * bAvl + 8192 * M_on * bAvl + 23884 * M_off +
      5511 * M_off * M_on + 2048 * M_dh ^ 2 + 256 * M_dh * M_sess) (by ring)

end

end Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigBounds
