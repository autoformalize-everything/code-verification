/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Computational.Proofs.SignalPqxdh.AtomicLift
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindBoundsCommon
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigDdhBoundsCommon
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigPrimBoundsH
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhSessionSplit -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhProofs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndGapDhProofsBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndHoistBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndSigKemBounds
public import Computational.Specifications.Pqxdh.Bound
import Computational.Proofs.LegacySpec.Pqxdh.Security.Headline

/-!
# Primitive-Query Bounds for the Hoisted `gdh` KeyInd Program (E8 lane A1)

For `fgKeyInd1KeyGapDhKindAtomicProgH` (route B (i)):

* `fgKeyInd1KeyGapDhKindAtomicProgH_q_prim`: syntactic `primQueryBudget` total.
* `fgKeyInd1KeyGapDhKindAtomicProgH_primBounded_gdhPrimQueryBudget`: the structural cap
  `IsQueryBoundP (H.eval …) isPrimQuery (gdhPrimQueryBudget S b)` for a `b`-bounded adversary,
  via `CostedReduction.queryBound_eval₂` with heavy class `isSessionQ`.
-/

namespace Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindGapDhPrimBoundsH

public section

set_option autoImplicit false

open OracleSpec OracleComp
open _root_.ReductionDsl (
  Comp Var Expr CostedReduction pqAtomicOps pqSigAndDdhIface pqKeyIndCodec isGameQuery onGame)
open _root_.SignalPqxdh (Setup QueryBudget keyIndSpec KeyIndQuery BoundedAdv KeyIndAdversary isPrimQuery)
open _root_.SignalPqxdh.Security (
  primQueryBudget gdhPrimQueryBudget chalIfacePrimQueryWeight samplerZeroQueryWeight)
open _root_.SignalPqxdh.LegacyCosted (sigAndDdhOracle)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (
  Ext PT keyIndStateTy wrapBase2 wrapSim2 corruptB testB revealB registerGdhB revealSpkB
  koskSenderOkPowsHC finishAcceptGdhHC)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh (
  bindV_queries letV_queries letV_queriesUB bindV_queriesUB caseOptV_queriesUB findMV_queriesUB
  wPrimBase wsZeroBase gPrim_queriesUB_wPrimGdh
  koskBundleOkPowsHC_primUB resolveSigPkHC_primUB lookupSpkSkHC_primUB honestPeerHC_primUB
  checkProvHC_primUB findHonestHC_primUB chooseInitRandHC_primUB chooseRespRandHC_primUB
  bundleP8C_primUB computePosC_primUB computeOptPosInitC_primUB mkSecretPosC_primUB
  sBytes32_queriesUB sRandom64_queriesUB qX25519_queriesUB qX25519Base_queriesUB
  qIsCanonical_queriesUB qPow8_queriesUB qSigSign_queriesUB qSigVerify_queriesUB
  qKemKeyGen_queriesUB qKemEncaps_queriesUB qKemDecaps_queriesUB)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (
  liftGdhComp_queries_prim isSessionQ keyIndAdv_gameBound keyIndAdv_sessionBound_on
      split_prim_eq_gdhPrimQueryBudget)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (initPrin1KeyActiveGdhB genOpkActiveGdhB)
open Computational.Proofs.SignalPqxdh.AtomicLift (
  tlSigDdhKeyInd mapComp_queries_le samplerZeroQueryWeight_eq tlSigDdhKeyInd_primW finSidToNatExpr)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (
  gdh1KeyKindInitC gdh1KeyKindBaseInit gdhKindRoArm
  gdhKindInitPrinLeg gdhKindGenOpkLeg gdhWrapDelegNoFgLeg
  liftSigDdhNoFgArm liftSigDdhSessArm gdh1KeyActiveKindStateTy)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH (
  fgKeyInd1KeyGapDhKindAtomicProgH gdh1KeyKindHandleCH gdh1KeyKindFinishCH
  genSpkGdhActiveBH genSpk1KeyActiveGdhBH gdhKindGenSpkLegH
  gdhKindInitiateSessLegH gdhKindAcceptOpkSessLegH gdhKindAcceptNoOpkSessLegH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (
  dispatchKeyIndQ atomicRNoneE runAt2 finPairToNatE finTripleToNatE initPayToNatE accPayToNatE)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK (
  KeyIndKFuels keyIndKFuelsOfBudget)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKH (
  initiateGdhActiveShadowInnerBH acceptOpkGdhCoreShadowBH acceptOpkGdh2ShadowBH
  acceptNoOpkGdhShadowBH gdhFinishKH extractMode0KCH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (aop)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigPrimBoundsH (
  compRename_queries' dispatchKeyIndQ_queries_le' dispatchKeyIndQ_eval_NS
  pqSigAndDdhIface_primW_hw pqSigAndDdhIface_fwdU_primBound)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindBoundsCommon (
  split_arith_kind)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigDdhBoundsCommon (
  lcPrimW lcZeroWS liftSigDdhNoFgArm_primUB_le liftSigDdhSessArm_primUB_le
  liftGdhComp_primUB sigChalQ_dsl_primUB loc_wrapBase2_primUB loc_wrapSim2_primUB
  fgPatchShadowC_primUB liftGdhAtomic_primUB_le gdhKindRoArm_primQueries_le
  initParams1KeyKindC_queries_zero gPrim_sBool_queries_wsZero)

section QueryBounds
set_option allowUnsafeReducibility true
attribute [local implicit_reducible] sigAndDdhOracle
  _root_.SignalPqxdh.LegacyCosted.gapDhDdhOracle
  _root_.SignalPqxdh.LegacyCosted.pqChalIface
  _root_.SignalPqxdh.LegacyCosted.pqPrimIface
  _root_.SignalPqxdh.LegacyCosted.pqGapDhIface
  _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
  _root_.SignalPqxdh.LegacyCosted.pqSamplers

@[local simp] private theorem koskSenderOkPowsHC_primUB' (S : Setup) (K : Nat)
    {Γ Γ₁ Δ : List PT} [Ext Γ Δ] [Ext Γ₁ Δ] (st : Var Γ keyIndStateTy)
    (pows : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Δ (.list (.prod (_root_.SignalPqxdh.LegacyCosted.B 32)
      (_root_.SignalPqxdh.LegacyCosted.B 32))))
    (ikP8 : Var Γ₁ (_root_.SignalPqxdh.LegacyCosted.B 32)) :
    (koskSenderOkPowsHC S K st pows ikP8).queriesUB wPrimBase wsZeroBase = min K S.N_dh := by
  simp [koskSenderOkPowsHC, letV_queriesUB, bindV_queriesUB, findHonestHC_primUB, Comp.queriesUB]

set_option linter.unusedSimpArgs false in
private theorem gdhNoFgArms_le32 (S : Setup) (b : QueryBudget) :
    let f := keyIndKFuelsOfBudget S b
    (liftSigDdhNoFgArm S (aop (.finVal S.N_id) .v0) (gdhKindInitPrinLeg f.kOn)).queries chalIfacePrimQueryWeight
        samplerZeroQueryWeight ≤ 32 ∧
    (liftSigDdhNoFgArm S (aop (.finVal S.N_id) .v0) (gdhWrapDelegNoFgLeg fun pa2 sm bSt u => wrapBase2 pa2 sm
        (corruptB f.kOn bSt u))).queries chalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 32 ∧
    (liftSigDdhNoFgArm S (finPairToNatE S.N_id S.N_recv .v0) (gdhKindGenSpkLegH f.kOn)).queries
        chalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 32 ∧
    (liftSigDdhNoFgArm S (finTripleToNatE S.N_id S.N_recv S.N_opk .v0) (gdhKindGenOpkLeg f.kOn)).queries
        chalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 32 ∧
    (liftSigDdhNoFgArm S (finSidToNatExpr S .v0) (gdhWrapDelegNoFgLeg fun pa2 sm bSt sid => wrapBase2 pa2 sm
        (testB f.kOn bSt sid))).queries chalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 32 ∧
    (gdhKindRoArm S f).queries chalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 32 ∧
    (liftSigDdhNoFgArm S (finSidToNatExpr S .v0) (gdhWrapDelegNoFgLeg fun pa2 sm bSt sid => wrapBase2 pa2 sm
        (revealB f.kOn bSt sid))).queries chalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 32 ∧
    (liftSigDdhNoFgArm S .v0 (gdhWrapDelegNoFgLeg fun pa2 sm bSt sk => wrapSim2 pa2
        (registerGdhB sm bSt sk))).queries chalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 32 ∧
    (liftSigDdhNoFgArm S (finPairToNatE S.N_id S.N_recv .v0) (gdhWrapDelegNoFgLeg fun pa2 sm bSt x => wrapBase2 pa2
        sm (revealSpkB f.kOn bSt x))).queries chalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 32 := by
  intro f
  refine ⟨?_, ?_, ?_, ?_, ?_, (gdhKindRoArm_primQueries_le S f).trans (by omega), ?_, ?_, ?_⟩ <;>
    exact (liftSigDdhNoFgArm_primUB_le S _ _).trans (by
      simp only [gdhKindInitPrinLeg, initPrin1KeyActiveGdhB, gdhKindGenSpkLegH, genSpk1KeyActiveGdhBH,
          genSpkGdhActiveBH,
        gdhKindGenOpkLeg, genOpkActiveGdhB, gdhWrapDelegNoFgLeg, corruptB, testB, revealB, registerGdhB,
            revealSpkB,
        loc_wrapBase2_primUB, loc_wrapSim2_primUB, letV_queriesUB, bindV_queriesUB, caseOptV_queriesUB,
        liftGdhComp_primUB, gPrim_queriesUB_wPrimGdh, sigChalQ_dsl_primUB,
        sBytes32_queriesUB, sRandom64_queriesUB, qX25519Base_queriesUB, qPow8_queriesUB,
        qSigSign_queriesUB, qKemKeyGen_queriesUB, Comp.queriesUB]; omega)

set_option linter.unusedSimpArgs false in
private theorem gdhSessArmsH_primUB (S : Setup) (f : KeyIndKFuels) :
    (gdhKindInitiateSessLegH S f true).queriesUB lcPrimW lcZeroWS ≤ 100 + 30 * min f.kOn S.N_dh + 5 *
        min f.kOn S.N_sess_tot ∧
    (gdhKindInitiateSessLegH S f false).queriesUB lcPrimW lcZeroWS ≤ 100 + 30 * min f.kOn S.N_dh + 5 *
        min f.kOn S.N_sess_tot ∧
    (gdhKindAcceptOpkSessLegH S f).queriesUB lcPrimW lcZeroWS ≤ 100 + 30 * min f.kOn S.N_dh + 5 *
        min f.kOn S.N_sess_tot ∧
    (gdhKindAcceptNoOpkSessLegH S f).queriesUB lcPrimW lcZeroWS ≤ 100 + 30 * min f.kOn S.N_dh + 5 *
        min f.kOn S.N_sess_tot := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (
    simp only [gdhKindInitiateSessLegH, initiateGdhActiveShadowInnerBH,
      gdhKindAcceptOpkSessLegH, acceptOpkGdh2ShadowBH, acceptOpkGdhCoreShadowBH,
      gdhKindAcceptNoOpkSessLegH, acceptNoOpkGdhShadowBH, finishAcceptGdhHC,
      letV_queriesUB, bindV_queriesUB, caseOptV_queriesUB, liftGdhComp_primUB, gPrim_queriesUB_wPrimGdh,
      honestPeerHC_primUB, koskBundleOkPowsHC_primUB, resolveSigPkHC_primUB,
      lookupSpkSkHC_primUB, checkProvHC_primUB, findHonestHC_primUB, chooseInitRandHC_primUB,
      chooseRespRandHC_primUB, koskSenderOkPowsHC_primUB',
      bundleP8C_primUB, computePosC_primUB, computeOptPosInitC_primUB, mkSecretPosC_primUB, fgPatchShadowC_primUB,
      sBytes32_queriesUB, qX25519_queriesUB, qX25519Base_queriesUB, qIsCanonical_queriesUB, qPow8_queriesUB,
      qSigVerify_queriesUB, qKemEncaps_queriesUB, qKemDecaps_queriesUB, Comp.queriesUB]; omega)

/-- Per-step primitive-query bound for the hoisted `gdh` handler. -/
theorem gdh1KeyKindHandleCH_primQueries_le (S : Setup) (b : QueryBudget) :
    (gdh1KeyKindHandleCH S b).queries chalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      160 + 76 * S.N_dh + 16 * S.N_sess_tot := by
  have hfOnD : min (keyIndKFuelsOfBudget S b).kOn S.N_dh ≤ S.N_dh := Nat.min_le_right _ _
  have hfOnS : min (keyIndKFuelsOfBudget S b).kOn S.N_sess_tot ≤ S.N_sess_tot := Nat.min_le_right _ _
  obtain ⟨h1, h2, h3, h4, h9, h10, h12, h13, h14⟩ := gdhNoFgArms_le32 S b
  obtain ⟨h5, h6, h7, h8⟩ := gdhSessArmsH_primUB S (keyIndKFuelsOfBudget S b)
  unfold gdh1KeyKindHandleCH
  dsimp only
  exact dispatchKeyIndQ_queries_le' S .v1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (by omega) (by omega) (by omega) (by omega)
    ((liftSigDdhSessArm_primUB_le S _ _).trans (by omega))
    ((liftSigDdhSessArm_primUB_le S _ _).trans (by omega))
    ((liftSigDdhSessArm_primUB_le S _ _).trans (by omega))
    ((liftSigDdhSessArm_primUB_le S _ _).trans (by omega))
    (by omega) (by omega) (by simp only [Comp.queries]; omega) (by omega) (by omega) (by omega)

/-- `gdh1KeyKindHandleCH` with the four session arms replaced by the no-op arm. -/
@[expose] def gdh1KeyKindHandleNSCH (S : Setup) (b : QueryBudget) :
    Comp pqAtomicOps pqSigAndDdhIface [gdh1KeyActiveKindStateTy, (pqKeyIndCodec S).Q]
      (.prod ((pqKeyIndCodec S).R) gdh1KeyActiveKindStateTy) :=
  let f := keyIndKFuelsOfBudget S b
  dispatchKeyIndQ S .v1
    (liftSigDdhNoFgArm S (aop (.finVal S.N_id) .v0) (gdhKindInitPrinLeg f.kOn))
    (liftSigDdhNoFgArm S (aop (.finVal S.N_id) .v0) (gdhWrapDelegNoFgLeg fun pa2 sm bSt u => wrapBase2 pa2 sm
        (corruptB f.kOn bSt u)))
    (liftSigDdhNoFgArm S (finPairToNatE S.N_id S.N_recv .v0) (gdhKindGenSpkLegH f.kOn))
    (liftSigDdhNoFgArm S (finTripleToNatE S.N_id S.N_recv S.N_opk .v0) (gdhKindGenOpkLeg f.kOn))
    (.ret (.pair atomicRNoneE .v1)) (.ret (.pair atomicRNoneE .v1))
    (.ret (.pair atomicRNoneE .v1)) (.ret (.pair atomicRNoneE .v1))
    (liftSigDdhNoFgArm S (finSidToNatExpr S .v0) (gdhWrapDelegNoFgLeg fun pa2 sm bSt sid => wrapBase2 pa2 sm
        (testB f.kOn bSt sid)))
    (gdhKindRoArm S f) (.ret (.pair atomicRNoneE .v1))
    (liftSigDdhNoFgArm S (finSidToNatExpr S .v0) (gdhWrapDelegNoFgLeg fun pa2 sm bSt sid => wrapBase2 pa2 sm
        (revealB f.kOn bSt sid)))
    (liftSigDdhNoFgArm S .v0 (gdhWrapDelegNoFgLeg fun pa2 sm bSt sk => wrapSim2 pa2 (registerGdhB sm bSt sk)))
    (liftSigDdhNoFgArm S (finPairToNatE S.N_id S.N_recv .v0) (gdhWrapDelegNoFgLeg fun pa2 sm bSt x => wrapBase2 pa2
        sm (revealSpkB f.kOn bSt x)))

theorem gdh1KeyKindHandleNSCH_primQueries_le (S : Setup) (b : QueryBudget) :
    (gdh1KeyKindHandleNSCH S b).queries chalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 32 := by
  obtain ⟨h1, h2, h3, h4, h9, h10, h12, h13, h14⟩ := gdhNoFgArms_le32 S b
  unfold gdh1KeyKindHandleNSCH
  dsimp only
  exact dispatchKeyIndQ_queries_le' S .v1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    h1 h2 h3 h4 (by simp only [Comp.queries]; omega) (by simp only [Comp.queries]; omega)
    (by simp only [Comp.queries]; omega) (by simp only [Comp.queries]; omega)
    h9 h10 (by simp only [Comp.queries]; omega) h12 h13 h14

theorem gdh1KeyKindHandleCH_eval_NS (S : Setup) (b : QueryBudget)
    (s : gdh1KeyActiveKindStateTy.denote) (t : KeyIndQuery S) (ht : isSessionQ t = false) :
    (gdh1KeyKindHandleCH S b).eval (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) =
      (gdh1KeyKindHandleNSCH S b).eval (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) :=
  dispatchKeyIndQ_eval_NS S .v1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t rfl ht

set_option linter.unusedSimpArgs false in
theorem fgKeyInd1KeyGapDhKindAtomicProgH_init_primQueries (S : Setup) (b : QueryBudget) :
    (gdh1KeyKindInitC S b).queries chalIfacePrimQueryWeight samplerZeroQueryWeight = 0 := by
  refine Nat.le_zero.mp ?_
  unfold gdh1KeyKindInitC
  simp only [Comp.queries, Nat.add_zero, samplerZeroQueryWeight_eq]
  refine (mapComp_queries_le tlSigDdhKeyInd lcPrimW lcZeroWS chalIfacePrimQueryWeight tlSigDdhKeyInd_primW
      (gdh1KeyKindBaseInit S b)).trans ?_
  simp [gdh1KeyKindBaseInit, letV_queries, bindV_queries, liftGdhComp_queries_prim,
    initParams1KeyKindC_queries_zero, gPrim_sBool_queries_wsZero, Comp.queries]

set_option linter.unusedSimpArgs false in
theorem fgKeyInd1KeyGapDhKindAtomicProgH_finish_primQueries (S : Setup) (b : QueryBudget) :
    (gdh1KeyKindFinishCH S b).queries chalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      3 * S.N_dh + S.N_sess_tot := by
  have hfOnD : min (keyIndKFuelsOfBudget S b).kOn S.N_dh ≤ S.N_dh := Nat.min_le_right _ _
  have hfOnS : min (keyIndKFuelsOfBudget S b).kOn S.N_sess_tot ≤ S.N_sess_tot := Nat.min_le_right _ _
  unfold gdh1KeyKindFinishCH runAt2
  simp only [Comp.queries, compRename_queries', Nat.zero_add]
  refine (liftGdhAtomic_primUB_le (gdhFinishKH S (keyIndKFuelsOfBudget S b))).trans ?_
  simp only [gdhFinishKH, extractMode0KCH,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.logFindC,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.spkPowsC,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.findMapStepC,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initDh1CandHC,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.respDh1CandC,
    letV_queriesUB, bindV_queriesUB, caseOptV_queriesUB, findMV_queriesUB,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh.mapMV_queriesUB,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh.foldMV_queriesUB,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh.ddhQ_queriesUB_wPrimGdh,
    gPrim_queriesUB_wPrimGdh, qPow8_queriesUB, qX25519_queriesUB, Comp.queriesUB]; linarith

end QueryBounds

theorem fgKeyInd1KeyGapDhKindAtomicProgH_primBounded_split (S : Setup) (b : QueryBudget) (q m : Nat)
    (A : Unit → OracleComp (unifSpec + keyIndSpec S) Bool)
    (hA : ∀ a, (A a).IsQueryBoundP (isGameQuery (G := keyIndSpec S)) q)
    (hAH : ∀ a, (A a).IsQueryBoundP (onGame (G := keyIndSpec S) (fun t => isSessionQ t = true)) m)
    (UV : _root_.SignalPqxdh.Bytes × _root_.SignalPqxdh.Bytes) :
    ((fgKeyInd1KeyGapDhKindAtomicProgH S b).eval A UV).IsQueryBoundP (fun q => isPrimQuery q = true)
      (32 * (q - min q m) + 16 * (min q m + 1) * (5 * S.N_dh + S.N_sess_tot + 12)) := by
  refine (CostedReduction.queryBound_eval₂ (fgKeyInd1KeyGapDhKindAtomicProgH S b)
    (fun q => isPrimQuery q = true) chalIfacePrimQueryWeight samplerZeroQueryWeight
    pqSigAndDdhIface_primW_hw pqSigAndDdhIface_fwdU_primBound
    (fun t => isSessionQ t = true) (kL := 32) (kH := 16 * (5 * S.N_dh + S.N_sess_tot + 12)) (by omega)
    (fun t s _ => (Comp.queryBound_eval _ _ _ pqSigAndDdhIface_primW_hw pqSigAndDdhIface_fwdU_primBound _ _).mono
      ((gdh1KeyKindHandleCH_primQueries_le S b).trans (by omega)))
    (fun t s ht => by
      dsimp only [fgKeyInd1KeyGapDhKindAtomicProgH]
      rw [gdh1KeyKindHandleCH_eval_NS S b s t (by simpa using ht)]
      exact (Comp.queryBound_eval _ _ _ pqSigAndDdhIface_primW_hw pqSigAndDdhIface_fwdU_primBound _ _).mono
        (gdh1KeyKindHandleNSCH_primQueries_le S b))
    A q m hA hAH UV).mono ?_
  dsimp only [fgKeyInd1KeyGapDhKindAtomicProgH]
  rw [fgKeyInd1KeyGapDhKindAtomicProgH_init_primQueries]
  exact split_arith_kind q (min q m) _ _ (min_le_left _ _) (by omega)
    ((fgKeyInd1KeyGapDhKindAtomicProgH_finish_primQueries S b).trans (by omega))

/-- Structural primitive cap of the hoisted `gdh` program at `gdhPrimQueryBudget`. -/
theorem fgKeyInd1KeyGapDhKindAtomicProgH_primBounded_gdhPrimQueryBudget (S : Setup)
    (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b)
    (UV : _root_.SignalPqxdh.Bytes × _root_.SignalPqxdh.Bytes) :
    ((fgKeyInd1KeyGapDhKindAtomicProgH S b).eval (fun _ => A.1.run) UV).IsQueryBoundP
      (fun q => isPrimQuery q = true) (gdhPrimQueryBudget S b) :=
  (fgKeyInd1KeyGapDhKindAtomicProgH_primBounded_split S b b.q_total (min b.q_on S.N_sess_tot)
    (fun _ => A.1.run) (keyIndAdv_gameBound S b A) (fun _ => keyIndAdv_sessionBound_on S b A) UV).mono
    (le_of_eq (split_prim_eq_gdhPrimQueryBudget S b))

end

end Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindGapDhPrimBoundsH
