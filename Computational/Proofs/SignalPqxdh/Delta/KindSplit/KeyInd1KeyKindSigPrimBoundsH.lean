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
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhSessionSplit -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhProofs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeySigBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndGapDhProofsBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndHoistBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndSigKemBounds
public import Computational.Specifications.Pqxdh.Bound
import Computational.Proofs.LegacySpec.Pqxdh.Security.Headline

/-!
# Primitive-Query Bounds for the Hoisted `sig` KeyInd Program (E8 lane A1)

For `sigKeyInd1KeyKindAtomicProgH`:

* `sig1KeyKindHandleCH_primQueries_le`: syntactic per-step primitive-query bound
  `160 + 76 * N_dh + 16 * N_sess_tot` (as for the unhoisted program);
* `sigKeyInd1KeyKindAtomicProgH_q_prim`: the syntactic `primQueryBudget` total;
* `sigKeyInd1KeyKindAtomicProgH_primBounded_gdhPrimQueryBudget`: the structural (semantic) cap
  `IsQueryBoundP (H.eval …) isPrimQuery (gdhPrimQueryBudget S b)` for a `b`-bounded adversary,
  via `CostedReduction.queryBound_eval₂` with heavy class `isSessionQ`.
-/

namespace Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigPrimBoundsH

public section

set_option autoImplicit false

open OracleSpec OracleComp
open _root_.ReductionDsl (Expr Comp Var Ty Env Iface CostedReduction
  pqAtomicSig pqAtomicOps pqSigAndDdhIface pqKeyIndCodec PB isGameQuery onGame)
open _root_.SignalPqxdh (Setup QueryBudget keyIndSpec KeyIndQuery BoundedAdv KeyIndAdversary
  isPrimQuery PrimBaseSpec sigAndDdhSpec)
open _root_.SignalPqxdh.Security (primQueryBudget gdhPrimQueryBudget
  chalIfacePrimQueryWeight samplerZeroQueryWeight)
open _root_.SignalPqxdh.LegacyCosted (sigAndDdhOracle)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (
  Ext PT keyIndStateTy wrapBase2 wrapSim2 genOpkGdh2B
  corruptB testB revealB registerGdhB revealSpkB
  s1Prim_primUB qSigDdhSign_primUB liftGdhToSigDdh_primUB
  koskSenderOkPowsHC finishAcceptGdhHC)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh (
  letV_queriesUB bindV_queriesUB caseOptV_queriesUB
  wPrimBase wsZeroBase gPrim_queriesUB_wPrimGdh
  koskBundleOkPowsHC_primUB resolveSigPkHC_primUB lookupSpkSkHC_primUB honestPeerHC_primUB
  checkProvHC_primUB findHonestHC_primUB chooseInitRandHC_primUB chooseRespRandHC_primUB
  bundleP8C_primUB computePosC_primUB computeOptPosInitC_primUB mkSecretPosC_primUB
  sBytes32_queriesUB sRandom64_queriesUB qX25519_queriesUB qX25519Base_queriesUB
  qIsCanonical_queriesUB qPow8_queriesUB qSigSign_queriesUB qSigVerify_queriesUB
  qKemKeyGen_queriesUB qKemEncaps_queriesUB qKemDecaps_queriesUB)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (
  isSessionQ keyIndAdv_gameBound keyIndAdv_sessionBound_on split_prim_eq_gdhPrimQueryBudget)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (sig1KeyActiveInitPrinB)
open Computational.Proofs.SignalPqxdh.AtomicLift (
  tlSigDdhKeyInd compRename mapComp_queries_le samplerZeroQueryWeight_eq tlSigDdhKeyInd_primW finSidToNatExpr)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (
  sig1KeyKindInitC sig1KeyKindFinishC sig1KeyKindBaseInit sigKindRoArm
  sigKindInitPrinLeg sigWrapGdh2NoFgLeg liftSigDdhNoFgArm liftSigDdhSessArm sig1KeyActiveKindStTy)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH (
  sigKeyInd1KeyKindAtomicProgH sig1KeyKindHandleCH
  sig1KeyTargetGenSpkBH genSpkGdh2BH sigKindGenSpkLegH
  sigKindInitiateSessLegH sigKindAcceptOpkSessLegH sigKindAcceptNoOpkSessLegH extract1KeyActiveHC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (
  dispatchKeyIndQ atomicRNoneE runAt2 finPairToNatE finTripleToNatE initPayToNatE accPayToNatE)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK (
  KeyIndKFuels keyIndKFuelsOfBudget)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKH (
  initiateGdh2ShadowBH acceptOpkGdhCoreShadowBH acceptOpkGdh2ShadowBH acceptNoOpkGdhShadowBH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (aop)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindBoundsCommon (
  compRename_queries dispatchKeyIndQ_queries_le split_arith_kind)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigDdhBoundsCommon (
  lcPrimW lcZeroWS liftSigDdhNoFgArm_primUB_le liftSigDdhSessArm_primUB_le
  loc_wrapBase2_primUB loc_wrapSim2_primUB fgPatchShadowC_primUB sigKindRoArm_primQueries_le)

/-! ## Generic dispatch helpers (delegating to `KeyInd1KeyKindBoundsCommon`) -/

theorem compRename_queries' {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (wQ : I.Tag → Nat) (wS : I.smp.Samp → Nat) :
    ∀ {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (ρ : ∀ {a}, Var Γ a → Var Δ a) (c : Comp pqAtomicOps I Γ t),
      (compRename ρ c).queries wQ wS = c.queries wQ wS :=
  compRename_queries wQ wS

theorem dispatchKeyIndQ_queries_le' {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} (S : Setup) {Γ : List (Ty pqAtomicSig)} {τ : Ty pqAtomicSig}
    (qE : Expr pqAtomicOps Γ ((pqKeyIndCodec S).Q))
    (wQ : I.Tag → Nat) (wS : I.smp.Samp → Nat) (M : Nat)
    (c1 c2 : Comp pqAtomicOps I (.base (.fin S.N_id) :: Γ) τ)
    (c3 : Comp pqAtomicOps I (.prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)) :: Γ) τ)
    (c4 : Comp pqAtomicOps I (.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv)) (.base (.fin S.N_opk))) ::
        Γ) τ)
    (c5 : Comp pqAtomicOps I (.prod (.base (.fin S.N_id))
        (.prod (.base (.fin S.N_send_opk)) _root_.ReductionDsl.bundleT) :: Γ) τ)
    (c6 : Comp pqAtomicOps I (.prod (.base (.fin S.N_id))
        (.prod (.base (.fin S.N_send_no_opk)) _root_.ReductionDsl.bundleT) :: Γ) τ)
    (c7 : Comp pqAtomicOps I (.prod (.base (.fin S.N_id))
        (.prod (.base (.fin S.N_recv)) (.prod (.base (.fin S.N_opk)) _root_.ReductionDsl.hdrT)) :: Γ) τ)
    (c8 : Comp pqAtomicOps I (.prod (.base (.fin S.N_id))
        (.prod (.base (.fin S.N_recv)) (.prod (.base (.fin S.N_no_opk)) _root_.ReductionDsl.hdrT)) :: Γ) τ)
    (c9 : Comp pqAtomicOps I (_root_.ReductionDsl.sidT S :: Γ) τ)
    (c10 : Comp pqAtomicOps I (PB 192 :: Γ) τ) (c11 : Comp pqAtomicOps I (.unit :: Γ) τ)
    (c12 : Comp pqAtomicOps I (_root_.ReductionDsl.sidT S :: Γ) τ) (c13 : Comp pqAtomicOps I (PB 32 :: Γ) τ)
    (c14 : Comp pqAtomicOps I (.prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)) :: Γ) τ)
    (h1 : c1.queries wQ wS ≤ M) (h2 : c2.queries wQ wS ≤ M) (h3 : c3.queries wQ wS ≤ M) (h4 : c4.queries wQ wS ≤ M)
    (h5 : c5.queries wQ wS ≤ M) (h6 : c6.queries wQ wS ≤ M) (h7 : c7.queries wQ wS ≤ M) (h8 : c8.queries wQ wS ≤ M)
    (h9 : c9.queries wQ wS ≤ M) (h10 : c10.queries wQ wS ≤ M) (h11 : c11.queries wQ wS ≤
        M) (h12 : c12.queries wQ wS ≤ M)
    (h13 : c13.queries wQ wS ≤ M) (h14 : c14.queries wQ wS ≤ M) :
    (dispatchKeyIndQ S qE c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14).queries wQ wS ≤ M :=
  dispatchKeyIndQ_queries_le S qE wQ wS M c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14
    h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14

/-- On a non-session query, `dispatchKeyIndQ` evaluates independently of its four session arms. -/
theorem dispatchKeyIndQ_eval_NS {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} (S : Setup) {Γ : List (Ty pqAtomicSig)} {τ : Ty pqAtomicSig}
    (qE : Expr pqAtomicOps Γ ((pqKeyIndCodec S).Q))
    (c1 c2 : Comp pqAtomicOps I (.base (.fin S.N_id) :: Γ) τ)
    (c3 : Comp pqAtomicOps I (.prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)) :: Γ) τ)
    (c4 : Comp pqAtomicOps I (.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv)) (.base (.fin S.N_opk))) ::
        Γ) τ)
    (c5 d5 : Comp pqAtomicOps I (.prod (.base (.fin S.N_id))
        (.prod (.base (.fin S.N_send_opk)) _root_.ReductionDsl.bundleT) :: Γ) τ)
    (c6 d6 : Comp pqAtomicOps I (.prod (.base (.fin S.N_id))
        (.prod (.base (.fin S.N_send_no_opk)) _root_.ReductionDsl.bundleT) :: Γ) τ)
    (c7 d7 : Comp pqAtomicOps I (.prod (.base (.fin S.N_id))
        (.prod (.base (.fin S.N_recv)) (.prod (.base (.fin S.N_opk)) _root_.ReductionDsl.hdrT)) :: Γ) τ)
    (c8 d8 : Comp pqAtomicOps I (.prod (.base (.fin S.N_id))
        (.prod (.base (.fin S.N_recv)) (.prod (.base (.fin S.N_no_opk)) _root_.ReductionDsl.hdrT)) :: Γ) τ)
    (c9 : Comp pqAtomicOps I (_root_.ReductionDsl.sidT S :: Γ) τ)
    (c10 : Comp pqAtomicOps I (PB 192 :: Γ) τ) (c11 : Comp pqAtomicOps I (.unit :: Γ) τ)
    (c12 : Comp pqAtomicOps I (_root_.ReductionDsl.sidT S :: Γ) τ) (c13 : Comp pqAtomicOps I (PB 32 :: Γ) τ)
    (c14 : Comp pqAtomicOps I (.prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)) :: Γ) τ)
    (ρ : Env Γ) (t : KeyIndQuery S) (hq : qE.eval ρ = (pqKeyIndCodec S).qenc t) (hns : isSessionQ t = false) :
    (dispatchKeyIndQ S qE c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14).eval ρ =
      (dispatchKeyIndQ S qE c1 c2 c3 c4 d5 d6 d7 d8 c9 c10 c11 c12 c13 c14).eval ρ :=
  KeyInd1KeyKindSigDdhBoundsCommon.dispatchKeyIndQ_eval_NS S qE c1 c2 c3 c4 c5 d5 c6 d6 c7 d7 c8 d8 c9 c10 c11 c12 c13
      c14 ρ t hq hns

section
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
private theorem sigNoFgArms_le32 (S : Setup) (b : QueryBudget) :
    let f := keyIndKFuelsOfBudget S b
    (liftSigDdhNoFgArm S (aop (.finVal S.N_id) .v0) (sigKindInitPrinLeg f.kOn)).queries chalIfacePrimQueryWeight
        samplerZeroQueryWeight ≤ 32 ∧
    (liftSigDdhNoFgArm S (aop (.finVal S.N_id) .v0) (sigWrapGdh2NoFgLeg fun pa sm bSt u => wrapBase2 pa sm
        (corruptB f.kOn bSt u))).queries chalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 32 ∧
    (liftSigDdhNoFgArm S (finPairToNatE S.N_id S.N_recv .v0) (sigKindGenSpkLegH f.kOn)).queries
        chalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 32 ∧
    (liftSigDdhNoFgArm S (finTripleToNatE S.N_id S.N_recv S.N_opk .v0) (sigWrapGdh2NoFgLeg fun pa sm bSt x =>
        wrapSim2 pa (genOpkGdh2B f.kOn pa sm bSt x))).queries chalIfacePrimQueryWeight samplerZeroQueryWeight ≤
            32 ∧
    (liftSigDdhNoFgArm S (finSidToNatExpr S .v0) (sigWrapGdh2NoFgLeg fun pa sm bSt sid => wrapBase2 pa sm
        (testB f.kOn bSt sid))).queries chalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 32 ∧
    (sigKindRoArm S f).queries chalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 32 ∧
    (liftSigDdhNoFgArm S (finSidToNatExpr S .v0) (sigWrapGdh2NoFgLeg fun pa sm bSt sid => wrapBase2 pa sm
        (revealB f.kOn bSt sid))).queries chalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 32 ∧
    (liftSigDdhNoFgArm S .v0 (sigWrapGdh2NoFgLeg fun pa sm bSt sk => wrapSim2 pa (registerGdhB sm bSt sk))).queries
        chalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 32 ∧
    (liftSigDdhNoFgArm S (finPairToNatE S.N_id S.N_recv .v0) (sigWrapGdh2NoFgLeg fun pa sm bSt x => wrapBase2 pa sm
        (revealSpkB f.kOn bSt x))).queries chalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 32 := by
  intro f
  refine ⟨?_, ?_, ?_, ?_, ?_, (sigKindRoArm_primQueries_le S f).trans (by omega), ?_, ?_, ?_⟩ <;>
    exact (liftSigDdhNoFgArm_primUB_le S _ _).trans (by
      change Comp.queriesUB (I := _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface)
        (_root_.SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight (C := sigAndDdhOracle))
        _root_.SignalPqxdh.LegacyCosted.samplerZeroQueryWeight _ ≤ _
      simp only [sigKindInitPrinLeg, sig1KeyActiveInitPrinB, sigKindGenSpkLegH, sig1KeyTargetGenSpkBH,
          genSpkGdh2BH,
        sigWrapGdh2NoFgLeg, corruptB, genOpkGdh2B, testB, revealB, registerGdhB, revealSpkB,
        loc_wrapBase2_primUB, loc_wrapSim2_primUB, letV_queriesUB, bindV_queriesUB, caseOptV_queriesUB,
        s1Prim_primUB, liftGdhToSigDdh_primUB, gPrim_queriesUB_wPrimGdh, qSigDdhSign_primUB,
        sBytes32_queriesUB, sRandom64_queriesUB, qX25519Base_queriesUB, qPow8_queriesUB,
        qSigSign_queriesUB, qKemKeyGen_queriesUB, Comp.queriesUB]; omega)

set_option linter.unusedSimpArgs false in
private theorem sigSessArmsH_primUB (S : Setup) (f : KeyIndKFuels) :
    (sigKindInitiateSessLegH S f true).queriesUB lcPrimW lcZeroWS ≤ 64 + 15 * min f.kOn S.N_dh + 5 *
        min f.kOn S.N_sess_tot ∧
    (sigKindInitiateSessLegH S f false).queriesUB lcPrimW lcZeroWS ≤ 64 + 15 * min f.kOn S.N_dh + 5 *
        min f.kOn S.N_sess_tot ∧
    (sigKindAcceptOpkSessLegH S f).queriesUB lcPrimW lcZeroWS ≤ 64 + 15 * min f.kOn S.N_dh + 5 *
        min f.kOn S.N_sess_tot ∧
    (sigKindAcceptNoOpkSessLegH S f).queriesUB lcPrimW lcZeroWS ≤ 64 + 15 * min f.kOn S.N_dh + 5 *
        min f.kOn S.N_sess_tot := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (
    change Comp.queriesUB (I := _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface)
      (_root_.SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight (C := sigAndDdhOracle))
      _root_.SignalPqxdh.LegacyCosted.samplerZeroQueryWeight _ ≤ _
    simp only [sigKindInitiateSessLegH, extract1KeyActiveHC, initiateGdh2ShadowBH,
      sigKindAcceptOpkSessLegH, acceptOpkGdh2ShadowBH, acceptOpkGdhCoreShadowBH,
      sigKindAcceptNoOpkSessLegH, acceptNoOpkGdhShadowBH, finishAcceptGdhHC,
      letV_queriesUB, bindV_queriesUB, caseOptV_queriesUB, s1Prim_primUB,
      liftGdhToSigDdh_primUB, gPrim_queriesUB_wPrimGdh,
      honestPeerHC_primUB, koskBundleOkPowsHC_primUB, resolveSigPkHC_primUB,
      lookupSpkSkHC_primUB, checkProvHC_primUB, findHonestHC_primUB, chooseInitRandHC_primUB,
      chooseRespRandHC_primUB, koskSenderOkPowsHC_primUB',
      bundleP8C_primUB, computePosC_primUB, computeOptPosInitC_primUB, mkSecretPosC_primUB, fgPatchShadowC_primUB,
      sBytes32_queriesUB, qX25519_queriesUB, qX25519Base_queriesUB, qIsCanonical_queriesUB, qPow8_queriesUB,
      qSigVerify_queriesUB, qKemEncaps_queriesUB, qKemDecaps_queriesUB, Comp.queriesUB]; omega)

end

/-- Per-step primitive-query bound for the hoisted `sig` handler. -/
theorem sig1KeyKindHandleCH_primQueries_le (S : Setup) (b : QueryBudget) :
    (sig1KeyKindHandleCH S b).queries chalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      160 + 76 * S.N_dh + 16 * S.N_sess_tot := by
  have hfOnD : min (keyIndKFuelsOfBudget S b).kOn S.N_dh ≤ S.N_dh := Nat.min_le_right _ _
  have hfOnS : min (keyIndKFuelsOfBudget S b).kOn S.N_sess_tot ≤ S.N_sess_tot := Nat.min_le_right _ _
  obtain ⟨h1, h2, h3, h4, h9, h10, h12, h13, h14⟩ := sigNoFgArms_le32 S b
  obtain ⟨h5, h6, h7, h8⟩ := sigSessArmsH_primUB S (keyIndKFuelsOfBudget S b)
  unfold sig1KeyKindHandleCH
  dsimp only
  exact dispatchKeyIndQ_queries_le' S .v1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (by omega) (by omega) (by omega) (by omega)
    ((liftSigDdhSessArm_primUB_le S _ _).trans (by omega))
    ((liftSigDdhSessArm_primUB_le S _ _).trans (by omega))
    ((liftSigDdhSessArm_primUB_le S _ _).trans (by omega))
    ((liftSigDdhSessArm_primUB_le S _ _).trans (by omega))
    (by omega) (by omega) (by simp [Comp.queries]) (by omega) (by omega) (by omega)

/-- `sig1KeyKindHandleCH` with the four session arms replaced by the no-op arm. -/
@[expose] def sig1KeyKindHandleNSCH (S : Setup) (b : QueryBudget) :
    Comp pqAtomicOps pqSigAndDdhIface [sig1KeyActiveKindStTy, (pqKeyIndCodec S).Q]
      (.prod ((pqKeyIndCodec S).R) sig1KeyActiveKindStTy) :=
  let f := keyIndKFuelsOfBudget S b
  dispatchKeyIndQ S .v1
    (liftSigDdhNoFgArm S (aop (.finVal S.N_id) .v0) (sigKindInitPrinLeg f.kOn))
    (liftSigDdhNoFgArm S (aop (.finVal S.N_id) .v0) (sigWrapGdh2NoFgLeg fun pa sm bSt u => wrapBase2 pa sm
        (corruptB f.kOn bSt u)))
    (liftSigDdhNoFgArm S (finPairToNatE S.N_id S.N_recv .v0) (sigKindGenSpkLegH f.kOn))
    (liftSigDdhNoFgArm S (finTripleToNatE S.N_id S.N_recv S.N_opk .v0) (sigWrapGdh2NoFgLeg fun pa sm bSt x =>
        wrapSim2 pa (genOpkGdh2B f.kOn pa sm bSt x)))
    (.ret (.pair atomicRNoneE .v1)) (.ret (.pair atomicRNoneE .v1))
    (.ret (.pair atomicRNoneE .v1)) (.ret (.pair atomicRNoneE .v1))
    (liftSigDdhNoFgArm S (finSidToNatExpr S .v0) (sigWrapGdh2NoFgLeg fun pa sm bSt sid => wrapBase2 pa sm
        (testB f.kOn bSt sid)))
    (sigKindRoArm S f) (.ret (.pair atomicRNoneE .v1))
    (liftSigDdhNoFgArm S (finSidToNatExpr S .v0) (sigWrapGdh2NoFgLeg fun pa sm bSt sid => wrapBase2 pa sm
        (revealB f.kOn bSt sid)))
    (liftSigDdhNoFgArm S .v0 (sigWrapGdh2NoFgLeg fun pa sm bSt sk => wrapSim2 pa (registerGdhB sm bSt sk)))
    (liftSigDdhNoFgArm S (finPairToNatE S.N_id S.N_recv .v0) (sigWrapGdh2NoFgLeg fun pa sm bSt x => wrapBase2 pa sm
        (revealSpkB f.kOn bSt x)))

theorem sig1KeyKindHandleNSCH_primQueries_le (S : Setup) (b : QueryBudget) :
    (sig1KeyKindHandleNSCH S b).queries chalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 32 := by
  obtain ⟨h1, h2, h3, h4, h9, h10, h12, h13, h14⟩ := sigNoFgArms_le32 S b
  unfold sig1KeyKindHandleNSCH
  dsimp only
  exact dispatchKeyIndQ_queries_le' S .v1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    h1 h2 h3 h4 (by simp [Comp.queries]) (by simp [Comp.queries]) (by simp [Comp.queries]) (by simp [Comp.queries])
    h9 h10 (by simp [Comp.queries]) h12 h13 h14

theorem sig1KeyKindHandleCH_eval_NS (S : Setup) (b : QueryBudget) (s : sig1KeyActiveKindStTy.denote)
    (t : KeyIndQuery S) (ht : isSessionQ t = false) :
    (sig1KeyKindHandleCH S b).eval (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) =
      (sig1KeyKindHandleNSCH S b).eval (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) :=
  dispatchKeyIndQ_eval_NS S .v1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t rfl ht

/-- `hw` side condition for primitive queries over the atomic `pqSigAndDdhIface`. -/
theorem pqSigAndDdhIface_primW_hw :
    ∀ (g : pqSigAndDdhIface.Tag) (x : (pqSigAndDdhIface.dom g).denote),
      isPrimQuery (pqSigAndDdhIface.enc g x) = true → 1 ≤ chalIfacePrimQueryWeight g := by
  intro g x hx
  rcases g with t | c'
  · simp [chalIfacePrimQueryWeight]
  · rcases c' with m | ⟨⟩ <;> simp [isPrimQuery] at hx

/-- `hU` side condition for primitive queries over the atomic `pqSigAndDdhIface`. -/
theorem pqSigAndDdhIface_fwdU_primBound (n : ℕ) :
    (pqSigAndDdhIface.fwdU n).IsQueryBoundP (fun q => isPrimQuery q = true) 0 := by
  change IsQueryBoundP (liftM (OracleSpec.query (spec := PrimBaseSpec + sigAndDdhSpec) (.inl (.inl n))) :
    OracleComp (PrimBaseSpec + sigAndDdhSpec) _) (fun qr => isPrimQuery qr = true) 0
  rw [isQueryBoundP_query_iff]
  simp [isPrimQuery]

theorem sigKeyInd1KeyKindAtomicProgH_init_primQueries (S : Setup) (b : QueryBudget) :
    (sig1KeyKindInitC S b).queries chalIfacePrimQueryWeight samplerZeroQueryWeight = 0 := by
  refine Nat.le_zero.mp ?_
  unfold sig1KeyKindInitC
  simp only [Comp.queries, Nat.add_zero, samplerZeroQueryWeight_eq]
  exact Nat.le_trans (mapComp_queries_le tlSigDdhKeyInd lcPrimW lcZeroWS chalIfacePrimQueryWeight
      tlSigDdhKeyInd_primW _)
    (Nat.le_trans (Comp.queries_le_queriesUB lcPrimW lcZeroWS (sig1KeyKindBaseInit S b)) (Nat.le_of_eq rfl))

theorem sigKeyInd1KeyKindAtomicProgH_finish_primQueries :
    sig1KeyKindFinishC.queries chalIfacePrimQueryWeight samplerZeroQueryWeight = 0 := by
  refine Nat.le_zero.mp ?_
  unfold sig1KeyKindFinishC runAt2
  simp only [Comp.queries, compRename_queries', Nat.zero_add, samplerZeroQueryWeight_eq]
  exact Nat.le_trans (mapComp_queries_le tlSigDdhKeyInd lcPrimW lcZeroWS chalIfacePrimQueryWeight
      tlSigDdhKeyInd_primW _) (Nat.le_of_eq rfl)

theorem sigKeyInd1KeyKindAtomicProgH_primBounded_split (S : Setup) (b : QueryBudget) (q m : Nat)
    (A : Unit → OracleComp (unifSpec + keyIndSpec S) Bool)
    (hA : ∀ a, (A a).IsQueryBoundP (isGameQuery (G := keyIndSpec S)) q)
    (hAH : ∀ a, (A a).IsQueryBoundP (onGame (G := keyIndSpec S) (fun t => isSessionQ t = true)) m)
    (pk : _root_.SignalPqxdh.Bytes) :
    ((sigKeyInd1KeyKindAtomicProgH S b).eval A pk).IsQueryBoundP (fun q => isPrimQuery q = true)
      (32 * (q - min q m) + 16 * (min q m + 1) * (5 * S.N_dh + S.N_sess_tot + 12)) := by
  refine (CostedReduction.queryBound_eval₂ (sigKeyInd1KeyKindAtomicProgH S b)
    (fun q => isPrimQuery q = true) chalIfacePrimQueryWeight samplerZeroQueryWeight
    pqSigAndDdhIface_primW_hw pqSigAndDdhIface_fwdU_primBound
    (fun t => isSessionQ t = true) (kL := 32) (kH := 16 * (5 * S.N_dh + S.N_sess_tot + 12)) (by omega)
    (fun t s _ => (Comp.queryBound_eval _ _ _ pqSigAndDdhIface_primW_hw pqSigAndDdhIface_fwdU_primBound _ _).mono
      ((sig1KeyKindHandleCH_primQueries_le S b).trans (by omega)))
    (fun t s ht => by
      dsimp only [sigKeyInd1KeyKindAtomicProgH]
      rw [sig1KeyKindHandleCH_eval_NS S b s t (by simpa using ht)]
      exact (Comp.queryBound_eval _ _ _ pqSigAndDdhIface_primW_hw pqSigAndDdhIface_fwdU_primBound _ _).mono
        (sig1KeyKindHandleNSCH_primQueries_le S b))
    A q m hA hAH pk).mono ?_
  dsimp only [sigKeyInd1KeyKindAtomicProgH]
  rw [sigKeyInd1KeyKindAtomicProgH_init_primQueries, sigKeyInd1KeyKindAtomicProgH_finish_primQueries]
  exact split_arith_kind q (min q m) _ 0 (min_le_left _ _) (by omega) (Nat.zero_le _)

/-- Structural primitive cap of the hoisted `sig` program at `gdhPrimQueryBudget`. -/
theorem sigKeyInd1KeyKindAtomicProgH_primBounded_gdhPrimQueryBudget (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (KeyIndAdversary S) b) (pk : _root_.SignalPqxdh.Bytes) :
    ((sigKeyInd1KeyKindAtomicProgH S b).eval (fun _ => A.1.run) pk).IsQueryBoundP
      (fun q => isPrimQuery q = true) (gdhPrimQueryBudget S b) :=
  (sigKeyInd1KeyKindAtomicProgH_primBounded_split S b b.q_total (min b.q_on S.N_sess_tot)
    (fun _ => A.1.run) (keyIndAdv_gameBound S b A) (fun _ => keyIndAdv_sessionBound_on S b A) pk).mono
    (le_of_eq (split_prim_eq_gdhPrimQueryBudget S b))

end

end Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigPrimBoundsH
