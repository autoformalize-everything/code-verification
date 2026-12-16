/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Computational.Proofs.SignalPqxdh.AtomicLift
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindGapDhBoundsArms -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhProofs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndGapDhProofsBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKCost
public import Computational.Specifications.Pqxdh.Bound
public import Computational.Proofs.LegacySpec.Pqxdh.Security.Headline  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHCost

/-!
# Public per-arm cost bounds for the hoisted gap-DH handler `gdh1KeyKindHandleCH`

Exposes `gdhOnlineArmsH_all_cost_le` publicly for the per-kind form-1 fuel route (`GdhHgKindTagCap`).
-/

namespace Computational.Proofs.WordRAM.Form1.GdhHOnlineArms

public section

set_option autoImplicit false

open _root_.ReductionDsl (Expr Comp Var Ty pqAtomicSig pqAtomicOps pqSigAndDdhIface pqKeyIndCodec
  PB bits atomicPureOps AtomicPureOp)
open _root_.SignalPqxdh (Setup QueryBudget)
open _root_.SignalPqxdh.LegacyCosted (pqxdhOps)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (
  PT letV bindV caseOptV keyIndRespTy keyIndStateTy simTy paramsTy params2Ty gdhState2Ty
  smMk smUpd stMk stUpd pa2Mk paU paV paUp paPrinFlag paPrinIdx paSpkIdx paOpkMode paOpkIdx
  wrapBase2 wrapSim2 corruptB testB revealB registerGdhB revealSpkB
  bits_0 bits_1 bits_32 natEq nat2Eq nat3Eq sidEq eLet2
  stPrin stSpks stOpks peIkAPk peSecIKAsign peUpd peMk sbUpd sbMk
  buMk oeMk seUpd seMk reUpd reMk rs freshE)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh (
  letV_costUB bindV_costUB caseOptV_costUB eLet_costUB eCaseOpt_costUB eCaseSum_costUB
  eFind_costUB eAny_costUB eMap_costUB litB_costUB takeKB_costUB lenB_costUB u32OfNat_costUB
  sBytes32_costUB sRandom64_costUB qX25519Base_costUB qPow8_costUB qSigSign_costUB qKemKeyGen_costUB
  gPrim_costUB v_costUB encEC_costUB encKEM_costUB
  rNone_costUB rInitPrin_costUB rPk_costUB rCorr_costUB rBundle_costUB rDrKey_costUB rSpkSk_costUB
  smBase_costUB smFgL_costUB smRaw_costUB smLog_costUB smPows_costUB)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (liftGdhComp liftGdhComp_costUB
  sigChalQ_dsl_costUB)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (optNatMatchesE
  gdh1KeyActiveStateTy initPrin1KeyActiveGdhB genOpkActiveGdhB)
open Computational.Proofs.SignalPqxdh.AtomicLift (mapExpr mapComp tlSigDdhKeyInd embedTy
  exprRename_cost compRename_cost mapComp_cost_eleven_mul_le expr_cost_two_mul_le finSidToNatExpr)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (aop)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (
  finPairToNatE finTripleToNatE initPayToNatE accPayToNatE atomicRNoneE runAt2)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK (
  KeyIndKFuels fgShadowAtomicTy fgSessCtrTy gdhLift1Key liftGdhAtomic)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (
  gdhKindInitPrinLeg gdhKindGenOpkLeg gdhWrapDelegNoFgLeg gdh1KeyActiveKindStateTy
  liftSigDdhNoFgArm liftSigDdhSessArm)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindGapDhBoundsArms
  (gdhOnlineArmBudget)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH (
  genSpkGdhActiveBH genSpk1KeyActiveGdhBH gdhKindGenSpkLegH
  gdhKindInitiateSessLegH gdhKindAcceptOpkSessLegH gdhKindAcceptNoOpkSessLegH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHCost (
  initiateGdhActiveShadowInnerBH_atomic_cost_le acceptOpkGdh2ShadowBH_atomic_cost_le
  acceptNoOpkGdhShadowBH_atomic_cost_le)

set_option allowUnsafeReducibility true in
attribute [local implicit_reducible]
  _root_.SignalPqxdh.LegacyCosted.sigAndDdhOracle
  _root_.SignalPqxdh.LegacyCosted.gapDhDdhOracle
  _root_.SignalPqxdh.LegacyCosted.pqChalIface
  _root_.SignalPqxdh.LegacyCosted.pqPrimIface
  _root_.SignalPqxdh.LegacyCosted.pqGapDhIface
  _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
  _root_.SignalPqxdh.LegacyCosted.pqSamplers

private theorem mapExpr_cost_le_two_costUB {Γ : List PT} {τ : PT} (e : Expr pqxdhOps Γ τ) :
    (mapExpr e).cost ≤ 2 * e.costUB := by
  have h1 := expr_cost_two_mul_le e
  have h2 := (Comp.ret (I := _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface) e).cost_le_costUB
  simp only [Comp.cost, Comp.costUB] at h2; omega

private theorem mapComp_sigDdh_cost_le_11 {Γ : List PT} {τ : PT}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface Γ τ) :
    (mapComp tlSigDdhKeyInd c).cost ≤ 11 * c.costUB := by
  have h1 := mapComp_cost_eleven_mul_le tlSigDdhKeyInd c
  have h2 := c.cost_le_costUB; omega

private theorem mapComp_liftGdh_cost_le_3 {Γ : List PT} {τ : PT}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqGapDhIface Γ τ) :
    (mapComp tlSigDdhKeyInd (liftGdhComp c)).cost ≤ 3 * c.costUB := by
  change (liftGdhAtomic gdhLift1Key c).cost ≤ _
  rw [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKCost.liftGdhAtomic_gdhLift1Key_cost_eq]
  have h11 := mapComp_cost_eleven_mul_le Computational.Proofs.SignalPqxdh.AtomicLift.tlGapDhKeyInd c
  have hUB := c.cost_le_costUB
  dsimp only [liftGdhAtomic,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.gdhLift2Key]
  omega

private theorem letV_cost {Γ : List PT} {τ₁ τ₂ : PT} (e : Expr pqxdhOps Γ τ₁)
    (k : Var (τ₁ :: Γ) τ₁ → Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface (τ₁ :: Γ) τ₂)
    {Bk : Nat} (hk : (mapComp tlSigDdhKeyInd (k .zero)).cost ≤ Bk) :
    (mapComp tlSigDdhKeyInd (letV e k)).cost ≤ 2 * e.costUB + Bk + 2 := by
  have he := mapExpr_cost_le_two_costUB e; simp only [letV, mapComp, Comp.cost] at hk ⊢; omega

private theorem bindV_cost {Γ : List PT} {τ₁ τ₂ : PT}
    (m : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface Γ τ₁)
    (k : Var (τ₁ :: Γ) τ₁ → Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface (τ₁ :: Γ) τ₂)
    {Bm Bk : Nat} (hm : (mapComp tlSigDdhKeyInd m).cost ≤ Bm)
    (hk : (mapComp tlSigDdhKeyInd (k .zero)).cost ≤ Bk) :
    (mapComp tlSigDdhKeyInd (bindV m k)).cost ≤ Bm + Bk + 1 := by
  simp only [bindV, mapComp, Comp.cost] at hm hk ⊢; omega

private theorem ite_cost {Γ : List PT} {τ : PT} (b : Expr pqxdhOps Γ .bool)
    (t e : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface Γ τ)
    {Bt Be : Nat} (ht : (mapComp tlSigDdhKeyInd t).cost ≤ Bt)
    (he : (mapComp tlSigDdhKeyInd e).cost ≤ Be) :
    (mapComp tlSigDdhKeyInd (.ite b t e)).cost ≤ 2 * b.costUB + max Bt Be + 1 := by
  have hb := mapExpr_cost_le_two_costUB b; simp only [mapComp, Comp.cost] at ht he ⊢; omega

private theorem caseOptV_cost {Γ : List PT} {τ₁ τ₂ : PT} (o : Expr pqxdhOps Γ (.opt τ₁))
    (kn : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface Γ τ₂)
    (ks : Var (τ₁ :: Γ) τ₁ → Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface (τ₁ :: Γ) τ₂)
    {Bn Bs : Nat} (hn : (mapComp tlSigDdhKeyInd kn).cost ≤ Bn)
    (hs : (mapComp tlSigDdhKeyInd (ks .zero)).cost ≤ Bs) :
    (mapComp tlSigDdhKeyInd (caseOptV o kn ks)).cost ≤ 2 * o.costUB + max Bn (Bs + 1) + 2 := by
  have ho := mapExpr_cost_le_two_costUB o; simp only [caseOptV, mapComp, Comp.cost] at hn hs ⊢; omega

private theorem ret_cost {Γ : List PT} {τ : PT} (e : Expr pqxdhOps Γ τ) :
    (mapComp tlSigDdhKeyInd (I := _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface) (.ret e)).cost ≤
      2 * e.costUB + 1 := by
  have h := mapExpr_cost_le_two_costUB e; dsimp only [mapComp, Comp.cost]; omega

set_option linter.unusedSimpArgs false in
private theorem gdhPayExprs_cost_le (S : Setup) {A : Ty pqAtomicSig} (N_s N_o : Nat) :
    (aop (.finVal S.N_id) (.v0 : Expr pqAtomicOps [.base (.fin S.N_id), A, (pqKeyIndCodec S).Q] _)).cost ≤ 60 ∧
    (finPairToNatE S.N_id S.N_recv
      (.v0 : Expr pqAtomicOps [.prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)), A, (pqKeyIndCodec S).Q] _)).cost ≤ 60 ∧
    (finTripleToNatE S.N_id S.N_recv S.N_opk
      (.v0 : Expr pqAtomicOps [.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv)) (.base (.fin S.N_opk))),
        A, (pqKeyIndCodec S).Q] _)).cost ≤ 60 ∧
    (finSidToNatExpr S (.v0 : Expr pqAtomicOps (_root_.ReductionDsl.sidT S :: [A, (pqKeyIndCodec S).Q]) _)).cost ≤ 60 ∧
    (initPayToNatE N_s S
      (.v0 : Expr pqAtomicOps [.prod (.base (.fin S.N_id)) (.prod (.base (.fin N_s))
        (_root_.ReductionDsl.bundleT (ℓ := 0) (Pt := Empty))), A, (pqKeyIndCodec S).Q] _)).cost ≤ 60 ∧
    (accPayToNatE N_o S
      (.v0 : Expr pqAtomicOps [.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv))
        (.prod (.base (.fin N_o)) (_root_.ReductionDsl.hdrT (ℓ := 0) (Pt := Empty)))),
        A, (pqKeyIndCodec S).Q] _)).cost ≤ 60 ∧
    (.v0 : Expr pqAtomicOps [PB 32, A, (pqKeyIndCodec S).Q] (PB 32)).cost ≤ 60 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [finPairToNatE, finTripleToNatE, finSidToNatExpr, initPayToNatE, accPayToNatE,
      aop, Expr.cost, Expr.v0, pqAtomicOps, atomicPureOps, AtomicPureOp.cost]; omega)

private theorem liftSigDdhNoFgArm_cost_le (S : Setup) {stTy qPayTy : PT} {PayAtomic : Ty pqAtomicSig}
    (payE : Expr pqAtomicOps
      (PayAtomic :: [.prod (embedTy stTy) fgShadowAtomicTy, (pqKeyIndCodec S).Q]) (embedTy qPayTy))
    (arm : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
      [stTy, qPayTy] (.prod keyIndRespTy stTy)) :
    (liftSigDdhNoFgArm S payE arm).cost ≤ payE.cost + (mapComp tlSigDdhKeyInd arm).cost + 20 := by
  unfold liftSigDdhNoFgArm runAt2
  simp only [Comp.cost, compRename_cost, exprRename_cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2]; omega

private theorem liftSigDdhSessArm_cost_le (S : Setup) {stTy qPayTy : PT} {PayAtomic : Ty pqAtomicSig}
    (payE : Expr pqAtomicOps
      (PayAtomic :: [.prod (embedTy stTy) fgShadowAtomicTy, (pqKeyIndCodec S).Q]) (embedTy qPayTy))
    (arm : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
      [.prod stTy fgSessCtrTy, qPayTy] (.prod keyIndRespTy (.prod stTy fgSessCtrTy))) :
    (liftSigDdhSessArm S payE arm).cost ≤ payE.cost + (mapComp tlSigDdhKeyInd arm).cost + 40 := by
  unfold liftSigDdhSessArm runAt2
  simp only [Comp.cost, compRename_cost, exprRename_cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2]; omega

set_option linter.unusedSimpArgs false in
private theorem gdhWrapDelegNoFgLeg_cost_le {qPayTy : PT}
    (gdhBody : Var [params2Ty, paramsTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.gdh1KeyStateTy,
        gdh1KeyActiveStateTy, qPayTy] params2Ty →
      Var [simTy, params2Ty, paramsTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.gdh1KeyStateTy,
        gdh1KeyActiveStateTy, qPayTy] simTy →
      Var [keyIndStateTy, simTy, params2Ty, paramsTy,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.gdh1KeyStateTy,
        gdh1KeyActiveStateTy, qPayTy] keyIndStateTy →
      Var [gdh1KeyActiveStateTy, qPayTy] qPayTy →
      Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqGapDhIface
        [keyIndStateTy, simTy, params2Ty, paramsTy,
          _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.gdh1KeyStateTy,
          gdh1KeyActiveStateTy, qPayTy] (.prod keyIndRespTy gdhState2Ty)) :
    (mapComp tlSigDdhKeyInd (gdhWrapDelegNoFgLeg gdhBody)).cost ≤
      3 * (gdhBody .zero .zero .zero (.succ .zero)).costUB + 200 := by
  apply Nat.le_trans
  · dsimp only [gdhWrapDelegNoFgLeg]
    repeat apply letV_cost
    exact bindV_cost _ _ (mapComp_liftGdh_cost_le_3 _) (ret_cost _)
  · simp only [pa2Mk, paU, paV, paUp, paOpkMode, smBase_costUB, v_costUB, Expr.costUB, bits_1]; omega

set_option linter.unusedSimpArgs false in
private theorem gdhSessLegsH_atomic_cost_le (S : Setup) (f : KeyIndKFuels) :
    (∀ hasOpk, (mapComp tlSigDdhKeyInd (gdhKindInitiateSessLegH S f hasOpk)).cost ≤
      1336 * f.kFg + 12000 * f.kOn + 7000 * min f.kOn S.N_dh +
        23000 * min f.kOn S.N_sess_tot + 55300) ∧
    (mapComp tlSigDdhKeyInd (gdhKindAcceptOpkSessLegH S f)).cost ≤
      1336 * f.kFg + 3000 * f.kOn + 25000 * min f.kOn S.N_dh + 35400 ∧
    (mapComp tlSigDdhKeyInd (gdhKindAcceptNoOpkSessLegH S f)).cost ≤
      1336 * f.kFg + 3000 * f.kOn + 25000 * min f.kOn S.N_dh + 35400 := by
  refine ⟨fun hasOpk => ?_, ?_, ?_⟩
  · apply Nat.le_trans
    · dsimp only [gdhKindInitiateSessLegH]; repeat apply letV_cost
      apply bindV_cost
      · simpa only [liftGdhAtomic, gdhLift1Key] using
          initiateGdhActiveShadowInnerBH_atomic_cost_le gdhLift1Key S f
            .zero .zero .zero .zero .zero hasOpk (.succ .zero)
      · exact ret_cost _
    · simp only [smBase_costUB, v_costUB, Expr.costUB]; linarith
  · apply Nat.le_trans
    · dsimp only [gdhKindAcceptOpkSessLegH]; repeat apply letV_cost
      apply bindV_cost
      · simpa only [liftGdhAtomic, gdhLift1Key] using
          acceptOpkGdh2ShadowBH_atomic_cost_le gdhLift1Key S f
            .zero .zero .zero .zero (.succ .zero)
      · exact ret_cost _
    · simp only [pa2Mk, paU, paV, paUp, paOpkMode, smBase_costUB, v_costUB, Expr.costUB, bits_1]
      linarith
  · apply Nat.le_trans
    · dsimp only [gdhKindAcceptNoOpkSessLegH]; repeat apply letV_cost
      apply bindV_cost
      · simpa only [liftGdhAtomic, gdhLift1Key] using
          acceptNoOpkGdhShadowBH_atomic_cost_le gdhLift1Key S f
            .zero .zero .zero (.succ .zero)
      · exact ret_cost _
    · simp only [smBase_costUB, v_costUB, Expr.costUB]; linarith

private theorem bits_1568 : bits 1568 = 11 := by decide

set_option linter.unusedSimpArgs false in
private theorem gdhNoFgLegs_atomic_cost_le (K : Nat) :
    (mapComp tlSigDdhKeyInd (gdhKindInitPrinLeg K)).cost ≤ 12000 * K + 20000 ∧
    (mapComp tlSigDdhKeyInd (gdhKindGenSpkLegH K)).cost ≤ 12000 * K + 101500 ∧
    (mapComp tlSigDdhKeyInd (gdhKindGenOpkLeg K)).cost ≤ 12000 * K + 20000 ∧
    (mapComp tlSigDdhKeyInd (gdhWrapDelegNoFgLeg fun pa sm bSt u =>
      wrapBase2 pa sm (corruptB K bSt u))).cost ≤ 12000 * K + 20000 ∧
    (mapComp tlSigDdhKeyInd (gdhWrapDelegNoFgLeg fun pa sm bSt sid =>
      wrapBase2 pa sm (testB K bSt sid))).cost ≤ 12000 * K + 20000 ∧
    (mapComp tlSigDdhKeyInd (gdhWrapDelegNoFgLeg fun pa sm bSt sid =>
      wrapBase2 pa sm (revealB K bSt sid))).cost ≤ 12000 * K + 20000 ∧
    (mapComp tlSigDdhKeyInd (gdhWrapDelegNoFgLeg fun pa sm bSt sk =>
      wrapSim2 pa (registerGdhB sm bSt sk))).cost ≤ 12000 * K + 20000 ∧
    (mapComp tlSigDdhKeyInd (gdhWrapDelegNoFgLeg fun pa sm bSt x =>
      wrapBase2 pa sm (revealSpkB K bSt x))).cost ≤ 12000 * K + 20000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (mapComp_sigDdh_cost_le_11 _).trans ?_
    simp only [gdhKindInitPrinLeg, initPrin1KeyActiveGdhB, paPrinFlag, paPrinIdx, paUp,
      smUpd, smMk, smBase_costUB, smFgL_costUB, smRaw_costUB, smLog_costUB, smPows_costUB,
      stPrin, stUpd, stMk, peMk, rNone_costUB, rInitPrin_costUB, natEq, letV_costUB, bindV_costUB,
      liftGdhComp_costUB, gPrim_costUB, sBytes32_costUB, qX25519Base_costUB, eAny_costUB,
      litB_costUB, v_costUB, Comp.costUB, Expr.costUB, List.length_nil, PNat.val_ofNat]; omega
  · apply Nat.le_trans
    · dsimp only [gdhKindGenSpkLegH, genSpk1KeyActiveGdhBH]
      repeat apply letV_cost
      apply ite_cost
      · apply ite_cost (ht := ret_cost _)
        apply caseOptV_cost (hn := ret_cost _)
        apply ite_cost (ht := ret_cost _)
        apply letV_cost
        apply bindV_cost (hm := mapComp_liftGdh_cost_le_3 _)
        apply bindV_cost (hm := mapComp_liftGdh_cost_le_3 _)
        apply letV_cost; apply letV_cost
        apply bindV_cost (hm := mapComp_sigDdh_cost_le_11 _)
        apply bindV_cost (hm := mapComp_liftGdh_cost_le_3 _)
        apply bindV_cost (hm := mapComp_liftGdh_cost_le_3 _)
        exact bindV_cost _ _ (mapComp_sigDdh_cost_le_11 _) (ret_cost _)
      · exact bindV_cost _ _ (mapComp_liftGdh_cost_le_3 _) (ret_cost _)
    · simp only [genSpkGdhActiveBH, optNatMatchesE, eLet2, paSpkIdx, paV, smUpd, smMk,
        smBase_costUB, smFgL_costUB, smRaw_costUB, smLog_costUB, smPows_costUB,
        stPrin, stSpks, stUpd, stMk, peIkAPk, peSecIKAsign, sbMk, buMk,
        rNone_costUB, rBundle_costUB, nat2Eq, natEq, letV_costUB, bindV_costUB, caseOptV_costUB,
        liftGdhComp_costUB, gPrim_costUB, sigChalQ_dsl_costUB, sBytes32_costUB, sRandom64_costUB,
        qX25519Base_costUB, qKemKeyGen_costUB, qSigSign_costUB, encEC_costUB, encKEM_costUB,
        takeKB_costUB, eLet_costUB, eCaseOpt_costUB, eAny_costUB, eFind_costUB, u32OfNat_costUB,
        litB_costUB, v_costUB, Comp.costUB, Expr.costUB, List.length_nil, PNat.val_ofNat,
        bits_0, bits_1, bits_32, _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh.bits_64,
        bits_1568]; omega
  · refine (mapComp_sigDdh_cost_le_11 _).trans ?_
    simp only [gdhKindGenOpkLeg, genOpkActiveGdhB, paOpkMode, paOpkIdx, paV, smUpd, smMk,
      smBase_costUB, smFgL_costUB, smRaw_costUB, smLog_costUB, smPows_costUB,
      stOpks, stUpd, stMk, oeMk, rNone_costUB, rPk_costUB, nat3Eq, nat2Eq, natEq,
      letV_costUB, bindV_costUB, liftGdhComp_costUB, gPrim_costUB, sBytes32_costUB,
      qX25519Base_costUB, eAny_costUB, litB_costUB, v_costUB, Comp.costUB, Expr.costUB,
      List.length_nil, PNat.val_ofNat]; omega
  all_goals {
    refine (gdhWrapDelegNoFgLeg_cost_le _).trans ?_
    simp only [wrapBase2, wrapSim2, corruptB, testB, revealB, registerGdhB, revealSpkB, freshE, rs,
      peUpd, peMk, seUpd, seMk, reUpd, reMk, sbUpd, sbMk, stUpd, stMk, smUpd, smMk,
      gPrim_costUB, smFgL_costUB, smRaw_costUB, smLog_costUB, smPows_costUB,
      rNone_costUB, rCorr_costUB, rDrKey_costUB, rPk_costUB, rSpkSk_costUB,
      bindV_costUB, caseOptV_costUB, eLet_costUB, eCaseOpt_costUB, eCaseSum_costUB, eFind_costUB,
      eMap_costUB, qX25519Base_costUB, qPow8_costUB, lenB_costUB, sidEq, eLet2,
      nat3Eq, nat2Eq, natEq, v_costUB, Comp.costUB, Expr.costUB, PNat.val_ofNat, bits_32]; omega }

theorem gdhOnlineArmsH_all_cost_le (S : Setup) (f : KeyIndKFuels) :
    let A := gdh1KeyActiveKindStateTy
    let B := gdhOnlineArmBudget S f
    (liftSigDdhNoFgArm S (PayAtomic := .base (.fin S.N_id)) (aop (.finVal S.N_id) .v0)
      (gdhKindInitPrinLeg f.kOn)).cost ≤ B ∧
    (liftSigDdhNoFgArm S (PayAtomic := .base (.fin S.N_id)) (aop (.finVal S.N_id) .v0)
      (gdhWrapDelegNoFgLeg fun pa sm bSt u => wrapBase2 pa sm (corruptB f.kOn bSt u))).cost ≤ B ∧
    (liftSigDdhNoFgArm S (PayAtomic := .prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)))
      (finPairToNatE S.N_id S.N_recv .v0) (gdhKindGenSpkLegH f.kOn)).cost ≤ B ∧
    (liftSigDdhNoFgArm S
      (PayAtomic := .prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv)) (.base (.fin S.N_opk))))
      (finTripleToNatE S.N_id S.N_recv S.N_opk .v0) (gdhKindGenOpkLeg f.kOn)).cost ≤ B ∧
    (liftSigDdhSessArm S (PayAtomic := .prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_send_opk))
        (_root_.ReductionDsl.bundleT (ℓ := 0) (Pt := Empty))))
      (initPayToNatE S.N_send_opk S .v0) (gdhKindInitiateSessLegH S f true)).cost ≤ B ∧
    (liftSigDdhSessArm S (PayAtomic := .prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_send_no_opk))
        (_root_.ReductionDsl.bundleT (ℓ := 0) (Pt := Empty))))
      (initPayToNatE S.N_send_no_opk S .v0) (gdhKindInitiateSessLegH S f false)).cost ≤ B ∧
    (liftSigDdhSessArm S (PayAtomic := .prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv))
        (.prod (.base (.fin S.N_opk)) (_root_.ReductionDsl.hdrT (ℓ := 0) (Pt := Empty)))))
      (accPayToNatE S.N_opk S .v0) (gdhKindAcceptOpkSessLegH S f)).cost ≤ B ∧
    (liftSigDdhSessArm S (PayAtomic := .prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv))
        (.prod (.base (.fin S.N_no_opk)) (_root_.ReductionDsl.hdrT (ℓ := 0) (Pt := Empty)))))
      (accPayToNatE S.N_no_opk S .v0) (gdhKindAcceptNoOpkSessLegH S f)).cost ≤ B ∧
    (liftSigDdhNoFgArm S (PayAtomic := _root_.ReductionDsl.sidT S) (finSidToNatExpr S .v0)
      (gdhWrapDelegNoFgLeg fun pa sm bSt sid => wrapBase2 pa sm (testB f.kOn bSt sid))).cost ≤ B ∧
    (Comp.ret (I := pqSigAndDdhIface) (Γ := .unit :: [A, (pqKeyIndCodec S).Q])
      (.pair (atomicRNoneE (S := S)) .v1)).cost ≤ B ∧
    (liftSigDdhNoFgArm S (PayAtomic := _root_.ReductionDsl.sidT S) (finSidToNatExpr S .v0)
      (gdhWrapDelegNoFgLeg fun pa sm bSt sid => wrapBase2 pa sm (revealB f.kOn bSt sid))).cost ≤ B ∧
    (liftSigDdhNoFgArm S (PayAtomic := PB 32) .v0
      (gdhWrapDelegNoFgLeg fun pa sm bSt sk => wrapSim2 pa (registerGdhB sm bSt sk))).cost ≤ B ∧
    (liftSigDdhNoFgArm S (PayAtomic := .prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)))
      (finPairToNatE S.N_id S.N_recv .v0)
      (gdhWrapDelegNoFgLeg fun pa sm bSt x => wrapBase2 pa sm (revealSpkB f.kOn bSt x))).cost ≤ B := by
  intro A B
  obtain ⟨hN1, hN3, hN4, hN2, hN9, hN12, hN13, hN14⟩ := gdhNoFgLegs_atomic_cost_le f.kOn
  obtain ⟨hSi, hSaO, hSaN⟩ := gdhSessLegsH_atomic_cost_le S f
  have hS5 := hSi true; have hS6 := hSi false
  obtain ⟨hP1, hPP, hPT, hPS, hP5b, hP7b, hPV0⟩ :=
    gdhPayExprs_cost_le S (A := .prod (embedTy gdh1KeyActiveStateTy) fgShadowAtomicTy) S.N_send_opk S.N_opk
  obtain ⟨_, _, _, _, hP6b, hP8b, _⟩ :=
    gdhPayExprs_cost_le S (A := .prod (embedTy gdh1KeyActiveStateTy) fgShadowAtomicTy) S.N_send_no_opk S.N_no_opk
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  dsimp only [B, gdhOnlineArmBudget]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (liftSigDdhNoFgArm_cost_le S _ _).trans (by omega)
  · exact (liftSigDdhNoFgArm_cost_le S _ _).trans (by omega)
  · exact (liftSigDdhNoFgArm_cost_le S _ _).trans (by omega)
  · exact (liftSigDdhNoFgArm_cost_le S _ _).trans (by omega)
  · exact (liftSigDdhSessArm_cost_le S _ _).trans (by omega)
  · exact (liftSigDdhSessArm_cost_le S _ _).trans (by omega)
  · exact (liftSigDdhSessArm_cost_le S _ _).trans (by omega)
  · exact (liftSigDdhSessArm_cost_le S _ _).trans (by omega)
  · exact (liftSigDdhNoFgArm_cost_le S _ _).trans (by omega)
  · simp only [atomicRNoneE, Comp.cost, Expr.cost, Expr.v1, pqAtomicOps, atomicPureOps]; omega
  · exact (liftSigDdhNoFgArm_cost_le S _ _).trans (by omega)
  · exact (liftSigDdhNoFgArm_cost_le S _ _).trans (by omega)
  · exact (liftSigDdhNoFgArm_cost_le S _ _).trans (by omega)

end

end Computational.Proofs.WordRAM.Form1.GdhHOnlineArms
