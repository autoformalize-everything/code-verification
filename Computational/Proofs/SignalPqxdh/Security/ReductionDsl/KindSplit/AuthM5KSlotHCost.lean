/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotH -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotCost -- proof-setup: allow-public-import
public import Computational.Specifications.Pqxdh.Security.BoundsNative -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseHCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapHCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfCost
import Computational.Proofs.SignalPqxdh.AtomicLift

/-!
# Cost, Query, and Size Bounds for Hoisted `ckRecv` and `mkRecv` (`AuthM5KSlotHCost`)

Exports step-cost, `stepCostBudgetRAM`, `primQueryBudget`, and `reductionSizeBudget` bounds for
both hoisted recv-side slot-PRF reductions `prfCkRecv1KeyKindProgH` and `prfMkRecv1KeyKindProgH`,
plus the per-arm RO cost bounds consumed by `SplitCost1Cert` and `PqMFAuthM5Prf*`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotHCost

open _root_.SignalPqxdh (Setup QueryBudget authMaxMsgLen authMaxWireLen)
open _root_.SignalPqxdh.Costed (authCodec pqAuthPrimIface pqPrfMkIface)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface msgKeyPrfOracle PTag PSamp B)
open _root_.SignalPqxdh.Security (
  stepCostBudget stepCostBudgetRAM primQueryBudget
  authPrimIfacePrimQueryWeight authChalIfacePrimQueryWeight samplerZeroQueryWeight)
open _root_.ReductionDsl (Ty Var Expr Comp Iface CostedReduction pqAtomicSig pqAtomicOps PB bits
  reductionSizeBudget)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (
  AtomicIface embedTy mapExpr tlAuthPrim tlPrfMk aiAuthPrim aiPrfMk
  tlAuthPrim_primW tlPrfMk_primW tlAuthPrim_sizeLe tlPrfMk_sizeLe
  exprRename_cost exprRename_size mapExpr_size exprLitSize compLitSize pqOpLitSize
  atomicSize_le_budget bits_le_bits_stepCostBudget sampR64W r64W)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (
  avlHeightCap)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  AuthKindFuels roBothAvlTy liftExpr2 aNoneAtomicE
  authQueryAtomicTy authSendQAtomicTy authRecvQAtomicTy)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase (
  dispatchAuthQ_cost_le dispatchAuthQ_queries_le dispatchAuthQ_size_le)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCost (
  ofBudget_bits_K_cap_le)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapHCost (
  shadowArmC_cost shadowArmC_size shadowArmC_queries
  shadowFstC_cost shadowFstC_size shadowFstC_queries
  shadowInitC_cost shadowInitC_size shadowInitC_queries
  shadowBindC_cost shadowBindC_size shadowBindC_queries)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (
  PT Ext v boolOr bindV letV caseOptV eLet eCaseOpt eCaseSum eFind eAny
  litB bytesBeq natEq isSomeE sameSaltKeyE saltBytesE takeKB catB widenB
  samplePrim queryPrim queryDeriveMk liftPrimComp primW primWS mkPrimW mkWS
  drKeyTy sendQTy recvQTy idealShadowTy
  pkbOpkB? pkmPqRatchetMsg pkmAeadCt iasSid iasSpqrSalt? iasDrKey iasRk1 iasCk1_1
  asRoCache asRootRoCache ahsBase aNone hkdfRoC rootRoC
  authMaxMsgLen_val authMaxWireLen_val
  cost_boolOr cost_litB cost_bytesBeq cost_samplePrim cost_queryPrim cost_queryDeriveMk
  cost_letC cost_liftPrimComp sidEq_cost sameSaltKeyE_cost hkdfRoC_cost rootRoC_cost queries_letC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (
  authM5StateTy RSM5 bKeyTy bKeyEq isTargetB2RootKeyE
  iasAd iasAeadCt iasMsgPlain iasMsgPlainWire
  m5Irc m5Mkc pmsIsIdeal pmsDrKey
  m5RecvSchedResTy preparedM5RecvTy pmrSecrets pmrDhR pmrAd pmrMsg pmrIsUncorr
  pmrMatched? pmrSameEph pmrHstDec pmrTag
  liftM5Comp1 liftM5PrimChal1
  m5InitPrin1KeyB m5CorruptB m5GenSpkB m5GenOpkB m5RegisterB
  finishAuthM5RecvKC evalIdealRootCacheKC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseCost (
  liftPrimComp_size liftPrimComp_litSize liftPrimComp_queries
  liftM5Comp1_cost_two_mul_le liftM5Comp1_size_le liftM5Comp1_queries_le
  liftM5PrimChal1_cost_two_mul_le liftM5PrimChal1_size_le liftM5PrimChal1_queries_le
  roM5ShadowArmC_queries_zero roM5ShadowArmC_cost_le roM5ShadowArmC_size_le
  roRootM5ShadowArmC_queries_zero roRootM5ShadowArmC_cost_le roRootM5ShadowArmC_size_le
  syncM5ShadowRespC_queries_zero syncM5ShadowRespC_cost_le syncM5ShadowRespC_size_le
  m5InitPrin1KeyB_cost_le m5InitPrin1KeyB_r64_eq m5InitPrin1KeyB_prim_le m5InitPrin1KeyB_size_le
  m5CorruptB_cost_le m5CorruptB_r64_eq m5CorruptB_prim_eq m5CorruptB_size_le
  m5GenSpkB_cost_le m5GenSpkB_r64_le m5GenSpkB_prim_le m5GenSpkB_size_le
  m5GenOpkB_cost_le m5GenOpkB_r64_eq m5GenOpkB_prim_le m5GenOpkB_size_le
  m5RegisterB_cost_le m5RegisterB_r64_eq m5RegisterB_prim_le m5RegisterB_size_le
  bKeyEq_cost isTargetB2RootKeyE_cost isTargetB2RootKeyE_size_le
  finishAuthM5RecvKC_cost_le finishAuthM5RecvKC_r64_eq finishAuthM5RecvKC_prim_le
  finishAuthM5RecvKC_size_le
  evalIdealRootCacheKC_r64_eq evalIdealRootCacheKC_prim_eq)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH (shA)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseHCost (
  prepareAuthM5SendHC_cost_le prepareAuthM5SendHC_r64_eq prepareAuthM5SendHC_prim_le
  prepareAuthM5SendHC_size_le
  finishUnifSendHC_cost_le finishUnifSendHC_r64_eq finishUnifSendHC_prim_le
  finishUnifSendHC_size_le
  prepareAuthM5RecvHC_cost_le prepareAuthM5RecvHC_r64_eq prepareAuthM5RecvHC_prim_le
  prepareAuthM5RecvHC_size_le)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlot (
  m5SlotMetaTy m5SlotResLegTy m5SlotShadowStTy
  smHalted smForged smTargetKey? smNonB2 smCSlot smMkSeed smBornKeys smBornCount smUpd
  slotHaltedAtomE slotTargetKeyAtomE slotSetHaltedAtomE slotConsNonB2AtomE isTargetB2RootKeyAtomE
  optBKeyEqSomeE evalSlotRecvSchedPreKC evalSlotTargetForgedPrimKC evalSlotTargetForgedChalKC
  slotSyncMetaC slotRoArmC slotRoRootArmC slotBaseArmPrimC slotBaseArmChalC
  prfCkRecvKindInitC prfCkRecvKindFinishC prfMkRecvKindInitC prfMkRecvKindFinishC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotCost (
  prfCkRecvKindInitC_cost_le prfCkRecvKindInitC_queries_prim_eq prfCkRecvKindInitC_size_le
  prfCkRecvKindFinishC_cost_le prfCkRecvKindFinishC_queries_eq prfCkRecvKindFinishC_size_le
  prfMkRecvKindInitC_cost_le prfMkRecvKindInitC_queries_prim_eq prfMkRecvKindInitC_size_le
  prfMkRecvKindFinishC_cost_le prfMkRecvKindFinishC_queries_eq prfMkRecvKindFinishC_size_le)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotH (
  m5SlotShadowStHTy m5SlotSendHC m5SlotRecvPrimHC m5SlotRecvChalHC
  m5SlotSendClosedHC m5SlotRecvPrimClosedHC m5SlotRecvChalClosedHC
  ckRecvArm_sendH ckRecvArm_recvH
  prfCkRecvKindInitCH prfCkRecvKindHandleCH prfCkRecvKindFinishCH prfCkRecv1KeyKindProgH
  mkRecvArm_sendH mkRecvArm_recvH
  prfMkRecvKindInitCH prfMkRecvKindHandleCH prfMkRecvKindFinishCH prfMkRecv1KeyKindProgH)

/-! ## Section 1: Small Helpers & Shared Block Bounds -/

@[local simp] private theorem v_cost {Γ₁ Δ : List PT} {t : PT} (x : Var Γ₁ t) [Ext Γ₁ Δ] :
    (v (Δ := Δ) x).cost = 1 := rfl
@[local simp] private theorem v_size {Γ₁ Δ : List PT} {t : PT} (x : Var Γ₁ t) [Ext Γ₁ Δ] :
    (v (Δ := Δ) x).size = 1 := rfl
@[local simp] private theorem v_litSize {Γ₁ Δ : List PT} {t : PT} (x : Var Γ₁ t) [Ext Γ₁ Δ] :
    exprLitSize (v (Δ := Δ) x) = 0 := rfl

@[local simp] private theorem samplePrim_r64_eq {Γ : List PT} (s : PSamp) :
    (samplePrim (Γ := Γ) s).queries (fun _ => 0) (sampR64W rfl) = r64W s := rfl
@[local simp] private theorem queryPrim_r64_eq {Γ : List PT} (g : PTag) (e : Expr pqxdhOps Γ g.dom) :
    (queryPrim g e).queries (fun _ => 0) (sampR64W rfl) = 0 := rfl
@[local simp] private theorem samplePrim_prim_eq {Γ : List PT} (s : PSamp) :
    (samplePrim (Γ := Γ) s).queries primW primWS = 0 := rfl
@[local simp] private theorem queryPrim_prim_eq {Γ : List PT} (g : PTag) (e : Expr pqxdhOps Γ g.dom) :
    (queryPrim g e).queries primW primWS = 1 := rfl
@[local simp] private theorem queryDeriveMk_r64_eq {Γ : List PT} (e : Expr pqxdhOps Γ (.opt (B 32))) :
    (queryDeriveMk e).queries (fun _ => 0) (sampR64W tlPrfMk.hsmp) = 0 := rfl
@[local simp] private theorem queryDeriveMk_prim_eq {Γ : List PT} (e : Expr pqxdhOps Γ (.opt (B 32))) :
    (queryDeriveMk e).queries mkPrimW mkWS = 0 := rfl

@[local simp] private theorem hkdfRoC_r64_eq (K : ℕ) {Γ Δ : List PT}
    (st : Var Γ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authStateTy) [Ext Γ Δ]
    (sec : Expr pqxdhOps Δ (B 192)) :
    (hkdfRoC K st sec).queries (fun _ => 0) (sampR64W rfl) = 0 := by
  simp [hkdfRoC, letV, caseOptV, bindV, queries_letC, Comp.queries, samplePrim_r64_eq, r64W]

@[local simp] private theorem rootRoC_r64_eq (K : ℕ) {Γ Δ : List PT}
    (st : Var Γ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authStateTy) [Ext Γ Δ]
    (rk dh : Expr pqxdhOps Δ (B 32)) :
    (rootRoC K st rk dh).queries (fun _ => 0) (sampR64W rfl) = 0 := by
  simp [rootRoC, letV, caseOptV, bindV, queries_letC, Comp.queries, samplePrim_r64_eq, r64W]

@[local simp] private theorem hkdfRoC_prim_eq (K : ℕ) {Γ Δ : List PT}
    (st : Var Γ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authStateTy) [Ext Γ Δ]
    (sec : Expr pqxdhOps Δ (B 192)) :
    (hkdfRoC K st sec).queries primW primWS = 0 := by
  simp [hkdfRoC, letV, caseOptV, bindV, queries_letC, Comp.queries, samplePrim_prim_eq]

@[local simp] private theorem rootRoC_prim_eq (K : ℕ) {Γ Δ : List PT}
    (st : Var Γ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authStateTy) [Ext Γ Δ]
    (rk dh : Expr pqxdhOps Δ (B 32)) :
    (rootRoC K st rk dh).queries primW primWS = 0 := by
  simp [rootRoC, letV, caseOptV, bindV, queries_letC, Comp.queries, samplePrim_prim_eq]

private theorem tlPrfMk_mkPrimW {Γ : List (Ty pqAtomicSig)}
    (g : _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface.Tag)
    (e : Expr pqAtomicOps Γ (embedTy (_root_.SignalPqxdh.LegacyCosted.pqPrfMkIface.dom g))) :
    (tlPrfMk.mapQuery g e).queries authChalIfacePrimQueryWeight (fun _ => 0) ≤ mkPrimW g := by
  rcases g with g | g <;> exact tlPrfMk_primW _ e

private theorem sampR64W_tlPrfMk (s : PSamp) : sampR64W tlPrfMk.hsmp s = r64W s := by
  cases s <;> rfl

private theorem pqxdhOps_opSize_inl (op : _root_.SignalPqxdh.LegacyCosted.BOp) :
    pqxdhOps.opSize (@Sum.inl _root_.SignalPqxdh.LegacyCosted.BOp _root_.SignalPqxdh.LegacyCosted.UOp op) = 0 := rfl

private theorem bKeyEq_cost_eq {Γ : List PT} (x y : Expr pqxdhOps Γ bKeyTy) :
    (bKeyEq x y).cost = x.cost + y.cost + 147 := by
  simp only [bKeyEq, eLet, eCaseSum, sidEq_cost, cost_bytesBeq, v_cost, Expr.cost, PNat.val_ofNat]
  omega

private theorem iasMsgPlainWire_cost_eq {Γ : List PT}
    (s : Expr pqxdhOps Γ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealAuthSessionTy) :
    (iasMsgPlainWire s).cost = s.cost + 8206 := by
  have hOp : pqxdhOps.cost (Sum.inl (.widen authMaxMsgLen 4096)) = 8192 := by
    change authMaxMsgLen.val + (4096 : ℕ+).val = 8192
    rw [authMaxMsgLen_val, PNat.val_ofNat]
  have hP : (iasMsgPlain s).cost = s.cost + 14 := by simp only [iasMsgPlain, Expr.cost]
  calc (iasMsgPlainWire s).cost
    _ = (iasMsgPlain s).cost + pqxdhOps.cost (Sum.inl (.widen authMaxMsgLen 4096)) := rfl
    _ = (s.cost + 14) + 8192 := congrArg₂ HAdd.hAdd hP hOp
    _ = s.cost + 8206 := by omega

private theorem bKeyEq_size_le {Γ : List PT} (x y : Expr pqxdhOps Γ bKeyTy) :
    (bKeyEq x y).size ≤ x.size + y.size + 180 := by
  simp only [bKeyEq, eLet, eCaseSum, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sidEq,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eLet2,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.nat2Eq,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.nat3Eq,
    bytesBeq, natEq, Expr.size, pqxdhOps_opSize_inl, v]; omega

private theorem bKeyEq_litSize_eq {Γ : List PT} (x y : Expr pqxdhOps Γ bKeyTy) :
    exprLitSize (bKeyEq x y) = exprLitSize x + exprLitSize y := by
  simp only [bKeyEq, eLet, eCaseSum, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sidEq,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eLet2,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.nat2Eq,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.nat3Eq,
    bytesBeq, natEq, exprLitSize, pqOpLitSize, v_litSize]; omega

private theorem hkdfRoC_size_le (K : ℕ) {Γ Δ : List PT}
    (st : Var Γ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authStateTy) [Ext Γ Δ]
    (sec : Expr pqxdhOps Δ (B 192)) :
    (hkdfRoC K st sec).size ≤ sec.size + 120 + bits K := by
  simp only [hkdfRoC, letV, bindV, caseOptV, eFind, bytesBeq,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    samplePrim, asRoCache, Comp.size, Expr.size, pqxdhOps_opSize_inl, v_size]; omega

private theorem hkdfRoC_litSize_eq (K : ℕ) {Γ Δ : List PT}
    (st : Var Γ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authStateTy) [Ext Γ Δ]
    (sec : Expr pqxdhOps Δ (B 192)) :
    compLitSize (hkdfRoC K st sec) = exprLitSize sec := by
  simp only [hkdfRoC, letV, bindV, caseOptV, eFind, bytesBeq,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    samplePrim, asRoCache, compLitSize, exprLitSize, pqOpLitSize, v_litSize]; omega

private theorem rootRoC_size_le (K : ℕ) {Γ Δ : List PT}
    (st : Var Γ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authStateTy) [Ext Γ Δ]
    (rk dh : Expr pqxdhOps Δ (B 32)) :
    (rootRoC K st rk dh).size ≤ rk.size + dh.size + 120 + bits K := by
  simp only [rootRoC, letV, bindV, caseOptV, eFind, bytesBeq,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytes2Eq,
    samplePrim, asRootRoCache, Comp.size, Expr.size, pqxdhOps_opSize_inl, v_size]; omega

private theorem rootRoC_litSize_eq (K : ℕ) {Γ Δ : List PT}
    (st : Var Γ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authStateTy) [Ext Γ Δ]
    (rk dh : Expr pqxdhOps Δ (B 32)) :
    compLitSize (rootRoC K st rk dh) = exprLitSize rk + exprLitSize dh := by
  simp only [rootRoC, letV, bindV, caseOptV, eFind, bytesBeq,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytes2Eq,
    samplePrim, asRootRoCache, compLitSize, exprLitSize, pqOpLitSize, v_litSize]; omega

private theorem evalIdealRootCacheKC_size_le (K : ℕ) {Γ : List PT}
    (irc : Expr pqxdhOps Γ _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.idealRootCacheTy)
    (sid : Expr pqxdhOps Γ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sessionIdTy)
    (dh : Expr pqxdhOps Γ (B 32)) :
    (evalIdealRootCacheKC K irc sid dh).size ≤ irc.size + sid.size + dh.size + 200 + bits K := by
  simp only [evalIdealRootCacheKC, letV, bindV, caseOptV, eFind, bytesBeq, natEq,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sidEq,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eLet2,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.nat2Eq,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.nat3Eq,
    eLet, eCaseSum, samplePrim, Comp.size, Expr.size, pqxdhOps_opSize_inl, v_size]; omega

private theorem evalIdealRootCacheKC_litSize_eq (K : ℕ) {Γ : List PT}
    (irc : Expr pqxdhOps Γ _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.idealRootCacheTy)
    (sid : Expr pqxdhOps Γ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sessionIdTy)
    (dh : Expr pqxdhOps Γ (B 32)) :
    compLitSize (evalIdealRootCacheKC K irc sid dh) = exprLitSize irc + exprLitSize sid + exprLitSize dh := by
  simp only [evalIdealRootCacheKC, letV, bindV, caseOptV, eFind, bytesBeq, natEq,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sidEq,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eLet2,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.nat2Eq,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.nat3Eq,
    eLet, eCaseSum, samplePrim, compLitSize, exprLitSize, pqOpLitSize, v_litSize]; omega

private theorem iasMsgPlainWire_size_eq {Γ : List PT}
    (s : Expr pqxdhOps Γ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealAuthSessionTy) :
    (iasMsgPlainWire s).size = s.size + 15 := by
  change ((((((((((((((s.size + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 + 0 = s.size + 15
  omega

private theorem iasMsgPlainWire_litSize_eq {Γ : List PT}
    (s : Expr pqxdhOps Γ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealAuthSessionTy) :
    exprLitSize (iasMsgPlainWire s) = exprLitSize s := by
  change exprLitSize s + 0 = exprLitSize s; exact Nat.add_zero _

private theorem isTargetB2RootKeyE_litSize_eq {Γ : List PT}
    (tk : Expr pqxdhOps Γ (.opt bKeyTy)) (rk : Expr pqxdhOps Γ (B 32)) :
    exprLitSize (isTargetB2RootKeyE tk rk) = exprLitSize tk + exprLitSize rk := by
  simp only [isTargetB2RootKeyE, eLet, eCaseOpt, eCaseSum, bytesBeq, exprLitSize, pqOpLitSize, v_litSize]; omega

private theorem isTargetB2RootKeyAtomE_cost_le {Γ : List (Ty pqAtomicSig)}
    (tkE : Expr pqAtomicOps Γ (embedTy (.opt bKeyTy)))
    (rkE : Expr pqAtomicOps Γ (PB 32)) :
    (isTargetB2RootKeyAtomE tkE rkE).cost ≤ tkE.cost + rkE.cost + 140 := by
  have hInner :
      (mapExpr (isTargetB2RootKeyE (Γ := [.opt bKeyTy, B 32]) (.var .zero) (.var (.succ .zero)))).cost + 2 ≤ 140 := by
    decide
  simp only [isTargetB2RootKeyAtomE, liftExpr2, Expr.cost, exprRename_cost]
  omega

private theorem isTargetB2RootKeyAtomE_size_le {Γ : List (Ty pqAtomicSig)}
    (tkE : Expr pqAtomicOps Γ (embedTy (.opt bKeyTy)))
    (rkE : Expr pqAtomicOps Γ (PB 32)) :
    (isTargetB2RootKeyAtomE tkE rkE).size ≤ tkE.size + rkE.size + 60 := by
  have hInner :
      (isTargetB2RootKeyE (Γ := [.opt bKeyTy, B 32]) (.var .zero) (.var (.succ .zero))).size +
        exprLitSize (isTargetB2RootKeyE (Γ := [.opt bKeyTy, B 32]) (.var .zero) (.var (.succ .zero))) + 2 ≤ 60 := by
    decide
  simp only [isTargetB2RootKeyAtomE, liftExpr2, Expr.size, exprRename_size, mapExpr_size]
  omega

private theorem stepCostBudget_ge_lead (S : Setup) (b : QueryBudget) :
    498016 * b.q_total ^ 2 + 996032 * b.q_total + 498016 +
        32768 * (b.q_total * min b.q_total S.N_dh) + 32768 * min b.q_total S.N_dh +
        1024 * Nat.log 2 S.N_sess_tot + 2048 * (min b.q_total S.N_dh) ^ 2 ≤
      stepCostBudget S b := by
  refine le_trans ?_ (_root_.SignalPqxdh.Security.le_stepCostBudget_of_lead_le
    _root_.SignalPqxdh.Security.stepCostLead_floor_le S b)
  have hEq : 498016 * (b.q_total + 1) * (b.q_total + 1) +
        2 ^ 15 * (b.q_total + 1) * (min b.q_total S.N_dh + min b.q_total S.N_sess_tot) +
        2 ^ 10 * (b.q_total + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) +
        2 ^ 11 * min b.q_total S.N_dh ^ 2 +
        2 ^ 8 * min b.q_total S.N_dh * min b.q_total S.N_sess_tot =
      (498016 * b.q_total ^ 2 + 996032 * b.q_total + 498016 +
        32768 * (b.q_total * min b.q_total S.N_dh) + 32768 * min b.q_total S.N_dh +
        1024 * Nat.log 2 S.N_sess_tot + 2048 * (min b.q_total S.N_dh) ^ 2) +
      (32768 * (b.q_total * min b.q_total S.N_sess_tot) + 32768 * min b.q_total S.N_sess_tot +
        1024 * (b.q_total * Nat.log 2 S.N_dh) + 1024 * Nat.log 2 S.N_dh +
        1024 * (b.q_total * Nat.log 2 S.N_sess_tot) +
        256 * (min b.q_total S.N_dh * min b.q_total S.N_sess_tot)) := by ring
  rw [hEq]; exact Nat.le_add_right _ _

private theorem ofBudget_slot_size_bits (S : Setup) (b : QueryBudget) :
    let F := AuthKindFuels.ofBudget S b
    let B := bits (stepCostBudget S b)
    bits F.K_on ≤ B ∧ bits F.K_ro ≤ B ∧
      bits (min b.q_total S.N_recv_tot) ≤ B ∧
      bits (min F.K_on S.N_dh) ≤ B ∧
      bits (avlHeightCap F.K_cap) ≤ B := by
  dsimp only
  have hq : bits b.q_total ≤ bits (stepCostBudget S b) :=
    bits_le_bits_stepCostBudget S b (by omega)
  have hkon : bits (AuthKindFuels.ofBudget S b).K_on ≤ bits (stepCostBudget S b) :=
    (_root_.ReductionDsl.bits_mono (AuthKindFuels.K_on_le_q_total S b)).trans hq
  have hkro : bits (AuthKindFuels.ofBudget S b).K_ro ≤ bits (stepCostBudget S b) :=
    (_root_.ReductionDsl.bits_mono (AuthKindFuels.K_ro_le_q_total S b)).trans hq
  have hrecv : bits (min b.q_total S.N_recv_tot) ≤ bits (stepCostBudget S b) :=
    (_root_.ReductionDsl.bits_mono (Nat.min_le_left _ _)).trans hq
  have hmdh : bits (min (AuthKindFuels.ofBudget S b).K_on S.N_dh) ≤ bits (stepCostBudget S b) :=
    (_root_.ReductionDsl.bits_mono (Nat.min_le_left _ _)).trans hkon
  have havl : bits (avlHeightCap (AuthKindFuels.ofBudget S b).K_cap) ≤
      bits (stepCostBudget S b) := by
    have hbk := ofBudget_bits_K_cap_le S b
    have hLead := stepCostBudget_ge_lead S b
    have hq2 : b.q_total ≤ b.q_total ^ 2 := by nlinarith
    exact _root_.ReductionDsl.bits_mono (by unfold avlHeightCap; omega)
  exact ⟨hkon, hkro, hrecv, hmdh, havl⟩

private abbrev slotPreTy : PT :=
  .prod m5RecvSchedResTy (.prod m5SlotMetaTy (.opt drKeyTy))

/-! ## Section 2: Hoisted `pqxdhOps` Block Bounds -/

private theorem m5SlotSendHC_cost_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (metaV : Var Γ₂ m5SlotMetaTy)
    (x : Var Γ₃ sendQTy) (sh : Var Γ₄ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (m5SlotSendHC S K_on K_ro opk mst metaV x sh (Δ := Δ)).cost ≤
      138500 + K_on * 3600 + min K_on S.N_dh * 1400 + K_ro * 550 := by
  let Δp : List PT :=
    AuthM5KBase.preparedM5SendTy :: .opt AuthM5KBase.preparedM5SendTy ::
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.preKeyBundleTy :: Δ
  have hPrep := prepareAuthM5SendHC_cost_le false S K_on K_ro opk
    (Δ := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.preKeyBundleTy :: Δ) (.bool false) mst x
  have hFin := finishUnifSendHC_cost_le (Δ := .list (B 32) :: Δp)
    (.zero : Var Δp _) mst (.zero : Var (.list (B 32) :: Δp) _) sh
  have hTk := isTargetB2RootKeyE_cost (Γ := Δp)
    (.fst (.snd (.snd (v metaV))))
    (.fst (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (v (.zero : Var Δp _)))))))))))
  unfold m5SlotSendHC
  cases opk <;>
    (simp only [Bool.false_eq_true, ↓reduceIte, letV, bindV, caseOptV, cost_letC, isSomeE,
      pkbOpkB?, pmsIsIdeal, pmsDrKey, smHalted, smForged, smTargetKey?, smNonB2, smCSlot,
      smMkSeed, smBornKeys, smBornCount, smUpd, aNone, v_cost, Comp.cost, Expr.cost] at hPrep hFin hTk ⊢;
     omega)

private theorem m5SlotSendHC_r64_eq (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (metaV : Var Γ₂ m5SlotMetaTy)
    (x : Var Γ₃ sendQTy) (sh : Var Γ₄ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (m5SlotSendHC S K_on K_ro opk mst metaV x sh (Δ := Δ)).queries (fun _ => 0) (sampR64W rfl) = 0 := by
  cases opk <;>
    simp [m5SlotSendHC, letV, bindV, caseOptV, queries_letC, Comp.queries,
      prepareAuthM5SendHC_r64_eq, finishUnifSendHC_r64_eq]

private theorem m5SlotSendHC_prim_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (metaV : Var Γ₂ m5SlotMetaTy)
    (x : Var Γ₃ sendQTy) (sh : Var Γ₄ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (m5SlotSendHC S K_on K_ro opk mst metaV x sh (Δ := Δ)).queries primW primWS ≤
      min K_on S.N_dh * 9 + 33 := by
  let Δp : List PT :=
    AuthM5KBase.preparedM5SendTy :: .opt AuthM5KBase.preparedM5SendTy ::
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.preKeyBundleTy :: Δ
  have hP := prepareAuthM5SendHC_prim_le false S K_on K_ro opk
    (Δ := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.preKeyBundleTy :: Δ) (.bool false) mst x
  have hF := finishUnifSendHC_prim_le (Δ := .list (B 32) :: Δp)
    (.zero : Var Δp _) mst (.zero : Var (.list (B 32) :: Δp) _) sh
  cases opk <;>
    (simp only [m5SlotSendHC, letV, bindV, caseOptV, queries_letC, Comp.queries] at hP hF ⊢;
     omega)

private theorem m5SlotSendHC_size_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (metaV : Var Γ₂ m5SlotMetaTy)
    (x : Var Γ₃ sendQTy) (sh : Var Γ₄ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (m5SlotSendHC S K_on K_ro opk mst metaV x sh (Δ := Δ)).size ≤
      6200 + 8 * bits K_on + 12 * bits (min K_on S.N_dh) + 2 * bits K_ro ∧
    compLitSize (m5SlotSendHC S K_on K_ro opk mst metaV x sh (Δ := Δ)) ≤ 200 := by
  let Δp : List PT :=
    AuthM5KBase.preparedM5SendTy :: .opt AuthM5KBase.preparedM5SendTy ::
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.preKeyBundleTy :: Δ
  have hP := prepareAuthM5SendHC_size_le false S K_on K_ro opk
    (Δ := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.preKeyBundleTy :: Δ) (.bool false) mst x
  have hF := finishUnifSendHC_size_le (Δ := .list (B 32) :: Δp)
    (.zero : Var Δp _) mst (.zero : Var (.list (B 32) :: Δp) _) sh
  have hTk := isTargetB2RootKeyE_size_le (Γ := Δp)
    (.fst (.snd (.snd (v metaV))))
    (.fst (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (v (.zero : Var Δp _)))))))))))
  unfold m5SlotSendHC
  cases opk <;>
    (simp only [Bool.false_eq_true, ↓reduceIte, letV, bindV, caseOptV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      isSomeE, pkbOpkB?, pmsIsIdeal, pmsDrKey,
      smHalted, smForged, smTargetKey?, smNonB2, smCSlot, smMkSeed, smBornKeys, smBornCount,
      smUpd, aNone, Comp.size, Expr.size, compLitSize, exprLitSize, v_size, v_litSize] at hP hF hTk ⊢;
     omega)

private theorem evalSlotRecvSchedPreKC_bounds (K_on K_ro : ℕ)
    {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (metaV : Var Γ₂ m5SlotMetaTy) (p : Var Γ₃ preparedM5RecvTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (evalSlotRecvSchedPreKC K_on K_ro mst metaV p (Δ := Δ)).cost ≤ 68500 + K_on * 400 + K_ro * 650 ∧
    (evalSlotRecvSchedPreKC K_on K_ro mst metaV p (Δ := Δ)).queries (fun _ => 0) (sampR64W rfl) = 0 ∧
    (evalSlotRecvSchedPreKC K_on K_ro mst metaV p (Δ := Δ)).queries primW primWS ≤ 5 ∧
    (evalSlotRecvSchedPreKC K_on K_ro mst metaV p (Δ := Δ)).size ≤ 3600 + 4 * bits K_on + 6 * bits K_ro ∧
    compLitSize (evalSlotRecvSchedPreKC K_on K_ro mst metaV p (Δ := Δ)) ≤ 150 := by
  have hB1 : bits 1 = 1 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [evalSlotRecvSchedPreKC, optBKeyEqSomeE, isTargetB2RootKeyE, bKeyEq_cost_eq,
      iasMsgPlainWire_cost_eq, evalIdealRootCacheKC,
      letV, bindV, caseOptV, eLet, eCaseOpt, eCaseSum, eFind, eAny, natEq,
      sidEq_cost, cost_letC, cost_samplePrim, cost_queryPrim, cost_bytesBeq, cost_litB,
      sameSaltKeyE_cost, hkdfRoC_cost, rootRoC_cost,
      PSamp.cost, _root_.SignalPqxdh.LegacyCosted.Ty.wd,
      ahsBase, pmrHstDec, pmrMatched?, pmrSecrets, pmrDhR, pmrAd, pmrMsg, pmrIsUncorr, pmrSameEph,
      pkmPqRatchetMsg, pkmAeadCt, iasSid, iasSpqrSalt?, iasDrKey, iasRk1, iasCk1_1, iasAd, iasAeadCt,
      asRoCache, asRootRoCache, m5Irc, m5Mkc,
      smHalted, smForged, smTargetKey?, smNonB2, smCSlot, smMkSeed, smBornKeys, smBornCount, smUpd,
      v_cost, Comp.cost, Expr.cost, PNat.val_ofNat, authMaxWireLen_val, List.length_nil, hB1]
    clear * -
    simp only [Nat.reduceAdd, Nat.reduceMul]
    have hmax1L : ∀ n : ℕ, max 1 (n + 1) = n + 1 := fun n => Nat.max_eq_right (Nat.succ_le_succ (Nat.zero_le n))
    simp only [hmax1L, add_max, max_add, max_le_iff]
    and_intros <;> omega
  · simp [evalSlotRecvSchedPreKC, letV, bindV, caseOptV, queries_letC, Comp.queries,
      hkdfRoC_r64_eq, rootRoC_r64_eq, evalIdealRootCacheKC_r64_eq,
      samplePrim_r64_eq, queryPrim_r64_eq, r64W]
  · simp only [evalSlotRecvSchedPreKC, letV, bindV, caseOptV, queries_letC, Comp.queries,
      hkdfRoC_prim_eq, rootRoC_prim_eq, evalIdealRootCacheKC_prim_eq,
      samplePrim_prim_eq, queryPrim_prim_eq]
    omega
  · simp only [evalSlotRecvSchedPreKC, optBKeyEqSomeE, iasMsgPlainWire_size_eq,
      letV, bindV, caseOptV, eLet, eCaseOpt, eAny, natEq,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      sameSaltKeyE, saltBytesE, takeKB, catB, litB, samplePrim, queryPrim, bytesBeq,
      ahsBase, pmrHstDec, pmrMatched?, pmrSecrets, pmrDhR, pmrAd, pmrMsg, pmrIsUncorr, pmrSameEph,
      pkmPqRatchetMsg, pkmAeadCt, iasSid, iasSpqrSalt?, iasDrKey, iasRk1, iasCk1_1, iasAd, iasAeadCt,
      asRoCache, asRootRoCache, m5Irc, m5Mkc,
      smHalted, smForged, smTargetKey?, smNonB2, smCSlot, smMkSeed, smBornKeys, smBornCount, smUpd,
      Comp.size, Expr.size, pqxdhOps_opSize_inl, v_size, hB1]
    have hTgt : ∀ {Γ : List PT} (tk : Expr pqxdhOps Γ (.opt bKeyTy)) (rk : Expr pqxdhOps Γ (B 32)),
        (isTargetB2RootKeyE tk rk).size ≤ tk.size + rk.size + 30 :=
      fun tk rk => (isTargetB2RootKeyE_size_le tk rk).1
    repeat grw [bKeyEq_size_le]
    repeat grw [hTgt]
    repeat grw [hkdfRoC_size_le]
    repeat grw [rootRoC_size_le]
    repeat grw [evalIdealRootCacheKC_size_le]
    simp only [Expr.size, v]
    clear * -
    omega
  · simp only [evalSlotRecvSchedPreKC, optBKeyEqSomeE, bKeyEq_litSize_eq, isTargetB2RootKeyE_litSize_eq,
      iasMsgPlainWire_litSize_eq, hkdfRoC_litSize_eq, rootRoC_litSize_eq, evalIdealRootCacheKC_litSize_eq,
      letV, bindV, caseOptV, eLet, eCaseOpt, eAny, natEq,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      sameSaltKeyE, saltBytesE, takeKB, catB, litB, samplePrim, queryPrim, bytesBeq,
      ahsBase, pmrHstDec, pmrMatched?, pmrSecrets, pmrDhR, pmrAd, pmrMsg, pmrIsUncorr, pmrSameEph,
      pkmPqRatchetMsg, pkmAeadCt, iasSid, iasSpqrSalt?, iasDrKey, iasRk1, iasCk1_1, iasAd, iasAeadCt,
      asRoCache, asRootRoCache, m5Irc, m5Mkc,
      smHalted, smForged, smTargetKey?, smNonB2, smCSlot, smMkSeed, smBornKeys, smBornCount, smUpd,
      compLitSize, exprLitSize, pqOpLitSize, v, List.length_nil, List.length_replicate]
    clear * -; omega

private theorem evalSlotTargetForgedPrimKC_bounds {Γ : List PT}
    (mkSeed : Expr pqxdhOps Γ (B 32)) (drKey : Expr pqxdhOps Γ drKeyTy)
    (p : Expr pqxdhOps Γ preparedM5RecvTy) :
    (evalSlotTargetForgedPrimKC mkSeed drKey p).cost ≤ mkSeed.cost + drKey.cost + p.cost + 50000 ∧
    (evalSlotTargetForgedPrimKC mkSeed drKey p).queries (fun _ => 0) (sampR64W rfl) = 0 ∧
    (evalSlotTargetForgedPrimKC mkSeed drKey p).queries primW primWS ≤ 3 ∧
    (evalSlotTargetForgedPrimKC mkSeed drKey p).size ≤ mkSeed.size + drKey.size + p.size + 100 ∧
    compLitSize (evalSlotTargetForgedPrimKC mkSeed drKey p) =
      exprLitSize mkSeed + exprLitSize drKey + exprLitSize p := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [evalSlotTargetForgedPrimKC, letV, bindV, caseOptV, isSomeE,
      pmrAd, pmrMsg, pkmPqRatchetMsg, pkmAeadCt, cost_letC, cost_queryPrim,
      _root_.SignalPqxdh.LegacyCosted.Ty.wd, v_cost, Comp.cost, Expr.cost, PNat.val_ofNat,
      authMaxWireLen_val]; omega
  · simp [evalSlotTargetForgedPrimKC, letV, bindV, caseOptV, queries_letC, Comp.queries,
      queryPrim_r64_eq]
  · simp [evalSlotTargetForgedPrimKC, letV, bindV, caseOptV, queries_letC, Comp.queries,
      queryPrim_prim_eq]
  · simp [evalSlotTargetForgedPrimKC, letV, bindV, caseOptV, isSomeE, queryPrim,
      pmrAd, pmrMsg, pkmPqRatchetMsg, pkmAeadCt,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.size, Expr.size, v_size]; omega
  · simp [evalSlotTargetForgedPrimKC, letV, bindV, caseOptV, isSomeE, queryPrim,
      pmrAd, pmrMsg, pkmPqRatchetMsg, pkmAeadCt,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, compLitSize, exprLitSize, v_litSize]; omega

private theorem evalSlotTargetForgedChalKC_bounds {Γ : List PT}
    (drKey : Expr pqxdhOps Γ drKeyTy) (p : Expr pqxdhOps Γ preparedM5RecvTy) :
    (evalSlotTargetForgedChalKC drKey p).cost ≤ drKey.cost + p.cost + 50000 ∧
    (evalSlotTargetForgedChalKC drKey p).queries (fun _ => 0) (sampR64W tlPrfMk.hsmp) = 0 ∧
    (evalSlotTargetForgedChalKC drKey p).queries mkPrimW mkWS ≤ 2 ∧
    (evalSlotTargetForgedChalKC drKey p).size ≤ drKey.size + p.size + 100 ∧
    compLitSize (evalSlotTargetForgedChalKC drKey p) = exprLitSize drKey + exprLitSize p := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [evalSlotTargetForgedChalKC, letV, bindV, caseOptV, isSomeE,
      pmrAd, pmrMsg, pkmPqRatchetMsg, pkmAeadCt, cost_letC, cost_liftPrimComp, cost_queryPrim,
      cost_queryDeriveMk, _root_.SignalPqxdh.LegacyCosted.Ty.wd, v_cost, Comp.cost, Expr.cost,
      PNat.val_ofNat, authMaxWireLen_val]; omega
  · simp [evalSlotTargetForgedChalKC, letV, bindV, caseOptV, queries_letC, Comp.queries,
      liftPrimComp, queryDeriveMk_r64_eq, queryPrim]
  · simp only [evalSlotTargetForgedChalKC, letV, bindV, caseOptV, queries_letC, Comp.queries,
      liftPrimComp, queryDeriveMk_prim_eq, queryPrim]
    change 1 + (0 ⊔ (0 + (1 + 0))) ≤ 2; omega
  · simp [evalSlotTargetForgedChalKC, letV, bindV, caseOptV, isSomeE, queryPrim, queryDeriveMk,
      liftPrimComp, pmrAd, pmrMsg, pkmPqRatchetMsg, pkmAeadCt,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.size, Expr.size, v]
  · simp [evalSlotTargetForgedChalKC, letV, bindV, caseOptV, isSomeE, queryPrim, queryDeriveMk,
      liftPrimComp, pmrAd, pmrMsg, pkmPqRatchetMsg, pkmAeadCt,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, compLitSize, exprLitSize, v]

private theorem m5SlotRecvPrimHC_bounds (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (metaV : Var Γ₂ m5SlotMetaTy)
    (x : Var Γ₃ recvQTy) (sh : Var Γ₄ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (m5SlotRecvPrimHC S K_on K_ro opk mst metaV x sh (Δ := Δ)).cost ≤
      165000 + K_on * 750 + min K_on S.N_dh * 28200 + K_ro * 650 ∧
    (m5SlotRecvPrimHC S K_on K_ro opk mst metaV x sh (Δ := Δ)).queries (fun _ => 0) (sampR64W rfl) = 0 ∧
    (m5SlotRecvPrimHC S K_on K_ro opk mst metaV x sh (Δ := Δ)).queries primW primWS ≤
      min K_on S.N_dh * 23 + 20 ∧
    (m5SlotRecvPrimHC S K_on K_ro opk mst metaV x sh (Δ := Δ)).size ≤
      8500 + 14 * bits K_on + 10 * bits (min K_on S.N_dh) + 6 * bits K_ro ∧
    compLitSize (m5SlotRecvPrimHC S K_on K_ro opk mst metaV x sh (Δ := Δ)) ≤ 350 := by
  let Δp : List PT := preparedM5RecvTy :: .opt preparedM5RecvTy :: Δ
  let Δd : List PT := .opt drKeyTy :: m5SlotMetaTy :: m5RecvSchedResTy :: slotPreTy :: .opt slotPreTy :: Δp
  let Δt : List PT := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvFinishTagTy :: .bool :: Δd
  have h1C := prepareAuthM5RecvHC_cost_le false S K_on opk mst x sh (Δ := Δ)
  have h1R := prepareAuthM5RecvHC_r64_eq false S K_on opk mst x sh (Δ := Δ)
  have h1P := prepareAuthM5RecvHC_prim_le false S K_on opk mst x sh (Δ := Δ)
  have h1S := prepareAuthM5RecvHC_size_le false S K_on opk mst x sh (Δ := Δ)
  rcases evalSlotRecvSchedPreKC_bounds K_on K_ro mst metaV (.zero : Var Δp _) (Δ := Δp)
    with ⟨h2C, h2R, h2P, h2S, h2L⟩
  rcases evalSlotTargetForgedPrimKC_bounds (Γ := drKeyTy :: Δd)
    (smMkSeed (v (.zero : Var (m5SlotMetaTy :: m5RecvSchedResTy :: slotPreTy :: .opt slotPreTy :: Δp) _)))
    (v (.zero : Var (drKeyTy :: Δd) _)) (v (.zero : Var Δp _)) with ⟨h3C, h3R, h3P, h3S, h3L⟩
  have h4C := finishAuthM5RecvKC_cost_le false S K_on (Δ := Δt)
    (.zero : Var Δt _) (v (.zero : Var (m5RecvSchedResTy :: slotPreTy :: .opt slotPreTy :: Δp) _))
  have h4R := finishAuthM5RecvKC_r64_eq false S K_on (Δ := Δt)
    (.zero : Var Δt _) (v (.zero : Var (m5RecvSchedResTy :: slotPreTy :: .opt slotPreTy :: Δp) _))
  have h4P := finishAuthM5RecvKC_prim_le false S K_on (Δ := Δt)
    (.zero : Var Δt _) (v (.zero : Var (m5RecvSchedResTy :: slotPreTy :: .opt slotPreTy :: Δp) _))
  have h4S := finishAuthM5RecvKC_size_le false S K_on (Δ := Δt)
    (.zero : Var Δt _) (v (.zero : Var (m5RecvSchedResTy :: slotPreTy :: .opt slotPreTy :: Δp) _))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold m5SlotRecvPrimHC
    simp only [letV, bindV, caseOptV, cost_letC, cost_boolOr,
      smHalted, smForged, smTargetKey?, smNonB2, smCSlot, smMkSeed, smBornKeys, smBornCount, smUpd,
      pmrTag, aNone, v_cost, Comp.cost, Expr.cost] at h1C h2C h3C h4C ⊢
    generalize (AuthM5KBaseH.prepareAuthM5RecvHC false S K_on opk mst x sh (Δ := Δ)).cost = c1 at h1C ⊢
    generalize (evalSlotRecvSchedPreKC K_on K_ro mst metaV (.zero : Var Δp _) (Δ := Δp)).cost = c2 at h2C ⊢
    generalize (evalSlotTargetForgedPrimKC (Γ := drKeyTy :: Δd)
      (smMkSeed (v (.zero : Var (m5SlotMetaTy :: m5RecvSchedResTy :: slotPreTy :: .opt slotPreTy :: Δp) _)))
      (v (.zero : Var (drKeyTy :: Δd) _)) (v (.zero : Var Δp _))).cost = c3 at h3C ⊢
    generalize (finishAuthM5RecvKC false S K_on (Δ := Δt)
      (.zero : Var Δt _) (v (.zero : Var (m5RecvSchedResTy :: slotPreTy :: .opt slotPreTy :: Δp) _))).cost = c4 at h4C ⊢
    generalize min K_on S.N_dh = mDh at h1C h4C ⊢
    clear * - h1C h2C h3C h4C
    simp only [Nat.reduceAdd, add_max, max_add, max_le_iff]
    and_intros <;> omega
  · simp [m5SlotRecvPrimHC, letV, bindV, caseOptV, queries_letC, Comp.queries, h1R, h2R, h3R, h4R]
  · unfold m5SlotRecvPrimHC
    simp only [letV, bindV, caseOptV, queries_letC, Comp.queries] at h1P h2P h3P h4P ⊢; omega
  · unfold m5SlotRecvPrimHC
    simp only [letV, bindV, caseOptV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      smHalted, smForged, smTargetKey?, smNonB2, smCSlot, smMkSeed, smBornKeys, smBornCount, smUpd,
      pmrTag, aNone, boolOr, Comp.size, Expr.size, v_size] at h1S h2S h3S h4S ⊢; omega
  · unfold m5SlotRecvPrimHC
    simp only [letV, bindV, caseOptV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      smHalted, smForged, smTargetKey?, smNonB2, smCSlot, smMkSeed, smBornKeys, smBornCount, smUpd,
      pmrTag, aNone, boolOr, compLitSize, exprLitSize, v_litSize] at h1S h2L h3L h4S ⊢; omega

private theorem m5SlotRecvChalHC_bounds (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (metaV : Var Γ₂ m5SlotMetaTy)
    (x : Var Γ₃ recvQTy) (sh : Var Γ₄ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (m5SlotRecvChalHC S K_on K_ro opk mst metaV x sh (Δ := Δ)).cost ≤
      165000 + K_on * 750 + min K_on S.N_dh * 28200 + K_ro * 650 ∧
    (m5SlotRecvChalHC S K_on K_ro opk mst metaV x sh (Δ := Δ)).queries
      (fun _ => 0) (sampR64W tlPrfMk.hsmp) = 0 ∧
    (m5SlotRecvChalHC S K_on K_ro opk mst metaV x sh (Δ := Δ)).queries mkPrimW mkWS ≤
      min K_on S.N_dh * 23 + 20 ∧
    (m5SlotRecvChalHC S K_on K_ro opk mst metaV x sh (Δ := Δ)).size ≤
      8500 + 14 * bits K_on + 10 * bits (min K_on S.N_dh) + 6 * bits K_ro ∧
    compLitSize (m5SlotRecvChalHC S K_on K_ro opk mst metaV x sh (Δ := Δ)) ≤ 350 := by
  let Δp : List PT := preparedM5RecvTy :: .opt preparedM5RecvTy :: Δ
  let Δd : List PT := .opt drKeyTy :: m5SlotMetaTy :: m5RecvSchedResTy :: slotPreTy :: .opt slotPreTy :: Δp
  let Δt : List PT := _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.recvFinishTagTy :: .bool :: Δd
  have h1C := prepareAuthM5RecvHC_cost_le false S K_on opk mst x sh (Δ := Δ)
  have h1R := prepareAuthM5RecvHC_r64_eq false S K_on opk mst x sh (Δ := Δ)
  have h1P := prepareAuthM5RecvHC_prim_le false S K_on opk mst x sh (Δ := Δ)
  have h1S := prepareAuthM5RecvHC_size_le false S K_on opk mst x sh (Δ := Δ)
  rcases evalSlotRecvSchedPreKC_bounds K_on K_ro mst metaV (.zero : Var Δp _) (Δ := Δp)
    with ⟨h2C, h2R, h2P, h2S, h2L⟩
  rcases evalSlotTargetForgedChalKC_bounds (Γ := drKeyTy :: Δd)
    (v (.zero : Var (drKeyTy :: Δd) _)) (v (.zero : Var Δp _)) with ⟨h3C, h3R, h3P, h3S, h3L⟩
  have h4C := finishAuthM5RecvKC_cost_le false S K_on (Δ := Δt)
    (.zero : Var Δt _) (v (.zero : Var (m5RecvSchedResTy :: slotPreTy :: .opt slotPreTy :: Δp) _))
  have h4R := finishAuthM5RecvKC_r64_eq false S K_on (Δ := Δt)
    (.zero : Var Δt _) (v (.zero : Var (m5RecvSchedResTy :: slotPreTy :: .opt slotPreTy :: Δp) _))
  have h4P := finishAuthM5RecvKC_prim_le false S K_on (Δ := Δt)
    (.zero : Var Δt _) (v (.zero : Var (m5RecvSchedResTy :: slotPreTy :: .opt slotPreTy :: Δp) _))
  have h4S := finishAuthM5RecvKC_size_le false S K_on (Δ := Δt)
    (.zero : Var Δt _) (v (.zero : Var (m5RecvSchedResTy :: slotPreTy :: .opt slotPreTy :: Δp) _))
  have hSmp : (sampR64W tlPrfMk.hsmp : pqPrimIface.smp.Samp → ℕ) = sampR64W rfl :=
    funext sampR64W_tlPrfMk
  have hPrimW : (fun g => mkPrimW (.inl g)) = primW := funext fun _ => rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold m5SlotRecvChalHC
    simp only [letV, bindV, caseOptV, cost_letC, cost_liftPrimComp, cost_boolOr,
      smHalted, smForged, smTargetKey?, smNonB2, smCSlot, smMkSeed, smBornKeys, smBornCount, smUpd,
      pmrTag, aNone, v_cost, Comp.cost, Expr.cost] at h1C h2C h3C h4C ⊢
    generalize (AuthM5KBaseH.prepareAuthM5RecvHC false S K_on opk mst x sh (Δ := Δ)).cost = c1 at h1C ⊢
    generalize (evalSlotRecvSchedPreKC K_on K_ro mst metaV (.zero : Var Δp _) (Δ := Δp)).cost = c2 at h2C ⊢
    generalize (evalSlotTargetForgedChalKC (Γ := drKeyTy :: Δd)
      (v (.zero : Var (drKeyTy :: Δd) _)) (v (.zero : Var Δp _))).cost = c3 at h3C ⊢
    generalize (finishAuthM5RecvKC false S K_on (Δ := Δt)
      (.zero : Var Δt _) (v (.zero : Var (m5RecvSchedResTy :: slotPreTy :: .opt slotPreTy :: Δp) _))).cost = c4 at h4C ⊢
    generalize min K_on S.N_dh = mDh at h1C h4C ⊢
    clear * - h1C h2C h3C h4C
    simp only [Nat.reduceAdd, add_max, max_add, max_le_iff]
    and_intros <;> omega
  · unfold m5SlotRecvChalHC
    have hLQ : ∀ {Γ' : List PT} {r' : PT} (c : Comp pqxdhOps pqPrimIface Γ' r'),
        (liftPrimComp (C := msgKeyPrfOracle) c).queries (fun _ => 0) (sampR64W tlPrfMk.hsmp) =
          c.queries (fun _ => 0) (sampR64W rfl) := fun c =>
      (liftPrimComp_queries (C := msgKeyPrfOracle) (fun _ => 0) (sampR64W tlPrfMk.hsmp) c).trans
        (congrArg (fun ws => c.queries (fun _ => 0) ws) hSmp)
    simp only [letV, bindV, caseOptV, queries_letC, Comp.queries,
      hLQ, h1R, h2R, h3R, h4R, Nat.zero_add, Nat.max_self]
  · unfold m5SlotRecvChalHC
    have hLP : ∀ {Γ' : List PT} {r' : PT} (c : Comp pqxdhOps pqPrimIface Γ' r'),
        (liftPrimComp (C := msgKeyPrfOracle) c).queries mkPrimW mkWS = c.queries primW primWS := fun c =>
      liftPrimComp_queries (C := msgKeyPrfOracle) mkPrimW mkWS c
    simp only [letV, bindV, caseOptV, queries_letC, Comp.queries,
      hLP] at h1P h2P h3P h4P ⊢; omega
  · unfold m5SlotRecvChalHC
    simp only [letV, bindV, caseOptV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      liftPrimComp_size, smHalted, smForged, smTargetKey?, smNonB2, smCSlot, smMkSeed, smBornKeys,
      smBornCount, smUpd, pmrTag, aNone, boolOr, Comp.size, Expr.size, v_size] at h1S h2S h3S h4S ⊢
    omega
  · unfold m5SlotRecvChalHC
    simp only [letV, bindV, caseOptV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      liftPrimComp_litSize, smHalted, smForged, smTargetKey?, smNonB2, smCSlot, smMkSeed, smBornKeys,
      smBornCount, smUpd, pmrTag, aNone, boolOr, compLitSize, exprLitSize, v_litSize] at h1S h2L h3L h4S ⊢
    omega

/-! ## Section 3: Shared Atomic Helper Bounds (Exported for `SplitCost1Cert`) -/

theorem slotRoArmC_cost_le {ι : Type} {T : OracleSpec ι} (A : AtomicIface T) (cap : ℕ)
    {Γ : List (Ty pqAtomicSig)} :
    (slotRoArmC A cap (Γ := Γ)).cost ≤ 4420 * bits cap + 1570 := by
  unfold slotRoArmC
  have h := roM5ShadowArmC_cost_le A false cap (Γ := PB 192 :: m5SlotShadowStTy :: Γ) (.fst .v1) .v0
  dsimp only [Expr.v0, Expr.v1, Expr.v2] at h ⊢
  simp only [Comp.cost, Expr.cost] at h ⊢; omega

theorem slotRoRootArmC_cost_le {ι : Type} {T : OracleSpec ι} (A : AtomicIface T) (cap : ℕ)
    {Γ : List (Ty pqAtomicSig)} :
    (slotRoRootArmC A cap (Γ := Γ)).cost ≤ 4420 * bits cap + 1570 := by
  unfold slotRoRootArmC
  have hT := isTargetB2RootKeyAtomE_cost_le
    (Γ := .prod (PB 32) (PB 32) :: m5SlotShadowStTy :: Γ) (slotTargetKeyAtomE .v1) (.fst .v0)
  have hR := roRootM5ShadowArmC_cost_le A false cap
    (Γ := .prod (PB 32) (PB 32) :: m5SlotShadowStTy :: Γ) (.fst .v1) .v0
  have hBits := _root_.ReductionDsl.one_le_bits cap
  dsimp only [slotTargetKeyAtomE, slotSetHaltedAtomE, slotConsNonB2AtomE, aNoneAtomicE,
    Expr.v0, Expr.v1, Expr.v2] at hT hR ⊢
  simp only [Comp.cost, Expr.cost] at hT hR ⊢; omega

private theorem slotSyncMetaC_cost_le {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (resE : Expr pqAtomicOps Γ (embedTy m5SlotResLegTy))
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy) :
    (slotSyncMetaC (I := I) cap resE roBothE).cost ≤
      8500 * bits cap + 2070 + resE.cost + roBothE.cost := by
  unfold slotSyncMetaC
  have h := syncM5ShadowRespC_cost_le (I := I) cap
    (Γ := .prod (embedTy m5SlotResLegTy) roBothAvlTy :: Γ) (.fst (.fst .v0)) (.snd .v0)
  dsimp only [Expr.v0, Expr.v1] at h ⊢
  simp only [Comp.cost, Expr.cost] at h ⊢; omega

private theorem slotSyncMetaC_queries_zero {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (w : I.Tag → ℕ) (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (resE : Expr pqAtomicOps Γ (embedTy m5SlotResLegTy))
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy) :
    (slotSyncMetaC (I := I) cap resE roBothE).queries w (fun _ => 0) = 0 := by
  simp [slotSyncMetaC, Comp.queries, syncM5ShadowRespC_queries_zero]

private theorem slotSyncMetaC_size_le {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (resE : Expr pqAtomicOps Γ (embedTy m5SlotResLegTy))
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy) :
    (slotSyncMetaC (I := I) cap resE roBothE).size ≤
      3900 + 4 * bits (avlHeightCap cap) + resE.size + roBothE.size := by
  unfold slotSyncMetaC
  have h := syncM5ShadowRespC_size_le (I := I) cap
    (Γ := .prod (embedTy m5SlotResLegTy) roBothAvlTy :: Γ) (.fst (.fst .v0)) (.snd .v0)
  dsimp only [Expr.v0, Expr.v1] at h ⊢
  simp only [Comp.size, Expr.size] at h ⊢; omega

private theorem slotRoArmC_queries_zero {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    (w : A.toIface.Tag → ℕ) (cap : ℕ) {Γ : List (Ty pqAtomicSig)} :
    (slotRoArmC A cap (Γ := Γ)).queries w (fun _ => 0) = 0 := by
  simp [slotRoArmC, Comp.queries, roM5ShadowArmC_queries_zero]

private theorem slotRoArmC_size_le {ι : Type} {T : OracleSpec ι} (A : AtomicIface T) (cap : ℕ)
    {Γ : List (Ty pqAtomicSig)} :
    (slotRoArmC A cap (Γ := Γ)).size ≤ 2400 + 2 * bits (avlHeightCap cap) := by
  unfold slotRoArmC
  have h := roM5ShadowArmC_size_le A false cap (Γ := PB 192 :: m5SlotShadowStTy :: Γ) (.fst .v1) .v0
  dsimp only [Expr.v0, Expr.v1, Expr.v2] at h ⊢
  simp only [Comp.size, Expr.size] at h ⊢; omega

private theorem slotRoRootArmC_queries_zero {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    (w : A.toIface.Tag → ℕ) (cap : ℕ) {Γ : List (Ty pqAtomicSig)} :
    (slotRoRootArmC A cap (Γ := Γ)).queries w (fun _ => 0) = 0 := by
  simp [slotRoRootArmC, Comp.queries, roRootM5ShadowArmC_queries_zero]

private theorem slotRoRootArmC_size_le {ι : Type} {T : OracleSpec ι} (A : AtomicIface T) (cap : ℕ)
    {Γ : List (Ty pqAtomicSig)} :
    (slotRoRootArmC A cap (Γ := Γ)).size ≤ 2600 + 2 * bits (avlHeightCap cap) := by
  unfold slotRoRootArmC
  have hT := isTargetB2RootKeyAtomE_size_le
    (Γ := .prod (PB 32) (PB 32) :: m5SlotShadowStTy :: Γ) (slotTargetKeyAtomE .v1) (.fst .v0)
  have hR := roRootM5ShadowArmC_size_le A false cap
    (Γ := .prod (PB 32) (PB 32) :: m5SlotShadowStTy :: Γ) (.fst .v1) .v0
  dsimp only [slotTargetKeyAtomE, slotSetHaltedAtomE, slotConsNonB2AtomE, aNoneAtomicE,
    Expr.v0, Expr.v1, Expr.v2] at hT hR ⊢
  simp only [Comp.size, Expr.size] at hT hR ⊢; omega

private theorem slotBaseArmPrimC_bounds {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5)
    {Γ : List (Ty pqAtomicSig)} {B R Q S0 L0 : ℕ}
    (hc : (step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (.zero : Var [authM5StateTy, .prod authM5StateTy arg] _)
      (.zero : Var [arg, authM5StateTy, .prod authM5StateTy arg] _)).cost ≤ B)
    (hr : (step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (.zero : Var [authM5StateTy, .prod authM5StateTy arg] _)
      (.zero : Var [arg, authM5StateTy, .prod authM5StateTy arg] _)).queries
      (fun _ => 0) (sampR64W rfl) ≤ R)
    (hq : (step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (.zero : Var [authM5StateTy, .prod authM5StateTy arg] _)
      (.zero : Var [arg, authM5StateTy, .prod authM5StateTy arg] _)).queries primW primWS ≤ Q)
    (hs : (step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (.zero : Var [authM5StateTy, .prod authM5StateTy arg] _)
      (.zero : Var [arg, authM5StateTy, .prod authM5StateTy arg] _)).size ≤ S0 ∧
      compLitSize (step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (.zero : Var [authM5StateTy, .prod authM5StateTy arg] _)
      (.zero : Var [arg, authM5StateTy, .prod authM5StateTy arg] _)) ≤ L0) :
    (slotBaseArmPrimC step (Γ := Γ)).cost ≤ (3 * B + 78 * R + 80) / 2 ∧
    (slotBaseArmPrimC step (Γ := Γ)).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q ∧
    (slotBaseArmPrimC step (Γ := Γ)).size ≤ 10 * S0 + L0 + 160 := by
  let body := letV (I := pqPrimIface) (Γ := [.prod authM5StateTy arg])
    (.fst (.var .zero)) fun mst => letV (.snd (.var (.succ .zero))) fun x => step mst x
  refine ⟨?_, ?_, ?_⟩
  · unfold slotBaseArmPrimC
    have hm := liftM5Comp1_cost_two_mul_le tlAuthPrim body
      (Γ := embedTy arg :: m5SlotShadowStTy :: Γ) (.pair (.fst (.fst .v1)) .v0)
    simp only [body, letV, cost_letC, queries_letC, Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2]
      at hm ⊢; omega
  · unfold slotBaseArmPrimC
    have hm := liftM5Comp1_queries_le tlAuthPrim primW primWS authPrimIfacePrimQueryWeight
      tlAuthPrim_primW body (Γ := embedTy arg :: m5SlotShadowStTy :: Γ) (.pair (.fst (.fst .v1)) .v0)
    simp only [body, letV, queries_letC, Comp.queries, Nat.add_zero] at hm ⊢
    exact le_trans hm hq
  · unfold slotBaseArmPrimC
    have hm := liftM5Comp1_size_le tlAuthPrim tlAuthPrim_sizeLe body
      (Γ := embedTy arg :: m5SlotShadowStTy :: Γ) (.pair (.fst (.fst .v1)) .v0)
    simp only [body, letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      Comp.size, Expr.size, compLitSize, exprLitSize, Expr.v0, Expr.v1, Expr.v2] at hm ⊢; omega

private theorem slotBaseArmChalC_bounds {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5)
    {Γ : List (Ty pqAtomicSig)} {B R Q S0 L0 : ℕ}
    (hc : (step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (.zero : Var [authM5StateTy, .prod authM5StateTy arg] _)
      (.zero : Var [arg, authM5StateTy, .prod authM5StateTy arg] _)).cost ≤ B)
    (hr : (step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (.zero : Var [authM5StateTy, .prod authM5StateTy arg] _)
      (.zero : Var [arg, authM5StateTy, .prod authM5StateTy arg] _)).queries
      (fun _ => 0) (sampR64W rfl) ≤ R)
    (hq : (step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (.zero : Var [authM5StateTy, .prod authM5StateTy arg] _)
      (.zero : Var [arg, authM5StateTy, .prod authM5StateTy arg] _)).queries primW primWS ≤ Q)
    (hs : (step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (.zero : Var [authM5StateTy, .prod authM5StateTy arg] _)
      (.zero : Var [arg, authM5StateTy, .prod authM5StateTy arg] _)).size ≤ S0 ∧
      compLitSize (step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
      (.zero : Var [authM5StateTy, .prod authM5StateTy arg] _)
      (.zero : Var [arg, authM5StateTy, .prod authM5StateTy arg] _)) ≤ L0) :
    (slotBaseArmChalC step (Γ := Γ)).cost ≤ (3 * B + 78 * R + 80) / 2 ∧
    (slotBaseArmChalC step (Γ := Γ)).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q ∧
    (slotBaseArmChalC step (Γ := Γ)).size ≤ 10 * S0 + L0 + 180 := by
  let body := letV (I := pqPrimIface) (Γ := [.prod authM5StateTy arg])
    (.fst (.var .zero)) fun mst => letV (.snd (.var (.succ .zero))) fun x => step mst x
  have hSmp : (sampR64W tlPrfMk.hsmp : pqPrimIface.smp.Samp → ℕ) = sampR64W rfl :=
    funext sampR64W_tlPrfMk
  refine ⟨?_, ?_, ?_⟩
  · have hm := liftM5PrimChal1_cost_two_mul_le tlPrfMk body
      (Γ := embedTy arg :: m5SlotShadowStTy :: Γ) (.pair (.fst (.fst .v1)) .v0)
    have hc' : body.cost ≤ B + 8 := by simp only [body, letV, cost_letC, Expr.cost]; omega
    have hr' : body.queries (fun _ => 0) (sampR64W rfl) ≤ R := by
      simp only [body, letV, queries_letC]; exact hr
    rw [hSmp] at hm
    have hEq : (slotBaseArmChalC step (Γ := Γ)).cost =
        (liftM5PrimChal1 tlPrfMk body (Γ := embedTy arg :: m5SlotShadowStTy :: Γ)
          (.pair (.fst (.fst .v1)) .v0)).cost +
          (Expr.pair (.fst .v0) (.pair (.pair (.snd .v0) (.snd (.fst .v2))) (.snd .v2)) :
            Expr pqAtomicOps (embedTy RSM5 :: embedTy arg :: m5SlotShadowStTy :: Γ) _).cost + 2 := rfl
    rw [hEq]
    simp only [Expr.cost, Expr.v0, Expr.v1, Expr.v2] at hm ⊢; omega
  · have hm := liftM5PrimChal1_queries_le tlPrfMk mkPrimW mkWS authChalIfacePrimQueryWeight
      tlPrfMk_mkPrimW body (Γ := embedTy arg :: m5SlotShadowStTy :: Γ) (.pair (.fst (.fst .v1)) .v0)
    have hEq : (slotBaseArmChalC step (Γ := Γ)).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight =
        (liftM5PrimChal1 tlPrfMk body (Γ := embedTy arg :: m5SlotShadowStTy :: Γ)
          (.pair (.fst (.fst .v1)) .v0)).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight := by
      change _ + 0 = _; exact Nat.add_zero _
    rw [hEq]
    exact hm.trans (by change body.queries primW primWS ≤ Q; simp only [body, letV, queries_letC]; exact hq)
  · have hm := liftM5PrimChal1_size_le tlPrfMk tlPrfMk_sizeLe body
      (Γ := embedTy arg :: m5SlotShadowStTy :: Γ) (.pair (.fst (.fst .v1)) .v0)
    have hEq : (slotBaseArmChalC step (Γ := Γ)).size =
        (liftM5PrimChal1 tlPrfMk body (Γ := embedTy arg :: m5SlotShadowStTy :: Γ)
          (.pair (.fst (.fst .v1)) .v0)).size +
          (Expr.pair (.fst .v0) (.pair (.pair (.snd .v0) (.snd (.fst .v2))) (.snd .v2)) :
            Expr pqAtomicOps (embedTy RSM5 :: embedTy arg :: m5SlotShadowStTy :: Γ) _).size + 2 := rfl
    rw [hEq]
    have hs' : body.size ≤ S0 + 14 ∧ compLitSize body ≤ L0 := by
      simp only [body, letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
        Comp.size, Expr.size, compLitSize, exprLitSize]; omega
    simp only [Expr.size, Expr.v0, Expr.v1, Expr.v2] at hm ⊢; omega

private theorem shadowBindC_cost_le_of {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {s0 a r r' sh : Ty pqAtomicSig}
    (pre : Comp pqAtomicOps I (a :: s0 :: sh :: Γ) (.prod r sh))
    (post : Comp pqAtomicOps I (r :: a :: s0 :: Γ) (.prod r' s0))
    {B₁ B₂ : ℕ} (h1 : pre.cost ≤ B₁) (h2 : post.cost ≤ B₂) :
    (AuthShadowWrapH.shadowBindC pre post).cost ≤ B₁ + B₂ + 24 := by
  rw [shadowBindC_cost]; omega

private theorem shadowBindC_queries_le_of {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {s0 a r r' sh : Ty pqAtomicSig}
    (pre : Comp pqAtomicOps I (a :: s0 :: sh :: Γ) (.prod r sh))
    (post : Comp pqAtomicOps I (r :: a :: s0 :: Γ) (.prod r' s0))
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) {Q : ℕ}
    (h1 : pre.queries w ws ≤ Q) (h2 : post.queries w ws = 0) :
    (AuthShadowWrapH.shadowBindC pre post).queries w ws ≤ Q := by
  rw [shadowBindC_queries, h2, Nat.add_zero]; exact h1

private theorem shadowBindC_size_le_of {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {s0 a r r' sh : Ty pqAtomicSig}
    (pre : Comp pqAtomicOps I (a :: s0 :: sh :: Γ) (.prod r sh))
    (post : Comp pqAtomicOps I (r :: a :: s0 :: Γ) (.prod r' s0))
    {S₁ S₂ : ℕ} (h1 : pre.size ≤ S₁) (h2 : post.size ≤ S₂) :
    (AuthShadowWrapH.shadowBindC pre post).size ≤ S₁ + S₂ + 24 := by
  rw [shadowBindC_size]; omega

private theorem shadowArmC_cost_le_of {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {s0 a r sh : Ty pqAtomicSig}
    (arm : Comp pqAtomicOps I (a :: s0 :: Γ) (.prod r s0))
    {B : ℕ} (h : arm.cost ≤ B) :
    (AuthShadowWrapH.shadowArmC (sh := sh) arm).cost ≤ B + 20 := by
  rw [shadowArmC_cost]; omega

private theorem shadowArmC_queries_le_of {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {s0 a r sh : Ty pqAtomicSig}
    (arm : Comp pqAtomicOps I (a :: s0 :: Γ) (.prod r s0))
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) {Q : ℕ} (h : arm.queries w ws ≤ Q) :
    (AuthShadowWrapH.shadowArmC (sh := sh) arm).queries w ws ≤ Q := by
  rw [shadowArmC_queries]; exact h

private theorem shadowArmC_size_le_of {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {s0 a r sh : Ty pqAtomicSig}
    (arm : Comp pqAtomicOps I (a :: s0 :: Γ) (.prod r s0))
    {S : ℕ} (h : arm.size ≤ S) :
    (AuthShadowWrapH.shadowArmC (sh := sh) arm).size ≤ S + 20 := by
  rw [shadowArmC_size]; omega

/-! ## Section 4: `prfCkRecv1KeyKindProgH` Bounds -/

theorem prfCkRecvKindInitCH_cost_le (S : Setup) (b : QueryBudget) :
    (prfCkRecvKindInitCH S b).cost ≤ 1050 + 2 * Nat.log 2 S.N_sess_tot := by
  have h := prfCkRecvKindInitC_cost_le S b
  simp only [prfCkRecvKindInitCH, shadowInitC_cost, Expr.cost]; omega

theorem prfCkRecvKindInitCH_queries_prim_eq (S : Setup) (b : QueryBudget) :
    (prfCkRecvKindInitCH S b).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight = 0 := by
  rw [prfCkRecvKindInitCH, shadowInitC_queries, prfCkRecvKindInitC_queries_prim_eq]

theorem prfCkRecvKindInitCH_size_le (S : Setup) (b : QueryBudget) :
    (prfCkRecvKindInitCH S b).size ≤ 2050 + 20 * bits (min b.q_total S.N_recv_tot) := by
  have h := prfCkRecvKindInitC_size_le S b
  simp only [prfCkRecvKindInitCH, shadowInitC_size, Expr.size]; omega

theorem prfCkRecvKindFinishCH_cost_le : prfCkRecvKindFinishCH.cost ≤ 20 := by
  have h := prfCkRecvKindFinishC_cost_le
  simp only [prfCkRecvKindFinishCH, shadowFstC_cost]; omega

theorem prfCkRecvKindFinishCH_queries_eq :
    prfCkRecvKindFinishCH.queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight = 0 := by
  rw [prfCkRecvKindFinishCH, shadowFstC_queries, prfCkRecvKindFinishC_queries_eq]

theorem prfCkRecvKindFinishCH_size_le : prfCkRecvKindFinishCH.size ≤ 20 := by
  have h := prfCkRecvKindFinishC_size_le
  simp only [prfCkRecvKindFinishCH, shadowFstC_size]; omega

private theorem ckRecvArm_sendH_bounds (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (ckRecvArm_sendH S F opk).cost ≤
      210000 + 5400 * F.K_on + 2100 * min F.K_on S.N_dh + 825 * F.K_ro + (8500 * bits F.K_cap + 2100) ∧
    (ckRecvArm_sendH S F opk).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
      min F.K_on S.N_dh * 9 + 33 ∧
    (ckRecvArm_sendH S F opk).size ≤
      66500 + 80 * bits F.K_on + 120 * bits (min F.K_on S.N_dh) + 20 * bits F.K_ro +
        4 * bits (avlHeightCap F.K_cap) := by
  let inpT : PT := .prod (.prod (.prod authM5StateTy m5SlotMetaTy) sendQTy) idealShadowTy
  let Δ0 : List PT := [idealShadowTy, sendQTy, m5SlotMetaTy, authM5StateTy, inpT]
  have hC := m5SlotSendHC_cost_le S F.K_on F.K_ro opk
    (Δ := Δ0) (.zero : Var [authM5StateTy, inpT] _) (.zero : Var [m5SlotMetaTy, authM5StateTy, inpT] _)
    (.zero : Var [sendQTy, m5SlotMetaTy, authM5StateTy, inpT] _) (.zero : Var Δ0 _)
  have hR := m5SlotSendHC_r64_eq S F.K_on F.K_ro opk
    (Δ := Δ0) (.zero : Var [authM5StateTy, inpT] _) (.zero : Var [m5SlotMetaTy, authM5StateTy, inpT] _)
    (.zero : Var [sendQTy, m5SlotMetaTy, authM5StateTy, inpT] _) (.zero : Var Δ0 _)
  have hP := m5SlotSendHC_prim_le S F.K_on F.K_ro opk
    (Δ := Δ0) (.zero : Var [authM5StateTy, inpT] _) (.zero : Var [m5SlotMetaTy, authM5StateTy, inpT] _)
    (.zero : Var [sendQTy, m5SlotMetaTy, authM5StateTy, inpT] _) (.zero : Var Δ0 _)
  have hS := m5SlotSendHC_size_le S F.K_on F.K_ro opk
    (Δ := Δ0) (.zero : Var [authM5StateTy, inpT] _) (.zero : Var [m5SlotMetaTy, authM5StateTy, inpT] _)
    (.zero : Var [sendQTy, m5SlotMetaTy, authM5StateTy, inpT] _) (.zero : Var Δ0 _)
  have hlC : 2 * (liftM5Comp1 tlAuthPrim (m5SlotSendClosedHC S F.K_on F.K_ro opk)
      (Γ := [authSendQAtomicTy, m5SlotShadowStTy, shA, (authCodec S).Q])
      (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2) :
      Comp pqAtomicOps pqAuthPrimIface _ _).cost ≤ _ :=
    liftM5Comp1_cost_two_mul_le tlAuthPrim (m5SlotSendClosedHC S F.K_on F.K_ro opk)
      (Γ := [authSendQAtomicTy, m5SlotShadowStTy, shA, (authCodec S).Q])
      (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2)
  have hlQ : (liftM5Comp1 tlAuthPrim (m5SlotSendClosedHC S F.K_on F.K_ro opk)
      (Γ := [authSendQAtomicTy, m5SlotShadowStTy, shA, (authCodec S).Q])
      (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2) :
      Comp pqAtomicOps pqAuthPrimIface _ _).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ _ :=
    liftM5Comp1_queries_le tlAuthPrim primW primWS authPrimIfacePrimQueryWeight
      tlAuthPrim_primW (m5SlotSendClosedHC S F.K_on F.K_ro opk)
      (Γ := [authSendQAtomicTy, m5SlotShadowStTy, shA, (authCodec S).Q])
      (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2)
  have hlS : (liftM5Comp1 tlAuthPrim (m5SlotSendClosedHC S F.K_on F.K_ro opk)
      (Γ := [authSendQAtomicTy, m5SlotShadowStTy, shA, (authCodec S).Q])
      (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2) :
      Comp pqAtomicOps pqAuthPrimIface _ _).size ≤ _ :=
    liftM5Comp1_size_le tlAuthPrim tlAuthPrim_sizeLe (m5SlotSendClosedHC S F.K_on F.K_ro opk)
      (Γ := [authSendQAtomicTy, m5SlotShadowStTy, shA, (authCodec S).Q])
      (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2)
  have hSyC := slotSyncMetaC_cost_le (I := pqAuthPrimIface) F.K_cap
    (Γ := [embedTy m5SlotResLegTy, authSendQAtomicTy, m5SlotShadowStTy, (authCodec S).Q])
    .v0 (.snd (.fst .v2))
  have hSyQ := slotSyncMetaC_queries_zero (I := pqAuthPrimIface) authPrimIfacePrimQueryWeight F.K_cap
    (Γ := [embedTy m5SlotResLegTy, authSendQAtomicTy, m5SlotShadowStTy, (authCodec S).Q])
    .v0 (.snd (.fst .v2))
  have hSyS := slotSyncMetaC_size_le (I := pqAuthPrimIface) F.K_cap
    (Γ := [embedTy m5SlotResLegTy, authSendQAtomicTy, m5SlotShadowStTy, (authCodec S).Q])
    .v0 (.snd (.fst .v2))
  refine ⟨?_, ?_, ?_⟩
  · refine le_trans (shadowBindC_cost_le_of _ _
      (B₁ := 207900 + 5400 * F.K_on + 2100 * min F.K_on S.N_dh + 825 * F.K_ro)
      (B₂ := 8500 * bits F.K_cap + 2080) ?_ ?_) (by omega)
    · simp only [m5SlotSendClosedHC, letV, cost_letC, queries_letC, Expr.cost,
        Expr.v0, Expr.v1, Expr.v2] at hlC hC hR ⊢; omega
    · exact le_trans hSyC (by simp only [Expr.cost, Expr.v0, Expr.v2]; omega)
  · exact shadowBindC_queries_le_of _ _ _ _ (by
      simp only [m5SlotSendClosedHC, letV, queries_letC] at hlQ
      exact hlQ.trans hP) hSyQ
  · refine le_trans (shadowBindC_size_le_of _ _
      (S₁ := 62500 + 80 * bits F.K_on + 120 * bits (min F.K_on S.N_dh) + 20 * bits F.K_ro)
      (S₂ := 3950 + 4 * bits (avlHeightCap F.K_cap)) ?_ ?_) (by omega)
    · simp only [m5SlotSendClosedHC, letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
        Comp.size, Expr.size, compLitSize, exprLitSize, Expr.v0, Expr.v1, Expr.v2] at hlS hS ⊢; omega
    · exact le_trans hSyS (by simp only [Expr.size, Expr.v0, Expr.v2]; omega)

private theorem ckRecvArm_recvH_bounds (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (ckRecvArm_recvH S F opk).cost ≤
      248500 + 1125 * F.K_on + 42300 * min F.K_on S.N_dh + 975 * F.K_ro + (8500 * bits F.K_cap + 2100) ∧
    (ckRecvArm_recvH S F opk).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
      min F.K_on S.N_dh * 23 + 20 ∧
    (ckRecvArm_recvH S F opk).size ≤
      90000 + 140 * bits F.K_on + 100 * bits (min F.K_on S.N_dh) + 60 * bits F.K_ro +
        4 * bits (avlHeightCap F.K_cap) := by
  let inpT : PT := .prod (.prod (.prod authM5StateTy m5SlotMetaTy) recvQTy) idealShadowTy
  let Δ0 : List PT := [idealShadowTy, recvQTy, m5SlotMetaTy, authM5StateTy, inpT]
  rcases m5SlotRecvPrimHC_bounds S F.K_on F.K_ro opk
    (Δ := Δ0) (.zero : Var [authM5StateTy, inpT] _) (.zero : Var [m5SlotMetaTy, authM5StateTy, inpT] _)
    (.zero : Var [recvQTy, m5SlotMetaTy, authM5StateTy, inpT] _) (.zero : Var Δ0 _)
    with ⟨hC, hR, hP, hS, hL⟩
  have hlC : 2 * (liftM5Comp1 tlAuthPrim (m5SlotRecvPrimClosedHC S F.K_on F.K_ro opk)
      (Γ := [authRecvQAtomicTy, m5SlotShadowStTy, shA, (authCodec S).Q])
      (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2) :
      Comp pqAtomicOps pqAuthPrimIface _ _).cost ≤ _ :=
    liftM5Comp1_cost_two_mul_le tlAuthPrim (m5SlotRecvPrimClosedHC S F.K_on F.K_ro opk)
      (Γ := [authRecvQAtomicTy, m5SlotShadowStTy, shA, (authCodec S).Q])
      (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2)
  have hlQ : (liftM5Comp1 tlAuthPrim (m5SlotRecvPrimClosedHC S F.K_on F.K_ro opk)
      (Γ := [authRecvQAtomicTy, m5SlotShadowStTy, shA, (authCodec S).Q])
      (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2) :
      Comp pqAtomicOps pqAuthPrimIface _ _).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ _ :=
    liftM5Comp1_queries_le tlAuthPrim primW primWS authPrimIfacePrimQueryWeight
      tlAuthPrim_primW (m5SlotRecvPrimClosedHC S F.K_on F.K_ro opk)
      (Γ := [authRecvQAtomicTy, m5SlotShadowStTy, shA, (authCodec S).Q])
      (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2)
  have hlS : (liftM5Comp1 tlAuthPrim (m5SlotRecvPrimClosedHC S F.K_on F.K_ro opk)
      (Γ := [authRecvQAtomicTy, m5SlotShadowStTy, shA, (authCodec S).Q])
      (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2) :
      Comp pqAtomicOps pqAuthPrimIface _ _).size ≤ _ :=
    liftM5Comp1_size_le tlAuthPrim tlAuthPrim_sizeLe (m5SlotRecvPrimClosedHC S F.K_on F.K_ro opk)
      (Γ := [authRecvQAtomicTy, m5SlotShadowStTy, shA, (authCodec S).Q])
      (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2)
  have hSyC := slotSyncMetaC_cost_le (I := pqAuthPrimIface) F.K_cap
    (Γ := [embedTy m5SlotResLegTy, authRecvQAtomicTy, m5SlotShadowStTy, (authCodec S).Q])
    .v0 (.snd (.fst .v2))
  have hSyQ := slotSyncMetaC_queries_zero (I := pqAuthPrimIface) authPrimIfacePrimQueryWeight F.K_cap
    (Γ := [embedTy m5SlotResLegTy, authRecvQAtomicTy, m5SlotShadowStTy, (authCodec S).Q])
    .v0 (.snd (.fst .v2))
  have hSyS := slotSyncMetaC_size_le (I := pqAuthPrimIface) F.K_cap
    (Γ := [embedTy m5SlotResLegTy, authRecvQAtomicTy, m5SlotShadowStTy, (authCodec S).Q])
    .v0 (.snd (.fst .v2))
  refine ⟨?_, ?_, ?_⟩
  · refine le_trans (shadowBindC_cost_le_of _ _
      (B₁ := 248000 + 1125 * F.K_on + 42300 * min F.K_on S.N_dh + 975 * F.K_ro)
      (B₂ := 8500 * bits F.K_cap + 2080) ?_ ?_) (by omega)
    · simp only [m5SlotRecvPrimClosedHC, letV, cost_letC, queries_letC, Expr.cost,
        Expr.v0, Expr.v1, Expr.v2] at hlC hC hR ⊢; omega
    · exact le_trans hSyC (by simp only [Expr.cost, Expr.v0, Expr.v2]; omega)
  · exact shadowBindC_queries_le_of _ _ _ _ (by
      simp only [m5SlotRecvPrimClosedHC, letV, queries_letC] at hlQ
      exact hlQ.trans hP) hSyQ
  · refine le_trans (shadowBindC_size_le_of _ _
      (S₁ := 86000 + 140 * bits F.K_on + 100 * bits (min F.K_on S.N_dh) + 60 * bits F.K_ro)
      (S₂ := 3950 + 4 * bits (avlHeightCap F.K_cap)) ?_ ?_) (by omega)
    · simp only [m5SlotRecvPrimClosedHC, letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
        Comp.size, Expr.size, compLitSize, exprLitSize, Expr.v0, Expr.v1, Expr.v2] at hlS hS hL ⊢; omega
    · exact le_trans hSyS (by simp only [Expr.size, Expr.v0, Expr.v2]; omega)

private theorem dispatchAuthQ_size_le_of_arms {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {out : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (qE : Expr pqAtomicOps Γ AuthCoreK.authQueryAtomicTy)
    (a1 a2 : Comp pqAtomicOps I (.nat :: Γ) out)
    (a3 : Comp pqAtomicOps I (.prod .nat .nat :: Γ) out)
    (a4 : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: Γ) out)
    (a5 a6 : Comp pqAtomicOps I (AuthCoreK.authSendQAtomicTy :: Γ) out)
    (a7 a8 : Comp pqAtomicOps I (AuthCoreK.authRecvQAtomicTy :: Γ) out)
    (a9 : Comp pqAtomicOps I (PB 192 :: Γ) out)
    (a10 : Comp pqAtomicOps I (.prod (PB 32) (PB 32) :: Γ) out)
    (a11 : Comp pqAtomicOps I (.unit :: Γ) out)
    (a12 : Comp pqAtomicOps I (PB 32 :: Γ) out)
    {b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 : ℕ}
    (h1 : a1.size ≤ b1) (h2 : a2.size ≤ b2) (h3 : a3.size ≤ b3) (h4 : a4.size ≤ b4)
    (h5 : a5.size ≤ b5) (h6 : a6.size ≤ b6) (h7 : a7.size ≤ b7) (h8 : a8.size ≤ b8)
    (h9 : a9.size ≤ b9) (h10 : a10.size ≤ b10) (h11 : a11.size ≤ b11) (h12 : a12.size ≤ b12) :
    (AuthCoreK.dispatchAuthQ qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12).size ≤
      qE.size + b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8 + b9 + b10 + b11 + b12 + 21 := by
  have hd := dispatchAuthQ_size_le qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  omega

theorem prfCkRecvKindHandleCH_bounds (S : Setup) (F : AuthKindFuels) :
    (prfCkRecvKindHandleCH S F).cost ≤
      249000 + 5400 * F.K_on + 42300 * min F.K_on S.N_dh + 975 * F.K_ro + (8500 * bits F.K_cap + 2100) ∧
    (prfCkRecvKindHandleCH S F).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
      min F.K_on S.N_dh * 23 + 33 ∧
    (prfCkRecvKindHandleCH S F).size ≤
      352000 + 500 * bits F.K_on + 460 * bits (min F.K_on S.N_dh) + 160 * bits F.K_ro +
        20 * bits (avlHeightCap F.K_cap) := by
  let f1 : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ .nat → Comp pqxdhOps pqPrimIface Δ RSM5 :=
    fun mst u => m5InitPrin1KeyB false F.K_on mst u
  let f2 : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ .nat → Comp pqxdhOps pqPrimIface Δ RSM5 :=
    fun mst u => m5CorruptB false F.K_on mst u
  let f3 : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ (.prod .nat .nat) → Comp pqxdhOps pqPrimIface Δ RSM5 :=
    fun mst x => m5GenSpkB false F.K_on mst x
  let f4 : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ (.prod .nat (.prod .nat .nat)) → Comp pqxdhOps pqPrimIface Δ RSM5 :=
    fun mst x => m5GenOpkB false F.K_on mst x
  let f12 : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ (B 32) → Comp pqxdhOps pqPrimIface Δ RSM5 :=
    fun mst sk => m5RegisterB false mst sk
  let a1 := slotBaseArmPrimC (Γ := [(authCodec S).Q]) f1
  let a2 := slotBaseArmPrimC (Γ := [(authCodec S).Q]) f2
  let a3 := slotBaseArmPrimC (Γ := [(authCodec S).Q]) f3
  let a4 := slotBaseArmPrimC (Γ := [(authCodec S).Q]) f4
  let a12 := slotBaseArmPrimC (Γ := [(authCodec S).Q]) f12
  let aRo := slotRoArmC aiAuthPrim F.K_cap (Γ := [(authCodec S).Q])
  let aRt := slotRoRootArmC aiAuthPrim F.K_cap (Γ := [(authCodec S).Q])
  let aRev : Comp pqAtomicOps pqAuthPrimIface [.unit, m5SlotShadowStTy, (authCodec S).Q] (.prod AuthCoreK.authRespAtomicTy m5SlotShadowStTy) :=
    .ret (.pair aNoneAtomicE .v1)
  rcases slotBaseArmPrimC_bounds f1
    (m5InitPrin1KeyB_cost_le false F.K_on _ _) (by rw [m5InitPrin1KeyB_r64_eq])
    (m5InitPrin1KeyB_prim_le false F.K_on _ _) (m5InitPrin1KeyB_size_le false F.K_on _ _)
    (Γ := [(authCodec S).Q]) with ⟨h1C, h1Q, h1S⟩
  rcases slotBaseArmPrimC_bounds f2
    (m5CorruptB_cost_le false F.K_on _ _) (by rw [m5CorruptB_r64_eq])
    (by rw [m5CorruptB_prim_eq]) (m5CorruptB_size_le false F.K_on _ _)
    (Γ := [(authCodec S).Q]) with ⟨h2C, h2Q, h2S⟩
  rcases slotBaseArmPrimC_bounds f3
    (m5GenSpkB_cost_le false F.K_on _ _) (m5GenSpkB_r64_le false F.K_on _ _)
    (m5GenSpkB_prim_le false F.K_on _ _) (m5GenSpkB_size_le false F.K_on _ _)
    (Γ := [(authCodec S).Q]) with ⟨h3C, h3Q, h3S⟩
  rcases slotBaseArmPrimC_bounds f4
    (m5GenOpkB_cost_le false F.K_on _ _) (by rw [m5GenOpkB_r64_eq])
    (m5GenOpkB_prim_le false F.K_on _ _) (m5GenOpkB_size_le false F.K_on _ _)
    (Γ := [(authCodec S).Q]) with ⟨h4C, h4Q, h4S⟩
  rcases slotBaseArmPrimC_bounds f12
    (m5RegisterB_cost_le false _ _) (by rw [m5RegisterB_r64_eq])
    (m5RegisterB_prim_le false _ _) (m5RegisterB_size_le false _ _)
    (Γ := [(authCodec S).Q]) with ⟨h12C, h12Q, h12S⟩
  rcases ckRecvArm_sendH_bounds S F true with ⟨hSTC, hSTQ, hSTS⟩
  rcases ckRecvArm_sendH_bounds S F false with ⟨hSFC, hSFQ, hSFS⟩
  rcases ckRecvArm_recvH_bounds S F true with ⟨hRTC, hRTQ, hRTS⟩
  rcases ckRecvArm_recvH_bounds S F false with ⟨hRFC, hRFQ, hRFS⟩
  have hRoC := slotRoArmC_cost_le aiAuthPrim F.K_cap (Γ := [(authCodec S).Q])
  have hRtC := slotRoRootArmC_cost_le aiAuthPrim F.K_cap (Γ := [(authCodec S).Q])
  have hRoQ := slotRoArmC_queries_zero aiAuthPrim authPrimIfacePrimQueryWeight F.K_cap (Γ := [(authCodec S).Q])
  have hRtQ := slotRoRootArmC_queries_zero aiAuthPrim authPrimIfacePrimQueryWeight F.K_cap (Γ := [(authCodec S).Q])
  have hRoS := slotRoArmC_size_le aiAuthPrim F.K_cap (Γ := [(authCodec S).Q])
  have hRtS := slotRoRootArmC_size_le aiAuthPrim F.K_cap (Γ := [(authCodec S).Q])
  have hRevC : aRev.cost ≤ 20 := by simp [aRev, aNoneAtomicE, Comp.cost, Expr.cost, Expr.v1]
  have hRevS : aRev.size ≤ 20 := by simp [aRev, aNoneAtomicE, Comp.size, Expr.size, Expr.v1]
  have hCondC : (slotHaltedAtomE (Γ := [m5SlotShadowStHTy, (authCodec S).Q]) (.fst .v0)).cost = 4 := rfl
  have hCondS : (slotHaltedAtomE (Γ := [m5SlotShadowStHTy, (authCodec S).Q]) (.fst .v0)).size = 4 := rfl
  have hHaltC : (Comp.ret (I := pqAuthPrimIface)
      (.pair aNoneAtomicE (.v0 : Expr pqAtomicOps [m5SlotShadowStHTy, (authCodec S).Q] _))).cost ≤ 20 := by
    simp [aNoneAtomicE, Comp.cost, Expr.cost, Expr.v0]
  have hHaltS : (Comp.ret (I := pqAuthPrimIface)
      (.pair aNoneAtomicE (.v0 : Expr pqAtomicOps [m5SlotShadowStHTy, (authCodec S).Q] _))).size ≤ 20 := by
    simp [aNoneAtomicE, Comp.size, Expr.size, Expr.v0]
  have hDef : prfCkRecvKindHandleCH S F =
      Comp.ite (slotHaltedAtomE (.fst .v0)) (.ret (.pair aNoneAtomicE .v0))
        (AuthCoreK.dispatchAuthQ (Expr.v1 : Expr pqAtomicOps [m5SlotShadowStHTy, (authCodec S).Q] _)
          (AuthShadowWrapH.shadowArmC (sh := shA) a1) (AuthShadowWrapH.shadowArmC (sh := shA) a2)
          (AuthShadowWrapH.shadowArmC (sh := shA) a3) (AuthShadowWrapH.shadowArmC (sh := shA) a4)
          (ckRecvArm_sendH S F true) (ckRecvArm_sendH S F false)
          (ckRecvArm_recvH S F true) (ckRecvArm_recvH S F false)
          (AuthShadowWrapH.shadowArmC (sh := shA) aRo) (AuthShadowWrapH.shadowArmC (sh := shA) aRt)
          (AuthShadowWrapH.shadowArmC (sh := shA) aRev) (AuthShadowWrapH.shadowArmC (sh := shA) a12)) := rfl
  rw [hDef]
  have hite_cost : ∀ {c : Comp pqAtomicOps pqAuthPrimIface [m5SlotShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R m5SlotShadowStHTy)} {B : ℕ},
      c.cost ≤ B →
      (Comp.ite (slotHaltedAtomE (.fst .v0)) (.ret (.pair aNoneAtomicE .v0)) c).cost ≤ max 20 B + 5 := by
    intro c B hc
    change (slotHaltedAtomE (.fst .v0)).cost + max (Comp.ret (.pair aNoneAtomicE .v0)).cost c.cost + 1 ≤ max 20 B + 5
    have h1 := Nat.add_le_add_right (Nat.add_le_add hCondC.le (max_le_max hHaltC hc)) 1
    exact h1.trans (by omega)
  have hite_size : ∀ {c : Comp pqAtomicOps pqAuthPrimIface [m5SlotShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R m5SlotShadowStHTy)} {B : ℕ},
      c.size ≤ B →
      (Comp.ite (slotHaltedAtomE (.fst .v0)) (.ret (.pair aNoneAtomicE .v0)) c).size ≤ B + 25 := by
    intro c B hc
    change (slotHaltedAtomE (.fst .v0)).size + (Comp.ret (.pair aNoneAtomicE .v0)).size + c.size + 1 ≤ B + 25
    have h1 := Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hCondS.le hHaltS) hc) 1
    exact h1.trans (by omega)
  have hite_queries : ∀ {c : Comp pqAtomicOps pqAuthPrimIface [m5SlotShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R m5SlotShadowStHTy)} {Q : ℕ},
      c.queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q →
      (Comp.ite (slotHaltedAtomE (.fst .v0)) (.ret (.pair aNoneAtomicE .v0)) c).queries
        authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q := by
    intro c Q hq; dsimp only [Comp.queries]; rw [Nat.zero_max]; exact hq
  refine ⟨?_, ?_, ?_⟩
  · let B0 := 248600 + 5400 * F.K_on + 42300 * min F.K_on S.N_dh + 975 * F.K_ro + (8500 * bits F.K_cap + 2100)
    have hD := dispatchAuthQ_cost_le (B := B0)
      (qE := (Expr.v1 : Expr pqAtomicOps [m5SlotShadowStHTy, (authCodec S).Q] _))
      (AuthShadowWrapH.shadowArmC (sh := shA) a1) (AuthShadowWrapH.shadowArmC (sh := shA) a2)
      (AuthShadowWrapH.shadowArmC (sh := shA) a3) (AuthShadowWrapH.shadowArmC (sh := shA) a4)
      (ckRecvArm_sendH S F true) (ckRecvArm_sendH S F false)
      (ckRecvArm_recvH S F true) (ckRecvArm_recvH S F false)
      (AuthShadowWrapH.shadowArmC (sh := shA) aRo) (AuthShadowWrapH.shadowArmC (sh := shA) aRt)
      (AuthShadowWrapH.shadowArmC (sh := shA) aRev) (AuthShadowWrapH.shadowArmC (sh := shA) a12)
      (le_trans (shadowArmC_cost_le_of a1 h1C) (by clear * -; omega))
      (le_trans (shadowArmC_cost_le_of a2 h2C) (by clear * -; omega))
      (le_trans (shadowArmC_cost_le_of a3 h3C) (by clear * -; omega))
      (le_trans (shadowArmC_cost_le_of a4 h4C) (by clear * -; omega))
      (le_trans hSTC (by clear * -; omega)) (le_trans hSFC (by clear * -; omega))
      (le_trans hRTC (by clear * -; omega)) (le_trans hRFC (by clear * -; omega))
      (le_trans (shadowArmC_cost_le_of aRo hRoC) (by clear * -; omega))
      (le_trans (shadowArmC_cost_le_of aRt hRtC) (by clear * -; omega))
      (le_trans (shadowArmC_cost_le_of aRev hRevC) (by clear * -; omega))
      (le_trans (shadowArmC_cost_le_of a12 h12C) (by clear * -; omega))
    exact (hite_cost hD).trans (by dsimp only [B0, Expr.cost, Expr.v1]; clear * -; omega)
  · have hD := dispatchAuthQ_queries_le
        (qE := (Expr.v1 : Expr pqAtomicOps [m5SlotShadowStHTy, (authCodec S).Q] _))
        (AuthShadowWrapH.shadowArmC (sh := shA) a1) (AuthShadowWrapH.shadowArmC (sh := shA) a2)
        (AuthShadowWrapH.shadowArmC (sh := shA) a3) (AuthShadowWrapH.shadowArmC (sh := shA) a4)
        (ckRecvArm_sendH S F true) (ckRecvArm_sendH S F false)
        (ckRecvArm_recvH S F true) (ckRecvArm_recvH S F false)
        (AuthShadowWrapH.shadowArmC (sh := shA) aRo) (AuthShadowWrapH.shadowArmC (sh := shA) aRt)
        (AuthShadowWrapH.shadowArmC (sh := shA) aRev) (AuthShadowWrapH.shadowArmC (sh := shA) a12)
        authPrimIfacePrimQueryWeight samplerZeroQueryWeight (Q := min F.K_on S.N_dh * 23 + 33)
        (le_trans (shadowArmC_queries_le_of a1 _ _ h1Q) (by clear * -; omega))
        (le_trans (shadowArmC_queries_le_of a2 _ _ h2Q) (by clear * -; omega))
        (le_trans (shadowArmC_queries_le_of a3 _ _ h3Q) (by clear * -; omega))
        (le_trans (shadowArmC_queries_le_of a4 _ _ h4Q) (by clear * -; omega))
        (le_trans hSTQ (by clear * -; omega)) (le_trans hSFQ (by clear * -; omega))
        (le_trans hRTQ (by clear * -; omega)) (le_trans hRFQ (by clear * -; omega))
        (le_trans (shadowArmC_queries_le_of aRo _ _ (le_of_eq hRoQ)) (by clear * -; omega))
        (le_trans (shadowArmC_queries_le_of aRt _ _ (le_of_eq hRtQ)) (by clear * -; omega))
        (shadowArmC_queries_le_of aRev _ _ (by simp [aRev, Comp.queries]))
        (le_trans (shadowArmC_queries_le_of a12 _ _ h12Q) (by clear * -; omega))
    exact hite_queries hD
  · have hD := dispatchAuthQ_size_le_of_arms
      (qE := (Expr.v1 : Expr pqAtomicOps [m5SlotShadowStHTy, (authCodec S).Q] _))
      (AuthShadowWrapH.shadowArmC (sh := shA) a1) (AuthShadowWrapH.shadowArmC (sh := shA) a2)
      (AuthShadowWrapH.shadowArmC (sh := shA) a3) (AuthShadowWrapH.shadowArmC (sh := shA) a4)
      (ckRecvArm_sendH S F true) (ckRecvArm_sendH S F false)
      (ckRecvArm_recvH S F true) (ckRecvArm_recvH S F false)
      (AuthShadowWrapH.shadowArmC (sh := shA) aRo) (AuthShadowWrapH.shadowArmC (sh := shA) aRt)
      (AuthShadowWrapH.shadowArmC (sh := shA) aRev) (AuthShadowWrapH.shadowArmC (sh := shA) a12)
      (shadowArmC_size_le_of (sh := shA) a1 h1S)
      (shadowArmC_size_le_of (sh := shA) a2 h2S)
      (shadowArmC_size_le_of (sh := shA) a3 h3S)
      (shadowArmC_size_le_of (sh := shA) a4 h4S)
      hSTS hSFS hRTS hRFS
      (shadowArmC_size_le_of (sh := shA) aRo hRoS)
      (shadowArmC_size_le_of (sh := shA) aRt hRtS)
      (shadowArmC_size_le_of (sh := shA) aRev hRevS)
      (shadowArmC_size_le_of (sh := shA) a12 h12S)
    exact (hite_size hD).trans (by dsimp only [Expr.size, Expr.v1]; clear * -; omega)

theorem prfCkRecv1KeyKindProgH_handleCost_le_RAM (S : Setup) (b : QueryBudget) :
    (prfCkRecv1KeyKindProgH S b).handle.cost ≤ stepCostBudgetRAM S b := by
  dsimp only [prfCkRecv1KeyKindProgH]
  set F := AuthKindFuels.ofBudget S b
  have hH := (prfCkRecvKindHandleCH_bounds S F).1
  have hKon : F.K_on ≤ b.q_total := AuthKindFuels.K_on_le_q_total S b
  have hKro : F.K_ro ≤ b.q_total := AuthKindFuels.K_ro_le_q_total S b
  have hKdh : min F.K_on S.N_dh ≤ min b.q_total S.N_dh := by omega
  have hCap : bits F.K_cap ≤ b.q_total + 3 := ofBudget_bits_K_cap_le S b
  have hq2 : b.q_total ≤ b.q_total ^ 2 := by nlinarith
  have hMinQ : min b.q_total S.N_dh ≤ b.q_total := Nat.min_le_left _ _
  refine le_trans ?_ (stepCostBudget_ge_lead S b)
  omega

theorem prfCkRecv1KeyKindProgH_totalCost_le_RAM (S : Setup) (b : QueryBudget) :
    (prfCkRecv1KeyKindProgH S b).totalCost b.q_total ≤ stepCostBudgetRAM S b := by
  dsimp only [prfCkRecv1KeyKindProgH, CostedReduction.totalCost]
  set F := AuthKindFuels.ofBudget S b
  have hInit := prfCkRecvKindInitCH_cost_le S b
  have hHandle := (prfCkRecvKindHandleCH_bounds S F).1
  have hFin := prfCkRecvKindFinishCH_cost_le
  have hKon : F.K_on ≤ b.q_total := AuthKindFuels.K_on_le_q_total S b
  have hKro : F.K_ro ≤ b.q_total := AuthKindFuels.K_ro_le_q_total S b
  have hKdh : min F.K_on S.N_dh ≤ b.q_total := le_trans (Nat.min_le_left _ _) hKon
  have hCap : bits F.K_cap ≤ b.q_total + 3 := ofBudget_bits_K_cap_le S b
  have hBitsRecv : bits (min b.q_total S.N_recv_tot) ≤ b.q_total + 1 := by
    unfold bits; have := Nat.log_le_self 2 (min b.q_total S.N_recv_tot); omega
  have hCodec : (authCodec S).codecCost = 32 := rfl
  rw [hCodec, Nat.max_eq_right (by omega)]
  have hStep : (prfCkRecvKindHandleCH S F).cost + 32 ≤
      276700 + 57175 * b.q_total := by omega
  have hMul : b.q_total * ((prfCkRecvKindHandleCH S F).cost + 32) ≤
      276700 * b.q_total + 57175 * b.q_total ^ 2 := by
    calc b.q_total * ((prfCkRecvKindHandleCH S F).cost + 32)
      _ ≤ b.q_total * (276700 + 57175 * b.q_total) := Nat.mul_le_mul_left b.q_total hStep
      _ = 276700 * b.q_total + 57175 * b.q_total ^ 2 := by ring
  have hq2 : b.q_total ≤ b.q_total ^ 2 := by nlinarith
  refine le_trans ?_ (stepCostBudget_ge_lead S b)
  omega

theorem prfCkRecv1KeyKindProgH_q_prim (S : Setup) (b : QueryBudget) :
    (prfCkRecv1KeyKindProgH S b).totalQueries authPrimIfacePrimQueryWeight
      samplerZeroQueryWeight b.q_total ≤ primQueryBudget S b := by
  set F := AuthKindFuels.ofBudget S b
  have hI := prfCkRecvKindInitCH_queries_prim_eq S b
  have hH := (prfCkRecvKindHandleCH_bounds S F).2.1
  have hF := prfCkRecvKindFinishCH_queries_eq
  have hMin : min F.K_on S.N_dh ≤ S.N_dh := Nat.min_le_right _ _
  dsimp only [prfCkRecv1KeyKindProgH, CostedReduction.totalQueries]
  unfold primQueryBudget
  nlinarith

theorem prfCkRecv1KeyKindProgH_size_le (S : Setup) (b : QueryBudget) :
    (prfCkRecv1KeyKindProgH S b).size ≤
      reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) := by
  rcases ofBudget_slot_size_bits S b with ⟨hkon, hkro, hrecv, hmdh, havl⟩
  have hI := prfCkRecvKindInitCH_size_le S b
  have hH := (prfCkRecvKindHandleCH_bounds S (AuthKindFuels.ofBudget S b)).2.2
  have hF := prfCkRecvKindFinishCH_size_le
  refine atomicSize_le_budget (C₀ := 360000) (C₁ := 1200) S b (by decide) (by decide) ?_
  change (prfCkRecvKindInitCH S b).size + (prfCkRecvKindHandleCH S (AuthKindFuels.ofBudget S b)).size +
    prfCkRecvKindFinishCH.size ≤ _
  omega

/-! ## Section 5: `prfMkRecv1KeyKindProgH` Bounds -/

theorem prfMkRecvKindInitCH_cost_le (S : Setup) (b : QueryBudget) :
    (prfMkRecvKindInitCH S b).cost ≤ 1050 + 2 * Nat.log 2 S.N_sess_tot := by
  have h := prfMkRecvKindInitC_cost_le S b
  simp only [prfMkRecvKindInitCH, shadowInitC_cost, Expr.cost]; omega

theorem prfMkRecvKindInitCH_queries_prim_eq (S : Setup) (b : QueryBudget) :
    (prfMkRecvKindInitCH S b).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight = 0 := by
  rw [prfMkRecvKindInitCH, shadowInitC_queries, prfMkRecvKindInitC_queries_prim_eq]

theorem prfMkRecvKindInitCH_size_le (S : Setup) (b : QueryBudget) :
    (prfMkRecvKindInitCH S b).size ≤ 2050 + 20 * bits (min b.q_total S.N_recv_tot) := by
  have h := prfMkRecvKindInitC_size_le S b
  simp only [prfMkRecvKindInitCH, shadowInitC_size, Expr.size]; omega

theorem prfMkRecvKindFinishCH_cost_le : prfMkRecvKindFinishCH.cost ≤ 20 := by
  have h := prfMkRecvKindFinishC_cost_le
  simp only [prfMkRecvKindFinishCH, shadowFstC_cost]; omega

theorem prfMkRecvKindFinishCH_queries_eq :
    prfMkRecvKindFinishCH.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight = 0 := by
  rw [prfMkRecvKindFinishCH, shadowFstC_queries, prfMkRecvKindFinishC_queries_eq]

theorem prfMkRecvKindFinishCH_size_le : prfMkRecvKindFinishCH.size ≤ 20 := by
  have h := prfMkRecvKindFinishC_size_le
  simp only [prfMkRecvKindFinishCH, shadowFstC_size]; omega

private theorem mkRecvArm_sendH_bounds (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (mkRecvArm_sendH S F opk).cost ≤
      210000 + 5400 * F.K_on + 2100 * min F.K_on S.N_dh + 825 * F.K_ro + (8500 * bits F.K_cap + 2100) ∧
    (mkRecvArm_sendH S F opk).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      min F.K_on S.N_dh * 9 + 33 ∧
    (mkRecvArm_sendH S F opk).size ≤
      66500 + 80 * bits F.K_on + 120 * bits (min F.K_on S.N_dh) + 20 * bits F.K_ro +
        4 * bits (avlHeightCap F.K_cap) := by
  let inpT : PT := .prod (.prod (.prod authM5StateTy m5SlotMetaTy) sendQTy) idealShadowTy
  let Δ0 : List PT := [idealShadowTy, sendQTy, m5SlotMetaTy, authM5StateTy, inpT]
  have hSmp : (sampR64W tlPrfMk.hsmp : pqPrimIface.smp.Samp → ℕ) = sampR64W rfl :=
    funext sampR64W_tlPrfMk
  have hPrimW : (fun g => mkPrimW (.inl g)) = primW := funext fun _ => rfl
  have hC := m5SlotSendHC_cost_le S F.K_on F.K_ro opk
    (Δ := Δ0) (.zero : Var [authM5StateTy, inpT] _) (.zero : Var [m5SlotMetaTy, authM5StateTy, inpT] _)
    (.zero : Var [sendQTy, m5SlotMetaTy, authM5StateTy, inpT] _) (.zero : Var Δ0 _)
  have hR := m5SlotSendHC_r64_eq S F.K_on F.K_ro opk
    (Δ := Δ0) (.zero : Var [authM5StateTy, inpT] _) (.zero : Var [m5SlotMetaTy, authM5StateTy, inpT] _)
    (.zero : Var [sendQTy, m5SlotMetaTy, authM5StateTy, inpT] _) (.zero : Var Δ0 _)
  have hP := m5SlotSendHC_prim_le S F.K_on F.K_ro opk
    (Δ := Δ0) (.zero : Var [authM5StateTy, inpT] _) (.zero : Var [m5SlotMetaTy, authM5StateTy, inpT] _)
    (.zero : Var [sendQTy, m5SlotMetaTy, authM5StateTy, inpT] _) (.zero : Var Δ0 _)
  have hS := m5SlotSendHC_size_le S F.K_on F.K_ro opk
    (Δ := Δ0) (.zero : Var [authM5StateTy, inpT] _) (.zero : Var [m5SlotMetaTy, authM5StateTy, inpT] _)
    (.zero : Var [sendQTy, m5SlotMetaTy, authM5StateTy, inpT] _) (.zero : Var Δ0 _)
  have hlC : 2 * (liftM5PrimChal1 tlPrfMk (m5SlotSendClosedHC S F.K_on F.K_ro opk)
      (Γ := [authSendQAtomicTy, m5SlotShadowStTy, shA, (authCodec S).Q])
      (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2) :
      Comp pqAtomicOps pqPrfMkIface _ _).cost ≤ _ :=
    liftM5PrimChal1_cost_two_mul_le tlPrfMk (m5SlotSendClosedHC S F.K_on F.K_ro opk)
      (Γ := [authSendQAtomicTy, m5SlotShadowStTy, shA, (authCodec S).Q])
      (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2)
  have hlQ : (liftM5PrimChal1 tlPrfMk (m5SlotSendClosedHC S F.K_on F.K_ro opk)
      (Γ := [authSendQAtomicTy, m5SlotShadowStTy, shA, (authCodec S).Q])
      (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2) :
      Comp pqAtomicOps pqPrfMkIface _ _).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ _ :=
    liftM5PrimChal1_queries_le tlPrfMk mkPrimW mkWS authChalIfacePrimQueryWeight
      tlPrfMk_mkPrimW (m5SlotSendClosedHC S F.K_on F.K_ro opk)
      (Γ := [authSendQAtomicTy, m5SlotShadowStTy, shA, (authCodec S).Q])
      (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2)
  have hlS : (liftM5PrimChal1 tlPrfMk (m5SlotSendClosedHC S F.K_on F.K_ro opk)
      (Γ := [authSendQAtomicTy, m5SlotShadowStTy, shA, (authCodec S).Q])
      (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2) :
      Comp pqAtomicOps pqPrfMkIface _ _).size ≤ _ :=
    liftM5PrimChal1_size_le tlPrfMk tlPrfMk_sizeLe (m5SlotSendClosedHC S F.K_on F.K_ro opk)
      (Γ := [authSendQAtomicTy, m5SlotShadowStTy, shA, (authCodec S).Q])
      (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2)
  have hSyC := slotSyncMetaC_cost_le (I := pqPrfMkIface) F.K_cap
    (Γ := [embedTy m5SlotResLegTy, authSendQAtomicTy, m5SlotShadowStTy, (authCodec S).Q])
    .v0 (.snd (.fst .v2))
  have hSyQ := slotSyncMetaC_queries_zero (I := pqPrfMkIface) authChalIfacePrimQueryWeight F.K_cap
    (Γ := [embedTy m5SlotResLegTy, authSendQAtomicTy, m5SlotShadowStTy, (authCodec S).Q])
    .v0 (.snd (.fst .v2))
  have hSyS := slotSyncMetaC_size_le (I := pqPrfMkIface) F.K_cap
    (Γ := [embedTy m5SlotResLegTy, authSendQAtomicTy, m5SlotShadowStTy, (authCodec S).Q])
    .v0 (.snd (.fst .v2))
  refine ⟨?_, ?_, ?_⟩
  · refine le_trans (shadowBindC_cost_le_of _ _
      (B₁ := 207900 + 5400 * F.K_on + 2100 * min F.K_on S.N_dh + 825 * F.K_ro)
      (B₂ := 8500 * bits F.K_cap + 2080) ?_ ?_) (by omega)
    · change (liftM5PrimChal1 tlPrfMk (m5SlotSendClosedHC S F.K_on F.K_ro opk)
        (Γ := [authSendQAtomicTy, m5SlotShadowStTy, shA, (authCodec S).Q])
        (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2) :
        Comp pqAtomicOps pqPrfMkIface _ _).cost ≤ _
      rw [hSmp] at hlC
      simp only [m5SlotSendClosedHC, letV, cost_letC, queries_letC, Expr.cost,
        Expr.v0, Expr.v1, Expr.v2] at hlC hC hR ⊢; omega
    · exact le_trans hSyC (by simp only [Expr.cost, Expr.v0, Expr.v2]; omega)
  · exact shadowBindC_queries_le_of _ _ _ _ (by
      have hQ' : (liftM5PrimChal1 tlPrfMk (m5SlotSendClosedHC S F.K_on F.K_ro opk)
          (Γ := [authSendQAtomicTy, m5SlotShadowStTy, shA, (authCodec S).Q])
          (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2) :
          Comp pqAtomicOps pqPrfMkIface _ _).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
        (m5SlotSendClosedHC S F.K_on F.K_ro opk).queries primW primWS := hlQ
      simp only [m5SlotSendClosedHC, letV, queries_letC] at hQ'
      exact hQ'.trans hP) hSyQ
  · refine le_trans (shadowBindC_size_le_of _ _
      (S₁ := 62500 + 80 * bits F.K_on + 120 * bits (min F.K_on S.N_dh) + 20 * bits F.K_ro)
      (S₂ := 3950 + 4 * bits (avlHeightCap F.K_cap)) ?_ ?_) (by omega)
    · change (liftM5PrimChal1 tlPrfMk (m5SlotSendClosedHC S F.K_on F.K_ro opk)
        (Γ := [authSendQAtomicTy, m5SlotShadowStTy, shA, (authCodec S).Q])
        (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2) :
        Comp pqAtomicOps pqPrfMkIface _ _).size ≤ _
      simp only [m5SlotSendClosedHC, letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
        Comp.size, Expr.size, compLitSize, exprLitSize, Expr.v0, Expr.v1, Expr.v2] at hlS hS ⊢; omega
    · exact le_trans hSyS (by simp only [Expr.size, Expr.v0, Expr.v2]; omega)

private theorem mkRecvArm_recvH_bounds (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (mkRecvArm_recvH S F opk).cost ≤
      248500 + 1125 * F.K_on + 42300 * min F.K_on S.N_dh + 975 * F.K_ro + (8500 * bits F.K_cap + 2100) ∧
    (mkRecvArm_recvH S F opk).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      min F.K_on S.N_dh * 23 + 20 ∧
    (mkRecvArm_recvH S F opk).size ≤
      90000 + 140 * bits F.K_on + 100 * bits (min F.K_on S.N_dh) + 60 * bits F.K_ro +
        4 * bits (avlHeightCap F.K_cap) := by
  let inpT : PT := .prod (.prod (.prod authM5StateTy m5SlotMetaTy) recvQTy) idealShadowTy
  let Δ0 : List PT := [idealShadowTy, recvQTy, m5SlotMetaTy, authM5StateTy, inpT]
  rcases m5SlotRecvChalHC_bounds S F.K_on F.K_ro opk
    (Δ := Δ0) (.zero : Var [authM5StateTy, inpT] _) (.zero : Var [m5SlotMetaTy, authM5StateTy, inpT] _)
    (.zero : Var [recvQTy, m5SlotMetaTy, authM5StateTy, inpT] _) (.zero : Var Δ0 _)
    with ⟨hC, hR, hP, hS, hL⟩
  have hlC : 2 * (liftM5Comp1 tlPrfMk (m5SlotRecvChalClosedHC S F.K_on F.K_ro opk)
      (Γ := [authRecvQAtomicTy, m5SlotShadowStTy, shA, (authCodec S).Q])
      (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2) :
      Comp pqAtomicOps pqPrfMkIface _ _).cost ≤ _ :=
    liftM5Comp1_cost_two_mul_le tlPrfMk (m5SlotRecvChalClosedHC S F.K_on F.K_ro opk)
      (Γ := [authRecvQAtomicTy, m5SlotShadowStTy, shA, (authCodec S).Q])
      (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2)
  have hlQ : (liftM5Comp1 tlPrfMk (m5SlotRecvChalClosedHC S F.K_on F.K_ro opk)
      (Γ := [authRecvQAtomicTy, m5SlotShadowStTy, shA, (authCodec S).Q])
      (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2) :
      Comp pqAtomicOps pqPrfMkIface _ _).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ _ :=
    liftM5Comp1_queries_le tlPrfMk mkPrimW mkWS authChalIfacePrimQueryWeight
      tlPrfMk_mkPrimW (m5SlotRecvChalClosedHC S F.K_on F.K_ro opk)
      (Γ := [authRecvQAtomicTy, m5SlotShadowStTy, shA, (authCodec S).Q])
      (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2)
  have hlS : (liftM5Comp1 tlPrfMk (m5SlotRecvChalClosedHC S F.K_on F.K_ro opk)
      (Γ := [authRecvQAtomicTy, m5SlotShadowStTy, shA, (authCodec S).Q])
      (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2) :
      Comp pqAtomicOps pqPrfMkIface _ _).size ≤ _ :=
    liftM5Comp1_size_le tlPrfMk tlPrfMk_sizeLe (m5SlotRecvChalClosedHC S F.K_on F.K_ro opk)
      (Γ := [authRecvQAtomicTy, m5SlotShadowStTy, shA, (authCodec S).Q])
      (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2)
  have hSyC := slotSyncMetaC_cost_le (I := pqPrfMkIface) F.K_cap
    (Γ := [embedTy m5SlotResLegTy, authRecvQAtomicTy, m5SlotShadowStTy, (authCodec S).Q])
    .v0 (.snd (.fst .v2))
  have hSyQ := slotSyncMetaC_queries_zero (I := pqPrfMkIface) authChalIfacePrimQueryWeight F.K_cap
    (Γ := [embedTy m5SlotResLegTy, authRecvQAtomicTy, m5SlotShadowStTy, (authCodec S).Q])
    .v0 (.snd (.fst .v2))
  have hSyS := slotSyncMetaC_size_le (I := pqPrfMkIface) F.K_cap
    (Γ := [embedTy m5SlotResLegTy, authRecvQAtomicTy, m5SlotShadowStTy, (authCodec S).Q])
    .v0 (.snd (.fst .v2))
  refine ⟨?_, ?_, ?_⟩
  · refine le_trans (shadowBindC_cost_le_of _ _
      (B₁ := 248000 + 1125 * F.K_on + 42300 * min F.K_on S.N_dh + 975 * F.K_ro)
      (B₂ := 8500 * bits F.K_cap + 2080) ?_ ?_) (by omega)
    · change (liftM5Comp1 tlPrfMk (m5SlotRecvChalClosedHC S F.K_on F.K_ro opk)
        (Γ := [authRecvQAtomicTy, m5SlotShadowStTy, shA, (authCodec S).Q])
        (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2) :
        Comp pqAtomicOps pqPrfMkIface _ _).cost ≤ _
      simp only [m5SlotRecvChalClosedHC, letV, cost_letC, queries_letC, Expr.cost,
        Expr.v0, Expr.v1, Expr.v2] at hlC hC hR ⊢; omega
    · exact le_trans hSyC (by simp only [Expr.cost, Expr.v0, Expr.v2]; omega)
  · exact shadowBindC_queries_le_of _ _ _ _ (by
      simp only [m5SlotRecvChalClosedHC, letV, queries_letC] at hlQ
      exact hlQ.trans hP) hSyQ
  · refine le_trans (shadowBindC_size_le_of _ _
      (S₁ := 86000 + 140 * bits F.K_on + 100 * bits (min F.K_on S.N_dh) + 60 * bits F.K_ro)
      (S₂ := 3950 + 4 * bits (avlHeightCap F.K_cap)) ?_ ?_) (by omega)
    · change (liftM5Comp1 tlPrfMk (m5SlotRecvChalClosedHC S F.K_on F.K_ro opk)
        (Γ := [authRecvQAtomicTy, m5SlotShadowStTy, shA, (authCodec S).Q])
        (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2) :
        Comp pqAtomicOps pqPrfMkIface _ _).size ≤ _
      simp only [m5SlotRecvChalClosedHC, letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
        Comp.size, Expr.size, compLitSize, exprLitSize, Expr.v0, Expr.v1, Expr.v2] at hlS hS hL ⊢; omega
    · exact le_trans hSyS (by simp only [Expr.size, Expr.v0, Expr.v2]; omega)

theorem prfMkRecvKindHandleCH_bounds (S : Setup) (F : AuthKindFuels) :
    (prfMkRecvKindHandleCH S F).cost ≤
      249000 + 5400 * F.K_on + 42300 * min F.K_on S.N_dh + 975 * F.K_ro + (8500 * bits F.K_cap + 2100) ∧
    (prfMkRecvKindHandleCH S F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      min F.K_on S.N_dh * 23 + 33 ∧
    (prfMkRecvKindHandleCH S F).size ≤
      352000 + 500 * bits F.K_on + 460 * bits (min F.K_on S.N_dh) + 160 * bits F.K_ro +
        20 * bits (avlHeightCap F.K_cap) := by
  let f1 : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ .nat → Comp pqxdhOps pqPrimIface Δ RSM5 :=
    fun mst u => m5InitPrin1KeyB false F.K_on mst u
  let f2 : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ .nat → Comp pqxdhOps pqPrimIface Δ RSM5 :=
    fun mst u => m5CorruptB false F.K_on mst u
  let f3 : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ (.prod .nat .nat) → Comp pqxdhOps pqPrimIface Δ RSM5 :=
    fun mst x => m5GenSpkB false F.K_on mst x
  let f4 : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ (.prod .nat (.prod .nat .nat)) → Comp pqxdhOps pqPrimIface Δ RSM5 :=
    fun mst x => m5GenOpkB false F.K_on mst x
  let f12 : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ (B 32) → Comp pqxdhOps pqPrimIface Δ RSM5 :=
    fun mst sk => m5RegisterB false mst sk
  let a1 := slotBaseArmChalC (Γ := [(authCodec S).Q]) f1
  let a2 := slotBaseArmChalC (Γ := [(authCodec S).Q]) f2
  let a3 := slotBaseArmChalC (Γ := [(authCodec S).Q]) f3
  let a4 := slotBaseArmChalC (Γ := [(authCodec S).Q]) f4
  let a12 := slotBaseArmChalC (Γ := [(authCodec S).Q]) f12
  let aRo := slotRoArmC aiPrfMk F.K_cap (Γ := [(authCodec S).Q])
  let aRt := slotRoRootArmC aiPrfMk F.K_cap (Γ := [(authCodec S).Q])
  let aRev : Comp pqAtomicOps pqPrfMkIface [.unit, m5SlotShadowStTy, (authCodec S).Q] (.prod AuthCoreK.authRespAtomicTy m5SlotShadowStTy) :=
    .ret (.pair aNoneAtomicE .v1)
  rcases slotBaseArmChalC_bounds f1
    (m5InitPrin1KeyB_cost_le false F.K_on _ _) (by rw [m5InitPrin1KeyB_r64_eq])
    (m5InitPrin1KeyB_prim_le false F.K_on _ _) (m5InitPrin1KeyB_size_le false F.K_on _ _)
    (Γ := [(authCodec S).Q]) with ⟨h1C, h1Q, h1S⟩
  rcases slotBaseArmChalC_bounds f2
    (m5CorruptB_cost_le false F.K_on _ _) (by rw [m5CorruptB_r64_eq])
    (by rw [m5CorruptB_prim_eq]) (m5CorruptB_size_le false F.K_on _ _)
    (Γ := [(authCodec S).Q]) with ⟨h2C, h2Q, h2S⟩
  rcases slotBaseArmChalC_bounds f3
    (m5GenSpkB_cost_le false F.K_on _ _) (m5GenSpkB_r64_le false F.K_on _ _)
    (m5GenSpkB_prim_le false F.K_on _ _) (m5GenSpkB_size_le false F.K_on _ _)
    (Γ := [(authCodec S).Q]) with ⟨h3C, h3Q, h3S⟩
  rcases slotBaseArmChalC_bounds f4
    (m5GenOpkB_cost_le false F.K_on _ _) (by rw [m5GenOpkB_r64_eq])
    (m5GenOpkB_prim_le false F.K_on _ _) (m5GenOpkB_size_le false F.K_on _ _)
    (Γ := [(authCodec S).Q]) with ⟨h4C, h4Q, h4S⟩
  rcases slotBaseArmChalC_bounds f12
    (m5RegisterB_cost_le false _ _) (by rw [m5RegisterB_r64_eq])
    (m5RegisterB_prim_le false _ _) (m5RegisterB_size_le false _ _)
    (Γ := [(authCodec S).Q]) with ⟨h12C, h12Q, h12S⟩
  rcases mkRecvArm_sendH_bounds S F true with ⟨hSTC, hSTQ, hSTS⟩
  rcases mkRecvArm_sendH_bounds S F false with ⟨hSFC, hSFQ, hSFS⟩
  rcases mkRecvArm_recvH_bounds S F true with ⟨hRTC, hRTQ, hRTS⟩
  rcases mkRecvArm_recvH_bounds S F false with ⟨hRFC, hRFQ, hRFS⟩
  have hRoC := slotRoArmC_cost_le aiPrfMk F.K_cap (Γ := [(authCodec S).Q])
  have hRtC := slotRoRootArmC_cost_le aiPrfMk F.K_cap (Γ := [(authCodec S).Q])
  have hRoQ := slotRoArmC_queries_zero aiPrfMk authChalIfacePrimQueryWeight F.K_cap (Γ := [(authCodec S).Q])
  have hRtQ := slotRoRootArmC_queries_zero aiPrfMk authChalIfacePrimQueryWeight F.K_cap (Γ := [(authCodec S).Q])
  have hRoS := slotRoArmC_size_le aiPrfMk F.K_cap (Γ := [(authCodec S).Q])
  have hRtS := slotRoRootArmC_size_le aiPrfMk F.K_cap (Γ := [(authCodec S).Q])
  have hRevC : aRev.cost ≤ 20 := by simp [aRev, aNoneAtomicE, Comp.cost, Expr.cost, Expr.v1]
  have hRevS : aRev.size ≤ 20 := by simp [aRev, aNoneAtomicE, Comp.size, Expr.size, Expr.v1]
  have hCondC : (slotHaltedAtomE (Γ := [m5SlotShadowStHTy, (authCodec S).Q]) (.fst .v0)).cost = 4 := rfl
  have hCondS : (slotHaltedAtomE (Γ := [m5SlotShadowStHTy, (authCodec S).Q]) (.fst .v0)).size = 4 := rfl
  have hHaltC : (Comp.ret (I := pqPrfMkIface)
      (.pair aNoneAtomicE (.v0 : Expr pqAtomicOps [m5SlotShadowStHTy, (authCodec S).Q] _))).cost ≤ 20 := by
    simp [aNoneAtomicE, Comp.cost, Expr.cost, Expr.v0]
  have hHaltS : (Comp.ret (I := pqPrfMkIface)
      (.pair aNoneAtomicE (.v0 : Expr pqAtomicOps [m5SlotShadowStHTy, (authCodec S).Q] _))).size ≤ 20 := by
    simp [aNoneAtomicE, Comp.size, Expr.size, Expr.v0]
  have hDef : prfMkRecvKindHandleCH S F =
      Comp.ite (slotHaltedAtomE (.fst .v0)) (.ret (.pair aNoneAtomicE .v0))
        (AuthCoreK.dispatchAuthQ (Expr.v1 : Expr pqAtomicOps [m5SlotShadowStHTy, (authCodec S).Q] _)
          (AuthShadowWrapH.shadowArmC (sh := shA) a1) (AuthShadowWrapH.shadowArmC (sh := shA) a2)
          (AuthShadowWrapH.shadowArmC (sh := shA) a3) (AuthShadowWrapH.shadowArmC (sh := shA) a4)
          (mkRecvArm_sendH S F true) (mkRecvArm_sendH S F false)
          (mkRecvArm_recvH S F true) (mkRecvArm_recvH S F false)
          (AuthShadowWrapH.shadowArmC (sh := shA) aRo) (AuthShadowWrapH.shadowArmC (sh := shA) aRt)
          (AuthShadowWrapH.shadowArmC (sh := shA) aRev) (AuthShadowWrapH.shadowArmC (sh := shA) a12)) := rfl
  rw [hDef]
  have hite_cost : ∀ {c : Comp pqAtomicOps pqPrfMkIface [m5SlotShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R m5SlotShadowStHTy)} {B : ℕ},
      c.cost ≤ B →
      (Comp.ite (slotHaltedAtomE (.fst .v0)) (.ret (.pair aNoneAtomicE .v0)) c).cost ≤ max 20 B + 5 := by
    intro c B hc
    change (slotHaltedAtomE (.fst .v0)).cost + max (Comp.ret (.pair aNoneAtomicE .v0)).cost c.cost + 1 ≤ max 20 B + 5
    have h1 := Nat.add_le_add_right (Nat.add_le_add hCondC.le (max_le_max hHaltC hc)) 1
    exact h1.trans (by omega)
  have hite_size : ∀ {c : Comp pqAtomicOps pqPrfMkIface [m5SlotShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R m5SlotShadowStHTy)} {B : ℕ},
      c.size ≤ B →
      (Comp.ite (slotHaltedAtomE (.fst .v0)) (.ret (.pair aNoneAtomicE .v0)) c).size ≤ B + 25 := by
    intro c B hc
    change (slotHaltedAtomE (.fst .v0)).size + (Comp.ret (.pair aNoneAtomicE .v0)).size + c.size + 1 ≤ B + 25
    have h1 := Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hCondS.le hHaltS) hc) 1
    exact h1.trans (by omega)
  have hite_queries : ∀ {c : Comp pqAtomicOps pqPrfMkIface [m5SlotShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R m5SlotShadowStHTy)} {Q : ℕ},
      c.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q →
      (Comp.ite (slotHaltedAtomE (.fst .v0)) (.ret (.pair aNoneAtomicE .v0)) c).queries
        authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q := by
    intro c Q hq; dsimp only [Comp.queries]; rw [Nat.zero_max]; exact hq
  refine ⟨?_, ?_, ?_⟩
  · let B0 := 248600 + 5400 * F.K_on + 42300 * min F.K_on S.N_dh + 975 * F.K_ro + (8500 * bits F.K_cap + 2100)
    have hD := dispatchAuthQ_cost_le (B := B0)
      (qE := (Expr.v1 : Expr pqAtomicOps [m5SlotShadowStHTy, (authCodec S).Q] _))
      (AuthShadowWrapH.shadowArmC (sh := shA) a1) (AuthShadowWrapH.shadowArmC (sh := shA) a2)
      (AuthShadowWrapH.shadowArmC (sh := shA) a3) (AuthShadowWrapH.shadowArmC (sh := shA) a4)
      (mkRecvArm_sendH S F true) (mkRecvArm_sendH S F false)
      (mkRecvArm_recvH S F true) (mkRecvArm_recvH S F false)
      (AuthShadowWrapH.shadowArmC (sh := shA) aRo) (AuthShadowWrapH.shadowArmC (sh := shA) aRt)
      (AuthShadowWrapH.shadowArmC (sh := shA) aRev) (AuthShadowWrapH.shadowArmC (sh := shA) a12)
      (le_trans (shadowArmC_cost_le_of a1 h1C) (by clear * -; omega))
      (le_trans (shadowArmC_cost_le_of a2 h2C) (by clear * -; omega))
      (le_trans (shadowArmC_cost_le_of a3 h3C) (by clear * -; omega))
      (le_trans (shadowArmC_cost_le_of a4 h4C) (by clear * -; omega))
      (le_trans hSTC (by clear * -; omega)) (le_trans hSFC (by clear * -; omega))
      (le_trans hRTC (by clear * -; omega)) (le_trans hRFC (by clear * -; omega))
      (le_trans (shadowArmC_cost_le_of aRo hRoC) (by clear * -; omega))
      (le_trans (shadowArmC_cost_le_of aRt hRtC) (by clear * -; omega))
      (le_trans (shadowArmC_cost_le_of aRev hRevC) (by clear * -; omega))
      (le_trans (shadowArmC_cost_le_of a12 h12C) (by clear * -; omega))
    exact (hite_cost hD).trans (by dsimp only [B0, Expr.cost, Expr.v1]; clear * -; omega)
  · have hD := dispatchAuthQ_queries_le
        (qE := (Expr.v1 : Expr pqAtomicOps [m5SlotShadowStHTy, (authCodec S).Q] _))
        (AuthShadowWrapH.shadowArmC (sh := shA) a1) (AuthShadowWrapH.shadowArmC (sh := shA) a2)
        (AuthShadowWrapH.shadowArmC (sh := shA) a3) (AuthShadowWrapH.shadowArmC (sh := shA) a4)
        (mkRecvArm_sendH S F true) (mkRecvArm_sendH S F false)
        (mkRecvArm_recvH S F true) (mkRecvArm_recvH S F false)
        (AuthShadowWrapH.shadowArmC (sh := shA) aRo) (AuthShadowWrapH.shadowArmC (sh := shA) aRt)
        (AuthShadowWrapH.shadowArmC (sh := shA) aRev) (AuthShadowWrapH.shadowArmC (sh := shA) a12)
        authChalIfacePrimQueryWeight samplerZeroQueryWeight (Q := min F.K_on S.N_dh * 23 + 33)
        (le_trans (shadowArmC_queries_le_of a1 _ _ h1Q) (by clear * -; omega))
        (le_trans (shadowArmC_queries_le_of a2 _ _ h2Q) (by clear * -; omega))
        (le_trans (shadowArmC_queries_le_of a3 _ _ h3Q) (by clear * -; omega))
        (le_trans (shadowArmC_queries_le_of a4 _ _ h4Q) (by clear * -; omega))
        (le_trans hSTQ (by clear * -; omega)) (le_trans hSFQ (by clear * -; omega))
        (le_trans hRTQ (by clear * -; omega)) (le_trans hRFQ (by clear * -; omega))
        (le_trans (shadowArmC_queries_le_of aRo _ _ (le_of_eq hRoQ)) (by clear * -; omega))
        (le_trans (shadowArmC_queries_le_of aRt _ _ (le_of_eq hRtQ)) (by clear * -; omega))
        (shadowArmC_queries_le_of aRev _ _ (by simp [aRev, Comp.queries]))
        (le_trans (shadowArmC_queries_le_of a12 _ _ h12Q) (by clear * -; omega))
    exact hite_queries hD
  · have hD := dispatchAuthQ_size_le_of_arms
      (qE := (Expr.v1 : Expr pqAtomicOps [m5SlotShadowStHTy, (authCodec S).Q] _))
      (AuthShadowWrapH.shadowArmC (sh := shA) a1) (AuthShadowWrapH.shadowArmC (sh := shA) a2)
      (AuthShadowWrapH.shadowArmC (sh := shA) a3) (AuthShadowWrapH.shadowArmC (sh := shA) a4)
      (mkRecvArm_sendH S F true) (mkRecvArm_sendH S F false)
      (mkRecvArm_recvH S F true) (mkRecvArm_recvH S F false)
      (AuthShadowWrapH.shadowArmC (sh := shA) aRo) (AuthShadowWrapH.shadowArmC (sh := shA) aRt)
      (AuthShadowWrapH.shadowArmC (sh := shA) aRev) (AuthShadowWrapH.shadowArmC (sh := shA) a12)
      (shadowArmC_size_le_of (sh := shA) a1 h1S)
      (shadowArmC_size_le_of (sh := shA) a2 h2S)
      (shadowArmC_size_le_of (sh := shA) a3 h3S)
      (shadowArmC_size_le_of (sh := shA) a4 h4S)
      hSTS hSFS hRTS hRFS
      (shadowArmC_size_le_of (sh := shA) aRo hRoS)
      (shadowArmC_size_le_of (sh := shA) aRt hRtS)
      (shadowArmC_size_le_of (sh := shA) aRev hRevS)
      (shadowArmC_size_le_of (sh := shA) a12 h12S)
    exact (hite_size hD).trans (by dsimp only [Expr.size, Expr.v1]; clear * -; omega)

theorem prfMkRecv1KeyKindProgH_handleCost_le_RAM (S : Setup) (b : QueryBudget) :
    (prfMkRecv1KeyKindProgH S b).handle.cost ≤ stepCostBudgetRAM S b := by
  dsimp only [prfMkRecv1KeyKindProgH]
  set F := AuthKindFuels.ofBudget S b
  have hH := (prfMkRecvKindHandleCH_bounds S F).1
  have hKon : F.K_on ≤ b.q_total := AuthKindFuels.K_on_le_q_total S b
  have hKro : F.K_ro ≤ b.q_total := AuthKindFuels.K_ro_le_q_total S b
  have hKdh : min F.K_on S.N_dh ≤ min b.q_total S.N_dh := by omega
  have hCap : bits F.K_cap ≤ b.q_total + 3 := ofBudget_bits_K_cap_le S b
  have hq2 : b.q_total ≤ b.q_total ^ 2 := by nlinarith
  have hMinQ : min b.q_total S.N_dh ≤ b.q_total := Nat.min_le_left _ _
  refine le_trans ?_ (stepCostBudget_ge_lead S b)
  omega

theorem prfMkRecv1KeyKindProgH_totalCost_le_RAM (S : Setup) (b : QueryBudget) :
    (prfMkRecv1KeyKindProgH S b).totalCost b.q_total ≤ stepCostBudgetRAM S b := by
  dsimp only [prfMkRecv1KeyKindProgH, CostedReduction.totalCost]
  set F := AuthKindFuels.ofBudget S b
  have hInit := prfMkRecvKindInitCH_cost_le S b
  have hHandle := (prfMkRecvKindHandleCH_bounds S F).1
  have hFin := prfMkRecvKindFinishCH_cost_le
  have hKon : F.K_on ≤ b.q_total := AuthKindFuels.K_on_le_q_total S b
  have hKro : F.K_ro ≤ b.q_total := AuthKindFuels.K_ro_le_q_total S b
  have hKdh : min F.K_on S.N_dh ≤ b.q_total := le_trans (Nat.min_le_left _ _) hKon
  have hCap : bits F.K_cap ≤ b.q_total + 3 := ofBudget_bits_K_cap_le S b
  have hBitsRecv : bits (min b.q_total S.N_recv_tot) ≤ b.q_total + 1 := by
    unfold bits; have := Nat.log_le_self 2 (min b.q_total S.N_recv_tot); omega
  have hCodec : (authCodec S).codecCost = 32 := rfl
  rw [hCodec, Nat.max_eq_right (by omega)]
  have hStep : (prfMkRecvKindHandleCH S F).cost + 32 ≤
      276700 + 57175 * b.q_total := by omega
  have hMul : b.q_total * ((prfMkRecvKindHandleCH S F).cost + 32) ≤
      276700 * b.q_total + 57175 * b.q_total ^ 2 := by
    calc b.q_total * ((prfMkRecvKindHandleCH S F).cost + 32)
      _ ≤ b.q_total * (276700 + 57175 * b.q_total) := Nat.mul_le_mul_left b.q_total hStep
      _ = 276700 * b.q_total + 57175 * b.q_total ^ 2 := by ring
  have hq2 : b.q_total ≤ b.q_total ^ 2 := by nlinarith
  refine le_trans ?_ (stepCostBudget_ge_lead S b)
  omega

theorem prfMkRecv1KeyKindProgH_q_prim (S : Setup) (b : QueryBudget) :
    (prfMkRecv1KeyKindProgH S b).totalQueries authChalIfacePrimQueryWeight
      samplerZeroQueryWeight b.q_total ≤ primQueryBudget S b := by
  set F := AuthKindFuels.ofBudget S b
  have hI := prfMkRecvKindInitCH_queries_prim_eq S b
  have hH := (prfMkRecvKindHandleCH_bounds S F).2.1
  have hF := prfMkRecvKindFinishCH_queries_eq
  have hMin : min F.K_on S.N_dh ≤ S.N_dh := Nat.min_le_right _ _
  dsimp only [prfMkRecv1KeyKindProgH, CostedReduction.totalQueries]
  unfold primQueryBudget
  nlinarith

theorem prfMkRecv1KeyKindProgH_size_le (S : Setup) (b : QueryBudget) :
    (prfMkRecv1KeyKindProgH S b).size ≤
      reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) := by
  rcases ofBudget_slot_size_bits S b with ⟨hkon, hkro, hrecv, hmdh, havl⟩
  have hI := prfMkRecvKindInitCH_size_le S b
  have hH := (prfMkRecvKindHandleCH_bounds S (AuthKindFuels.ofBudget S b)).2.2
  have hF := prfMkRecvKindFinishCH_size_le
  refine atomicSize_le_budget (C₀ := 360000) (C₁ := 1200) S b (by decide) (by decide) ?_
  change (prfMkRecvKindInitCH S b).size + (prfMkRecvKindHandleCH S (AuthKindFuels.ofBudget S b)).size +
    prfMkRecvKindFinishCH.size ≤ _
  omega

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotHCost
