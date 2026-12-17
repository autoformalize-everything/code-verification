/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LegacySpec.Pqxdh.Security.Headline -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.AtomicSizeHonest
public import Computational.Proofs.SignalPqxdh.AtomicLift -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindBoundsCommon
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.PqFixFacts -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhProofs -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhSessionSplit -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndGapDhProofsBase
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKCost
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableCost
public import Computational.Specifications.Pqxdh.Bound

/-!
# Shared `SigDdh` / `GapDh` Cost, Query, and Size Helpers for `Delta/KindSplit`

Factorises the `SigDdh` / `liftGdh` step-cost, query-weight, `roParsedShadowAtomicC` size/query,
`GRedBlockBounded`, and `gdh`/`sig` init & non-FG leg helpers shared across the unhoisted and
hoisted `GapDh` and `Sig` kind-split bound proofs (without `KeyInd1KeyGapDhWire` or
`KeyInd1KeySigWire`, and kept disjoint from the Core/`Shcr` tier in `KeyInd1KeyKindBoundsCommon`).
-/

namespace Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigDdhBoundsCommon

public section

set_option autoImplicit false

open OracleSpec OracleComp
open _root_.ReductionDsl (Expr Comp Var Ty Env Iface CostedReduction
  pqAtomicSig pqAtomicOps pqAtomicSamplers pqSigAndDdhIface pqKeyIndCodec
  PB bits reductionSizeBudget atomicPureOps AtomicPureOp)
open _root_.SignalPqxdh (Setup QueryBudget KeyIndQuery
  activeIdCount activeSpkCount activeOpkCount activeSendCount activeSendOpkCount)
open _root_.SignalPqxdh.Security (stepCostBudget GRedBlockBounded
  chalIfaceSigQueryWeight chalIfaceDdhQueryWeight chalIfacePrimQueryWeight samplerZeroQueryWeight)
open _root_.SignalPqxdh.LegacyCosted (pqxdhOps pqBytesOps sigAndDdhOracle
  gapDhDdhOracle pqChalIface pqPrimIface pqGapDhIface pqSamplers ChallengerOracle B U32)
open Computational.Proofs.SignalPqxdh.PqFixFacts (PqIoF pTag_degF atomicIoDegFix
  pqAtomicSamplers_deg pqKeyIndCodec_degF pqFixOkE pqAtomicSamplers_fixHonest)
open _root_.Computational.Proofs.ReductionDsl.AtomicSizeHonest (pqAtomicSamplers_sizeHonest)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (
  Ext PT v letV bindV caseOptV caseSumV findMV
  eCaseOpt eCaseSum eAny eFind eMap eLet eLet2 litB
  keyIndRespTy keyIndStateTy simTy paramsTy params2Ty gdhState2Ty
  s1Mk emptySimE emptyStE smMk smUpd stMk stUpd smBase paMk pa2Mk
  paU paV paUp paPrinFlag paPrinIdx paOpkMode paOpkIdx
  wrapBase2 wrapSim2 corruptB testB revealB registerGdhB revealSpkB
  chooseArm2C bernoulliRatioGdhC liftGdhToSigDdh s1Prim
  sBool sIndex sBytes32 sDrKey96
  qX25519Base qPow8 qIsCanonical
  fgPosTy fgPatchEntryTy bits_0 bits_1 bits_2 bits_3 bits_32
  smFgL smRaw smLog smPows stPrin stOpks peMk oeMk peUpd sbMk sbUpd seUpd seMk reUpd reMk rs freshE
  rNone rInitPrin rPk rCorr rDrKey rSpkSk natEq nat2Eq nat3Eq sidEq lenB eqB takeKB slice32 dropB
  feMk feDk gPrim liftBase ddhQ orE)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh (
  letV_costUB bindV_costUB caseOptV_costUB eLet_costUB eCaseOpt_costUB eCaseSum_costUB
  eFind_costUB eAny_costUB eMap_costUB
  litB_costUB lenB_costUB sIndex_costUB sBool_costUB sBytes32_costUB qX25519Base_costUB qPow8_costUB
  gPrim_costUB v_costUB rNone_costUB rInitPrin_costUB rPk_costUB rCorr_costUB rDrKey_costUB rSpkSk_costUB
  smBase_costUB smFgL_costUB smRaw_costUB smLog_costUB smPows_costUB
  bindV_queries letV_queries caseOptV_queries findMV_queries
  letV_queriesUB bindV_queriesUB caseOptV_queriesUB caseSumV_queriesUB findMV_queriesUB
  wDdhGdh wPrimGdh wPrimBase wsZero wsZeroBase
  gPrim_queries_wDdhGdh gPrim_queries_wPrimGdh gPrim_queriesUB_wPrimGdh
  mkSecretPosC_chal entryMatchesC_chal mkSecretPosC_primUB entryMatchesC_primUB
  sDrKey96_queriesUB bits_64 bits_96 bits_128 bits_160 bits_192)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (
  liftGdhComp liftGdhComp_cost liftGdhComp_costUB
  liftGdhComp_queries_sig liftGdhComp_queries_ddh liftGdhComp_queries_prim
  sigChalQ_dsl isSessionQ gdh1KeyStateTy)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (
  activeSigBudget fgActiveTotalIndexCount gdh1KeyActiveStateTy sig1KeyActiveStTy
  initPrin1KeyActiveGdhB genOpkActiveGdhB)
open Computational.Proofs.SignalPqxdh.AtomicLift (
  mapExpr mapComp tlSigDdhKeyInd tlSigDdhKeyInd_sizeLe tlGapDhKeyInd embedTy
  exprRename_cost compRename_cost exprRename_size compRename_size
  mapExpr_size mapComp_size_le compLitSize exprLitSize pqOpLitSize expr_cost_two_mul_le
  mapComp_cost_eleven_mul_le mapComp_queries_le samplerZeroQueryWeight_eq
  tlSigDdhKeyInd_sigW tlSigDdhKeyInd_ddhW tlSigDdhKeyInd_primW
  gredBlockBounded_atomic_of_totalCost_le one_le_pqAtomicSamplers_sCost)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (
  avlHeightCap aop avlSearchResTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableCost (
  avlSearchB192C_size_le avlInsertAtPathC_size_le avlSearchB192C_queries avlInsertAtPathC_queries)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (
  dispatchKeyIndQ runAt2 runAt3 runAt4)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK (
  KeyIndKFuels keyIndKFuelsOfBudget fgShadowAtomicTy fgSessCtrTy seqFgEntryTy
  gdhLift1Key gdhLift2Key liftGdhAtomic runAt1 emptyFgShadowE simShadowAtomicTy roPosPackTy
  roParsedShadowAtomicC roRawFallbackShadowAtomicC roParsedPostPosShadowAtomicC
  roParsedPrePos160C roParsedPrePos192C fgSessScanPackC fgSessScanC sessScanMinPredC
  sampleDrKey96LiftC fgPatchShadowC
  roNotPrefixE roLenEqE seqFgEntryDkE roHitRespSimE rawMissRespSimE parsedMissRespSimE)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKCost (
  liftGdhAtomic_gdhLift1Key_cost_eq)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (
  initParams1KeyKindC gdhKindInitPrinLeg gdhKindGenOpkLeg gdhWrapDelegNoFgLeg
  gdh1KeyActiveKindStateTy sig1KeyActiveKindStTy liftSigDdhNoFgArm liftSigDdhSessArm gdhKindRoArm sigKindRoArm
  gdh1KeyKindBaseInit gdh1KeyKindInitC
  sig1KeyKindBaseInit sig1KeyKindInitC sig1KeyKindFinishC)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindBoundsCommon (
  compRename_queries runAt2_size runAt3_size runAt4_size total_budget_arith
  bits_le_succ_self bits_le_log_dh_succ bits_le_two_log_dh_succ bits_keyIndSentinel_le_split)

/-! ## Non-session dispatch, interface codec, and `GRedBlockBounded` helpers -/

theorem dispatchKeyIndQ_eval_NS {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} (S : Setup) {Γ : List (Ty pqAtomicSig)} {τ : Ty pqAtomicSig}
    (qE : Expr pqAtomicOps Γ ((pqKeyIndCodec S).Q))
    (c1 c2 c3 c4 c5 d5 c6 d6 c7 d7 c8 d8 c9 c10 c11 c12 c13 c14)
    (ρ : Env Γ) (t : KeyIndQuery S) (hq : qE.eval ρ = (pqKeyIndCodec S).qenc t)
    (hns : isSessionQ t = false) :
    (dispatchKeyIndQ S qE c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 : Comp pqAtomicOps I Γ τ).eval ρ =
      (dispatchKeyIndQ S qE c1 c2 c3 c4 d5 d6 d7 d8 c9 c10 c11 c12 c13 c14).eval ρ := by
  cases t <;> simp only [isSessionQ, Bool.true_eq_false] at hns <;>
    simp only [dispatchKeyIndQ, Comp.eval, hq] <;> rfl

theorem max_uCost_codecCost_le (S : Setup) {x y : Nat} (h : x ≤ y) :
    max pqSigAndDdhIface.uCost (x + (pqKeyIndCodec S).codecCost) ≤ y + 64 := by
  have hU : pqSigAndDdhIface.uCost ≤ 64 := by decide
  have hC : (pqKeyIndCodec S).codecCost = 64 := rfl
  omega

theorem pqIoF_keyInd_sigAndDdhIface (S : Setup) :
    PqIoF pqSigAndDdhIface (pqKeyIndCodec S) where
  iface := _root_.ReductionDsl.pqSigAndDdhIface_ioPoly
  ifaceDeg := by
    rintro (g | m | ⟨⟩)
    · exact pTag_degF g
    all_goals simp [_root_.ReductionDsl.Ty.ioDeg, atomicIoDegFix, _root_.ReductionDsl.AtomicSort.fixed]
  smpDeg := pqAtomicSamplers_deg
  codecQ := ⟨(pqKeyIndCodec_degF S).1,
    (_root_.ReductionDsl.Ty.ioCoefMax_le_ioCoef _ _).trans (_root_.ReductionDsl.pqKeyIndCodec_ioPoly S).2.1⟩
  codecR := ⟨(pqKeyIndCodec_degF S).2,
    (_root_.ReductionDsl.Ty.ioCoefMax_le_ioCoef _ _).trans (_root_.ReductionDsl.pqKeyIndCodec_ioPoly S).2.2.2⟩

theorem gredBlockBounded_of_cost {ι κ : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {G : OracleSpec κ}
    {C : _root_.ReductionDsl.GameCodec pqAtomicSig G}
    {rIn out : Ty pqAtomicSig}
    (hqCost : ∀ g, 1 ≤ I.qCost g) (S : Setup) (b : QueryBudget) (ℓ : Nat)
    (R : CostedReduction pqAtomicOps I G C rIn .unit .bool out)
    (hsmp : I.smp = pqAtomicSamplers)
    (hCost : R.totalCost b.q_total ≤ stepCostBudget S b)
    (hSize : R.size ≤ reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b))
    (hIoF : PqIoF I C) (hFix : R.allOpsE pqFixOkE = true) :
    GRedBlockBounded S b ℓ R :=
  gredBlockBounded_atomic_of_totalCost_le (hsmp ▸ pqAtomicSamplers_sizeHonest) hqCost
    (hsmp ▸ one_le_pqAtomicSamplers_sCost) S b ℓ R hCost hSize hIoF
    (hsmp ▸ pqAtomicSamplers_fixHonest S b) hFix

/-! ## `sigDdh` / `liftGdh` cost, size, and query helpers -/

section SigDdhHelpers

set_option allowUnsafeReducibility true
attribute [local implicit_reducible] sigAndDdhOracle gapDhDdhOracle
  pqChalIface pqPrimIface pqGapDhIface _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface pqSamplers

abbrev lcSigIface := _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
abbrev lcSigW := _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.wSig1Key
abbrev lcDdhW := _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.wDdh1Key
abbrev lcPrimW := _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.wPrim1Key
abbrev lcZeroWS := _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.wsZero1Key

theorem expr_cost_le_costUB_loc {Γ : List PT} {τ : PT} (e : Expr pqxdhOps Γ τ) :
    e.cost ≤ e.costUB := by
  have h := (Comp.ret (I := lcSigIface) e).cost_le_costUB
  simp only [Comp.cost, Comp.costUB] at h; omega

theorem mapExpr_cost_le_two_costUB_loc {Γ : List PT} {τ : PT} (e : Expr pqxdhOps Γ τ) :
    (mapExpr e).cost ≤ 2 * e.costUB := by
  have := expr_cost_two_mul_le e; have := expr_cost_le_costUB_loc e; omega

theorem mapComp_sigDdh_cost_le_eleven_costUB {Γ : List PT} {τ : PT}
    (c : Comp pqxdhOps lcSigIface Γ τ) : (mapComp tlSigDdhKeyInd c).cost ≤ 11 * c.costUB := by
  have := mapComp_cost_eleven_mul_le tlSigDdhKeyInd c; have := c.cost_le_costUB; omega

theorem mapComp_liftGdhComp_cost_le_three_costUB {Γ : List PT} {τ : PT}
    (c : Comp pqxdhOps pqGapDhIface Γ τ) :
    (mapComp tlSigDdhKeyInd (liftGdhComp c)).cost ≤ 3 * c.costUB := by
  have heq : (mapComp tlSigDdhKeyInd (liftGdhComp c)).cost = (liftGdhAtomic gdhLift1Key c).cost := rfl
  rw [heq, liftGdhAtomic_gdhLift1Key_cost_eq]
  have := mapComp_cost_eleven_mul_le tlGapDhKeyInd c; have := c.cost_le_costUB
  dsimp only [liftGdhAtomic, gdhLift2Key]; omega

theorem mapComp_liftGdhToSigDdh_eq {Γ : List PT} {τ : PT} (c : Comp pqxdhOps pqGapDhIface Γ τ) :
    mapComp tlSigDdhKeyInd (liftGdhToSigDdh c) = liftGdhAtomic gdhLift1Key c := by
  induction c with
  | query g _ => rcases g with _ | ⟨⟩ <;> rfl
  | sample _ _ => rfl
  | _ => simp_all [liftGdhToSigDdh, liftGdhAtomic, gdhLift1Key, liftGdhComp, mapComp]

theorem mapComp_liftGdhToSigDdh_cost_le_three {Γ : List PT} {τ : PT}
    (c : Comp pqxdhOps pqGapDhIface Γ τ) :
    (mapComp tlSigDdhKeyInd (liftGdhToSigDdh c)).cost ≤ 3 * c.costUB := by
  rw [mapComp_liftGdhToSigDdh_eq]; exact mapComp_liftGdhComp_cost_le_three_costUB c

theorem s1Prim_sigDdh_cost_le {Γ : List PT} {τ : PT} (c : Comp pqxdhOps pqPrimIface Γ τ) :
    (mapComp tlSigDdhKeyInd (s1Prim c)).cost ≤ 3 * c.costUB := by
  have heq : mapComp tlSigDdhKeyInd (s1Prim c) =
      mapComp tlSigDdhKeyInd (liftGdhToSigDdh (gPrim c)) := by
    unfold s1Prim gPrim
    induction c with
    | query _ _ | sample _ _ => rfl
    | _ => simp_all [liftBase, liftGdhToSigDdh, mapComp]
  rw [heq]; simpa [gPrim_costUB] using mapComp_liftGdhToSigDdh_cost_le_three (gPrim c)

theorem letV_sigDdh_cost_le {Γ : List PT} {τ₁ τ₂ : PT} (e : Expr pqxdhOps Γ τ₁)
    (k : Var (τ₁ :: Γ) τ₁ → Comp pqxdhOps lcSigIface (τ₁ :: Γ) τ₂)
    {Bk : Nat} (hk : (mapComp tlSigDdhKeyInd (k .zero)).cost ≤ Bk) :
    (mapComp tlSigDdhKeyInd (letV e k)).cost ≤ 2 * e.costUB + Bk + 2 := by
  have := mapExpr_cost_le_two_costUB_loc e; simp only [letV, mapComp, Comp.cost] at hk ⊢; omega

theorem bindV_sigDdh_cost_le {Γ : List PT} {τ₁ τ₂ : PT} (m : Comp pqxdhOps lcSigIface Γ τ₁)
    (k : Var (τ₁ :: Γ) τ₁ → Comp pqxdhOps lcSigIface (τ₁ :: Γ) τ₂)
    {Bm Bk : Nat} (hm : (mapComp tlSigDdhKeyInd m).cost ≤ Bm)
    (hk : (mapComp tlSigDdhKeyInd (k .zero)).cost ≤ Bk) :
    (mapComp tlSigDdhKeyInd (bindV m k)).cost ≤ Bm + Bk + 1 := by
  simp only [bindV, mapComp, Comp.cost] at hm hk ⊢; omega

theorem bindV_sigDdh_ub {Γ : List PT} {τ₁ τ₂ : PT} (m : Comp pqxdhOps lcSigIface Γ τ₁)
    (k : Var (τ₁ :: Γ) τ₁ → Comp pqxdhOps lcSigIface (τ₁ :: Γ) τ₂)
    {Bk : Nat} (hk : (mapComp tlSigDdhKeyInd (k .zero)).cost ≤ Bk) :
    (mapComp tlSigDdhKeyInd (bindV m k)).cost ≤ 11 * m.costUB + Bk + 1 :=
  bindV_sigDdh_cost_le m k (mapComp_sigDdh_cost_le_eleven_costUB m) hk

theorem ite_sigDdh_cost_le {Γ : List PT} {τ : PT} (b : Expr pqxdhOps Γ .bool)
    (t e : Comp pqxdhOps lcSigIface Γ τ)
    {Bt Be : Nat} (ht : (mapComp tlSigDdhKeyInd t).cost ≤ Bt) (he : (mapComp tlSigDdhKeyInd e).cost ≤ Be) :
    (mapComp tlSigDdhKeyInd (.ite b t e)).cost ≤ 2 * b.costUB + max Bt Be + 1 := by
  have := mapExpr_cost_le_two_costUB_loc b; simp only [mapComp, Comp.cost] at ht he ⊢; omega

theorem ret_sigDdh_cost_le {Γ : List PT} {τ : PT} (e : Expr pqxdhOps Γ τ) :
    (mapComp tlSigDdhKeyInd (I := lcSigIface) (.ret e)).cost ≤ 2 * e.costUB + 1 := by
  have := mapExpr_cost_le_two_costUB_loc e; dsimp only [mapComp, Comp.cost]; omega

theorem caseOptV_sigDdh_cost_le {Γ : List PT} {τ₁ τ₂ : PT} (o : Expr pqxdhOps Γ (.opt τ₁))
    (kn : Comp pqxdhOps lcSigIface Γ τ₂)
    (ks : Var (τ₁ :: Γ) τ₁ → Comp pqxdhOps lcSigIface (τ₁ :: Γ) τ₂)
    {Bn Bs : Nat} (hn : (mapComp tlSigDdhKeyInd kn).cost ≤ Bn)
    (hs : (mapComp tlSigDdhKeyInd (ks .zero)).cost ≤ Bs) :
    (mapComp tlSigDdhKeyInd (caseOptV o kn ks)).cost ≤ 2 * o.costUB + max Bn (Bs + 1) + 2 := by
  have := mapExpr_cost_le_two_costUB_loc o; simp only [caseOptV, mapComp, Comp.cost] at hn hs ⊢; omega

section LiftArmHelpers
variable (S : Setup) {stTy qPayTy : PT} {PayAtomic : Ty pqAtomicSig}
  (payE : Expr pqAtomicOps (PayAtomic :: [.prod (embedTy stTy) fgShadowAtomicTy, (pqKeyIndCodec S).Q])
    (embedTy qPayTy))

theorem liftSigDdhNoFgArm_cost_le
    (arm : Comp pqxdhOps lcSigIface [stTy, qPayTy] (.prod keyIndRespTy stTy)) :
    (liftSigDdhNoFgArm S payE arm).cost ≤ payE.cost + (mapComp tlSigDdhKeyInd arm).cost + 20 := by
  unfold liftSigDdhNoFgArm runAt2; simp only [Comp.cost, compRename_cost, exprRename_cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2]; omega

theorem liftSigDdhSessArm_cost_le
    (arm : Comp pqxdhOps lcSigIface [.prod stTy fgSessCtrTy, qPayTy]
      (.prod keyIndRespTy (.prod stTy fgSessCtrTy))) :
    (liftSigDdhSessArm S payE arm).cost ≤ payE.cost + (mapComp tlSigDdhKeyInd arm).cost + 40 := by
  unfold liftSigDdhSessArm runAt2; simp only [Comp.cost, compRename_cost, exprRename_cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2]; omega

theorem liftSigDdhNoFgArm_size_le
    (arm : Comp pqxdhOps lcSigIface [stTy, qPayTy] (.prod keyIndRespTy stTy))
    (payE : Expr pqAtomicOps (PayAtomic :: [.prod (embedTy stTy) fgShadowAtomicTy, (pqKeyIndCodec S).Q])
      (embedTy qPayTy)) :
    (liftSigDdhNoFgArm S payE arm).size ≤ (mapComp tlSigDdhKeyInd arm).size + payE.size + 25 := by
  unfold liftSigDdhNoFgArm runAt2; simp only [Comp.size, compRename_size, exprRename_size, Expr.size, Expr.v0, Expr.v1, Expr.v2]; omega

theorem liftSigDdhSessArm_size_le
    (arm : Comp pqxdhOps lcSigIface [.prod stTy fgSessCtrTy, qPayTy]
      (.prod keyIndRespTy (.prod stTy fgSessCtrTy)))
    (payE : Expr pqAtomicOps (PayAtomic :: [.prod (embedTy stTy) fgShadowAtomicTy, (pqKeyIndCodec S).Q])
      (embedTy qPayTy)) :
    (liftSigDdhSessArm S payE arm).size ≤ (mapComp tlSigDdhKeyInd arm).size + payE.size + 45 := by
  unfold liftSigDdhSessArm runAt2; simp only [Comp.size, compRename_size, exprRename_size, Expr.size, Expr.v0, Expr.v1, Expr.v2]; omega

theorem liftSigDdhNoFgArm_size_ub
    (arm : Comp pqxdhOps lcSigIface [stTy, qPayTy] (.prod keyIndRespTy stTy)) :
    (liftSigDdhNoFgArm S payE arm).size ≤ payE.size + 10 * arm.size + compLitSize arm + 20 := by
  have := mapComp_size_le tlSigDdhKeyInd tlSigDdhKeyInd_sizeLe arm
  unfold liftSigDdhNoFgArm runAt2; simp only [Comp.size, compRename_size, exprRename_size, Expr.size, Expr.v0, Expr.v1, Expr.v2]; omega

theorem liftSigDdhSessArm_size_ub
    (arm : Comp pqxdhOps lcSigIface [.prod stTy fgSessCtrTy, qPayTy]
      (.prod keyIndRespTy (.prod stTy fgSessCtrTy))) :
    (liftSigDdhSessArm S payE arm).size ≤ payE.size + 10 * arm.size + compLitSize arm + 40 := by
  have := mapComp_size_le tlSigDdhKeyInd tlSigDdhKeyInd_sizeLe arm
  unfold liftSigDdhSessArm runAt2; simp only [Comp.size, compRename_size, exprRename_size, Expr.size, Expr.v0, Expr.v1, Expr.v2]; omega

theorem liftSigDdhNoFgArm_queries_le
    (arm : Comp pqxdhOps lcSigIface [stTy, qPayTy] (.prod keyIndRespTy stTy))
    (w : lcSigIface.Tag → Nat) (w' : pqSigAndDdhIface.Tag → Nat)
    (hw : ∀ {Γ} (g : lcSigIface.Tag) (e : Expr pqAtomicOps Γ (embedTy (lcSigIface.dom g))),
      (tlSigDdhKeyInd.mapQuery g e).queries w' (fun _ => 0) ≤ w g) :
    (liftSigDdhNoFgArm S payE arm).queries w' samplerZeroQueryWeight ≤ arm.queries w lcZeroWS := by
  unfold liftSigDdhNoFgArm runAt2
  simp only [Comp.queries, compRename_queries, Nat.zero_add, Nat.add_zero, samplerZeroQueryWeight_eq]
  exact mapComp_queries_le tlSigDdhKeyInd w lcZeroWS w' hw arm

theorem liftSigDdhSessArm_queries_le
    (arm : Comp pqxdhOps lcSigIface [.prod stTy fgSessCtrTy, qPayTy]
      (.prod keyIndRespTy (.prod stTy fgSessCtrTy)))
    (w : lcSigIface.Tag → Nat) (w' : pqSigAndDdhIface.Tag → Nat)
    (hw : ∀ {Γ} (g : lcSigIface.Tag) (e : Expr pqAtomicOps Γ (embedTy (lcSigIface.dom g))),
      (tlSigDdhKeyInd.mapQuery g e).queries w' (fun _ => 0) ≤ w g) :
    (liftSigDdhSessArm S payE arm).queries w' samplerZeroQueryWeight ≤ arm.queries w lcZeroWS := by
  unfold liftSigDdhSessArm runAt2
  simp only [Comp.queries, compRename_queries, Nat.zero_add, Nat.add_zero, samplerZeroQueryWeight_eq]
  exact mapComp_queries_le tlSigDdhKeyInd w lcZeroWS w' hw arm

theorem liftSigDdhNoFgArm_primUB_le
    (arm : Comp pqxdhOps lcSigIface [stTy, qPayTy] (.prod keyIndRespTy stTy)) :
    (liftSigDdhNoFgArm S payE arm).queries chalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      arm.queriesUB lcPrimW lcZeroWS :=
  (liftSigDdhNoFgArm_queries_le S payE arm lcPrimW chalIfacePrimQueryWeight tlSigDdhKeyInd_primW).trans
    (Comp.queries_le_queriesUB lcPrimW lcZeroWS arm)

theorem liftSigDdhSessArm_primUB_le
    (arm : Comp pqxdhOps lcSigIface [.prod stTy fgSessCtrTy, qPayTy]
      (.prod keyIndRespTy (.prod stTy fgSessCtrTy))) :
    (liftSigDdhSessArm S payE arm).queries chalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      arm.queriesUB lcPrimW lcZeroWS :=
  (liftSigDdhSessArm_queries_le S payE arm lcPrimW chalIfacePrimQueryWeight tlSigDdhKeyInd_primW).trans
    (Comp.queries_le_queriesUB lcPrimW lcZeroWS arm)

end LiftArmHelpers

theorem gPrim_sBool_queries_wsZero {Δ : List PT} (w : pqGapDhIface.Tag → ℕ) :
    (gPrim (Γ := Δ) sBool).queries w wsZero = 0 := rfl

theorem liftGdhComp_primUB :
    ∀ {Γ : List PT} {t : PT} (c : Comp pqxdhOps pqGapDhIface Γ t),
      (liftGdhComp c).queriesUB lcPrimW lcZeroWS = c.queriesUB wPrimGdh wsZero := by
  intro Γ t c
  induction c with
  | query q _ => rcases q with _ | ⟨⟩ <;> rfl
  | sample _ _ => rfl
  | _ => simp_all [liftGdhComp, Comp.queriesUB]

theorem sigChalQ_dsl_primUB (m : ℕ+) {Γ : List PT} (msg : Expr pqxdhOps Γ (B m)) :
    (sigChalQ_dsl m msg).queriesUB lcPrimW lcZeroWS = 0 := rfl

theorem loc_wrapBase2_primUB {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (pa : Var Γ₁ params2Ty) (sm : Var Γ₂ simTy)
    (c : Comp pqxdhOps pqPrimIface Δ (.prod keyIndRespTy keyIndStateTy)) :
    (wrapBase2 pa sm c).queriesUB wPrimGdh wsZero = c.queriesUB wPrimBase wsZeroBase := by
  simp [wrapBase2, bindV_queriesUB, gPrim_queriesUB_wPrimGdh, Comp.queriesUB]

theorem loc_wrapSim2_primUB {Γ₁ Δ : List PT} [Ext Γ₁ Δ]
    (pa : Var Γ₁ params2Ty) (c : Comp pqxdhOps pqGapDhIface Δ (.prod keyIndRespTy simTy)) :
    (wrapSim2 pa c).queriesUB wPrimGdh wsZero = c.queriesUB wPrimGdh wsZero := by
  simp [wrapSim2, bindV_queriesUB, Comp.queriesUB]

theorem fgPatchShadowC_primUB (kFg : Nat) {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (pos1 : Var Γ₁ fgPosTy) (pos2 : Var Γ₂ fgPosTy) (pos3 : Var Γ₃ fgPosTy)
    (pos4? : Var Γ₄ (.opt fgPosTy)) (ss : Var Γ₅ (B 32))
    (fgL : Expr pqxdhOps Δ (.list fgPatchEntryTy))
    (fgSess : Expr pqxdhOps Δ (.list seqFgEntryTy)) (ctr : Expr pqxdhOps Δ .nat) :
    (fgPatchShadowC kFg pos1 pos2 pos3 pos4? ss fgL fgSess ctr).queriesUB wPrimGdh wsZero = 0 := by
  simp [fgPatchShadowC, letV_queriesUB, bindV_queriesUB, findMV_queriesUB, caseOptV_queriesUB,
    entryMatchesC_primUB, gPrim_queriesUB_wPrimGdh, sDrKey96_queriesUB, Comp.queriesUB]

theorem fgPatchShadowC_chal (kFg : Nat) {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (pos1 : Var Γ₁ fgPosTy) (pos2 : Var Γ₂ fgPosTy) (pos3 : Var Γ₃ fgPosTy)
    (pos4? : Var Γ₄ (.opt fgPosTy)) (ss : Var Γ₅ (B 32))
    (fgL : Expr pqxdhOps Δ (.list fgPatchEntryTy))
    (fgSess : Expr pqxdhOps Δ (.list seqFgEntryTy)) (ctr : Expr pqxdhOps Δ .nat) :
    (fgPatchShadowC kFg pos1 pos2 pos3 pos4? ss fgL fgSess ctr).queries wDdhGdh wsZero = 4 * kFg := by
  simp [fgPatchShadowC, letV_queries, bindV_queries, findMV_queries, caseOptV_queries,
    entryMatchesC_chal, gPrim_queries_wDdhGdh, Comp.queries]; omega

theorem liftGdhAtomic_sig_zero {Γ : List PT} {t : PT} (c : Comp pqxdhOps pqGapDhIface Γ t) :
    (liftGdhAtomic gdhLift1Key c).queries chalIfaceSigQueryWeight samplerZeroQueryWeight = 0 := by
  refine Nat.eq_zero_of_le_zero ?_; unfold liftGdhAtomic; rw [samplerZeroQueryWeight_eq]
  exact (mapComp_queries_le tlSigDdhKeyInd lcSigW lcZeroWS chalIfaceSigQueryWeight
    tlSigDdhKeyInd_sigW (liftGdhComp c)).trans (by rw [liftGdhComp_queries_sig])

theorem liftGdhAtomic_ddh_le {Γ : List PT} {t : PT} (c : Comp pqxdhOps pqGapDhIface Γ t) :
    (liftGdhAtomic gdhLift1Key c).queries chalIfaceDdhQueryWeight samplerZeroQueryWeight ≤
      c.queries wDdhGdh wsZero := by
  unfold liftGdhAtomic; rw [samplerZeroQueryWeight_eq]
  exact (mapComp_queries_le tlSigDdhKeyInd lcDdhW lcZeroWS chalIfaceDdhQueryWeight
    tlSigDdhKeyInd_ddhW (liftGdhComp c)).trans (by rw [liftGdhComp_queries_ddh])

theorem liftGdhAtomic_primUB_le {Γ : List PT} {t : PT} (c : Comp pqxdhOps pqGapDhIface Γ t) :
    (liftGdhAtomic gdhLift1Key c).queries chalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      c.queriesUB wPrimGdh wsZero := by
  unfold liftGdhAtomic; rw [samplerZeroQueryWeight_eq]
  exact (mapComp_queries_le tlSigDdhKeyInd lcPrimW lcZeroWS chalIfacePrimQueryWeight
    tlSigDdhKeyInd_primW (liftGdhComp c)).trans
    ((liftGdhComp_queries_prim c).le.trans (Comp.queries_le_queriesUB wPrimGdh wsZero c))

/-! ## Shared `roParsedShadowAtomicC` / RO-arm query bounds -/

private theorem roParsedShadowAtomicC_queries_le (f : KeyIndKFuels)
    (w : pqSigAndDdhIface.Tag → Nat) (B160 B192 BScan : Nat)
    (hDr : (liftGdhAtomic gdhLift1Key (gPrim (sDrKey96 (Γ := [])))).queries w samplerZeroQueryWeight = 0)
    (h160 : (liftGdhAtomic gdhLift1Key (roParsedPrePos160C (Γ := [B 192]) (Δ := [B 192]) .zero)).queries w
      samplerZeroQueryWeight ≤ B160)
    (h192 : (liftGdhAtomic gdhLift1Key (roParsedPrePos192C (Γ := [B 192]) (Δ := [B 192]) .zero)).queries w
      samplerZeroQueryWeight ≤ B192)
    (hScan : (liftGdhAtomic gdhLift1Key (fgSessScanPackC f.kOn)).queries w samplerZeroQueryWeight ≤ BScan) :
    (roParsedShadowAtomicC gdhLift1Key f).queries w samplerZeroQueryWeight ≤ max B160 B192 + BScan := by
  unfold roParsedShadowAtomicC roRawFallbackShadowAtomicC roParsedPostPosShadowAtomicC sampleDrKey96LiftC
  simp only [runAt1, runAt3, runAt4, Comp.queries, compRename_queries,
    avlSearchB192C_queries, avlInsertAtPathC_queries, hDr]; omega

theorem roParsedShadowAtomicC_sigQueries (f : KeyIndKFuels) :
    (roParsedShadowAtomicC gdhLift1Key f).queries chalIfaceSigQueryWeight samplerZeroQueryWeight = 0 :=
  Nat.eq_zero_of_le_zero (roParsedShadowAtomicC_queries_le f _ 0 0 0 rfl
    (liftGdhAtomic_sig_zero _).le (liftGdhAtomic_sig_zero _).le (liftGdhAtomic_sig_zero _).le)

theorem roParsedShadowAtomicC_ddhQueries_le (f : KeyIndKFuels) :
    (roParsedShadowAtomicC gdhLift1Key f).queries chalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 4 * f.kOn :=
  (roParsedShadowAtomicC_queries_le f _ 0 0 (4 * f.kOn) rfl
    ((liftGdhAtomic_ddh_le _).trans (by simp [roParsedPrePos160C, bindV_queries, letV_queries, mkSecretPosC_chal, Comp.queries]))
    ((liftGdhAtomic_ddh_le _).trans (by simp [roParsedPrePos192C, bindV_queries, letV_queries, mkSecretPosC_chal, Comp.queries]))
    ((liftGdhAtomic_ddh_le _).trans (by simp [fgSessScanPackC, fgSessScanC, sessScanMinPredC, letV_queries, findMV_queries, entryMatchesC_chal, Comp.queries]; omega))).trans (by omega)

theorem roParsedShadowAtomicC_primQueries_le (f : KeyIndKFuels) :
    (roParsedShadowAtomicC gdhLift1Key f).queries chalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 4 :=
  (roParsedShadowAtomicC_queries_le f _ 3 4 0 rfl
    ((liftGdhAtomic_primUB_le _).trans (by simp [roParsedPrePos160C, letV_queriesUB, bindV_queriesUB, mkSecretPosC_primUB, Comp.queriesUB]))
    ((liftGdhAtomic_primUB_le _).trans (by simp [roParsedPrePos192C, letV_queriesUB, bindV_queriesUB, mkSecretPosC_primUB, Comp.queriesUB]))
    ((liftGdhAtomic_primUB_le _).trans (by simp [fgSessScanPackC, fgSessScanC, sessScanMinPredC, letV_queriesUB, findMV_queriesUB, entryMatchesC_primUB, Comp.queriesUB]))).trans (by omega)

theorem gdhKindRoArm_sigQueries (S : Setup) (f : KeyIndKFuels) :
    (gdhKindRoArm S f).queries chalIfaceSigQueryWeight samplerZeroQueryWeight = 0 := by
  have := roParsedShadowAtomicC_sigQueries f; unfold gdhKindRoArm runAt2; simp only [Comp.queries, compRename_queries]; omega

theorem sigKindRoArm_sigQueries (S : Setup) (f : KeyIndKFuels) :
    (sigKindRoArm S f).queries chalIfaceSigQueryWeight samplerZeroQueryWeight = 0 := by
  have := roParsedShadowAtomicC_sigQueries f; unfold sigKindRoArm runAt2; simp only [Comp.queries, compRename_queries]; omega

theorem gdhKindRoArm_ddhQueries_le (S : Setup) (f : KeyIndKFuels) :
    (gdhKindRoArm S f).queries chalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 4 * f.kOn := by
  have := roParsedShadowAtomicC_ddhQueries_le f; unfold gdhKindRoArm runAt2; simp only [Comp.queries, compRename_queries]; omega

theorem sigKindRoArm_ddhQueries_le (S : Setup) (f : KeyIndKFuels) :
    (sigKindRoArm S f).queries chalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 4 * f.kOn := by
  have := roParsedShadowAtomicC_ddhQueries_le f; unfold sigKindRoArm runAt2; simp only [Comp.queries, compRename_queries]; omega

theorem gdhKindRoArm_primQueries_le (S : Setup) (f : KeyIndKFuels) :
    (gdhKindRoArm S f).queries chalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 4 := by
  have := roParsedShadowAtomicC_primQueries_le f; unfold gdhKindRoArm runAt2; simp only [Comp.queries, compRename_queries]; omega

theorem sigKindRoArm_primQueries_le (S : Setup) (f : KeyIndKFuels) :
    (sigKindRoArm S f).queries chalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 4 := by
  have := roParsedShadowAtomicC_primQueries_le f; unfold sigKindRoArm runAt2; simp only [Comp.queries, compRename_queries]; omega

/-! ## Shared `GapDh` / `Sig` init & non-FG leg helpers -/

theorem act_bernoulliRatioGdhC_cost_le {Δ : List PT} (A B : Nat) :
    (bernoulliRatioGdhC (Δ := Δ) A B).cost ≤ 3 * bits (A + B) + 25 := by
  refine (bernoulliRatioGdhC (Δ := Δ) A B).cost_le_costUB.trans ?_
  unfold bernoulliRatioGdhC; split_ifs
  · simp [Comp.costUB, Expr.costUB]
  · simp [Comp.costUB, Expr.costUB]
  all_goals
    have := _root_.ReductionDsl.bits_mono (Nat.le_add_right A B)
    have := _root_.ReductionDsl.bits_mono (Nat.le_add_left B A)
    simp only [bindV_costUB, gPrim_costUB, sIndex_costUB, v_costUB, Comp.costUB, Expr.costUB, bits_1]; omega

theorem act_chooseArm2C_cost_le {Γ₁ Δ : List PT} [Ext Γ₁ Δ] {τ : PT} (w1 w2 : Nat)
    (c1 c2 : ∀ {Δ' : List PT} [Ext Γ₁ Δ'], Comp pqxdhOps pqGapDhIface Δ' τ) (B : Nat)
    (hc1 : ∀ {Δ' : List PT} [Ext Γ₁ Δ'], (c1 (Δ' := Δ')).cost ≤ B)
    (hc2 : ∀ {Δ' : List PT} [Ext Γ₁ Δ'], (c2 (Δ' := Δ')).cost ≤ B) :
    (chooseArm2C (Γ₁ := Γ₁) (Δ := Δ) w1 w2 c1 c2).cost ≤ 3 * bits (w1 + w2) + B + 30 := by
  unfold chooseArm2C; split_ifs
  · exact (hc2 (Δ' := Δ)).trans (by omega)
  · exact (hc1 (Δ' := Δ)).trans (by omega)
  · have := act_bernoulliRatioGdhC_cost_le (Δ := Δ) w1 w2
    have := hc1 (Δ' := .bool :: Δ); have := hc2 (Δ' := .bool :: Δ)
    simp only [bindV, v, Comp.cost, Expr.cost]; omega

set_option linter.unusedSimpArgs false in
theorem initParams1KeyKindC_cost_le_split (S : Setup) (b : QueryBudget)
    {Γ₁ Δ : List PT} [Ext Γ₁ Δ] (uv : Var Γ₁ (.prod (B 32) (B 32))) :
    (initParams1KeyKindC S b (Δ := Δ) uv).cost ≤
      20 * Nat.log 2 S.N_dh + 4 * bits (min b.q_on b.q_total + 1) + 200 := by
  have hd : S.N_dh = S.N_id + S.N_spk_tot + S.N_opk_tot + S.N_send_tot := rfl
  have hd2 : S.N_send_tot = S.N_send_opk_tot + S.N_send_no_opk_tot := rfl
  have hId : activeIdCount S b.q_on ≤ S.N_id := Nat.min_le_right _ _
  have hSpk : activeSpkCount S b.q_on ≤ S.N_spk_tot := Nat.min_le_right _ _
  have hOpk : activeOpkCount S b.q_on ≤ S.N_opk_tot := Nat.min_le_right _ _
  have hSend : activeSendCount S b.q_on ≤ S.N_send_tot := Nat.min_le_right _ _
  have hSendO : activeSendOpkCount S b.q_on ≤ S.N_send_opk_tot := Nat.min_le_right _ _
  have bId := bits_le_log_dh_succ (S := S) (by omega : activeIdCount S b.q_on ≤ S.N_dh)
  have bSpk := bits_le_log_dh_succ (S := S) (by omega : activeSpkCount S b.q_on ≤ S.N_dh)
  have bOpk := bits_le_log_dh_succ (S := S) (by omega : activeOpkCount S b.q_on ≤ S.N_dh)
  have bSend := bits_le_log_dh_succ (S := S) (by omega : activeSendCount S b.q_on ≤ S.N_dh)
  have bSendO := bits_le_log_dh_succ (S := S) (by omega : activeSendOpkCount S b.q_on ≤ S.N_dh)
  have bUnr := bits_keyIndSentinel_le_split S b
  have hmA := Nat.mul_le_mul hId hSpk; have hmC := Nat.mul_le_mul hSend hSpk
  have hmB := Nat.mul_le_mul hSend hId; have hmD := Nat.mul_le_mul hSendO hOpk
  have hSumSq : S.N_id * S.N_spk_tot + S.N_send_tot * S.N_spk_tot +
      S.N_send_tot * S.N_id + S.N_send_opk_tot * S.N_opk_tot ≤ S.N_dh * S.N_dh := by nlinarith
  have bAC := bits_le_two_log_dh_succ (S := S) (by omega :
    activeIdCount S b.q_on * activeSpkCount S b.q_on + activeSendCount S b.q_on * activeSpkCount S b.q_on ≤ S.N_dh * S.N_dh)
  have bBD := bits_le_two_log_dh_succ (S := S) (by omega :
    activeSendCount S b.q_on * activeIdCount S b.q_on + activeSendOpkCount S b.q_on * activeOpkCount S b.q_on ≤ S.N_dh * S.N_dh)
  have bAll := bits_le_two_log_dh_succ (S := S) (by omega :
    (activeIdCount S b.q_on * activeSpkCount S b.q_on + activeSendCount S b.q_on * activeSpkCount S b.q_on) +
    (activeSendCount S b.q_on * activeIdCount S b.q_on + activeSendOpkCount S b.q_on * activeOpkCount S b.q_on) ≤ S.N_dh * S.N_dh)
  let Bleaf := 4 * Nat.log 2 S.N_dh + 2 * bits (min b.q_on b.q_total + 1) + 80
  unfold initParams1KeyKindC; dsimp only
  by_cases h0 : fgActiveTotalIndexCount S b.q_on = 0
  · simp only [h0, ↓reduceIte]
    exact (Comp.cost_le_costUB _).trans (by simp only [paMk, v_costUB, Comp.costUB, Expr.costUB, bits_0]; omega)
  · simp only [h0, ↓reduceIte]
    let Bmid := 10 * Nat.log 2 S.N_dh + 2 * bits (min b.q_on b.q_total + 1) + 116
    refine (act_chooseArm2C_cost_le (Γ₁ := Γ₁) (Δ := Δ) _ _ _ _ Bmid ?_ ?_).trans (by dsimp [Bmid]; omega) <;>
    · intro Δ' _
      refine (act_chooseArm2C_cost_le (Γ₁ := Γ₁) (Δ := Δ') _ _ _ _ Bleaf ?_ ?_).trans
        (by dsimp [Bleaf, Bmid]; omega) <;>
      · intro Δ'' _
        refine (Comp.cost_le_costUB _).trans ?_
        split_ifs <;>
          (simp only [paMk, bindV_costUB, gPrim_costUB, sIndex_costUB, v_costUB, Comp.costUB,
            Expr.costUB, bits_0, bits_1, bits_2, bits_3]; dsimp [Bleaf]; omega)

theorem gdh1KeyKindBaseInit_cost_le_split (S : Setup) (b : QueryBudget) :
    (gdh1KeyKindBaseInit S b).cost ≤
      21 * Nat.log 2 S.N_dh + 4 * bits (min b.q_on b.q_total + 1) + 260 := by
  have hP := initParams1KeyKindC_cost_le_split S b
    (Γ₁ := .prod (B 32) (B 32) :: [.prod (B 32) (B 32)])
    (Δ := .prod (B 32) (B 32) :: [.prod (B 32) (B 32)]) .zero
  have hd : S.N_dh = S.N_id + S.N_spk_tot + S.N_opk_tot + S.N_send_tot := rfl
  have bSb := bits_le_log_dh_succ (S := S)
    (Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (Nat.min_le_left _ _) (by omega)) : activeSigBudget S b ≤ S.N_dh)
  have hsB : (gPrim (sBool (Γ := paramsTy :: .prod (B 32) (B 32) :: [.prod (B 32) (B 32)]))).cost ≤ 4 :=
    (Comp.cost_le_costUB _).trans (by simp [sBool_costUB])
  unfold gdh1KeyKindBaseInit
  simp only [letV, bindV, liftGdhComp_cost, emptySimE, smMk, emptyStE, stMk, v, Comp.cost, Expr.cost, bits_0]; omega

theorem gdh1KeyKindInitC_cost_le_split (S : Setup) (b : QueryBudget) :
    (gdh1KeyKindInitC S b).cost ≤
      63 * Nat.log 2 S.N_dh + 12 * bits (min b.q_on b.q_total + 1) + 2000 := by
  have := gdh1KeyKindBaseInit_cost_le_split S b
  have := mapComp_cost_eleven_mul_le tlSigDdhKeyInd (gdh1KeyKindBaseInit S b)
  have hTail : (Expr.pair (Expr.fst (Expr.var
      (Γ := [embedTy (.prod .unit gdh1KeyActiveStateTy), .prod (PB 32) (PB 32)]) .zero))
      (Expr.pair (Expr.snd (Expr.var .zero)) emptyFgShadowE)).cost ≤ 1200 := by decide
  unfold gdh1KeyKindInitC; simp only [Comp.cost]; omega

theorem act_bernoulliRatioGdhC_queries_zero {Δ : List PT} (w : pqGapDhIface.Tag → ℕ) (A B : Nat) :
    (bernoulliRatioGdhC (Δ := Δ) A B).queries w wsZero = 0 := by
  unfold bernoulliRatioGdhC; split_ifs <;> simp [bindV, gPrim, liftBase, sIndex, wsZero, Comp.queries]

theorem act_chooseArm2C_queries_zero {Γ₁ Δ : List PT} [Ext Γ₁ Δ] {τ : PT}
    (w : pqGapDhIface.Tag → ℕ) (w1 w2 : Nat)
    (c1 c2 : ∀ {Δ' : List PT} [Ext Γ₁ Δ'], Comp pqxdhOps pqGapDhIface Δ' τ)
    (hc1 : ∀ {Δ' : List PT} [Ext Γ₁ Δ'], (c1 (Δ' := Δ')).queries w wsZero = 0)
    (hc2 : ∀ {Δ' : List PT} [Ext Γ₁ Δ'], (c2 (Δ' := Δ')).queries w wsZero = 0) :
    (chooseArm2C (Γ₁ := Γ₁) (Δ := Δ) w1 w2 c1 c2).queries w wsZero = 0 := by
  unfold chooseArm2C; split_ifs
  · exact hc2
  · exact hc1
  · simp [bindV, act_bernoulliRatioGdhC_queries_zero, hc1, hc2, Comp.queries]

theorem initParams1KeyKindC_queries_zero (S : Setup) (b : QueryBudget)
    {Γ₁ Δ : List PT} [Ext Γ₁ Δ] (uv : Var Γ₁ (.prod (B 32) (B 32))) (w : pqGapDhIface.Tag → ℕ) :
    (initParams1KeyKindC S b (Δ := Δ) uv).queries w wsZero = 0 := by
  unfold initParams1KeyKindC; dsimp only; split
  · rfl
  · refine act_chooseArm2C_queries_zero w _ _ _ _ ?_ ?_ <;>
      (intro _ _; refine act_chooseArm2C_queries_zero w _ _ _ _ ?_ ?_ <;>
        (intro _ _; simp only [bindV, gPrim, liftBase, sIndex]
         split_ifs <;> simp [wsZero, Comp.queries]))

private theorem s1Prim_costUB_loc {Γ : List PT} {t : PT} (c : Comp pqxdhOps pqPrimIface Γ t) :
    (s1Prim c).costUB = c.costUB := by
  unfold s1Prim
  induction c with
  | query _ _ => simp [liftBase, Comp.costUB, pqChalIface, pqPrimIface, _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface]
  | sample _ _ => rfl
  | _ => simp_all [liftBase, Comp.costUB]

theorem sig1KeyKindBaseInit_cost_le_split (S : Setup) (b : QueryBudget) :
    (sig1KeyKindBaseInit S b).cost ≤
      2 * Nat.log 2 S.N_dh + bits (min b.q_on b.q_total + 1) + 80 := by
  refine (sig1KeyKindBaseInit S b).cost_le_costUB.trans ?_
  have hd : S.N_dh = S.N_id + S.N_spk_tot + S.N_opk_tot + S.N_send_tot := rfl
  have h1 : activeIdCount S b.q_on ≤ S.N_dh := (Nat.min_le_right _ _).trans (by omega)
  have h2 : activeSigBudget S b ≤ S.N_dh := (Nat.min_le_right _ _).trans ((Nat.min_le_left _ _).trans (by omega))
  have b1 := bits_le_log_dh_succ h1
  have b2 := bits_le_log_dh_succ h2
  have b3 := bits_keyIndSentinel_le_split S b
  unfold sig1KeyKindBaseInit
  by_cases h0 : activeIdCount S b.q_on = 0 <;>
    (simp only [h0, ↓reduceIte, s1Mk, emptySimE, smMk, emptyStE, stMk, bindV_costUB,
      s1Prim_costUB_loc, sIndex_costUB, sBool_costUB, v_costUB, Comp.costUB, Expr.costUB, bits_0]; omega)

theorem sig1KeyKindInitC_cost_le_split (S : Setup) (b : QueryBudget) :
    (sig1KeyKindInitC S b).cost ≤
      22 * Nat.log 2 S.N_dh + 11 * bits (min b.q_on b.q_total + 1) + 2900 := by
  have := sig1KeyKindBaseInit_cost_le_split S b
  have := mapComp_cost_eleven_mul_le tlSigDdhKeyInd (sig1KeyKindBaseInit S b)
  have hTail : (Expr.pair (Expr.fst (Expr.var (Γ := [embedTy (.prod .unit sig1KeyActiveStTy), PB 32]) .zero))
      (Expr.pair (Expr.snd (Expr.var .zero)) emptyFgShadowE)).cost ≤ 2000 := by decide
  unfold sig1KeyKindInitC; simp only [Comp.cost]; omega

theorem sig1KeyKindFinishC_cost_le : sig1KeyKindFinishC.cost ≤ 10000 := by decide

set_option linter.unusedSimpArgs false in
theorem gdhWrapDelegNoFgLeg_atomic_cost_le {qPayTy : PT}
    (gdhBody : Var [params2Ty, paramsTy, gdh1KeyStateTy, gdh1KeyActiveStateTy, qPayTy] params2Ty →
      Var [simTy, params2Ty, paramsTy, gdh1KeyStateTy, gdh1KeyActiveStateTy, qPayTy] simTy →
      Var [keyIndStateTy, simTy, params2Ty, paramsTy, gdh1KeyStateTy, gdh1KeyActiveStateTy, qPayTy] keyIndStateTy →
      Var [gdh1KeyActiveStateTy, qPayTy] qPayTy →
      Comp pqxdhOps pqGapDhIface
        [keyIndStateTy, simTy, params2Ty, paramsTy, gdh1KeyStateTy, gdh1KeyActiveStateTy, qPayTy]
        (.prod keyIndRespTy gdhState2Ty)) :
    (mapComp tlSigDdhKeyInd (gdhWrapDelegNoFgLeg gdhBody)).cost ≤
      3 * (gdhBody .zero .zero .zero (.succ .zero)).costUB + 200 := by
  apply Nat.le_trans
  · dsimp only [gdhWrapDelegNoFgLeg]
    iterate 5 apply letV_sigDdh_cost_le
    exact bindV_sigDdh_cost_le _ _ (mapComp_liftGdhComp_cost_le_three_costUB _) (ret_sigDdh_cost_le _)
  · simp only [pa2Mk, paU, paV, paUp, paOpkMode, smBase_costUB, v_costUB, Expr.costUB, bits_1]; omega

set_option linter.unusedSimpArgs false in
theorem gdhNoFgLegs_common_cost_le (K : Nat) :
    (mapComp tlSigDdhKeyInd (gdhKindInitPrinLeg K)).cost ≤ 12000 * K + 20000 ∧
    (mapComp tlSigDdhKeyInd (gdhKindGenOpkLeg K)).cost ≤ 12000 * K + 20000 ∧
    (mapComp tlSigDdhKeyInd (gdhWrapDelegNoFgLeg fun pa sm bSt u => wrapBase2 pa sm (corruptB K bSt u))).cost ≤
        12000 * K + 20000 ∧
    (mapComp tlSigDdhKeyInd (gdhWrapDelegNoFgLeg fun pa sm bSt sid => wrapBase2 pa sm (testB K bSt sid))).cost ≤
        12000 * K + 20000 ∧
    (mapComp tlSigDdhKeyInd (gdhWrapDelegNoFgLeg fun pa sm bSt sid => wrapBase2 pa sm (revealB K bSt sid))).cost ≤
        12000 * K + 20000 ∧
    (mapComp tlSigDdhKeyInd (gdhWrapDelegNoFgLeg fun pa sm bSt sk => wrapSim2 pa (registerGdhB sm bSt sk))).cost ≤
        12000 * K + 20000 ∧
    (mapComp tlSigDdhKeyInd (gdhWrapDelegNoFgLeg fun pa sm bSt x => wrapBase2 pa sm (revealSpkB K bSt x))).cost ≤
        12000 * K + 20000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (mapComp_sigDdh_cost_le_eleven_costUB _).trans ?_
    simp only [gdhKindInitPrinLeg, initPrin1KeyActiveGdhB, paPrinFlag, paPrinIdx, paUp, smUpd, smMk,
      smBase_costUB, smFgL_costUB, smRaw_costUB, smLog_costUB, smPows_costUB,
      stPrin, stUpd, stMk, peMk, rNone_costUB, rInitPrin_costUB, natEq, letV_costUB, bindV_costUB,
      liftGdhComp_costUB, gPrim_costUB, sBytes32_costUB, qX25519Base_costUB, eAny_costUB, litB_costUB,
      v_costUB, Comp.costUB, Expr.costUB, List.length_nil, PNat.val_ofNat]; omega
  · refine (mapComp_sigDdh_cost_le_eleven_costUB _).trans ?_
    simp only [gdhKindGenOpkLeg, genOpkActiveGdhB, paOpkMode, paOpkIdx, paV, smUpd, smMk,
      smBase_costUB, smFgL_costUB, smRaw_costUB, smLog_costUB, smPows_costUB,
      stOpks, stUpd, stMk, oeMk, rNone_costUB, rPk_costUB, nat3Eq, nat2Eq, natEq, letV_costUB, bindV_costUB,
      liftGdhComp_costUB, gPrim_costUB, sBytes32_costUB, qX25519Base_costUB, eAny_costUB, litB_costUB,
      v_costUB, Comp.costUB, Expr.costUB, List.length_nil, PNat.val_ofNat]; omega
  all_goals
    refine (gdhWrapDelegNoFgLeg_atomic_cost_le _).trans ?_
    simp only [wrapBase2, wrapSim2, corruptB, testB, revealB, registerGdhB, revealSpkB, freshE, rs,
      peUpd, peMk, sbUpd, sbMk, seUpd, seMk, reUpd, reMk, stUpd, stMk, smUpd, smMk,
      gPrim_costUB, smFgL_costUB, smRaw_costUB, smLog_costUB, smPows_costUB,
      rNone_costUB, rCorr_costUB, rDrKey_costUB, rPk_costUB, rSpkSk_costUB,
      bindV_costUB, caseOptV_costUB, eLet_costUB, eCaseOpt_costUB, eCaseSum_costUB, eFind_costUB, eMap_costUB,
      qX25519Base_costUB, qPow8_costUB, lenB_costUB, sidEq, eLet2, nat3Eq, nat2Eq, natEq,
      v_costUB, Comp.costUB, Expr.costUB, PNat.val_ofNat, bits_32]; omega

theorem sigProg_totalCost_le_of_bounds (S : Setup) (b : QueryBudget)
    {handle : Comp pqAtomicOps pqSigAndDdhIface [sig1KeyActiveKindStTy, (pqKeyIndCodec S).Q]
      (.prod (pqKeyIndCodec S).R sig1KeyActiveKindStTy)}
    (hHdl : handle.cost ≤
      22536 * b.q_total + 25100 * min b.q_total S.N_dh + 23100 * min b.q_total S.N_sess_tot + 102200 + 27) :
    (sig1KeyKindInitC S b).cost +
      b.q_total * max pqSigAndDdhIface.uCost (handle.cost + (pqKeyIndCodec S).codecCost) +
      sig1KeyKindFinishC.cost ≤ stepCostBudget S b := by
  have hInit : (sig1KeyKindInitC S b).cost ≤ 22 * Nat.log 2 S.N_dh + 11 * b.q_total + 2922 := by
    have := sig1KeyKindInitC_cost_le_split S b
    have : bits (min b.q_on b.q_total + 1) ≤ b.q_total + 2 :=
      (bits_le_succ_self _).trans (by have := Nat.min_le_right b.q_on b.q_total; omega)
    omega
  exact (Nat.add_le_add (Nat.add_le_add hInit (Nat.mul_le_mul_left b.q_total (max_uCost_codecCost_le S hHdl)))
      sig1KeyKindFinishC_cost_le).trans
    ((total_budget_arith b.q_total (min b.q_total S.N_dh) (min b.q_total S.N_sess_tot)
      (Nat.log 2 S.N_dh) (Nat.log 2 S.N_sess_tot)).trans
      (_root_.SignalPqxdh.Security.le_stepCostBudget_of_lead_le
        _root_.SignalPqxdh.Security.two_pow_16_le_stepCostLead S b))

theorem gdhProg_totalCost_le_of_bounds (S : Setup) (b : QueryBudget)
    {handle : Comp pqAtomicOps pqSigAndDdhIface [gdh1KeyActiveKindStateTy, (pqKeyIndCodec S).Q]
      (.prod (pqKeyIndCodec S).R gdh1KeyActiveKindStateTy)}
    {finish : Comp pqAtomicOps pqSigAndDdhIface [gdh1KeyActiveKindStateTy, .bool] (PB 32)}
    (hHdl : handle.cost ≤
      15000 * b.q_total + 25500 * min b.q_total S.N_dh + 23500 * min b.q_total S.N_sess_tot + 102000 + 27)
    (hFin0 : finish.cost ≤
      207 * (min (keyIndKFuelsOfBudget S b).kOn S.N_dh) ^ 2 +
        207 * (keyIndKFuelsOfBudget S b).kOn * min (keyIndKFuelsOfBudget S b).kOn S.N_dh +
        198 * min (keyIndKFuelsOfBudget S b).kOn S.N_dh *
          min (keyIndKFuelsOfBudget S b).kOn S.N_sess_tot +
        1269 * min (keyIndKFuelsOfBudget S b).kOn S.N_dh +
        789 * min (keyIndKFuelsOfBudget S b).kOn S.N_sess_tot +
        6396 * (keyIndKFuelsOfBudget S b).kOff + 1255) :
    (gdh1KeyKindInitC S b).cost +
      b.q_total * max pqSigAndDdhIface.uCost (handle.cost + (pqKeyIndCodec S).codecCost) +
      finish.cost ≤ stepCostBudget S b := by
  let q := b.q_total; let M_dh := min q S.N_dh; let M_sess := min q S.N_sess_tot
  let logDh := Nat.log 2 S.N_dh; let logSess := Nat.log 2 S.N_sess_tot
  let f := keyIndKFuelsOfBudget S b
  let B := 15000 * q + 25500 * M_dh + 23500 * M_sess + 102000
  have hkOn : f.kOn ≤ q := Nat.min_le_right _ _
  have hkOff : f.kOff ≤ q := Nat.min_le_right _ _
  have hmDh : min f.kOn S.N_dh ≤ M_dh := le_min ((Nat.min_le_left _ _).trans hkOn) (Nat.min_le_right _ _)
  have hmSess : min f.kOn S.N_sess_tot ≤ M_sess := le_min ((Nat.min_le_left _ _).trans hkOn) (Nat.min_le_right _ _)
  have hbOn1 : bits (min b.q_on q + 1) ≤ q + 2 :=
    (bits_le_succ_self _).trans (by linarith [Nat.min_le_right b.q_on q])
  have hMax : max pqSigAndDdhIface.uCost (handle.cost + (pqKeyIndCodec S).codecCost) ≤ B + 91 :=
    (max_uCost_codecCost_le S hHdl).trans (by dsimp only [B, q, M_dh, M_sess]; omega)
  have hInit : (gdh1KeyKindInitC S b).cost ≤ 63 * logDh + 12 * q + 2024 :=
    (gdh1KeyKindInitC_cost_le_split S b).trans (by dsimp only [q, logDh]; linarith)
  have hFin : finish.cost ≤
      207 * M_dh ^ 2 + 207 * q * M_dh + 198 * M_dh * M_sess +
        1269 * M_dh + 789 * M_sess + 6396 * q + 1255 := by
    have := Nat.pow_le_pow_left hmDh 2; have := Nat.mul_le_mul hkOn hmDh; have := Nat.mul_le_mul hmDh hmSess
    change finish.cost ≤ 207 * (min f.kOn S.N_dh) ^ 2 + 207 * f.kOn * min f.kOn S.N_dh +
      198 * min f.kOn S.N_dh * min f.kOn S.N_sess_tot + 1269 * min f.kOn S.N_dh +
      789 * min f.kOn S.N_sess_tot + 6396 * f.kOff + 1255 at hFin0
    linarith
  refine (Nat.add_le_add (Nat.add_le_add hInit (Nat.mul_le_mul_left q hMax)) hFin).trans
    (le_trans ?_ (_root_.SignalPqxdh.Security.le_stepCostBudget_of_lead_le
      _root_.SignalPqxdh.Security.two_pow_16_le_stepCostLead S b))
  dsimp only [q, M_dh, M_sess, logDh, logSess, B]
  exact Nat.le.intro (k :=
    50536 * q ^ 2 + 22573 * q + 62257 + 7061 * q * M_dh + 31499 * M_dh +
    9268 * q * M_sess + 31979 * M_sess + 1024 * q * logDh + 961 * logDh +
    1024 * q * logSess + 1024 * logSess + 1841 * M_dh ^ 2 + 58 * M_dh * M_sess) (by ring)

end SigDdhHelpers

/-! ## Shared lift and `roParsedShadowAtomicC` AST-size helpers -/

theorem liftBase_size_eq {C : ChallengerOracle} {Γ : List PT} {t : PT} (c : Comp pqxdhOps pqPrimIface Γ t) :
    (liftBase (C := C) c).size = c.size := by
  induction c with | query _ _ | sample _ _ => rfl | _ => simp_all [liftBase, Comp.size]

theorem liftGdhComp_size_eq {Γ : List PT} {t : PT} (c : Comp pqxdhOps pqGapDhIface Γ t) :
    (liftGdhComp c).size = c.size := by
  induction c with | query g _ => rcases g with _ | ⟨⟩ <;> rfl | sample _ _ => rfl | _ => simp_all [liftGdhComp, Comp.size]

theorem liftGdhToSigDdh_size_eq {Γ : List PT} {t : PT} (c : Comp pqxdhOps pqGapDhIface Γ t) :
    (liftGdhToSigDdh c).size = c.size := by
  induction c with | query g _ => rcases g with _ | ⟨⟩ <;> rfl | sample _ _ => rfl | _ => simp_all [liftGdhToSigDdh, Comp.size]

theorem liftBase_litSize_eq {C : ChallengerOracle} {Γ : List PT} {t : PT} (c : Comp pqxdhOps pqPrimIface Γ t) :
    compLitSize (liftBase (C := C) c) = compLitSize c := by
  induction c with | query _ _ | sample _ _ => rfl | _ => simp_all [liftBase, compLitSize]

theorem liftGdhComp_litSize_eq {Γ : List PT} {t : PT} (c : Comp pqxdhOps pqGapDhIface Γ t) :
    compLitSize (liftGdhComp c) = compLitSize c := by
  induction c with | query g _ => rcases g with _ | ⟨⟩ <;> rfl | sample _ _ => rfl | _ => simp_all [liftGdhComp, compLitSize]

theorem liftGdhToSigDdh_litSize_eq {Γ : List PT} {t : PT} (c : Comp pqxdhOps pqGapDhIface Γ t) :
    compLitSize (liftGdhToSigDdh c) = compLitSize c := by
  induction c with | query g _ => rcases g with _ | ⟨⟩ <;> rfl | sample _ _ => rfl | _ => simp_all [liftGdhToSigDdh, compLitSize]

section SessionSubcompSizes
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (
  partnerC chooseRespRandC chooseInitRandC finishAcceptGdhC findHonestC
  keyIndSessionEntryTy keyIndRespEntryTy accQTy principalEntryTy spkBundleEntryTy opkEntryTy drKeyTy
  getDBytes optBytesEq isSomeE qHdr qKJO qK qJ qO rAccFresh)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (
  letV_size bindV_size caseOptV_size findMV_size eLet_size eCaseOpt_size
  liftBase_size gPrim_size litB_size eqB_size v_size qPow8_size sDrKey96_size)

theorem partnerC_size {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (s : Var Γ₁ keyIndSessionEntryTy) (r : Var Γ₂ keyIndRespEntryTy) : (partnerC (Δ := Δ) s r).size = 211 := by
  simp only [partnerC, bindV_size, qPow8_size, getDBytes, optBytesEq, eLet2,
    eLet_size, eCaseOpt_size, eqB_size, litB_size, v_size, Comp.size, Expr.size]

theorem chooseRespRandC_size (S : Setup) (K : Nat) {Γ Δ : List PT} [Ext Γ Δ]
    (st : Var Γ keyIndStateTy) (r : Var Δ keyIndRespEntryTy) :
    (chooseRespRandC S K (Δ := Δ) st r).size = bits (min K S.N_dh) + 238 := by
  simp only [chooseRespRandC, bindV_size, gPrim_size, findMV_size, partnerC_size,
    caseOptV_size, sDrKey96_size, v_size, Comp.size, Expr.size]; omega

theorem chooseInitRandC_size (S : Setup) (K : Nat) {Γ Δ : List PT} [Ext Γ Δ]
    (st : Var Γ keyIndStateTy) (s : Var Δ keyIndSessionEntryTy) :
    (chooseInitRandC S K (Δ := Δ) st s).size = bits (min K S.N_sess_tot) + 235 := by
  simp only [chooseInitRandC, bindV_size, gPrim_size, findMV_size, partnerC_size,
    caseOptV_size, sDrKey96_size, v_size, Comp.size, Expr.size]; omega

theorem finishAcceptGdhC_size (S : Setup) (K : Nat) {Γ₂ Γ₃ Γ₄ Γ₅ Γ₆ Γ₇ Δ : List PT}
    [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] [Ext Γ₆ Δ] [Ext Γ₇ Δ]
    (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy) (hasOpk : Bool) (x : Var Γ₄ accQTy)
    (ke : Var Γ₅ (.prod .nat principalEntryTy)) (be : Var Γ₆ (.prod (.prod .nat .nat) spkBundleEntryTy))
    (opkPkOpt : Expr pqxdhOps Δ (.opt (B 32)))
    (opks' : Expr pqxdhOps Δ (.list (.prod (.prod .nat (.prod .nat .nat)) opkEntryTy)))
    (usedO' usedN' : Expr pqxdhOps Δ (.list (.prod .nat (.prod .nat .nat))))
    (kyb' : Expr pqxdhOps Δ (.list (.prod .nat (.prod U32 (.prod U32 (B 32))))))
    (patchR : Var Γ₇ (.prod drKeyTy (.list fgPatchEntryTy))) :
    (finishAcceptGdhC S K sm bSt hasOpk x ke be opkPkOpt opks' usedO' usedN' kyb' patchR).size =
      opkPkOpt.size + opks'.size + usedN'.size + usedO'.size + kyb'.size + 2 * bits (min K S.N_dh) + 530 := by
  cases hasOpk <;> {
    simp only [finishAcceptGdhC, findHonestC, chooseRespRandC_size, isSomeE, qHdr, qKJO, qK, qJ, qO,
      smRaw, smLog, smPows, smMk, smUpd, rDrKey, rAccFresh, eqB_size,
      letV_size, bindV_size, findMV_size, eCaseOpt_size, liftBase_size, qPow8_size,
      v_size, Comp.size, Expr.size, ↓reduceIte, Bool.false_eq_true]; omega }

set_option linter.unusedSimpArgs false in
theorem chooseInitRandC_litSize (S : Setup) (K : Nat) {Γ Δ : List PT} [Ext Γ Δ]
    (st : Var Γ keyIndStateTy) (s : Var Δ keyIndSessionEntryTy) :
    compLitSize (chooseInitRandC S K (Δ := Δ) st s) = 0 := by
  simp only [chooseInitRandC, partnerC, getDBytes, optBytesEq, eLet2,
    letV, bindV, caseOptV, findMV, eLet, eCaseOpt, eAny, eFind, liftBase_litSize_eq, gPrim, liftBase,
    eqB, litB, v, sDrKey96, qPow8, compLitSize, exprLitSize, pqOpLitSize,
    List.length_nil, List.length_cons, List.length_replicate, Nat.add_zero, Nat.zero_add]

set_option linter.unusedSimpArgs false in
theorem finishAcceptGdhC_litSize (S : Setup) (K : Nat) {Γ₂ Γ₃ Γ₄ Γ₅ Γ₆ Γ₇ Δ : List PT}
    [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] [Ext Γ₆ Δ] [Ext Γ₇ Δ]
    (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy) (hasOpk : Bool) (x : Var Γ₄ accQTy)
    (ke : Var Γ₅ (.prod .nat principalEntryTy)) (be : Var Γ₆ (.prod (.prod .nat .nat) spkBundleEntryTy))
    (opkPkOpt : Expr pqxdhOps Δ (.opt (B 32)))
    (opks' : Expr pqxdhOps Δ (.list (.prod (.prod .nat (.prod .nat .nat)) opkEntryTy)))
    (usedO' usedN' : Expr pqxdhOps Δ (.list (.prod .nat (.prod .nat .nat))))
    (kyb' : Expr pqxdhOps Δ (.list (.prod .nat (.prod U32 (.prod U32 (B 32))))))
    (patchR : Var Γ₇ (.prod drKeyTy (.list fgPatchEntryTy))) :
    compLitSize (finishAcceptGdhC S K sm bSt hasOpk x ke be opkPkOpt opks' usedO' usedN' kyb' patchR) =
      exprLitSize opkPkOpt + exprLitSize opks' + exprLitSize usedN' + exprLitSize usedO' + exprLitSize kyb' := by
  cases hasOpk <;> {
    simp only [finishAcceptGdhC, findHonestC, chooseRespRandC, partnerC, getDBytes, optBytesEq, eLet2,
      isSomeE, qHdr, qKJO, qK, qJ, qO, smRaw, smLog, smPows, smMk, smUpd, rDrKey, rAccFresh, eqB, litB,
      letV, bindV, caseOptV, findMV, eLet, eCaseOpt, eAny, eFind, liftBase_litSize_eq, gPrim, liftBase,
      sDrKey96, qPow8, v, compLitSize, exprLitSize, pqOpLitSize, List.length_nil, List.length_cons,
      List.length_replicate, Nat.add_zero, Nat.zero_add, ↓reduceIte, Bool.false_eq_true]; omega }

end SessionSubcompSizes

set_option linter.unusedSimpArgs false in
private theorem roParsedPrePos_size_le :
    (liftGdhAtomic gdhLift1Key (roParsedPrePos160C (Γ := [B 192]) (Δ := [B 192]) .zero)).size ≤ 2000 ∧
    (liftGdhAtomic gdhLift1Key (roParsedPrePos192C (Γ := [B 192]) (Δ := [B 192]) .zero)).size ≤ 2500 := by
  refine ⟨?_, ?_⟩
  all_goals
    dsimp only [liftGdhAtomic, gdhLift1Key]
    refine (mapComp_size_le tlSigDdhKeyInd tlSigDdhKeyInd_sizeLe _).trans ?_
    rw [liftGdhComp_size_eq, liftGdhComp_litSize_eq]
    simp only [roParsedPrePos160C, roParsedPrePos192C,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.mkSecretPosC, slice32, takeKB, dropB,
      letV, bindV, eCaseOpt, gPrim, liftBase, liftBase_size_eq, liftBase_litSize_eq, qPow8,
      qIsCanonical, litB, eqB, v, Comp.size, Expr.size, compLitSize, exprLitSize, pqOpLitSize,
      bits_32, bits_64, bits_96, bits_128, bits_160,
      List.length_nil, List.length_replicate, Nat.add_zero, Nat.zero_add]
    simp only [pqxdhOps, pqBytesOps, ReductionDsl.Ops.sum, Sum.elim_inl]; omega

set_option linter.unusedSimpArgs false in
private theorem fgSessScanPackC_size_le (kOn : Nat) :
    (liftGdhAtomic gdhLift1Key (fgSessScanPackC kOn)).size ≤ 20 * bits kOn + 6000 := by
  dsimp only [liftGdhAtomic, gdhLift1Key]
  refine (mapComp_size_le tlSigDdhKeyInd tlSigDdhKeyInd_sizeLe _).trans ?_
  rw [liftGdhComp_size_eq, liftGdhComp_litSize_eq]
  simp (config := { maxSteps := 500000 }) only [
    fgSessScanPackC, fgSessScanC, sessScanMinPredC,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.entryMatchesC,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.ddhEqC,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.ddhEqOptC, orE,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.fePos1,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.fePos2,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.fePos3,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.fePos4,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.feSs,
    letV, bindV, caseOptV, caseSumV, findMV, ddhQ, eqB, v,
    Comp.size, Expr.size, compLitSize, exprLitSize, pqOpLitSize, Nat.add_zero, Nat.zero_add]
  simp only [pqxdhOps, pqBytesOps, ReductionDsl.Ops.sum, Sum.elim_inl]; omega

set_option linter.unusedSimpArgs false in
theorem roParsedShadowAtomicC_size_le (f : KeyIndKFuels) :
    (roParsedShadowAtomicC gdhLift1Key f).size ≤
      8 * bits (avlHeightCap f.kAvl) + 40 * bits f.kOn + 31000 := by
  have hF : _root_.SignalPqxdh.F_X25519.length = 32 := rfl
  obtain ⟨hPre160, hPre192⟩ := roParsedPrePos_size_le
  have hScan := fgSessScanPackC_size_le f.kOn
  have hDr : ∀ {Γ}, (sampleDrKey96LiftC gdhLift1Key (Γ := Γ)).size ≤ 30 := fun {_} => by
    unfold sampleDrKey96LiftC; rw [compRename_size]
    exact le_trans (mapComp_size_le tlSigDdhKeyInd tlSigDdhKeyInd_sizeLe _) (by decide)
  have hPure :
      roNotPrefixE.size + exprLitSize roNotPrefixE ≤ 200 ∧
      (roLenEqE 160).size + exprLitSize (roLenEqE 160) ≤ 50 ∧
      (roLenEqE 192).size + exprLitSize (roLenEqE 192) ≤ 50 ∧
      seqFgEntryDkE.size + exprLitSize seqFgEntryDkE ≤ 50 ∧
      roHitRespSimE.size + exprLitSize roHitRespSimE ≤ 100 ∧
      rawMissRespSimE.size + exprLitSize rawMissRespSimE ≤ 100 ∧
      parsedMissRespSimE.size + exprLitSize parsedMissRespSimE ≤ 200 := by
    simp only [roNotPrefixE, roLenEqE, seqFgEntryDkE, roHitRespSimE, rawMissRespSimE, parsedMissRespSimE,
      feDk, feMk, rDrKey, smUpd, smMk, smBase, smFgL, smRaw, smLog, smPows, natEq, lenB, takeKB, eqB, litB, hF, v,
      Expr.size, exprLitSize, pqOpLitSize, bits_32, bits_160, bits_192, Nat.add_zero, Nat.zero_add]
    simp only [pqxdhOps, pqBytesOps, ReductionDsl.Ops.sum, Sum.elim_inl]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  obtain ⟨hNP, hL160, hL192, hDk, hHit, hRawM, hParM⟩ := hPure
  let drA := _root_.ReductionDsl.drKeyT (ℓ := 0) (Pt := Empty)
  have hRaw : (roRawFallbackShadowAtomicC gdhLift1Key f).size ≤ 2 * bits (avlHeightCap f.kAvl) + 3200 := by
    unfold roRawFallbackShadowAtomicC
    have hS := avlSearchB192C_size_le (I := pqSigAndDdhIface) f.kAvl
      (Γ := [simShadowAtomicTy, PB 192]) (V := drA) (.snd (.snd (.snd (.snd .v0)))) (aop (.pbytesToBytes 192) .v1)
    have hI := avlInsertAtPathC_size_le (I := pqSigAndDdhIface) f.kAvl
      (Γ := drA :: avlSearchResTy drA :: [simShadowAtomicTy, PB 192])
      (.snd (.snd (.snd (.snd .v2)))) (.snd .v1) (aop (.pbytesToBytes 192) .v3) .v0
    have hD := hDr (Γ := avlSearchResTy drA :: [simShadowAtomicTy, PB 192])
    simp only [runAt3_size, Comp.size, mapExpr_size, Expr.size, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
      aop, pqAtomicOps, atomicPureOps, AtomicPureOp.opSize, bits_192] at hS hI ⊢; omega
  have hPost : (roParsedPostPosShadowAtomicC gdhLift1Key f).size ≤
      2 * bits (avlHeightCap f.kAvl) + 20 * bits f.kOn + 9500 := by
    unfold roParsedPostPosShadowAtomicC
    let baseΓ := [embedTy roPosPackTy, simShadowAtomicTy, PB 192]
    have hS := avlSearchB192C_size_le (I := pqSigAndDdhIface) f.kAvl
      (Γ := baseΓ) (V := .prod drA .nat) (.fst (.snd (.snd (.snd .v1)))) (aop (.pbytesToBytes 192) .v2)
    have hI := avlInsertAtPathC_size_le (I := pqSigAndDdhIface) f.kAvl
      (Γ := drA :: .opt (embedTy seqFgEntryTy) :: avlSearchResTy (.prod drA .nat) :: baseΓ)
      (.fst (.snd (.snd (.snd (.var (.succ (.succ (.succ (.succ .zero))))))))) (.snd .v2)
      (aop (.pbytesToBytes 192) (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))
      (.pair .v0 (.fst (.snd (.snd (.var (.succ (.succ (.succ (.succ .zero)))))))))
    have hD := hDr (Γ := .opt (embedTy seqFgEntryTy) :: avlSearchResTy (.prod drA .nat) :: baseΓ)
    simp only [runAt3_size, runAt4_size, Comp.size, exprRename_size, mapExpr_size, Expr.size,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, aop, pqAtomicOps, atomicPureOps, AtomicPureOp.opSize,
      bits_0, bits_1, bits_192] at hS hI ⊢; omega
  unfold roParsedShadowAtomicC
  simp only [runAt1, runAt2_size, runAt3_size, Comp.size, compRename_size, exprRename_size, mapExpr_size,
    Expr.size, Expr.v0, Expr.v1, Expr.v2]; omega

end

end Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigDdhBoundsCommon
