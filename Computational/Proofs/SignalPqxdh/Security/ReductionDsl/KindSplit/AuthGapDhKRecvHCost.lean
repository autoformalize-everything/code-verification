/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvH -- proof-setup: allow-public-import
public import Computational.Proofs.LegacySpec.Pqxdh.Security.Auth.Headline -- proof-setup: allow-public-import
public import Computational.Proofs.LegacySpec.Pqxdh.Security.CostedBudgets -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeyGapDhSessionSplit -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.Soundness
import Computational.Proofs.ReductionDsl.SoundnessTwoClass
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhBoundsH
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhChalBoundsH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeHoist
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeProofs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeGapDhProofs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeyGapDhBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhProofs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostRo
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHCostOn
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvCost

/-!
# Syntactic Cost, Query, Size, and Structural Primitive-Query Bounds for `a1g2RecvKindProgH`

Proves per-arm cost, query, and size bounds for the hoisted M5 `gdhRecv` arms
`a1gRecvArm_sendH` and `a1gRecvArm_recvH`, whole-handle cost/query bounds,
`a1g2RecvKindProgH_totalCost_le_stepCostBudget`, and the structural two-class primitive query cap
`a1g2RecvKindProgH_primBounded` (`≤ gdhPrimQueryBudget S b`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvHCost

open OracleSpec OracleComp
open _root_.SignalPqxdh (Setup QueryBudget AuthQuery AuthAdversary BoundedAdv Bytes PrimBaseSpec
  sigAndDdhSpec isPrimQuery primQueryBudget F_X25519)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface pqGapDhIface pqSigAndDdhIface
  gapDhDdhOracle sigAndDdhOracle chalIfaceDdhQueryWeight chalIfaceSigQueryWeight
  chalIfacePrimQueryWeight B)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface authCodec)
open _root_.SignalPqxdh.Security (stepCostBudget authQueryKind authKindCounts
  gdhPrimQueryBudget authChalIfaceSigQueryWeight authChalIfaceDdhQueryWeight
  authChalIfacePrimQueryWeight samplerZeroQueryWeight)
open _root_.ReductionDsl (Ty Var Expr Comp CostedReduction bits bits_mono isGameQuery onGame
  pqAtomicSig pqAtomicOps PB AtomicPureOp atomicPureOps pqAtomicSamplers atomicBaseSamplers
  unifSamplers AtomicBaseUnif)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (
  AtomicIface embedTy embedCtx mapExpr mapOpExpr mapComp compRename mapSamp mapSampH mapSampCast
  castLegacySamp aiAuthSigDdh tlAuthSigDdh r64W sampR64W
  compRename_cost compRename_queries compRename_size
  mapComp_cost_two_mul_le mapComp_queries_le mapComp_size_le
  tlAuthSigDdh_primW tlAuthSigDdh_sigW tlAuthSigDdh_ddhW tlAuthSigDdh_sizeLe
  samplerZeroQueryWeight_eq exprLitSize compLitSize pqOpLitSize authQenc_eq)
open _root_.SignalPqxdh.Security.ReductionDsl (authStateTy authRespTy drKeyTy fgPosTy fgPatchEntryTy)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (liftBase)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (liftGdhComp wSig1Key)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (
  iasMk iasIkAPk iasPeerIkPk iasPeerSpkPk iasPeerOpkPk? iasEkAPk iasPeerPqspkPk iasKemCt
  iasEphAPk iasSpqrSalt? iasDrKey iasRk1 iasCk1_1 sameSaltKeyE saltBytesE widenB
  boolOr bytesBeq hdrIkAPk hdrEkAPk hdrKemCt litB)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (
  Ext v letV bindV caseOptV caseSumV findMV mapMV anyMV foldMV eAny eFind eMap eCaseOpt eCaseSum
  natEq nat2Eq nat3Eq sidEq optU32Eq isSomeE sendGuardE kyberCheckE firstMsgADE encEC encKEM
  slice32 bytesEmpty zero32 optFst optSnd
  stPrin stSpks stOpks stSess stUsedS stUsedO stUsedN stKyb stAdv stSecb stUpd
  peMk peSecIKA0 peIkAPk peSecIKAsign peCorrupted sbMk sbSpkSk sbSpkPk sbPqspkSk sbPqspkPk
  oeOpkSk oeOpkPk oeConsumed oeUpd buMk buIkB buSpkId buSpkB buSpkSig buOpkB buPqspkId buPqspkB buPqspkSig
  hdMk hdIkAPk hdEkAPk hdSpkId hdOpkId hdPqspkId hdKemCt pmHdr pmEphAPk pmPqMsg pmAeadCt seMk
  aNone aInitPrin aBundle aPk aSendFresh aSendUnfresh aRecvHonest aRecvUnfresh
  findHonestC resolveSigPkC rootEntryTy fgSimTy patchKeyTy
  findHonestHC isGameSpkHC isGameOpkHC koskBundleOkPowsHC resolveSigPkHC bundleLenOkE
  fsBase fsL fsRootL fsRaw fsLog fsResp fsPows fsUpd pa2U pa2V pa2Role pkP1 pkP2 pkP3 pkP4 pkSs
  feDk reRk rePos reRk1 reCk q4 mkSecretPosC twoSideC twoSideOptC ddhEqC ddhEqOptC entryMatchesC
  koskBundleOkPowsC koskSenderOkPowsC lookupSpkSkC
  gdhChalW gdhPrimW bits_0 bits_1
  isAuthSessionQ authAdv_gameBound authAdv_sessionBound_on a1g_split_prim_eq_gdhPrimQueryBudget)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  AuthKindFuels wk1 authQueryAtomicTy authSendQAtomicTy authRecvQAtomicTy authRespAtomicTy
  aNoneAtomicE dispatchAuthQ)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase (
  dispatchAuthQ_v1_costAt_kind1_le dispatchAuthQ_v1_costAt_kind0_le dispatchAuthQ_cost_le
  dispatchAuthQ_queries_le dispatchAuthQ_size_le)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase (
  dispatchAuthQEval dispatchAuthQ_eval_qenc)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (
  seqFgEntryTy seqRootEntryTy a1g2ShadowStTy
  auxFgSessE auxFgCtrE auxFgRoAvlE auxFgRootSessE auxFgRootCtrE auxFgRootRoAvlE auxRawAvlE fgAuxMkE
  auxSessSliceE auxPutSessSliceE liftCs1 liftGdh1 saFgSess saFgCtr saRootSess saRootCtr
  patchWithShadowC rootPatchWithShadowC a1gHaltGuard2E
  a1gHaltGuard2E_cost_le a1gHaltGuard2E_size_le
  a1gArm_initPrin a1gArm_corrupt a1gArm_genOPK a1gArm_roQuery a1gArm_revealDh a1gArm_registerKey)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (
  sendBundleOkB5E a1gArm_genSPKH a1gArm_roRootQueryH)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostRo (
  authKind1ArmCostBound a1gArm_roQuery_cost_le a1gArm_roQuery_ddh_le a1gArm_roQuery_sig_eq)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn (
  a1g2Kind0ArmCostBound
  a1gArm_initPrin_cost_le a1gArm_initPrin_ddh_le a1gArm_initPrin_sig_le
  a1gArm_corrupt_cost_le a1gArm_corrupt_ddh_le a1gArm_corrupt_sig_le
  a1gArm_genOPK_cost_le a1gArm_genOPK_ddh_le a1gArm_genOPK_sig_le
  a1gArm_revealDh_cost_le a1gArm_revealDh_ddh_le a1gArm_revealDh_sig_le
  a1gArm_registerKey_cost_le a1gArm_registerKey_ddh_le a1gArm_registerKey_sig_le)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHCost (
  a1gArm_roRootQueryH_cost_le)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHCostOn (
  a1g2Kind0ArmCostBoundH a1gArm_genSPKH_cost_le)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecv (
  a1g2RecvShadowStTy a1gRecvLiftA1gArm iasAdG iasAeadCtG iasMsgPlainG iasMsgPlainWireG
  sampleMsgKeys80GdhC a1g2RecvKindInit a1g2RecvKindFinish)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvCost (
  a1g2RecvKindInit_cost_le a1g2RecvKindInit_queries_zero
  a1g2RecvKindFinish_cost_le a1g2RecvKindFinish_sig_eq a1g2RecvKindFinish_ddh_le
  a1g2RecvKindFinish_prim_le)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvH (
  clampBundleB5E koskSenderOkPowsHC checkBundleProvExactGdhCH checkBundleSpkHonIdealGdhCH
  matchIdealAuthHandshakePreC fgM5RecvSendShadowCH fgM5RecvSendShadowLegCH
  fgM5RecvShadowCH fgM5RecvShadowBH a1gRecvArm_sendH a1gRecvArm_recvH
  a1g2RecvKindHandleH a1g2RecvKindProgH)
open _root_.Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhBoundsH (
  a1g2KindHandleNS a1g2KindHandleNS_primQueries_le a1gArm_roRootQueryH_prim_le
  pqAuthSigAndDdhIface_primW_hw pqAuthSigAndDdhIface_fwdU_primBound split_arith_kind)
open _root_.Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhChalBoundsH (
  a1gArm_genSPKH_sig_le a1gArm_genSPKH_ddh_le a1gArm_roRootQueryH_sig_eq a1gArm_roRootQueryH_ddh_le)

set_option allowUnsafeReducibility true in
attribute [local implicit_reducible]
  _root_.SignalPqxdh.LegacyCosted.sigAndDdhOracle
  _root_.SignalPqxdh.LegacyCosted.gapDhDdhOracle

/-! ## Generic helpers -/

private theorem liftGdh1_cost {a out : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqGapDhIface [a] out) (argE : Expr pqAtomicOps Γ (embedTy a)) :
    (liftGdh1 c argE).cost = 2 + argE.cost + (mapComp tlAuthSigDdh (liftGdhComp c)).cost := by
  have h := compRename_cost (ξ := fun {_} => wk1 (Γ := Γ)) (mapComp tlAuthSigDdh (liftGdhComp c))
  change (argE.cost + 1) + (compRename (fun {_} => wk1) (mapComp tlAuthSigDdh (liftGdhComp c))).cost + 1 = _
  omega

private theorem liftGdh1_queries {a out : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqGapDhIface [a] out) (argE : Expr pqAtomicOps Γ (embedTy a))
    (wq : pqAuthSigAndDdhIface.Tag → ℕ) :
    (liftGdh1 c argE).queries wq samplerZeroQueryWeight =
      (mapComp tlAuthSigDdh (liftGdhComp c)).queries wq (fun _ => 0) := by
  have h := compRename_queries (I := pqAuthSigAndDdhIface) wq (fun _ => 0) (ξ := fun {_} => wk1 (Γ := Γ))
    (mapComp tlAuthSigDdh (liftGdhComp c))
  simp only [liftGdh1, liftCs1, Comp.queries, samplerZeroQueryWeight_eq, h, Nat.zero_add]

theorem a1gRecvLiftA1gArm_cost_le {qTy : Ty pqAtomicSig}
    (arm : Comp pqAtomicOps pqAuthSigAndDdhIface [qTy, a1g2ShadowStTy, authQueryAtomicTy]
      (.prod authRespAtomicTy a1g2ShadowStTy)) :
    (a1gRecvLiftA1gArm arm).cost ≤ arm.cost + 15 := by
  simp only [a1gRecvLiftA1gArm, Comp.cost, Expr.cost, Expr.v0, Expr.v1, compRename_cost]
  omega

theorem a1gRecvLiftA1gArm_queries {qTy : Ty pqAtomicSig}
    (arm : Comp pqAtomicOps pqAuthSigAndDdhIface [qTy, a1g2ShadowStTy, authQueryAtomicTy]
      (.prod authRespAtomicTy a1g2ShadowStTy))
    (wq : pqAuthSigAndDdhIface.Tag → ℕ) :
    (a1gRecvLiftA1gArm arm).queries wq samplerZeroQueryWeight =
      arm.queries wq samplerZeroQueryWeight := by
  simp only [a1gRecvLiftA1gArm, Comp.queries, compRename_queries, Nat.zero_add, Nat.add_zero]

private theorem castLegacySamp_eq (s : _root_.SignalPqxdh.LegacyCosted.PSamp) :
    castLegacySamp (I := pqSigAndDdhIface) rfl s = s := rfl

private theorem liftGdhComp_cost_eq {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqGapDhIface Γ t) : (liftGdhComp c).cost = c.cost :=
  _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp_cost c

private theorem liftGdhComp_r64_eq {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqGapDhIface Γ t) :
    (liftGdhComp c).queries (fun _ => 0) (sampR64W (I := pqSigAndDdhIface) rfl) =
      c.queries (fun _ => 0) r64W := by
  induction c with
  | ret _ | sample _ _ => rfl
  | query g _ => cases g <;> rfl
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    simp [liftGdhComp, Comp.queries, ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
    simp [liftGdhComp, Comp.queries, ih]

private theorem mapComp_liftGdhComp_cost_le {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqGapDhIface Γ t) :
    2 * (mapComp tlAuthSigDdh (liftGdhComp c)).cost ≤ 3 * c.cost + 78 * c.queries (fun _ => 0) r64W := by
  have h := mapComp_cost_two_mul_le tlAuthSigDdh (liftGdhComp c)
  rw [liftGdhComp_cost_eq, liftGdhComp_r64_eq] at h; exact h

private theorem mapComp_ddh_le {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqSigAndDdhIface Γ t) :
    (mapComp tlAuthSigDdh c).queries authChalIfaceDdhQueryWeight (fun _ => 0) ≤
      c.queries chalIfaceDdhQueryWeight (fun _ => 0) :=
  mapComp_queries_le tlAuthSigDdh chalIfaceDdhQueryWeight (fun _ => 0)
    authChalIfaceDdhQueryWeight tlAuthSigDdh_ddhW c

private theorem mapComp_prim_le {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqSigAndDdhIface Γ t) :
    (mapComp tlAuthSigDdh c).queries authChalIfacePrimQueryWeight (fun _ => 0) ≤
      c.queries chalIfacePrimQueryWeight (fun _ => 0) :=
  mapComp_queries_le tlAuthSigDdh chalIfacePrimQueryWeight (fun _ => 0)
    authChalIfacePrimQueryWeight tlAuthSigDdh_primW c

private theorem liftGdhComp_atomic_sig_zero {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqGapDhIface Γ t) :
    (mapComp tlAuthSigDdh (liftGdhComp c)).queries authChalIfaceSigQueryWeight (fun _ => 0) = 0 := by
  have h0 := mapComp_queries_le tlAuthSigDdh chalIfaceSigQueryWeight (fun _ => 0)
    authChalIfaceSigQueryWeight tlAuthSigDdh_sigW (liftGdhComp c)
  have hW : chalIfaceSigQueryWeight = wSig1Key := by funext g; rcases g with _ | (_ | _) <;> rfl
  have hZ : (liftGdhComp c).queries wSig1Key (fun _ => 0) = 0 :=
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp_queries_sig c
  rw [hW, hZ] at h0
  exact Nat.eq_zero_of_le_zero h0

/-! ## `patchWithShadowC` / `rootPatchWithShadowC` atomic cost splits and macros -/

set_option linter.unusedSimpArgs false in
private theorem patchWithShadowC_atomic_cost_split (K_ro : ℕ) {Γ₁ Δ : List (Ty pqSig)}
    (k : Var Γ₁ patchKeyTy) [Ext Γ₁ Δ] (fgL : Expr pqxdhOps Δ (.list fgPatchEntryTy))
    (fgSess : Expr pqxdhOps Δ (.list seqFgEntryTy)) (fgCtr : Expr pqxdhOps Δ .nat) :
    (mapComp tlAuthSigDdh (liftGdhComp (patchWithShadowC K_ro k fgL fgSess fgCtr))).cost ≤
      (mapComp tlAuthSigDdh (liftGdhComp (patchWithShadowC 0 k fgL fgSess fgCtr))).cost +
        1350 * K_ro := by
  simp only [patchWithShadowC, liftGdhComp, findMV, entryMatchesC, ddhEqOptC, ddhEqC, letV, bindV,
    caseOptV, caseSumV, eCaseOpt, Comp.iteC, Comp.letC, Comp.caseOptC, Comp.caseSumC,
    Comp.findBoundedM, Comp.sampleDrKey96C, SignalPqxdh.Security.ReductionDsl.AuthHs.Comp.queryDdh,
    Comp.queryChal, v, Expr.bytesBeq, Expr.boolAnd, Expr.boolOr, Expr.boolNot, Expr.litBool,
    Expr.litNat, Expr.listCons, pkP1, pkP2, pkP3, pkP4, pkSs,
    SignalPqxdh.Security.ReductionDsl.AuthHs.feP1, SignalPqxdh.Security.ReductionDsl.AuthHs.feP2,
    SignalPqxdh.Security.ReductionDsl.AuthHs.feP3, SignalPqxdh.Security.ReductionDsl.AuthHs.feP4,
    SignalPqxdh.Security.ReductionDsl.AuthHs.feSs, feDk, embedTy, embedCtx, mapComp, mapExpr, mapOpExpr]
  simp only [tlAuthSigDdh, mapSampCast, mapSampH, castLegacySamp_eq, mapSamp, aiAuthSigDdh,
    Computational.Proofs.SignalPqxdh.AtomicLift.aiOfIface, AtomicIface.toIface,
    pqAuthSigAndDdhIface, SignalPqxdh.Costed.pqAuthChalIface, SignalPqxdh.Costed.sigAndDdhOracle,
    SignalPqxdh.Costed.gapDhDdhOracle, pqAtomicSamplers, atomicBaseSamplers, unifSamplers,
    AtomicBaseUnif.cost, Computational.Proofs.SignalPqxdh.AtomicLift.aop, pqAtomicOps,
    atomicPureOps, AtomicPureOp.cost, Expr.v0, Expr.v1, Expr.v2, bits_0, bits_1,
    Comp.cost, Expr.cost, PNat.val_ofNat, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
  simp (discharger := decide) only [Nat.max_eq_left, Nat.max_eq_right, Nat.reduceAdd]
  omega

set_option linter.unusedSimpArgs false in
private theorem rootPatchWithShadowC_atomic_cost_split (K_ro : ℕ) {Δ : List (Ty pqSig)}
    (rk : Expr pqxdhOps Δ (B 32)) (pos : Expr pqxdhOps Δ fgPosTy)
    (rootL : Expr pqxdhOps Δ (.list rootEntryTy)) (rootSess : Expr pqxdhOps Δ (.list seqRootEntryTy))
    (rootCtr : Expr pqxdhOps Δ .nat) :
    (mapComp tlAuthSigDdh
      (liftGdhComp (rootPatchWithShadowC K_ro rk pos rootL rootSess rootCtr))).cost ≤
      (mapComp tlAuthSigDdh
        (liftGdhComp (rootPatchWithShadowC 0 rk pos rootL rootSess rootCtr))).cost +
        383 * K_ro := by
  simp only [rootPatchWithShadowC, AuthGapDhK.sampleRootPair64LegC, liftGdhComp, findMV, ddhEqC,
    letV, bindV, caseOptV, caseSumV, Comp.iteC, Comp.letC, Comp.caseOptC, Comp.caseSumC,
    Comp.findBoundedM, Comp.sampleBytes32C, SignalPqxdh.Security.ReductionDsl.AuthHs.Comp.queryDdh,
    Comp.queryChal, v, Expr.bytesBeq, Expr.boolAnd, Expr.boolOr, Expr.boolNot, Expr.litBool,
    Expr.litNat, Expr.listCons, reRk, rePos, reRk1, reCk, embedTy, embedCtx, mapComp, mapExpr, mapOpExpr]
  simp only [tlAuthSigDdh, mapSampCast, mapSampH, castLegacySamp_eq, mapSamp, aiAuthSigDdh,
    Computational.Proofs.SignalPqxdh.AtomicLift.aiOfIface, AtomicIface.toIface,
    pqAuthSigAndDdhIface, SignalPqxdh.Costed.pqAuthChalIface, SignalPqxdh.Costed.sigAndDdhOracle,
    SignalPqxdh.Costed.gapDhDdhOracle, pqAtomicSamplers, atomicBaseSamplers, unifSamplers,
    AtomicBaseUnif.cost, Computational.Proofs.SignalPqxdh.AtomicLift.aop, pqAtomicOps,
    atomicPureOps, AtomicPureOp.cost, Expr.v0, Expr.v1, Expr.v2, bits_0, bits_1,
    Comp.cost, Expr.cost, PNat.val_ofNat, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
  simp (discharger := decide) only [Nat.max_eq_left, Nat.max_eq_right, Nat.reduceAdd]
  omega

private theorem acost_letV {Δ : List (Ty pqSig)} {a out : Ty pqSig} (e : Expr pqxdhOps Δ a)
    (b1 b0 : Var (a :: Δ) a → Comp pqxdhOps pqGapDhIface (a :: Δ) out) {D : ℕ}
    (h : (mapComp tlAuthSigDdh (liftGdhComp (b1 .vz))).cost ≤
      (mapComp tlAuthSigDdh (liftGdhComp (b0 .vz))).cost + D) :
    (mapComp tlAuthSigDdh (liftGdhComp (letV e b1))).cost ≤
      (mapComp tlAuthSigDdh (liftGdhComp (letV e b0))).cost + D := by
  simp only [letV, Comp.letC, liftGdhComp, mapComp, Comp.cost]; omega

private theorem acost_ite_r {Δ : List (Ty pqSig)} {out : Ty pqSig} (c : Expr pqxdhOps Δ .bool)
    (t b1 b0 : Comp pqxdhOps pqGapDhIface Δ out) {D : ℕ}
    (h : (mapComp tlAuthSigDdh (liftGdhComp b1)).cost ≤
      (mapComp tlAuthSigDdh (liftGdhComp b0)).cost + D) :
    (mapComp tlAuthSigDdh (liftGdhComp (.iteC c t b1))).cost ≤
      (mapComp tlAuthSigDdh (liftGdhComp (.iteC c t b0))).cost + D := by
  simp only [liftGdhComp, mapComp, Comp.cost]; omega

private theorem acost_caseOpt_r {Δ : List (Ty pqSig)} {a out : Ty pqSig} (e : Expr pqxdhOps Δ (.opt a))
    (n : Comp pqxdhOps pqGapDhIface Δ out)
    (b1 b0 : Var (a :: Δ) a → Comp pqxdhOps pqGapDhIface (a :: Δ) out) {D : ℕ}
    (h : (mapComp tlAuthSigDdh (liftGdhComp (b1 .vz))).cost ≤
      (mapComp tlAuthSigDdh (liftGdhComp (b0 .vz))).cost + D) :
    (mapComp tlAuthSigDdh (liftGdhComp (caseOptV e n b1))).cost ≤
      (mapComp tlAuthSigDdh (liftGdhComp (caseOptV e n b0))).cost + D := by
  simp only [caseOptV, Comp.caseOptC, liftGdhComp, mapComp, Comp.cost]; omega

private theorem acost_caseOpt_l {Δ : List (Ty pqSig)} {a out : Ty pqSig} (e : Expr pqxdhOps Δ (.opt a))
    (n1 n0 : Comp pqxdhOps pqGapDhIface Δ out)
    (s : Var (a :: Δ) a → Comp pqxdhOps pqGapDhIface (a :: Δ) out) {D : ℕ}
    (h : (mapComp tlAuthSigDdh (liftGdhComp n1)).cost ≤
      (mapComp tlAuthSigDdh (liftGdhComp n0)).cost + D) :
    (mapComp tlAuthSigDdh (liftGdhComp (caseOptV e n1 s))).cost ≤
      (mapComp tlAuthSigDdh (liftGdhComp (caseOptV e n0 s))).cost + D := by
  simp only [caseOptV, Comp.caseOptC, liftGdhComp, mapComp, Comp.cost]; omega

private theorem acost_bind_r {Δ : List (Ty pqSig)} {a out : Ty pqSig} (c : Comp pqxdhOps pqGapDhIface Δ a)
    (b1 b0 : Var (a :: Δ) a → Comp pqxdhOps pqGapDhIface (a :: Δ) out) {D : ℕ}
    (h : (mapComp tlAuthSigDdh (liftGdhComp (b1 .vz))).cost ≤
      (mapComp tlAuthSigDdh (liftGdhComp (b0 .vz))).cost + D) :
    (mapComp tlAuthSigDdh (liftGdhComp (bindV c b1))).cost ≤
      (mapComp tlAuthSigDdh (liftGdhComp (bindV c b0))).cost + D := by
  simp only [bindV, liftGdhComp, mapComp, Comp.cost]; omega

private theorem acost_bind_lr {Δ : List (Ty pqSig)} {a out : Ty pqSig}
    {c1 c0 : Comp pqxdhOps pqGapDhIface Δ a}
    {b1 b0 : Var (a :: Δ) a → Comp pqxdhOps pqGapDhIface (a :: Δ) out} {D1 D2 : ℕ}
    (hc : (mapComp tlAuthSigDdh (liftGdhComp c1)).cost ≤
      (mapComp tlAuthSigDdh (liftGdhComp c0)).cost + D1)
    (hb : (mapComp tlAuthSigDdh (liftGdhComp (b1 .vz))).cost ≤
      (mapComp tlAuthSigDdh (liftGdhComp (b0 .vz))).cost + D2) :
    (mapComp tlAuthSigDdh (liftGdhComp (bindV c1 b1))).cost ≤
      (mapComp tlAuthSigDdh (liftGdhComp (bindV c0 b0))).cost + (D1 + D2) := by
  simp only [bindV, liftGdhComp, mapComp, Comp.cost]; omega

private theorem bits_32 : bits 32 = 6 := by decide
private theorem bits_33 : bits 33 = 6 := by decide
private theorem bits_64 : bits 64 = 7 := by decide
private theorem bits_96 : bits 96 = 7 := by decide
private theorem bits_158 : bits 158 = 8 := by decide
private theorem bits_192 : bits 192 = 8 := by decide
private theorem bits_1536 : bits 1536 = 11 := by decide
private theorem bits_1568 : bits 1568 = 11 := by decide
private theorem bits_1569 : bits 1569 = 11 := by decide
private theorem bits_3168 : bits 3168 = 12 := by decide
private theorem authMaxMsgLen_coe : (_root_.SignalPqxdh.authMaxMsgLen : ℕ) = 4096 := rfl
private theorem authMaxWireLen_coe : (_root_.SignalPqxdh.authMaxWireLen : ℕ) = 8192 := rfl
private theorem bits_4096 : bits 4096 = 13 := by decide
private theorem bits_8192 : bits 8192 = 14 := by decide
private theorem F_X25519_len : F_X25519.length = 32 := by decide

local macro "leg_cost_simp" : tactic => `(tactic| (
  simp only [Bool.false_eq_true, ↓reduceIte, liftGdhComp, Comp.liftChal, liftBase, patchWithShadowC,
    rootPatchWithShadowC, AuthGapDhK.sampleRootPair64LegC, entryMatchesC, ddhEqOptC, ddhEqC, twoSideC,
    twoSideOptC, mkSecretPosC, SignalPqxdh.Security.ReductionDsl.AuthHs.mkPairPosC, findHonestC,
    resolveSigPkC, koskBundleOkPowsC, koskSenderOkPowsC, lookupSpkSkC,
    findHonestHC, isGameSpkHC, isGameOpkHC, koskBundleOkPowsHC, resolveSigPkHC, bundleLenOkE,
    sendBundleOkB5E, clampBundleB5E, koskSenderOkPowsHC, checkBundleProvExactGdhCH,
    checkBundleSpkHonIdealGdhCH, matchIdealAuthHandshakePreC,
    SignalPqxdh.Security.ReductionDsl.AuthHs.isAdvPowsC,
    SignalPqxdh.Security.ReductionDsl.AuthHs.isGameSpkC,
    SignalPqxdh.Security.ReductionDsl.AuthHs.isGameOpkC,
    sampleMsgKeys80GdhC, sameSaltKeyE, saltBytesE, widenB, boolOr, bytesBeq, hdrIkAPk, hdrEkAPk, hdrKemCt, litB,
    sendGuardE, kyberCheckE, firstMsgADE, SignalPqxdh.Security.ReductionDsl.AuthHs.kyberEq,
    encEC, encKEM, slice32, bytesEmpty, zero32, optFst, optSnd, q4,
    Comp.cost, Expr.cost];
  simp only [Bool.false_eq_true, ↓reduceIte,
    iasMk, iasIkAPk, iasPeerIkPk, iasPeerSpkPk, iasPeerOpkPk?, iasEkAPk,
    iasPeerPqspkPk, iasKemCt, iasEphAPk, iasSpqrSalt?, iasDrKey, iasRk1, iasCk1_1,
    iasAdG, iasAeadCtG, iasMsgPlainG, iasMsgPlainWireG,
    pkP1, pkP2, pkP3, pkP4, pkSs, feDk, reRk, rePos, reRk1, reCk,
    SignalPqxdh.Security.ReductionDsl.AuthHs.feP1, SignalPqxdh.Security.ReductionDsl.AuthHs.feP2,
    SignalPqxdh.Security.ReductionDsl.AuthHs.feP3, SignalPqxdh.Security.ReductionDsl.AuthHs.feP4,
    SignalPqxdh.Security.ReductionDsl.AuthHs.feSs, fsBase, fsL, fsRootL, fsRaw, fsLog, fsResp, fsPows, fsUpd,
    SignalPqxdh.Security.ReductionDsl.AuthHs.fsMk, stPrin, stSpks, stOpks, stSess, stUsedS, stUsedO, stUsedN,
    stKyb, stAdv, stSecb, stUpd, SignalPqxdh.Security.ReductionDsl.AuthHs.stHasWon,
    SignalPqxdh.Security.ReductionDsl.AuthHs.stSOE, SignalPqxdh.Security.ReductionDsl.AuthHs.stSNE,
    SignalPqxdh.Security.ReductionDsl.AuthHs.stROE, SignalPqxdh.Security.ReductionDsl.AuthHs.stRNE,
    SignalPqxdh.Security.ReductionDsl.AuthHs.stRo, SignalPqxdh.Security.ReductionDsl.AuthHs.stRoot,
    SignalPqxdh.Security.ReductionDsl.AuthHs.stMk, pa2U, pa2Role, pa2V,
    peMk, peSecIKA0, peIkAPk, peSecIKAsign, peCorrupted,
    sbMk, sbSpkSk, sbSpkPk, sbPqspkSk, sbPqspkPk, oeOpkSk, oeOpkPk, oeConsumed, oeUpd,
    buMk, buIkB, buSpkId, buSpkB, buSpkSig, buOpkB, buPqspkId, buPqspkB, buPqspkSig,
    hdMk, hdIkAPk, hdEkAPk, hdSpkId, hdOpkId, hdPqspkId, hdKemCt, pmHdr, pmEphAPk, pmPqMsg, pmAeadCt, seMk,
    aNone, aInitPrin, aBundle, aPk, aSendFresh, aSendUnfresh, aRecvHonest, aRecvUnfresh,
    saFgSess, saFgCtr, saRootSess, saRootCtr,
    Comp.cost, Expr.cost];
  simp only [Bool.false_eq_true, ↓reduceIte, natEq, nat2Eq, nat3Eq, sidEq, optU32Eq, isSomeE,
    SignalPqxdh.Security.ReductionDsl.AuthHs.eLet, SignalPqxdh.Security.ReductionDsl.AuthHs.eLet2,
    letV, bindV, caseOptV, caseSumV, findMV, mapMV, anyMV, foldMV, eAny, eFind, eMap, eCaseOpt, eCaseSum, v,
    SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV, SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV,
    SignalPqxdh.Security.ReductionDsl.AuthPrf.eCaseOpt, SignalPqxdh.Security.ReductionDsl.AuthPrf.takeKB,
    SignalPqxdh.Security.ReductionDsl.AuthPrf.catB, SignalPqxdh.Security.ReductionDsl.AuthPrf.v,
    SignalPqxdh.Security.ReductionDsl.AuthPrf.queryPrim,
    Comp.iteC, Comp.letC, Comp.caseOptC, Comp.caseSumC,
    Comp.findBoundedM, Comp.anyBoundedM, Comp.mapBoundedM, Comp.foldBoundedM,
    Comp.sampleBytes32, Comp.sampleRandom64, Comp.sampleDrKey96,
    Comp.sampleBytes32C, Comp.sampleRandom64C, Comp.sampleDrKey96C,
    Comp.queryPrim, Comp.queryPrimC, Comp.queryChal, Comp.liftChal, widenB,
    SignalPqxdh.Security.ReductionDsl.AuthHs.Comp.queryDdh,
    Expr.litUnit, Expr.litBool, Expr.litNat, Expr.noneE, Expr.someE,
    Expr.boolNot, Expr.boolAnd, Expr.boolOr, Expr.listNil, Expr.listCons,
    Expr.findBounded, Expr.anyBounded, Expr.mapBounded, Expr.litBytes, Expr.bytesAppend, Expr.bytesCons,
    Expr.bytesWiden, Expr.bytesTakeK, Expr.bytesDrop, Expr.bytesLen, Expr.bytesBeq, Expr.bytesVarint,
    Expr.u32OfNat, Expr.u32Beq,
    pqxdhOps, ReductionDsl.Ops.sum, Sum.elim_inl, Sum.elim_inr,
    SignalPqxdh.LegacyCosted.pqBytesOps, SignalPqxdh.LegacyCosted.pqU32Ops, pqPrimIface, pqGapDhIface,
    pqSigAndDdhIface, SignalPqxdh.LegacyCosted.pqChalIface, SignalPqxdh.LegacyCosted.pqSamplers,
    SignalPqxdh.LegacyCosted.PSamp.cost, SignalPqxdh.LegacyCosted.PSamp.ty, SignalPqxdh.LegacyCosted.PTag.dom,
    SignalPqxdh.LegacyCosted.PTag.cod, SignalPqxdh.LegacyCosted.Ty.wd, SignalPqxdh.LegacyCosted.B,
    SignalPqxdh.LegacyCosted.drKeyT, SignalPqxdh.LegacyCosted.msgKeysT, sigAndDdhOracle, gapDhDdhOracle,
    SignalPqxdh.LegacyCosted.eufCmaSignOracle, SignalPqxdh.LegacyCosted.ChallengerOracle.qCost,
    Comp.cost, Expr.cost, PNat.add_coe, PNat.val_ofNat, Nat.zero_mul, Nat.zero_add, Nat.add_zero,
    List.length_nil, List.length_cons, List.length_replicate, F_X25519_len,
    bits_0, bits_1, bits_32, bits_33, bits_64, bits_96, bits_158, bits_192, bits_1536, bits_1568, bits_1569,
    bits_3168];
  simp (discharger := decide) only [Nat.max_eq_left, Nat.max_eq_right, Nat.reduceAdd]))

local macro "wire_simp" : tactic => `(tactic| (
  (try simp only [authMaxMsgLen_coe, authMaxWireLen_coe, bits_4096, bits_8192, Nat.reduceAdd,
    Nat.reduceDiv, Nat.reduceMul]);
  (try simp (discharger := decide) only [Nat.max_eq_left, Nat.max_eq_right, Nat.reduceAdd]);
  (try simp (discharger := omega) only [Nat.max_eq_right])))

local macro "leg_q_simp" : tactic => `(tactic|
  simp [liftGdhComp, Comp.liftChal, liftBase, patchWithShadowC, rootPatchWithShadowC,
    AuthGapDhK.sampleRootPair64LegC, entryMatchesC, ddhEqOptC, ddhEqC, twoSideC, twoSideOptC, mkSecretPosC,
    SignalPqxdh.Security.ReductionDsl.AuthHs.mkPairPosC, findHonestC, resolveSigPkC, koskBundleOkPowsC,
    koskSenderOkPowsC, lookupSpkSkC,
    findHonestHC, isGameSpkHC, isGameOpkHC, koskBundleOkPowsHC, resolveSigPkHC, bundleLenOkE,
    sendBundleOkB5E, clampBundleB5E, koskSenderOkPowsHC, checkBundleProvExactGdhCH,
    checkBundleSpkHonIdealGdhCH, matchIdealAuthHandshakePreC,
    SignalPqxdh.Security.ReductionDsl.AuthHs.isAdvPowsC,
    SignalPqxdh.Security.ReductionDsl.AuthHs.isGameSpkC,
    SignalPqxdh.Security.ReductionDsl.AuthHs.isGameOpkC,
    sampleMsgKeys80GdhC, letV, bindV, caseOptV, caseSumV, findMV, mapMV, anyMV, foldMV,
    SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV, SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV,
    SignalPqxdh.Security.ReductionDsl.AuthPrf.queryPrim,
    Comp.iteC, Comp.letC, Comp.caseOptC, Comp.caseSumC, Comp.findBoundedM, Comp.anyBoundedM, Comp.mapBoundedM,
    Comp.foldBoundedM,
    Comp.sampleBytes32, Comp.sampleRandom64, Comp.sampleDrKey96, Comp.sampleBytes32C, Comp.sampleRandom64C,
    Comp.sampleDrKey96C, Comp.queryPrim, Comp.queryPrimC, Comp.queryChal,
    SignalPqxdh.Security.ReductionDsl.AuthHs.Comp.queryDdh,
    chalIfaceDdhQueryWeight, chalIfaceSigQueryWeight, chalIfacePrimQueryWeight,
    gdhChalW, gdhPrimW, SignalPqxdh.Security.ReductionDsl.AuthHs.gdhWS,
    SignalPqxdh.Security.ReductionDsl.AuthHs.primW, SignalPqxdh.Security.ReductionDsl.AuthHs.primWS,
    r64W, Comp.queries])

/-! ## Hoisted `sendH` and `recvH` arm bounds -/

set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
set_option linter.unusedSimpArgs false in
private theorem fgM5RecvSendShadowLegCH_cost_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (mapComp tlAuthSigDdh (liftGdhComp (fgM5RecvSendShadowLegCH S F opk))).cost ≤
      1733 * F.K_ro + 9000 * F.K_on + 12000 * min F.K_on S.N_dh + 12000 * F.M_dh + 185000 := by
  have hsplit : (mapComp tlAuthSigDdh (liftGdhComp (fgM5RecvSendShadowLegCH S F opk))).cost ≤
      (mapComp tlAuthSigDdh (liftGdhComp (fgM5RecvSendShadowLegCH S { F with K_ro := 0 } opk))).cost +
        (1350 * F.K_ro + (383 * F.K_ro + 0)) := by
    dsimp only [fgM5RecvSendShadowLegCH, fgM5RecvSendShadowCH]
    repeat' first
      | apply acost_letV | apply acost_ite_r | apply acost_caseOpt_r | apply acost_bind_r
      | refine acost_bind_lr (patchWithShadowC_atomic_cost_split F.K_ro _ _ _ _) ?_
      | refine acost_bind_lr (rootPatchWithShadowC_atomic_cost_split F.K_ro _ _ _ _ _) ?_
      | exact Nat.le_add_right _ 0
  have hc0 : (fgM5RecvSendShadowLegCH S { F with K_ro := 0 } opk).cost ≤
      90000 + 4500 * F.K_on + 6000 * min F.K_on S.N_dh + 6000 * F.M_dh := by
    clear hsplit
    cases opk <;> (simp only [fgM5RecvSendShadowLegCH, fgM5RecvSendShadowCH]; leg_cost_simp; wire_simp; omega)
  have hr64 : (fgM5RecvSendShadowLegCH S { F with K_ro := 0 } opk).queries (fun _ => 0) r64W = 0 := by
    cases opk <;> (simp only [fgM5RecvSendShadowLegCH, fgM5RecvSendShadowCH]; leg_q_simp)
  have hcost := mapComp_liftGdhComp_cost_le (fgM5RecvSendShadowLegCH S { F with K_ro := 0 } opk)
  omega

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
private theorem fgM5RecvSendShadowLegCH_q_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (mapComp tlAuthSigDdh (liftGdhComp (fgM5RecvSendShadowLegCH S F opk))).queries
      authChalIfaceDdhQueryWeight (fun _ => 0) ≤ 5 * F.K_ro ∧
    (mapComp tlAuthSigDdh (liftGdhComp (fgM5RecvSendShadowLegCH S F opk))).queries
      authChalIfaceSigQueryWeight (fun _ => 0) = 0 ∧
    (mapComp tlAuthSigDdh (liftGdhComp (fgM5RecvSendShadowLegCH S F opk))).queries
      authChalIfacePrimQueryWeight (fun _ => 0) ≤ 45 + 18 * min F.K_on S.N_dh + 6 * F.M_dh := by
  have hddh0 : (liftGdhComp (fgM5RecvSendShadowLegCH S F opk)).queries chalIfaceDdhQueryWeight (fun _ => 0) ≤
      5 * F.K_ro := by
    cases opk <;> (simp only [fgM5RecvSendShadowLegCH, fgM5RecvSendShadowCH]; leg_q_simp; omega)
  have hprim0 : (liftGdhComp (fgM5RecvSendShadowLegCH S F opk)).queries chalIfacePrimQueryWeight (fun _ => 0) ≤
      45 + 18 * min F.K_on S.N_dh + 6 * F.M_dh := by
    cases opk <;> (simp only [fgM5RecvSendShadowLegCH, fgM5RecvSendShadowCH]; leg_q_simp; omega)
  have hddh := mapComp_ddh_le (liftGdhComp (fgM5RecvSendShadowLegCH S F opk))
  have hprim := mapComp_prim_le (liftGdhComp (fgM5RecvSendShadowLegCH S F opk))
  exact ⟨by omega, liftGdhComp_atomic_sig_zero _, by omega⟩

set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
set_option linter.unusedSimpArgs false in
private theorem fgM5RecvShadowBH_cost_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (mapComp tlAuthSigDdh (liftGdhComp (fgM5RecvShadowBH S F opk))).cost ≤
      1733 * F.K_ro + 7000 * F.K_on + 12000 * min F.K_on S.N_dh +
        7000 * min F.K_on S.N_send_tot + 185000 := by
  have hsplit : (mapComp tlAuthSigDdh (liftGdhComp (fgM5RecvShadowBH S F opk))).cost ≤
      (mapComp tlAuthSigDdh (liftGdhComp (fgM5RecvShadowBH S { F with K_ro := 0 } opk))).cost +
        (1350 * F.K_ro + (383 * F.K_ro + 0)) := by
    dsimp only [fgM5RecvShadowBH, fgM5RecvShadowCH]
    repeat' first
      | apply acost_letV | apply acost_ite_r | apply acost_caseOpt_r | apply acost_caseOpt_l
      | apply acost_bind_r
      | refine acost_bind_lr (patchWithShadowC_atomic_cost_split F.K_ro _ _ _ _) ?_
      | refine acost_bind_lr (rootPatchWithShadowC_atomic_cost_split F.K_ro _ _ _ _ _) ?_
      | exact Nat.le_add_right _ 0
  have hc0 : (fgM5RecvShadowBH S { F with K_ro := 0 } opk).cost ≤
      90000 + 3500 * F.K_on + 6000 * min F.K_on S.N_dh + 4500 * min F.K_on S.N_send_tot := by
    clear hsplit
    cases opk <;> (simp only [fgM5RecvShadowBH, fgM5RecvShadowCH]; leg_cost_simp; wire_simp; omega)
  have hr64 : (fgM5RecvShadowBH S { F with K_ro := 0 } opk).queries (fun _ => 0) r64W = 0 := by
    cases opk <;> (simp only [fgM5RecvShadowBH, fgM5RecvShadowCH]; leg_q_simp)
  have hcost := mapComp_liftGdhComp_cost_le (fgM5RecvShadowBH S { F with K_ro := 0 } opk)
  omega

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
private theorem fgM5RecvShadowBH_q_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (mapComp tlAuthSigDdh (liftGdhComp (fgM5RecvShadowBH S F opk))).queries
      authChalIfaceDdhQueryWeight (fun _ => 0) ≤ 5 * F.K_ro ∧
    (mapComp tlAuthSigDdh (liftGdhComp (fgM5RecvShadowBH S F opk))).queries
      authChalIfaceSigQueryWeight (fun _ => 0) = 0 ∧
    (mapComp tlAuthSigDdh (liftGdhComp (fgM5RecvShadowBH S F opk))).queries
      authChalIfacePrimQueryWeight (fun _ => 0) ≤
      45 + 6 * min F.K_on S.N_dh + 10 * min F.K_on S.N_send_tot := by
  have hddh0 : (liftGdhComp (fgM5RecvShadowBH S F opk)).queries chalIfaceDdhQueryWeight (fun _ => 0) ≤
      5 * F.K_ro := by
    cases opk <;> (simp only [fgM5RecvShadowBH, fgM5RecvShadowCH]; leg_q_simp; omega)
  have hprim0 : (liftGdhComp (fgM5RecvShadowBH S F opk)).queries chalIfacePrimQueryWeight (fun _ => 0) ≤
      45 + 6 * min F.K_on S.N_dh + 10 * min F.K_on S.N_send_tot := by
    cases opk <;> (simp only [fgM5RecvShadowBH, fgM5RecvShadowCH]; leg_q_simp; omega)
  have hddh := mapComp_ddh_le (liftGdhComp (fgM5RecvShadowBH S F opk))
  have hprim := mapComp_prim_le (liftGdhComp (fgM5RecvShadowBH S F opk))
  exact ⟨by omega, liftGdhComp_atomic_sig_zero _, by omega⟩

private theorem min_K_on_N_send_tot_le_M_sess (S : Setup) (b : QueryBudget) :
    let F := AuthKindFuels.ofBudget S b
    min F.K_on S.N_send_tot ≤ F.M_sess := by
  intro F
  change min F.K_on S.N_send_tot ≤ min F.M_on S.N_sess_tot
  have hK : F.K_on = F.M_on := AuthKindFuels.K_on_eq_M_on S b
  have hS : S.N_send_tot ≤ S.N_sess_tot := by unfold Setup.N_sess_tot; omega
  omega

theorem a1gRecvArm_sendH_bounds (S : Setup) (b : QueryBudget) (opk : Bool) :
    let F := AuthKindFuels.ofBudget S b
    (a1gRecvArm_sendH S F opk).cost ≤
      1733 * F.K_ro + 9500 * F.K_on + 24000 * F.M_dh + 7000 * F.M_sess + 190000 ∧
    (a1gRecvArm_sendH S F opk).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 5 * F.K_ro ∧
    (a1gRecvArm_sendH S F opk).queries authChalIfaceSigQueryWeight samplerZeroQueryWeight = 0 ∧
    (a1gRecvArm_sendH S F opk).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      176 + 32 * S.N_dh + 16 * S.N_sess_tot := by
  intro F
  have hHaltC := a1gHaltGuard2E_cost_le F.K_on
    (.fst (.fst (.fst (.fst (.v1 : Expr pqAtomicOps [authSendQAtomicTy, a1g2RecvShadowStTy, authQueryAtomicTy] _)))))
    (.snd (.fst (.fst (.fst .v1))))
  have hC := fgM5RecvSendShadowLegCH_cost_le S F opk
  have hQ := fgM5RecvSendShadowLegCH_q_le S F opk
  have hMdh : min F.K_on S.N_dh = F.M_dh := AuthKindFuels.min_K_on_N_dh S b
  have hMdhLe : F.M_dh ≤ S.N_dh := Nat.min_le_right _ _
  have hLiftC := liftGdh1_cost (fgM5RecvSendShadowLegCH S F opk)
    (.pair (.snd (.fst (.fst (.fst (.v1 : Expr pqAtomicOps [authSendQAtomicTy, a1g2RecvShadowStTy, authQueryAtomicTy] _)))))
      (.pair (auxSessSliceE (.snd (.fst .v1))) (.pair (.snd .v1) .v0)))
  have hLiftQd := liftGdh1_queries (fgM5RecvSendShadowLegCH S F opk)
    (.pair (.snd (.fst (.fst (.fst (.v1 : Expr pqAtomicOps [authSendQAtomicTy, a1g2RecvShadowStTy, authQueryAtomicTy] _)))))
      (.pair (auxSessSliceE (.snd (.fst .v1))) (.pair (.snd .v1) .v0))) authChalIfaceDdhQueryWeight
  have hLiftQs := liftGdh1_queries (fgM5RecvSendShadowLegCH S F opk)
    (.pair (.snd (.fst (.fst (.fst (.v1 : Expr pqAtomicOps [authSendQAtomicTy, a1g2RecvShadowStTy, authQueryAtomicTy] _)))))
      (.pair (auxSessSliceE (.snd (.fst .v1))) (.pair (.snd .v1) .v0))) authChalIfaceSigQueryWeight
  have hLiftQp := liftGdh1_queries (fgM5RecvSendShadowLegCH S F opk)
    (.pair (.snd (.fst (.fst (.fst (.v1 : Expr pqAtomicOps [authSendQAtomicTy, a1g2RecvShadowStTy, authQueryAtomicTy] _)))))
      (.pair (auxSessSliceE (.snd (.fst .v1))) (.pair (.snd .v1) .v0))) authChalIfacePrimQueryWeight
  rw [hMdh] at hC hQ
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [a1gRecvArm_sendH, Comp.cost]
    rw [hLiftC]
    simp only [aNoneAtomicE, auxSessSliceE, auxPutSessSliceE,
      auxFgSessE, auxFgCtrE, auxFgRoAvlE, auxFgRootSessE, auxFgRootCtrE, auxFgRootRoAvlE,
      auxRawAvlE, fgAuxMkE, Expr.cost, Expr.v0, Expr.v1, Expr.v2] at hHaltC ⊢
    generalize (a1gHaltGuard2E F.K_on _ _).cost = ch at hHaltC ⊢
    generalize (mapComp tlAuthSigDdh (liftGdhComp (fgM5RecvSendShadowLegCH S F opk))).cost = cl at hC ⊢
    clear * - hHaltC hC
    omega
  · dsimp only [a1gRecvArm_sendH, Comp.queries]; rw [hLiftQd, Nat.add_zero, Nat.max_eq_right (Nat.zero_le _)]; exact hQ.1
  · dsimp only [a1gRecvArm_sendH, Comp.queries]; rw [hLiftQs, Nat.add_zero, Nat.max_eq_right (Nat.zero_le _)]; exact hQ.2.1
  · dsimp only [a1gRecvArm_sendH, Comp.queries]; rw [hLiftQp, Nat.add_zero, Nat.max_eq_right (Nat.zero_le _)]; exact hQ.2.2.trans (by clear * - hMdhLe; omega)

theorem a1gRecvArm_recvH_bounds (S : Setup) (b : QueryBudget) (opk : Bool) :
    let F := AuthKindFuels.ofBudget S b
    (a1gRecvArm_recvH S F opk).cost ≤
      1733 * F.K_ro + 9500 * F.K_on + 24000 * F.M_dh + 7000 * F.M_sess + 190000 ∧
    (a1gRecvArm_recvH S F opk).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 5 * F.K_ro ∧
    (a1gRecvArm_recvH S F opk).queries authChalIfaceSigQueryWeight samplerZeroQueryWeight = 0 ∧
    (a1gRecvArm_recvH S F opk).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      176 + 32 * S.N_dh + 16 * S.N_sess_tot := by
  intro F
  have hHaltC := a1gHaltGuard2E_cost_le F.K_on
    (.fst (.fst (.fst (.fst (.v1 : Expr pqAtomicOps [authRecvQAtomicTy, a1g2RecvShadowStTy, authQueryAtomicTy] _)))))
    (.snd (.fst (.fst (.fst .v1))))
  have hC := fgM5RecvShadowBH_cost_le S F opk
  have hQ := fgM5RecvShadowBH_q_le S F opk
  have hMdh : min F.K_on S.N_dh = F.M_dh := AuthKindFuels.min_K_on_N_dh S b
  have hMdhLe : F.M_dh ≤ S.N_dh := Nat.min_le_right _ _
  have hSendLe : min F.K_on S.N_send_tot ≤ F.M_sess := min_K_on_N_send_tot_le_M_sess S b
  have hMsessLe : F.M_sess ≤ S.N_sess_tot := Nat.min_le_right _ _
  have hLiftC := liftGdh1_cost (fgM5RecvShadowBH S F opk)
    (.pair (.snd (.fst (.fst (.fst (.v1 : Expr pqAtomicOps [authRecvQAtomicTy, a1g2RecvShadowStTy, authQueryAtomicTy] _)))))
      (.pair (auxSessSliceE (.snd (.fst .v1))) (.pair (.snd .v1) .v0)))
  have hLiftQd := liftGdh1_queries (fgM5RecvShadowBH S F opk)
    (.pair (.snd (.fst (.fst (.fst (.v1 : Expr pqAtomicOps [authRecvQAtomicTy, a1g2RecvShadowStTy, authQueryAtomicTy] _)))))
      (.pair (auxSessSliceE (.snd (.fst .v1))) (.pair (.snd .v1) .v0))) authChalIfaceDdhQueryWeight
  have hLiftQs := liftGdh1_queries (fgM5RecvShadowBH S F opk)
    (.pair (.snd (.fst (.fst (.fst (.v1 : Expr pqAtomicOps [authRecvQAtomicTy, a1g2RecvShadowStTy, authQueryAtomicTy] _)))))
      (.pair (auxSessSliceE (.snd (.fst .v1))) (.pair (.snd .v1) .v0))) authChalIfaceSigQueryWeight
  have hLiftQp := liftGdh1_queries (fgM5RecvShadowBH S F opk)
    (.pair (.snd (.fst (.fst (.fst (.v1 : Expr pqAtomicOps [authRecvQAtomicTy, a1g2RecvShadowStTy, authQueryAtomicTy] _)))))
      (.pair (auxSessSliceE (.snd (.fst .v1))) (.pair (.snd .v1) .v0))) authChalIfacePrimQueryWeight
  rw [hMdh] at hC hQ
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [a1gRecvArm_recvH, Comp.cost]
    rw [hLiftC]
    simp only [aNoneAtomicE, auxSessSliceE, auxPutSessSliceE,
      auxFgSessE, auxFgCtrE, auxFgRoAvlE, auxFgRootSessE, auxFgRootCtrE, auxFgRootRoAvlE,
      auxRawAvlE, fgAuxMkE, Expr.cost, Expr.v0, Expr.v1, Expr.v2] at hHaltC ⊢
    generalize (a1gHaltGuard2E F.K_on _ _).cost = ch at hHaltC ⊢
    generalize (mapComp tlAuthSigDdh (liftGdhComp (fgM5RecvShadowBH S F opk))).cost = cl at hC ⊢
    clear * - hHaltC hC hSendLe
    omega
  · dsimp only [a1gRecvArm_recvH, Comp.queries]; rw [hLiftQd, Nat.add_zero, Nat.max_eq_right (Nat.zero_le _)]; exact hQ.1
  · dsimp only [a1gRecvArm_recvH, Comp.queries]; rw [hLiftQs, Nat.add_zero, Nat.max_eq_right (Nat.zero_le _)]; exact hQ.2.1
  · dsimp only [a1gRecvArm_recvH, Comp.queries]; rw [hLiftQp, Nat.add_zero, Nat.max_eq_right (Nat.zero_le _)]; exact hQ.2.2.trans (by clear * - hMdhLe hSendLe hMsessLe; omega)

/-! ## Non-session arm prim projection & whole-handle bounds -/

private theorem dispatchAuthQ_queries_arm_le {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig}
    {qE : Expr pqAtomicOps Γ authQueryAtomicTy}
    {a1 a2 : Comp pqAtomicOps pqAuthSigAndDdhIface (.nat :: Γ) out}
    {a3 : Comp pqAtomicOps pqAuthSigAndDdhIface (.prod .nat .nat :: Γ) out}
    {a4 : Comp pqAtomicOps pqAuthSigAndDdhIface (.prod .nat (.prod .nat .nat) :: Γ) out}
    {a5 a6 : Comp pqAtomicOps pqAuthSigAndDdhIface (authSendQAtomicTy :: Γ) out}
    {a7 a8 : Comp pqAtomicOps pqAuthSigAndDdhIface (authRecvQAtomicTy :: Γ) out}
    {a9 : Comp pqAtomicOps pqAuthSigAndDdhIface (PB 192 :: Γ) out}
    {a10 : Comp pqAtomicOps pqAuthSigAndDdhIface (.prod (PB 32) (PB 32) :: Γ) out}
    {a11 : Comp pqAtomicOps pqAuthSigAndDdhIface (.unit :: Γ) out}
    {a12 : Comp pqAtomicOps pqAuthSigAndDdhIface (PB 32 :: Γ) out}
    {Q : ℕ}
    (h : (dispatchAuthQ qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12).queries
      authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q) :
    a1.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q ∧
    a2.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q ∧
    a3.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q ∧
    a4.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q ∧
    a9.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q ∧
    a10.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q ∧
    a11.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q ∧
    a12.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q := by
  simp only [dispatchAuthQ, Comp.queries, compRename_queries, max_le_iff] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
    h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Non-session-only clone of `a1g2RecvKindHandleH` (session arms replaced by trivial `ret`). -/
@[expose] def a1g2RecvKindHandleNS (S : Setup) (b : QueryBudget) :
    Comp pqAtomicOps pqAuthSigAndDdhIface [a1g2RecvShadowStTy, authQueryAtomicTy]
      (.prod authRespAtomicTy a1g2RecvShadowStTy) :=
  let F := AuthKindFuels.ofBudget S b
  dispatchAuthQ .v1
    (a1gRecvLiftA1gArm (a1gArm_initPrin F))
    (a1gRecvLiftA1gArm (a1gArm_corrupt F))
    (a1gRecvLiftA1gArm (a1gArm_genSPKH F))
    (a1gRecvLiftA1gArm (a1gArm_genOPK F))
    (.ret (.pair aNoneAtomicE .v1))
    (.ret (.pair aNoneAtomicE .v1))
    (.ret (.pair aNoneAtomicE .v1))
    (.ret (.pair aNoneAtomicE .v1))
    (a1gRecvLiftA1gArm (a1gArm_roQuery F))
    (a1gRecvLiftA1gArm (a1gArm_roRootQueryH F))
    (a1gRecvLiftA1gArm (a1gArm_revealDh F))
    (a1gRecvLiftA1gArm (a1gArm_registerKey F))

private theorem dispatchAuthQEval_eq_of_not_session {S : Setup} {Γ : List (Ty pqAtomicSig)}
    {out : Ty pqAtomicSig} (ρ : _root_.ReductionDsl.Env Γ) (t : AuthQuery S)
    (ht : isAuthSessionQ t = false)
    (a1 a2 : Comp pqAtomicOps pqAuthSigAndDdhIface (.nat :: Γ) out)
    (a3 : Comp pqAtomicOps pqAuthSigAndDdhIface (.prod .nat .nat :: Γ) out)
    (a4 : Comp pqAtomicOps pqAuthSigAndDdhIface (.prod .nat (.prod .nat .nat) :: Γ) out)
    (a5 a6 a5' a6' : Comp pqAtomicOps pqAuthSigAndDdhIface (authSendQAtomicTy :: Γ) out)
    (a7 a8 a7' a8' : Comp pqAtomicOps pqAuthSigAndDdhIface (authRecvQAtomicTy :: Γ) out)
    (a9 : Comp pqAtomicOps pqAuthSigAndDdhIface (PB 192 :: Γ) out)
    (a10 : Comp pqAtomicOps pqAuthSigAndDdhIface (.prod (PB 32) (PB 32) :: Γ) out)
    (a11 : Comp pqAtomicOps pqAuthSigAndDdhIface (.unit :: Γ) out)
    (a12 : Comp pqAtomicOps pqAuthSigAndDdhIface (PB 32 :: Γ) out) :
    dispatchAuthQEval ρ t a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 =
      dispatchAuthQEval ρ t a1 a2 a3 a4 a5' a6' a7' a8' a9 a10 a11 a12 := by
  dsimp only [dispatchAuthQEval]
  rw [authQenc_eq t]
  cases t <;> simp only [isAuthSessionQ, Bool.true_eq_false] at ht <;> rfl

theorem a1g2RecvKindHandleH_eval_NS (S : Setup) (b : QueryBudget)
    (s : a1g2RecvShadowStTy.denote) (t : AuthQuery S) (ht : isAuthSessionQ t = false) :
    (a1g2RecvKindHandleH S b).eval (.cons s (.cons ((authCodec S).qenc t) .nil)) =
      (a1g2RecvKindHandleNS S b).eval (.cons s (.cons ((authCodec S).qenc t) .nil)) := by
  dsimp only [a1g2RecvKindHandleH, a1g2RecvKindHandleNS]
  rw [dispatchAuthQ_eval_qenc .v1 (.cons s (.cons ((authCodec S).qenc t) .nil)) t rfl,
    dispatchAuthQ_eval_qenc .v1 (.cons s (.cons ((authCodec S).qenc t) .nil)) t rfl]
  exact dispatchAuthQEval_eq_of_not_session _ t ht _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem a1g2RecvKindHandleNS_primQueries_le (S : Setup) (b : QueryBudget) :
    (a1g2RecvKindHandleNS S b).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 32 := by
  have hNS := dispatchAuthQ_queries_arm_le (a1g2KindHandleNS_primQueries_le S b)
  obtain ⟨h1, h2, h3, h4, h9, h10, h11, h12⟩ := hNS
  let F := AuthKindFuels.ofBudget S b
  dsimp only [a1g2RecvKindHandleNS]
  refine dispatchAuthQ_queries_le (qE := .v1)
    (a1gRecvLiftA1gArm (a1gArm_initPrin F)) (a1gRecvLiftA1gArm (a1gArm_corrupt F))
    (a1gRecvLiftA1gArm (a1gArm_genSPKH F)) (a1gRecvLiftA1gArm (a1gArm_genOPK F))
    (.ret (.pair aNoneAtomicE .v1)) (.ret (.pair aNoneAtomicE .v1))
    (.ret (.pair aNoneAtomicE .v1)) (.ret (.pair aNoneAtomicE .v1))
    (a1gRecvLiftA1gArm (a1gArm_roQuery F)) (a1gRecvLiftA1gArm (a1gArm_roRootQueryH F))
    (a1gRecvLiftA1gArm (a1gArm_revealDh F)) (a1gRecvLiftA1gArm (a1gArm_registerKey F))
    authChalIfacePrimQueryWeight samplerZeroQueryWeight ?_ ?_ ?_ ?_
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) ?_ ?_ ?_ ?_
  · rw [a1gRecvLiftA1gArm_queries]; exact h1
  · rw [a1gRecvLiftA1gArm_queries]; exact h2
  · rw [a1gRecvLiftA1gArm_queries]; exact h3
  · rw [a1gRecvLiftA1gArm_queries]; exact h4
  · rw [a1gRecvLiftA1gArm_queries]; exact h9
  · rw [a1gRecvLiftA1gArm_queries]; exact h10
  · rw [a1gRecvLiftA1gArm_queries]; exact h11
  · rw [a1gRecvLiftA1gArm_queries]; exact h12

theorem a1g2RecvKindHandleH_primQueries_le (S : Setup) (b : QueryBudget) :
    (a1g2RecvKindHandleH S b).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      176 + 32 * S.N_dh + 16 * S.N_sess_tot := by
  have hNS := dispatchAuthQ_queries_arm_le (a1g2KindHandleNS_primQueries_le S b)
  obtain ⟨h1, h2, h3, h4, h9, h10, h11, h12⟩ := hNS
  let F := AuthKindFuels.ofBudget S b
  have h5 := (a1gRecvArm_sendH_bounds S b true).2.2.2
  have h6 := (a1gRecvArm_sendH_bounds S b false).2.2.2
  have h7 := (a1gRecvArm_recvH_bounds S b true).2.2.2
  have h8 := (a1gRecvArm_recvH_bounds S b false).2.2.2
  dsimp only [a1g2RecvKindHandleH]
  refine dispatchAuthQ_queries_le (qE := .v1)
    (a1gRecvLiftA1gArm (a1gArm_initPrin F)) (a1gRecvLiftA1gArm (a1gArm_corrupt F))
    (a1gRecvLiftA1gArm (a1gArm_genSPKH F)) (a1gRecvLiftA1gArm (a1gArm_genOPK F))
    (a1gRecvArm_sendH S F true) (a1gRecvArm_sendH S F false)
    (a1gRecvArm_recvH S F true) (a1gRecvArm_recvH S F false)
    (a1gRecvLiftA1gArm (a1gArm_roQuery F)) (a1gRecvLiftA1gArm (a1gArm_roRootQueryH F))
    (a1gRecvLiftA1gArm (a1gArm_revealDh F)) (a1gRecvLiftA1gArm (a1gArm_registerKey F))
    authChalIfacePrimQueryWeight samplerZeroQueryWeight ?_ ?_ ?_ ?_ h5 h6 h7 h8 ?_ ?_ ?_ ?_
  · rw [a1gRecvLiftA1gArm_queries]; exact h1.trans (by omega)
  · rw [a1gRecvLiftA1gArm_queries]; exact h2.trans (by omega)
  · rw [a1gRecvLiftA1gArm_queries]; exact h3.trans (by omega)
  · rw [a1gRecvLiftA1gArm_queries]; exact h4.trans (by omega)
  · rw [a1gRecvLiftA1gArm_queries]; exact h9.trans (by omega)
  · rw [a1gRecvLiftA1gArm_queries]; exact h10.trans (by omega)
  · rw [a1gRecvLiftA1gArm_queries]; exact h11.trans (by omega)
  · rw [a1gRecvLiftA1gArm_queries]; exact h12.trans (by omega)

theorem a1g2RecvKindHandleH_ddhQueries_le (S : Setup) (b : QueryBudget) :
    (a1g2RecvKindHandleH S b).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤
      5 * b.q_total := by
  let F := AuthKindFuels.ofBudget S b
  have hF : AuthKindFuels.ofBudget S b = F := rfl
  have hKroLe : F.K_ro ≤ b.q_total := AuthKindFuels.K_ro_le_q_total S b
  have hKonLe : F.K_on ≤ b.q_total := AuthKindFuels.K_on_le_q_total S b
  have h5 := (a1gRecvArm_sendH_bounds S b true).2.1
  have h6 := (a1gRecvArm_sendH_bounds S b false).2.1
  have h7 := (a1gRecvArm_recvH_bounds S b true).2.1
  have h8 := (a1gRecvArm_recvH_bounds S b false).2.1
  dsimp only at h5 h6 h7 h8; rw [hF] at h5 h6 h7 h8
  have liftQ : ∀ {qTy : Ty pqAtomicSig}
      (arm : Comp pqAtomicOps pqAuthSigAndDdhIface [qTy, a1g2ShadowStTy, authQueryAtomicTy]
        (.prod authRespAtomicTy a1g2ShadowStTy)) {N : ℕ},
      arm.queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ N →
      (a1gRecvLiftA1gArm arm).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ N :=
    fun {_} arm {_} hN => (a1gRecvLiftA1gArm_queries arm authChalIfaceDdhQueryWeight).le.trans hN
  dsimp only [a1g2RecvKindHandleH]; rw [hF]
  exact dispatchAuthQ_queries_le (qE := .v1)
    (a1gRecvLiftA1gArm (a1gArm_initPrin F)) (a1gRecvLiftA1gArm (a1gArm_corrupt F))
    (a1gRecvLiftA1gArm (a1gArm_genSPKH F)) (a1gRecvLiftA1gArm (a1gArm_genOPK F))
    (a1gRecvArm_sendH S F true) (a1gRecvArm_sendH S F false)
    (a1gRecvArm_recvH S F true) (a1gRecvArm_recvH S F false)
    (a1gRecvLiftA1gArm (a1gArm_roQuery F)) (a1gRecvLiftA1gArm (a1gArm_roRootQueryH F))
    (a1gRecvLiftA1gArm (a1gArm_revealDh F)) (a1gRecvLiftA1gArm (a1gArm_registerKey F))
    authChalIfaceDdhQueryWeight samplerZeroQueryWeight
    (liftQ _ ((a1gArm_initPrin_ddh_le F).trans (by omega)))
    (liftQ _ ((a1gArm_corrupt_ddh_le F).trans (by omega)))
    (liftQ _ ((a1gArm_genSPKH_ddh_le F).trans (by omega)))
    (liftQ _ ((a1gArm_genOPK_ddh_le F).trans (by omega)))
    (h5.trans (by omega)) (h6.trans (by omega)) (h7.trans (by omega)) (h8.trans (by omega))
    (liftQ _ ((a1gArm_roQuery_ddh_le F).trans (by omega)))
    (liftQ _ ((a1gArm_roRootQueryH_ddh_le F).trans (by omega)))
    (liftQ _ ((a1gArm_revealDh_ddh_le F).trans (by omega)))
    (liftQ _ ((a1gArm_registerKey_ddh_le F).trans (by omega)))

theorem a1g2RecvKindHandleH_cost_le (S : Setup) (b : QueryBudget) :
    let F := AuthKindFuels.ofBudget S b
    let B₀ := 1800 * F.K_ro + 40000 * F.K_on + 30000 * min F.K_on S.N_dh + 200000
    let B₁ := 4500 * bits F.K_cap + 1375 * F.K_on + 6000
    (a1g2RecvKindHandleH S b).cost ≤ max B₀ B₁ + 26 := by
  intro F B₀ B₁
  have hMdh : min F.K_on S.N_dh = F.M_dh := AuthKindFuels.min_K_on_N_dh S b
  have hMsessLe : F.M_sess ≤ F.K_on := by
    have hK : F.K_on = F.M_on := AuthKindFuels.K_on_eq_M_on S b
    rw [hK]; exact Nat.min_le_left _ _
  have h0 : a1g2Kind0ArmCostBound S F + 15 ≤ max B₀ B₁ :=
    le_trans (by dsimp only [a1g2Kind0ArmCostBound, B₀]; omega) (Nat.le_max_left _ _)
  have h0H : a1g2Kind0ArmCostBoundH S F + 15 ≤ max B₀ B₁ :=
    le_trans (by dsimp only [a1g2Kind0ArmCostBoundH, B₀]; omega) (Nat.le_max_left _ _)
  have h0R : 1733 * F.K_ro + 9500 * F.K_on + 24000 * F.M_dh + 7000 * F.M_sess + 190000 ≤ max B₀ B₁ :=
    le_trans (by dsimp only [B₀]; rw [hMdh]; omega) (Nat.le_max_left _ _)
  have h1 : authKind1ArmCostBound F + 15 ≤ max B₀ B₁ :=
    le_trans (by dsimp only [authKind1ArmCostBound, B₁]; omega) (Nat.le_max_right _ _)
  have h := dispatchAuthQ_cost_le (qE := .v1) (B := max B₀ B₁)
    (a1gRecvLiftA1gArm (a1gArm_initPrin F)) (a1gRecvLiftA1gArm (a1gArm_corrupt F))
    (a1gRecvLiftA1gArm (a1gArm_genSPKH F)) (a1gRecvLiftA1gArm (a1gArm_genOPK F))
    (a1gRecvArm_sendH S F true) (a1gRecvArm_sendH S F false)
    (a1gRecvArm_recvH S F true) (a1gRecvArm_recvH S F false)
    (a1gRecvLiftA1gArm (a1gArm_roQuery F)) (a1gRecvLiftA1gArm (a1gArm_roRootQueryH F))
    (a1gRecvLiftA1gArm (a1gArm_revealDh F)) (a1gRecvLiftA1gArm (a1gArm_registerKey F))
    ((a1gRecvLiftA1gArm_cost_le _).trans ((Nat.add_le_add_right (a1gArm_initPrin_cost_le S F) 15).trans h0))
    ((a1gRecvLiftA1gArm_cost_le _).trans ((Nat.add_le_add_right (a1gArm_corrupt_cost_le S F) 15).trans h0))
    ((a1gRecvLiftA1gArm_cost_le _).trans ((Nat.add_le_add_right (a1gArm_genSPKH_cost_le S F) 15).trans h0H))
    ((a1gRecvLiftA1gArm_cost_le _).trans ((Nat.add_le_add_right (a1gArm_genOPK_cost_le S F) 15).trans h0))
    ((a1gRecvArm_sendH_bounds S b true).1.trans h0R)
    ((a1gRecvArm_sendH_bounds S b false).1.trans h0R)
    ((a1gRecvArm_recvH_bounds S b true).1.trans h0R)
    ((a1gRecvArm_recvH_bounds S b false).1.trans h0R)
    ((a1gRecvLiftA1gArm_cost_le _).trans ((Nat.add_le_add_right (a1gArm_roQuery_cost_le F) 15).trans h1))
    ((a1gRecvLiftA1gArm_cost_le _).trans ((Nat.add_le_add_right (a1gArm_roRootQueryH_cost_le F) 15).trans h1))
    ((a1gRecvLiftA1gArm_cost_le _).trans ((Nat.add_le_add_right (a1gArm_revealDh_cost_le S F) 15).trans h0))
    ((a1gRecvLiftA1gArm_cost_le _).trans ((Nat.add_le_add_right (a1gArm_registerKey_cost_le S F) 15).trans h0))
  dsimp only [a1g2RecvKindHandleH, Expr.v1, Expr.cost] at h ⊢
  exact h.trans (by clear * -; omega)

private theorem pow_two_ge_two_mul (k : ℕ) (hk : 1 ≤ k) : 2 * k ≤ 2 ^ k := by
  induction k with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · decide
    · have ih' := ih (by omega)
      have hEq : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by ring
      omega

private theorem bits_three_mul_add_one_le (q : ℕ) : bits (3 * q + 1) ≤ 2 * q + 2 := by
  unfold bits
  by_cases hn : 3 * q + 1 < 2
  · have hq : q = 0 := by omega
    subst hq; decide
  · have hlog : 1 ≤ Nat.log 2 (3 * q + 1) := Nat.log_pos (by omega) (by omega)
    have h1 := pow_two_ge_two_mul (Nat.log 2 (3 * q + 1)) hlog
    have h2 : 2 ^ Nat.log 2 (3 * q + 1) ≤ 3 * q + 1 := Nat.pow_log_le_self 2 (by omega)
    omega

theorem a1g2RecvKindHandleH_cost_unsplit_le (S : Setup) (b : QueryBudget) :
    (a1g2RecvKindHandleH S b).cost ≤
      42000 * b.q_total + 30000 * min b.q_total S.N_dh + 209026 := by
  have hH := a1g2RecvKindHandleH_cost_le S b
  dsimp only at hH
  have hKon : (AuthKindFuels.ofBudget S b).K_on ≤ b.q_total := AuthKindFuels.K_on_le_q_total S b
  have hKro : (AuthKindFuels.ofBudget S b).K_ro ≤ b.q_total := AuthKindFuels.K_ro_le_q_total S b
  have hDh : min (AuthKindFuels.ofBudget S b).K_on S.N_dh ≤ min b.q_total S.N_dh := by omega
  have hCapB : bits (AuthKindFuels.ofBudget S b).K_cap ≤ 2 * b.q_total + 2 := by
    have hCap : (AuthKindFuels.ofBudget S b).K_cap ≤ 3 * b.q_total + 1 := by
      change (AuthKindFuels.ofBudget S b).M_off + 2 * (AuthKindFuels.ofBudget S b).M_on + 1 ≤
        3 * b.q_total + 1
      have h1 : (AuthKindFuels.ofBudget S b).M_off ≤ b.q_total := Nat.min_le_right _ _
      have h2 : (AuthKindFuels.ofBudget S b).M_on ≤ b.q_total := Nat.min_le_right _ _
      omega
    exact le_trans (bits_mono hCap) (bits_three_mul_add_one_le b.q_total)
  have hL : 1800 * (AuthKindFuels.ofBudget S b).K_ro + 40000 * (AuthKindFuels.ofBudget S b).K_on +
      30000 * min (AuthKindFuels.ofBudget S b).K_on S.N_dh + 200000 ≤
      42000 * b.q_total + 30000 * min b.q_total S.N_dh + 209000 := by omega
  have hR : 4500 * bits (AuthKindFuels.ofBudget S b).K_cap +
      1375 * (AuthKindFuels.ofBudget S b).K_on + 6000 ≤
      42000 * b.q_total + 30000 * min b.q_total S.N_dh + 209000 := by omega
  have hM := max_le hL hR
  omega

theorem a1g2RecvKindProgH_totalCost_le_stepCostBudget (S : Setup) (b : QueryBudget) :
    (a1g2RecvKindProgH S b).totalCost b.q_total ≤ stepCostBudget S b := by
  have hInit := a1g2RecvKindInit_cost_le S b
  have hH := a1g2RecvKindHandleH_cost_unsplit_le S b
  have hFin := a1g2RecvKindFinish_cost_le S b
  dsimp only at hFin
  have hOn : (AuthKindFuels.ofBudget S b).M_on ≤ b.q_total := Nat.min_le_right _ _
  have hOff : (AuthKindFuels.ofBudget S b).M_off ≤ b.q_total := Nat.min_le_right _ _
  have hDh : (AuthKindFuels.ofBudget S b).M_dh ≤ min b.q_total S.N_dh := by
    change min (AuthKindFuels.ofBudget S b).M_on S.N_dh ≤ min b.q_total S.N_dh; omega
  have hSess : (AuthKindFuels.ofBudget S b).M_sess ≤ min b.q_total S.N_sess_tot := by
    change min (AuthKindFuels.ofBudget S b).M_on S.N_sess_tot ≤ min b.q_total S.N_sess_tot; omega
  have hHStep : max 1 ((a1g2RecvKindProgH S b).handle.cost + 32) ≤
      42000 * b.q_total + 30000 * min b.q_total S.N_dh + 209058 := by
    rw [Nat.max_eq_right (Nat.le_add_left 1 _)]; exact Nat.add_le_add_right hH 32
  have hHMul := Nat.mul_le_mul_left b.q_total hHStep
  have hFinLe : (a1g2RecvKindFinish S b).cost ≤
      600 + 1300 * b.q_total + 800 * min b.q_total S.N_dh + 500 * min b.q_total S.N_sess_tot +
        130 * (b.q_total * min b.q_total S.N_dh) +
        280 * (min b.q_total S.N_dh) ^ 2 + 40 * (min b.q_total S.N_dh * min b.q_total S.N_sess_tot) := by
    have h1 := Nat.mul_le_mul_left 130 (Nat.mul_le_mul hOn hDh)
    have h3 : 280 * (AuthKindFuels.ofBudget S b).M_dh ^ 2 ≤ 280 * (min b.q_total S.N_dh) ^ 2 :=
      Nat.mul_le_mul_left 280 (by simpa only [sq] using Nat.mul_le_mul hDh hDh)
    have h4 := Nat.mul_le_mul_left 40 (Nat.mul_le_mul hDh hSess)
    omega
  refine le_trans ?_ (_root_.SignalPqxdh.Security.le_stepCostBudget_of_lead_le
    _root_.SignalPqxdh.Security.stepCostLead_floor_le _ _)
  change (a1g2RecvKindInit S b).cost + b.q_total * max 1 ((a1g2RecvKindProgH S b).handle.cost + 32) +
      (a1g2RecvKindFinish S b).cost ≤ _
  generalize min b.q_total S.N_dh = md at hHMul hFinLe ⊢
  generalize min b.q_total S.N_sess_tot = ms at hHMul hFinLe ⊢
  generalize Nat.log 2 S.N_dh = ld at hInit ⊢
  generalize Nat.log 2 S.N_sess_tot = ls
  generalize b.q_total = q at hHMul hFinLe ⊢
  nlinarith [Nat.zero_le (q * ld), Nat.zero_le (q * ls), Nat.zero_le (md ^ 2), Nat.zero_le (md * ms)]

/-! ## Structural two-class `isPrimQuery` cap (`gdhPrimQueryBudget S b`) -/

theorem a1g2RecvKindProgH_primBounded_split (S : Setup) (b : QueryBudget) (q m : ℕ)
    (A : Unit → OracleComp (unifSpec + _root_.SignalPqxdh.authSpec S) Bool)
    (hA : ∀ a, (A a).IsQueryBoundP (isGameQuery (G := _root_.SignalPqxdh.authSpec S)) q)
    (hAH : ∀ a, (A a).IsQueryBoundP (onGame (G := _root_.SignalPqxdh.authSpec S) (fun t => isAuthSessionQ t = true)) m)
    (uv : Bytes × Bytes) :
    ((a1g2RecvKindProgH S b).eval A uv).IsQueryBoundP (fun q => isPrimQuery q = true)
      (32 * (q - min q m) + 16 * (min q m + 1) * (5 * S.N_dh + S.N_sess_tot + 12)) := by
  have hInit : (a1g2RecvKindInit S b).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight = 0 :=
    a1g2RecvKindInit_queries_zero S b authChalIfacePrimQueryWeight chalIfacePrimQueryWeight tlAuthSigDdh_primW
  refine (CostedReduction.queryBound_eval₂ (a1g2RecvKindProgH S b)
    (fun q => isPrimQuery q = true) authChalIfacePrimQueryWeight samplerZeroQueryWeight
    pqAuthSigAndDdhIface_primW_hw pqAuthSigAndDdhIface_fwdU_primBound
    (fun t => isAuthSessionQ t = true) (kL := 32)
    (kH := 16 * (5 * S.N_dh + S.N_sess_tot + 12)) (by omega)
    (fun t s _ => (Comp.queryBound_eval _ _ _ pqAuthSigAndDdhIface_primW_hw
      pqAuthSigAndDdhIface_fwdU_primBound _ _).mono
        ((a1g2RecvKindHandleH_primQueries_le S b).trans (by omega)))
    (fun t s ht => by
      change ((a1g2RecvKindHandleH S b).eval (.cons s (.cons ((authCodec S).qenc t) .nil))).IsQueryBoundP
        (fun q => isPrimQuery q = true) 32
      rw [a1g2RecvKindHandleH_eval_NS S b s t (by simpa using ht)]
      exact (Comp.queryBound_eval _ _ _ pqAuthSigAndDdhIface_primW_hw
        pqAuthSigAndDdhIface_fwdU_primBound _ _).mono (a1g2RecvKindHandleNS_primQueries_le S b))
    A q m hA hAH uv).mono ?_
  dsimp only [a1g2RecvKindProgH]
  rw [hInit]
  have hFin := a1g2RecvKindFinish_prim_le S b
  exact split_arith_kind q (min q m) _ _ (min_le_left _ _) (by omega) (by omega)

theorem a1g2RecvKindProgH_primBounded (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (uv : Bytes × Bytes) :
    IsQueryBoundP (spec := PrimBaseSpec + sigAndDdhSpec)
      ((a1g2RecvKindProgH S b).eval (fun _ => A.1.run) uv)
      (fun q => isPrimQuery q = true) (gdhPrimQueryBudget S b) :=
  (a1g2RecvKindProgH_primBounded_split S b b.q_total (min b.q_on S.N_sess_tot)
    (fun _ => A.1.run) (authAdv_gameBound S b A) (fun _ => authAdv_sessionBound_on S b A) uv).mono
    (le_of_eq (a1g_split_prim_eq_gdhPrimQueryBudget S b))

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvHCost
