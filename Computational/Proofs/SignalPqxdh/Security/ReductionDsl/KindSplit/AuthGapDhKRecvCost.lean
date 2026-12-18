/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecv -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvFix
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostRo
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeGapDhProofs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeyGapDhBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhProofs
import Computational.Proofs.SignalPqxdh.PqFixFacts
import Computational.Proofs.ReductionDsl.AtomicSizeHonest
import Computational.Proofs.ReductionDsl.KindedDispatch

/-!
# Syntactic Cost, Query, Size, and Per-Kind Bounds for `a1g2RecvKindProg`

Proves all six `Auth1KeyCostedReductionBounds` obligations (`totalCost`, `q_sig`, `q_ddh`,
`q_prim`, `GRedBlockBounded`, and `CostBoundedByKind`) for `a1g2RecvKindProg`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvCost

open _root_.SignalPqxdh (Setup QueryBudget primQueryBudget F_X25519)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface pqGapDhIface pqSigAndDdhIface
  gapDhDdhOracle sigAndDdhOracle chalIfaceDdhQueryWeight chalIfaceSigQueryWeight
  chalIfacePrimQueryWeight B)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface authCodec)
open _root_.SignalPqxdh.Security (stepCostBudget stepCostBudgetSplit GRedBlockBounded
  authQueryKind authKindCounts authChalIfaceSigQueryWeight authChalIfaceDdhQueryWeight
  authChalIfacePrimQueryWeight samplerZeroQueryWeight)
open _root_.ReductionDsl (Ty Var Expr Comp CostedReduction bits bits_mono reductionSizeBudget
  pqAtomicSig pqAtomicOps PB AtomicPureOp atomicPureOps pqAtomicSamplers atomicBaseSamplers
  unifSamplers AtomicBaseUnif)
open _root_.Computational.Proofs.ReductionDsl.AtomicSizeHonest (pqAtomicSamplers_sizeHonest)
open _root_.Computational.Proofs.ReductionDsl.KindedDispatch (costBoundedByKind_fin2_of_armCosts)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (
  AtomicIface embedTy embedCtx mapExpr mapOpExpr mapComp compRename mapSamp mapSampH mapSampCast castLegacySamp
  aiAuthSigDdh tlAuthSigDdh r64W sampR64W
  compRename_cost compRename_queries compRename_size
  mapComp_cost_two_mul_le mapComp_cost_eleven_mul_le mapComp_queries_le mapComp_size_le
  tlAuthSigDdh_primW tlAuthSigDdh_sigW tlAuthSigDdh_ddhW tlAuthSigDdh_sizeLe
  samplerZeroQueryWeight_eq exprLitSize compLitSize pqOpLitSize
  one_le_pqAuthChalIface_qCost one_le_sigAndDdhOracle_qCost one_le_pqAtomicSamplers_sCost
  gredBlockBounded_atomic_of_totalCost_le)
open _root_.SignalPqxdh.Security.ReductionDsl (authStateTy authRespTy drKeyTy fgPosTy fgPatchEntryTy)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (liftBase)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (liftGdhComp
  wSig1Key wDdh1Key wPrim1Key wsZero1Key)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (
  iasMk iasIkAPk iasPeerIkPk iasPeerSpkPk iasPeerOpkPk? iasEkAPk iasPeerPqspkPk iasKemCt
  iasEphAPk iasSpqrSalt? iasDrKey iasRk1 iasCk1_1 sameSaltKeyE saltBytesE widenB
  matchIdealAuthHandshakeC boolOr bytesBeq hdrIkAPk hdrEkAPk hdrKemCt litB)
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
  fsBase fsL fsRootL fsRaw fsLog fsResp fsPows fsUpd pa2U pa2V pa2Role pkP1 pkP2 pkP3 pkP4 pkSs
  feDk reRk rePos reRk1 reCk q4 mkSecretPosC twoSideC twoSideOptC ddhEqC ddhEqOptC entryMatchesC
  koskBundleOkPowsC koskSenderOkPowsC lookupSpkSkC logScan2C findMap2C respCand2C
  sampleRole2C sampleSpkPair2C fgInit2Dsl a1g2InitDsl
  a1g_liftGdhComp_queries_ddh a1g_liftGdhComp_queries_prim
  queries_queryDdh_chal queries_queryDdh_prim gdhChalW gdhPrimW bits_0 bits_1)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  AuthKindFuels wk1 authQueryAtomicTy authSendQAtomicTy authRecvQAtomicTy authRespAtomicTy
  aNoneAtomicE dispatchAuthQ)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase (
  dispatchAuthQ_v1_costAt_kind1_le dispatchAuthQ_v1_costAt_kind0_le dispatchAuthQ_cost_le
  dispatchAuthQ_queries_le dispatchAuthQ_size_le)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (
  seqFgEntryTy seqRootEntryTy a1g2ShadowStTy
  auxFgSessE auxFgCtrE auxFgRoAvlE auxFgRootSessE auxFgRootCtrE auxFgRootRoAvlE auxRawAvlE fgAuxMkE
  auxSessSliceE auxPutSessSliceE emptyFgAuthShadowAuxE
  liftCs1 liftGdh1 saFgSess saFgCtr saRootSess saRootCtr
  patchWithShadowC rootPatchWithShadowC a1gHaltGuard2E
  a1gHaltGuard2E_cost_le a1gHaltGuard2E_size_le
  a1gArm_initPrin a1gArm_corrupt a1gArm_genSPK a1gArm_genOPK
  a1gArm_roQuery a1gArm_roRootQuery a1gArm_revealDh a1gArm_registerKey
  a1g2KindInit)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostRo (
  authKind1ArmCostBound authKind1ArmSizeBound
  a1gArm_roQuery_cost_le a1gArm_roQuery_ddh_le a1gArm_roQuery_sig_eq a1gArm_roQuery_prim_le a1gArm_roQuery_size_le
  a1gArm_roRootQuery_cost_le a1gArm_roRootQuery_ddh_le a1gArm_roRootQuery_sig_eq a1gArm_roRootQuery_prim_le a1gArm_roRootQuery_size_le)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn (
  a1g2Kind0ArmCostBound
  a1gArm_initPrin_cost_le a1gArm_initPrin_ddh_le a1gArm_initPrin_sig_le a1gArm_initPrin_prim_le a1gArm_initPrin_size_sharp_le
  a1gArm_corrupt_cost_le a1gArm_corrupt_ddh_le a1gArm_corrupt_sig_le a1gArm_corrupt_prim_le a1gArm_corrupt_size_sharp_le
  a1gArm_genSPK_cost_le a1gArm_genSPK_ddh_le a1gArm_genSPK_sig_le a1gArm_genSPK_prim_le a1gArm_genSPK_size_sharp_le
  a1gArm_genOPK_cost_le a1gArm_genOPK_ddh_le a1gArm_genOPK_sig_le a1gArm_genOPK_prim_le a1gArm_genOPK_size_sharp_le
  a1gArm_revealDh_cost_le a1gArm_revealDh_ddh_le a1gArm_revealDh_sig_le a1gArm_revealDh_prim_le a1gArm_revealDh_size_sharp_le
  a1gArm_registerKey_cost_le a1gArm_registerKey_ddh_le a1gArm_registerKey_sig_le a1gArm_registerKey_prim_le a1gArm_registerKey_size_sharp_le)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCost (
  a1g2KindInit_cost_le a1g2KindInit_size_le)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecv (
  a1g2RecvShadowStTy a1gRecvLiftA1gArm iasAdG iasAeadCtG iasMsgPlainG iasMsgPlainWireG
  sampleMsgKeys80GdhC checkBundleProvExactGdhC checkBundleSpkHonIdealGdhC
  sampleRoleRecv2C fgInitRecv2Dsl a1g2RecvInitDsl
  fgM5RecvSendShadowC fgM5RecvSendShadowLegC fgM5RecvShadowC fgM5RecvShadowB
  initSendRecDh1CandK fgExtractM5RecvK
  a1gRecvArm_send a1gRecvArm_recv
  a1g2RecvKindInit a1g2RecvKindHandle a1g2RecvKindFinish a1g2RecvKindProg)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvFix (
  a1g2RecvKindProg_fix)

set_option allowUnsafeReducibility true in
attribute [local implicit_reducible]
  _root_.SignalPqxdh.LegacyCosted.sigAndDdhOracle
  _root_.SignalPqxdh.LegacyCosted.gapDhDdhOracle

/-! ## Generic helper lemmas -/

private theorem comp_cost_ai_eq {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (x : Comp pqAtomicOps AtomicLift.aiAuthSigDdh.toIface Γ t) :
    Comp.cost (I := pqAuthSigAndDdhIface) x = Comp.cost (I := AtomicLift.aiAuthSigDdh.toIface) x := rfl

private theorem comp_queries_ai_eq {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (x : Comp pqAtomicOps AtomicLift.aiAuthSigDdh.toIface Γ t) (wq : pqAuthSigAndDdhIface.Tag → ℕ) :
    Comp.queries (I := pqAuthSigAndDdhIface) wq samplerZeroQueryWeight x =
      Comp.queries (I := AtomicLift.aiAuthSigDdh.toIface) wq (fun _ => 0) x := rfl

private theorem comp_size_ai_eq {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (x : Comp pqAtomicOps AtomicLift.aiAuthSigDdh.toIface Γ t) :
    Comp.size (I := pqAuthSigAndDdhIface) x = Comp.size (I := AtomicLift.aiAuthSigDdh.toIface) x := rfl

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

private theorem liftGdh1_size {a out : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqGapDhIface [a] out) (argE : Expr pqAtomicOps Γ (embedTy a)) :
    (liftGdh1 c argE).size = 2 + argE.size + (mapComp tlAuthSigDdh (liftGdhComp c)).size := by
  have h := compRename_size (ξ := fun {_} => wk1 (Γ := Γ)) (mapComp tlAuthSigDdh (liftGdhComp c))
  change (argE.size + 1) + (compRename (fun {_} => wk1) (mapComp tlAuthSigDdh (liftGdhComp c))).size + 1 = _
  omega

private theorem a1gRecvLiftA1gArm_cost_le {qTy : Ty pqAtomicSig}
    (arm : Comp pqAtomicOps pqAuthSigAndDdhIface [qTy, a1g2ShadowStTy, authQueryAtomicTy]
      (.prod authRespAtomicTy a1g2ShadowStTy)) :
    (a1gRecvLiftA1gArm arm).cost ≤ arm.cost + 15 := by
  simp only [a1gRecvLiftA1gArm, Comp.cost, Expr.cost, Expr.v0, Expr.v1, compRename_cost]
  omega

private theorem a1gRecvLiftA1gArm_size_le {qTy : Ty pqAtomicSig}
    (arm : Comp pqAtomicOps pqAuthSigAndDdhIface [qTy, a1g2ShadowStTy, authQueryAtomicTy]
      (.prod authRespAtomicTy a1g2ShadowStTy)) :
    (a1gRecvLiftA1gArm arm).size ≤ arm.size + 15 := by
  simp only [a1gRecvLiftA1gArm, Comp.size, Expr.size, Expr.v0, Expr.v1, compRename_size]
  omega

private theorem a1gRecvLiftA1gArm_queries {qTy : Ty pqAtomicSig}
    (arm : Comp pqAtomicOps pqAuthSigAndDdhIface [qTy, a1g2ShadowStTy, authQueryAtomicTy]
      (.prod authRespAtomicTy a1g2ShadowStTy))
    (wq : pqAuthSigAndDdhIface.Tag → ℕ) :
    (a1gRecvLiftA1gArm arm).queries wq samplerZeroQueryWeight =
      arm.queries wq samplerZeroQueryWeight := by
  simp only [a1gRecvLiftA1gArm, Comp.queries, compRename_queries, Nat.zero_add, Nat.add_zero]

private theorem pqBytesOps_opSize_zero
    (op : _root_.SignalPqxdh.LegacyCosted.pqBytesOps.Op) :
    _root_.SignalPqxdh.LegacyCosted.pqBytesOps.opSize op = 0 := by cases op <;> rfl

private theorem pqU32Ops_opSize_zero
    (op : _root_.SignalPqxdh.LegacyCosted.pqU32Ops.Op) :
    _root_.SignalPqxdh.LegacyCosted.pqU32Ops.opSize op = 0 := by cases op <;> rfl

private theorem castLegacySamp_eq (s : _root_.SignalPqxdh.LegacyCosted.PSamp) :
    castLegacySamp (I := pqSigAndDdhIface) rfl s = s := rfl

private theorem liftGdhComp_cost_eq {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqGapDhIface Γ t) : (liftGdhComp c).cost = c.cost :=
  _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp_cost c

private theorem liftGdhComp_size_eq {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqGapDhIface Γ t) : (liftGdhComp c).size = c.size :=
  _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp_size c

private theorem liftGdhComp_litSize {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqGapDhIface Γ t) : compLitSize (liftGdhComp c) = compLitSize c := by
  induction c with
  | ret _ | sample _ _ => rfl
  | query g _ => cases g <;> rfl
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    simp [liftGdhComp, compLitSize, ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
    simp [liftGdhComp, compLitSize, ih]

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

private theorem mapComp_liftGdhComp_size_le {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqGapDhIface Γ t) :
    (mapComp tlAuthSigDdh (liftGdhComp c)).size ≤ 10 * c.size + compLitSize c := by
  have h := mapComp_size_le tlAuthSigDdh tlAuthSigDdh_sizeLe (liftGdhComp c)
  rw [liftGdhComp_size_eq, liftGdhComp_litSize] at h; exact h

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

private theorem one_le_bits (n : ℕ) : 1 ≤ bits n := by unfold bits; omega

private theorem bits_three_q_add_one_le_stepCostBudget (S : Setup) (b : QueryBudget) :
    bits (3 * b.q_total + 1) ≤ bits (stepCostBudget S b) := by
  apply bits_mono
  refine le_trans ?_ (_root_.SignalPqxdh.Security.le_stepCostBudget_of_lead_le
    _root_.SignalPqxdh.Security.two_pow_16_le_stepCostLead _ _)
  have hmul : 2 ^ 16 * (b.q_total + 1) ≤ 2 ^ 16 * (b.q_total + 1) * (b.q_total + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  omega

/-! ## Init bounds -/

private theorem mapComp_sampleIndex_cost {Δ : List (Ty pqSig)} (N : ℕ) :
    (mapComp tlAuthSigDdh (liftGdhComp (Comp.sampleIndexC (Γ := Δ) N))).cost =
      (mapComp tlAuthSigDdh (liftGdhComp (Comp.sampleIndexC (Γ := []) N))).cost := rfl

private theorem mapComp_sampleIndex_size {Δ : List (Ty pqSig)} (N : ℕ) :
    (mapComp tlAuthSigDdh (liftGdhComp (Comp.sampleIndexC (Γ := Δ) N))).size =
      (mapComp tlAuthSigDdh (liftGdhComp (Comp.sampleIndexC (Γ := []) N))).size := rfl

private theorem sampleRoleRecv2C_map_cost_le (S : Setup) {Δ : List (Ty pqSig)} :
    (mapComp tlAuthSigDdh (liftGdhComp (sampleRoleRecv2C S (Δ := Δ)))).cost ≤
      (mapComp tlAuthSigDdh (liftGdhComp (sampleRole2C S (Δ := Δ)))).cost := by
  unfold sampleRoleRecv2C sampleRole2C
  by_cases hId : S.N_id = 0
  · simp [hId, liftGdhComp, mapComp, AtomicLift.mapExpr, Comp.cost, Expr.cost, Expr.litNat]
  · simp only [hId, ↓reduceIte, bindV, Comp.iteC, liftGdhComp, mapComp,
      AtomicLift.mapExpr, Comp.cost, Expr.cost, v, mapComp_sampleIndex_cost]
    omega

private theorem sampleRoleRecv2C_map_size_le (S : Setup) {Δ : List (Ty pqSig)} :
    (mapComp tlAuthSigDdh (liftGdhComp (sampleRoleRecv2C S (Δ := Δ)))).size ≤
      (mapComp tlAuthSigDdh (liftGdhComp (sampleRole2C S (Δ := Δ)))).size := by
  unfold sampleRoleRecv2C sampleRole2C
  by_cases hId : S.N_id = 0
  · simp [hId, liftGdhComp, mapComp, AtomicLift.mapExpr, Comp.size, Expr.size, Expr.litNat]
  · simp only [hId, ↓reduceIte, bindV, Comp.iteC, liftGdhComp, mapComp,
      AtomicLift.mapExpr, Comp.size, Expr.size, v, mapComp_sampleIndex_size]
    omega

theorem a1g2RecvKindInit_cost_le (S : Setup) (b : QueryBudget) :
    (a1g2RecvKindInit S b).cost ≤ 1820 + 25 * Nat.log 2 S.N_dh := by
  have hInit := a1g2KindInit_cost_le S b
  have hR := sampleRoleRecv2C_map_cost_le S (Δ := [.prod (B 32) (B 32)])
  have hLe : (a1g2RecvKindInit S b).cost ≤ (a1g2KindInit S b).cost + 8 := by
    simp only [a1g2RecvKindInit, a1g2KindInit, a1g2RecvInitDsl, a1g2InitDsl,
      fgInitRecv2Dsl, fgInit2Dsl, bindV, liftGdhComp, mapComp, Comp.cost, Expr.cost, comp_cost_ai_eq]
    omega
  omega

theorem a1g2RecvKindInit_size_le (S : Setup) (b : QueryBudget) :
    (a1g2RecvKindInit S b).size ≤ 216010 + 2090 * bits (stepCostBudget S b) := by
  have hInit := a1g2KindInit_size_le S b
  have hR := sampleRoleRecv2C_map_size_le S (Δ := [.prod (B 32) (B 32)])
  have hLe : (a1g2RecvKindInit S b).size ≤ (a1g2KindInit S b).size + 8 := by
    simp only [a1g2RecvKindInit, a1g2KindInit, a1g2RecvInitDsl, a1g2InitDsl,
      fgInitRecv2Dsl, fgInit2Dsl, bindV, liftGdhComp, mapComp, Comp.size, Expr.size, comp_size_ai_eq]
    omega
  omega

private theorem a1g2RecvInitDsl_queries_zero (S : Setup) (K : ℕ) (w : pqSigAndDdhIface.Tag → ℕ) :
    (a1g2RecvInitDsl S K).queries w (fun _ => 0) = 0 := by
  simp only [a1g2RecvInitDsl, fgInitRecv2Dsl, sampleRoleRecv2C, sampleSpkPair2C, bindV]
  repeat' split <;>
    simp [liftGdhComp, Comp.sampleIndexC, Comp.sampleBoolC, Comp.queries]

theorem a1g2RecvKindInit_queries_zero (S : Setup) (b : QueryBudget)
    (w : pqAuthSigAndDdhIface.Tag → ℕ)
    (wLeg : pqSigAndDdhIface.Tag → ℕ)
    (hw : ∀ {Γ : List (Ty pqAtomicSig)} (g : pqSigAndDdhIface.Tag)
      (e : Expr pqAtomicOps Γ (embedTy (pqSigAndDdhIface.dom g))),
      (tlAuthSigDdh.mapQuery g e).queries w (fun _ => 0) ≤ wLeg g) :
    (a1g2RecvKindInit S b).queries w samplerZeroQueryWeight = 0 := by
  have h0 := mapComp_queries_le tlAuthSigDdh wLeg (fun _ => 0) w hw (a1g2RecvInitDsl S b.q_total)
  rw [a1g2RecvInitDsl_queries_zero] at h0
  simp only [a1g2RecvKindInit, Comp.queries, Nat.add_zero]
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

local macro "leg_base_simp" : tactic => `(tactic|
  simp only [Bool.false_eq_true, ↓reduceIte, liftGdhComp, Comp.liftChal, liftBase, patchWithShadowC,
    rootPatchWithShadowC, AuthGapDhK.sampleRootPair64LegC, entryMatchesC, ddhEqOptC, ddhEqC, twoSideC,
    twoSideOptC, mkSecretPosC, SignalPqxdh.Security.ReductionDsl.AuthHs.mkPairPosC, findHonestC,
    resolveSigPkC, koskBundleOkPowsC, koskSenderOkPowsC, lookupSpkSkC,
    SignalPqxdh.Security.ReductionDsl.AuthHs.isAdvPowsC, SignalPqxdh.Security.ReductionDsl.AuthHs.isGameSpkC,
    SignalPqxdh.Security.ReductionDsl.AuthHs.isGameOpkC,
    checkBundleProvExactGdhC, checkBundleSpkHonIdealGdhC, matchIdealAuthHandshakeC,
    sampleMsgKeys80GdhC, iasMk, iasIkAPk, iasPeerIkPk, iasPeerSpkPk, iasPeerOpkPk?, iasEkAPk,
    iasPeerPqspkPk, iasKemCt, iasEphAPk, iasSpqrSalt?, iasDrKey, iasRk1, iasCk1_1,
    iasAdG, iasAeadCtG, iasMsgPlainG, iasMsgPlainWireG, sameSaltKeyE, saltBytesE, widenB,
    boolOr, bytesBeq, hdrIkAPk, hdrEkAPk, hdrKemCt, litB,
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
    saFgSess, saFgCtr, saRootSess, saRootCtr, natEq, nat2Eq, nat3Eq, sidEq, optU32Eq, isSomeE,
    sendGuardE, kyberCheckE, firstMsgADE, SignalPqxdh.Security.ReductionDsl.AuthHs.kyberEq,
    SignalPqxdh.Security.ReductionDsl.AuthHs.eLet, SignalPqxdh.Security.ReductionDsl.AuthHs.eLet2,
    encEC, encKEM, slice32, bytesEmpty, zero32, optFst, optSnd,
    q4, letV, bindV, caseOptV, caseSumV, findMV, mapMV, anyMV, foldMV, eAny, eFind, eMap, eCaseOpt, eCaseSum, v,
    SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV, SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV,
    SignalPqxdh.Security.ReductionDsl.AuthPrf.eCaseOpt, SignalPqxdh.Security.ReductionDsl.AuthPrf.takeKB,
    SignalPqxdh.Security.ReductionDsl.AuthPrf.catB, SignalPqxdh.Security.ReductionDsl.AuthPrf.v,
    SignalPqxdh.Security.ReductionDsl.AuthPrf.queryPrim,
    Comp.iteC, Comp.letC, Comp.caseOptC, Comp.caseSumC,
    Comp.findBoundedM, Comp.anyBoundedM, Comp.mapBoundedM, Comp.foldBoundedM,
    Comp.sampleBytes32, Comp.sampleRandom64, Comp.sampleDrKey96,
    Comp.sampleBytes32C, Comp.sampleRandom64C, Comp.sampleDrKey96C,
    Comp.queryPrim, Comp.queryPrimC, Comp.queryChal,
    SignalPqxdh.Security.ReductionDsl.AuthHs.Comp.queryDdh,
    Expr.litUnit, Expr.litBool, Expr.litNat, Expr.noneE, Expr.someE,
    Expr.boolNot, Expr.boolAnd, Expr.boolOr, Expr.listNil, Expr.listCons,
    Expr.findBounded, Expr.anyBounded, Expr.mapBounded, Expr.litBytes, Expr.bytesAppend, Expr.bytesCons,
    Expr.bytesWiden, Expr.bytesTakeK, Expr.bytesDrop, Expr.bytesLen, Expr.bytesBeq, Expr.bytesVarint,
    Expr.u32OfNat, Expr.u32Beq])

local macro "wire_simp" : tactic => `(tactic| (
  (try simp only [authMaxMsgLen_coe, authMaxWireLen_coe, bits_4096, bits_8192, Nat.reduceAdd,
    Nat.reduceDiv, Nat.reduceMul]);
  (try simp (discharger := decide) only [Nat.max_eq_left, Nat.max_eq_right, Nat.reduceAdd]);
  (try simp (discharger := omega) only [Nat.max_eq_right])))

local macro "leg_cost_simp" : tactic => `(tactic| (
  leg_base_simp;
  simp only [↓reduceIte, pqxdhOps, ReductionDsl.Ops.sum, Sum.elim_inl, Sum.elim_inr,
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

local macro "leg_size_simp" : tactic => `(tactic| (
  leg_base_simp;
  simp only [Comp.size, Expr.size, pqxdhOps, ReductionDsl.Ops.sum, Sum.elim_inl, Sum.elim_inr,
    pqBytesOps_opSize_zero, pqU32Ops_opSize_zero, bits_0, bits_1, bits_32, bits_33, bits_64, bits_96,
    bits_158, bits_192, bits_1536, bits_1568, bits_1569, bits_3168];
  simp (discharger := decide) only [Nat.max_eq_left, Nat.max_eq_right, Nat.reduceAdd]))

local macro "leg_litsz_simp" : tactic => `(tactic| (
  leg_base_simp;
  simp only [compLitSize, exprLitSize, pqOpLitSize,
    List.length_nil, List.length_cons, List.length_replicate, F_X25519_len]))

local macro "leg_q_simp" : tactic => `(tactic|
  simp [liftGdhComp, Comp.liftChal, liftBase, patchWithShadowC, rootPatchWithShadowC,
    AuthGapDhK.sampleRootPair64LegC, entryMatchesC, ddhEqOptC, ddhEqC, twoSideC, twoSideOptC, mkSecretPosC,
    SignalPqxdh.Security.ReductionDsl.AuthHs.mkPairPosC, findHonestC, resolveSigPkC, koskBundleOkPowsC,
    koskSenderOkPowsC, lookupSpkSkC, SignalPqxdh.Security.ReductionDsl.AuthHs.isAdvPowsC,
    SignalPqxdh.Security.ReductionDsl.AuthHs.isGameSpkC, SignalPqxdh.Security.ReductionDsl.AuthHs.isGameOpkC,
    checkBundleProvExactGdhC, checkBundleSpkHonIdealGdhC, matchIdealAuthHandshakeC, sampleMsgKeys80GdhC,
    letV, bindV, caseOptV, caseSumV, findMV, mapMV, anyMV, foldMV,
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

/-! ## New `send` and `recv` arm bounds -/

set_option maxHeartbeats 800000 in
set_option linter.unusedSimpArgs false in
private theorem fgM5RecvSendShadowLegC_cost_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (mapComp tlAuthSigDdh (liftGdhComp (fgM5RecvSendShadowLegC S F opk))).cost ≤
      1733 * F.K_ro + 9000 * F.K_on + 12000 * min F.K_on S.N_dh + 12000 * F.M_dh + 185000 := by
  have hsplit : (mapComp tlAuthSigDdh (liftGdhComp (fgM5RecvSendShadowLegC S F opk))).cost ≤
      (mapComp tlAuthSigDdh (liftGdhComp (fgM5RecvSendShadowLegC S { F with K_ro := 0 } opk))).cost +
        (1350 * F.K_ro + (383 * F.K_ro + 0)) := by
    dsimp only [fgM5RecvSendShadowLegC, fgM5RecvSendShadowC]
    repeat' first
      | apply acost_letV | apply acost_ite_r | apply acost_caseOpt_r | apply acost_bind_r
      | refine acost_bind_lr (patchWithShadowC_atomic_cost_split F.K_ro _ _ _ _) ?_
      | refine acost_bind_lr (rootPatchWithShadowC_atomic_cost_split F.K_ro _ _ _ _ _) ?_
      | exact Nat.le_add_right _ 0
  have hc0 : (fgM5RecvSendShadowLegC S { F with K_ro := 0 } opk).cost ≤
      90000 + 4500 * F.K_on + 6000 * min F.K_on S.N_dh + 6000 * F.M_dh := by
    clear hsplit
    cases opk <;> (simp only [fgM5RecvSendShadowLegC, fgM5RecvSendShadowC]; leg_cost_simp; wire_simp; omega)
  have hr64 : (fgM5RecvSendShadowLegC S { F with K_ro := 0 } opk).queries (fun _ => 0) r64W = 0 := by
    cases opk <;> (simp only [fgM5RecvSendShadowLegC, fgM5RecvSendShadowC]; leg_q_simp)
  have hcost := mapComp_liftGdhComp_cost_le (fgM5RecvSendShadowLegC S { F with K_ro := 0 } opk)
  omega

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
private theorem fgM5RecvSendShadowLegC_q_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (mapComp tlAuthSigDdh (liftGdhComp (fgM5RecvSendShadowLegC S F opk))).queries
      authChalIfaceDdhQueryWeight (fun _ => 0) ≤ 5 * F.K_ro ∧
    (mapComp tlAuthSigDdh (liftGdhComp (fgM5RecvSendShadowLegC S F opk))).queries
      authChalIfaceSigQueryWeight (fun _ => 0) = 0 ∧
    (mapComp tlAuthSigDdh (liftGdhComp (fgM5RecvSendShadowLegC S F opk))).queries
      authChalIfacePrimQueryWeight (fun _ => 0) ≤ 30 + 18 * min F.K_on S.N_dh + 6 * F.M_dh := by
  have hddh0 : (liftGdhComp (fgM5RecvSendShadowLegC S F opk)).queries chalIfaceDdhQueryWeight (fun _ => 0) ≤
      5 * F.K_ro := by
    cases opk <;> (simp only [fgM5RecvSendShadowLegC, fgM5RecvSendShadowC]; leg_q_simp; omega)
  have hprim0 : (liftGdhComp (fgM5RecvSendShadowLegC S F opk)).queries chalIfacePrimQueryWeight (fun _ => 0) ≤
      30 + 18 * min F.K_on S.N_dh + 6 * F.M_dh := by
    cases opk <;> (simp only [fgM5RecvSendShadowLegC, fgM5RecvSendShadowC]; leg_q_simp; omega)
  have hddh := mapComp_ddh_le (liftGdhComp (fgM5RecvSendShadowLegC S F opk))
  have hprim := mapComp_prim_le (liftGdhComp (fgM5RecvSendShadowLegC S F opk))
  exact ⟨by omega, liftGdhComp_atomic_sig_zero _, by omega⟩

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
private theorem fgM5RecvSendShadowLegC_size_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (mapComp tlAuthSigDdh (liftGdhComp (fgM5RecvSendShadowLegC S F opk))).size ≤
      95000 + 120 * bits F.K_on + 20 * bits F.K_ro + 100 * bits (min F.K_on S.N_dh) + 40 * bits F.M_dh := by
  have hsz0 : (fgM5RecvSendShadowLegC S F opk).size ≤
      9000 + 12 * bits F.K_on + 2 * bits F.K_ro + 10 * bits (min F.K_on S.N_dh) + 4 * bits F.M_dh := by
    cases opk <;> (simp only [fgM5RecvSendShadowLegC, fgM5RecvSendShadowC]; leg_size_simp; omega)
  have hlit0 : compLitSize (fgM5RecvSendShadowLegC S F opk) ≤ 2500 := by
    cases opk <;> (simp only [fgM5RecvSendShadowLegC, fgM5RecvSendShadowC]; leg_litsz_simp; omega)
  have hsz := mapComp_liftGdhComp_size_le (fgM5RecvSendShadowLegC S F opk)
  omega

set_option maxHeartbeats 800000 in
set_option linter.unusedSimpArgs false in
private theorem fgM5RecvShadowB_cost_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (mapComp tlAuthSigDdh (liftGdhComp (fgM5RecvShadowB S F opk))).cost ≤
      1733 * F.K_ro + 7000 * F.K_on + 12000 * min F.K_on S.N_dh +
        7000 * min F.K_on S.N_send_tot + 185000 := by
  have hsplit : (mapComp tlAuthSigDdh (liftGdhComp (fgM5RecvShadowB S F opk))).cost ≤
      (mapComp tlAuthSigDdh (liftGdhComp (fgM5RecvShadowB S { F with K_ro := 0 } opk))).cost +
        (1350 * F.K_ro + (383 * F.K_ro + 0)) := by
    dsimp only [fgM5RecvShadowB, fgM5RecvShadowC]
    repeat' first
      | apply acost_letV | apply acost_ite_r | apply acost_caseOpt_r | apply acost_caseOpt_l
      | apply acost_bind_r
      | refine acost_bind_lr (patchWithShadowC_atomic_cost_split F.K_ro _ _ _ _) ?_
      | refine acost_bind_lr (rootPatchWithShadowC_atomic_cost_split F.K_ro _ _ _ _ _) ?_
      | exact Nat.le_add_right _ 0
  have hc0 : (fgM5RecvShadowB S { F with K_ro := 0 } opk).cost ≤
      90000 + 3500 * F.K_on + 6000 * min F.K_on S.N_dh + 4500 * min F.K_on S.N_send_tot := by
    clear hsplit
    cases opk <;> (simp only [fgM5RecvShadowB, fgM5RecvShadowC]; leg_cost_simp; wire_simp; omega)
  have hr64 : (fgM5RecvShadowB S { F with K_ro := 0 } opk).queries (fun _ => 0) r64W = 0 := by
    cases opk <;> (simp only [fgM5RecvShadowB, fgM5RecvShadowC]; leg_q_simp)
  have hcost := mapComp_liftGdhComp_cost_le (fgM5RecvShadowB S { F with K_ro := 0 } opk)
  omega

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
private theorem fgM5RecvShadowB_q_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (mapComp tlAuthSigDdh (liftGdhComp (fgM5RecvShadowB S F opk))).queries
      authChalIfaceDdhQueryWeight (fun _ => 0) ≤ 5 * F.K_ro ∧
    (mapComp tlAuthSigDdh (liftGdhComp (fgM5RecvShadowB S F opk))).queries
      authChalIfaceSigQueryWeight (fun _ => 0) = 0 ∧
    (mapComp tlAuthSigDdh (liftGdhComp (fgM5RecvShadowB S F opk))).queries
      authChalIfacePrimQueryWeight (fun _ => 0) ≤
      30 + 6 * min F.K_on S.N_dh + 10 * min F.K_on S.N_send_tot := by
  have hddh0 : (liftGdhComp (fgM5RecvShadowB S F opk)).queries chalIfaceDdhQueryWeight (fun _ => 0) ≤
      5 * F.K_ro := by
    cases opk <;> (simp only [fgM5RecvShadowB, fgM5RecvShadowC]; leg_q_simp; omega)
  have hprim0 : (liftGdhComp (fgM5RecvShadowB S F opk)).queries chalIfacePrimQueryWeight (fun _ => 0) ≤
      30 + 6 * min F.K_on S.N_dh + 10 * min F.K_on S.N_send_tot := by
    cases opk <;> (simp only [fgM5RecvShadowB, fgM5RecvShadowC]; leg_q_simp; omega)
  have hddh := mapComp_ddh_le (liftGdhComp (fgM5RecvShadowB S F opk))
  have hprim := mapComp_prim_le (liftGdhComp (fgM5RecvShadowB S F opk))
  exact ⟨by omega, liftGdhComp_atomic_sig_zero _, by omega⟩

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
private theorem fgM5RecvShadowB_size_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (mapComp tlAuthSigDdh (liftGdhComp (fgM5RecvShadowB S F opk))).size ≤
      95000 + 120 * bits F.K_on + 20 * bits F.K_ro + 40 * bits (min F.K_on S.N_dh) +
        20 * bits (min F.K_on S.N_send_tot) := by
  have hsz0 : (fgM5RecvShadowB S F opk).size ≤
      9000 + 12 * bits F.K_on + 2 * bits F.K_ro + 4 * bits (min F.K_on S.N_dh) +
        2 * bits (min F.K_on S.N_send_tot) := by
    cases opk <;> (simp only [fgM5RecvShadowB, fgM5RecvShadowC]; leg_size_simp; omega)
  have hlit0 : compLitSize (fgM5RecvShadowB S F opk) ≤ 2500 := by
    cases opk <;> (simp only [fgM5RecvShadowB, fgM5RecvShadowC]; leg_litsz_simp; omega)
  have hsz := mapComp_liftGdhComp_size_le (fgM5RecvShadowB S F opk)
  omega

private theorem min_K_on_N_send_tot_le_M_sess (S : Setup) (b : QueryBudget) :
    let F := AuthKindFuels.ofBudget S b
    min F.K_on S.N_send_tot ≤ F.M_sess := by
  intro F
  change min F.K_on S.N_send_tot ≤ min F.M_on S.N_sess_tot
  have hK : F.K_on = F.M_on := AuthKindFuels.K_on_eq_M_on S b
  have hS : S.N_send_tot ≤ S.N_sess_tot := by unfold Setup.N_sess_tot; omega
  omega

private theorem a1gRecvArm_send_bounds (S : Setup) (b : QueryBudget) (opk : Bool) :
    let F := AuthKindFuels.ofBudget S b
    (a1gRecvArm_send S F opk).cost ≤
      1733 * F.K_ro + 9500 * F.K_on + 24000 * F.M_dh + 7000 * F.M_sess + 190000 ∧
    (a1gRecvArm_send S F opk).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 5 * F.K_ro ∧
    (a1gRecvArm_send S F opk).queries authChalIfaceSigQueryWeight samplerZeroQueryWeight ≤ 2 ∧
    (a1gRecvArm_send S F opk).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      176 + 32 * S.N_dh + 16 * S.N_sess_tot ∧
    (a1gRecvArm_send S F opk).size ≤
      150 * bits F.K_on + 25 * bits F.K_ro + 150 * bits F.M_dh + 100000 := by
  intro F
  have hHaltC := a1gHaltGuard2E_cost_le F.K_on
    (.fst (.fst (.fst (.fst (.v1 : Expr pqAtomicOps [authSendQAtomicTy, a1g2RecvShadowStTy, authQueryAtomicTy] _)))))
    (.snd (.fst (.fst (.fst .v1))))
  have hHaltS := a1gHaltGuard2E_size_le F.K_on
    (.fst (.fst (.fst (.fst (.v1 : Expr pqAtomicOps [authSendQAtomicTy, a1g2RecvShadowStTy, authQueryAtomicTy] _)))))
    (.snd (.fst (.fst (.fst .v1))))
  have hC := fgM5RecvSendShadowLegC_cost_le S F opk
  have hQ := fgM5RecvSendShadowLegC_q_le S F opk
  have hS := fgM5RecvSendShadowLegC_size_le S F opk
  have hMdh : min F.K_on S.N_dh = F.M_dh := AuthKindFuels.min_K_on_N_dh S b
  have hMdhLe : F.M_dh ≤ S.N_dh := Nat.min_le_right _ _
  have hLiftC := liftGdh1_cost (fgM5RecvSendShadowLegC S F opk)
    (.pair (.snd (.fst (.fst (.fst (.v1 : Expr pqAtomicOps [authSendQAtomicTy, a1g2RecvShadowStTy, authQueryAtomicTy] _)))))
      (.pair (auxSessSliceE (.snd (.fst .v1))) (.pair (.snd .v1) .v0)))
  have hLiftS := liftGdh1_size (fgM5RecvSendShadowLegC S F opk)
    (.pair (.snd (.fst (.fst (.fst (.v1 : Expr pqAtomicOps [authSendQAtomicTy, a1g2RecvShadowStTy, authQueryAtomicTy] _)))))
      (.pair (auxSessSliceE (.snd (.fst .v1))) (.pair (.snd .v1) .v0)))
  have hLiftQd := liftGdh1_queries (fgM5RecvSendShadowLegC S F opk)
    (.pair (.snd (.fst (.fst (.fst (.v1 : Expr pqAtomicOps [authSendQAtomicTy, a1g2RecvShadowStTy, authQueryAtomicTy] _)))))
      (.pair (auxSessSliceE (.snd (.fst .v1))) (.pair (.snd .v1) .v0))) authChalIfaceDdhQueryWeight
  have hLiftQs := liftGdh1_queries (fgM5RecvSendShadowLegC S F opk)
    (.pair (.snd (.fst (.fst (.fst (.v1 : Expr pqAtomicOps [authSendQAtomicTy, a1g2RecvShadowStTy, authQueryAtomicTy] _)))))
      (.pair (auxSessSliceE (.snd (.fst .v1))) (.pair (.snd .v1) .v0))) authChalIfaceSigQueryWeight
  have hLiftQp := liftGdh1_queries (fgM5RecvSendShadowLegC S F opk)
    (.pair (.snd (.fst (.fst (.fst (.v1 : Expr pqAtomicOps [authSendQAtomicTy, a1g2RecvShadowStTy, authQueryAtomicTy] _)))))
      (.pair (auxSessSliceE (.snd (.fst .v1))) (.pair (.snd .v1) .v0))) authChalIfacePrimQueryWeight
  rw [hMdh] at hC hQ hS
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [a1gRecvArm_send, Comp.cost]
    rw [hLiftC]
    simp only [aNoneAtomicE, auxSessSliceE, auxPutSessSliceE,
      auxFgSessE, auxFgCtrE, auxFgRoAvlE, auxFgRootSessE, auxFgRootCtrE, auxFgRootRoAvlE,
      auxRawAvlE, fgAuxMkE, Expr.cost, Expr.v0, Expr.v1, Expr.v2] at hHaltC ⊢
    generalize (a1gHaltGuard2E F.K_on _ _).cost = ch at hHaltC ⊢
    generalize (mapComp tlAuthSigDdh (liftGdhComp (fgM5RecvSendShadowLegC S F opk))).cost = cl at hC ⊢
    clear * - hHaltC hC
    omega
  · dsimp only [a1gRecvArm_send, Comp.queries]; rw [hLiftQd, Nat.add_zero, Nat.max_eq_right (Nat.zero_le _)]; exact hQ.1
  · dsimp only [a1gRecvArm_send, Comp.queries]; rw [hLiftQs, Nat.add_zero, Nat.max_eq_right (Nat.zero_le _)]; exact hQ.2.1.le.trans (Nat.zero_le 2)
  · dsimp only [a1gRecvArm_send, Comp.queries]; rw [hLiftQp, Nat.add_zero, Nat.max_eq_right (Nat.zero_le _)]; exact hQ.2.2.trans (by clear * - hMdhLe; omega)
  · dsimp only [a1gRecvArm_send, Comp.size]
    rw [hLiftS]
    simp only [aNoneAtomicE, auxSessSliceE, auxPutSessSliceE,
      auxFgSessE, auxFgCtrE, auxFgRoAvlE, auxFgRootSessE, auxFgRootCtrE, auxFgRootRoAvlE,
      auxRawAvlE, fgAuxMkE, Expr.size, Expr.v0, Expr.v1, Expr.v2] at hHaltS ⊢
    generalize (a1gHaltGuard2E F.K_on _ _).size = sh at hHaltS ⊢
    generalize (mapComp tlAuthSigDdh (liftGdhComp (fgM5RecvSendShadowLegC S F opk))).size = sl at hS ⊢
    clear * - hHaltS hS
    omega

private theorem a1gRecvArm_recv_bounds (S : Setup) (b : QueryBudget) (opk : Bool) :
    let F := AuthKindFuels.ofBudget S b
    (a1gRecvArm_recv S F opk).cost ≤
      1733 * F.K_ro + 9500 * F.K_on + 24000 * F.M_dh + 7000 * F.M_sess + 190000 ∧
    (a1gRecvArm_recv S F opk).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 5 * F.K_ro ∧
    (a1gRecvArm_recv S F opk).queries authChalIfaceSigQueryWeight samplerZeroQueryWeight ≤ 2 ∧
    (a1gRecvArm_recv S F opk).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      176 + 32 * S.N_dh + 16 * S.N_sess_tot ∧
    (a1gRecvArm_recv S F opk).size ≤
      150 * bits F.K_on + 25 * bits F.K_ro + 150 * bits F.M_dh + 100000 := by
  intro F
  have hHaltC := a1gHaltGuard2E_cost_le F.K_on
    (.fst (.fst (.fst (.fst (.v1 : Expr pqAtomicOps [authRecvQAtomicTy, a1g2RecvShadowStTy, authQueryAtomicTy] _)))))
    (.snd (.fst (.fst (.fst .v1))))
  have hHaltS := a1gHaltGuard2E_size_le F.K_on
    (.fst (.fst (.fst (.fst (.v1 : Expr pqAtomicOps [authRecvQAtomicTy, a1g2RecvShadowStTy, authQueryAtomicTy] _)))))
    (.snd (.fst (.fst (.fst .v1))))
  have hC := fgM5RecvShadowB_cost_le S F opk
  have hQ := fgM5RecvShadowB_q_le S F opk
  have hS := fgM5RecvShadowB_size_le S F opk
  have hMdh : min F.K_on S.N_dh = F.M_dh := AuthKindFuels.min_K_on_N_dh S b
  have hMdhLe : F.M_dh ≤ S.N_dh := Nat.min_le_right _ _
  have hSendLe : min F.K_on S.N_send_tot ≤ F.M_sess := min_K_on_N_send_tot_le_M_sess S b
  have hMsessLe : F.M_sess ≤ S.N_sess_tot := Nat.min_le_right _ _
  have hSendBits : bits (min F.K_on S.N_send_tot) ≤ bits F.K_on := bits_mono (Nat.min_le_left _ _)
  have hLiftC := liftGdh1_cost (fgM5RecvShadowB S F opk)
    (.pair (.snd (.fst (.fst (.fst (.v1 : Expr pqAtomicOps [authRecvQAtomicTy, a1g2RecvShadowStTy, authQueryAtomicTy] _)))))
      (.pair (auxSessSliceE (.snd (.fst .v1))) (.pair (.snd .v1) .v0)))
  have hLiftS := liftGdh1_size (fgM5RecvShadowB S F opk)
    (.pair (.snd (.fst (.fst (.fst (.v1 : Expr pqAtomicOps [authRecvQAtomicTy, a1g2RecvShadowStTy, authQueryAtomicTy] _)))))
      (.pair (auxSessSliceE (.snd (.fst .v1))) (.pair (.snd .v1) .v0)))
  have hLiftQd := liftGdh1_queries (fgM5RecvShadowB S F opk)
    (.pair (.snd (.fst (.fst (.fst (.v1 : Expr pqAtomicOps [authRecvQAtomicTy, a1g2RecvShadowStTy, authQueryAtomicTy] _)))))
      (.pair (auxSessSliceE (.snd (.fst .v1))) (.pair (.snd .v1) .v0))) authChalIfaceDdhQueryWeight
  have hLiftQs := liftGdh1_queries (fgM5RecvShadowB S F opk)
    (.pair (.snd (.fst (.fst (.fst (.v1 : Expr pqAtomicOps [authRecvQAtomicTy, a1g2RecvShadowStTy, authQueryAtomicTy] _)))))
      (.pair (auxSessSliceE (.snd (.fst .v1))) (.pair (.snd .v1) .v0))) authChalIfaceSigQueryWeight
  have hLiftQp := liftGdh1_queries (fgM5RecvShadowB S F opk)
    (.pair (.snd (.fst (.fst (.fst (.v1 : Expr pqAtomicOps [authRecvQAtomicTy, a1g2RecvShadowStTy, authQueryAtomicTy] _)))))
      (.pair (auxSessSliceE (.snd (.fst .v1))) (.pair (.snd .v1) .v0))) authChalIfacePrimQueryWeight
  rw [hMdh] at hC hQ hS
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [a1gRecvArm_recv, Comp.cost]
    rw [hLiftC]
    simp only [aNoneAtomicE, auxSessSliceE, auxPutSessSliceE,
      auxFgSessE, auxFgCtrE, auxFgRoAvlE, auxFgRootSessE, auxFgRootCtrE, auxFgRootRoAvlE,
      auxRawAvlE, fgAuxMkE, Expr.cost, Expr.v0, Expr.v1, Expr.v2] at hHaltC ⊢
    generalize (a1gHaltGuard2E F.K_on _ _).cost = ch at hHaltC ⊢
    generalize (mapComp tlAuthSigDdh (liftGdhComp (fgM5RecvShadowB S F opk))).cost = cl at hC ⊢
    clear * - hHaltC hC hSendLe
    omega
  · dsimp only [a1gRecvArm_recv, Comp.queries]; rw [hLiftQd, Nat.add_zero, Nat.max_eq_right (Nat.zero_le _)]; exact hQ.1
  · dsimp only [a1gRecvArm_recv, Comp.queries]; rw [hLiftQs, Nat.add_zero, Nat.max_eq_right (Nat.zero_le _)]; exact hQ.2.1.le.trans (Nat.zero_le 2)
  · dsimp only [a1gRecvArm_recv, Comp.queries]; rw [hLiftQp, Nat.add_zero, Nat.max_eq_right (Nat.zero_le _)]; exact hQ.2.2.trans (by clear * - hMdhLe hSendLe hMsessLe; omega)
  · dsimp only [a1gRecvArm_recv, Comp.size]
    rw [hLiftS]
    simp only [aNoneAtomicE, auxSessSliceE, auxPutSessSliceE,
      auxFgSessE, auxFgCtrE, auxFgRoAvlE, auxFgRootSessE, auxFgRootCtrE, auxFgRootRoAvlE,
      auxRawAvlE, fgAuxMkE, Expr.size, Expr.v0, Expr.v1, Expr.v2] at hHaltS ⊢
    generalize (a1gHaltGuard2E F.K_on _ _).size = sh at hHaltS ⊢
    generalize (mapComp tlAuthSigDdh (liftGdhComp (fgM5RecvShadowB S F opk))).size = sl at hS ⊢
    clear * - hHaltS hS hSendBits
    omega

/-! ## Finish bounds (`fgExtractM5RecvK`) -/

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
private theorem fgExtractM5RecvK_cost_le (S : Setup) (F : AuthKindFuels) :
    (fgExtractM5RecvK S F).cost ≤
      300 + 250 * F.K_on + 550 * F.M_off + 500 * F.M_dh + 300 * F.M_sess +
        80 * (F.K_on * F.M_dh) + 180 * (F.M_dh * F.M_dh) +
        20 * (min F.K_on S.N_dh * F.M_sess) := by
  simp only [fgExtractM5RecvK, initSendRecDh1CandK, logScan2C, findMap2C, respCand2C]
  leg_cost_simp
  simp (discharger := omega) only [Nat.max_eq_left]
  generalize min F.K_on S.N_dh = md
  ring_nf
  omega

set_option linter.unusedSimpArgs false in
private theorem fgExtractM5RecvK_r64_zero (S : Setup) (F : AuthKindFuels) :
    (fgExtractM5RecvK S F).queries (fun _ => 0) r64W = 0 := by
  simp only [fgExtractM5RecvK, initSendRecDh1CandK, logScan2C, findMap2C, respCand2C]
  leg_q_simp

theorem a1g2RecvKindFinish_cost_le (S : Setup) (b : QueryBudget) :
    let F := AuthKindFuels.ofBudget S b
    (a1g2RecvKindFinish S b).cost ≤
      600 + 400 * F.M_on + 900 * F.M_off + 800 * F.M_dh + 500 * F.M_sess +
        130 * (F.M_on * F.M_dh) + 280 * F.M_dh ^ 2 + 40 * (F.M_dh * F.M_sess) := by
  intro F
  have hLeg := fgExtractM5RecvK_cost_le S F
  have hr64 := fgExtractM5RecvK_r64_zero S F
  have hKon : F.K_on = F.M_on := AuthKindFuels.K_on_eq_M_on S b
  have hMdh : min F.K_on S.N_dh = F.M_dh := AuthKindFuels.min_K_on_N_dh S b
  rw [hMdh, hKon] at hLeg
  have hMap := mapComp_liftGdhComp_cost_le (fgExtractM5RecvK S F)
  have hLift := liftGdh1_cost (fgExtractM5RecvK S F)
    (.pair (.fst (.fst (.fst (.v0 : Expr pqAtomicOps [a1g2RecvShadowStTy, .bool] _)))) (.snd (.snd .v0)))
  change (liftGdh1 (fgExtractM5RecvK S F) _).cost ≤ _
  rw [hLift]; dsimp only [Expr.v0, Expr.cost]
  rw [(sq F.M_dh).symm] at hLeg
  omega

private theorem fgExtractM5RecvK_ddh_le (S : Setup) (F : AuthKindFuels) :
    (liftGdhComp (fgExtractM5RecvK S F)).queries wDdh1Key wsZero1Key ≤
      F.M_off + F.M_dh + F.M_sess := by
  rw [a1g_liftGdhComp_queries_ddh]
  simp only [queries_queryDdh_chal, fgExtractM5RecvK, initSendRecDh1CandK, findMap2C, logScan2C,
    respCand2C, bindV, letV, caseOptV, findMV, mapMV, foldMV, Comp.letC,
    Comp.queryPrimC, gdhChalW, Comp.queries]
  repeat' simp (discharger := clear *- ; omega) only [Nat.max_eq_left]
  omega

private theorem fgExtractM5RecvK_prim_le (S : Setup) (F : AuthKindFuels) :
    (liftGdhComp (fgExtractM5RecvK S F)).queries wPrim1Key wsZero1Key ≤
      4 * F.M_dh + 2 * F.M_sess + 2 := by
  rw [a1g_liftGdhComp_queries_prim]
  simp only [queries_queryDdh_prim, fgExtractM5RecvK, initSendRecDh1CandK, findMap2C, logScan2C,
    respCand2C, bindV, letV, caseOptV, findMV, mapMV, foldMV, Comp.letC,
    Comp.queryPrimC, gdhPrimW, Comp.queries]
  repeat' simp (discharger := clear *- ; omega) only [Nat.max_eq_left]
  omega

theorem a1g2RecvKindFinish_sig_eq (S : Setup) (b : QueryBudget) :
    (a1g2RecvKindFinish S b).queries authChalIfaceSigQueryWeight samplerZeroQueryWeight = 0 :=
  (liftGdh1_queries (fgExtractM5RecvK S (AuthKindFuels.ofBudget S b))
    (.pair (.fst (.fst (.fst (.v0 : Expr pqAtomicOps [a1g2RecvShadowStTy, .bool] _)))) (.snd (.snd .v0)))
    authChalIfaceSigQueryWeight).trans (liftGdhComp_atomic_sig_zero _)

theorem a1g2RecvKindFinish_ddh_le (S : Setup) (b : QueryBudget) :
    (a1g2RecvKindFinish S b).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤
      b.q_total + S.N_dh + S.N_sess_tot := by
  let F := AuthKindFuels.ofBudget S b
  have hLift := liftGdh1_queries (fgExtractM5RecvK S F)
    (.pair (.fst (.fst (.fst (.v0 : Expr pqAtomicOps [a1g2RecvShadowStTy, .bool] _)))) (.snd (.snd .v0)))
    authChalIfaceDdhQueryWeight
  have h0 := mapComp_ddh_le (liftGdhComp (fgExtractM5RecvK S F))
  have hW : chalIfaceDdhQueryWeight = wDdh1Key := by funext t; rcases t with _ | (_ | _) <;> rfl
  have hF := fgExtractM5RecvK_ddh_le S F
  have hOff : F.M_off ≤ b.q_total := Nat.min_le_right _ _
  have hDh : F.M_dh ≤ S.N_dh := Nat.min_le_right _ _
  have hSess : F.M_sess ≤ S.N_sess_tot := Nat.min_le_right _ _
  rw [hW] at h0
  exact hLift.le.trans (h0.trans (hF.trans (by omega)))

theorem a1g2RecvKindFinish_prim_le (S : Setup) (b : QueryBudget) :
    (a1g2RecvKindFinish S b).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      4 * S.N_dh + 2 * S.N_sess_tot + 2 := by
  let F := AuthKindFuels.ofBudget S b
  have hLift := liftGdh1_queries (fgExtractM5RecvK S F)
    (.pair (.fst (.fst (.fst (.v0 : Expr pqAtomicOps [a1g2RecvShadowStTy, .bool] _)))) (.snd (.snd .v0)))
    authChalIfacePrimQueryWeight
  have h0 := mapComp_prim_le (liftGdhComp (fgExtractM5RecvK S F))
  have hW : chalIfacePrimQueryWeight = wPrim1Key := by funext t; rcases t with _ | _ <;> rfl
  have hF := fgExtractM5RecvK_prim_le S F
  have hDh : F.M_dh ≤ S.N_dh := Nat.min_le_right _ _
  have hSess : F.M_sess ≤ S.N_sess_tot := Nat.min_le_right _ _
  rw [hW] at h0
  exact hLift.le.trans (h0.trans (hF.trans (by omega)))

set_option linter.unusedSimpArgs false in
private theorem fgExtractM5RecvK_size_le (S : Setup) (F : AuthKindFuels) :
    (mapComp tlAuthSigDdh (liftGdhComp (fgExtractM5RecvK S F))).size ≤
      16000 + 40 * bits F.M_off + 60 * bits F.M_dh + 40 * bits F.M_sess +
        100 * bits F.K_on + 40 * bits (min F.K_on S.N_dh) := by
  have hsz0 : (fgExtractM5RecvK S F).size ≤
      1500 + 4 * bits F.M_off + 6 * bits F.M_dh + 4 * bits F.M_sess +
        10 * bits F.K_on + 4 * bits (min F.K_on S.N_dh) := by
    simp only [fgExtractM5RecvK, initSendRecDh1CandK, logScan2C, findMap2C, respCand2C]
    leg_size_simp; omega
  have hlit0 : compLitSize (fgExtractM5RecvK S F) ≤ 1000 := by
    simp only [fgExtractM5RecvK, initSendRecDh1CandK, logScan2C, findMap2C, respCand2C]
    leg_litsz_simp; omega
  have hsz := mapComp_liftGdhComp_size_le (fgExtractM5RecvK S F)
  omega

theorem a1g2RecvKindFinish_size_le (S : Setup) (b : QueryBudget) :
    (a1g2RecvKindFinish S b).size ≤ 17000 + 300 * bits (stepCostBudget S b) := by
  let F := AuthKindFuels.ofBudget S b
  have hS := fgExtractM5RecvK_size_le S F
  have hLift := liftGdh1_size (fgExtractM5RecvK S F)
    (.pair (.fst (.fst (.fst (.v0 : Expr pqAtomicOps [a1g2RecvShadowStTy, .bool] _)))) (.snd (.snd .v0)))
  have hB := bits_three_q_add_one_le_stepCostBudget S b
  have hKon : bits F.K_on ≤ bits (3 * b.q_total + 1) :=
    bits_mono (le_trans (AuthKindFuels.K_on_le_q_total S b) (by omega))
  have hMoff : bits F.M_off ≤ bits (3 * b.q_total + 1) :=
    bits_mono (le_trans (Nat.min_le_right _ _) (by omega))
  have hMdh : bits F.M_dh ≤ bits (3 * b.q_total + 1) :=
    bits_mono (le_trans (Nat.min_le_left _ _) (le_trans (Nat.min_le_right _ _) (by omega)))
  have hMsess : bits F.M_sess ≤ bits (3 * b.q_total + 1) :=
    bits_mono (le_trans (Nat.min_le_left _ _) (le_trans (Nat.min_le_right _ _) (by omega)))
  have hMinDh : bits (min F.K_on S.N_dh) ≤ bits F.K_on := bits_mono (Nat.min_le_left _ _)
  change (liftGdh1 (fgExtractM5RecvK S F) _).size ≤ _
  rw [hLift]; dsimp only [Expr.v0, Expr.size]; omega

/-! ## Handle & whole-program assembly -/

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

private theorem lifted_online_bounds (S : Setup) (b : QueryBudget) :
    let F := AuthKindFuels.ofBudget S b
    let B0 := 1733 * F.K_ro + 9500 * F.K_on + 24000 * F.M_dh + 7000 * F.M_sess + 190000
    let B1 := authKind1ArmCostBound F + 15
    (∀ (s : a1g2RecvShadowStTy.denote) (q : _root_.SignalPqxdh.AuthQuery S),
      authQueryKind q = 0 →
      (a1g2RecvKindProg S b).handle.costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤ B0 + 22) ∧
    (∀ (s : a1g2RecvShadowStTy.denote) (q : _root_.SignalPqxdh.AuthQuery S),
      authQueryKind q = 1 →
      (a1g2RecvKindProg S b).handle.costAt (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤ B1 + 20) ∧
    (a1g2RecvKindProg S b).handle.cost ≤ max B0 B1 + 26 ∧
    (a1g2RecvKindProg S b).handle.queries authChalIfaceSigQueryWeight samplerZeroQueryWeight ≤ 2 ∧
    (a1g2RecvKindProg S b).handle.queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 5 * b.q_total ∧
    (a1g2RecvKindProg S b).handle.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      176 + 32 * S.N_dh + 16 * S.N_sess_tot ∧
    (a1g2RecvKindProg S b).handle.size ≤ 16000000 + 1500 * bits (stepCostBudget S b) := by
  intro F B0 B1
  have hF : AuthKindFuels.ofBudget S b = F := rfl
  have hMdh : min F.K_on S.N_dh = F.M_dh := AuthKindFuels.min_K_on_N_dh S b
  have hMdhLe : F.M_dh ≤ S.N_dh := Nat.min_le_right _ _
  have hKroLe : F.K_ro ≤ b.q_total := AuthKindFuels.K_ro_le_q_total S b
  have hKonLe : F.K_on ≤ b.q_total := AuthKindFuels.K_on_le_q_total S b
  have h0Le : a1g2Kind0ArmCostBound S F + 15 ≤ B0 := by
    dsimp only [a1g2Kind0ArmCostBound, B0]; rw [hMdh]; omega
  have h1c := a1gArm_initPrin_cost_le S F; have h2c := a1gArm_corrupt_cost_le S F
  have h3c := a1gArm_genSPK_cost_le S F; have h4c := a1gArm_genOPK_cost_le S F
  have h9c := a1gArm_roQuery_cost_le F; have h10c := a1gArm_roRootQuery_cost_le F
  have h11c := a1gArm_revealDh_cost_le S F; have h12c := a1gArm_registerKey_cost_le S F
  have h5 := a1gRecvArm_send_bounds S b true; have h6 := a1gRecvArm_send_bounds S b false
  have h7 := a1gRecvArm_recv_bounds S b true; have h8 := a1gRecvArm_recv_bounds S b false
  dsimp only at h5 h6 h7 h8; rw [hF] at h5 h6 h7 h8
  have h1d := a1gArm_initPrin_ddh_le F; have h2d := a1gArm_corrupt_ddh_le F
  have h3d := a1gArm_genSPK_ddh_le F; have h4d := a1gArm_genOPK_ddh_le F
  have h9d := a1gArm_roQuery_ddh_le F; have h10d := a1gArm_roRootQuery_ddh_le F
  have h11d := a1gArm_revealDh_ddh_le F; have h12d := a1gArm_registerKey_ddh_le F
  have h1s := a1gArm_initPrin_sig_le F; have h2s := a1gArm_corrupt_sig_le F
  have h3s := a1gArm_genSPK_sig_le F; have h4s := a1gArm_genOPK_sig_le F
  have h9s := a1gArm_roQuery_sig_eq F; have h10s := a1gArm_roRootQuery_sig_eq F
  have h11s := a1gArm_revealDh_sig_le F; have h12s := a1gArm_registerKey_sig_le F
  have h1p := a1gArm_initPrin_prim_le S F; have h2p := a1gArm_corrupt_prim_le S F
  have h3p := a1gArm_genSPK_prim_le S F; have h4p := a1gArm_genOPK_prim_le S F
  have h9p := a1gArm_roQuery_prim_le F; have h10p := a1gArm_roRootQuery_prim_le F
  have h11p := a1gArm_revealDh_prim_le S F; have h12p := a1gArm_registerKey_prim_le S F
  have h1z := a1gArm_initPrin_size_sharp_le F; have h2z := a1gArm_corrupt_size_sharp_le F
  have h3z := a1gArm_genSPK_size_sharp_le F; have h4z := a1gArm_genOPK_size_sharp_le F
  have h9z := a1gArm_roQuery_size_le F; have h10z := a1gArm_roRootQuery_size_le F
  have h11z := a1gArm_revealDh_size_sharp_le F; have h12z := a1gArm_registerKey_size_sharp_le F
  have liftC : ∀ {qTy : Ty pqAtomicSig}
      (arm : Comp pqAtomicOps pqAuthSigAndDdhIface [qTy, a1g2ShadowStTy, authQueryAtomicTy]
        (.prod authRespAtomicTy a1g2ShadowStTy)) {N : ℕ},
      arm.cost + 15 ≤ N → (a1gRecvLiftA1gArm arm).cost ≤ N := fun {_} arm {_} hN =>
    (a1gRecvLiftA1gArm_cost_le arm).trans hN
  have liftQ : ∀ {qTy : Ty pqAtomicSig}
      (arm : Comp pqAtomicOps pqAuthSigAndDdhIface [qTy, a1g2ShadowStTy, authQueryAtomicTy]
        (.prod authRespAtomicTy a1g2ShadowStTy))
      (wq : pqAuthSigAndDdhIface.Tag → ℕ) {N : ℕ},
      arm.queries wq samplerZeroQueryWeight ≤ N →
      (a1gRecvLiftA1gArm arm).queries wq samplerZeroQueryWeight ≤ N := fun {_} arm wq {_} hN =>
    (a1gRecvLiftA1gArm_queries arm wq).le.trans hN
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s q hk
    dsimp only [a1g2RecvKindProg, a1g2RecvKindHandle]; rw [hF]
    exact dispatchAuthQ_v1_costAt_kind0_le (S := S) (B₀ := B0)
      (a1gRecvLiftA1gArm (a1gArm_initPrin F)) (a1gRecvLiftA1gArm (a1gArm_corrupt F))
      (a1gRecvLiftA1gArm (a1gArm_genSPK F)) (a1gRecvLiftA1gArm (a1gArm_genOPK F))
      (a1gRecvArm_send S F true) (a1gRecvArm_send S F false)
      (a1gRecvArm_recv S F true) (a1gRecvArm_recv S F false)
      (a1gRecvLiftA1gArm (a1gArm_roQuery F)) (a1gRecvLiftA1gArm (a1gArm_roRootQuery F))
      (a1gRecvLiftA1gArm (a1gArm_revealDh F)) (a1gRecvLiftA1gArm (a1gArm_registerKey F))
      s q .nil hk
      (liftC _ (by omega)) (liftC _ (by omega)) (liftC _ (by omega)) (liftC _ (by omega))
      h5.1 h6.1 h7.1 h8.1 (liftC _ (by omega)) (liftC _ (by omega))
  · intro s q hk
    dsimp only [a1g2RecvKindProg, a1g2RecvKindHandle]; rw [hF]
    exact dispatchAuthQ_v1_costAt_kind1_le (S := S) (B₁ := B1)
      (a1gRecvLiftA1gArm (a1gArm_initPrin F)) (a1gRecvLiftA1gArm (a1gArm_corrupt F))
      (a1gRecvLiftA1gArm (a1gArm_genSPK F)) (a1gRecvLiftA1gArm (a1gArm_genOPK F))
      (a1gRecvArm_send S F true) (a1gRecvArm_send S F false)
      (a1gRecvArm_recv S F true) (a1gRecvArm_recv S F false)
      (a1gRecvLiftA1gArm (a1gArm_roQuery F)) (a1gRecvLiftA1gArm (a1gArm_roRootQuery F))
      (a1gRecvLiftA1gArm (a1gArm_revealDh F)) (a1gRecvLiftA1gArm (a1gArm_registerKey F))
      s q .nil hk
      (liftC _ (by omega)) (liftC _ (by omega))
  · dsimp only [a1g2RecvKindProg, a1g2RecvKindHandle]; rw [hF]
    have h := dispatchAuthQ_cost_le (qE := .v1) (B := max B0 B1)
      (a1gRecvLiftA1gArm (a1gArm_initPrin F)) (a1gRecvLiftA1gArm (a1gArm_corrupt F))
      (a1gRecvLiftA1gArm (a1gArm_genSPK F)) (a1gRecvLiftA1gArm (a1gArm_genOPK F))
      (a1gRecvArm_send S F true) (a1gRecvArm_send S F false)
      (a1gRecvArm_recv S F true) (a1gRecvArm_recv S F false)
      (a1gRecvLiftA1gArm (a1gArm_roQuery F)) (a1gRecvLiftA1gArm (a1gArm_roRootQuery F))
      (a1gRecvLiftA1gArm (a1gArm_revealDh F)) (a1gRecvLiftA1gArm (a1gArm_registerKey F))
      (liftC _ (le_trans (by omega) (Nat.le_max_left _ _)))
      (liftC _ (le_trans (by omega) (Nat.le_max_left _ _)))
      (liftC _ (le_trans (by omega) (Nat.le_max_left _ _)))
      (liftC _ (le_trans (by omega) (Nat.le_max_left _ _)))
      (le_trans h5.1 (Nat.le_max_left _ _)) (le_trans h6.1 (Nat.le_max_left _ _))
      (le_trans h7.1 (Nat.le_max_left _ _)) (le_trans h8.1 (Nat.le_max_left _ _))
      (liftC _ (le_trans (by omega) (Nat.le_max_right _ _)))
      (liftC _ (le_trans (by omega) (Nat.le_max_right _ _)))
      (liftC _ (le_trans (by omega) (Nat.le_max_left _ _)))
      (liftC _ (le_trans (by omega) (Nat.le_max_left _ _)))
    dsimp only [Expr.v1, Expr.cost] at h ⊢
    exact h.trans (by clear * -; omega)
  · dsimp only [a1g2RecvKindProg, a1g2RecvKindHandle]; rw [hF]
    exact dispatchAuthQ_queries_le (qE := .v1)
      (a1gRecvLiftA1gArm (a1gArm_initPrin F)) (a1gRecvLiftA1gArm (a1gArm_corrupt F))
      (a1gRecvLiftA1gArm (a1gArm_genSPK F)) (a1gRecvLiftA1gArm (a1gArm_genOPK F))
      (a1gRecvArm_send S F true) (a1gRecvArm_send S F false)
      (a1gRecvArm_recv S F true) (a1gRecvArm_recv S F false)
      (a1gRecvLiftA1gArm (a1gArm_roQuery F)) (a1gRecvLiftA1gArm (a1gArm_roRootQuery F))
      (a1gRecvLiftA1gArm (a1gArm_revealDh F)) (a1gRecvLiftA1gArm (a1gArm_registerKey F)) _ _
      (liftQ _ _ h1s) (liftQ _ _ h2s) (liftQ _ _ h3s) (liftQ _ _ h4s)
      h5.2.2.1 h6.2.2.1 h7.2.2.1 h8.2.2.1
      (liftQ _ _ (by rw [h9s]; omega)) (liftQ _ _ (by rw [h10s]; omega))
      (liftQ _ _ h11s) (liftQ _ _ h12s)
  · dsimp only [a1g2RecvKindProg, a1g2RecvKindHandle]; rw [hF]
    exact dispatchAuthQ_queries_le (qE := .v1)
      (a1gRecvLiftA1gArm (a1gArm_initPrin F)) (a1gRecvLiftA1gArm (a1gArm_corrupt F))
      (a1gRecvLiftA1gArm (a1gArm_genSPK F)) (a1gRecvLiftA1gArm (a1gArm_genOPK F))
      (a1gRecvArm_send S F true) (a1gRecvArm_send S F false)
      (a1gRecvArm_recv S F true) (a1gRecvArm_recv S F false)
      (a1gRecvLiftA1gArm (a1gArm_roQuery F)) (a1gRecvLiftA1gArm (a1gArm_roRootQuery F))
      (a1gRecvLiftA1gArm (a1gArm_revealDh F)) (a1gRecvLiftA1gArm (a1gArm_registerKey F)) _ _
      (liftQ _ _ (h1d.trans (by omega))) (liftQ _ _ (h2d.trans (by omega)))
      (liftQ _ _ (h3d.trans (by omega))) (liftQ _ _ (h4d.trans (by omega)))
      (h5.2.1.trans (by omega)) (h6.2.1.trans (by omega))
      (h7.2.1.trans (by omega)) (h8.2.1.trans (by omega))
      (liftQ _ _ (h9d.trans (by omega))) (liftQ _ _ (h10d.trans (by omega)))
      (liftQ _ _ (h11d.trans (by omega))) (liftQ _ _ (h12d.trans (by omega)))
  · dsimp only [a1g2RecvKindProg, a1g2RecvKindHandle]; rw [hF]
    exact dispatchAuthQ_queries_le (qE := .v1)
      (a1gRecvLiftA1gArm (a1gArm_initPrin F)) (a1gRecvLiftA1gArm (a1gArm_corrupt F))
      (a1gRecvLiftA1gArm (a1gArm_genSPK F)) (a1gRecvLiftA1gArm (a1gArm_genOPK F))
      (a1gRecvArm_send S F true) (a1gRecvArm_send S F false)
      (a1gRecvArm_recv S F true) (a1gRecvArm_recv S F false)
      (a1gRecvLiftA1gArm (a1gArm_roQuery F)) (a1gRecvLiftA1gArm (a1gArm_roRootQuery F))
      (a1gRecvLiftA1gArm (a1gArm_revealDh F)) (a1gRecvLiftA1gArm (a1gArm_registerKey F)) _ _
      (liftQ _ _ (h1p.trans (by rw [hMdh]; omega))) (liftQ _ _ (h2p.trans (by rw [hMdh]; omega)))
      (liftQ _ _ (h3p.trans (by rw [hMdh]; omega))) (liftQ _ _ (h4p.trans (by rw [hMdh]; omega)))
      h5.2.2.2.1 h6.2.2.2.1 h7.2.2.2.1 h8.2.2.2.1
      (liftQ _ _ (h9p.trans (by omega))) (liftQ _ _ (h10p.trans (by omega)))
      (liftQ _ _ (h11p.trans (by rw [hMdh]; omega))) (liftQ _ _ (h12p.trans (by rw [hMdh]; omega)))
  · dsimp only [a1g2RecvKindProg, a1g2RecvKindHandle]; rw [hF]
    have h := dispatchAuthQ_size_le (qE := .v1)
      (a1gRecvLiftA1gArm (a1gArm_initPrin F)) (a1gRecvLiftA1gArm (a1gArm_corrupt F))
      (a1gRecvLiftA1gArm (a1gArm_genSPK F)) (a1gRecvLiftA1gArm (a1gArm_genOPK F))
      (a1gRecvArm_send S F true) (a1gRecvArm_send S F false)
      (a1gRecvArm_recv S F true) (a1gRecvArm_recv S F false)
      (a1gRecvLiftA1gArm (a1gArm_roQuery F)) (a1gRecvLiftA1gArm (a1gArm_roRootQuery F))
      (a1gRecvLiftA1gArm (a1gArm_revealDh F)) (a1gRecvLiftA1gArm (a1gArm_registerKey F))
    have hl1 := a1gRecvLiftA1gArm_size_le (a1gArm_initPrin F)
    have hl2 := a1gRecvLiftA1gArm_size_le (a1gArm_corrupt F)
    have hl3 := a1gRecvLiftA1gArm_size_le (a1gArm_genSPK F)
    have hl4 := a1gRecvLiftA1gArm_size_le (a1gArm_genOPK F)
    have hl9 := a1gRecvLiftA1gArm_size_le (a1gArm_roQuery F)
    have hl10 := a1gRecvLiftA1gArm_size_le (a1gArm_roRootQuery F)
    have hl11 := a1gRecvLiftA1gArm_size_le (a1gArm_revealDh F)
    have hl12 := a1gRecvLiftA1gArm_size_le (a1gArm_registerKey F)
    have hBudget := bits_three_q_add_one_le_stepCostBudget S b
    have hKonB : bits F.K_on ≤ bits (3 * b.q_total + 1) := bits_mono (by omega)
    have hKroB : bits F.K_ro ≤ bits (3 * b.q_total + 1) := bits_mono (by omega)
    have hCapLe : F.K_cap ≤ 3 * b.q_total + 1 := by
      change F.M_off + 2 * F.M_on + 1 ≤ 3 * b.q_total + 1
      have h1 : F.M_off ≤ b.q_total := Nat.min_le_right _ _
      have h2 : F.M_on ≤ b.q_total := Nat.min_le_right _ _; omega
    have hKcapB : bits F.K_cap ≤ bits (3 * b.q_total + 1) := bits_mono hCapLe
    have hMdhB : bits F.M_dh ≤ bits F.K_on := by rw [← hMdh]; exact bits_mono (Nat.min_le_left _ _)
    dsimp only [authKind1ArmSizeBound, Expr.v1, Expr.size] at h h9z h10z ⊢
    exact h.trans (by
      have h5z := h5.2.2.2.2; have h6z := h6.2.2.2.2
      have h7z := h7.2.2.2.2; have h8z := h8.2.2.2.2
      clear h h5 h6 h7 h8 h1c h2c h3c h4c h9c h10c h11c h12c
        h1d h2d h3d h4d h9d h10d h11d h12d h1s h2s h3s h4s h9s h10s h11s h12s
        h1p h2p h3p h4p h9p h10p h11p h12p h0Le hMdh hMdhLe hKroLe hKonLe hCapLe
      omega)

theorem a1g2RecvKindProg_costBoundedByKind (S : Setup) (b : QueryBudget) :
    (a1g2RecvKindProg S b).CostBoundedByKind authQueryKind (authKindCounts b)
      (stepCostBudgetSplit S b (b.q_ro + b.q_roRoot)) := by
  have hInit := a1g2RecvKindInit_cost_le S b
  have hH := lifted_online_bounds S b
  have hFin := a1g2RecvKindFinish_cost_le S b
  have hKon : (AuthKindFuels.ofBudget S b).K_on = (AuthKindFuels.ofBudget S b).M_on :=
    AuthKindFuels.K_on_eq_M_on S b
  have hKro : (AuthKindFuels.ofBudget S b).K_ro ≤
      (AuthKindFuels.ofBudget S b).M_off + (AuthKindFuels.ofBudget S b).M_on :=
    AuthKindFuels.K_ro_le_sum S b
  have hKcap : (AuthKindFuels.ofBudget S b).K_cap =
      (AuthKindFuels.ofBudget S b).M_off + 2 * (AuthKindFuels.ofBudget S b).M_on + 1 := rfl
  have hBitsPos : 1 ≤ bits ((AuthKindFuels.ofBudget S b).M_off +
      2 * (AuthKindFuels.ofBudget S b).M_on + 1) := one_le_bits _
  refine costBoundedByKind_fin2_of_armCosts (a1g2RecvKindProg S b) authQueryKind (authKindCounts b)
    hH.1 hH.2.1 ?_
  have hCodec : (authCodec S).codecCost = 32 := rfl
  change (a1g2RecvKindInit S b).cost +
      (AuthKindFuels.ofBudget S b).M_on *
        max 1 ((1733 * (AuthKindFuels.ofBudget S b).K_ro + 9500 * (AuthKindFuels.ofBudget S b).K_on +
          24000 * (AuthKindFuels.ofBudget S b).M_dh + 7000 * (AuthKindFuels.ofBudget S b).M_sess +
          190000 + 22) + (authCodec S).codecCost) +
      (AuthKindFuels.ofBudget S b).M_off *
        max 1 ((authKind1ArmCostBound (AuthKindFuels.ofBudget S b) + 15 + 20) + (authCodec S).codecCost) +
      (a1g2RecvKindFinish S b).cost ≤
    stepCostBudgetSplit S b (b.q_ro + b.q_roRoot)
  rw [hCodec, Nat.max_eq_right (Nat.le_add_left 1 _), Nat.max_eq_right (Nat.le_add_left 1 _)]
  dsimp only [authKind1ArmCostBound] at hFin ⊢
  rw [hKon, hKcap]
  have hOnMul := Nat.mul_le_mul_left (AuthKindFuels.ofBudget S b).M_on
    (show 1733 * (AuthKindFuels.ofBudget S b).K_ro + 9500 * (AuthKindFuels.ofBudget S b).M_on +
        24000 * (AuthKindFuels.ofBudget S b).M_dh + 7000 * (AuthKindFuels.ofBudget S b).M_sess +
        190000 + 22 + 32 ≤
        1733 * ((AuthKindFuels.ofBudget S b).M_off + (AuthKindFuels.ofBudget S b).M_on) +
        9500 * (AuthKindFuels.ofBudget S b).M_on + 24000 * (AuthKindFuels.ofBudget S b).M_dh +
        7000 * (AuthKindFuels.ofBudget S b).M_sess + 190058 by omega)
  refine le_trans ?_ (_root_.SignalPqxdh.Security.le_stepCostBudgetSplit_of_lead_le
    _root_.SignalPqxdh.Security.stepCostLead_floor_le _ _ _)
  change (a1g2RecvKindInit S b).cost + _ + _ + (a1g2RecvKindFinish S b).cost ≤
    498016 * ((AuthKindFuels.ofBudget S b).M_on + 1) * ((AuthKindFuels.ofBudget S b).M_on + 1) +
      2 ^ 15 * ((AuthKindFuels.ofBudget S b).M_on + 1) *
        ((AuthKindFuels.ofBudget S b).M_dh + (AuthKindFuels.ofBudget S b).M_sess) +
      2 ^ 10 * ((AuthKindFuels.ofBudget S b).M_on + (AuthKindFuels.ofBudget S b).M_off + 1) *
        (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) +
      2 ^ 13 * ((AuthKindFuels.ofBudget S b).M_off + (AuthKindFuels.ofBudget S b).M_on) *
        (bits ((AuthKindFuels.ofBudget S b).M_off + 2 * (AuthKindFuels.ofBudget S b).M_on + 1) + 4) +
      2 ^ 13 * (AuthKindFuels.ofBudget S b).M_off * (AuthKindFuels.ofBudget S b).M_on +
      2 ^ 11 * (AuthKindFuels.ofBudget S b).M_dh ^ 2 +
      2 ^ 8 * (AuthKindFuels.ofBudget S b).M_dh * (AuthKindFuels.ofBudget S b).M_sess
  generalize AuthKindFuels.ofBudget S b = F at hFin hOnMul hBitsPos ⊢
  generalize bits (F.M_off + 2 * F.M_on + 1) = bk at hBitsPos ⊢
  generalize Nat.log 2 S.N_dh = ld at hInit ⊢
  generalize Nat.log 2 S.N_sess_tot = ls
  nlinarith [Nat.zero_le (F.M_on * ld), Nat.zero_le (F.M_off * ld),
    Nat.zero_le (F.M_on * ls), Nat.zero_le (F.M_off * ls), Nat.zero_le (F.M_on * bk),
    Nat.zero_le (F.M_off * bk), Nat.zero_le (F.M_off * F.M_on), Nat.zero_le (F.M_on * F.M_dh),
    Nat.zero_le (F.M_on * F.M_sess), Nat.zero_le (F.M_dh * F.M_sess), Nat.zero_le (F.M_dh ^ 2)]

theorem a1g2RecvKindProg_totalCost_le_stepCostBudget (S : Setup) (b : QueryBudget) :
    (a1g2RecvKindProg S b).totalCost b.q_total ≤ stepCostBudget S b := by
  have hInit := a1g2RecvKindInit_cost_le S b
  have hH := (lifted_online_bounds S b).2.2.1
  have hFin := a1g2RecvKindFinish_cost_le S b
  dsimp only at hH hFin
  have hOn : (AuthKindFuels.ofBudget S b).M_on ≤ b.q_total := Nat.min_le_right _ _
  have hOff : (AuthKindFuels.ofBudget S b).M_off ≤ b.q_total := Nat.min_le_right _ _
  have hKon : (AuthKindFuels.ofBudget S b).K_on ≤ b.q_total := AuthKindFuels.K_on_le_q_total S b
  have hKro : (AuthKindFuels.ofBudget S b).K_ro ≤ b.q_total := AuthKindFuels.K_ro_le_q_total S b
  have hDh : (AuthKindFuels.ofBudget S b).M_dh ≤ min b.q_total S.N_dh := by
    change min (AuthKindFuels.ofBudget S b).M_on S.N_dh ≤ min b.q_total S.N_dh; omega
  have hSess : (AuthKindFuels.ofBudget S b).M_sess ≤ min b.q_total S.N_sess_tot := by
    change min (AuthKindFuels.ofBudget S b).M_on S.N_sess_tot ≤ min b.q_total S.N_sess_tot; omega
  have hCapB : bits (AuthKindFuels.ofBudget S b).K_cap ≤ 2 * b.q_total + 2 := by
    have hCap : (AuthKindFuels.ofBudget S b).K_cap ≤ 3 * b.q_total + 1 := by
      change (AuthKindFuels.ofBudget S b).M_off + 2 * (AuthKindFuels.ofBudget S b).M_on + 1 ≤
        3 * b.q_total + 1; omega
    exact le_trans (bits_mono hCap) (bits_three_mul_add_one_le b.q_total)
  have hMaxLe :
      max (1733 * (AuthKindFuels.ofBudget S b).K_ro + 9500 * (AuthKindFuels.ofBudget S b).K_on +
          24000 * (AuthKindFuels.ofBudget S b).M_dh + 7000 * (AuthKindFuels.ofBudget S b).M_sess + 190000)
        (authKind1ArmCostBound (AuthKindFuels.ofBudget S b) + 15) + 26 ≤
      12000 * b.q_total + 24000 * min b.q_total S.N_dh + 7000 * min b.q_total S.N_sess_tot + 200000 := by
    dsimp only [authKind1ArmCostBound]
    have hL : 1733 * (AuthKindFuels.ofBudget S b).K_ro + 9500 * (AuthKindFuels.ofBudget S b).K_on +
        24000 * (AuthKindFuels.ofBudget S b).M_dh + 7000 * (AuthKindFuels.ofBudget S b).M_sess + 190000 + 26 ≤
        12000 * b.q_total + 24000 * min b.q_total S.N_dh + 7000 * min b.q_total S.N_sess_tot + 200000 := by
      clear hInit hH hFin hCapB; omega
    have hR : 4420 * bits (AuthKindFuels.ofBudget S b).K_cap +
        1364 * (AuthKindFuels.ofBudget S b).K_on + 5150 + 15 + 26 ≤
        12000 * b.q_total + 24000 * min b.q_total S.N_dh + 7000 * min b.q_total S.N_sess_tot + 200000 := by
      clear hInit hH hFin hL; omega
    have hM := max_le (Nat.le_sub_of_add_le hL) (Nat.le_sub_of_add_le hR)
    exact (Nat.add_le_add_right hM 26).trans (Nat.sub_add_cancel (by clear * -; omega)).le
  have hHStep : max 1 ((a1g2RecvKindProg S b).handle.cost + 32) ≤
      12000 * b.q_total + 24000 * min b.q_total S.N_dh + 7000 * min b.q_total S.N_sess_tot + 200050 := by
    rw [Nat.max_eq_right (Nat.le_add_left 1 _)]; omega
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
  change (a1g2RecvKindInit S b).cost + b.q_total * max 1 ((a1g2RecvKindProg S b).handle.cost + 32) +
      (a1g2RecvKindFinish S b).cost ≤ _
  generalize min b.q_total S.N_dh = md at hHMul hFinLe ⊢
  generalize min b.q_total S.N_sess_tot = ms at hHMul hFinLe ⊢
  generalize Nat.log 2 S.N_dh = ld at hInit ⊢
  generalize Nat.log 2 S.N_sess_tot = ls
  generalize b.q_total = q at hHMul hFinLe ⊢
  nlinarith [Nat.zero_le (q * ld), Nat.zero_le (q * ls), Nat.zero_le (md ^ 2), Nat.zero_le (md * ms)]

theorem a1g2RecvKindProg_totalSigQueries_le (S : Setup) (b : QueryBudget) :
    (a1g2RecvKindProg S b).totalQueries authChalIfaceSigQueryWeight samplerZeroQueryWeight b.q_total ≤
      2 * b.q_total := by
  have hInit := a1g2RecvKindInit_queries_zero S b authChalIfaceSigQueryWeight chalIfaceSigQueryWeight
    tlAuthSigDdh_sigW
  have hH := (lifted_online_bounds S b).2.2.2.1
  have hFin := a1g2RecvKindFinish_sig_eq S b
  have hMul := Nat.mul_le_mul_left b.q_total hH
  change (a1g2RecvKindInit S b).queries _ _ +
      b.q_total * (a1g2RecvKindProg S b).handle.queries _ _ +
      (a1g2RecvKindFinish S b).queries _ _ ≤ _
  rw [hInit, hFin]; omega

theorem a1g2RecvKindProg_totalDdhQueries_le (S : Setup) (b : QueryBudget) :
    (a1g2RecvKindProg S b).totalQueries authChalIfaceDdhQueryWeight samplerZeroQueryWeight b.q_total ≤
      5 * b.q_total ^ 2 + b.q_total + S.N_dh + S.N_sess_tot := by
  have hInit := a1g2RecvKindInit_queries_zero S b authChalIfaceDdhQueryWeight chalIfaceDdhQueryWeight
    tlAuthSigDdh_ddhW
  have hH := (lifted_online_bounds S b).2.2.2.2.1
  have hFin := a1g2RecvKindFinish_ddh_le S b
  have hMul := Nat.mul_le_mul_left b.q_total hH
  have hSq : b.q_total * (5 * b.q_total) = 5 * b.q_total ^ 2 := by ring
  change (a1g2RecvKindInit S b).queries _ _ +
      b.q_total * (a1g2RecvKindProg S b).handle.queries _ _ +
      (a1g2RecvKindFinish S b).queries _ _ ≤ _
  rw [hInit]; omega

theorem a1g2RecvKindProg_totalPrimQueries_le (S : Setup) (b : QueryBudget) :
    (a1g2RecvKindProg S b).totalQueries authChalIfacePrimQueryWeight samplerZeroQueryWeight b.q_total ≤
      primQueryBudget S b := by
  have hInit := a1g2RecvKindInit_queries_zero S b authChalIfacePrimQueryWeight chalIfacePrimQueryWeight
    tlAuthSigDdh_primW
  have hH := (lifted_online_bounds S b).2.2.2.2.2.1
  have hFin := a1g2RecvKindFinish_prim_le S b
  have hMul := Nat.mul_le_mul_left b.q_total hH
  unfold primQueryBudget
  change (a1g2RecvKindInit S b).queries _ _ +
      b.q_total * (a1g2RecvKindProg S b).handle.queries _ _ +
      (a1g2RecvKindFinish S b).queries _ _ ≤ _
  rw [hInit]; nlinarith

theorem a1g2RecvKindProg_size_le_budget (S : Setup) (b : QueryBudget) :
    (a1g2RecvKindProg S b).size ≤
      reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) := by
  have hInit := a1g2RecvKindInit_size_le S b
  have hH := (lifted_online_bounds S b).2.2.2.2.2.2
  have hFin := a1g2RecvKindFinish_size_le S b
  unfold reductionSizeBudget
  change (a1g2RecvKindInit S b).size + (a1g2RecvKindProg S b).handle.size +
      (a1g2RecvKindFinish S b).size ≤ _
  omega

theorem a1g2RecvKindProg_blockBounded (S : Setup) (b : QueryBudget) (ℓ : ℕ) :
    GRedBlockBounded S b ℓ (a1g2RecvKindProg S b) :=
  gredBlockBounded_atomic_of_totalCost_le
    ((rfl : pqAuthSigAndDdhIface.smp = _root_.ReductionDsl.pqAtomicSamplers) ▸
      pqAtomicSamplers_sizeHonest)
    (one_le_pqAuthChalIface_qCost one_le_sigAndDdhOracle_qCost)
    one_le_pqAtomicSamplers_sCost S b ℓ (a1g2RecvKindProg S b)
    (a1g2RecvKindProg_totalCost_le_stepCostBudget S b)
    (a1g2RecvKindProg_size_le_budget S b)
    (Computational.Proofs.SignalPqxdh.PqFixFacts.pqIoF_auth_sigAndDdh S)
    (Computational.Proofs.SignalPqxdh.PqFixFacts.pqAtomicSamplers_fixHonest S b)
    (a1g2RecvKindProg_fix S b)

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvCost
