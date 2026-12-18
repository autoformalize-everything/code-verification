/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvH -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFTightRawAuth -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSplitCosts -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostRo
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHCostOn
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvHCost
import Computational.Proofs.WordRAM.Compile.CompOpsBLemmas
import Computational.Proofs.WordRAM.Compile.LenAIRfl
import Computational.Proofs.WordRAM.Compile.PqMFAuthM5Base
import Computational.Proofs.WordRAM.Compile.PqMFNodesAuth1
import Computational.Proofs.WordRAM.Compile.PqMFNodesKeyInd
import Computational.Proofs.WordRAM.Compile.PqMFTightAuth
import Computational.Proofs.WordRAM.Compile.PqMFTightAuthCodec
import Computational.Proofs.WordRAM.Compile.PqMFTightNoQHM
import Computational.Proofs.WordRAM.Compile.PqQueriesInLift
import Computational.Proofs.WordRAM.Compile.PqQueriesInLiftAuth
import Computational.Proofs.WordRAM.Compile.QueriesInTac
import Computational.Proofs.WordRAM.Form1.AuthGapDhKHSize
import Computational.Proofs.WordRAM.Form1.PqOpsShadowAuth
import Computational.Proofs.WordRAM.Form1.PqT1TightHalts
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps

/-!
# Macro-Free Word-RAM Compilation, Split Costs, Fuels & `RawStats1` for Audit-M5 `gdhRecv`
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqMFAuthM5GdhRecv

open CompCompileOn (QueriesIn)
open CompCompileOpsOn (redOpsB)
open CompOpsBLemmas (compOpsB_bind compOpsB_iteD compOpsB_rename exprOpsB_rename)
open CompileRed (RedCode)
open CompileSim (compileRedB)
open CompileSimOn (RedQueriesIn)
open Computational.Proofs.SignalPqxdh.AtomicLift (compLitSize compRename compRename_cost embedTy
  exprLitSize exprRename mapComp mapComp_size_le pqOpLitSize tlAuthSigDdh tlAuthSigDdh_sizeLe)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  aDrKeyAtomicE aNoneAtomicE aRootKdfAtomicE authQueryAtomicTy authRecvQAtomicTy authRespAtomicTy
  authSendQAtomicTy dispatchAuthQ liftExpr1 liftExpr2 wk1)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase (dispatchAuthQ_size_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (a1g2ShadowStTy
  a1gArm_corrupt a1gArm_genOPK a1gArm_initPrin a1gArm_registerKey a1gArm_revealDh a1gArm_roQuery
  a1gHaltGuard2E a1gHaltGuard2E_size_le a1gWrapCoreArm auxFgCtrE auxFgRoAvlE auxFgRootCtrE
  auxFgRootRoAvlE auxFgRootSessE auxFgSessE auxPutSessSliceE auxRawAvlE auxSessSliceE fgAuxMkE
  fgCoreArm_corrupt fgCoreArm_genOPK fgCoreArm_initPrin fgCoreArm_registerKey fgCoreArm_revealDh
  fgCoreArm_roQuery liftCs0 liftCs1 liftGdh0 liftGdh1 patchWithShadowC rootPatchWithShadowC saFgCtr
  saFgSess saRootCtr saRootSess sampleRootPair64LegC simPrependFgAndLogE simPrependLogE
  simPrependRawAndLogE simPrependRootE)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn (a1g2Kind0ArmCostBound
  a1gArm_corrupt_cost_le a1gArm_corrupt_size_sharp_le a1gArm_genOPK_cost_le
  a1gArm_genOPK_size_sharp_le a1gArm_initPrin_cost_le a1gArm_initPrin_size_sharp_le
  a1gArm_registerKey_cost_le a1gArm_registerKey_size_sharp_le a1gArm_revealDh_cost_le
  a1gArm_revealDh_size_sharp_le authKind0ArmSizeBound)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostRo (a1gArm_roQuery_cost_le
  a1gArm_roQuery_size_le authKind1ArmCostBound authKind1ArmSizeBound)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (a1gArm_genSPKH
  a1gArm_roRootQueryH fgCoreArm_genSPKH fgCoreArm_roRootQueryH roRootBoth32E sendBundleOkB5E)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHCost (a1gArm_roRootQueryH_cost_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHCostOn (a1g2Kind0ArmCostBoundH
  a1gArm_genSPKH_cost_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecv (a1g2RecvInitDsl
  a1g2RecvKindFinish a1g2RecvKindInit a1g2RecvShadowStTy a1gRecvLiftA1gArm fgExtractM5RecvK
  fgInitRecv2Dsl iasAdG iasAeadCtG iasMsgPlainG iasMsgPlainWireG initSendRecDh1CandK
  sampleMsgKeys80GdhC sampleRoleRecv2C)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvCost (a1g2RecvKindFinish_cost_le
  a1g2RecvKindFinish_size_le a1g2RecvKindInit_cost_le a1g2RecvKindInit_size_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvH (a1g2RecvKindHandleH
  a1g2RecvKindProgH a1gRecvArm_recvH a1gRecvArm_sendH checkBundleProvExactGdhCH
  checkBundleSpkHonIdealGdhCH clampBundleB5E fgM5RecvSendShadowCH fgM5RecvSendShadowLegCH
  fgM5RecvShadowBH fgM5RecvShadowCH koskSenderOkPowsHC matchIdealAuthHandshakePreC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvHCost (a1g2RecvKindHandleH_cost_unsplit_le
  a1g2RecvKindProgH_totalCost_le_stepCostBudget a1gRecvArm_recvH_bounds a1gRecvArm_sendH_bounds)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlInsertAtPathC
  avlSearchB192C avlSearchPair32C)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes exprNodes)
open Form1.AuthGapDhKHSize (a1gArm_genSPKH_size_sharp_le a1gArm_roRootQueryH_size_le)
open Form1.GenOKCAt (DispatchesToS costAtS costAtS_le_arm_cost_of_dispatchesToS)
open Form1.KindFuel (withKindFuels)
open Form1.PqOpsShadowAuth (compOpsB_dispatchAuthQ)
open Form1.PqT1TightHalts (stepCostBudget_eq_RAM)
open Form1.Pqxdh.CanonAuFuelsT (canonAuKiTruncC_cost_le canonAuTruncC canonAuTruncR
  canonKiTruncC_auth_stats)
open Form1.Pqxdh.CanonComp (AuthPTagInRange AuthSigDdhTagInRange mapQueryRed tightWidths)
open Form1.Pqxdh.Desc (compQueries compSamps)
open Form1.Pqxdh.Link (pqBaseSampFn)
open Form1.Pqxdh.PqCanonClampIn (clampExprSize clampIn1 clampTypeCost compRename_size
  cost_clampPhase1_le redQueriesIn_clampIn1 size_clampIn1_le)
open Form1.Pqxdh.PqCanonFuels (AuthSplitNums authNIO_ge_n canonAuthNatFuels
  natRC_all_fuels_ok_offOn stepCostBudgetRAM_floor)
open Form1.Pqxdh.PqCanonHeadline (armSplitNumsOf1 canonAuthSplitNums)
open Form1.Pqxdh.PqCanonMFOps (redOpsB_of_sites)
open Form1.Pqxdh.PqCanonRes (authKindCounts_le_q_total pqCanonTSplit pqCanonTUnif)
open Form1.Pqxdh.PqCanonSimHoles (AuthNatFuels authAnsCap)
open Form1.Pqxdh.PqCanonSplitCosts (SplitCost1Cert)
open Form1.Pqxdh.PqQuerySerG (auAuthSigDdhCapG auAuthSigDdhCapG_le pqECNatAuthSigDdhCapG)
open Form1.Pqxdh.UnboundedAssembly (UnboundedAuthSide authNIO)
open Native.PqPhaseCodec (boolLay_phaseDesLen layW_authQ layW_bool layW_pbPair natRC
  pbPairLay_phaseDesLen pbSer_len sp_pbSer sp_unitSer unitSer_len)
open Native.PqPhaseLaySer (authQLay authRSer boolLay pbPairLay pbSer unitSer)
open Native.PqQuerySer (pqAuthSigDdhQuerySer)
open PqAuthMFTable (pqAuthEMF pqAuthMFOpB)
open PqMFAuthM5Base (ExprOk LegOk authPhaseB_ite authPhaseB_mapComp_tlAuthSigDdh authPhaseB_ret
  compNB_ite compOpsB_caseOpt compOpsB_liftGdhComp_legacy compOpsB_mapComp_tlAuthSigDdh_pqAuthMF
  exprOpsB_mapExpr_pqAuthMF legAuthCompLen legAuthExprLen legAuthPhaseB legAuthPhaseB_liftGdhComp
  legAuthSamps legacyLitMFB pqAuthTightExprLen_mapExpr)
open PqMFNodesAuth1 (compNB_a1gArm_corrupt compNB_a1gArm_genOPK compNB_a1gArm_genSPKH
  compNB_a1gArm_initPrin compNB_a1gArm_registerKey compNB_a1gArm_revealDh compNB_a1gArm_roQuery
  compNB_a1gArm_roRootQueryH compNB_dispatchAuthQ compNB_liftGdh1)
open PqMFNodesKeyInd (compNB compNB_bind compNB_mapComp_tlAuthSigDdh compNB_mono compNB_ret
  compNodes_rename exprNB exprNodes_mapExpr exprNodes_rename legMapNB legMapNodes)
open PqMFTightAuth (authPhaseB authPhaseB_bind authPhaseB_caseOpt authPhaseB_clampPhase1
  authPhaseB_dispatchAuthQ authPhaseB_mono authPhaseB_rename compNB_clampPhase1 compQueries_rename
  compSamps_rename exprLenB of_authPhaseB of_exprLenB pqAuthTightCompLen pqAuthTightCompLen_rename
  pqAuthTightExprLen pqAuthTightExprLen_rename)
open PqMFTightAuthCodec (auth_handlePC_small22 natFinishPC_small22 natInitPC_small22
  wordsFor_fb_hb2M_le_two_pow_192)
open PqMFTightNoQHM (noQHM_authRSer noQHM_natFinishPC noQHM_natHandlePC noQHM_natInitPC
  noQHM_pbSer noQHM_pqAuthSigDdhQuerySer noQHM_unitSer)
open PqMFTightRawAuth (generic_auth_raw1)
open PqMFTightReloc (RawStats1)
open PqQueriesInLift (qin_compRename qin_liftBase qin_liftGdhComp qin_liftGdhToSigDdh qin_mapComp)
open PqQueriesInLiftAuth (qin_liftChal qin_liftPrimComp)
open ReSamp (cost_reSampC reSampI reSampR)
open SitesBudgetV (compOpsB exprOpsB)
open _root_.MainSecurity (OracleRAMTransducer wordsFor)
open _root_.MainSecurity.RAMBound (RAMKindBudget)
open _root_.ReductionDsl (Comp CostedReduction Expr Iface PB Ty Var bits bits_mono pqAtomicOps
  pqAtomicSig reductionSizeBudget)
open _root_.SignalPqxdh (AuthQuery F_X25519 QueryBudget Setup authSpec)
open _root_.SignalPqxdh.Costed (authCodec pqAuthSigAndDdhIface)
open _root_.SignalPqxdh.LegacyCosted (pqGapDhIface pqPrimIface pqSig pqxdhOps)
open _root_.SignalPqxdh.Security (authKindCounts authQueryKind le_stepCostBudgetSplit_of_lead_le
  le_stepCostBudget_of_lead_le stepCostBudget stepCostBudgetRAM stepCostBudgetSplit
  stepCostBudgetSplitRAM stepCostLead_floor_le two_pow_16_le_stepCostLead)
open _root_.SignalPqxdh.Security.RAM (authWireMin)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (Ext aBundle aInitPrin aNone aPk aRecvHonest
  aRecvUnfresh aSendFresh aSendUnfresh anyMV bindV buIkB buMk buOpkB buPqspkB buPqspkId buPqspkSig
  buSpkB buSpkId buSpkSig bundleLenOkE bytesEmpty caseOptV caseSumV ddhEqC ddhEqOptC eAny eCaseOpt
  eCaseSum eFind eLet eLet2 eMap encEC encKEM entryMatchesC feDk feP1 feP2 feP3 feP4 feSs findHonestC
  findHonestHC findMV findMap2C firstMsgADE foldMV fsBase fsL fsLog fsMk fsPows fsRaw fsResp
  fsRootL fsUpd hdEkAPk hdIkAPk hdKemCt hdMk hdOpkId hdPqspkId hdSpkId isAdvPowsC
  isGameOpkC isGameOpkHC isGameSpkC isGameSpkHC isSomeE koskBundleOkPowsC koskBundleOkPowsHC
  koskSenderOkPowsC kyberCheckE kyberEq letV logScan2C lookupSpkSkC mapMV mkPairPosC mkSecretPosC
  nat2Eq nat3Eq natEq oeConsumed oeOpkPk oeOpkSk oeUpd optFst optSnd optU32Eq pa2Role pa2U pa2V
  peCorrupted peIkAPk peIkSignPk peMk peSecIKA0 peSecIKAsign pkP1 pkP2 pkP3 pkP4 pkSs pmAeadCt
  pmEphAPk pmHdr pmPqMsg q4 reCk rePos reRk reRk1 resolveSigPkC resolveSigPkHC respCand2C
  sampleSpkPair2C sbMk sbPqspkPk sbPqspkSk sbSpkPk sbSpkSk seMk sendGuardE sidEq slice32 stAdv
  stHasWon stKyb stMk stOpks stPrin stRNE stROE stRo stRoot stSNE stSOE stSecb stSess stSpks stUpd
  stUsedN stUsedO stUsedS twoSideC twoSideOptC v zero32)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (boolOr bytesBeq catB hdrEkAPk hdrIkAPk
  hdrKemCt iasCk1_1 iasDrKey iasEkAPk iasEphAPk iasIkAPk iasKemCt iasMk iasPeerIkPk iasPeerOpkPk?
  iasPeerPqspkPk iasPeerSpkPk iasRk1 iasSpqrSalt? litB queryPrim saltBytesE sameSaltKeyE takeKB
  widenB)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (liftBase)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (liftGdhComp)

private theorem a1gRecvLiftA1gArm_cost_le {qTy : Ty pqAtomicSig}
    (arm : Comp pqAtomicOps pqAuthSigAndDdhIface [qTy, a1g2ShadowStTy, authQueryAtomicTy]
      (.prod authRespAtomicTy a1g2ShadowStTy)) : (a1gRecvLiftA1gArm arm).cost ≤ arm.cost + 15 := by
  simp only [a1gRecvLiftA1gArm, Comp.cost, Expr.cost, Expr.v0, Expr.v1, compRename_cost]; omega

local syntax "disp_inr_wrap" num term : term
local macro_rules
  | `(disp_inr_wrap 0 $t) => `($t)
  | `(disp_inr_wrap $n $t) =>
    let m := Lean.Syntax.mkNumLit (toString (n.getNat - 1))
    `(DispatchesToS.caseSum_inr rfl (disp_inr_wrap $m $t))

local macro "close_disp_inl" steps:num n:num lim:num h:ident : tactic => `(tactic| (
  refine Nat.le_trans (costAtS_le_arm_cost_of_dispatchesToS
    (disp_inr_wrap $steps (DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _))) (by decide : $n ≤ $lim)) ?_
  try simp only [compRename_cost]
  exact Nat.add_le_add_right $h $lim))

private theorem dispatchAuthQ_v1_costAtS_kind0_le {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {sTy out : Ty pqAtomicSig} {S : Setup}
    {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11} (s : sTy.denote) (q : AuthQuery S) {B₀ : ℕ}
    (hk : authQueryKind q = 0)
    (h0 : a0.cost ≤ B₀) (h1 : a1.cost ≤ B₀) (h2 : a2.cost ≤ B₀) (h3 : a3.cost ≤ B₀)
    (h4 : a4.cost ≤ B₀) (h5 : a5.cost ≤ B₀) (h6 : a6.cost ≤ B₀) (h7 : a7.cost ≤ B₀)
    (h10 : a10.cost ≤ B₀) (h11 : a11.cost ≤ B₀) :
    costAtS (dispatchAuthQ (I := I) (out := out) .v1 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)
      (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤ B₀ + 22 := by
  cases q with
  | initPrin _ => close_disp_inl 0 2 22 h0
  | corruptIK _ => close_disp_inl 1 4 22 h1
  | genSPK _ _ => close_disp_inl 2 6 22 h2
  | genOPK _ _ _ => close_disp_inl 3 8 22 h3
  | sendOPK _ _ _ _ _ => close_disp_inl 4 10 22 h4
  | sendNoOPK _ _ _ _ _ => close_disp_inl 5 12 22 h5
  | recvOPK _ _ _ _ => close_disp_inl 6 14 22 h6
  | recvNoOPK _ _ _ _ => close_disp_inl 7 16 22 h7
  | roQuery _ | roRootQuery _ => simp [authQueryKind] at hk
  | revealDhSecrets => close_disp_inl 10 22 22 h10
  | registerKey _ =>
    refine Nat.le_trans (costAtS_le_arm_cost_of_dispatchesToS
      (disp_inr_wrap 11 (DispatchesToS.refl _ _)) (by decide : 22 ≤ 22)) ?_
    simp only [compRename_cost]
    exact Nat.add_le_add_right h11 22

private theorem dispatchAuthQ_v1_costAtS_kind1_le {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {sTy out : Ty pqAtomicSig} {S : Setup}
    {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11} (s : sTy.denote) (q : AuthQuery S) {B₁ : ℕ}
    (hk : authQueryKind q = 1) (hRo : a8.cost ≤ B₁) (hRoRoot : a9.cost ≤ B₁) :
    costAtS (dispatchAuthQ (I := I) (out := out) .v1 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)
      (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤ B₁ + 20 := by
  cases q with
  | roQuery _ => close_disp_inl 8 18 20 hRo
  | roRootQuery _ _ => close_disp_inl 9 20 20 hRoRoot
  | _ => simp [authQueryKind] at hk

private theorem liftArm_cost_le {qTy : Ty pqAtomicSig}
    {arm : Comp pqAtomicOps pqAuthSigAndDdhIface [qTy, a1g2ShadowStTy, authQueryAtomicTy]
      (.prod authRespAtomicTy a1g2ShadowStTy)} {A B : ℕ}
    (h1 : arm.cost ≤ A) (h2 : A + 15 ≤ B) : (a1gRecvLiftA1gArm arm).cost ≤ B :=
  (a1gRecvLiftA1gArm_cost_le arm).trans ((Nat.add_le_add_right h1 15).trans h2)

def a1g2RecvKindProgH_splitCert (S : Setup) (b : QueryBudget) :
    SplitCost1Cert (a1g2RecvKindProgH S b) authQueryKind (authKindCounts b)
      (stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) :=
  let F := AuthKindFuels.ofBudget S b
  { cFix := (1820 + 25 * Nat.log 2 S.N_dh) +
      (600 + 400 * F.M_on + 900 * F.M_off + 800 * F.M_dh + 500 * F.M_sess +
        130 * (F.M_on * F.M_dh) + 280 * F.M_dh ^ 2 + 40 * (F.M_dh * F.M_sess))
    cOn := 1800 * F.K_ro + 40000 * F.K_on + 30000 * min F.K_on S.N_dh + 200026
    cOff := 4500 * bits F.K_cap + 1375 * F.K_on + 6026
    fix_le := Nat.add_le_add (a1g2RecvKindInit_cost_le S b) (a1g2RecvKindFinish_cost_le S b)
    on_le := fun st t ht => by
      have hMdh : min F.K_on S.N_dh = F.M_dh := AuthKindFuels.min_K_on_N_dh S b
      have : F.M_sess ≤ F.K_on := by rw [AuthKindFuels.K_on_eq_M_on S b]; exact Nat.min_le_left _ _
      have h0 : a1g2Kind0ArmCostBound S F + 15 ≤
          1800 * F.K_ro + 40000 * F.K_on + 30000 * min F.K_on S.N_dh + 200000 := by
        dsimp only [a1g2Kind0ArmCostBound]; omega
      have h0H : a1g2Kind0ArmCostBoundH S F + 15 ≤
          1800 * F.K_ro + 40000 * F.K_on + 30000 * min F.K_on S.N_dh + 200000 := by
        dsimp only [a1g2Kind0ArmCostBoundH]; omega
      have h0R : 1733 * F.K_ro + 9500 * F.K_on + 24000 * F.M_dh + 7000 * F.M_sess + 190000 ≤
          1800 * F.K_ro + 40000 * F.K_on + 30000 * min F.K_on S.N_dh + 200000 := by rw [hMdh]; omega
      dsimp only [a1g2RecvKindProgH, a1g2RecvKindHandleH]
      exact (dispatchAuthQ_v1_costAtS_kind0_le st t ht
        (liftArm_cost_le (a1gArm_initPrin_cost_le S F) h0)
        (liftArm_cost_le (a1gArm_corrupt_cost_le S F) h0)
        (liftArm_cost_le (a1gArm_genSPKH_cost_le S F) h0H)
        (liftArm_cost_le (a1gArm_genOPK_cost_le S F) h0)
        ((a1gRecvArm_sendH_bounds S b true).1.trans h0R) ((a1gRecvArm_sendH_bounds S b false).1.trans h0R)
        ((a1gRecvArm_recvH_bounds S b true).1.trans h0R) ((a1gRecvArm_recvH_bounds S b false).1.trans h0R)
        (liftArm_cost_le (a1gArm_revealDh_cost_le S F) h0)
        (liftArm_cost_le (a1gArm_registerKey_cost_le S F) h0)).trans (by omega)
    off_le := fun st t ht => by
      have h1 : authKind1ArmCostBound F + 15 ≤ 4500 * bits F.K_cap + 1375 * F.K_on + 6000 := by
        dsimp only [authKind1ArmCostBound]; omega
      dsimp only [a1g2RecvKindProgH, a1g2RecvKindHandleH]
      exact (dispatchAuthQ_v1_costAtS_kind1_le st t ht
        (liftArm_cost_le (a1gArm_roQuery_cost_le F) h1)
        (liftArm_cost_le (a1gArm_roRootQueryH_cost_le F) h1)).trans (by omega)
    split_le := by
      change _ ≤ stepCostBudgetSplit S b (b.q_ro + b.q_roRoot)
      have hKon : F.K_on = F.M_on := AuthKindFuels.K_on_eq_M_on S b
      have hMdh : min F.K_on S.N_dh = F.M_dh := AuthKindFuels.min_K_on_N_dh S b
      have hKro : F.K_ro ≤ F.M_off + F.M_on := AuthKindFuels.K_ro_le_sum S b
      have hBitsPos : 1 ≤ bits (F.M_off + 2 * F.M_on + 1) := by unfold bits; omega
      change _ + F.M_on * _ + F.M_off * _ ≤ _; rw [hMdh, hKon]
      have := Nat.mul_le_mul_left F.M_on
        (show 1800 * F.K_ro + 40000 * F.M_on + 30000 * F.M_dh + 200026 ≤
          1800 * (F.M_off + F.M_on) + 40000 * F.M_on + 30000 * F.M_dh + 200026 by omega)
      refine le_trans ?_ (le_stepCostBudgetSplit_of_lead_le two_pow_16_le_stepCostLead _ _ _)
      change _ + F.M_on * _ + F.M_off * (4500 * bits (F.M_off + 2 * F.M_on + 1) + 1375 * F.M_on + 6026) ≤
        2 ^ 16 * (F.M_on + 1) * (F.M_on + 1) + 2 ^ 15 * (F.M_on + 1) * (F.M_dh + F.M_sess) +
          2 ^ 10 * (F.M_on + F.M_off + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) +
          2 ^ 13 * (F.M_off + F.M_on) * (bits (F.M_off + 2 * F.M_on + 1) + 4) +
          2 ^ 13 * F.M_off * F.M_on + 2 ^ 11 * F.M_dh ^ 2 + 2 ^ 8 * F.M_dh * F.M_sess
      generalize bits (F.M_off + 2 * F.M_on + 1) = bk at hBitsPos ⊢
      generalize Nat.log 2 S.N_dh = ld; generalize Nat.log 2 S.N_sess_tot = ls
      have : 2 * F.M_on ≤ F.M_on ^ 2 + 1 := by zify; nlinarith [sq_nonneg ((F.M_on : ℤ) - 1)]
      nlinarith [Nat.zero_le (F.M_on * ld), Nat.zero_le (F.M_off * ld),
        Nat.zero_le (F.M_on * ls), Nat.zero_le (F.M_off * ls), Nat.zero_le (F.M_on * bk),
        Nat.zero_le (F.M_off * bk), Nat.zero_le (F.M_off * F.M_on), Nat.zero_le (F.M_on * F.M_dh),
        Nat.zero_le (F.M_on * F.M_sess), Nat.zero_le (F.M_dh * F.M_sess), Nat.zero_le (F.M_dh ^ 2)] }

@[expose] def gdhRecvSplitNums (S : Setup) (b : QueryBudget) : AuthSplitNums :=
  { canonAuthSplitNums S b with gdh := armSplitNumsOf1 (a1g2RecvKindProgH_splitCert S b) }

theorem gdhRecvSplitNums_cOn (S : Setup) (b : QueryBudget) :
    (gdhRecvSplitNums S b).gdh.cOn =
      1800 * (AuthKindFuels.ofBudget S b).K_ro + 40000 * (AuthKindFuels.ofBudget S b).K_on +
        30000 * min (AuthKindFuels.ofBudget S b).K_on S.N_dh + 200026 := by rfl

theorem gdhRecvSplitNums_cOff (S : Setup) (b : QueryBudget) :
    (gdhRecvSplitNums S b).gdh.cOff =
      4500 * bits (AuthKindFuels.ofBudget S b).K_cap + 1375 * (AuthKindFuels.ofBudget S b).K_on + 6026 := by rfl

@[expose] def gdhRecvFuels (S : Setup) (b : QueryBudget) (n : ℕ) : AuthNatFuels :=
  canonAuthNatFuels b n (gdhRecvSplitNums S b)

@[expose] def canonAuTGdhRecvR (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) :
    CostedReduction pqAtomicOps (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
      (authSpec S) (authCodec S) (.prod (PB 32) (PB 32)) .unit .bool (PB 32) :=
  reSampR (pqBaseSampFn w hw0) (canonAuTruncR tightWidths (clampIn1 (a1g2RecvKindProgH S b)))

@[expose] def canonAuTGdhRecvNatRCG (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w)
    (n : ℕ) (F : AuthNatFuels) : RedCode :=
  let FB := wordsFor w (authNIO n) + 2
  natRC (by omega) (pqAuthEMF w) (pqECNatAuthSigDdhCapG w (by omega) authAnsCap)
    (canonAuTGdhRecvR S b w (by omega)) FB (FB + 3 + 2000000)
    F.gdhXI F.gdhXS F.gdhXF F.gdhTDI F.gdhTSI F.gdhTDS F.gdhTSS F.gdhTDF F.gdhTSF
    (pbPairLay 32 32) (layW_pbPair (by omega) 32 32) (unitSer w [])
    authQLay (layW_authQ hw) (authRSer w []) boolLay (layW_bool w) (pbSer w 32 []) 3

@[expose] def authM5GdhRecvRedOf (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w)
    (n : ℕ) (F : AuthNatFuels) : OracleRAMTransducer :=
  withKindFuels
    (compileRedB 35 w (pqAuthEMF w) (pqECNatAuthSigDdhCapG w (by omega) authAnsCap)
      (canonAuTGdhRecvR S b w (by omega)) (canonAuTGdhRecvNatRCG S b hw n F)) F.gdhKs

local macro "krfl" : tactic => `(tactic| as_aux_lemma => kernel_rfl)
local macro "lok_k" : tactic => `(tactic| exact ⟨by krfl, by krfl, by krfl⟩)

private theorem legOk_finish {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {hsmp : I.smp = _root_.SignalPqxdh.LegacyCosted.pqSamplers}
    {K' L' S' Q' K L S Q : Nat} {Γ t} {c : Comp pqxdhOps I Γ t}
    (hc : LegOk K L S Q c hsmp) (hK : K ≤ K') (hL : L ≤ L') (hS : S ≤ S') (hQ : Q ≤ Q') :
    LegOk K' L' S' Q' c hsmp := hc.le hK hL hS hQ

private theorem legOk_liftChal {C : _root_.SignalPqxdh.LegacyCosted.ChallengerOracle}
    {K L S Q : Nat} {Γ t} {c : Comp pqxdhOps pqPrimIface Γ t} (hc : LegOk K L S Q c) :
    LegOk K L S Q (Comp.liftChal (C := C) c) := by
  have h1 : ∀ {Γ t} (c : Comp pqxdhOps pqPrimIface Γ t),
      legMapNodes (Comp.liftChal (C := C) c) = legMapNodes c ∧
      legAuthCompLen rfl (Comp.liftChal (C := C) c) = legAuthCompLen rfl c ∧
      legAuthSamps rfl (Comp.liftChal (C := C) c) = legAuthSamps rfl c ∧
      compQueries (Comp.liftChal (C := C) c) = compQueries c ∧
      compOpsB legacyLitMFB (Comp.liftChal (C := C) c) = compOpsB legacyLitMFB c := by
    intro Γ t c
    induction c with
    | sample _ _ | query _ _ => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | _ => simp [Comp.liftChal, legMapNodes, legAuthCompLen, legAuthSamps, compQueries, compOpsB, *]
  obtain ⟨e1, e2, e3, e4, e5⟩ := h1 c
  exact ⟨by simpa only [legMapNB, e1] using hc.nb,
    by simpa only [legAuthPhaseB, e2, e3, e4] using hc.pb, e5.trans hc.ops⟩

private theorem legOk_mapM {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {hsmp : I.smp = _root_.SignalPqxdh.LegacyCosted.pqSamplers}
    {K0 L0 K1 L1 S1 Q1 : Nat} {Γ a b} (K : Nat)
    {l : Expr pqxdhOps Γ (.list a)} {f : Comp pqxdhOps I (a :: Γ) b}
    (hl : ExprOk K0 L0 l) (hf : LegOk K1 L1 S1 Q1 f hsmp) :
    LegOk (K0 + K1 + 1) (L0 + L1 + 52) S1 Q1 (.mapM K l f) hsmp := by
  have h1 := hf.pb; simp only [legAuthPhaseB, Bool.and_eq_true] at h1
  have := Nat.le_of_ble_eq_true hl.nb; have := Nat.le_of_ble_eq_true hl.pb
  have := Nat.le_of_ble_eq_true hf.nb; have := Nat.le_of_ble_eq_true h1.1.1
  exact ⟨Nat.ble_eq_true_of_le (by dsimp only [legMapNodes]; omega), by
    simp only [legAuthPhaseB, legAuthCompLen, legAuthSamps, compQueries, Bool.and_eq_true]
    exact ⟨⟨Nat.ble_eq_true_of_le (by omega), h1.1.2⟩, h1.2⟩,
    by simp only [compOpsB, hl.ops, hf.ops, Bool.and_self]⟩

private theorem authPhaseB_liftCs0 {L S Q : Nat} {out : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    {c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface [] out}
    (hc : legAuthPhaseB L S Q c = true) :
    authPhaseB L S Q (liftCs0 (Γ := Γ) c) = true :=
  (authPhaseB_rename L S Q _ _).trans (authPhaseB_mapComp_tlAuthSigDdh hc)

private theorem authPhaseB_liftCs1 {L S Q Le : Nat} {a out : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    {c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface [a] out}
    {e : Expr pqAtomicOps Γ (embedTy a)}
    (he : exprLenB Le e = true) (hc : legAuthPhaseB L S Q c = true) :
    authPhaseB (Le + L + 6) S Q (liftCs1 c e) = true := by
  unfold liftCs1
  exact authPhaseB_mono (L := Le + L + 6) (S := 0 + S) (Q := 0 + Q) le_rfl (by omega) (by omega)
    (authPhaseB_bind (authPhaseB_ret he)
      ((authPhaseB_rename L S Q _ _).trans (authPhaseB_mapComp_tlAuthSigDdh hc)))

private theorem authPhaseB_liftGdh0 {L S Q : Nat} {out : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    {c : Comp pqxdhOps pqGapDhIface [] out} (hc : legAuthPhaseB L S Q c = true) :
    authPhaseB L S Q (liftGdh0 (Γ := Γ) c) = true :=
  authPhaseB_liftCs0 (legAuthPhaseB_liftGdhComp hc)

private theorem authPhaseB_liftGdh1 {L S Q Le : Nat} {a out : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    {c : Comp pqxdhOps pqGapDhIface [a] out} {e : Expr pqAtomicOps Γ (embedTy a)}
    (he : exprLenB Le e = true) (hc : legAuthPhaseB L S Q c = true) :
    authPhaseB (Le + L + 6) S Q (liftGdh1 c e) = true :=
  authPhaseB_liftCs1 he (legAuthPhaseB_liftGdhComp hc)

private theorem compOpsB_liftCs0 {out : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    {c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface [] out}
    (hc : compOpsB legacyLitMFB c = true) :
    compOpsB pqAuthMFOpB (liftCs0 (Γ := Γ) c) = true :=
  (compOpsB_rename pqAuthMFOpB (mapComp tlAuthSigDdh c) (fun {_} => _)).trans
    (compOpsB_mapComp_tlAuthSigDdh_pqAuthMF hc)

private theorem compOpsB_liftCs1 {a out : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    {c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface [a] out}
    {e : Expr pqAtomicOps Γ (embedTy a)}
    (he : exprOpsB pqAuthMFOpB e = true) (hc : compOpsB legacyLitMFB c = true) :
    compOpsB pqAuthMFOpB (liftCs1 c e) = true :=
  compOpsB_bind (by simp only [compOpsB, he])
    ((compOpsB_rename pqAuthMFOpB (mapComp tlAuthSigDdh c) (fun {_} => _)).trans
      (compOpsB_mapComp_tlAuthSigDdh_pqAuthMF hc))

private theorem compOpsB_liftGdh0 {out : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    {c : Comp pqxdhOps pqGapDhIface [] out} (hc : compOpsB legacyLitMFB c = true) :
    compOpsB pqAuthMFOpB (liftGdh0 (Γ := Γ) c) = true :=
  compOpsB_liftCs0 ((compOpsB_liftGdhComp_legacy c).trans hc)

private theorem compOpsB_liftGdh1 {a out : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    {c : Comp pqxdhOps pqGapDhIface [a] out} {e : Expr pqAtomicOps Γ (embedTy a)}
    (he : exprOpsB pqAuthMFOpB e = true) (hc : compOpsB legacyLitMFB c = true) :
    compOpsB pqAuthMFOpB (liftGdh1 c e) = true :=
  compOpsB_liftCs1 he ((compOpsB_liftGdhComp_legacy c).trans hc)

private theorem exprNodes_liftExpr2_le {a b c : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    {e : Expr pqxdhOps [a, b] c} {arg0 : Expr pqAtomicOps Γ (embedTy a)}
    {arg1 : Expr pqAtomicOps Γ (embedTy b)} {K : Nat} (he : exprNB K e = true) :
    exprNodes (liftExpr2 e arg0 arg1) ≤ exprNodes arg0 + exprNodes arg1 + (K + 2) := by
  have := Nat.le_of_ble_eq_true he
  simp only [liftExpr2, exprNodes, exprNodes_rename, exprNodes_mapExpr]; omega

private theorem exprLen_liftExpr1_le {a b : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    {e : Expr pqxdhOps [a] b} {argE : Expr pqAtomicOps Γ (embedTy a)} {L : Nat}
    (he : Nat.ble (legAuthExprLen e) L = true) :
    pqAuthTightExprLen (liftExpr1 e argE) ≤ pqAuthTightExprLen argE + (L + 6) := by
  have := Nat.le_of_ble_eq_true he
  simp only [liftExpr1, pqAuthTightExprLen, pqAuthTightExprLen_rename, pqAuthTightExprLen_mapExpr]
  omega

private theorem exprLen_liftExpr2_le {a b c : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    {e : Expr pqxdhOps [a, b] c} {arg0 : Expr pqAtomicOps Γ (embedTy a)}
    {arg1 : Expr pqAtomicOps Γ (embedTy b)} {L : Nat}
    (he : Nat.ble (legAuthExprLen e) L = true) :
    pqAuthTightExprLen (liftExpr2 e arg0 arg1) ≤
      pqAuthTightExprLen arg0 + pqAuthTightExprLen arg1 + (L + 12) := by
  have := Nat.le_of_ble_eq_true he
  simp only [liftExpr2, pqAuthTightExprLen, pqAuthTightExprLen_rename, pqAuthTightExprLen_mapExpr]
  omega

private theorem exprOpsB_liftExpr1 {a b : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    {e : Expr pqxdhOps [a] b} {argE : Expr pqAtomicOps Γ (embedTy a)}
    (ha : exprOpsB pqAuthMFOpB argE = true) (he : exprOpsB legacyLitMFB e = true) :
    exprOpsB pqAuthMFOpB (liftExpr1 e argE) = true := by
  simp only [liftExpr1, exprOpsB, ha, exprOpsB_rename, exprOpsB_mapExpr_pqAuthMF, he, Bool.and_self]

private theorem exprOpsB_liftExpr2 {a b c : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    {e : Expr pqxdhOps [a, b] c} {arg0 : Expr pqAtomicOps Γ (embedTy a)}
    {arg1 : Expr pqAtomicOps Γ (embedTy b)}
    (h0 : exprOpsB pqAuthMFOpB arg0 = true) (h1 : exprOpsB pqAuthMFOpB arg1 = true)
    (he : exprOpsB legacyLitMFB e = true) :
    exprOpsB pqAuthMFOpB (liftExpr2 e arg0 arg1) = true := by
  simp only [liftExpr2, exprOpsB, h0, h1, exprOpsB_rename, exprOpsB_mapExpr_pqAuthMF, he, Bool.and_self]

private theorem exprLenB_mono {Γ t} {L1 L2 : Nat} {e : Expr pqAtomicOps Γ t}
    (hL : L1 ≤ L2) (h : exprLenB L1 e = true) : exprLenB L2 e = true :=
  Nat.ble_eq_true_of_le (le_trans (of_exprLenB h) hL)

private theorem exprLenB_pair {Γ a b} {L1 L2 : Nat}
    {e1 : Expr pqAtomicOps Γ a} {e2 : Expr pqAtomicOps Γ b}
    (h1 : exprLenB L1 e1 = true) (h2 : exprLenB L2 e2 = true) :
    exprLenB (L1 + L2 + 18) (.pair e1 e2) = true := by
  have := of_exprLenB h1; have := of_exprLenB h2
  exact Nat.ble_eq_true_of_le (by dsimp only [pqAuthTightExprLen]; omega)

private theorem a1gHaltGuard2E_nb (K_on : Nat) {Γ : List (Ty pqAtomicSig)}
    {paE : Expr pqAtomicOps Γ _} {simE : Expr pqAtomicOps Γ _}
    (hp : exprNB 10 paE = true) (hs : exprNB 10 simE = true) :
    exprNB 100 (a1gHaltGuard2E K_on paE simE) = true := by
  unfold a1gHaltGuard2E
  have := Nat.le_of_ble_eq_true hp; have := Nat.le_of_ble_eq_true hs
  exact Nat.ble_eq_true_of_le (le_trans (exprNodes_liftExpr2_le (K := 60) (by krfl)) (by omega))

private theorem a1gHaltGuard2E_pb (K_on : Nat) {Γ : List (Ty pqAtomicSig)}
    {paE : Expr pqAtomicOps Γ _} {simE : Expr pqAtomicOps Γ _}
    (hp : exprLenB 50 paE = true) (hs : exprLenB 50 simE = true) :
    exprLenB 450 (a1gHaltGuard2E K_on paE simE) = true := by
  unfold a1gHaltGuard2E
  have := of_exprLenB hp; have := of_exprLenB hs
  exact Nat.ble_eq_true_of_le (le_trans (exprLen_liftExpr2_le (L := 335) (by krfl)) (by omega))

private theorem a1gHaltGuard2E_ops (K_on : Nat) {Γ : List (Ty pqAtomicSig)}
    {paE : Expr pqAtomicOps Γ _} {simE : Expr pqAtomicOps Γ _}
    (hp : exprOpsB pqAuthMFOpB paE = true) (hs : exprOpsB pqAuthMFOpB simE = true) :
    exprOpsB pqAuthMFOpB (a1gHaltGuard2E K_on paE simE) = true := by
  unfold a1gHaltGuard2E; exact exprOpsB_liftExpr2 hp hs (by krfl)

private theorem compNB_a1gRecvLiftA1gArm {K : Nat} {qTy : Ty pqAtomicSig}
    {arm : Comp pqAtomicOps pqAuthSigAndDdhIface [qTy, a1g2ShadowStTy, authQueryAtomicTy]
      (.prod authRespAtomicTy a1g2ShadowStTy)} (h : compNB K arm = true) :
    compNB (K + 20) (a1gRecvLiftA1gArm arm) = true := by
  have := Nat.le_of_ble_eq_true h
  exact Nat.ble_eq_true_of_le (by
    simp only [a1gRecvLiftA1gArm, compNodes, exprNodes, Expr.v0, Expr.v1, compNodes_rename]; omega)

private theorem authPhaseB_a1gRecvLiftA1gArm {L S Q : Nat} {qTy : Ty pqAtomicSig}
    {arm : Comp pqAtomicOps pqAuthSigAndDdhIface [qTy, a1g2ShadowStTy, authQueryAtomicTy]
      (.prod authRespAtomicTy a1g2ShadowStTy)} (h : authPhaseB L S Q arm = true) :
    authPhaseB (L + 200) S Q (a1gRecvLiftA1gArm arm) = true := by
  obtain ⟨hL, hS, hQ⟩ := of_authPhaseB h
  simp only [authPhaseB, Bool.and_eq_true]
  refine ⟨⟨Nat.ble_eq_true_of_le ?_, Nat.ble_eq_true_of_le ?_⟩, Nat.ble_eq_true_of_le ?_⟩
  · simp only [a1gRecvLiftA1gArm, pqAuthTightCompLen, pqAuthTightExprLen, Expr.v0, Expr.v1,
      pqAuthTightCompLen_rename]; omega
  · simp only [a1gRecvLiftA1gArm, compSamps, compSamps_rename]; omega
  · simp only [a1gRecvLiftA1gArm, compQueries, compQueries_rename]; omega

private theorem compOpsB_a1gRecvLiftA1gArm {qTy : Ty pqAtomicSig}
    {arm : Comp pqAtomicOps pqAuthSigAndDdhIface [qTy, a1g2ShadowStTy, authQueryAtomicTy]
      (.prod authRespAtomicTy a1g2ShadowStTy)} (h : compOpsB pqAuthMFOpB arm = true) :
    compOpsB pqAuthMFOpB (a1gRecvLiftA1gArm arm) = true := by
  unfold a1gRecvLiftA1gArm
  exact compOpsB_bind rfl (compOpsB_bind (by simp only [compOpsB_rename]; exact h) rfl)

private theorem authPhaseB_a1gWrapCoreArm {L S Q : Nat} (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    {stE : Expr pqAtomicOps Γ a1g2ShadowStTy} {core : Comp pqAtomicOps _ Γ _}
    (hs : exprLenB 20 stE = true) (hc : authPhaseB L S Q core = true) :
    authPhaseB (L + 860) S Q (a1gWrapCoreArm F stE core) = true := by
  have hst := of_exprLenB hs
  have hG : exprLenB 450 (a1gHaltGuard2E F.K_on (.fst (.fst (.fst stE))) (.snd (.fst (.fst stE)))) = true :=
    a1gHaltGuard2E_pb F.K_on
      (Nat.ble_eq_true_of_le (by dsimp only [pqAuthTightExprLen]; omega))
      (Nat.ble_eq_true_of_le (by dsimp only [pqAuthTightExprLen]; omega))
  have hNone : exprLenB 30 (aNoneAtomicE (Γ := Γ)) = true := by krfl
  unfold a1gWrapCoreArm
  refine authPhaseB_mono (L := 450 + 80 + (60 + (L + 230 + 6) + 6) + 20) (S := 0 + (0 + (S + 0)))
    (Q := 0 + (0 + (Q + 0))) (by omega) (by omega) (by omega)
    (authPhaseB_ite (Lc := 450) (Lt := 80) (St := 0) (Qt := 0)
      (Le := 60 + (L + 230 + 6) + 6) (Se := 0 + (S + 0)) (Qe := 0 + (Q + 0)) hG
      (authPhaseB_ret (Nat.ble_eq_true_of_le (by
        have := of_exprLenB hNone; dsimp only [pqAuthTightExprLen]; omega)))
      (authPhaseB_bind (L1 := 60) (S1 := 0) (Q1 := 0) (L2 := L + 230 + 6) (S2 := S + 0) (Q2 := Q + 0)
        (authPhaseB_ret (Nat.ble_eq_true_of_le (by dsimp only [pqAuthTightExprLen]; omega)))
        (authPhaseB_bind (L1 := L) (S1 := S) (Q1 := Q) (L2 := 230) (S2 := 0) (Q2 := 0)
          ((authPhaseB_rename L S Q _ _).trans hc) (by krfl))))

private theorem compOpsB_a1gWrapCoreArm (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    {stE : Expr pqAtomicOps Γ a1g2ShadowStTy} {core : Comp pqAtomicOps _ Γ _}
    (hs : exprOpsB pqAuthMFOpB stE = true) (hc : compOpsB pqAuthMFOpB core = true) :
    compOpsB pqAuthMFOpB (a1gWrapCoreArm F stE core) = true := by
  unfold a1gWrapCoreArm
  refine compOpsB_iteD (a1gHaltGuard2E_ops F.K_on (by simp [exprOpsB, hs]) (by simp [exprOpsB, hs]))
    (by simp [compOpsB, exprOpsB, hs]; krfl) ?_
  exact compOpsB_bind (by simp [compOpsB, exprOpsB, hs])
    (compOpsB_bind (by simp only [compOpsB_rename]; exact hc) rfl)

private theorem authPhaseB_avlSearchB192C (cap : Nat) {V : Ty pqAtomicSig} {Γ} {Lt Lk : Nat}
    {tE : Expr pqAtomicOps Γ _} {kE : Expr pqAtomicOps Γ _}
    (ht : exprLenB Lt tE = true) (hk : exprLenB Lk kE = true) :
    authPhaseB (Lt + Lk + 1260) 0 0 (avlSearchB192C (I := pqAuthSigAndDdhIface) (V := V) cap tE kE) = true := by
  have := of_exprLenB ht; have := of_exprLenB hk; unfold avlSearchB192C
  exact authPhaseB_mono (L := (Lt + Lk + 18) + 1236 + 6) (S := 0 + 0) (Q := 0 + 0) (by omega) (by decide) (by decide)
    (authPhaseB_bind (L1 := Lt + Lk + 18) (S1 := 0) (Q1 := 0) (L2 := 1236) (S2 := 0) (Q2 := 0)
      (authPhaseB_ret (Nat.ble_eq_true_of_le (by dsimp only [pqAuthTightExprLen]; omega))) (by krfl))

private theorem authPhaseB_avlSearchPair32C (cap : Nat) {V : Ty pqAtomicSig} {Γ}
    {tE : Expr pqAtomicOps Γ _} {kE : Expr pqAtomicOps Γ _}
    (ht : exprLenB 200 tE = true) (hk : exprLenB 200 kE = true) :
    authPhaseB 3000 0 0 (avlSearchPair32C (I := pqAuthSigAndDdhIface) (V := V) cap tE kE) = true := by
  have := of_exprLenB ht; have := of_exprLenB hk; unfold avlSearchPair32C
  exact authPhaseB_mono (L := 450 + 2500 + 6) (S := 0 + 0) (Q := 0 + 0) (by decide) (by decide) (by decide)
    (authPhaseB_bind (L1 := 450) (S1 := 0) (Q1 := 0) (L2 := 2500) (S2 := 0) (Q2 := 0)
      (authPhaseB_ret (Nat.ble_eq_true_of_le (by dsimp only [pqAuthTightExprLen]; omega))) (by krfl))

private theorem authPhaseB_avlInsertAtPathC (cap : Nat) {K V : Ty pqAtomicSig} {Γ} {Lt Lp Lk Lv : Nat}
    {tE : Expr pqAtomicOps Γ _} {pE : Expr pqAtomicOps Γ _}
    {kE : Expr pqAtomicOps Γ _} {vE : Expr pqAtomicOps Γ _}
    (ht : exprLenB Lt tE = true) (hp : exprLenB Lp pE = true)
    (hk : exprLenB Lk kE = true) (hv : exprLenB Lv vE = true) :
    authPhaseB (Lt + Lp + Lk + Lv + 8440) 0 0 (avlInsertAtPathC (I := pqAuthSigAndDdhIface) (K := K) (V := V) cap tE pE kE vE) = true := by
  have := of_exprLenB ht; have := of_exprLenB hp; have := of_exprLenB hk; have := of_exprLenB hv
  unfold avlInsertAtPathC
  exact authPhaseB_mono (L := (Lt + Lp + Lk + Lv + 54) + 8380 + 6) (S := 0 + 0) (Q := 0 + 0) (by omega) (by decide) (by decide)
    (authPhaseB_bind (L1 := Lt + Lp + Lk + Lv + 54) (S1 := 0) (Q1 := 0) (L2 := 8380) (S2 := 0) (Q2 := 0)
      (authPhaseB_ret (Nat.ble_eq_true_of_le (by dsimp only [pqAuthTightExprLen]; omega))) (by krfl))

private theorem compOpsB_avlSearchB192C (cap : Nat) {V : Ty pqAtomicSig} {Γ}
    {tE : Expr pqAtomicOps Γ _} {kE : Expr pqAtomicOps Γ _}
    (ht : exprOpsB pqAuthMFOpB tE = true) (hk : exprOpsB pqAuthMFOpB kE = true) :
    compOpsB pqAuthMFOpB (avlSearchB192C (I := pqAuthSigAndDdhIface) (V := V) cap tE kE) = true := by
  unfold avlSearchB192C; exact compOpsB_bind (by simp [compOpsB, exprOpsB, ht, hk]) (by krfl)

private theorem compOpsB_avlSearchPair32C (cap : Nat) {V : Ty pqAtomicSig} {Γ}
    {tE : Expr pqAtomicOps Γ _} {kE : Expr pqAtomicOps Γ _}
    (ht : exprOpsB pqAuthMFOpB tE = true) (hk : exprOpsB pqAuthMFOpB kE = true) :
    compOpsB pqAuthMFOpB (avlSearchPair32C (I := pqAuthSigAndDdhIface) (V := V) cap tE kE) = true := by
  unfold avlSearchPair32C; exact compOpsB_bind (by simp [compOpsB, exprOpsB, ht, hk]) (by krfl)

private theorem compOpsB_avlInsertAtPathC (cap : Nat) {K V : Ty pqAtomicSig} {Γ}
    {tE : Expr pqAtomicOps Γ _} {pE : Expr pqAtomicOps Γ _}
    {kE : Expr pqAtomicOps Γ _} {vE : Expr pqAtomicOps Γ _}
    (ht : exprOpsB pqAuthMFOpB tE = true) (hp : exprOpsB pqAuthMFOpB pE = true)
    (hk : exprOpsB pqAuthMFOpB kE = true) (hv : exprOpsB pqAuthMFOpB vE = true) :
    compOpsB pqAuthMFOpB (avlInsertAtPathC (I := pqAuthSigAndDdhIface) (K := K) (V := V) cap tE pE kE vE) = true := by
  unfold avlInsertAtPathC; exact compOpsB_bind (by simp [compOpsB, exprOpsB, ht, hp, hk, hv]) (by krfl)

private theorem a1gArm_simple_pb (F : AuthKindFuels) {Γ a r}
    {stE : Expr pqAtomicOps Γ a1g2ShadowStTy}
    {e1 : Comp pqAtomicOps pqAuthSigAndDdhIface Γ a}
    {c2 : Comp pqAtomicOps pqAuthSigAndDdhIface (a :: Γ) r}
    {k3 : Comp pqAtomicOps pqAuthSigAndDdhIface (r :: a :: Γ) _}
    (hs : exprLenB 20 stE = true) (h1 : authPhaseB 200 0 0 e1 = true)
    (h2 : authPhaseB 46500 15 15 c2 = true) (h3 : authPhaseB 200 0 0 k3 = true) :
    authPhaseB 49500 15 15 (a1gWrapCoreArm F stE (.bind e1 (.bind c2 k3))) = true :=
  authPhaseB_mono (L := 47000 + 860) (S := 15) (Q := 15) (by decide) (by decide) (by decide)
    (authPhaseB_a1gWrapCoreArm F hs (authPhaseB_mono (L := 200 + (46500 + 200 + 6) + 6) (S := 0 + (15 + 0))
      (Q := 0 + (15 + 0)) (by decide) (by decide) (by decide)
      (authPhaseB_bind (L1 := 200) (S1 := 0) (Q1 := 0) (L2 := 46500 + 200 + 6) (S2 := 15 + 0) (Q2 := 15 + 0) h1
        (authPhaseB_bind (L1 := 46500) (S1 := 15) (Q1 := 15) (L2 := 200) (S2 := 0) (Q2 := 0) h2 h3))))

private theorem a1gArm_initPrin_pb (F : AuthKindFuels) : authPhaseB 49500 15 15 (a1gArm_initPrin F) = true := by
  unfold a1gArm_initPrin fgCoreArm_initPrin
  exact a1gArm_simple_pb F rfl (by krfl)
    (authPhaseB_mono (L := 400 + 46000 + 6) (by decide) le_rfl le_rfl (authPhaseB_liftGdh1 (L := 46000) (S := 15) (Q := 15) (Le := 400) (by krfl) (by krfl)))
    (by krfl)

private theorem a1gArm_corrupt_pb (F : AuthKindFuels) : authPhaseB 49500 15 15 (a1gArm_corrupt F) = true := by
  unfold a1gArm_corrupt fgCoreArm_corrupt
  exact a1gArm_simple_pb F rfl (by krfl)
    (authPhaseB_mono (L := 400 + 46000 + 6) (by decide) le_rfl le_rfl (authPhaseB_liftGdh1 (L := 46000) (S := 15) (Q := 15) (Le := 400) (by krfl) (by krfl)))
    (by krfl)

private theorem a1gArm_genSPKH_pb (F : AuthKindFuels) : authPhaseB 49500 15 15 (a1gArm_genSPKH F) = true := by
  unfold a1gArm_genSPKH fgCoreArm_genSPKH
  exact a1gArm_simple_pb F rfl (by krfl)
    (authPhaseB_mono (L := 400 + 46000 + 6) (by decide) le_rfl le_rfl (authPhaseB_liftCs1 (L := 46000) (S := 15) (Q := 15) (Le := 400) (by krfl) (by krfl)))
    (by krfl)

private theorem a1gArm_genOPK_pb (F : AuthKindFuels) : authPhaseB 49500 15 15 (a1gArm_genOPK F) = true := by
  unfold a1gArm_genOPK fgCoreArm_genOPK
  exact a1gArm_simple_pb F rfl (by krfl)
    (authPhaseB_mono (L := 400 + 46000 + 6) (by decide) le_rfl le_rfl (authPhaseB_liftGdh1 (L := 46000) (S := 15) (Q := 15) (Le := 400) (by krfl) (by krfl)))
    (by krfl)

private theorem a1gArm_roQuery_pb (F : AuthKindFuels) :
    authPhaseB 49800 15 15 (a1gArm_roQuery F) = true := by
  have hE1 : ∀ {Γ L} {e1 : Expr pqAtomicOps Γ _}, exprLenB L e1 = true →
      exprLenB (L + 174) (aDrKeyAtomicE e1) = true := fun h =>
    Nat.ble_eq_true_of_le (le_trans (exprLen_liftExpr1_le (L := 168) (by krfl)) (by have := of_exprLenB h; omega))
  have hE2 : ∀ {Γ L1 L2} {e1 e2 : Expr pqAtomicOps Γ _}, exprLenB L1 e1 = true →
      exprLenB L2 e2 = true → exprLenB (L1 + L2 + 442) (simPrependLogE e1 e2) = true := fun h1 h2 =>
    Nat.ble_eq_true_of_le (le_trans (exprLen_liftExpr2_le (L := 430) (by krfl))
      (by have := of_exprLenB h1; have := of_exprLenB h2; omega))
  have hE3 : ∀ {Γ L1 L2} {e1 e2 : Expr pqAtomicOps Γ _}, exprLenB L1 e1 = true →
      exprLenB L2 e2 = true → exprLenB (L1 + L2 + 485) (simPrependRawAndLogE e1 e2) = true := fun h1 h2 =>
    Nat.ble_eq_true_of_le (le_trans (exprLen_liftExpr2_le (L := 473) (by krfl))
      (by have := of_exprLenB h1; have := of_exprLenB h2; omega))
  have hE4 : ∀ {Γ L1 L2} {e1 e2 : Expr pqAtomicOps Γ _}, exprLenB L1 e1 = true →
      exprLenB L2 e2 = true → exprLenB (L1 + L2 + 802) (simPrependFgAndLogE e1 e2) = true := fun h1 h2 =>
    Nat.ble_eq_true_of_le (le_trans (exprLen_liftExpr2_le (L := 790) (by krfl))
      (by have := of_exprLenB h1; have := of_exprLenB h2; omega))
  unfold a1gArm_roQuery fgCoreArm_roQuery
  refine authPhaseB_mono (L := 48940 + 860) (S := 15) (Q := 15) (by decide) (by decide) (by decide)
    (authPhaseB_a1gWrapCoreArm F rfl ?_)
  refine authPhaseB_mono (L := 260 + ((50 + 6970 + 6) + (16 + 12850 + 28620 + 21) + 6) + 6)
    (S := 0 + (0 + (3 + 3))) (Q := 0 + (5 + (0 + 8))) (by decide) (by decide) (by decide)
    (authPhaseB_bind (L1 := 260) (S1 := 0) (Q1 := 0)
      (L2 := (50 + 6970 + 6) + (16 + 12850 + 28620 + 21) + 6) (S2 := 0 + (3 + 3)) (Q2 := 5 + (0 + 8)) (by krfl)
      (authPhaseB_bind (L1 := 50 + 6970 + 6) (S1 := 0) (Q1 := 5)
        (L2 := 16 + 12850 + 28620 + 21) (S2 := 3 + 3) (Q2 := 0 + 8)
        (authPhaseB_liftGdh1 (L := 6970) (S := 0) (Q := 5) (Le := 50) rfl (by krfl))
        (authPhaseB_caseOpt (L0 := 16) (L1 := 12850) (S1 := 3) (Q1 := 0) (L2 := 28620) (S2 := 3) (Q2 := 8) rfl ?_ ?_)))
  · refine authPhaseB_mono (L := (90 + 45 + 1260) + (16 + (520 + ((90 + 20 + 45 + 10 + 8440) + 1430 + 6) + 6) + 810 + 21) + 6)
      (S := 0 + ((3 + (0 + 0)) + 0)) (Q := 0 + ((0 + (0 + 0)) + 0))
      (by decide) (by decide) (by decide)
      (authPhaseB_bind (L1 := 90 + 45 + 1260) (S1 := 0) (Q1 := 0)
        (L2 := 16 + (520 + ((90 + 20 + 45 + 10 + 8440) + 1430 + 6) + 6) + 810 + 21) (S2 := (3 + (0 + 0)) + 0) (Q2 := (0 + (0 + 0)) + 0)
        (authPhaseB_avlSearchB192C F.K_cap (Lt := 90) (Lk := 45) (by krfl) rfl)
        (authPhaseB_caseOpt (L0 := 16) (L1 := 520 + ((90 + 20 + 45 + 10 + 8440) + 1430 + 6) + 6) (S1 := 3 + (0 + 0)) (Q1 := 0 + (0 + 0))
          (L2 := 810) (S2 := 0) (Q2 := 0) rfl
          (authPhaseB_bind (L1 := 520) (S1 := 3) (Q1 := 0) (L2 := (90 + 20 + 45 + 10 + 8440) + 1430 + 6) (S2 := 0 + 0) (Q2 := 0 + 0)
            (authPhaseB_liftGdh0 (L := 520) (S := 3) (Q := 0) (by krfl))
            (authPhaseB_bind (L1 := 90 + 20 + 45 + 10 + 8440) (S1 := 0) (Q1 := 0) (L2 := 1430) (S2 := 0) (Q2 := 0)
              (authPhaseB_avlInsertAtPathC F.K_cap (Lt := 90) (Lp := 20) (Lk := 45) (Lv := 10) (by krfl) rfl rfl rfl)
              (authPhaseB_ret (exprLenB_mono (by decide)
                (exprLenB_pair (hE1 (L := 6) rfl)
                  (exprLenB_pair (L2 := 580) (exprLenB_pair (L2 := 25) (hE3 (L1 := 15) (L2 := 70) rfl rfl) (by krfl)) (by krfl)))))))
          (authPhaseB_ret (exprLenB_mono (by decide)
            (exprLenB_pair (hE1 (L := 6) rfl)
              (exprLenB_pair (L2 := 35) (exprLenB_pair (L2 := 25) (hE2 (L1 := 15) (L2 := 45) rfl rfl) (by krfl)) (by krfl)))))))
  · refine authPhaseB_mono (L := (90 + 45 + 1260) + ((160 + 14275 + 6) + (16 + (16 + (520 + ((90 + 20 + 45 + 80 + 8440) + 1780 + 6) + 6) + 820 + 21) + 870 + 21) + 6) + 6)
      (S := 0 + (0 + (((3 + (0 + 0)) + 0) + 0))) (Q := 0 + (8 + (((0 + (0 + 0)) + 0) + 0)))
      (by decide) (by decide) (by decide)
      (authPhaseB_bind (L1 := 90 + 45 + 1260) (S1 := 0) (Q1 := 0)
        (L2 := (160 + 14275 + 6) + (16 + (16 + (520 + ((90 + 20 + 45 + 80 + 8440) + 1780 + 6) + 6) + 820 + 21) + 870 + 21) + 6)
        (S2 := 0 + (((3 + (0 + 0)) + 0) + 0)) (Q2 := 8 + (((0 + (0 + 0)) + 0) + 0))
        (authPhaseB_avlSearchB192C F.K_cap (Lt := 90) (Lk := 45) (by krfl) rfl)
        (authPhaseB_bind (L1 := 160 + 14275 + 6) (S1 := 0) (Q1 := 8)
          (L2 := 16 + (16 + (520 + ((90 + 20 + 45 + 80 + 8440) + 1780 + 6) + 6) + 820 + 21) + 870 + 21)
          (S2 := ((3 + (0 + 0)) + 0) + 0) (Q2 := ((0 + (0 + 0)) + 0) + 0)
          (authPhaseB_liftGdh1 (L := 14275) (S := 0) (Q := 8) (Le := 160) (by krfl) (by krfl))
          (authPhaseB_caseOpt (L0 := 16) (L1 := 16 + (520 + ((90 + 20 + 45 + 80 + 8440) + 1780 + 6) + 6) + 820 + 21)
            (S1 := (3 + (0 + 0)) + 0) (Q1 := (0 + (0 + 0)) + 0) (L2 := 870) (S2 := 0) (Q2 := 0) rfl
            (authPhaseB_caseOpt (L0 := 16) (L1 := 520 + ((90 + 20 + 45 + 80 + 8440) + 1780 + 6) + 6) (S1 := 3 + (0 + 0)) (Q1 := 0 + (0 + 0))
              (L2 := 820) (S2 := 0) (Q2 := 0) rfl
              (authPhaseB_bind (L1 := 520) (S1 := 3) (Q1 := 0) (L2 := (90 + 20 + 45 + 80 + 8440) + 1780 + 6) (S2 := 0 + 0) (Q2 := 0 + 0)
                (authPhaseB_liftGdh0 (L := 520) (S := 3) (Q := 0) (by krfl))
                (authPhaseB_bind (L1 := 90 + 20 + 45 + 80 + 8440) (S1 := 0) (Q1 := 0) (L2 := 1780) (S2 := 0) (Q2 := 0)
                  (authPhaseB_avlInsertAtPathC F.K_cap (Lt := 90) (Lp := 20) (Lk := 45) (Lv := 80) (by krfl) rfl rfl (by krfl))
                  (authPhaseB_ret (exprLenB_mono (by decide)
                    (exprLenB_pair (hE1 (L := 6) rfl)
                      (exprLenB_pair (L2 := 580) (exprLenB_pair (L2 := 25) (hE4 (L1 := 15) (L2 := 100) rfl rfl) (by krfl)) (by krfl)))))))
              (authPhaseB_ret (exprLenB_mono (by decide)
                (exprLenB_pair (hE1 (L := 15) rfl)
                  (exprLenB_pair (L2 := 35) (exprLenB_pair (L2 := 25) (hE2 (L1 := 15) (L2 := 45) rfl rfl) (by krfl)) (by krfl))))))
            (authPhaseB_ret (exprLenB_mono (by decide)
              (exprLenB_pair (hE1 (L := 60) rfl)
                (exprLenB_pair (L2 := 35) (exprLenB_pair (L2 := 25) (hE2 (L1 := 15) (L2 := 45) rfl rfl) (by krfl)) (by krfl))))))))

private theorem a1gArm_roRootQueryH_pb (F : AuthKindFuels) :
    authPhaseB 49500 15 15 (a1gArm_roRootQueryH F) = true := by
  have hE1 : ∀ {Γ L} {e1 : Expr pqAtomicOps Γ _}, exprLenB L e1 = true →
      exprLenB (L + 450) (aRootKdfAtomicE e1) = true := fun h =>
    Nat.ble_eq_true_of_le (le_trans (exprLen_liftExpr1_le (L := 400) (by krfl)) (by have := of_exprLenB h; omega))
  have hE2 : ∀ {Γ L1 L2} {e1 e2 : Expr pqAtomicOps Γ _}, exprLenB L1 e1 = true →
      exprLenB L2 e2 = true → exprLenB (L1 + L2 + 700) (simPrependRootE e1 e2) = true := fun h1 h2 =>
    Nat.ble_eq_true_of_le (le_trans (exprLen_liftExpr2_le (L := 650) (by krfl))
      (by have := of_exprLenB h1; have := of_exprLenB h2; omega))
  unfold a1gArm_roRootQueryH fgCoreArm_roRootQueryH
  refine authPhaseB_mono (L := 48000 + 860) (S := 15) (Q := 15) (by decide) (by decide) (by decide)
    (authPhaseB_a1gWrapCoreArm F rfl ?_)
  refine authPhaseB_mono
    (L := 500 + ((400 + (300 + 5000 + 6) + 200 + 20) + (3000 + ((400 + (400 + 7000 + 6) + 50 + 20) +
      (20 + (30 + (600 + ((150 + 50 + 400 + 120 + 8440) + 3000 + 6) + 6) + 800 + 21) + 800 + 21) + 6) + 6) + 6) + 6)
    (S := 0 + ((0 + 0) + (0 + ((0 + 0) + (((2 + (0 + 0)) + 0) + 0)))))
    (Q := 0 + ((3 + 0) + (0 + ((8 + 0) + (((0 + (0 + 0)) + 0) + 0)))))
    (by decide) (by decide) (by decide) ?_
  refine authPhaseB_bind (L1 := 500) (S1 := 0) (Q1 := 0)
    (L2 := (400 + (300 + 5000 + 6) + 200 + 20) + (3000 + ((400 + (400 + 7000 + 6) + 50 + 20) +
      (20 + (30 + (600 + ((150 + 50 + 400 + 120 + 8440) + 3000 + 6) + 6) + 800 + 21) + 800 + 21) + 6) + 6) + 6)
    (S2 := (0 + 0) + (0 + ((0 + 0) + (((2 + (0 + 0)) + 0) + 0))))
    (Q2 := (3 + 0) + (0 + ((8 + 0) + (((0 + (0 + 0)) + 0) + 0)))) (by krfl) ?_
  refine authPhaseB_bind (L1 := 400 + (300 + 5000 + 6) + 200 + 20) (S1 := 0 + 0) (Q1 := 3 + 0)
    (L2 := 3000 + ((400 + (400 + 7000 + 6) + 50 + 20) +
      (20 + (30 + (600 + ((150 + 50 + 400 + 120 + 8440) + 3000 + 6) + 6) + 800 + 21) + 800 + 21) + 6) + 6)
    (S2 := 0 + ((0 + 0) + (((2 + (0 + 0)) + 0) + 0))) (Q2 := 0 + ((8 + 0) + (((0 + (0 + 0)) + 0) + 0)))
    (authPhaseB_ite (Lc := 400) (Lt := 300 + 5000 + 6) (St := 0) (Qt := 3) (Le := 200) (Se := 0) (Qe := 0)
      (by krfl) (authPhaseB_liftGdh1 (L := 5000) (S := 0) (Q := 3) (Le := 300) (by krfl) (by krfl)) (by krfl)) ?_
  refine authPhaseB_bind (L1 := 3000) (S1 := 0) (Q1 := 0)
    (L2 := (400 + (400 + 7000 + 6) + 50 + 20) +
      (20 + (30 + (600 + ((150 + 50 + 400 + 120 + 8440) + 3000 + 6) + 6) + 800 + 21) + 800 + 21) + 6)
    (S2 := (0 + 0) + (((2 + (0 + 0)) + 0) + 0)) (Q2 := (8 + 0) + (((0 + (0 + 0)) + 0) + 0))
    (authPhaseB_avlSearchPair32C F.K_cap rfl rfl) ?_
  refine authPhaseB_bind (L1 := 400 + (400 + 7000 + 6) + 50 + 20) (S1 := 0 + 0) (Q1 := 8 + 0)
    (L2 := 20 + (30 + (600 + ((150 + 50 + 400 + 120 + 8440) + 3000 + 6) + 6) + 800 + 21) + 800 + 21)
    (S2 := ((2 + (0 + 0)) + 0) + 0) (Q2 := ((0 + (0 + 0)) + 0) + 0)
    (authPhaseB_ite (Lc := 400) (Lt := 400 + 7000 + 6) (St := 0) (Qt := 8) (Le := 50) (Se := 0) (Qe := 0)
      (by krfl) (authPhaseB_liftGdh1 (L := 7000) (S := 0) (Q := 8) (Le := 400) (by krfl) (by krfl)) (by krfl)) ?_
  refine authPhaseB_caseOpt (L0 := 20) (L1 := 30 + (600 + ((150 + 50 + 400 + 120 + 8440) + 3000 + 6) + 6) + 800 + 21)
    (S1 := (2 + (0 + 0)) + 0) (Q1 := (0 + (0 + 0)) + 0) (L2 := 800) (S2 := 0) (Q2 := 0) rfl
    (authPhaseB_caseOpt (L0 := 30) (L1 := 600 + ((150 + 50 + 400 + 120 + 8440) + 3000 + 6) + 6) (S1 := 2 + (0 + 0)) (Q1 := 0 + (0 + 0))
      (L2 := 800) (S2 := 0) (Q2 := 0) rfl
      (authPhaseB_bind (L1 := 600) (S1 := 2) (Q1 := 0) (L2 := (150 + 50 + 400 + 120 + 8440) + 3000 + 6) (S2 := 0 + 0) (Q2 := 0 + 0)
        (authPhaseB_liftGdh0 (L := 600) (S := 2) (Q := 0) (by krfl))
        (authPhaseB_bind (L1 := 150 + 50 + 400 + 120 + 8440) (S1 := 0) (Q1 := 0) (L2 := 3000) (S2 := 0) (Q2 := 0)
          (authPhaseB_avlInsertAtPathC F.K_cap (Lt := 150) (Lp := 50) (Lk := 400) (Lv := 120) (by krfl) (by krfl) (by krfl) (by krfl))
          (authPhaseB_ret (exprLenB_mono (by decide)
            (exprLenB_pair (hE1 (L := 20) rfl)
              (exprLenB_pair (L2 := 800) (exprLenB_pair (L2 := 60) (hE2 (L1 := 30) (L2 := 700) rfl (by krfl)) (by krfl)) (by krfl)))))))
      (authPhaseB_ret (exprLenB_mono (by decide)
        (exprLenB_pair (L2 := 150) (hE1 (L := 30) rfl) (by krfl)))))
    (authPhaseB_ret (exprLenB_mono (by decide)
      (exprLenB_pair (L2 := 150) (hE1 (L := 100) rfl) (by krfl))))

private theorem a1gArm_revealDh_pb (F : AuthKindFuels) :
    authPhaseB 49500 15 15 (a1gArm_revealDh F) = true := by
  unfold a1gArm_revealDh fgCoreArm_revealDh
  exact authPhaseB_mono (L := 1000 + 860) (S := 0) (Q := 0) (by decide) (by decide) (by decide)
    (authPhaseB_a1gWrapCoreArm F rfl (by krfl))

private theorem a1gArm_registerKey_pb (F : AuthKindFuels) :
    authPhaseB 49500 15 15 (a1gArm_registerKey F) = true := by
  unfold a1gArm_registerKey fgCoreArm_registerKey
  exact a1gArm_simple_pb F rfl (by krfl)
    (authPhaseB_mono (L := 400 + 46000 + 6) (by decide) le_rfl le_rfl (authPhaseB_liftGdh1 (L := 46000) (S := 15) (Q := 15) (Le := 400) (by krfl) (by krfl)))
    (by krfl)

private theorem a1gArm_roQuery_ops (F : AuthKindFuels) :
    compOpsB pqAuthMFOpB (a1gArm_roQuery F) = true := by
  have hE1 : ∀ {Γ} {e1 : Expr pqAtomicOps Γ _}, exprOpsB pqAuthMFOpB e1 = true →
      exprOpsB pqAuthMFOpB (aDrKeyAtomicE e1) = true := fun h => exprOpsB_liftExpr1 h (by krfl)
  have hE2 : ∀ {Γ} {e1 e2 : Expr pqAtomicOps Γ _}, exprOpsB pqAuthMFOpB e1 = true →
      exprOpsB pqAuthMFOpB e2 = true → exprOpsB pqAuthMFOpB (simPrependLogE e1 e2) = true :=
    fun h1 h2 => exprOpsB_liftExpr2 h1 h2 (by krfl)
  have hE3 : ∀ {Γ} {e1 e2 : Expr pqAtomicOps Γ _}, exprOpsB pqAuthMFOpB e1 = true →
      exprOpsB pqAuthMFOpB e2 = true → exprOpsB pqAuthMFOpB (simPrependRawAndLogE e1 e2) = true :=
    fun h1 h2 => exprOpsB_liftExpr2 h1 h2 (by krfl)
  have hE4 : ∀ {Γ} {e1 e2 : Expr pqAtomicOps Γ _}, exprOpsB pqAuthMFOpB e1 = true →
      exprOpsB pqAuthMFOpB e2 = true → exprOpsB pqAuthMFOpB (simPrependFgAndLogE e1 e2) = true :=
    fun h1 h2 => exprOpsB_liftExpr2 h1 h2 (by krfl)
  unfold a1gArm_roQuery fgCoreArm_roQuery
  refine compOpsB_a1gWrapCoreArm F rfl (compOpsB_bind rfl (compOpsB_bind
    (compOpsB_liftGdh1 rfl (by krfl)) (compOpsB_caseOpt rfl ?_ ?_)))
  · exact compOpsB_bind (compOpsB_avlSearchB192C F.K_cap rfl rfl)
      (compOpsB_caseOpt rfl
        (compOpsB_bind (compOpsB_liftGdh0 (by krfl))
          (compOpsB_bind (compOpsB_avlInsertAtPathC F.K_cap rfl rfl rfl rfl)
            (by simp only [compOpsB, exprOpsB, Bool.and_eq_true]; exact ⟨hE1 rfl, ⟨hE3 rfl rfl, rfl⟩, rfl⟩)))
        (by simp only [compOpsB, exprOpsB, Bool.and_eq_true]; exact ⟨hE1 rfl, ⟨hE2 rfl rfl, rfl⟩, rfl⟩))
  · exact compOpsB_bind (compOpsB_avlSearchB192C F.K_cap rfl rfl)
      (compOpsB_bind (compOpsB_liftGdh1 rfl (by krfl))
        (compOpsB_caseOpt rfl
          (compOpsB_caseOpt rfl
            (compOpsB_bind (compOpsB_liftGdh0 (by krfl))
              (compOpsB_bind (compOpsB_avlInsertAtPathC F.K_cap rfl rfl rfl rfl)
                (by simp only [compOpsB, exprOpsB]; rw [hE1 rfl, hE4 rfl rfl]; krfl)))
            (by simp only [compOpsB, exprOpsB, Bool.and_eq_true]; exact ⟨hE1 rfl, ⟨hE2 rfl rfl, rfl⟩, rfl⟩))
          (by simp only [compOpsB, exprOpsB, Bool.and_eq_true]; exact ⟨hE1 rfl, ⟨hE2 rfl rfl, rfl⟩, rfl⟩)))

private theorem a1gArm_roRootQueryH_ops (F : AuthKindFuels) :
    compOpsB pqAuthMFOpB (a1gArm_roRootQueryH F) = true := by
  have hE1 : ∀ {Γ} {e1 : Expr pqAtomicOps Γ _}, exprOpsB pqAuthMFOpB e1 = true →
      exprOpsB pqAuthMFOpB (aRootKdfAtomicE e1) = true := fun h => exprOpsB_liftExpr1 h (by krfl)
  have hE2 : ∀ {Γ} {e1 e2 : Expr pqAtomicOps Γ _}, exprOpsB pqAuthMFOpB e1 = true →
      exprOpsB pqAuthMFOpB e2 = true → exprOpsB pqAuthMFOpB (simPrependRootE e1 e2) = true :=
    fun h1 h2 => exprOpsB_liftExpr2 h1 h2 (by krfl)
  unfold a1gArm_roRootQueryH fgCoreArm_roRootQueryH
  refine compOpsB_a1gWrapCoreArm F rfl (compOpsB_bind rfl (compOpsB_bind
    (compOpsB_iteD rfl (compOpsB_liftGdh1 rfl (by krfl)) rfl)
    (compOpsB_bind (compOpsB_avlSearchPair32C F.K_cap rfl rfl)
      (compOpsB_bind (compOpsB_iteD rfl (compOpsB_liftGdh1 rfl (by krfl)) rfl)
        (compOpsB_caseOpt rfl
          (compOpsB_caseOpt rfl
            (compOpsB_bind (compOpsB_liftGdh0 (by krfl))
              (compOpsB_bind (compOpsB_avlInsertAtPathC F.K_cap rfl rfl rfl rfl)
                (by simp only [compOpsB, exprOpsB]; rw [hE1 rfl, hE2 rfl (by krfl)]; krfl)))
            (by simp only [compOpsB, exprOpsB]; rw [hE1 rfl]; krfl))
          (by simp only [compOpsB, exprOpsB]; rw [hE1 rfl]; krfl))))))

private theorem legOk_a1g2RecvInitDsl (S : Setup) (K : Nat) :
    LegOk 1500 24000 30 30 (a1g2RecvInitDsl S K) := by
  unfold a1g2RecvInitDsl fgInitRecv2Dsl sampleRoleRecv2C sampleSpkPair2C bindV
  repeat' split
  all_goals lok_k

private theorem legOk_fgExtractM5RecvK (S : Setup) (F : AuthKindFuels) :
    LegOk 14500 295000 60 180 (fgExtractM5RecvK S F) := by
  unfold fgExtractM5RecvK
  apply legOk_finish
  · exact LegOk.letV (⟨by krfl, by krfl, by krfl⟩ : ExprOk 10 100 _) <| LegOk.letV (⟨by krfl, by krfl, by krfl⟩ : ExprOk 10 100 _) <|
      LegOk.letV (⟨by krfl, by krfl, by krfl⟩ : ExprOk 10 100 _) <|
      LegOk.bind (LegOk.query _ (⟨rfl, rfl, rfl⟩ : ExprOk 20 200 _)) <|
      LegOk.caseOpt (⟨by krfl, by krfl, by krfl⟩ : ExprOk 120 2000 _)
        (LegOk.bind (⟨by krfl, by krfl, by krfl⟩ : LegOk 3500 70000 10 40 _) <|
         LegOk.caseOpt (ExprOk.var _)
           (LegOk.bind (legOk_mapM F.M_dh (⟨by krfl, by krfl, by krfl⟩ : ExprOk 30 300 _)
               (LegOk.bind (LegOk.query _ (⟨rfl, rfl, rfl⟩ : ExprOk 30 300 _)) (⟨by krfl, by krfl, by krfl⟩ : LegOk 30 300 0 0 _))) <|
            LegOk.bind (⟨by krfl, by krfl, by krfl⟩ : LegOk 3500 70000 10 40 _) <|
            LegOk.caseOpt (ExprOk.var _)
              (LegOk.bind (⟨by krfl, by krfl, by krfl⟩ : LegOk 3500 70000 10 40 _) (⟨by krfl, by krfl, by krfl⟩ : LegOk 80 1000 0 0 _))
              (⟨by krfl, by krfl, by krfl⟩ : LegOk 20 200 0 0 _))
           (⟨by krfl, by krfl, by krfl⟩ : LegOk 20 200 0 0 _))
        (LegOk.query _ (⟨rfl, rfl, rfl⟩ : ExprOk 40 500 _))
  all_goals decide

private theorem legOk_fgM5RecvSendShadowCH (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)}
    (sim : Var Γ₁ _) (saux : Var Γ₂ _) (extra : Var Γ₃ _)
    (x : Var Γ₄ _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sendQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    LegOk 38000 560000 55 200 (fgM5RecvSendShadowCH (Δ := Δ) S F opk sim saux extra x) := by
  have hNone : ∀ {Δ' : List (Ty pqSig)} [Ext Γ₁ Δ'] [Ext Γ₂ Δ'] [Ext Γ₃ Δ'],
      LegOk 50 600 0 0 (Comp.ret (I := pqGapDhIface) (Γ := Δ')
        (.pair aNone (.pair (v sim) (.pair (v saux) (v extra))))) := fun {_ _ _ _} => by lok_k
  unfold fgM5RecvSendShadowCH
  apply legOk_finish
  · exact LegOk.ite (⟨by cases opk <;> krfl, by cases opk <;> krfl, by cases opk <;> krfl⟩ : ExprOk 200 3000 _) hNone <|
      LegOk.ite (⟨by cases opk <;> krfl, by cases opk <;> krfl, by cases opk <;> krfl⟩ : ExprOk 300 5000 _) hNone <|
      LegOk.letV (⟨by krfl, by krfl, by krfl⟩ : ExprOk 20 200 _) <| LegOk.letV (⟨by krfl, by krfl, by krfl⟩ : ExprOk 20 200 _) <|
      LegOk.letV (⟨by krfl, by krfl, by krfl⟩ : ExprOk 20 200 _) <| LegOk.letV (⟨by krfl, by krfl, by krfl⟩ : ExprOk 20 200 _) <|
      LegOk.letV (⟨by krfl, by krfl, by krfl⟩ : ExprOk 250 4000 _) <| LegOk.letV (⟨by krfl, by krfl, by krfl⟩ : ExprOk 20 200 _) <|
      LegOk.letV (⟨by krfl, by krfl, by krfl⟩ : ExprOk 20 200 _) <| LegOk.letV (⟨by cases opk <;> krfl, by cases opk <;> krfl, by cases opk <;> krfl⟩ : ExprOk 30 300 _) <|
      LegOk.ite (⟨by krfl, by krfl, by krfl⟩ : ExprOk 50 600 _) hNone <|
      LegOk.ite (⟨by krfl, by krfl, by krfl⟩ : ExprOk 150 2500 _) hNone <|
      LegOk.caseOpt (⟨by krfl, by krfl, by krfl⟩ : ExprOk 120 2000 _) hNone <|
      LegOk.bind (legOk_liftChal (⟨by krfl, by krfl, by krfl⟩ : LegOk 500 10000 0 8 _)) <|
      LegOk.letV (⟨by krfl, by krfl, by krfl⟩ : ExprOk 50 600 _) <|
      LegOk.ite (⟨by krfl, by krfl, by krfl⟩ : ExprOk 50 600 _) hNone <|
      LegOk.bind (legOk_liftChal (⟨by krfl, by krfl, by krfl⟩ : LegOk 1200 22000 0 18 _)) <|
      LegOk.ite (⟨by krfl, by krfl, by krfl⟩ : ExprOk 20 200 _) hNone <|
      LegOk.bind (⟨by krfl, by krfl, by krfl⟩ : LegOk 20 500 1 0 _) <| LegOk.bind (⟨by krfl, by krfl, by krfl⟩ : LegOk 20 500 1 0 _) <|
      LegOk.bind (⟨by krfl, by krfl, by krfl⟩ : LegOk 20 500 1 0 _) <| LegOk.bind (⟨by krfl, by krfl, by krfl⟩ : LegOk 20 500 1 0 _) <|
      LegOk.bind (legOk_liftChal (⟨by krfl, by krfl, by krfl⟩ : LegOk 600 12000 0 10 _)) <|
      LegOk.bind (LegOk.query _ (⟨rfl, rfl, rfl⟩ : ExprOk 120 2000 _)) <|
      LegOk.bind (LegOk.query _ (⟨rfl, rfl, rfl⟩ : ExprOk 120 2000 _)) <|
      LegOk.ite (⟨by krfl, by krfl, by krfl⟩ : ExprOk 30 300 _) hNone <|
      LegOk.bind (LegOk.query _ (⟨rfl, rfl, rfl⟩ : ExprOk 40 500 _)) <|
      LegOk.caseOpt (ExprOk.var _) hNone <|
      LegOk.bind (LegOk.query _ (ExprOk.var _)) <|
      LegOk.bind (LegOk.query _ (ExprOk.var _)) <|
      LegOk.bind (⟨by krfl, by krfl, by krfl⟩ : LegOk 2500 45000 0 25 _) <|
      LegOk.bind (⟨by krfl, by krfl, by krfl⟩ : LegOk 1500 28000 0 15 _) <|
      LegOk.letV (⟨by krfl, by krfl, by krfl⟩ : ExprOk 60 800 _) <| LegOk.letV (⟨by krfl, by krfl, by krfl⟩ : ExprOk 50 600 _) <|
      LegOk.ite (ExprOk.var _)
        (LegOk.bind (⟨by krfl, by krfl, by krfl⟩ : LegOk 20 600 3 0 _) <| LegOk.bind (⟨by krfl, by krfl, by krfl⟩ : LegOk 20 500 1 0 _) <|
         LegOk.bind (⟨by krfl, by krfl, by krfl⟩ : LegOk 20 500 1 0 _) <| LegOk.bind (⟨by krfl, by krfl, by krfl⟩ : LegOk 20 500 1 0 _) <|
         LegOk.bind (⟨by krfl, by krfl, by krfl⟩ : LegOk 20 500 1 0 _) <|
         LegOk.bind (LegOk.query _ (⟨rfl, rfl, rfl⟩ : ExprOk 40 500 _)) <|
         LegOk.caseOpt (ExprOk.var _) hNone <|
         LegOk.bind (⟨by krfl, by krfl, by krfl⟩ : LegOk 150 2500 8 0 _) <|
         LegOk.letV (⟨by krfl, by krfl, by krfl⟩ : ExprOk 400 7000 _) <|
         LegOk.bind (LegOk.query _ (⟨rfl, rfl, rfl⟩ : ExprOk 40 500 _)) <|
         LegOk.letV (⟨by krfl, by krfl, by krfl⟩ : ExprOk 150 2500 _) <|
         LegOk.letV (⟨by krfl, by krfl, by krfl⟩ : ExprOk 150 2500 _) <|
         LegOk.letV (⟨by krfl, by krfl, by krfl⟩ : ExprOk 200 3500 _) <|
         (⟨by krfl, by krfl, by krfl⟩ : LegOk 350 6000 0 0 _))
        (LegOk.letV (⟨by krfl, by krfl, by krfl⟩ : ExprOk 40 500 _) <|
         LegOk.bind (legOk_liftChal (⟨by krfl, by krfl, by krfl⟩ : LegOk 800 15000 0 12 _)) <|
         LegOk.bind (⟨by krfl, by krfl, by krfl⟩ : LegOk 800 15000 0 12 _) <|
         LegOk.bind (⟨by krfl, by krfl, by krfl⟩ : LegOk 800 15000 0 12 _) <|
         LegOk.bind (⟨by krfl, by krfl, by krfl⟩ : LegOk 800 15000 0 12 _) <|
         LegOk.bind (⟨by krfl, by krfl, by krfl⟩ : LegOk 1000 18000 0 15 _) <|
         LegOk.letV (⟨by krfl, by krfl, by krfl⟩ : ExprOk 40 500 _) <|
         LegOk.bind (⟨by krfl, by krfl, by krfl⟩ : LegOk 3500 65000 6 20 _) <|
         LegOk.bind (LegOk.query _ (⟨rfl, rfl, rfl⟩ : ExprOk 40 500 _)) <|
         LegOk.bind (⟨by krfl, by krfl, by krfl⟩ : LegOk 400 8000 0 6 _) <|
         LegOk.bind (⟨by krfl, by krfl, by krfl⟩ : LegOk 3500 65000 6 20 _) <|
         LegOk.bind (LegOk.query _ (⟨rfl, rfl, rfl⟩ : ExprOk 30 300 _)) <|
         LegOk.bind (LegOk.query _ (⟨rfl, rfl, rfl⟩ : ExprOk 30 300 _)) <|
         LegOk.bind (LegOk.query _ (⟨rfl, rfl, rfl⟩ : ExprOk 40 500 _)) <|
         LegOk.caseOpt (ExprOk.var _) (⟨by krfl, by krfl, by krfl⟩ : LegOk 200 3000 0 0 _) <|
         LegOk.bind (LegOk.query _ (⟨rfl, rfl, rfl⟩ : ExprOk 40 500 _)) <|
         LegOk.letV (⟨by krfl, by krfl, by krfl⟩ : ExprOk 400 7000 _) <|
         LegOk.bind (LegOk.query _ (⟨rfl, rfl, rfl⟩ : ExprOk 40 500 _)) <|
         LegOk.letV (⟨by krfl, by krfl, by krfl⟩ : ExprOk 150 2500 _) <|
         LegOk.letV (⟨by krfl, by krfl, by krfl⟩ : ExprOk 150 2500 _) <|
         (⟨by krfl, by krfl, by krfl⟩ : LegOk 350 6000 0 0 _))
  all_goals decide

private theorem legOk_fgM5RecvSendShadowLegCH (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    LegOk 40000 580000 60 200 (fgM5RecvSendShadowLegCH S F opk) := by
  unfold fgM5RecvSendShadowLegCH
  apply legOk_finish
  · exact LegOk.letV (⟨by krfl, by krfl, by krfl⟩ : ExprOk 10 100 _) <| LegOk.letV (⟨by krfl, by krfl, by krfl⟩ : ExprOk 10 100 _) <|
      LegOk.letV (⟨by krfl, by krfl, by krfl⟩ : ExprOk 10 100 _) <| LegOk.letV (⟨by krfl, by krfl, by krfl⟩ : ExprOk 10 100 _) <|
      legOk_fgM5RecvSendShadowCH S F opk _ _ _ _
  all_goals decide

private theorem legOk_fgM5RecvShadowCH (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)}
    (sim : Var Γ₁ _) (saux : Var Γ₂ _) (extra : Var Γ₃ _)
    (x : Var Γ₄ _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.recvQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    LegOk 38000 460000 45 180 (fgM5RecvShadowCH (Δ := Δ) S F opk sim saux extra x) := by
  have hNone : ∀ {Δ' : List (Ty pqSig)} [Ext Γ₁ Δ'] [Ext Γ₂ Δ'],
      LegOk 50 600 0 0 (Comp.ret (I := pqGapDhIface) (Γ := Δ')
        (.pair aNone (.pair (v sim) (v saux)))) := fun {_ _ _} => by lok_k
  unfold fgM5RecvShadowCH
  apply legOk_finish
  · exact LegOk.letV (⟨by krfl, by krfl, by krfl⟩ : ExprOk 20 200 _) <| LegOk.letV (⟨by krfl, by krfl, by krfl⟩ : ExprOk 20 200 _) <|
      LegOk.letV (⟨by krfl, by krfl, by krfl⟩ : ExprOk 20 200 _) <| LegOk.letV (⟨by krfl, by krfl, by krfl⟩ : ExprOk 20 200 _) <|
      LegOk.letV (⟨by krfl, by krfl, by krfl⟩ : ExprOk 40 500 _) <|
      LegOk.ite (⟨by cases opk <;> krfl, by cases opk <;> krfl, by cases opk <;> krfl⟩ : ExprOk 250 4000 _) hNone <|
      LegOk.letV (⟨by krfl, by krfl, by krfl⟩ : ExprOk 30 300 _) <| LegOk.letV (⟨by krfl, by krfl, by krfl⟩ : ExprOk 30 300 _) <|
      LegOk.letV (⟨by krfl, by krfl, by krfl⟩ : ExprOk 30 300 _) <|
      LegOk.ite (⟨by cases opk <;> krfl, by cases opk <;> krfl, by cases opk <;> krfl⟩ : ExprOk 150 2500 _) hNone <|
      LegOk.bind (legOk_liftChal (⟨by krfl, by krfl, by krfl⟩ : LegOk 1000 20000 0 15 _)) <|
      LegOk.ite (⟨by krfl, by krfl, by krfl⟩ : ExprOk 20 200 _) hNone <|
      LegOk.caseOpt (⟨by krfl, by krfl, by krfl⟩ : ExprOk 120 2000 _) hNone <|
      LegOk.caseOpt (⟨by krfl, by krfl, by krfl⟩ : ExprOk 140 2200 _) hNone <|
      LegOk.bind (⟨by cases opk <;> krfl, by cases opk <;> krfl, by cases opk <;> krfl⟩ : LegOk 200 3000 0 0 _) <|
      LegOk.caseOpt (ExprOk.var _) hNone <|
      LegOk.letV (⟨by krfl, by krfl, by krfl⟩ : ExprOk 300 5000 _) <|
      LegOk.bind (LegOk.query _ (ExprOk.var _)) <|
      LegOk.bind (LegOk.query _ (ExprOk.var _)) <|
      LegOk.ite (⟨by krfl, by krfl, by krfl⟩ : ExprOk 40 500 _) hNone <|
      LegOk.bind (LegOk.query _ (⟨rfl, rfl, rfl⟩ : ExprOk 40 500 _)) <|
      LegOk.caseOpt (ExprOk.var _) hNone <|
      LegOk.bind (⟨by krfl, by krfl, by krfl⟩ : LegOk 1000 18000 0 15 _) <|
      LegOk.letV (⟨by krfl, by krfl, by krfl⟩ : ExprOk 10 100 _) <| LegOk.letV (⟨by krfl, by krfl, by krfl⟩ : ExprOk 10 100 _) <|
      LegOk.letV (⟨by krfl, by krfl, by krfl⟩ : ExprOk 20 200 _) <| LegOk.letV (⟨by krfl, by krfl, by krfl⟩ : ExprOk 20 200 _) <|
      LegOk.letV (⟨by krfl, by krfl, by krfl⟩ : ExprOk 30 300 _) <| LegOk.letV (⟨by krfl, by krfl, by krfl⟩ : ExprOk 20 200 _) <|
      LegOk.bind (LegOk.query _ (ExprOk.var _)) <|
      LegOk.bind (LegOk.query _ (ExprOk.var _)) <|
      LegOk.bind (LegOk.query _ (ExprOk.var _)) <|
      LegOk.bind (LegOk.caseOpt (ExprOk.var _) (⟨by krfl, by krfl, by krfl⟩ : LegOk 20 200 0 0 _)
        (LegOk.bind (LegOk.query _ (ExprOk.var _)) (⟨by krfl, by krfl, by krfl⟩ : LegOk 20 200 0 0 _))) <|
      LegOk.bind (LegOk.query _ (ExprOk.var _)) <|
      LegOk.letV (⟨by krfl, by krfl, by krfl⟩ : ExprOk 30 300 _) <| LegOk.letV (⟨by krfl, by krfl, by krfl⟩ : ExprOk 30 300 _) <|
      LegOk.bind (LegOk.findM _ (⟨by krfl, by krfl, by krfl⟩ : ExprOk 20 200 _) (⟨by krfl, by krfl, by krfl⟩ : LegOk 1500 28000 0 15 _)) <|
      LegOk.letV (⟨by krfl, by krfl, by krfl⟩ : ExprOk 400 7000 _) <|
      LegOk.caseOpt (ExprOk.var _)
        (LegOk.bind (⟨by krfl, by krfl, by krfl⟩ : LegOk 800 15000 0 12 _) <|
         LegOk.bind (⟨by krfl, by krfl, by krfl⟩ : LegOk 800 15000 0 12 _) <|
         LegOk.bind (⟨by krfl, by krfl, by krfl⟩ : LegOk 800 15000 0 12 _) <|
         LegOk.letV (⟨by krfl, by krfl, by krfl⟩ : ExprOk 40 500 _) <|
         LegOk.bind (⟨by krfl, by krfl, by krfl⟩ : LegOk 3500 65000 6 20 _) <|
         LegOk.bind (⟨by krfl, by krfl, by krfl⟩ : LegOk 800 15000 0 12 _) <|
         LegOk.bind (⟨by krfl, by krfl, by krfl⟩ : LegOk 3500 65000 6 20 _) <|
         LegOk.letV (⟨by krfl, by krfl, by krfl⟩ : ExprOk 150 2500 _) <|
         LegOk.letV (⟨by krfl, by krfl, by krfl⟩ : ExprOk 80 1000 _) <|
         LegOk.bind (legOk_liftChal (⟨by krfl, by krfl, by krfl⟩ : LegOk 500 10000 0 8 _)) <|
         LegOk.ite (⟨by krfl, by krfl, by krfl⟩ : ExprOk 50 600 _) (⟨by krfl, by krfl, by krfl⟩ : LegOk 50 600 0 0 _) <|
         LegOk.bind (LegOk.query _ (⟨by krfl, by krfl, by krfl⟩ : ExprOk 30 300 _)) <|
         LegOk.bind (LegOk.query _ (⟨by krfl, by krfl, by krfl⟩ : ExprOk 30 300 _)) <|
         LegOk.bind (LegOk.query _ (⟨by krfl, by krfl, by krfl⟩ : ExprOk 120 2000 _)) <|
         LegOk.caseOpt (ExprOk.var _) (⟨by krfl, by krfl, by krfl⟩ : LegOk 50 600 0 0 _) <|
         LegOk.bind (LegOk.query _ (⟨by krfl, by krfl, by krfl⟩ : ExprOk 60 800 _)) <|
         LegOk.bind (LegOk.query _ (⟨by krfl, by krfl, by krfl⟩ : ExprOk 120 2000 _)) <|
         LegOk.caseOpt (ExprOk.var _) (⟨by krfl, by krfl, by krfl⟩ : LegOk 50 600 0 0 _) <|
         LegOk.letV (⟨by cases opk <;> krfl, by cases opk <;> krfl, by cases opk <;> krfl⟩ : ExprOk 300 5000 _) <|
         (⟨by krfl, by krfl, by krfl⟩ : LegOk 250 4000 0 0 _))
        (LegOk.bind (LegOk.query _ (ExprOk.var _)) <|
         LegOk.bind (LegOk.query _ (⟨by krfl, by krfl, by krfl⟩ : ExprOk 60 800 _)) <|
         LegOk.ite (⟨by krfl, by krfl, by krfl⟩ : ExprOk 40 500 _) hNone <|
         LegOk.bind (LegOk.query _ (⟨by krfl, by krfl, by krfl⟩ : ExprOk 120 2000 _)) <|
         LegOk.caseOpt (ExprOk.var _) hNone <|
         LegOk.ite (⟨by krfl, by krfl, by krfl⟩ : ExprOk 150 2500 _)
           (LegOk.bind (legOk_liftChal (⟨by krfl, by krfl, by krfl⟩ : LegOk 500 10000 0 8 _)) <|
            LegOk.letV (⟨by cases opk <;> krfl, by cases opk <;> krfl, by cases opk <;> krfl⟩ : ExprOk 300 5000 _) <|
            (⟨by krfl, by krfl, by krfl⟩ : LegOk 350 6000 0 0 _))
           hNone)
  all_goals decide

private theorem legOk_fgM5RecvShadowBH (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    LegOk 40000 480000 50 200 (fgM5RecvShadowBH S F opk) := by
  unfold fgM5RecvShadowBH
  apply legOk_finish
  · exact LegOk.letV (⟨by krfl, by krfl, by krfl⟩ : ExprOk 10 100 _) <| LegOk.letV (⟨by krfl, by krfl, by krfl⟩ : ExprOk 10 100 _) <|
      LegOk.letV (⟨by krfl, by krfl, by krfl⟩ : ExprOk 10 100 _) <| LegOk.letV (⟨by krfl, by krfl, by krfl⟩ : ExprOk 10 100 _) <|
      LegOk.letV (⟨by krfl, by krfl, by krfl⟩ : ExprOk 20 200 _) <| LegOk.letV (⟨by krfl, by krfl, by krfl⟩ : ExprOk 300 5000 _) <|
      legOk_fgM5RecvShadowCH S F opk _ _ _ _
  all_goals decide

theorem a1g2RecvH_init_pb (S : Setup) (b : QueryBudget) :
    authPhaseB 30000 30 30 (a1g2RecvKindProgH S b).init = true := by
  simp only [a1g2RecvKindProgH, a1g2RecvKindInit]
  exact authPhaseB_mono (L := 24000 + 5000 + 6) (S := 30 + 0) (Q := 30 + 0)
    (by decide) (by decide) (by decide)
    (authPhaseB_bind (L1 := 24000) (S1 := 30) (Q1 := 30) (L2 := 5000) (S2 := 0) (Q2 := 0)
      (authPhaseB_mapComp_tlAuthSigDdh (legOk_a1g2RecvInitDsl S b.q_total).pb) (by krfl))

theorem a1g2RecvH_init_nb (S : Setup) (b : QueryBudget) :
    compNB 2000 (a1g2RecvKindProgH S b).init = true := by
  simp only [a1g2RecvKindProgH, a1g2RecvKindInit]
  exact compNB_mono (K := 1500 + 450 + 1) (by decide)
    (compNB_bind (K1 := 1500) (K2 := 450)
      (compNB_mapComp_tlAuthSigDdh (legOk_a1g2RecvInitDsl S b.q_total).nb) (by krfl))

theorem a1g2RecvH_handle_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (8 * 50000 + 2 * 600000 + 2 * 500000 + 550)
      (8 * 15 + 2 * 60 + 2 * 50) (8 * 15 + 2 * 200 + 2 * 200)
      (a1g2RecvKindProgH S b).handle = true := by
  let F := AuthKindFuels.ofBudget S b
  have hS : ∀ opk, authPhaseB 600000 60 200 (a1gRecvArm_sendH S F opk) = true := fun opk => by
    unfold a1gRecvArm_sendH
    exact authPhaseB_mono (L := 450 + 1500 + ((1500 + 580000 + 6) + 2500 + 6) + 20)
      (S := 0 + (60 + 0)) (Q := 0 + (200 + 0)) (by decide) (by decide) (by decide)
      (authPhaseB_ite (Lc := 450) (Lt := 1500) (St := 0) (Qt := 0)
        (Le := (1500 + 580000 + 6) + 2500 + 6) (Se := 60 + 0) (Qe := 200 + 0)
        (a1gHaltGuard2E_pb F.K_on rfl rfl) (by krfl)
        (authPhaseB_bind (L1 := 1500 + 580000 + 6) (S1 := 60) (Q1 := 200) (L2 := 2500) (S2 := 0) (Q2 := 0)
          (authPhaseB_liftGdh1 (L := 580000) (S := 60) (Q := 200) (Le := 1500)
            (by krfl) (legOk_fgM5RecvSendShadowLegCH S F opk).pb) (by krfl)))
  have hR : ∀ opk, authPhaseB 500000 50 200 (a1gRecvArm_recvH S F opk) = true := fun opk => by
    unfold a1gRecvArm_recvH
    exact authPhaseB_mono (L := 450 + 1500 + ((1500 + 480000 + 6) + 2500 + 6) + 20)
      (S := 0 + (50 + 0)) (Q := 0 + (200 + 0)) (by decide) (by decide) (by decide)
      (authPhaseB_ite (Lc := 450) (Lt := 1500) (St := 0) (Qt := 0)
        (Le := (1500 + 480000 + 6) + 2500 + 6) (Se := 50 + 0) (Qe := 200 + 0)
        (a1gHaltGuard2E_pb F.K_on rfl rfl) (by krfl)
        (authPhaseB_bind (L1 := 1500 + 480000 + 6) (S1 := 50) (Q1 := 200) (L2 := 2500) (S2 := 0) (Q2 := 0)
          (authPhaseB_liftGdh1 (L := 480000) (S := 50) (Q := 200) (Le := 1500)
            (by krfl) (legOk_fgM5RecvShadowBH S F opk).pb) (by krfl)))
  show authPhaseB _ _ _ (a1g2RecvKindHandleH S b) = true
  unfold a1g2RecvKindHandleH
  exact authPhaseB_dispatchAuthQ 50000 15 15 600000 60 200 500000 50 200 rfl
    (authPhaseB_mono (by decide) le_rfl le_rfl (authPhaseB_a1gRecvLiftA1gArm (a1gArm_initPrin_pb F)))
    (authPhaseB_mono (by decide) le_rfl le_rfl (authPhaseB_a1gRecvLiftA1gArm (a1gArm_corrupt_pb F)))
    (authPhaseB_mono (by decide) le_rfl le_rfl (authPhaseB_a1gRecvLiftA1gArm (a1gArm_genSPKH_pb F)))
    (authPhaseB_mono (by decide) le_rfl le_rfl (authPhaseB_a1gRecvLiftA1gArm (a1gArm_genOPK_pb F)))
    (hS true) (hS false) (hR true) (hR false)
    (authPhaseB_mono (by decide) le_rfl le_rfl (authPhaseB_a1gRecvLiftA1gArm (a1gArm_roQuery_pb F)))
    (authPhaseB_mono (by decide) le_rfl le_rfl (authPhaseB_a1gRecvLiftA1gArm (a1gArm_roRootQueryH_pb F)))
    (authPhaseB_mono (by decide) le_rfl le_rfl (authPhaseB_a1gRecvLiftA1gArm (a1gArm_revealDh_pb F)))
    (authPhaseB_mono (by decide) le_rfl le_rfl (authPhaseB_a1gRecvLiftA1gArm (a1gArm_registerKey_pb F)))

theorem a1g2RecvH_handle_nb (S : Setup) (b : QueryBudget) :
    compNB (8 * 6000 + 4 * 45000 + 35) (a1g2RecvKindProgH S b).handle = true := by
  let F := AuthKindFuels.ofBudget S b
  have hS : ∀ opk, compNB 44960 (a1gRecvArm_sendH S F opk) = true := fun opk => by
    unfold a1gRecvArm_sendH
    refine compNB_mono (K := 100 + 80 + ((40000 + 100 + 5) + 150 + 1) + 1) (by decide) ?_
    apply compNB_ite 100 80 ((40000 + 100 + 5) + 150 + 1)
    · exact a1gHaltGuard2E_nb F.K_on rfl rfl
    · krfl
    exact compNB_bind (K1 := 40000 + 100 + 5) (K2 := 150) (compNB_liftGdh1 (K := 40000) (Ke := 100) (by krfl)
      (legOk_fgM5RecvSendShadowLegCH S F opk).nb) (by krfl)
  have hR : ∀ opk, compNB 44960 (a1gRecvArm_recvH S F opk) = true := fun opk => by
    unfold a1gRecvArm_recvH
    refine compNB_mono (K := 100 + 80 + ((40000 + 100 + 5) + 150 + 1) + 1) (by decide) ?_
    apply compNB_ite 100 80 ((40000 + 100 + 5) + 150 + 1)
    · exact a1gHaltGuard2E_nb F.K_on rfl rfl
    · krfl
    exact compNB_bind (K1 := 40000 + 100 + 5) (K2 := 150) (compNB_liftGdh1 (K := 40000) (Ke := 100) (by krfl)
      (legOk_fgM5RecvShadowBH S F opk).nb) (by krfl)
  show compNB _ (a1g2RecvKindHandleH S b) = true
  unfold a1g2RecvKindHandleH
  exact compNB_mono (K := 8 * 6020 + 4 * 44960 + 35) (by decide)
    (compNB_dispatchAuthQ 6020 44960 rfl
      (compNB_a1gRecvLiftA1gArm (compNB_a1gArm_initPrin F))
      (compNB_a1gRecvLiftA1gArm (compNB_a1gArm_corrupt F))
      (compNB_a1gRecvLiftA1gArm (compNB_a1gArm_genSPKH F))
      (compNB_a1gRecvLiftA1gArm (compNB_a1gArm_genOPK F))
      (hS true) (hS false) (hR true) (hR false)
      (compNB_a1gRecvLiftA1gArm (compNB_a1gArm_roQuery F))
      (compNB_a1gRecvLiftA1gArm (compNB_a1gArm_roRootQueryH F))
      (compNB_a1gRecvLiftA1gArm (compNB_a1gArm_revealDh F))
      (compNB_a1gRecvLiftA1gArm (compNB_a1gArm_registerKey F)))

theorem a1g2RecvH_finish_pb (S : Setup) (b : QueryBudget) :
    authPhaseB 300000 60 180 (a1g2RecvKindProgH S b).finish = true := by
  simp only [a1g2RecvKindProgH, a1g2RecvKindFinish]
  exact authPhaseB_mono (L := 200 + 295000 + 6) (S := 60) (Q := 180)
    (by decide) (by decide) (by decide)
    (authPhaseB_liftGdh1 (L := 295000) (S := 60) (Q := 180) (Le := 200) rfl
      (legOk_fgExtractM5RecvK S (AuthKindFuels.ofBudget S b)).pb)

theorem a1g2RecvH_finish_nb (S : Setup) (b : QueryBudget) :
    compNB 15000 (a1g2RecvKindProgH S b).finish = true := by
  simp only [a1g2RecvKindProgH, a1g2RecvKindFinish]
  exact compNB_mono (K := 14500 + 20 + 5) (by decide)
    (compNB_liftGdh1 (K := 14500) (Ke := 20) rfl
      (legOk_fgExtractM5RecvK S (AuthKindFuels.ofBudget S b)).nb)

theorem a1g2RecvH_pqAuthMFOpB (S : Setup) (b : QueryBudget) :
    redOpsB pqAuthMFOpB (a1g2RecvKindProgH S b) = true := by
  let F := AuthKindFuels.ofBudget S b
  refine redOpsB_of_sites
    (by simp only [a1g2RecvKindProgH, a1g2RecvKindInit]
        exact compOpsB_bind (compOpsB_mapComp_tlAuthSigDdh_pqAuthMF (legOk_a1g2RecvInitDsl S b.q_total).ops) (by krfl))
    ?_
    (by simp only [a1g2RecvKindProgH, a1g2RecvKindFinish]
        exact compOpsB_liftGdh1 rfl (legOk_fgExtractM5RecvK S F).ops)
  have hS : ∀ opk, compOpsB pqAuthMFOpB (a1gRecvArm_sendH S F opk) = true := fun opk => by
    unfold a1gRecvArm_sendH
    exact compOpsB_iteD (a1gHaltGuard2E_ops F.K_on rfl rfl) (by krfl)
      (compOpsB_bind (compOpsB_liftGdh1 (by krfl) (legOk_fgM5RecvSendShadowLegCH S F opk).ops) (by krfl))
  have hR : ∀ opk, compOpsB pqAuthMFOpB (a1gRecvArm_recvH S F opk) = true := fun opk => by
    unfold a1gRecvArm_recvH
    exact compOpsB_iteD (a1gHaltGuard2E_ops F.K_on rfl rfl) (by krfl)
      (compOpsB_bind (compOpsB_liftGdh1 (by krfl) (legOk_fgM5RecvShadowBH S F opk).ops) (by krfl))
  show compOpsB pqAuthMFOpB (a1g2RecvKindHandleH S b) = true
  unfold a1g2RecvKindHandleH
  exact compOpsB_dispatchAuthQ rfl
    (compOpsB_a1gRecvLiftA1gArm (by
      unfold a1gArm_initPrin fgCoreArm_initPrin
      exact compOpsB_a1gWrapCoreArm F rfl (compOpsB_bind rfl (compOpsB_bind (compOpsB_liftGdh1 rfl (by krfl)) rfl))))
    (compOpsB_a1gRecvLiftA1gArm (by
      unfold a1gArm_corrupt fgCoreArm_corrupt
      exact compOpsB_a1gWrapCoreArm F rfl (compOpsB_bind rfl (compOpsB_bind (compOpsB_liftGdh1 rfl (by krfl)) rfl))))
    (compOpsB_a1gRecvLiftA1gArm (by
      unfold a1gArm_genSPKH fgCoreArm_genSPKH
      exact compOpsB_a1gWrapCoreArm F rfl (compOpsB_bind rfl (compOpsB_bind (compOpsB_liftCs1 rfl (by krfl)) rfl))))
    (compOpsB_a1gRecvLiftA1gArm (by
      unfold a1gArm_genOPK fgCoreArm_genOPK
      exact compOpsB_a1gWrapCoreArm F rfl (compOpsB_bind rfl (compOpsB_bind (compOpsB_liftGdh1 rfl (by krfl)) rfl))))
    (hS true) (hS false) (hR true) (hR false)
    (compOpsB_a1gRecvLiftA1gArm (a1gArm_roQuery_ops F))
    (compOpsB_a1gRecvLiftA1gArm (a1gArm_roRootQueryH_ops F))
    (compOpsB_a1gRecvLiftA1gArm (by unfold a1gArm_revealDh fgCoreArm_revealDh; exact compOpsB_a1gWrapCoreArm F rfl (by krfl)))
    (compOpsB_a1gRecvLiftA1gArm (by
      unfold a1gArm_registerKey fgCoreArm_registerKey
      exact compOpsB_a1gWrapCoreArm F rfl (compOpsB_bind rfl (compOpsB_bind (compOpsB_liftGdh1 rfl (by krfl)) rfl))))

private theorem liftGdh1_size {a out : Ty pqSig} {Γ} (c : Comp pqxdhOps pqGapDhIface [a] out)
    (argE : Expr pqAtomicOps Γ (embedTy a)) :
    (liftGdh1 c argE).size = 2 + argE.size + (mapComp tlAuthSigDdh (liftGdhComp c)).size := by
  have := compRename_size (ξ := fun {_} => wk1 (Γ := Γ)) (mapComp tlAuthSigDdh (liftGdhComp c))
  change (argE.size + 1) + (compRename (fun {_} => wk1) (mapComp tlAuthSigDdh (liftGdhComp c))).size + 1 = _
  omega

private theorem a1gRecvLiftA1gArm_size_le {qTy : Ty pqAtomicSig}
    (arm : Comp pqAtomicOps pqAuthSigAndDdhIface [qTy, a1g2ShadowStTy, authQueryAtomicTy]
      (.prod authRespAtomicTy a1g2ShadowStTy)) : (a1gRecvLiftA1gArm arm).size ≤ arm.size + 15 := by
  simp only [a1gRecvLiftA1gArm, Comp.size, Expr.size, Expr.v0, Expr.v1, compRename_size]; omega

private theorem pqBytesOps_opSize_zero (op : _root_.SignalPqxdh.LegacyCosted.pqBytesOps.Op) :
    _root_.SignalPqxdh.LegacyCosted.pqBytesOps.opSize op = 0 := by cases op <;> rfl

private theorem pqU32Ops_opSize_zero (op : _root_.SignalPqxdh.LegacyCosted.pqU32Ops.Op) :
    _root_.SignalPqxdh.LegacyCosted.pqU32Ops.opSize op = 0 := by cases op <;> rfl

private theorem liftGdhComp_litSize {Γ t} (c : Comp pqxdhOps pqGapDhIface Γ t) :
    compLitSize (liftGdhComp c) = compLitSize c := by
  induction c <;> simp [liftGdhComp, compLitSize, *]
  rename_i g _; cases g <;> rfl

private theorem liftChal_size {C : _root_.SignalPqxdh.LegacyCosted.ChallengerOracle}
    {Γ t} (c : Comp pqxdhOps pqPrimIface Γ t) : (Comp.liftChal (C := C) c).size = c.size := by
  induction c <;> simp [Comp.liftChal, Comp.size, *]; rfl

private theorem liftChal_litSize {C : _root_.SignalPqxdh.LegacyCosted.ChallengerOracle}
    {Γ t} (c : Comp pqxdhOps pqPrimIface Γ t) : compLitSize (Comp.liftChal (C := C) c) = compLitSize c := by
  induction c <;> simp [Comp.liftChal, compLitSize, *]; rfl

private theorem mapComp_liftGdhComp_size_le {Γ t} (c : Comp pqxdhOps pqGapDhIface Γ t) :
    (mapComp tlAuthSigDdh (liftGdhComp c)).size ≤ 10 * c.size + compLitSize c := by
  have h := mapComp_size_le tlAuthSigDdh tlAuthSigDdh_sizeLe (liftGdhComp c)
  rw [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp_size, liftGdhComp_litSize] at h
  exact h

section LegHSize
set_option linter.unusedSimpArgs false

private theorem bits_consts :
    bits 0 = 1 ∧ bits 1 = 1 ∧ bits 32 = 6 ∧ bits 33 = 6 ∧ bits 64 = 7 ∧ bits 96 = 7 ∧
    bits 158 = 8 ∧ bits 192 = 8 ∧ bits 1536 = 11 ∧ bits 1568 = 11 ∧ bits 1569 = 11 ∧ bits 3168 = 12 := by
  decide
private theorem F_X25519_len : F_X25519.length = 32 := by decide

local macro "leg_h_base_simp" : tactic => `(tactic| (
  simp only [Bool.false_eq_true, ↓reduceIte, liftGdhComp, liftBase, patchWithShadowC,
    rootPatchWithShadowC, sampleRootPair64LegC, entryMatchesC, ddhEqOptC, ddhEqC, twoSideC,
    twoSideOptC, mkSecretPosC, mkPairPosC, findHonestC, resolveSigPkC, koskBundleOkPowsC,
    koskSenderOkPowsC, lookupSpkSkC, findHonestHC, isGameSpkHC, isGameOpkHC, koskBundleOkPowsHC,
    resolveSigPkHC, bundleLenOkE, sendBundleOkB5E, clampBundleB5E, koskSenderOkPowsHC,
    checkBundleProvExactGdhCH, checkBundleSpkHonIdealGdhCH, matchIdealAuthHandshakePreC,
    isAdvPowsC, isGameSpkC, isGameOpkC, sampleMsgKeys80GdhC, iasAdG, iasAeadCtG, iasMsgPlainG,
    iasMsgPlainWireG, iasMk, iasIkAPk, iasPeerIkPk, iasPeerSpkPk, iasPeerOpkPk?, iasEkAPk,
    iasPeerPqspkPk, iasKemCt, iasEphAPk, iasSpqrSalt?, iasDrKey, iasRk1, iasCk1_1, sameSaltKeyE,
    saltBytesE, widenB, boolOr, bytesBeq, hdrIkAPk, hdrEkAPk, hdrKemCt, litB, pkP1, pkP2, pkP3,
    pkP4, pkSs, feDk, reRk, rePos, reRk1, reCk, feP1, feP2, feP3, feP4, feSs, fsBase, fsL, fsRootL,
    fsRaw, fsLog, fsResp, fsPows, fsUpd, fsMk, stPrin, stSpks, stOpks, stSess, stUsedS, stUsedO,
    stUsedN, stKyb, stAdv, stSecb, stUpd, stHasWon, stSOE, stSNE, stROE, stRNE, stRo, stRoot, stMk];
  simp only [Bool.false_eq_true, ↓reduceIte, pa2U, pa2Role, pa2V, peMk, peSecIKA0, peIkAPk,
    peSecIKAsign, peIkSignPk, peCorrupted, sbMk, sbSpkSk, sbSpkPk, sbPqspkSk, sbPqspkPk, oeOpkSk,
    oeOpkPk, oeConsumed, oeUpd, buMk, buIkB, buSpkId, buSpkB, buSpkSig, buOpkB, buPqspkId,
    buPqspkB, buPqspkSig, hdMk, hdIkAPk, hdEkAPk, hdSpkId, hdOpkId, hdPqspkId, hdKemCt, pmHdr,
    pmEphAPk, pmPqMsg, pmAeadCt, seMk, aNone, aInitPrin, aBundle, aPk, aSendFresh, aSendUnfresh,
    aRecvHonest, aRecvUnfresh, saFgSess, saFgCtr, saRootSess, saRootCtr, natEq, nat2Eq, nat3Eq,
    sidEq, optU32Eq, isSomeE, sendGuardE, kyberCheckE, firstMsgADE, kyberEq, eLet, eLet2, encEC,
    encKEM, slice32, bytesEmpty, zero32, optFst, optSnd, q4, letV, bindV, caseOptV, caseSumV,
    findMV, mapMV, anyMV, foldMV, eAny, eFind, eMap, eCaseOpt, eCaseSum, v, takeKB, catB,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eCaseOpt,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v, queryPrim, Comp.iteC, Comp.letC,
    Comp.caseOptC, Comp.caseSumC, Comp.findBoundedM, Comp.anyBoundedM, Comp.mapBoundedM,
    Comp.foldBoundedM, Comp.sampleBytes32, Comp.sampleRandom64, Comp.sampleDrKey96,
    Comp.sampleBytes32C, Comp.sampleRandom64C, Comp.sampleDrKey96C, Comp.queryPrim, Comp.queryPrimC,
    Comp.queryChal, _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Comp.queryDdh, Expr.litUnit, Expr.litBool, Expr.litNat, Expr.noneE, Expr.someE,
    Expr.boolNot, Expr.boolAnd, Expr.boolOr, Expr.listNil, Expr.listCons, Expr.findBounded,
    Expr.anyBounded, Expr.mapBounded, Expr.litBytes, Expr.bytesAppend, Expr.bytesCons,
    Expr.bytesWiden, Expr.bytesTakeK, Expr.bytesDrop, Expr.bytesLen, Expr.bytesBeq,
    Expr.bytesVarint, Expr.u32OfNat, Expr.u32Beq]))

local macro "leg_h_size_simp" : tactic => `(tactic| (
  leg_h_base_simp
  simp only [Comp.liftChal, liftChal_size, Comp.size, Expr.size, pqxdhOps, ReductionDsl.Ops.sum,
    Sum.elim_inl, Sum.elim_inr, pqBytesOps_opSize_zero, pqU32Ops_opSize_zero, bits_consts]
  simp (discharger := decide) only [Nat.max_eq_left, Nat.max_eq_right, Nat.reduceAdd]))

local macro "leg_h_litsz_simp" : tactic => `(tactic| (
  leg_h_base_simp
  simp only [Comp.liftChal, liftChal_litSize, compLitSize, exprLitSize, pqOpLitSize,
    List.length_nil, List.length_cons, List.length_replicate, F_X25519_len]))

private theorem fgM5RecvSendShadowLegCH_sz (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (fgM5RecvSendShadowLegCH S F opk).size ≤
      12000 + 18 * bits F.K_on + 2 * bits F.K_ro + 14 * bits (min F.K_on S.N_dh) + 4 * bits F.M_dh := by
  cases opk
  · simp only [fgM5RecvSendShadowLegCH, fgM5RecvSendShadowCH]; leg_h_size_simp; omega
  · simp only [fgM5RecvSendShadowLegCH, fgM5RecvSendShadowCH]; leg_h_size_simp; omega

private theorem fgM5RecvSendShadowLegCH_lit_f (S : Setup) (F : AuthKindFuels) :
    compLitSize (fgM5RecvSendShadowLegCH S F false) ≤ 3500 := by
  simp only [fgM5RecvSendShadowLegCH, fgM5RecvSendShadowCH]; leg_h_litsz_simp; omega

private theorem fgM5RecvSendShadowLegCH_lit_t (S : Setup) (F : AuthKindFuels) :
    compLitSize (fgM5RecvSendShadowLegCH S F true) ≤ 3500 := by
  simp only [fgM5RecvSendShadowLegCH, fgM5RecvSendShadowCH]; leg_h_litsz_simp; omega

private theorem fgM5RecvSendShadowLegCH_size_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (mapComp tlAuthSigDdh (liftGdhComp (fgM5RecvSendShadowLegCH S F opk))).size ≤
      125000 + 180 * bits F.K_on + 20 * bits F.K_ro + 140 * bits (min F.K_on S.N_dh) + 40 * bits F.M_dh := by
  have := mapComp_liftGdhComp_size_le (fgM5RecvSendShadowLegCH S F opk)
  have := fgM5RecvSendShadowLegCH_sz S F opk
  have : compLitSize (fgM5RecvSendShadowLegCH S F opk) ≤ 3500 := by
    cases opk; exact fgM5RecvSendShadowLegCH_lit_f S F; exact fgM5RecvSendShadowLegCH_lit_t S F
  omega

private theorem fgM5RecvShadowBH_sz (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (fgM5RecvShadowBH S F opk).size ≤
      12000 + 18 * bits F.K_on + 2 * bits F.K_ro + 6 * bits (min F.K_on S.N_dh) + 2 * bits (min F.K_on S.N_send_tot) := by
  cases opk
  · simp only [fgM5RecvShadowBH, fgM5RecvShadowCH]; leg_h_size_simp; omega
  · simp only [fgM5RecvShadowBH, fgM5RecvShadowCH]; leg_h_size_simp; omega

private theorem fgM5RecvShadowBH_lit_f (S : Setup) (F : AuthKindFuels) :
    compLitSize (fgM5RecvShadowBH S F false) ≤ 3500 := by
  simp only [fgM5RecvShadowBH, fgM5RecvShadowCH]; leg_h_litsz_simp; omega

private theorem fgM5RecvShadowBH_lit_t (S : Setup) (F : AuthKindFuels) :
    compLitSize (fgM5RecvShadowBH S F true) ≤ 3500 := by
  simp only [fgM5RecvShadowBH, fgM5RecvShadowCH]; leg_h_litsz_simp; omega

private theorem fgM5RecvShadowBH_size_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (mapComp tlAuthSigDdh (liftGdhComp (fgM5RecvShadowBH S F opk))).size ≤
      125000 + 180 * bits F.K_on + 20 * bits F.K_ro + 60 * bits (min F.K_on S.N_dh) +
        20 * bits (min F.K_on S.N_send_tot) := by
  have := mapComp_liftGdhComp_size_le (fgM5RecvShadowBH S F opk)
  have := fgM5RecvShadowBH_sz S F opk
  have : compLitSize (fgM5RecvShadowBH S F opk) ≤ 3500 := by
    cases opk; exact fgM5RecvShadowBH_lit_f S F; exact fgM5RecvShadowBH_lit_t S F
  omega

end LegHSize

local macro "close_arm_sz" d:ident f:ident q:ident : tactic => `(tactic| (
  unfold $d; dsimp only [Comp.size]; rw [liftGdh1_size]
  have hHaltS := a1gHaltGuard2E_size_le ($f).K_on
    (.fst (.fst (.fst (.fst (.v1 : Expr pqAtomicOps [$q, a1g2RecvShadowStTy, authQueryAtomicTy] _)))))
    (.snd (.fst (.fst (.fst .v1))))
  simp only [aNoneAtomicE, auxSessSliceE, auxPutSessSliceE, auxFgSessE, auxFgCtrE, auxFgRoAvlE,
    auxFgRootSessE, auxFgRootCtrE, auxFgRootRoAvlE, auxRawAvlE, fgAuxMkE, Expr.size, Expr.v0,
    Expr.v1, Expr.v2] at hHaltS ⊢
  omega))

private theorem a1gRecvArm_sendH_size_le (S : Setup) (b : QueryBudget) (opk : Bool) :
    let F := AuthKindFuels.ofBudget S b
    (a1gRecvArm_sendH S F opk).size ≤
      126000 + 200 * bits F.K_on + 20 * bits F.K_ro + 180 * bits F.M_dh := by
  intro F; have hS := fgM5RecvSendShadowLegCH_size_le S F opk
  rw [show min F.K_on S.N_dh = F.M_dh from AuthKindFuels.min_K_on_N_dh S b] at hS
  close_arm_sz a1gRecvArm_sendH F authSendQAtomicTy

private theorem a1gRecvArm_recvH_size_le (S : Setup) (b : QueryBudget) (opk : Bool) :
    let F := AuthKindFuels.ofBudget S b
    (a1gRecvArm_recvH S F opk).size ≤
      126000 + 200 * bits F.K_on + 20 * bits F.K_ro + 60 * bits F.M_dh + 20 * bits F.M_sess := by
  intro F; have hS := fgM5RecvShadowBH_size_le S F opk
  have : bits (min F.K_on S.N_send_tot) ≤ bits F.M_sess := bits_mono (by
    change min F.K_on S.N_send_tot ≤ min F.M_on S.N_sess_tot
    have : F.K_on = F.M_on := AuthKindFuels.K_on_eq_M_on S b
    have : S.N_send_tot ≤ S.N_sess_tot := by unfold Setup.N_sess_tot; omega
    omega)
  rw [show min F.K_on S.N_dh = F.M_dh from AuthKindFuels.min_K_on_N_dh S b] at hS
  close_arm_sz a1gRecvArm_recvH F authRecvQAtomicTy

theorem a1g2RecvKindProgH_size_le (S : Setup) (b : QueryBudget) :
    (a1g2RecvKindProgH S b).size ≤ reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) := by
  let F := AuthKindFuels.ofBudget S b; have hF : AuthKindFuels.ofBudget S b = F := rfl
  have := a1g2RecvKindInit_size_le S b; have := a1g2RecvKindFinish_size_le S b
  have hB : bits (3 * b.q_total + 1) ≤ bits (stepCostBudget S b) := bits_mono <| by
    have := le_stepCostBudget_of_lead_le stepCostLead_floor_le S b
    have : 3 * b.q_total + 1 ≤ 498016 * (b.q_total + 1) * (b.q_total + 1) := by nlinarith
    omega
  have mkB := fun {k : ℕ} (hk : k ≤ 3 * b.q_total + 1) => (bits_mono hk).trans hB
  have := mkB (show F.K_on ≤ 3 * b.q_total + 1 from le_trans (AuthKindFuels.K_on_le_q_total S b) (by omega))
  have := mkB (show F.K_ro ≤ 3 * b.q_total + 1 from le_trans (AuthKindFuels.K_ro_le_q_total S b) (by omega))
  have := mkB (show F.K_cap ≤ 3 * b.q_total + 1 by
    have := Nat.min_le_right (b.q_ro + b.q_roRoot) b.q_total
    have := Nat.min_le_right (b.q_total - (b.q_ro + b.q_roRoot)) b.q_total
    dsimp [F, AuthKindFuels.ofBudget]; omega)
  have := mkB (show F.M_dh ≤ 3 * b.q_total + 1 from
    le_trans (Nat.min_le_left F.M_on S.N_dh) (le_trans (Nat.min_le_right _ _) (by omega)))
  have := mkB (show F.M_sess ≤ 3 * b.q_total + 1 from
    le_trans (Nat.min_le_left F.M_on S.N_sess_tot) (le_trans (Nat.min_le_right _ _) (by omega)))
  have hLA := fun {qTy} arm {B} (h : arm.size ≤ B) =>
    (a1gRecvLiftA1gArm_size_le (qTy := qTy) arm).trans (Nat.add_le_add_right h 15)
  have h1z := hLA _ (a1gArm_initPrin_size_sharp_le F); have h2z := hLA _ (a1gArm_corrupt_size_sharp_le F)
  have h3z := hLA _ (a1gArm_genSPKH_size_sharp_le F); have h4z := hLA _ (a1gArm_genOPK_size_sharp_le F)
  have h5z := a1gRecvArm_sendH_size_le S b true; have h6z := a1gRecvArm_sendH_size_le S b false
  have h7z := a1gRecvArm_recvH_size_le S b true; have h8z := a1gRecvArm_recvH_size_le S b false
  have h9z := hLA _ (a1gArm_roQuery_size_le F); have h10z := hLA _ (a1gArm_roRootQueryH_size_le F)
  have h11z := hLA _ (a1gArm_revealDh_size_sharp_le F); have h12z := hLA _ (a1gArm_registerKey_size_sharp_le F)
  dsimp only [authKind0ArmSizeBound, authKind1ArmSizeBound] at *
  rw [hF] at h5z h6z h7z h8z
  have hDisp := dispatchAuthQ_size_le (qE := .v1) (a1gRecvLiftA1gArm (a1gArm_initPrin F))
    (a1gRecvLiftA1gArm (a1gArm_corrupt F)) (a1gRecvLiftA1gArm (a1gArm_genSPKH F))
    (a1gRecvLiftA1gArm (a1gArm_genOPK F)) (a1gRecvArm_sendH S F true) (a1gRecvArm_sendH S F false)
    (a1gRecvArm_recvH S F true) (a1gRecvArm_recvH S F false) (a1gRecvLiftA1gArm (a1gArm_roQuery F))
    (a1gRecvLiftA1gArm (a1gArm_roRootQueryH F)) (a1gRecvLiftA1gArm (a1gArm_revealDh F))
    (a1gRecvLiftA1gArm (a1gArm_registerKey F))
  change (a1g2RecvKindInit S b).size + (a1g2RecvKindHandleH S b).size + (a1g2RecvKindFinish S b).size ≤ _
  dsimp only [a1g2RecvKindHandleH, reductionSizeBudget]
  rw [hF]; dsimp only [Expr.v1, Expr.size] at hDisp ⊢; omega

private theorem qin_dispatchAuthQ {P : pqAuthSigAndDdhIface.Tag → Prop} {σ out Γ}
    (qE : Expr pqAtomicOps (σ :: Γ) authQueryAtomicTy) {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11}
    (h0 : QueriesIn P a0) (h1 : QueriesIn P a1) (h2 : QueriesIn P a2) (h3 : QueriesIn P a3)
    (h4 : QueriesIn P a4) (h5 : QueriesIn P a5) (h6 : QueriesIn P a6) (h7 : QueriesIn P a7)
    (h8 : QueriesIn P a8) (h9 : QueriesIn P a9) (h10 : QueriesIn P a10) (h11 : QueriesIn P a11) :
    QueriesIn P (dispatchAuthQ (out := out) qE a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) := by
  dsimp only [dispatchAuthQ, QueriesIn]
  refine ⟨h0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals exact qin_compRename ‹_›

private theorem qin_a1gRecvLiftA1gArm {P : pqAuthSigAndDdhIface.Tag → Prop} {qTy : Ty pqAtomicSig}
    (arm : Comp pqAtomicOps pqAuthSigAndDdhIface [qTy, a1g2ShadowStTy, authQueryAtomicTy]
      (.prod authRespAtomicTy a1g2ShadowStTy)) (h : QueriesIn P arm) : QueriesIn P (a1gRecvLiftA1gArm arm) :=
  ⟨trivial, ⟨qin_compRename h, trivial⟩⟩

local macro "qin_range_tac" : tactic => `(tactic| (
  qin_tac [qin_compRename, qin_mapComp, qin_liftBase, qin_liftGdhToSigDdh, qin_liftGdhComp,
    qin_liftChal, qin_liftPrimComp]
  all_goals (simp only [AuthSigDdhTagInRange, AuthPTagInRange, tightWidths]; try decide)))

private theorem a1gRecvArm_sendH_inRange (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    QueriesIn (AuthSigDdhTagInRange tightWidths) (a1gRecvArm_sendH S F opk) := by
  cases opk <;> qin_range_tac

private theorem a1gRecvArm_recvH_inRange (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    QueriesIn (AuthSigDdhTagInRange tightWidths) (a1gRecvArm_recvH S F opk) := by
  cases opk <;> qin_range_tac

theorem a1g2RecvH_inRange (S : Setup) (b : QueryBudget) :
    RedQueriesIn (AuthSigDdhTagInRange tightWidths) (a1g2RecvKindProgH S b) := by
  refine ⟨by change QueriesIn _ (a1g2RecvKindInit S b); qin_range_tac, ?_,
    by change QueriesIn _ (a1g2RecvKindFinish S b); qin_range_tac⟩
  change QueriesIn (AuthSigDdhTagInRange tightWidths) (a1g2RecvKindHandleH S b)
  unfold a1g2RecvKindHandleH
  refine qin_dispatchAuthQ _ ?_ ?_ ?_ ?_ (a1gRecvArm_sendH_inRange S _ true)
    (a1gRecvArm_sendH_inRange S _ false) (a1gRecvArm_recvH_inRange S _ true)
    (a1gRecvArm_recvH_inRange S _ false) ?_ ?_ ?_ ?_
  all_goals exact qin_a1gRecvLiftA1gArm _ (by qin_range_tac)

theorem a1g2RecvH_totalCost_le_RAM (S : Setup) (b : QueryBudget) :
    (a1g2RecvKindProgH S b).totalCost b.q_total ≤ stepCostBudgetRAM S b :=
  stepCostBudget_eq_RAM S b ▸ a1g2RecvKindProgH_totalCost_le_stepCostBudget S b

private theorem a1g2RecvH_sum_le_total (S : Setup) (b : QueryBudget) :
    (a1g2RecvKindProgH S b).init.cost + b.q_total * (a1g2RecvKindProgH S b).handle.cost +
      (a1g2RecvKindProgH S b).finish.cost ≤ (a1g2RecvKindProgH S b).totalCost b.q_total := by
  have := Nat.mul_le_mul_left b.q_total
    (le_trans (Nat.le_add_right (a1g2RecvKindProgH S b).handle.cost (authCodec S).codecCost)
      (le_max_right pqAuthSigAndDdhIface.uCost _))
  unfold CostedReduction.totalCost; omega

theorem a1g2RecvH_handleCost_le_RAM (S : Setup) (b : QueryBudget) :
    (a1g2RecvKindProgH S b).handle.cost ≤ stepCostBudgetRAM S b := by
  rcases Nat.eq_zero_or_pos b.q_total with h0 | hpos
  · have hH := a1g2RecvKindHandleH_cost_unsplit_le S b; have hFl := stepCostBudgetRAM_floor S b
    exact hH.trans (by rw [h0, Nat.zero_min]; omega)
  · have := a1g2RecvH_totalCost_le_RAM S b; have := a1g2RecvH_sum_le_total S b
    have := Nat.le_mul_of_pos_left (a1g2RecvKindProgH S b).handle.cost hpos; omega

theorem au_gdhRecv_fuels_okT (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    let R := authM5GdhRecvRedOf S b hs.1.1 n (gdhRecvFuels S b n)
    R.tStep ≤ pqCanonTUnif S b (authNIO n) ∧
    R.tInit + b.q_total * R.tStep + R.tFin ≤ pqCanonTUnif S b (authNIO n) ∧
    RAMKindBudget R w n 2 (authKindCounts b) (pqCanonTSplit S b (b.q_ro + b.q_roRoot) (authNIO n)) := by
  have hw0 : 0 < w := by have := hs.1.1; omega
  have hFl := stepCostBudgetRAM_floor S b; have hT := a1g2RecvH_inRange S b
  have hTc := redQueriesIn_clampIn1 _ _ hT; let hSp := a1g2RecvKindProgH_splitCert S b
  have hHdl0 := a1g2RecvH_handleCost_le_RAM S b; have hTot0 := a1g2RecvH_totalCost_le_RAM S b
  have hFix0 := hSp.fix_le; have hct : clampTypeCost (.prod (PB 32) (PB 32)) ≤ 10000 := by decide
  have hi0 := cost_clampPhase1_le (a1g2RecvKindProgH S b).init
  have hi := canonAuKiTruncC_cost_le _ hTc.init; have hh := canonAuKiTruncC_cost_le _ hT.handle
  have hf := canonAuKiTruncC_cost_le _ hT.finish; have hSum := a1g2RecvH_sum_le_total S b
  have hm := Nat.mul_le_mul_left b.q_total hh; rw [Nat.mul_left_comm] at hm
  dsimp only [canonAuTruncR, mapQueryRed, canonAuTruncC, clampIn1] at hi hh hf hm
  obtain ⟨hc0, hc1⟩ := authKindCounts_le_q_total b
  dsimp only [authM5GdhRecvRedOf, canonAuTGdhRecvNatRCG, gdhRecvFuels, gdhRecvSplitNums, canonAuthNatFuels]
  refine natRC_all_fuels_ok_offOn S b hs.1.1 (le_trans (by unfold authWireMin; decide) hs.2.1)
    (authNIO_ge_n n) (authKindCounts b) rfl rfl hc0 hc1 (by decide) (by decide) (by decide) (by decide)
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide)) _) (armSplitNumsOf1 hSp) ?_ ?_ ?_ hSp.split_le
  all_goals dsimp only [canonAuTGdhRecvR, reSampR, canonAuTruncR, mapQueryRed, canonAuTruncC,
    clampIn1, armSplitNumsOf1]
  all_goals simp only [cost_reSampC]; omega

theorem auth_gdhRecv_rawStats {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) (F : AuthNatFuels) :
    RawStats1 (2 ^ 22) 69501 3440551 474001 255000000 1130 1133 0
      (authM5GdhRecvRedOf S b hs.1.1 n F) := by
  obtain ⟨hFB, hHB⟩ := wordsFor_fb_hb2M_le_two_pow_192 hs.1 hs.2.2.2.2
  have hw0 : 0 < w := by have := hs.1.1; omega
  let P0 := clampIn1 (a1g2RecvKindProgH S b)
  exact generic_auth_raw1 (I := pqAuthSigAndDdhIface) hs (pqBaseSampFn w hw0) rfl
    (auAuthSigDdhCapG authAnsCap) (auAuthSigDdhCapG_le (by decide))
    (pqAuthSigDdhQuerySer hw0) (noQHM_pqAuthSigDdhQuerySer hw0) P0 (canonAuTruncR tightWidths P0)
    (canonKiTruncC_auth_stats tightWidths P0.init) (canonKiTruncC_auth_stats tightWidths P0.handle)
    (canonKiTruncC_auth_stats tightWidths P0.finish) (canonAuTGdhRecvNatRCG S b hs.1.1 n F) F.gdhKs
    (authPhaseB_clampPhase1 (a1g2RecvH_init_pb S b)) (a1g2RecvH_handle_pb S b) (a1g2RecvH_finish_pb S b)
    (compNB_clampPhase1 (a1g2RecvH_init_nb S b)) (a1g2RecvH_handle_nb S b) (a1g2RecvH_finish_nb S b)
    (by dsimp only [P0]; have h0 := size_clampIn1_le (a1g2RecvKindProgH S b)
        have h1 := a1g2RecvKindProgH_size_le S b; dsimp only [clampExprSize] at h0; omega)
    (fun l1 l2 l3 => ⟨
      natInitPC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ _ 3 hFB hHB l1 (by decide)
        (pbPairLay 32 32) (layW_pbPair (by have := hs.1.1; omega) 32 32) rfl (by decide)
        (by rw [pbPairLay_phaseDesLen]; decide) (unitSer w []) (by rw [unitSer_len]; decide) (sp_unitSer []),
      auth_handlePC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ 3 hFB l2 (by decide) (layW_authQ hs.1.1),
      natFinishPC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ 3 hFB l3 (by decide)
        boolLay (layW_bool w) rfl (by decide) (by rw [boolLay_phaseDesLen]; decide)
        (pbSer w 32 []) (by rw [pbSer_len]; decide) (sp_pbSer 32 [])⟩)
    (noQHM_natInitPC hw0 _ _ _ _ _ _ _ _ _ (noQHM_unitSer w []) 3)
    (noQHM_natHandlePC hw0 _ _ _ _ _ _ _ _ (noQHM_authRSer w []) 3)
    (noQHM_natFinishPC hw0 _ _ _ _ _ _ _ _ (noQHM_pbSer w 32 []) 3)

end Computational.Proofs.WordRAM.Compile.PqMFAuthM5GdhRecv
