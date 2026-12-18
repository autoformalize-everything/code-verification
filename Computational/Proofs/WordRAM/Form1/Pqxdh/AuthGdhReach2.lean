/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`SigGdhCoreInst`, `pqSigDdh*` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigV2Reach
-- proof-setup: allow-public-import (`CompOkAt`, `RShp`, `WorkP` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeArms
-- proof-setup: allow-public-import (`a1g2ShadowStTy`, `a1s2ShadowStTy`, `a1g2KindHandleH` in sigs)
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.SignalPqxdh.AtomicLift
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhBoundsH
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhChalBoundsH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostRo
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.Auto.AbsDomain
import Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.RelAbsDomain
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.DynSites
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.NatRangeCut
import Computational.Proofs.WordRAM.Compile.PqAuthMFTable
import Computational.Proofs.WordRAM.Compile.PqMFNodesKeyInd
import Computational.Proofs.WordRAM.Compile.PqMFTightAuth
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Touched.NativePhase
import Computational.Proofs.WordRAM.Form1.GenOKCAt
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfCore
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp
import Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile
import Computational.Proofs.WordRAM.Form1.Pqxdh.Link
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeComp
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeDomain
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeExpr
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimePrim
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthChalLeaf
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG
import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly
import Computational.Proofs.WordRAM.Native.PqPhaseCodec
import Computational.Proofs.WordRAM.Native.PqPhaseLaySer

/-!
# Shared `Auth.sig` / `Auth.gdhSend` / `Auth.gdhRecv` Relational Arms (`AuthGdhReach2`)

Untrusted, proof-side only (`Computational/Proofs/WordRAM/Form1/Pqxdh/`, `std3` axioms only).
Provides the shared relational shapes, `FgCapPat` fuel-cap certificates, `liftExpr1/2` / `liftGdh1`
/ `liftCs1` / `a1gWrapCoreArm` / `a1sDelegateCoreArm` / `a1sWrapNonSendArm` combinators, inner leg
`krfl` certificates, polymorphic `fgCoreArm_*` certificates, all 8 non-send/recv `a1gArm_*`
certificates (reused verbatim by `AuthM5GdhRecvCert`), and the full 12-arm `a1g2KindHandleH`
certificates (reused verbatim by `AuthM5GdhSendCert`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhReach2

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec OracleRAMTransducer RAMMacros TransducerWireSpec WireCodec
  restrictAnsAt specAnsAt stepFuel wordsFor)
open _root_.ReductionDsl (Comp CostedReduction Env Expr Iface PB Ty Var bits bundleV pqAtomicOps
  pqAtomicSig)
open _root_.SignalPqxdh (AuthAdversary AuthQuery BoundedAdv Bytes PrimBaseSpec QueryBudget Setup
  SetupFits32 authSpec isDdhChalQuery isPrimQuery isSigChalQuery primSpec sigAndDdhSpec)
open _root_.SignalPqxdh.Costed (authCodec authQenc pqAuthSigAndDdhIface preKeyMsgV sigAndDdhOracle)
open _root_.SignalPqxdh.LegacyCosted (pqGapDhIface pqSig pqSigAndDdhIface pqxdhOps)
open _root_.SignalPqxdh.Security (authChalIfaceDdhQueryWeight authChalIfacePrimQueryWeight
  authChalIfaceSigQueryWeight authGdhQueryBudget authKindCounts authQueryKind gdhPrimQueryBudget
  samplerZeroQueryWeight stepCostBudgetRAM stepCostBudgetSplitRAM)
open _root_.SignalPqxdh.Security.RAM (authGame gdhWire sigWire)
open _root_.SignalPqxdh.Security.ReductionDsl (authRespTy fgPatchEntryTy fgPosTy)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (a1gParams2Ty a1sCaseAPa2 a1sFg a1sStTy a1sTp
  a1sTpk fgSimTy isSomeE letV paramsTy recvQTy respRecTy rootEntryTy sendQTy)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (liftGdhComp)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiAuthSigDdh compRename compRename_queries
  embedCtx embedEnv embedTy embedVal embedVal_projVal exprRename exprRename_eval mapComp mapExpr
  mapExpr_eval projVal tlAuthSigDdh)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhBoundsH
  (a1g2KindHandleNS a1g2KindHandleNS_primQueries_le a1gArm_roRootQueryH_prim_le)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhChalBoundsH
  (a1gArm_genSPKH_ddh_le a1gArm_genSPKH_sig_le a1gArm_roRootQueryH_ddh_le
   a1gArm_roRootQueryH_sig_eq)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  aNoneAtomicE authQueryAtomicTy authRecvQAtomicTy authRespAtomicTy authSendQAtomicTy dispatchAuthQ
  liftExpr1 liftExpr2 wk1 wk2)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK
  (a1g2ShadowStTy a1gArm_corrupt a1gArm_genOPK a1gArm_initPrin a1gArm_recv a1gArm_registerKey
   a1gArm_revealDh a1gArm_roQuery a1gHaltGuard2E a1gInitPrin2LegC a1gWrapCoreArm a1s2ShadowStTy
   a1sCaseAPa2AtomicE a1sDelegateCoreArm a1sIsFrozenE a1sPutSimSigBE a1sSigBAtomicE a1sSimAtomicE
   a1sWrapNonSendArm auxFgCtrE auxFgRoAvlE auxFgRootCtrE auxFgRootRoAvlE auxFgRootSessE auxFgSessE
   auxPutSessSliceE auxRawAvlE auxSessSliceE emptyFgAuthShadowAuxE fgAuthShadowAuxTy fgAuxMkE
   fgCoreArm_corrupt fgCoreArm_genOPK fgCoreArm_initPrin fgCoreArm_recv fgCoreArm_registerKey
   fgCoreArm_revealDh fgCoreArm_roQuery fgCoreOutTy fgCorruptLegC fgGenOpkLegC
   fgRecvShadowB fgRegisterLegC fgRoAvlTy fgRootRoAvlTy liftCs1 liftGdh1 rawAvlTy sessAuxLegTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn
  (a1gArm_corrupt_ddh_le a1gArm_corrupt_prim_le a1gArm_corrupt_sig_le a1gArm_genOPK_ddh_le
   a1gArm_genOPK_prim_le a1gArm_genOPK_sig_le a1gArm_initPrin_ddh_le a1gArm_initPrin_prim_le
   a1gArm_initPrin_sig_le a1gArm_registerKey_ddh_le a1gArm_registerKey_prim_le
   a1gArm_registerKey_sig_le a1gArm_revealDh_ddh_le a1gArm_revealDh_prim_le a1gArm_revealDh_sig_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostRo
  (a1gArm_roQuery_ddh_le a1gArm_roQuery_prim_le a1gArm_roQuery_sig_eq)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH
  (a1g2KindHandleH a1gArm_genSPKH a1gArm_roRootQueryH a1gArm_sendH a1gGenSpk2LegCH
   fgCoreArm_genSPKH fgCoreArm_roRootQueryH fgCoreArm_sendH fgSend2ShadowCH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bytes_len)
open Computational.Proofs.WordRAM.Compile.Auto.AbsDomain (AbsEnv AbsVal BoolAbs valFitsW_of_sat)
open Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.RelAbsDomain (exprFitsW_renameM
  exprWork_renameM pullEnv pullEnv_get wireEval_renameM)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (RedOps)
open Computational.Proofs.WordRAM.Compile.CompCompile (compReq)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (redOpsB redOps_of_redOpsB)
open Computational.Proofs.WordRAM.Compile.CompileRed (RedCode)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries GuardedQueriesWithin
  compQFit compileRedB)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  wireEval)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (regLen)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF pqAuthMFOpB)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Touched.Native (NSerIT)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (pbSer_t)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS costAtS_le_cost)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (dec_enc lawful_bytes)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfCore (authGame_kind_Zero_or_One
  inOK_pqCanonHB_of_len_le pos64)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigV2Reach
  (AqTy ArTy AtExpr ChSpec EfW EwF HonestSigDdhAnsR SatR SdBr SdComp SdDom17 SdDomOk SdEC SdF
   SdHonA SdHonOk SdI SdOpX SdPQE SdQEnv SdReS SdShOk SdShReS SdShTr SdSpec SdT SdTrA SigDdhDomQ
   SigDdhDomSmall
   SigGdhCoreInst VfW assocSigDdhPred avlHeightCap_K_cap_le_390 canonAuTruncC_costAtS_le58
   canonAuTruncC_queries_unit clampPhase1_queries_unit compOkAt_canonAuTruncC_reSamp_dom
   compQFit_canonAuTruncC_reSamp_short compQFit_of_compTagsAllB compTagsAllB
   compTagsAllB_dispatchAuthQ gdh58InRangeB gdhInHonest_cIn_len_le gdhIn_lens_le
   gsupp_canonAuTruncC_reSamp_honest guardedQueriesWithin_of_compQFit_le isVarSigDdhTagB
   pbPair32_valFitsW pbPairLay_ndesSlopeTD_le pqSigDdhHooksDom pqSigDdhHooksDom_sound_plus
   pqSigDdhHooksHonest pqSigDdhHooksHonest_sound pqSigDdhHooksShort pqSigDdhHooksShort_sound
   pqSigDdhRawSiteDPlus pqSigDdhReSampAns pqSigDdhShortReSampAns pqSigDdhShortTruncAns
   pqSigDdhTruncAns pqSigDdhZeroSiteD queriesIn_of_compTagsAllB queries_unit_le_sum
   reSampC_queries_unit sameNats sat_inter_N0_M sigDdhDomQ_of_not_var sigDdh_finQ_of_cost
   sigDdh_hHpFin_of_fix sigDdh_redGenOK1HT sigGdhDelta0 sigGdhDelta1 sigGdhKs
   sigGdh_stepFuel_ge_off sigGdh_tB_off_le_delta1 sigGdh_tB_on_le_delta0 toAbsVal_mono_M)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT (canonAuTruncC canonAuTruncR
  redOpsB_canonAuTruncR_pqAuthMFOpB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthSigDdhTagInRange
  pqAuthSigDdhWireSecW tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (AuthSigDdhDomShort CanonDom1
  redOpsB_reSampR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (KernelSim1 pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeArms (CompOkAt authStShpH authStShpW
  b32 b64 bC cK checkHon1 checkHon2 checkShort checkWp1 checkWp2 compLitsLeBI
  compNatLitsOk_of_leBI compOkAt_bind compOkAt_dispatchAuthQ compOkAt_mono compOkAt_of_certI
  compOkAt_of_checkHon1 compOkAt_of_checkHon2 compOkAt_of_checkShort compOkAt_of_checkWp1
  compOkAt_of_checkWp2 compOkAt_ret compQFit_dispatchAuthQ drKeyShpW exprLitsLeB
  exprNatLitsOk_of_leB n0N nNext o1 pullEnv_of_get r1 recvSh3 recvShH recvShShortH recvShW
  respOffOutW respOffOutW_noDh_and_len respOnOutW respOnOutW_noDh_and_len sendShH sendShW wpOk
  wpOk_eval wpOkQ wpOkQ_eval)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeComp (compLoopCaps evalCompR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeDomain (FuelTag NatB REnv RShp WorkP
  pqBaseAbs sat_pbDom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeExpr (CapsOk RegimeCtx TagsSmall
  evalExprR evalExprR_sound exprLoopCaps regimeCtx_of_unboundedAuthSide_step)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimePrim (authQueryBaseShpH_sat
  authQueryOffShpC authQueryOffShpC_sat authQueryOnShp3_sat authQueryRecvShpH_sat
  authQueryRecvShortKemShpH_sat authQuerySendShpH_sat bMaxM encode_rdec_le_of_respFitR
  respBaseOutH respBaseOutH_to_respFitR respRecvOutH respRecvOutH_to_respFitR
  respRecvShortKemOutH respRecvShortKemOutH_to_respFitR respSendOutH respSendOutH_to_respFitR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampIn1 clampPhase1
  redOpsB_pqAuthMFOpB_clampIn1 redQueriesIn_clampIn1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (ArmSplitNums costAtS_reSampC
  pqCanonKindListOffOn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiSdJ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (pqCanonQFix pqCanonQKind)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (pqCanonTSMax)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthSigDdhCapG nativeAnsAG
  pqECNatAuthSigDdhCapG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded AuthAdvOK
  GdhInHonest UnboundedAuthSide authNIO gdhChalPreds isQueryBoundP_mono_pred liftChalPred
  pqChalAnsBudget)
open Computational.Proofs.WordRAM.Native.Des (LayW)
open Computational.Proofs.WordRAM.Native.DesSlope (NoListLay ndesSlopeTD)
open Computational.Proofs.WordRAM.Native.Layout (Lay LayOK layEnc)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthSigDdhAnsBridge)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (authRSer_tS_le layW_authQ layW_bool
  layW_pbPair natRC)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsAuth authQLay
  authQ_valFitsW_of_fits authRSer boolLay pbPairLay pbPair_layEnc pbPair_layOK pbSer pbSer_bits
  pbSer_time_le unitSer)
open Computational.Proofs.WordRAM.Native.SerI (NSerI)

/-! ## §1. Shared Shapes, `RegimeCtx`, Monotonicity, Query Extraction, & Budgets -/

@[expose] def fgPosShp : RShp (embedTy fgPosTy) :=
  (.any, (b32, BoolAbs.top), (bMaxM, (bMaxM, (b32, b32))))

@[expose] def fgPatchShp : RShp (embedTy fgPatchEntryTy) :=
  (fgPosShp, (fgPosShp, (fgPosShp, ((.any, fgPosShp), (b32, drKeyShpW)))))

@[expose] def fgRootShp : RShp (embedTy rootEntryTy) := (b32, (fgPosShp, (b32, b32)))
@[expose] def fgRespRecShp : RShp (embedTy respRecTy) := ((n0N, n0N), (bMaxM, bMaxM))

@[expose] def fgSimShpW (nL : NatB) : RShp (embedTy fgSimTy) :=
  (authStShpW nL, ((nL, fgPatchShp), ((nL, fgRootShp),
    ((nL, (bMaxM, drKeyShpW)), ((nL, bMaxM), ((nL, fgRespRecShp), (nL, (bMaxM, b32))))))))

@[expose] def fgSimShpH (nL : NatB) : RShp (embedTy fgSimTy) :=
  (authStShpH nL, ((nL, fgPatchShp), ((nL, fgRootShp),
    ((nL, (bMaxM, drKeyShpW)), ((nL, bMaxM), ((nL, fgRespRecShp), (nL, (bMaxM, b32))))))))

@[expose] def fgSessAuxShp (nL : NatB) : RShp (embedTy sessAuxLegTy) :=
  ((nL, (nL, fgPatchShp)), (nL, ((nL, (nL, fgRootShp)), nL)))

@[expose] def fgRoAvlShp (nL : NatB) : RShp fgRoAvlTy :=
  (nL, (nL, ((bMaxM, (drKeyShpW, nL)), (nL, (nL, nL)))))

@[expose] def fgRootRoAvlShp (nL : NatB) : RShp fgRootRoAvlTy :=
  (nL, (nL, (((bMaxM, bMaxM), ((b32, b32), nL)), (nL, (nL, nL)))))

@[expose] def fgRawAvlShp (nL : NatB) : RShp rawAvlTy :=
  (nL, (nL, ((bMaxM, drKeyShpW), (nL, (nL, nL)))))

@[expose] def fgAuxShpW (nL : NatB) : RShp fgAuthShadowAuxTy :=
  ((nL, (nL, fgPatchShp)), (nL, (fgRoAvlShp nL,
    ((nL, (nL, fgRootShp)), (nL, (fgRootRoAvlShp nL, fgRawAvlShp nL))))))

@[expose] def fgParams2Shp : RShp (embedTy a1gParams2Ty) :=
  (b32, (b32, ((.any, n0N, (.any, (n0N, n0N), (n0N, n0N))), (.any, (n0N, n0N)))))

@[expose] def fgA1gStShpW (nL : NatB) : RShp a1g2ShadowStTy :=
  (((fgParams2Shp, fgSimShpW nL), n0N), fgAuxShpW nL)

@[expose] def fgA1gStShpH (nL : NatB) : RShp a1g2ShadowStTy :=
  (((fgParams2Shp, fgSimShpH nL), n0N), fgAuxShpW nL)

@[expose] def fgA1sParamsShp : RShp (embedTy paramsTy) :=
  (b32, (b32, (BoolAbs.top, (n0N, n0N))))

@[expose] def fgA1sStShpW (nL : NatB) : RShp (embedTy a1sStTy) :=
  (((fgA1sParamsShp, fgSimShpW nL), n0N), (n0N, (b32, (.any, (bC 1569, b64)))))

@[expose] def fgA1sStShpH (nL : NatB) : RShp (embedTy a1sStTy) :=
  (((fgA1sParamsShp, fgSimShpH nL), n0N), (n0N, (b32, (.any, (bC 1569, b64)))))

@[expose] def fgA1sShadowShpW (nL : NatB) : RShp a1s2ShadowStTy :=
  (fgA1sStShpW nL, fgAuxShpW nL)

@[expose] def fgA1sShadowShpH (nL : NatB) : RShp a1s2ShadowStTy :=
  (fgA1sStShpH nL, fgAuxShpW nL)

@[expose] def fgN0 (b : QueryBudget) (k : ℕ) : ℕ :=
  max (2 ^ 32) (b.q_total + 2 ^ 20) + 1560 * k

theorem fgCtx {S : Setup} {b : QueryBudget} {w n M k : ℕ}
    (hs : UnboundedAuthSide S b w n) (hM : M ≤ 2 ^ 20) (hk : k ≤ 2 * b.q_total + 2) :
    RegimeCtx w M (fgN0 b k) (SdF S b) :=
  regimeCtx_of_unboundedAuthSide_step hs hM hk

theorem fgN0_step (b : QueryBudget) (k : ℕ) : fgN0 b k + 1560 ≤ fgN0 b (k + 1) := by
  dsimp only [fgN0]; omega

theorem fgN0_ge_2p32 (b : QueryBudget) (k : ℕ) : 2 ^ 32 ≤ fgN0 b k := by
  dsimp only [fgN0]; omega

theorem sat_noM_mono {w M1 M2 N0 N0' : ℕ} {t : SdT} {a : RShp t} {v : t.denote}
    (hNoM : RShp.noM t a = true) (hN : N0 ≤ N0')
    (h : AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M1 0 N0 t a) v) :
    AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M2 0 N0' t a) v := by
  rw [RShp.toAbsVal_noM (M1 := M1) (M2 := M2) t a hNoM] at h
  exact AbsVal.sat_mono pqBaseAbs w t _ _ v (RShp.toAbsVal_mono_N0 (M := M2) (I := 0) hN t a) h

theorem sat_noM_step {w M1 M2 k N0 : ℕ} {t : SdT} {a b : RShp t} {v : t.denote}
    (hNoM : RShp.noM t a = true) (hSh : RShp.leShift 1560 t a b = true) (hN : k + 1560 ≤ N0)
    (h : AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M1 0 k t a) v) :
    AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M2 0 N0 t b) v := by
  rw [RShp.toAbsVal_noM (M1 := M1) (M2 := M2) t a hNoM] at h
  exact AbsVal.sat_mono pqBaseAbs w t _ _ v (RShp.toAbsVal_mono_N0 (M := M2) (I := 0) hN t b)
    (AbsVal.sat_mono pqBaseAbs w t _ _ v (RShp.toAbsVal_leShift (M := M2) (I := 0) t a b hSh) h)

theorem sat_of_le {w M N0 : ℕ} {t : SdT} {a b : RShp t} {v : t.denote}
    (hle : RShp.le t a b = true)
    (h : AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M 0 N0 t a) v) :
    AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M 0 N0 t b) v :=
  AbsVal.sat_mono pqBaseAbs w t _ _ v (RShp.toAbsVal_le t a b hle) h

theorem envFitsW_cons {w : ℕ} {a : SdT} {Γ : List SdT}
    {x : a.denote} {ρ : Env Γ} (hx : VfW w a x) (hρ : EfW w ρ) :
    EfW w (.cons x ρ) := ⟨hx, hρ⟩

theorem valFitsW_of_sat_rshp {w M N0 : ℕ} {F : AuthKindFuels} (hc : RegimeCtx w M N0 F)
    {t : SdT} {a : RShp t} (hCap : RShp.capsOk t a = true) {v : t.denote}
    (hv : AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M 0 N0 t a) v) : VfW w t v :=
  valFitsW_of_sat pqBaseAbs w t _ v
    (RShp.toAbsVal_caps hc.hw64 hc.hM (Nat.zero_le _) hc.hGlob t a hCap) hv

theorem fgA1gStW_capsOk : RShp.capsOk a1g2ShadowStTy (fgA1gStShpW n0N) = true := by krfl
theorem fgA1sShadowW_capsOk : RShp.capsOk a1s2ShadowStTy (fgA1sShadowShpW n0N) = true := by krfl
theorem fgA1gStW_nNext_noM : RShp.noM a1g2ShadowStTy (fgA1gStShpW nNext) = true := by krfl
theorem fgA1gStH_noM : RShp.noM a1g2ShadowStTy (fgA1gStShpH n0N) = true := by krfl
theorem fgA1gStH_nNext_noM : RShp.noM a1g2ShadowStTy (fgA1gStShpH nNext) = true := by krfl
theorem fgA1sShadowW_nNext_noM : RShp.noM a1s2ShadowStTy (fgA1sShadowShpW nNext) = true := by krfl
theorem fgA1sShadowH_noM : RShp.noM a1s2ShadowStTy (fgA1sShadowShpH n0N) = true := by krfl
theorem fgA1sShadowH_nNext_noM : RShp.noM a1s2ShadowStTy (fgA1sShadowShpH nNext) = true := by krfl
theorem fgA1gStW_leShift :
    RShp.leShift 1560 a1g2ShadowStTy (fgA1gStShpW nNext) (fgA1gStShpW n0N) = true := by krfl
theorem fgA1gStH_leShift :
    RShp.leShift 1560 a1g2ShadowStTy (fgA1gStShpH nNext) (fgA1gStShpH n0N) = true := by krfl
theorem fgA1sShadowW_leShift :
    RShp.leShift 1560 a1s2ShadowStTy (fgA1sShadowShpW nNext) (fgA1sShadowShpW n0N) = true := by krfl
theorem fgA1sShadowH_leShift :
    RShp.leShift 1560 a1s2ShadowStTy (fgA1sShadowShpH nNext) (fgA1sShadowShpH n0N) = true := by krfl
theorem fgA1gStH_le_W :
    RShp.le a1g2ShadowStTy (fgA1gStShpH n0N) (fgA1gStShpW n0N) = true := by krfl
theorem fgA1sShadowH_le_W :
    RShp.le a1s2ShadowStTy (fgA1sShadowShpH n0N) (fgA1sShadowShpW n0N) = true := by krfl

theorem sat_a1gStW_to_fits {w M N0 : ℕ} {F : AuthKindFuels} (hc : RegimeCtx w M N0 F)
    {s : a1g2ShadowStTy.denote}
    (hs : SatR w M N0 (fgA1gStShpW n0N) s) :
    VfW w a1g2ShadowStTy s :=
  valFitsW_of_sat_rshp hc fgA1gStW_capsOk hs

theorem sat_a1sShadowW_to_fits {w M N0 : ℕ} {F : AuthKindFuels} (hc : RegimeCtx w M N0 F)
    {s : a1s2ShadowStTy.denote}
    (hs : SatR w M N0 (fgA1sShadowShpW n0N) s) :
    VfW w a1s2ShadowStTy s :=
  valFitsW_of_sat_rshp hc fgA1sShadowW_capsOk hs

theorem fg_q_fits {S : Setup} {b : QueryBudget} {w n : ℕ} (hs : UnboundedAuthSide S b w n)
    (t : AuthQuery S) (hlen : ((authGame S).encQ t).length ≤ n) :
    VfW w AqTy ((authCodec S).qenc t) := by
  have h1 : ((authGame S).encQ t).length < 2 ^ w :=
    lt_of_le_of_lt (hlen.trans hs.2.2.1)
      (lt_of_lt_of_le (by decide : 2 ^ 20 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hs.1.1))
  exact authQ_valFitsW_of_fits hs.2.2.2.1 hs.1.1 t h1

private theorem fg_bytes2_le_of_app {n : ℕ} (hn : n ≤ 2 ^ 20) {p : List Bool} {m0 m1 : Bytes}
    (h : (p ++ BitCodec.encode m0 ++ BitCodec.encode m1).length ≤ n) :
    m0.length ≤ 2 ^ 20 ∧ m1.length ≤ 2 ^ 20 := by
  simp only [List.length_append] at h
  have h0 := encode_bytes_len m0; have h1 := encode_bytes_len m1; omega

theorem fg_sendQ_lens_le {S : Setup} {n : ℕ} (hn : n ≤ 2 ^ 20) {u i bu m0 m1}
    (hq : ((authGame S).encQ (.sendOPK u i bu m0 m1)).length ≤ n) :
    m0.length ≤ 2 ^ 20 ∧ m1.length ≤ 2 ^ 20 := fg_bytes2_le_of_app hn hq

theorem fg_sendNoOpkQ_lens_le {S : Setup} {n : ℕ} (hn : n ≤ 2 ^ 20) {u i bu m0 m1}
    (hq : ((authGame S).encQ (.sendNoOPK u i bu m0 m1)).length ≤ n) :
    m0.length ≤ 2 ^ 20 ∧ m1.length ≤ 2 ^ 20 := fg_bytes2_le_of_app hn hq

theorem fg_recvQ_ct_le {S : Setup} {n : ℕ} (hn : n ≤ 2 ^ 20) {k j o msg}
    (hq : ((authGame S).encQ (.recvOPK k j o msg)).length ≤ n) : msg.aeadCt.length ≤ 2 ^ 20 :=
  ((PqAuthRegimePrim.auth_recvQ_ct_le hq).1 k j o msg rfl).trans (by omega)

theorem fg_recvNoOpkQ_ct_le {S : Setup} {n : ℕ} (hn : n ≤ 2 ^ 20) {k j l msg}
    (hq : ((authGame S).encQ (.recvNoOPK k j l msg)).length ≤ n) : msg.aeadCt.length ≤ 2 ^ 20 :=
  ((PqAuthRegimePrim.auth_recvQ_ct_le hq).2 k j l msg rfl).trans (by omega)

theorem fg_fin_sat {w M N0 k : ℕ} (hk : k ≤ 2 ^ 32) (hN : 2 ^ 32 ≤ N0) (x : Fin k) :
    SatR w M N0 (t := .nat) n0N x.val := by
  have := x.isLt
  change x.val ≤ 0 + 0 * 0 + 1 * N0; omega

theorem fg_q_sendOpkW_sat {S : Setup} {w n N0 : ℕ} (hS : SetupFits32 S)
    (hN0 : 2 ^ 32 ≤ N0) (hn : n ≤ 2 ^ 20) {u i bu m0 m1}
    (hq : ((authGame S).encQ (.sendOPK u i bu m0 m1)).length ≤ n) :
    SatR w 0 N0 sendShW
      (u.val, (i.val, (bundleV bu, (m0, m1)))) := by
  obtain ⟨j, hj⟩ := authQueryOnShp3_sat (w := w) (N0 := N0) (idx := 0) (M := 0) hS hN0 hn _ rfl hq
  fin_cases j <;> exact hj

theorem fg_q_sendNoOpkW_sat {S : Setup} {w n N0 : ℕ} (hS : SetupFits32 S)
    (hN0 : 2 ^ 32 ≤ N0) (hn : n ≤ 2 ^ 20) {u i bu m0 m1}
    (hq : ((authGame S).encQ (.sendNoOPK u i bu m0 m1)).length ≤ n) :
    SatR w 0 N0 sendShW
      (u.val, (i.val, (bundleV bu, (m0, m1)))) := by
  obtain ⟨j, hj⟩ := authQueryOnShp3_sat (w := w) (N0 := N0) (idx := 0) (M := 0) hS hN0 hn _ rfl hq
  fin_cases j <;> exact hj

theorem fg_q_recv3_sat {S : Setup} {w n N0 : ℕ} (hS : SetupFits32 S)
    (hN0 : 2 ^ 32 ≤ N0) (hn : n ≤ 2 ^ 20) {k j o msg}
    (hq : ((authGame S).encQ (.recvOPK k j o msg)).length ≤ n) :
    ∃ i : Fin 3, SatR w 0 N0 (recvSh3 i)
      (k.val, (j.val, (o.val, preKeyMsgV msg))) := by
  obtain ⟨i, hi⟩ := authQueryOnShp3_sat (w := w) (N0 := N0) (idx := 0) (M := 0) hS hN0 hn _ rfl hq
  exact ⟨i, by fin_cases i <;> exact hi⟩

theorem fg_q_recvNoOpk3_sat {S : Setup} {w n N0 : ℕ} (hS : SetupFits32 S)
    (hN0 : 2 ^ 32 ≤ N0) (hn : n ≤ 2 ^ 20) {k j l msg}
    (hq : ((authGame S).encQ (.recvNoOPK k j l msg)).length ≤ n) :
    ∃ i : Fin 3, SatR w 0 N0 (recvSh3 i)
      (k.val, (j.val, (l.val, preKeyMsgV msg))) := by
  obtain ⟨i, hi⟩ := authQueryOnShp3_sat (w := w) (N0 := N0) (idx := 0) (M := 0) hS hN0 hn _ rfl hq
  exact ⟨i, by fin_cases i <;> exact hi⟩

theorem fg_recv3_to_recvW {w M N0 : ℕ} (i : Fin 3) {v : authRecvQAtomicTy.denote}
    (h : SatR w M N0 (recvSh3 i) v) :
    SatR w M N0 recvShW v :=
  sat_of_le (by fin_cases i <;> krfl) h

@[expose] def fgRespOnMax : ℕ := 36000000
@[expose] def fgTSOn : ℕ := 864005010

@[expose] def fgTBOn (b : QueryBudget) (n hCost : ℕ) (sp : ArmSplitNums) : ℕ :=
  min (35 * hCost + (4000000000 * (b.q_total + 1) + 4800000000 + 150 * (n + 1)))
    (10725 * sp.cOn + 4000000000 * (authKindCounts b 0 + 1) + 4800000000 + 150 * (n + 1))

@[expose] def fgTBOff (b : QueryBudget) (n hCost : ℕ) (sp : ArmSplitNums) : ℕ :=
  min (35 * hCost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
    (10835 * sp.cOff + 160000000 * authKindCounts b 0 + 30 * (n + 1) + 400000000)

@[expose] def fgOnCap (F : AuthKindFuels) : ℕ :=
  3700000000 + 300000000 * F.K_on + 2000000 * F.K_ro

@[expose] def fgOffCap (F : AuthKindFuels) : ℕ :=
  60000000 + 1000000 * F.K_on + 15000000 * (2 * bits F.K_cap + 2)

theorem fg_tSOn_le_max (nIO : ℕ) : fgTSOn ≤ pqCanonTSMax nIO := by
  dsimp only [fgTSOn, pqCanonTSMax]; omega

theorem fg_serOn_ok {S : Setup} (w : ℕ) (t : AuthQuery S) (r : ArTy.denote)
    (hno : NoDhSecretsAuth r) (hlen : (BitCodec.encode ((authCodec S).rdec t r)).length ≤ fgRespOnMax) :
    5 + (authRSer w []).time r + 5 ≤ fgTSOn := by
  have := authRSer_tS_le w t hno hlen; dsimp only [fgRespOnMax, fgTSOn] at *; omega

theorem fg_tBOn_le_delta0 (b : QueryBudget) (n hCost : ℕ) (sp : ArmSplitNums) :
    (70 * (n + 1) + 30000) + fgTBOn b n hCost sp ≤ sigGdhDelta0 b n sp :=
  sigGdh_tB_on_le_delta0 b n _ sp ((Nat.min_le_right _ _).trans (by omega))

theorem fg_tBOff_le_delta1 (b : QueryBudget) (n hCost : ℕ) (sp : ArmSplitNums) :
    (70 * (n + 1) + 30000) + fgTBOff b n hCost sp ≤ sigGdhDelta1 b n sp :=
  sigGdh_tB_off_le_delta1 b n _ sp (Nat.min_le_right _ _)

theorem fg_stepFuel_ge_on (S : Setup) (b : QueryBudget) {w : ℕ} (n hCost : ℕ)
    (sp : ArmSplitNums) (t : AuthQuery S) (hk0 : (authGame S).kind t = 0) :
    let tStep := ((70 * (n + 1) + 30000) + 5) +
      (35 * hCost + (4000000000 * (b.q_total + 1) + 150 * (n + 1))) +
      (7 + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1
    ((70 * (n + 1) + 30000) + 5) + fgTBOn b n hCost sp + (7 + (2 + 2 * fgTSOn)) + 1 ≤
      stepFuel w tStep (sigGdhKs b n sp) (authGame S) t := by
  dsimp only [sigGdhKs, stepFuel, pqCanonKindListOffOn, fgTBOn, fgTSOn]
  rw [hk0]; simp only [List.getD, List.getElem?_cons_zero, Option.getD_some]
  have h1 := Nat.min_le_left
    (35 * hCost + (4000000000 * (b.q_total + 1) + 4800000000 + 150 * (n + 1)))
    (10725 * sp.cOn + 4000000000 * (authKindCounts b 0 + 1) + 4800000000 + 150 * (n + 1))
  have h2 := Nat.min_le_right
    (35 * hCost + (4000000000 * (b.q_total + 1) + 4800000000 + 150 * (n + 1)))
    (10725 * sp.cOn + 4000000000 * (authKindCounts b 0 + 1) + 4800000000 + 150 * (n + 1))
  exact le_min (by omega) (by omega)

theorem fg_stepFuel_ge_off (S : Setup) (b : QueryBudget) {w : ℕ} (n hCost : ℕ)
    (sp : ArmSplitNums) (t : AuthQuery S) (hk1 : (authGame S).kind t ≠ 0) :
    let tStep := ((70 * (n + 1) + 30000) + 5) +
      (35 * hCost + (4000000000 * (b.q_total + 1) + 150 * (n + 1))) +
      (7 + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1
    ((70 * (n + 1) + 30000) + 5) + fgTBOff b n hCost sp + (7 + (2 + 2 * 150000)) + 1 ≤
      stepFuel w tStep (sigGdhKs b n sp) (authGame S) t :=
  sigGdh_stepFuel_ge_off S b n hCost sp t hk1

theorem fg_tB_on_of_wp {S : Setup} {b : QueryBudget} {n hCost cAt ex : ℕ} {sp : ArmSplitNums}
    (hcH : cAt ≤ hCost) (hcSp : cAt ≤ 58 * sp.cOn)
    (hEx : ex ≤ fgOnCap (SdF S b))
    (hSpOn : sp.cOn = 1800 * (SdF S b).K_ro +
      40000 * (SdF S b).K_on +
      30000 * min (SdF S b).K_on S.N_dh + 200026) :
    35 * cAt + ex ≤ fgTBOn b n hCost sp := by
  have hKon := AuthKindFuels.K_on_le_q_total S b
  have hKro := AuthKindFuels.K_ro_le_q_total S b
  have hKon0 : (SdF S b).K_on ≤ authKindCounts b 0 := by
    have := AuthKindFuels.K_on_eq_M_on S b; dsimp only [SdF, AuthKindFuels.ofBudget, authKindCounts] at *; omega
  dsimp only [SdF, fgTBOn, fgOnCap] at *
  exact le_min (by omega) (by rw [hSpOn] at hcSp ⊢; omega)

theorem fg_tB_off_of_wp {S : Setup} {b : QueryBudget} {n hCost cAt ex : ℕ} {sp : ArmSplitNums}
    (hqPos : 1 ≤ b.q_total) (hcSp : cAt ≤ 58 * sp.cOff)
    (hEx : ex ≤ fgOffCap (SdF S b))
    (hCap : avlHeightCap (SdF S b).K_cap ≤ 390)
    (hSpOff : sp.cOff = 4500 * bits (SdF S b).K_cap +
      1375 * (SdF S b).K_on + 6026) :
    35 * cAt + ex ≤ fgTBOff b n hCost sp := by
  have hKon := AuthKindFuels.K_on_le_q_total S b
  have hBits : 2 * bits (SdF S b).K_cap ≤ 390 := hCap
  dsimp only [SdF, fgTBOff, fgOffCap] at *
  exact le_min (by rw [hSpOff] at hcSp; omega) (by rw [hSpOff] at hcSp ⊢; omega)

/-! ## §2. `SigDdh` Cert Lifters, `FgCapPat`, Combinators, & Expr Certs -/

/-- Symbolic loop-cap pattern matching `compLoopCaps pqAuthSigAndDdhIface` on `AuthGapDh*`. -/
inductive FgCapPat where
  | o1 | r1 | cK | minOnNdh | minOnSend | mOff | mDh | mSess
  deriving DecidableEq

@[expose] def fgCapPatVal (S : Setup) (F : AuthKindFuels) : FgCapPat → ℕ
  | .o1 => F.K_on
  | .r1 => F.K_ro
  | .cK => avlHeightCap F.K_cap
  | .minOnNdh => min F.K_on S.N_dh
  | .minOnSend => min F.K_on S.N_send_tot
  | .mOff => F.M_off
  | .mDh => F.M_dh
  | .mSess => F.M_sess

@[expose] def fgCapPatTag : FgCapPat → FuelTag
  | .o1 | .minOnNdh | .minOnSend | .mDh | .mSess => o1
  | .r1 | .mOff => r1
  | .cK => cK

theorem fgCapPat_le (S : Setup) (b : QueryBudget) (p : FgCapPat) :
    fgCapPatVal S (SdF S b) p ≤ (fgCapPatTag p).eval (SdF S b) := by
  cases p <;> simp only [fgCapPatVal, fgCapPatTag, o1, r1, cK, FuelTag.eval, AuthKindFuels.ofBudget] <;> omega

theorem fgCapsOk_of_patEq (S : Setup) (b : QueryBudget) {ks : List ℕ} {pat : List FgCapPat}
    (h : ks = pat.map (fgCapPatVal S (SdF S b))) :
    CapsOk (SdF S b) ks (pat.map fgCapPatTag) := by
  subst h; induction pat with
  | nil => trivial
  | cons p tl ih => exact ⟨fgCapPat_le S b p, ih⟩

/-- Combined domain predicate (`AuthSigDdhDomShort ∧ SigDdhDomSmall`) for `pqSigDdhHooksDom`. -/
abbrev SigDdhDomPlus (g : SdI.Tag)
    (x : (SdI.dom g).denote) : Prop :=
  SdDom17 g x ∧ SigDdhDomSmall g x

theorem fgTagsSmall_of_pat {N0 : ℕ} (pat : List FgCapPat) :
    TagsSmall N0 (pat.map fgCapPatTag) := by
  induction pat with
  | nil => trivial
  | cons p tl ih =>
      refine ⟨?_, ih⟩
      cases p <;> simp [fgCapPatTag, o1, r1, cK, FuelTag.small]

theorem certSD_dom1 {w N0 : ℕ} {F : AuthKindFuels} (hc : RegimeCtx w 0 N0 F)
    {Γ t} {ts : List FuelTag} {ε : REnv Γ} {c : SdComp Γ t}
    {outS : RShp t} {c0 c1 c2 c3 : ℕ}
    (hCert : checkWp1 outS c0 c1 c2 c3 (evalCompR SdI pqSigDdhHooksDom true ts ε c) = true)
    (hCaps : CapsOk F (compLoopCaps SdI c) ts) (hSm : TagsSmall N0 ts)
    (hLits : compLitsLeBI SdI rfl (2 ^ 32) c = true) (hN : 2 ^ 32 ≤ N0)
    (ρ : Env Γ) (hF : EfW w ρ) (hρ : AbsEnv.Sat pqBaseAbs w (ε.toAbsEnv 0 0 N0) ρ)
    {OutP : t.denote → Prop} {cap : ℕ}
    (hOut : ∀ y, AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal 0 0 N0 t outS) y → OutP y)
    (hCapW : c0 + c1 * F.K_on + c2 * F.K_ro + c3 * (2 * bits F.K_cap + 2) ≤ cap) :
    SdDomOk w c ρ OutP cap :=
  compOkAt_of_checkWp1 SdI rfl hc (pqSigDdhHooksDom_sound_plus hc.hw192 (Nat.zero_le _))
    hCert hCaps hSm (compNatLitsOk_of_leBI SdI rfl hN c hLits) ρ hF hρ hOut hCapW

theorem certSD_dom2 {w N0 : ℕ} {F : AuthKindFuels} (hc : RegimeCtx w 0 N0 F)
    {Γ t1 t2} {ts : List FuelTag} {ε : REnv Γ}
    {c : SdComp Γ (.prod t1 t2)}
    {out1 : RShp t1} {out2 : RShp t2} {c0 c1 c2 c3 : ℕ}
    (hCert : checkWp2 out1 out2 c0 c1 c2 c3
      (evalCompR SdI pqSigDdhHooksDom true ts ε c) = true)
    (hCaps : CapsOk F (compLoopCaps SdI c) ts) (hSm : TagsSmall N0 ts)
    (hLits : compLitsLeBI SdI rfl (2 ^ 32) c = true) (hN : 2 ^ 32 ≤ N0)
    (ρ : Env Γ) (hF : EfW w ρ) (hρ : AbsEnv.Sat pqBaseAbs w (ε.toAbsEnv 0 0 N0) ρ)
    {OutP : (Ty.prod t1 t2).denote → Prop} {cap : ℕ}
    (hOut : ∀ y, AbsVal.Sat pqBaseAbs w t1 (RShp.toAbsVal 0 0 N0 t1 out1) y.1 →
      AbsVal.Sat pqBaseAbs w t2 (RShp.toAbsVal 0 0 N0 t2 out2) y.2 → OutP y)
    (hCapW : c0 + c1 * F.K_on + c2 * F.K_ro + c3 * (2 * bits F.K_cap + 2) ≤ cap) :
    SdDomOk w c ρ OutP cap :=
  compOkAt_of_checkWp2 SdI rfl hc (pqSigDdhHooksDom_sound_plus hc.hw192 (Nat.zero_le _))
    hCert hCaps hSm (compNatLitsOk_of_leBI SdI rfl hN c hLits) ρ hF hρ hOut hCapW

@[expose] def checkWp1Q {t : SdT} (outS : RShp t) (c0 cOn cOn2 cRo cCap : ℕ)
    (res : Option (RShp t × WorkP × List FuelTag)) : Bool :=
  match res with
  | some (s, wp, []) => RShp.le t s outS && wpOkQ c0 cOn cOn2 cRo cCap wp
  | _ => false

theorem certSD_dom1Q {w N0 : ℕ} {F : AuthKindFuels} (hc : RegimeCtx w 0 N0 F)
    {Γ t} {ts : List FuelTag} {ε : REnv Γ} {c : SdComp Γ t}
    {outS : RShp t} {c0 cOn cOn2 cRo cCap : ℕ}
    (hCert : checkWp1Q outS c0 cOn cOn2 cRo cCap
      (evalCompR SdI pqSigDdhHooksDom true ts ε c) = true)
    (hCaps : CapsOk F (compLoopCaps SdI c) ts) (hSm : TagsSmall N0 ts)
    (hLits : compLitsLeBI SdI rfl (2 ^ 32) c = true) (hN : 2 ^ 32 ≤ N0)
    (ρ : Env Γ) (hF : EfW w ρ) (hρ : AbsEnv.Sat pqBaseAbs w (ε.toAbsEnv 0 0 N0) ρ)
    {OutP : t.denote → Prop} {cap : ℕ}
    (hOut : ∀ y, AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal 0 0 N0 t outS) y → OutP y)
    (hCapW : c0 + cOn * F.K_on + cOn2 * (F.K_on * F.K_on) + cRo * F.K_ro +
      cCap * (2 * bits F.K_cap + 2) ≤ cap) :
    SdDomOk w c ρ OutP cap :=
  compOkAt_of_certI SdI rfl hc (pqSigDdhHooksDom_sound_plus hc.hw192 (Nat.zero_le _))
    (fun s wp => RShp.le t s outS && wpOkQ c0 cOn cOn2 cRo cCap wp) hCert hCaps hSm
    (compNatLitsOk_of_leBI SdI rfl hN c hLits) ρ hF hρ fun s wp hp => by
      simp only [Bool.and_eq_true] at hp
      exact ⟨fun y hy => hOut y (AbsVal.sat_mono pqBaseAbs w t _ _ y (RShp.toAbsVal_le t s outS hp.1) hy),
        (wpOkQ_eval hp.2 F 0).trans hCapW⟩

theorem certSD_short {w N0 : ℕ} {F : AuthKindFuels} (hc : RegimeCtx w 0 N0 F)
    {Γ t} {ts : List FuelTag} {ε : REnv Γ} {c : SdComp Γ t}
    (hCert : checkShort (evalCompR SdI pqSigDdhHooksShort true ts ε c) = true)
    (hCaps : CapsOk F (compLoopCaps SdI c) ts) (hSm : TagsSmall N0 ts)
    (hLits : compLitsLeBI SdI rfl (2 ^ 32) c = true) (hN : 2 ^ 32 ≤ N0)
    (ρ : Env Γ) (hF : EfW w ρ) (hρ : AbsEnv.Sat pqBaseAbs w (ε.toAbsEnv 0 0 N0) ρ) :
    ∃ cap, SdShOk w c ρ (fun _ => True) cap :=
  compOkAt_of_checkShort SdI rfl hc
    (pqSigDdhHooksShort_sound (Nat.zero_le _)) hCert hCaps hSm
    (compNatLitsOk_of_leBI SdI rfl hN c hLits) ρ hF hρ

theorem certSD_hon1 {w M N0 : ℕ} {F : AuthKindFuels} (hc : RegimeCtx w M N0 F)
    {Γ t} {ts : List FuelTag} {ε : REnv Γ} {c : SdComp Γ t}
    {outS : RShp t}
    (hCert : checkHon1 outS (evalCompR SdI pqSigDdhHooksHonest true ts ε c) = true)
    (hCaps : CapsOk F (compLoopCaps SdI c) ts) (hSm : TagsSmall N0 ts)
    (hLits : compLitsLeBI SdI rfl (2 ^ 32) c = true) (hN : 2 ^ 32 ≤ N0)
    (ρ : Env Γ) (hF : EfW w ρ) (hρ : AbsEnv.Sat pqBaseAbs w (ε.toAbsEnv M 0 N0) ρ)
    {OutP : t.denote → Prop}
    (hOut : ∀ y, AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M 0 N0 t outS) y → OutP y) :
    ∃ cap, SdHonOk w c ρ OutP cap :=
  compOkAt_of_checkHon1 SdI rfl hc pqSigDdhHooksHonest_sound hCert hCaps hSm
    (compNatLitsOk_of_leBI SdI rfl hN c hLits) ρ hF hρ hOut

theorem certSD_hon2 {w M N0 : ℕ} {F : AuthKindFuels} (hc : RegimeCtx w M N0 F)
    {Γ t1 t2} {ts : List FuelTag} {ε : REnv Γ}
    {c : SdComp Γ (.prod t1 t2)}
    {out1 : RShp t1} {out2 : RShp t2}
    (hCert : checkHon2 out1 out2
      (evalCompR SdI pqSigDdhHooksHonest true ts ε c) = true)
    (hCaps : CapsOk F (compLoopCaps SdI c) ts) (hSm : TagsSmall N0 ts)
    (hLits : compLitsLeBI SdI rfl (2 ^ 32) c = true) (hN : 2 ^ 32 ≤ N0)
    (ρ : Env Γ) (hF : EfW w ρ) (hρ : AbsEnv.Sat pqBaseAbs w (ε.toAbsEnv M 0 N0) ρ)
    {OutP : (Ty.prod t1 t2).denote → Prop}
    (hOut : ∀ y, AbsVal.Sat pqBaseAbs w t1 (RShp.toAbsVal M 0 N0 t1 out1) y.1 →
      AbsVal.Sat pqBaseAbs w t2 (RShp.toAbsVal M 0 N0 t2 out2) y.2 → OutP y) :
    ∃ cap, SdHonOk w c ρ OutP cap :=
  compOkAt_of_checkHon2 SdI rfl hc pqSigDdhHooksHonest_sound hCert hCaps hSm
    (compNatLitsOk_of_leBI SdI rfl hN c hLits) ρ hF hρ hOut

theorem compOkAt_ite {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {w : ℕ} {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {W : SiteD pqAtomicOps I} {Γ t} {e : AtExpr Γ .bool}
    {c d : Comp pqAtomicOps I Γ t} {ρ : Env Γ} {P : t.denote → Prop} {we wb : ℕ}
    (hfe : EwF w e ρ) (hwe : exprWork W.f e ρ ≤ we)
    (ht : e.eval ρ = true → CompOkAt I w A Q W c ρ P wb)
    (hf : e.eval ρ = false → CompOkAt I w A Q W d ρ P wb) :
    CompOkAt I w A Q W (.ite e c d) ρ P (we + wb) := by
  cases he : e.eval ρ with
  | true =>
      have hc := ht he
      refine ⟨⟨hfe, ?_⟩, ?_, ?_, ?_⟩
      · simp only [he, ↓reduceIte]; exact hc.1
      · intro y hy; simp only [wireEval, he, ↓reduceIte] at hy; exact hc.2.1 y hy
      · simp only [compQFit, he, ↓reduceIte]; exact hc.2.2.1
      · simp only [dynX, he, ↓reduceIte]; exact Nat.add_le_add hwe hc.2.2.2
  | false =>
      have hd := hf he
      refine ⟨⟨hfe, ?_⟩, ?_, ?_, ?_⟩
      · simp only [he, Bool.false_eq_true, ↓reduceIte]; exact hd.1
      · intro y hy; simp only [wireEval, he, Bool.false_eq_true, ↓reduceIte] at hy; exact hd.2.1 y hy
      · simp only [compQFit, he, Bool.false_eq_true, ↓reduceIte]; exact hd.2.2.1
      · simp only [dynX, he, Bool.false_eq_true, ↓reduceIte]; exact Nat.add_le_add hwe hd.2.2.2

theorem compOkAt_liftCs1 {w : ℕ} {A : AnsPred SdI}
    {Q : ∀ g : SdI.Tag, (SdI.dom g).denote → Prop}
    {W : SiteD pqAtomicOps SdI}
    {a b : Ty pqSig} {Γ : List SdT}
    (c : Comp pqxdhOps pqSigAndDdhIface [a] b)
    (argE : AtExpr Γ (embedTy a)) (ρ : Env Γ)
    {P : (embedTy b).denote → Prop} {wA wC : ℕ}
    (hF : EfW w ρ) (hf : EwF w argE ρ) (hw : exprWork W.f argE ρ ≤ wA)
    (hc : CompOkAt SdI w A Q W (mapComp tlAuthSigDdh c) (.cons (argE.eval ρ) .nil) P wC) :
    CompOkAt SdI w A Q W (liftCs1 c argE) ρ P (wA + wC) := by
  unfold liftCs1
  exact compOkAt_bind hF (compOkAt_ret (P := fun x => x = argE.eval ρ) hf rfl hw) fun x _ hx => by
    subst hx
    exact PqAuthRegimeArms.compOkAt_compRename_eq wk1
      (pullEnv_of_get _ _ _ fun _ v => by cases v with | zero => rfl | succ v => nomatch v) hc

theorem compOkAt_liftGdh1 {w : ℕ} {A : AnsPred SdI}
    {Q : ∀ g : SdI.Tag, (SdI.dom g).denote → Prop}
    {W : SiteD pqAtomicOps SdI}
    {a b : Ty pqSig} {Γ : List SdT}
    (c : Comp pqxdhOps pqGapDhIface [a] b)
    (argE : AtExpr Γ (embedTy a)) (ρ : Env Γ)
    {P : (embedTy b).denote → Prop} {wA wC : ℕ}
    (hF : EfW w ρ) (hf : EwF w argE ρ) (hw : exprWork W.f argE ρ ≤ wA)
    (hc : CompOkAt SdI w A Q W (mapComp tlAuthSigDdh (liftGdhComp c))
      (.cons (argE.eval ρ) .nil) P wC) :
    CompOkAt SdI w A Q W (liftGdh1 c argE) ρ P (wA + wC) :=
  compOkAt_liftCs1 (liftGdhComp c) argE ρ hF hf hw hc

theorem wireEval_compRename_eq {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ Δ t} (ξ : ∀ {a}, Var Γ a → Var Δ a) (c : Comp pqAtomicOps I Γ t)
    {ρ : Env Δ} {ρ0 : Env Γ} (heq : pullEnv ρ (fun ⦃a⦄ => ξ (a := a)) = ρ0) :
    wireEval (compRename ξ c) ρ = wireEval c ρ0 := by
  rw [PqAuthRegimeArms.compRename_eq_renameM, ← heq]
  exact wireEval_renameM
    c (fun ⦃a⦄ => ξ (a := a)) (pullEnv ρ (fun ⦃a⦄ => ξ (a := a))) ρ
    fun _ v => (pullEnv_get ρ _ v).symm

private theorem exprRename_eval_pull {Γ Δ t} (ξ : ∀ {u}, Var Γ u → Var Δ u)
    (e : AtExpr Γ t) (ρ : Env Δ) :
    (exprRename ξ e).eval ρ = e.eval (pullEnv ρ (fun ⦃u⦄ => ξ (u := u))) :=
  exprRename_eval e ξ (pullEnv ρ (fun ⦃u⦄ => ξ (u := u))) ρ (fun v => (pullEnv_get ρ _ v).symm)

private theorem exprRename_fits_pull {w Γ Δ t} (ξ : ∀ {u}, Var Γ u → Var Δ u)
    (e : AtExpr Γ t) (ρ : Env Δ)
    (h : EwF w e (pullEnv ρ (fun ⦃u⦄ => ξ (u := u)))) :
    EwF w (exprRename ξ e) ρ := by
  have hEq : exprRename ξ e = e.renameM (fun ⦃u⦄ => ξ (u := u)) :=
    Comp.ret.inj (PqAuthRegimeArms.compRename_eq_renameM (I := SdI) ξ (.ret e))
  rw [hEq]
  exact (exprFitsW_renameM w sEnc e
    (fun ⦃u⦄ => ξ (u := u)) (pullEnv ρ (fun ⦃u⦄ => ξ (u := u))) ρ
    fun _ v => (pullEnv_get ρ _ v).symm).mpr h

private theorem exprRename_fits_unpull {w Γ Δ t} (ξ : ∀ {u}, Var Γ u → Var Δ u)
    (e : AtExpr Γ t) (ρ : Env Δ) (ρ0 : Env Γ)
    (hp : pullEnv ρ (fun ⦃u⦄ => ξ (u := u)) = ρ0)
    (h : EwF w (exprRename ξ e) ρ) :
    EwF w e ρ0 := by
  have hEq : exprRename ξ e = e.renameM (fun ⦃u⦄ => ξ (u := u)) :=
    Comp.ret.inj (PqAuthRegimeArms.compRename_eq_renameM (I := SdI) ξ (.ret e))
  rw [hEq] at h
  exact (exprFitsW_renameM w sEnc e
    (fun ⦃u⦄ => ξ (u := u)) ρ0 ρ fun _ v => by rw [← hp, pullEnv_get]).mp h

private theorem exprRename_work_pull {Γ Δ t} (opX : ∀ o : pqAtomicOps.Op, (pqAtomicOps.dom o).denote → ℕ)
    (ξ : ∀ {u}, Var Γ u → Var Δ u) (e : AtExpr Γ t) (ρ : Env Δ) :
    exprWork opX (exprRename ξ e) ρ =
      exprWork opX e (pullEnv ρ (fun ⦃u⦄ => ξ (u := u))) := by
  have hEq : exprRename ξ e = e.renameM (fun ⦃u⦄ => ξ (u := u)) :=
    Comp.ret.inj (PqAuthRegimeArms.compRename_eq_renameM (I := SdI) ξ (.ret e))
  rw [hEq]
  exact exprWork_renameM
    opX e (fun ⦃u⦄ => ξ (u := u)) (pullEnv ρ (fun ⦃u⦄ => ξ (u := u))) ρ
    fun _ v => (pullEnv_get ρ _ v).symm

@[expose] def checkExprWp {t : SdT} (outS : RShp t) (c0 c1 c2 c3 : ℕ)
    (res : Option (RShp t × WorkP × List FuelTag)) : Bool :=
  match res with
  | some (s, wp, []) => RShp.le t s outS && wpOk c0 c1 c2 c3 wp
  | _ => false

theorem evalExprR_ok {w M N0 : ℕ} {F : AuthKindFuels} (hc : RegimeCtx w M N0 F)
    {Γ t} {ts : List FuelTag} {ε : REnv Γ} {e : AtExpr Γ t}
    {outS : RShp t} {c0 c1 c2 c3 : ℕ}
    (hCert : checkExprWp outS c0 c1 c2 c3 (evalExprR true ts ε e) = true)
    (hCaps : CapsOk F (exprLoopCaps e) ts) (hLen : ts.length = (exprLoopCaps e).length)
    (hSm : TagsSmall N0 ts) (hLits : exprLitsLeB (2 ^ 32) e = true) (hN : 2 ^ 32 ≤ N0)
    (ρ : Env Γ) (hF : EfW w ρ) (hρ : AbsEnv.Sat pqBaseAbs w (ε.toAbsEnv M 0 N0) ρ) :
    EwF w e ρ ∧
      AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M 0 N0 t outS) (e.eval ρ) ∧
      exprWork (SdOpX w) e ρ ≤ c0 + c1 * F.K_on + c2 * F.K_ro + c3 * (2 * bits F.K_cap + 2) := by
  rcases he : evalExprR true ts ε e with _ | ⟨s, wp, rem⟩
  · simp [checkExprWp, he] at hCert
  · cases rem with
    | cons _ _ => simp [checkExprWp, he] at hCert
    | nil =>
        simp only [checkExprWp, he, Bool.and_eq_true] at hCert
        have hS := evalExprR_sound true hc (Nat.zero_le _) e ts ε s wp [] he
          (exprNatLitsOk_of_leB hN e hLits) ts hLen (List.append_nil _).symm hCaps hSm ρ hF hρ trivial
        exact ⟨hS.1, AbsVal.sat_mono pqBaseAbs w t _ _ _ (RShp.toAbsVal_le t s outS hCert.1) hS.2.1,
          hS.2.2.2.trans (wpOk_eval hCert.2 F M)⟩

private theorem exprOk_lift2 {w M N0 : ℕ} {F : AuthKindFuels} (hc : RegimeCtx w M N0 F)
    (hN : 2 ^ 32 ≤ N0) {a b c : SdT} (inner : AtExpr [a, b] c)
    {ts : List FuelTag} {in1 : RShp a} {in2 : RShp b} {outS : RShp c} {c0 c1 : ℕ}
    (hCert : checkExprWp outS c0 c1 0 0
      (evalExprR true ts (.cons in1 (.cons in2 .nil))
        (.letE .v1 (.letE (exprRename Var.succ .v0) (exprRename wk2 inner)))) = true)
    (hCaps : CapsOk F (exprLoopCaps
      (.letE (t := b) (Γ := [a, b]) .v1 (.letE (exprRename Var.succ .v0) (exprRename wk2 inner)))) ts)
    (hLen : ts.length = (exprLoopCaps
      (.letE (t := b) (Γ := [a, b]) .v1 (.letE (exprRename Var.succ .v0) (exprRename wk2 inner)))).length)
    (hSm : TagsSmall N0 ts)
    (hLits : exprLitsLeB (2 ^ 32)
      (.letE (t := b) (Γ := [a, b]) .v1 (.letE (exprRename Var.succ .v0) (exprRename wk2 inner))) = true)
    {Γ : List SdT} (e1 : AtExpr Γ a) (e2 : AtExpr Γ b)
    (ρ : Env Γ) (hF : EfW w ρ) {w1 w2 : ℕ}
    (hf1 : EwF w e1 ρ) (hw1 : exprWork (SdOpX w) e1 ρ ≤ w1)
    (hs1 : AbsVal.Sat pqBaseAbs w a (RShp.toAbsVal M 0 N0 a in1) (e1.eval ρ))
    (hf2 : EwF w e2 ρ) (hw2 : exprWork (SdOpX w) e2 ρ ≤ w2)
    (hs2 : AbsVal.Sat pqBaseAbs w b (RShp.toAbsVal M 0 N0 b in2) (e2.eval ρ)) :
    let ex : AtExpr Γ c := .letE e2 (.letE (exprRename Var.succ e1) (exprRename wk2 inner))
    EwF w ex ρ ∧
      AbsVal.Sat pqBaseAbs w c (RShp.toAbsVal M 0 N0 c outS) (ex.eval ρ) ∧
      exprWork (SdOpX w) ex ρ ≤ w1 + w2 + (c0 + c1 * F.K_on) := by
  have hv1 := exprFitsW_val w sEnc e1 ρ hF hf1
  have hv2 := exprFitsW_val w sEnc e2 ρ hF hf2
  have hBase := evalExprR_ok hc hCert hCaps hLen hSm hLits hN
    (.cons (e1.eval ρ) (.cons (e2.eval ρ) .nil)) ⟨hv1, hv2, trivial⟩ ⟨hs1, hs2, trivial⟩
  have hWk : ∀ {Δ : List SdT} (ρ' : Env Δ),
      pullEnv (.cons (e1.eval ρ) (.cons (e2.eval ρ) ρ')) (fun ⦃_⦄ => wk2) =
        .cons (e1.eval ρ) (.cons (e2.eval ρ) .nil) := fun _ =>
    pullEnv_of_get _ _ _ fun _ v => by
      cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v
  have hPS : pullEnv (.cons (e2.eval ρ) ρ) (fun ⦃_⦄ => Var.succ) = ρ :=
    pullEnv_of_get _ _ _ fun _ _ => rfl
  have hEv1 : (exprRename Var.succ e1).eval (.cons (e2.eval ρ) ρ) = e1.eval ρ := by
    rw [exprRename_eval_pull, hPS]
  have hFit1 : EwF w (exprRename Var.succ e1) (.cons (e2.eval ρ) ρ) :=
    exprRename_fits_pull Var.succ e1 _ (by rwa [hPS])
  have hF0 := exprRename_fits_unpull wk2 inner _ _ (hWk _) hBase.1.2.2
  have hS0 := hBase.2.1; simp only [Expr.eval, Expr.v0, Expr.v1, Env.get] at hS0
  rw [show (exprRename Var.succ (.var .zero)).eval
        (.cons (e2.eval ρ) (.cons (e1.eval ρ) (.cons (e2.eval ρ) .nil))) = e1.eval ρ from rfl,
      exprRename_eval_pull, hWk] at hS0
  have hW0 := hBase.2.2; simp only [exprWork, Expr.eval, Expr.v0, Expr.v1, Env.get] at hW0
  rw [show exprWork (SdOpX w) (exprRename Var.succ (.var .zero))
        (.cons (e2.eval ρ) (.cons (e1.eval ρ) (.cons (e2.eval ρ) .nil))) = 0 from rfl,
      show (exprRename Var.succ (.var .zero)).eval
        (.cons (e2.eval ρ) (.cons (e1.eval ρ) (.cons (e2.eval ρ) .nil))) = e1.eval ρ from rfl,
      exprRename_work_pull _ wk2, hWk] at hW0
  refine ⟨⟨hf2, hFit1, by rw [hEv1]; exact exprRename_fits_pull wk2 _ _ (by rw [hWk]; exact hF0)⟩, ?_, ?_⟩
  · dsimp only [Expr.eval]; rw [hEv1, exprRename_eval_pull, hWk]; exact hS0
  · dsimp only [exprWork]; rw [hEv1, exprRename_work_pull _ Var.succ, hPS, exprRename_work_pull _ wk2, hWk]; omega

private theorem haltGuard_eval (K : ℕ) :
    checkExprWp BoolAbs.top 100000 100000 0 0
      (evalExprR true [o1] (.cons fgParams2Shp (.cons (fgSimShpW n0N) .nil))
        (a1gHaltGuard2E (Γ := [embedTy a1gParams2Ty, embedTy fgSimTy]) K .v0 .v1)) = true := by
  krfl

private theorem haltGuard_lits (K : ℕ) :
    exprLitsLeB (2 ^ 32)
      (a1gHaltGuard2E (Γ := [embedTy a1gParams2Ty, embedTy fgSimTy]) K .v0 .v1) = true := by
  krfl

private theorem haltGuard_caps (K : ℕ) :
    exprLoopCaps (a1gHaltGuard2E (Γ := [embedTy a1gParams2Ty, embedTy fgSimTy]) K .v0 .v1) = [K] := by
  krfl

theorem a1gHaltGuard2E_ok {w M N0 : ℕ} {F : AuthKindFuels} (hc : RegimeCtx w M N0 F)
    (hN : 2 ^ 32 ≤ N0) {Γ : List SdT}
    (paE : AtExpr Γ (embedTy a1gParams2Ty))
    (simE : AtExpr Γ (embedTy fgSimTy)) (ρ : Env Γ) (hF : EfW w ρ)
    {wPa wSim : ℕ}
    (hpaF : EwF w paE ρ) (hpaW : exprWork (SdOpX w) paE ρ ≤ wPa)
    (hpaS : SatR w M N0 fgParams2Shp (paE.eval ρ))
    (hsimF : EwF w simE ρ) (hsimW : exprWork (SdOpX w) simE ρ ≤ wSim)
    (hsimS : SatR w M N0 (fgSimShpW n0N) (simE.eval ρ)) :
    EwF w (a1gHaltGuard2E F.K_on paE simE) ρ ∧
      exprWork (SdOpX w) (a1gHaltGuard2E F.K_on paE simE) ρ ≤
        wPa + wSim + (100000 + 100000 * F.K_on) := by
  have h := exprOk_lift2 hc hN _ (haltGuard_eval F.K_on)
    (by change CapsOk F (exprLoopCaps (a1gHaltGuard2E F.K_on .v0 .v1)) [o1]
        rw [haltGuard_caps]; exact ⟨by simp [o1, FuelTag.eval], trivial⟩)
    (by change [o1].length = (exprLoopCaps (a1gHaltGuard2E F.K_on .v0 .v1)).length
        rw [haltGuard_caps]; rfl)
    ⟨⟨by decide, by decide⟩, trivial⟩ (haltGuard_lits F.K_on) paE simE ρ hF hpaF hpaW hpaS hsimF hsimW hsimS
  exact ⟨h.1, h.2.2⟩

private theorem isFrozen_eval :
    checkExprWp BoolAbs.top 10000 0 0 0
      (evalExprR true [] (.cons (fgA1sStShpW n0N) .nil)
        (a1sIsFrozenE (Γ := [embedTy a1sStTy]) .v0)) = true := by krfl

private theorem caseAPa2_eval :
    checkExprWp fgParams2Shp 100000 0 0 0
      (evalExprR true [] (.cons (fgA1sStShpW n0N) .nil)
        (a1sCaseAPa2AtomicE (Γ := [embedTy a1sStTy]) .v0)) = true := by krfl

private theorem putSimSigB_caps :
    exprLoopCaps (a1sPutSimSigBE (Γ := [embedTy a1sStTy, .prod (embedTy fgSimTy) .nat]) .v0 .v1) = [] := by
  krfl

private theorem putSimSigB_lits :
    exprLitsLeB (2 ^ 32)
      (a1sPutSimSigBE (Γ := [embedTy a1sStTy, .prod (embedTy fgSimTy) .nat]) .v0 .v1) = true := by
  krfl

private theorem exprOk_lift1 {w M N0 : ℕ} {F : AuthKindFuels} (hc : RegimeCtx w M N0 F)
    (hN : 2 ^ 32 ≤ N0) {a b : Ty pqSig}
    (e : Expr pqxdhOps [a] b) {inS : RShp (embedTy a)}
    {outS : RShp (embedTy b)} {c0 : ℕ}
    (hCert : checkExprWp outS c0 0 0 0
      (evalExprR true [] (.cons inS .nil) (liftExpr1 (Γ := [embedTy a]) e .v0)) = true)
    (hCaps : exprLoopCaps (liftExpr1 (Γ := [embedTy a]) e .v0) = [])
    (hLits : exprLitsLeB (2 ^ 32) (liftExpr1 (Γ := [embedTy a]) e .v0) = true)
    {Γ : List SdT} (argE : AtExpr Γ (embedTy a)) (ρ : Env Γ)
    (hF : EfW w ρ) {wA : ℕ}
    (haF : EwF w argE ρ) (haW : exprWork (SdOpX w) argE ρ ≤ wA)
    (haS : SatR w M N0 inS (argE.eval ρ)) :
    EwF w (liftExpr1 e argE) ρ ∧
      SatR w M N0 outS ((liftExpr1 e argE).eval ρ) ∧
      exprWork (SdOpX w) (liftExpr1 e argE) ρ ≤ wA + c0 := by
  have hv := exprFitsW_val w sEnc argE ρ hF haF
  have hBase := evalExprR_ok hc hCert (by rw [hCaps]; trivial) (by rw [hCaps]; rfl)
    trivial hLits hN (.cons (argE.eval ρ) .nil) ⟨hv, trivial⟩ ⟨haS, trivial⟩
  have hP0 : pullEnv (.cons (argE.eval ρ) (.cons (argE.eval ρ) .nil)) (fun ⦃_⦄ => wk1) =
      .cons (argE.eval ρ) .nil :=
    pullEnv_of_get _ _ _ fun _ v => by cases v with | zero => rfl | succ v => nomatch v
  have hP1 : pullEnv (.cons (argE.eval ρ) ρ) (fun ⦃_⦄ => wk1) = .cons (argE.eval ρ) .nil :=
    pullEnv_of_get _ _ _ fun _ v => by cases v with | zero => rfl | succ v => nomatch v
  have hF0 := exprRename_fits_unpull wk1 _ _ _ hP0 hBase.1.2
  have hS0 := hBase.2.1; simp only [liftExpr1, Expr.eval, Expr.v0, Env.get] at hS0
  rw [exprRename_eval_pull, hP0] at hS0
  have hW0 : exprWork (SdOpX w) (mapExpr e) (.cons (argE.eval ρ) .nil) ≤ c0 := by
    have := hBase.2.2; simp only [liftExpr1, exprWork, Expr.eval, Expr.v0, Env.get] at this
    rw [exprRename_work_pull _ wk1, hP0] at this; omega
  refine ⟨⟨haF, exprRename_fits_pull wk1 _ _ (by rw [hP1]; exact hF0)⟩, ?_, ?_⟩
  · dsimp only [liftExpr1, Expr.eval]; rw [exprRename_eval_pull, hP1]; exact hS0
  · dsimp only [liftExpr1, exprWork]; rw [exprRename_work_pull _ wk1, hP1]; omega

theorem a1sIsFrozenE_ok {w M N0 : ℕ} {F : AuthKindFuels} (hc : RegimeCtx w M N0 F)
    (hN : 2 ^ 32 ≤ N0) {Γ : List SdT}
    (sE : AtExpr Γ (embedTy a1sStTy)) (ρ : Env Γ) (hF : EfW w ρ)
    (hsF : EwF w sE ρ) (hsW : exprWork (SdOpX w) sE ρ = 0)
    (hsS : SatR w M N0 (fgA1sStShpW n0N) (sE.eval ρ)) :
    EwF w (a1sIsFrozenE sE) ρ ∧ exprWork (SdOpX w) (a1sIsFrozenE sE) ρ ≤ 10000 := by
  have h := exprOk_lift1 hc hN
    (isSomeE
      (a1sFg (.var .vz)))
    isFrozen_eval (by krfl) (by krfl) sE ρ hF hsF hsW.le hsS
  exact ⟨h.1, by simpa [a1sIsFrozenE] using h.2.2⟩

theorem a1sCaseAPa2AtomicE_ok {w M N0 : ℕ} {F : AuthKindFuels} (hc : RegimeCtx w M N0 F)
    (hN : 2 ^ 32 ≤ N0) {Γ : List SdT}
    (sE : AtExpr Γ (embedTy a1sStTy)) (ρ : Env Γ) (hF : EfW w ρ)
    (hsF : EwF w sE ρ) (hsW : exprWork (SdOpX w) sE ρ = 0)
    (hsS : SatR w M N0 (fgA1sStShpW n0N) (sE.eval ρ)) :
    EwF w (a1sCaseAPa2AtomicE sE) ρ ∧
      SatR w M N0 fgParams2Shp ((a1sCaseAPa2AtomicE sE).eval ρ) ∧
      exprWork (SdOpX w) (a1sCaseAPa2AtomicE sE) ρ ≤ 100000 := by
  have h := exprOk_lift1 hc hN
    (a1sCaseAPa2
      (a1sTpk (.var .vz))
      (a1sTp (.var .vz)))
    caseAPa2_eval (by krfl) (by krfl) sE ρ hF hsF hsW.le hsS
  exact ⟨h.1, h.2.1, by simpa [a1sCaseAPa2AtomicE] using h.2.2⟩

private theorem a1sPutSimSigBE_ok_gen {w M N0 : ℕ} {F : AuthKindFuels} (hc : RegimeCtx w M N0 F)
    (hN : 2 ^ 32 ≤ N0) {stS0 stS1 : RShp (embedTy a1sStTy)} {simS : RShp (embedTy fgSimTy)}
    (hCert : checkExprWp stS1 100000 0 0 0
      (evalExprR true [] (.cons stS0 (.cons (simS, n0N) .nil))
        (a1sPutSimSigBE (Γ := [embedTy a1sStTy, .prod (embedTy fgSimTy) .nat]) .v0 .v1)) = true)
    {Γ : List SdT} (sE : AtExpr Γ (embedTy a1sStTy))
    (ssE : AtExpr Γ (.prod (embedTy fgSimTy) .nat)) (ρ : Env Γ) (hF : EfW w ρ)
    (hsF : EwF w sE ρ) (hsW : exprWork (SdOpX w) sE ρ = 0)
    (hsS : SatR w M N0 stS0 (sE.eval ρ))
    (hssF : EwF w ssE ρ) (hssW : exprWork (SdOpX w) ssE ρ = 0)
    (hssS : SatR w M N0 (simS, n0N) (ssE.eval ρ)) :
    EwF w (a1sPutSimSigBE sE ssE) ρ ∧
      SatR w M N0 stS1 ((a1sPutSimSigBE sE ssE).eval ρ) ∧
      exprWork (SdOpX w) (a1sPutSimSigBE sE ssE) ρ ≤ 100000 := by
  have h := exprOk_lift2 hc hN _ hCert
    (by change CapsOk F (exprLoopCaps (a1sPutSimSigBE (Γ := [embedTy a1sStTy, .prod (embedTy fgSimTy) .nat]) .v0 .v1)) []
        rw [putSimSigB_caps]; trivial)
    (by change [].length = (exprLoopCaps (a1sPutSimSigBE (Γ := [embedTy a1sStTy, .prod (embedTy fgSimTy) .nat]) .v0 .v1)).length
        rw [putSimSigB_caps]; rfl)
    trivial putSimSigB_lits sE ssE ρ hF hsF hsW.le hsS hssF hssW.le hssS
  exact ⟨h.1, h.2.1, h.2.2.trans (by omega)⟩

theorem compOkAt_a1gWrapCoreArm {w M N0 : ℕ} {F : AuthKindFuels} (hc : RegimeCtx w M N0 F)
    (hN : 2 ^ 32 ≤ N0) {A : AnsPred SdI}
    {Q : ∀ g : SdI.Tag, (SdI.dom g).denote → Prop}
    {W : SiteD pqAtomicOps SdI} (hWf : W.f = SdOpX w)
    {pTy : SdT} {p : pTy.denote} {st : a1g2ShadowStTy.denote}
    {q : AqTy.denote}
    (core : SdComp [pTy, a1g2ShadowStTy, AqTy] fgCoreOutTy)
    (hF : EfW w (.cons p (.cons st (.cons q .nil))))
    (hstW : SatR w M N0 (fgA1gStShpW n0N) st)
    {Pr : ArTy.denote → Prop} {Pst : a1g2ShadowStTy.denote → Prop} {wCore : ℕ}
    (hNone : Pr (.inl ())) (hKeep : Pst st)
    (hCore : CompOkAt SdI w A Q W core (.cons p (.cons st (.cons q .nil)))
      (fun o => Pr o.1 ∧ Pst (((st.1.1.1, o.2.1.1), o.2.1.2), o.2.2)) wCore) :
    CompOkAt SdI w A Q W (a1gWrapCoreArm F .v1 core)
      (.cons p (.cons st (.cons q .nil))) (fun o => Pr o.1 ∧ Pst o.2)
      ((100000 + 100000 * F.K_on) + wCore) := by
  let ρ : Env [pTy, a1g2ShadowStTy, AqTy] := .cons p (.cons st (.cons q .nil))
  have hG := a1gHaltGuard2E_ok hc hN (.fst (.fst (.fst .v1))) (.snd (.fst (.fst .v1))) ρ hF
    trivial (le_refl 0) hstW.1.1.1 trivial (le_refl 0) hstW.1.1.2
  unfold a1gWrapCoreArm
  refine compOkAt_ite hG.1 (by rw [hWf]; simpa using hG.2)
    (fun _ => compOkAt_ret ⟨trivial, trivial⟩ ⟨hNone, hKeep⟩
      (by rw [hWf]; simp [aNoneAtomicE, Expr.v1, exprWork]))
    (fun _ => ?_)
  have hB : CompOkAt SdI w A Q W
      (.bind (.ret (.pair .v1 .unit))
        (.bind (compRename Var.succ core)
          (.ret (.pair (.fst .v0)
            (.pair (.pair (.pair (.fst (.fst (.fst (.fst .v1)))) (.fst (.fst (.snd .v0))))
              (.snd (.fst (.snd .v0)))) (.snd (.snd .v0)))))))
      ρ (fun o => Pr o.1 ∧ Pst o.2) (0 + (wCore + 0)) :=
    compOkAt_bind hF (compOkAt_ret (P := fun x => x = (st, ())) ⟨trivial, trivial⟩ rfl (le_refl 0))
      fun x hfx hx => by
        subst hx
        exact compOkAt_bind ⟨hfx, hF⟩
          (PqAuthRegimeArms.compOkAt_compRename_eq Var.succ
            (pullEnv_of_get _ _ _ fun _ v => by
              cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v =>
              cases v with | zero => rfl | succ v => nomatch v) hCore)
          fun y _ hy => compOkAt_ret ⟨trivial, ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩⟩ hy (le_refl 0)
  exact compOkAt_mono hB (fun _ h => h) (by omega)

theorem gsupp_a1gWrapCoreArm {F : AuthKindFuels} {A : AnsPred SdI}
    {pTy : SdT} {p : pTy.denote} {st : a1g2ShadowStTy.denote}
    {q : AqTy.denote}
    (core : SdComp [pTy, a1g2ShadowStTy, AqTy] fgCoreOutTy)
    {Pr : ArTy.denote → Prop} {Pst : a1g2ShadowStTy.denote → Prop}
    (hNone : Pr (.inl ())) (hKeep : Pst st)
    (hCore : ∀ o ∈ gsupp SdI A (wireEval core (.cons p (.cons st (.cons q .nil)))),
      Pr o.1 ∧ Pst (((st.1.1.1, o.2.1.1), o.2.1.2), o.2.2)) :
    ∀ o ∈ gsupp SdI A
      (wireEval (a1gWrapCoreArm F .v1 core) (.cons p (.cons st (.cons q .nil)))),
      Pr o.1 ∧ Pst o.2 := by
  intro o ho
  unfold a1gWrapCoreArm at ho
  dsimp only [wireEval] at ho
  split_ifs at ho
  · rw [mem_gsupp_pure ho]; exact ⟨hNone, hKeep⟩
  · obtain ⟨x, hx, ho⟩ := mem_gsupp_bind ho
    cases mem_gsupp_pure hx
    obtain ⟨y, hy, ho⟩ := mem_gsupp_bind ho
    rw [wireEval_compRename_eq Var.succ core (pullEnv_of_get _ _ _ fun _ _ => rfl)] at hy
    rw [mem_gsupp_pure ho]
    exact hCore y hy

section A1sWrappers
attribute [local irreducible] a1gHaltGuard2E a1sCaseAPa2AtomicE a1sPutSimSigBE a1sIsFrozenE

theorem compOkAt_a1sDelegateCoreArm {w M N0 : ℕ} {F : AuthKindFuels} (hc : RegimeCtx w M N0 F)
    (hN : 2 ^ 32 ≤ N0) {A : AnsPred SdI}
    {Q : ∀ g : SdI.Tag, (SdI.dom g).denote → Prop}
    {W : SiteD pqAtomicOps SdI} (hWf : W.f = SdOpX w)
    {Γ : List SdT} (stE : AtExpr Γ a1s2ShadowStTy) (ρ : Env Γ)
    (core : SdComp Γ fgCoreOutTy)
    (hF : EfW w ρ) (hstF : EwF w stE ρ) (hstW0 : exprWork (SdOpX w) stE ρ = 0)
    (hstW : SatR w M N0 (fgA1sShadowShpW n0N) (stE.eval ρ))
    {Pr : ArTy.denote → Prop} {Pst : a1s2ShadowStTy.denote → Prop}
    {simS : RShp (embedTy fgSimTy)} {stS0 stS1 : RShp (embedTy a1sStTy)} {wCore : ℕ}
    (hPut : checkExprWp stS1 100000 0 0 0
      (evalExprR true [] (.cons stS0 (.cons (simS, n0N) .nil))
        (a1sPutSimSigBE (Γ := [embedTy a1sStTy, .prod (embedTy fgSimTy) .nat]) .v0 .v1)) = true)
    (hstS0 : SatR w M N0 stS0 (stE.eval ρ).1)
    (hNone : Pr (.inl ())) (hKeep : Pst (stE.eval ρ))
    (hPost : ∀ s1 aux1, SatR w M N0 stS1 s1 →
      SatR w M N0 (fgAuxShpW nNext) aux1 → Pst (s1, aux1))
    (hCore : CompOkAt SdI w A Q W core ρ
      (fun o => Pr o.1 ∧ SatR w M N0 (simS, n0N) o.2.1 ∧
        SatR w M N0 (fgAuxShpW nNext) o.2.2) wCore) :
    CompOkAt SdI w A Q W (a1sDelegateCoreArm F stE core) ρ
      (fun o => Pr o.1 ∧ Pst o.2) ((300000 + 100000 * F.K_on) + wCore) := by
  have hPa := a1sCaseAPa2AtomicE_ok hc hN (.fst stE) ρ hF hstF (by simpa [exprWork] using hstW0) hstW.1
  have hG := a1gHaltGuard2E_ok hc hN (a1sCaseAPa2AtomicE (.fst stE)) (a1sSimAtomicE (.fst stE)) ρ hF
    hPa.1 hPa.2.2 hPa.2.1 hstF (wSim := 0) (by simpa [a1sSimAtomicE, exprWork] using hstW0.le)
    hstW.1.1.1.2
  have hB : CompOkAt SdI w A Q W
      (.bind (.ret (.pair stE .unit))
        (.bind (compRename Var.succ core)
          (.ret (.pair (.fst .v0) (.pair (a1sPutSimSigBE (.fst (.fst .v1)) (.fst (.snd .v0))) (.snd (.snd .v0)))))))
      ρ (fun o => Pr o.1 ∧ Pst o.2) (0 + (wCore + 100000)) :=
    compOkAt_bind hF
      (compOkAt_ret (e := .pair stE .unit) (P := fun x => x = (stE.eval ρ, ())) ⟨hstF, trivial⟩ rfl
        (by rw [hWf]; change exprWork (SdOpX w) stE ρ + 0 ≤ 0; omega))
      fun x hfx hx => by
        subst hx
        refine compOkAt_bind ⟨hfx, hF⟩
          (PqAuthRegimeArms.compOkAt_compRename_eq Var.succ (pullEnv_of_get _ _ _ fun _ _ => rfl) hCore)
          fun y hfy ⟨hPr, hSimS, hAuxS⟩ => ?_
        let ρ2 : Env (fgCoreOutTy :: .prod a1s2ShadowStTy .unit :: Γ) :=
          .cons y (.cons (stE.eval ρ, ()) ρ)
        have hF2 : EfW w ρ2 := ⟨hfy, hfx, hF⟩
        have hPutOk := a1sPutSimSigBE_ok_gen hc hN hPut (.fst (.fst .v1)) (.fst (.snd .v0))
          ρ2 hF2 trivial rfl hstS0 trivial rfl hSimS
        exact compOkAt_ret ⟨trivial, hPutOk.1, trivial⟩ ⟨hPr, hPost _ _ hPutOk.2.1 hAuxS⟩
          (by rw [hWf]; change 0 + (exprWork (SdOpX w) (a1sPutSimSigBE _ _) ρ2 + 0) ≤ 100000
              have := hPutOk.2.2; omega)
  dsimp only [a1sDelegateCoreArm]
  exact compOkAt_mono (compOkAt_ite (we := 200000 + 100000 * F.K_on) (wb := wCore + 100000)
    hG.1 (by rw [hWf]; have := hG.2; clear hPa hG hB hPut hCore; omega)
    (fun _ => compOkAt_ret ⟨trivial, hstF⟩ ⟨hNone, hKeep⟩
      (by rw [hWf]; change 0 + exprWork (SdOpX w) stE ρ ≤ _; clear hPa hG hB hPut hCore; omega))
    (fun _ => compOkAt_mono hB (fun _ h => h) (by clear * -; omega))) (fun _ h => h) (by clear * -; omega)

theorem compOkAt_a1sWrapNonSendArm {w M N0 : ℕ} {F : AuthKindFuels} (hc : RegimeCtx w M N0 F)
    (hN : 2 ^ 32 ≤ N0) {A : AnsPred SdI}
    {Q : ∀ g : SdI.Tag, (SdI.dom g).denote → Prop}
    {W : SiteD pqAtomicOps SdI} (hWf : W.f = SdOpX w)
    {Γ : List SdT} (stE : AtExpr Γ a1s2ShadowStTy) (ρ : Env Γ)
    (core : SdComp Γ fgCoreOutTy)
    (hF : EfW w ρ) (hstF : EwF w stE ρ) (hstW0 : exprWork (SdOpX w) stE ρ = 0)
    (hstW : SatR w M N0 (fgA1sShadowShpW n0N) (stE.eval ρ))
    {Pr : ArTy.denote → Prop} {Pst : a1s2ShadowStTy.denote → Prop}
    {simS : RShp (embedTy fgSimTy)} {stS0 stS1 : RShp (embedTy a1sStTy)} {wCore : ℕ}
    (hPut : checkExprWp stS1 100000 0 0 0
      (evalExprR true [] (.cons stS0 (.cons (simS, n0N) .nil))
        (a1sPutSimSigBE (Γ := [embedTy a1sStTy, .prod (embedTy fgSimTy) .nat]) .v0 .v1)) = true)
    (hstS0 : SatR w M N0 stS0 (stE.eval ρ).1)
    (hNone : Pr (.inl ())) (hKeep : Pst (stE.eval ρ))
    (hPost : ∀ s1 aux1, SatR w M N0 stS1 s1 →
      SatR w M N0 (fgAuxShpW nNext) aux1 → Pst (s1, aux1))
    (hCore : CompOkAt SdI w A Q W core ρ
      (fun o => Pr o.1 ∧ SatR w M N0 (simS, n0N) o.2.1 ∧
        SatR w M N0 (fgAuxShpW nNext) o.2.2) wCore) :
    CompOkAt SdI w A Q W (a1sWrapNonSendArm F stE core) ρ
      (fun o => Pr o.1 ∧ Pst o.2) ((310000 + 100000 * F.K_on) + wCore) := by
  have hFr := a1sIsFrozenE_ok hc hN (.fst stE) ρ hF hstF (by simpa [exprWork] using hstW0) hstW.1
  dsimp only [a1sWrapNonSendArm]
  exact compOkAt_mono (compOkAt_ite (we := 10000) (wb := (300000 + 100000 * F.K_on) + wCore)
    hFr.1 (by rw [hWf]; exact hFr.2)
    (fun _ => compOkAt_ret ⟨trivial, hstF⟩ ⟨hNone, hKeep⟩
      (by rw [hWf]; change 0 + exprWork (SdOpX w) stE ρ ≤ _; omega))
    (fun _ => compOkAt_a1sDelegateCoreArm hc hN hWf stE ρ core hF hstF hstW0 hstW hPut hstS0
      hNone hKeep hPost hCore)) (fun _ h => h) (by omega)

theorem gsupp_a1sDelegateCoreArm {w M N0 : ℕ} {F : AuthKindFuels} (hc : RegimeCtx w M N0 F)
    (hN : 2 ^ 32 ≤ N0) {A : AnsPred SdI}
    {Γ : List SdT} (stE : AtExpr Γ a1s2ShadowStTy) (ρ : Env Γ)
    (core : SdComp Γ fgCoreOutTy)
    (hF : EfW w ρ) (hstF : EwF w stE ρ)
    {Pr : ArTy.denote → Prop} {Pst : a1s2ShadowStTy.denote → Prop}
    {simS : RShp (embedTy fgSimTy)} {stS0 stS1 : RShp (embedTy a1sStTy)}
    (hPut : checkExprWp stS1 100000 0 0 0
      (evalExprR true [] (.cons stS0 (.cons (simS, n0N) .nil))
        (a1sPutSimSigBE (Γ := [embedTy a1sStTy, .prod (embedTy fgSimTy) .nat]) .v0 .v1)) = true)
    (hstS0 : SatR w M N0 stS0 (stE.eval ρ).1)
    (hNone : Pr (.inl ())) (hKeep : Pst (stE.eval ρ))
    (hPost : ∀ s1 aux1, SatR w M N0 stS1 s1 →
      SatR w M N0 (fgAuxShpW nNext) aux1 → Pst (s1, aux1))
    (hCore : ∀ o ∈ gsupp SdI A (wireEval core ρ),
      Pr o.1 ∧ VfW w fgCoreOutTy o ∧
        SatR w M N0 (simS, n0N) o.2.1 ∧
        SatR w M N0 (fgAuxShpW nNext) o.2.2) :
    ∀ o ∈ gsupp SdI A (wireEval (a1sDelegateCoreArm F stE core) ρ),
      Pr o.1 ∧ Pst o.2 := by
  intro o ho
  dsimp only [a1sDelegateCoreArm, wireEval] at ho
  split_ifs at ho
  · rw [mem_gsupp_pure ho]; exact ⟨hNone, hKeep⟩
  · obtain ⟨x, hx, ho⟩ := mem_gsupp_bind ho
    cases mem_gsupp_pure hx
    obtain ⟨y, hy, ho⟩ := mem_gsupp_bind ho
    rw [wireEval_compRename_eq Var.succ core (pullEnv_of_get _ _ _ fun _ _ => rfl)] at hy
    obtain ⟨hPr, hfy, hSimS, hAuxS⟩ := hCore y hy
    let ρ2 : Env (fgCoreOutTy :: .prod a1s2ShadowStTy .unit :: Γ) :=
      .cons y (.cons (stE.eval ρ, ()) ρ)
    have hF2 : EfW w ρ2 := ⟨hfy, ⟨exprFitsW_val w sEnc stE ρ hF hstF, trivial⟩, hF⟩
    have hPutOk := a1sPutSimSigBE_ok_gen hc hN hPut (.fst (.fst .v1)) (.fst (.snd .v0))
      ρ2 hF2 trivial rfl hstS0 trivial rfl hSimS
    rw [mem_gsupp_pure ho]
    exact ⟨hPr, hPost _ _ hPutOk.2.1 hAuxS⟩

end A1sWrappers

/-- Generic 12-arm eliminator for `dispatchAuthQ` invariant under `compRename`. -/
private theorem dispatchAuthQ_elim {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {S : Setup} {sTy out : SdT}
    (Q : ∀ {Γ}, Comp pqAtomicOps I Γ out → Env Γ → Prop)
    (hRen : ∀ {Γ Δ} (ξ : ∀ {a}, Var Γ a → Var Δ a) (c : Comp pqAtomicOps I Γ out) {ρ : Env Δ}
      {ρ0 : Env Γ}, pullEnv ρ (fun ⦃a⦄ => ξ (a := a)) = ρ0 → Q c ρ0 → Q (compRename ξ c) ρ)
    (hL : ∀ {Γ a b} {v : Var Γ (.sum a b)} {l : Comp pqAtomicOps I (a :: Γ) out}
      {r : Comp pqAtomicOps I (b :: Γ) out} {ρ : Env Γ} {x},
      ρ.get v = .inl x → Q l (.cons x ρ) → Q (.caseSum (.var v) l r) ρ)
    (hR : ∀ {Γ a b} {v : Var Γ (.sum a b)} {l : Comp pqAtomicOps I (a :: Γ) out}
      {r : Comp pqAtomicOps I (b :: Γ) out} {ρ : Env Γ} {y},
      ρ.get v = .inr y → Q r (.cons y ρ) → Q (.caseSum (.var v) l r) ρ)
    (a0 a1 : Comp pqAtomicOps I (.nat :: [sTy, AqTy]) out)
    (a2 : Comp pqAtomicOps I (.prod .nat .nat :: [sTy, AqTy]) out)
    (a3 : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: [sTy, AqTy]) out)
    (a4 a5 : Comp pqAtomicOps I (authSendQAtomicTy :: [sTy, AqTy]) out)
    (a6 a7 : Comp pqAtomicOps I (authRecvQAtomicTy :: [sTy, AqTy]) out)
    (a8 : Comp pqAtomicOps I (PB 192 :: [sTy, AqTy]) out)
    (a9 : Comp pqAtomicOps I (.prod (PB 32) (PB 32) :: [sTy, AqTy]) out)
    (a10 : Comp pqAtomicOps I (.unit :: [sTy, AqTy]) out)
    (a11 : Comp pqAtomicOps I (PB 32 :: [sTy, AqTy]) out)
    (s : sTy.denote) (t : AuthQuery S)
    (h0 : ∀ u, t = .initPrin u → Q a0 (.cons u.val (SdQEnv s t)))
    (h1 : ∀ u, t = .corruptIK u → Q a1 (.cons u.val (SdQEnv s t)))
    (h2 : ∀ u j, t = .genSPK u j → Q a2 (.cons (u.val, j.val) (SdQEnv s t)))
    (h3 : ∀ u j o, t = .genOPK u j o → Q a3 (.cons (u.val, (j.val, o.val)) (SdQEnv s t)))
    (h4 : ∀ u i bu m0 m1, t = .sendOPK u i bu m0 m1 →
      Q a4 (.cons (u.val, (i.val, (bundleV bu, (m0, m1)))) (SdQEnv s t)))
    (h5 : ∀ u i bu m0 m1, t = .sendNoOPK u i bu m0 m1 →
      Q a5 (.cons (u.val, (i.val, (bundleV bu, (m0, m1)))) (SdQEnv s t)))
    (h6 : ∀ k j o msg, t = .recvOPK k j o msg →
      Q a6 (.cons (k.val, (j.val, (o.val, preKeyMsgV msg))) (SdQEnv s t)))
    (h7 : ∀ k j l msg, t = .recvNoOPK k j l msg →
      Q a7 (.cons (k.val, (j.val, (l.val, preKeyMsgV msg))) (SdQEnv s t)))
    (h8 : ∀ sec, t = .roQuery sec → Q a8 (.cons sec (SdQEnv s t)))
    (h9 : ∀ rk dh, t = .roRootQuery rk dh → Q a9 (.cons (rk, dh) (SdQEnv s t)))
    (h10 : t = .revealDhSecrets → Q a10 (.cons () (SdQEnv s t)))
    (h11 : ∀ sk, t = .registerKey sk → Q a11 (.cons sk (SdQEnv s t))) :
    Q (dispatchAuthQ .v1 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) (SdQEnv s t) := by
  dsimp only [dispatchAuthQ]
  cases t <;> repeat' (first | apply hR rfl | apply hL rfl)
  · exact h0 _ rfl
  · exact hRen _ _ rfl (h1 _ rfl)
  · exact hRen _ _ rfl (h2 _ _ rfl)
  · exact hRen _ _ rfl (h3 _ _ _ rfl)
  · exact hRen _ _ rfl (h4 _ _ _ _ _ rfl)
  · exact hRen _ _ rfl (h5 _ _ _ _ _ rfl)
  · exact hRen _ _ rfl (h6 _ _ _ _ rfl)
  · exact hRen _ _ rfl (h7 _ _ _ _ rfl)
  · exact hRen _ _ rfl (h8 _ rfl)
  · exact hRen _ _ rfl (h9 _ _ rfl)
  · exact hRen _ _ rfl (h10 rfl)
  · exact hRen _ _ rfl (h11 _ rfl)

/-! ### Lifted-evaluation helpers & send-arm unequal-length rejection -/

theorem wl_letC {Γ : List (Ty pqSig)}
    {t u : Ty pqSig}
    (e : Expr pqxdhOps Γ t)
    (k : Comp pqxdhOps pqGapDhIface (t :: Γ) u)
    (ρ : Env Γ) :
    wireEval (mapComp tlAuthSigDdh (liftGdhComp (Comp.letC e k))) (embedEnv ρ) =
      wireEval (mapComp tlAuthSigDdh (liftGdhComp k)) (embedEnv (.cons (e.eval ρ) ρ)) := by
  simp only [Comp.letC, liftGdhComp, mapComp, wireEval, mapExpr_eval, pure_bind, embedEnv]

theorem wl_ite {Γ : List (Ty pqSig)}
    {u : Ty pqSig}
    (b : Expr pqxdhOps Γ .bool)
    (c d : Comp pqxdhOps pqGapDhIface Γ u)
    (ρ : Env Γ) :
    wireEval (mapComp tlAuthSigDdh (liftGdhComp (Comp.ite b c d))) (embedEnv ρ) =
      if b.eval ρ then wireEval (mapComp tlAuthSigDdh (liftGdhComp c)) (embedEnv ρ)
      else wireEval (mapComp tlAuthSigDdh (liftGdhComp d)) (embedEnv ρ) := by
  simp only [liftGdhComp, mapComp, wireEval, mapExpr_eval]; rfl

theorem wl_ret {Γ : List (Ty pqSig)}
    {u : Ty pqSig}
    (e : Expr pqxdhOps Γ u) (ρ : Env Γ) :
    wireEval (mapComp tlAuthSigDdh (liftGdhComp (Comp.ret (I := pqGapDhIface) e)))
      (embedEnv ρ) = pure (embedVal u (e.eval ρ)) := by
  simp only [liftGdhComp, mapComp, wireEval, mapExpr_eval]

/-- When `m0.length ≠ m1.length`, `fgSend2ShadowCH` returns `aNone` leaving `(sim, saux)` unchanged. -/
theorem fg_mem_gsupp_sendH_neLen {S : Setup} {F : AuthKindFuels} {opk : Bool}
    {A : AnsPred SdI} {pa sim saux u i bu m0 m1}
    (hne : m0.length ≠ m1.length) {v}
    (hv : v ∈ gsupp SdI A
      (wireEval (mapComp tlAuthSigDdh (liftGdhComp (fgSend2ShadowCH S F opk)))
        (.cons (pa, (sim, (saux, (u, (i, (bu, (m0, m1))))))) .nil))) :
    v = (.inl (), (sim, saux)) := by
  let a : (embedTy (.prod a1gParams2Ty (.prod fgSimTy (.prod sessAuxLegTy
      sendQTy)))).denote :=
    (pa, (sim, (saux, (u, (i, (bu, (m0, m1)))))))
  have hDet : wireEval (mapComp tlAuthSigDdh (liftGdhComp (fgSend2ShadowCH S F opk)))
      (embedEnv (.cons (projVal _ a) .nil)) =
      pure (.inl (), (embedVal fgSimTy (projVal fgSimTy sim),
        embedVal sessAuxLegTy (projVal sessAuxLegTy saux))) := by
    simp only [fgSend2ShadowCH, letV, Comp.iteC]
    rw [wl_letC, wl_letC, wl_letC, wl_letC, wl_ite]
    split
    · exact wl_ret _ _
    · rw [wl_ite]
      split
      · exact wl_ret _ _
      · rw [wl_letC, wl_letC, wl_letC, wl_letC, wl_letC, wl_letC, wl_ite]
        have hite : ∀ {α : Type} {c : Prop} [Decidable c] {x y : α}, c → (if c then x else y) = x :=
          fun h => by simp [h]
        rw [hite ?_]
        · exact wl_ret _ _
        · cases opk <;>
            (change (!decide (m0.length = m1.length)) = true
             rw [decide_eq_false hne]; rfl)
  simp only [embedEnv, embedVal_projVal] at hDet
  have hv' : v ∈ gsupp SdI A (pure (.inl (), (sim, saux))) :=
    Eq.mp (congrArg (fun w => v ∈ gsupp SdI A w) hDet) hv
  exact mem_gsupp_pure hv'

theorem nqDisp_sigDdh {S : Setup} {w : ℕ} (hw : 0 < w) {sTy : SdT} {M0 M1 : ℕ}
    (a1 a2 : SdComp [.nat, sTy, AqTy]
      (.prod ArTy sTy))
    (a3 : SdComp [.prod .nat .nat, sTy, AqTy]
      (.prod ArTy sTy))
    (a4 : SdComp [.prod .nat (.prod .nat .nat), sTy, AqTy]
      (.prod ArTy sTy))
    (a5 a6 : SdComp [authSendQAtomicTy, sTy, AqTy]
      (.prod ArTy sTy))
    (a7 a8 : SdComp [authRecvQAtomicTy, sTy, AqTy]
      (.prod ArTy sTy))
    (a9 : SdComp [PB 192, sTy, AqTy]
      (.prod ArTy sTy))
    (a10 : SdComp [.prod (PB 32) (PB 32), sTy, AqTy]
      (.prod ArTy sTy))
    (a11 : SdComp [.unit, sTy, AqTy]
      (.prod ArTy sTy))
    (a12 : SdComp [PB 32, sTy, AqTy]
      (.prod ArTy sTy))
    (s : sTy.denote) (t : AuthQuery S) (hQ : compQFit (I := kiSdJ w hw)
      (SdShReS w hw) SigDdhDomQ
      (reSampC (pqBaseSampFn w hw) (canonAuTruncC tightWidths
        (dispatchAuthQ .v1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)))
      (SdQEnv s t))
    (h1 : a1.queries (fun _ => 1) (fun _ => 0) ≤ M0)
    (h2 : a2.queries (fun _ => 1) (fun _ => 0) ≤ M0)
    (h3 : a3.queries (fun _ => 1) (fun _ => 0) ≤ M0)
    (h4 : a4.queries (fun _ => 1) (fun _ => 0) ≤ M0)
    (h5 : a5.queries (fun _ => 1) (fun _ => 0) ≤ M0)
    (h6 : a6.queries (fun _ => 1) (fun _ => 0) ≤ M0)
    (h7 : a7.queries (fun _ => 1) (fun _ => 0) ≤ M0)
    (h8 : a8.queries (fun _ => 1) (fun _ => 0) ≤ M0)
    (h9 : a9.queries (fun _ => 1) (fun _ => 0) ≤ M1)
    (h10 : a10.queries (fun _ => 1) (fun _ => 0) ≤ M1)
    (h11 : a11.queries (fun _ => 1) (fun _ => 0) ≤ M0)
    (h12 : a12.queries (fun _ => 1) (fun _ => 0) ≤ M0) :
    GuardedQueriesWithin (kiSdJ w hw) (SdShReS w hw) SigDdhDomQ (fun _ => 1)
      (if (authGame S).kind t = 0 then M0 else M1)
      (wireEval (reSampC (pqBaseSampFn w hw) (canonAuTruncC tightWidths
        (dispatchAuthQ .v1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)))
        (SdQEnv s t)) := by
  have hEv {Γ rTy} (arm : SdComp Γ rTy) (ρ : Env Γ) {M : ℕ}
      (hle : arm.queries (fun _ => 1) (fun _ => 0) ≤ M)
      (hq : compQFit (I := kiSdJ w hw) (SdShReS w hw) SigDdhDomQ
        (reSampC (pqBaseSampFn w hw) (canonAuTruncC tightWidths arm)) ρ) :
      GuardedQueriesWithin (kiSdJ w hw) (SdShReS w hw) SigDdhDomQ (fun _ => 1) M
        (wireEval (reSampC (pqBaseSampFn w hw) (canonAuTruncC tightWidths arm)) ρ) :=
    guardedQueriesWithin_of_compQFit_le _ _ _ ρ
      (by rw [reSampC_queries_unit, canonAuTruncC_queries_unit tightWidths]; exact hle) hq
  have hR : ∀ {Γ Δ u} {ξ : ∀ {a}, Var Γ a → Var Δ a} {c : SdComp Γ u}
      {M}, c.queries (fun _ => 1) (fun _ => 0) ≤ M →
      (compRename ξ c).queries (fun _ => 1) (fun _ => 0) ≤ M := fun h =>
    (compRename_queries (fun _ => 1) (fun _ => 0) _ _).le.trans h
  cases t <;> (
    dsimp only [dispatchAuthQ, canonAuTruncC, CanonComp.mapQueryComp, authCodec,
      authQenc, reSampC, wireEval, compQFit, Expr.eval, Env.get,
      Expr.v0, Expr.v1] at hQ ⊢
    refine hEv _ _ ?_ hQ
    first
      | (rw [show (authGame S).kind _ = 0 from rfl]; simp only [↓reduceIte]
         first | exact h1 | exact hR h2 | exact hR h3 | exact hR h4 | exact hR h5 | exact hR h6 |
           exact hR h7 | exact hR h8 | exact hR h11 | exact hR h12)
      | (rw [show (authGame S).kind _ = 1 from rfl]; simp only [Nat.one_ne_zero, ↓reduceIte]
         first | exact hR h9 | exact hR h10))

/-! ## §2b. Direct `pqxdhOps` Evaluators (`PqEvalDirect`) -/

section PqEvalDirect
open _root_.SignalPqxdh.LegacyCosted (PSamp PTag)
open Computational.Proofs.SignalPqxdh.AtomicLift (AtomicIface TagLift embedVar)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeComp (RIfHooks)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeDomain (pqOpEval)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeExpr (popTag)

private def exprLoopCapsPq : ∀ {Γ t}, Expr pqxdhOps Γ t → List ℕ
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => []
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .op _ a
  | _, _, .len a | _, _, .tconst a => exprLoopCapsPq a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .letE a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b =>
      exprLoopCapsPq a ++ exprLoopCapsPq b
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b =>
      exprLoopCapsPq c ++ exprLoopCapsPq a ++ exprLoopCapsPq b
  | _, _, .appendL K a b | _, _, .findB K a b | _, _, .anyB K a b | _, _, .mapB K a b =>
      K :: (exprLoopCapsPq a ++ exprLoopCapsPq b)
  | _, _, .foldrB K l z f => K :: (exprLoopCapsPq l ++ exprLoopCapsPq z ++ exprLoopCapsPq f)

private theorem exprLoopCaps_mapOpExpr {Γ} : (o : pqxdhOps.Op) →
    (e' : Expr pqAtomicOps Γ (embedTy (pqxdhOps.dom o))) →
    exprLoopCaps (Computational.Proofs.SignalPqxdh.AtomicLift.mapOpExpr o e') = exprLoopCaps e'
  | .inl (.lit _ _), _ | .inl (.cat _ _), _ | .inl (.cons _ _), _ | .inl (.widen _ _), _
  | .inl (.takeK _ _), _ | .inl (.take _), _ | .inl (.drop _), _ | .inl (.len _), _
  | .inl (.eq _ _), _ | .inl .varint, _ | .inr (.lit _), _ | .inr .ofNat, _
  | .inr .toNat, _ | .inr .eq, _ => rfl

private theorem exprLoopCaps_mapExpr : ∀ {Γ t} (e : Expr pqxdhOps Γ t),
    exprLoopCaps (mapExpr e) = exprLoopCapsPq e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a =>
      exprLoopCaps_mapExpr a
  | _, _, .op o a => (exprLoopCaps_mapOpExpr o (mapExpr a)).trans (exprLoopCaps_mapExpr a)
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .letE a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b => by
      simp only [mapExpr, exprLoopCaps, exprLoopCapsPq, exprLoopCaps_mapExpr a, exprLoopCaps_mapExpr b]
  | _, _, .appendL _ a b | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b => by
      simp only [mapExpr, exprLoopCaps, exprLoopCapsPq, exprLoopCaps_mapExpr a, exprLoopCaps_mapExpr b]
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b
  | _, _, .foldrB _ c a b => by
      simp only [mapExpr, exprLoopCaps, exprLoopCapsPq, exprLoopCaps_mapExpr c,
        exprLoopCaps_mapExpr a, exprLoopCaps_mapExpr b]

private def compLoopCapsPq {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} :
    ∀ {Γ t}, Comp pqxdhOps I Γ t → List ℕ
  | _, _, .ret e | _, _, .query _ e => exprLoopCapsPq e
  | _, _, .sample _ _ => []
  | _, _, .bind c k => compLoopCapsPq c ++ compLoopCapsPq k
  | _, _, .ite e c d | _, _, .caseOpt e c d | _, _, .caseSum e c d =>
      exprLoopCapsPq e ++ compLoopCapsPq c ++ compLoopCapsPq d
  | _, _, .iter K e bd | _, _, .findM K e bd | _, _, .anyM K e bd | _, _, .mapM K e bd =>
      K :: (exprLoopCapsPq e ++ compLoopCapsPq bd)
  | _, _, .consumeFirstM K l p mk => K :: (exprLoopCapsPq l ++ compLoopCapsPq p ++ exprLoopCapsPq mk)
  | _, _, .foldM K l z f => K :: (exprLoopCapsPq l ++ exprLoopCapsPq z ++ compLoopCapsPq f)

private theorem compLoopCaps_liftGdh : ∀ {Γ t} (c : Comp pqxdhOps pqGapDhIface Γ t),
    compLoopCapsPq (liftGdhComp c) = compLoopCapsPq c
  | _, _, .ret _ | _, _, .sample _ _ => rfl
  | _, _, .query g _ => by rcases g with _ | ⟨⟩ <;> rfl
  | _, _, .bind c k => by simp only [liftGdhComp, compLoopCapsPq, compLoopCaps_liftGdh c, compLoopCaps_liftGdh k]
  | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d => by
      simp only [liftGdhComp, compLoopCapsPq, compLoopCaps_liftGdh c, compLoopCaps_liftGdh d]
  | _, _, .iter _ _ bd | _, _, .findM _ _ bd | _, _, .anyM _ _ bd | _, _, .mapM _ _ bd => by
      simp only [liftGdhComp, compLoopCapsPq, compLoopCaps_liftGdh bd]
  | _, _, .consumeFirstM _ _ p _ => by simp only [liftGdhComp, compLoopCapsPq, compLoopCaps_liftGdh p]
  | _, _, .foldM _ _ _ f => by simp only [liftGdhComp, compLoopCapsPq, compLoopCaps_liftGdh f]

private theorem compLoopCaps_mapCs : ∀ {Γ t} (c : Comp pqxdhOps pqSigAndDdhIface Γ t),
    compLoopCaps SdI (mapComp tlAuthSigDdh c) = compLoopCapsPq c
  | _, _, .ret e => exprLoopCaps_mapExpr e
  | _, _, .sample s _ => by cases s <;> rfl
  | _, _, .query g e => by
      rcases g with t | (m | ⟨⟩)
      · cases t <;> exact exprLoopCaps_mapExpr e
      · exact exprLoopCaps_mapExpr e
      · exact exprLoopCaps_mapExpr e
  | _, _, .bind c k => by simp only [mapComp, compLoopCaps, compLoopCapsPq, compLoopCaps_mapCs c, compLoopCaps_mapCs k]
  | _, _, .ite e c d | _, _, .caseOpt e c d | _, _, .caseSum e c d => by
      simp only [mapComp, compLoopCaps, compLoopCapsPq, exprLoopCaps_mapExpr e, compLoopCaps_mapCs c, compLoopCaps_mapCs d]
  | _, _, .iter _ e bd | _, _, .findM _ e bd | _, _, .anyM _ e bd | _, _, .mapM _ e bd => by
      simp only [mapComp, compLoopCaps, compLoopCapsPq, exprLoopCaps_mapExpr e, compLoopCaps_mapCs bd]
  | _, _, .consumeFirstM _ l p mk => by
      simp only [mapComp, compLoopCaps, compLoopCapsPq, exprLoopCaps_mapExpr l, compLoopCaps_mapCs p, exprLoopCaps_mapExpr mk]
  | _, _, .foldM _ l z f => by
      simp only [mapComp, compLoopCaps, compLoopCapsPq, exprLoopCaps_mapExpr l, exprLoopCaps_mapExpr z, compLoopCaps_mapCs f]

private theorem compLoopCaps_mapGdh {Γ t} (c : Comp pqxdhOps pqGapDhIface Γ t) :
    compLoopCaps SdI (mapComp tlAuthSigDdh (liftGdhComp c)) = compLoopCapsPq c :=
  (compLoopCaps_mapCs (liftGdhComp c)).trans (compLoopCaps_liftGdh c)

private def exprLitsLeBPq (B : ℕ) : ∀ {Γ t}, Expr pqxdhOps Γ t → Bool
  | _, _, .nat n => decide (n ≤ B)
  | _, _, .mulK k a => decide (k ≤ 1024) && exprLitsLeBPq B a
  | _, _, .divK k a | _, _, .modK k a => decide (k ≤ B) && exprLitsLeBPq B a
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .none | _, _, .nil => true
  | _, _, .not a | _, _, .some a | _, _, .inl a | _, _, .inr a | _, _, .fst a | _, _, .snd a
  | _, _, .len a | _, _, .op _ a | _, _, .tconst a => exprLitsLeBPq B a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .letE a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b
  | _, _, .appendL _ a b | _, _, .findB _ a b | _, _, .anyB _ a b
  | _, _, .mapB _ a b => exprLitsLeBPq B a && exprLitsLeBPq B b
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b
  | _, _, .foldrB _ c a b => exprLitsLeBPq B c && exprLitsLeBPq B a && exprLitsLeBPq B b

private theorem exprLitsLeB_mapOpExpr (B : ℕ) {Γ} : (o : pqxdhOps.Op) →
    (e' : Expr pqAtomicOps Γ (embedTy (pqxdhOps.dom o))) →
    exprLitsLeB B (Computational.Proofs.SignalPqxdh.AtomicLift.mapOpExpr o e') = exprLitsLeB B e'
  | .inl (.lit _ _), _ | .inl (.cat _ _), _ | .inl (.cons _ _), _ | .inl (.widen _ _), _
  | .inl (.takeK _ _), _ | .inl (.take _), _ | .inl (.drop _), _ | .inl (.len _), _
  | .inl (.eq _ _), _ | .inl .varint, _ | .inr (.lit _), _ | .inr .ofNat, _
  | .inr .toNat, _ | .inr .eq, _ => rfl

private theorem exprLitsLeB_mapExpr (B : ℕ) : ∀ {Γ t} (e : Expr pqxdhOps Γ t),
    exprLitsLeB B (mapExpr e) = exprLitsLeBPq B e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .not a | _, _, .some a | _, _, .inl a | _, _, .inr a | _, _, .fst a | _, _, .snd a
  | _, _, .len a | _, _, .tconst a => exprLitsLeB_mapExpr B a
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a => by
      simp only [mapExpr, exprLitsLeB, exprLitsLeBPq, exprLitsLeB_mapExpr B a]
  | _, _, .op o a => (exprLitsLeB_mapOpExpr B o (mapExpr a)).trans (exprLitsLeB_mapExpr B a)
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .letE a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b
  | _, _, .appendL _ a b | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b => by
      simp only [mapExpr, exprLitsLeB, exprLitsLeBPq, exprLitsLeB_mapExpr B a, exprLitsLeB_mapExpr B b]
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b
  | _, _, .foldrB _ c a b => by
      simp only [mapExpr, exprLitsLeB, exprLitsLeBPq, exprLitsLeB_mapExpr B c,
        exprLitsLeB_mapExpr B a, exprLitsLeB_mapExpr B b]

private def psampLitsLeB (B : ℕ) : PSamp → Bool
  | .index n => decide (n ≤ B)
  | _ => true

private def compLitsLeBPq {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    (smpOk : I.smp.Samp → Bool) (B : ℕ) : ∀ {Γ t}, Comp pqxdhOps I Γ t → Bool
  | _, _, .ret e | _, _, .query _ e => exprLitsLeBPq B e
  | _, _, .sample s _ => smpOk s
  | _, _, .bind c k => compLitsLeBPq smpOk B c && compLitsLeBPq smpOk B k
  | _, _, .ite e c d | _, _, .caseOpt e c d | _, _, .caseSum e c d =>
      exprLitsLeBPq B e && compLitsLeBPq smpOk B c && compLitsLeBPq smpOk B d
  | _, _, .iter _ e bd | _, _, .findM _ e bd | _, _, .anyM _ e bd | _, _, .mapM _ e bd =>
      exprLitsLeBPq B e && compLitsLeBPq smpOk B bd
  | _, _, .consumeFirstM _ l p mk => exprLitsLeBPq B l && compLitsLeBPq smpOk B p && exprLitsLeBPq B mk
  | _, _, .foldM _ l z f => exprLitsLeBPq B l && exprLitsLeBPq B z && compLitsLeBPq smpOk B f

private theorem compLitsLeBPq_liftGdh (B : ℕ) : ∀ {Γ t} (c : Comp pqxdhOps pqGapDhIface Γ t),
    compLitsLeBPq (psampLitsLeB B) B (liftGdhComp c) = compLitsLeBPq (psampLitsLeB B) B c
  | _, _, .ret _ | _, _, .sample _ _ => rfl
  | _, _, .query g _ => by rcases g with _ | ⟨⟩ <;> rfl
  | _, _, .bind c k => by
      simp only [liftGdhComp, compLitsLeBPq, compLitsLeBPq_liftGdh B c, compLitsLeBPq_liftGdh B k]
  | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d => by
      simp only [liftGdhComp, compLitsLeBPq, compLitsLeBPq_liftGdh B c, compLitsLeBPq_liftGdh B d]
  | _, _, .iter _ _ bd | _, _, .findM _ _ bd | _, _, .anyM _ _ bd | _, _, .mapM _ _ bd => by
      simp only [liftGdhComp, compLitsLeBPq, compLitsLeBPq_liftGdh B bd]
  | _, _, .consumeFirstM _ _ p _ => by simp only [liftGdhComp, compLitsLeBPq, compLitsLeBPq_liftGdh B p]
  | _, _, .foldM _ _ _ f => by simp only [liftGdhComp, compLitsLeBPq, compLitsLeBPq_liftGdh B f]

private theorem compLitsLeBI_mapCs (B : ℕ) : ∀ {Γ t} (c : Comp pqxdhOps pqSigAndDdhIface Γ t),
    compLitsLeBI SdI rfl B (mapComp tlAuthSigDdh c) = compLitsLeBPq (psampLitsLeB B) B c
  | _, _, .ret e => exprLitsLeB_mapExpr B e
  | _, _, .sample s _ => by cases s with | index n => exact Bool.and_true (decide (n ≤ B)) | _ => rfl
  | _, _, .query g e => by
      rcases g with t | (m | ⟨⟩)
      · cases t <;> exact exprLitsLeB_mapExpr B e
      · exact exprLitsLeB_mapExpr B e
      · exact exprLitsLeB_mapExpr B e
  | _, _, .bind c k => by
      simp only [mapComp, compLitsLeBI, compLitsLeBPq, compLitsLeBI_mapCs B c, compLitsLeBI_mapCs B k]
  | _, _, .ite e c d | _, _, .caseOpt e c d | _, _, .caseSum e c d => by
      simp only [mapComp, compLitsLeBI, compLitsLeBPq, exprLitsLeB_mapExpr B e,
        compLitsLeBI_mapCs B c, compLitsLeBI_mapCs B d]
  | _, _, .iter _ e bd | _, _, .findM _ e bd | _, _, .anyM _ e bd | _, _, .mapM _ e bd => by
      simp only [mapComp, compLitsLeBI, compLitsLeBPq, exprLitsLeB_mapExpr B e, compLitsLeBI_mapCs B bd]
  | _, _, .consumeFirstM _ l p mk => by
      simp only [mapComp, compLitsLeBI, compLitsLeBPq, exprLitsLeB_mapExpr B l,
        compLitsLeBI_mapCs B p, exprLitsLeB_mapExpr B mk]
  | _, _, .foldM _ l z f => by
      simp only [mapComp, compLitsLeBI, compLitsLeBPq, exprLitsLeB_mapExpr B l,
        exprLitsLeB_mapExpr B z, compLitsLeBI_mapCs B f]

private theorem compLitsLeBI_mapGdh (B : ℕ) {Γ t} (c : Comp pqxdhOps pqGapDhIface Γ t) :
    compLitsLeBI SdI rfl B (mapComp tlAuthSigDdh (liftGdhComp c)) = compLitsLeBPq (psampLitsLeB B) B c :=
  (compLitsLeBI_mapCs B (liftGdhComp c)).trans (compLitsLeBPq_liftGdh B c)

private inductive REnvP : List (Ty pqSig) → Type
  | nil : REnvP []
  | cons {t Γ} : RShp (embedTy t) → REnvP Γ → REnvP (t :: Γ)

private def REnvP.get : ∀ {Γ t}, REnvP Γ → Var Γ t → RShp (embedTy t)
  | _, _, .cons a _, .zero => a
  | _, _, .cons _ ε, .succ v => ε.get v

private def REnvP.toREnv : ∀ {Γ}, REnvP Γ → REnv (embedCtx Γ)
  | _, .nil => .nil
  | _, .cons a ε => .cons a ε.toREnv

private def REnvP.noI : ∀ {Γ}, REnvP Γ → Bool
  | _, .nil => true
  | t :: _, .cons a ε => RShp.le (embedTy t) a (RShp.collapseI (.const 0) (embedTy t) a) && ε.noI

private theorem REnvP.get_toREnv : ∀ {Γ t} (ε : REnvP Γ) (v : Var Γ t),
    ε.toREnv.get (embedVar v) = ε.get v
  | _, _, .cons _ _, .zero => rfl
  | _, _, .cons _ ε, .succ v => REnvP.get_toREnv ε v

private theorem REnvP.noI_toREnv : ∀ {Γ} (ε : REnvP Γ), ε.toREnv.noI = ε.noI
  | _, .nil => rfl
  | _ :: _, .cons a ε => by simp only [REnvP.toREnv, REnv.noI, REnvP.noI, REnvP.noI_toREnv ε]

private def evalPqOp (o : pqxdhOps.Op) (sa : RShp (embedTy (pqxdhOps.dom o))) :
    Option (RShp (embedTy (pqxdhOps.cod o)) × WorkP) :=
  match o with
  | .inl (.lit w v) => pqOpEval (.pbytesLit w v) sa
  | .inl (.cat m n) => pqOpEval (.pbytesCat m n) sa
  | .inl (.cons b w) => pqOpEval (.pbytesCons b w) sa
  | .inl (.widen w d) => pqOpEval (.pbytesWiden w d) sa
  | .inl (.takeK w k) => pqOpEval (.pbytesTakeK w k) sa
  | .inl (.take w) => pqOpEval (.pbytesTake w) sa
  | .inl (.drop w) => pqOpEval (.pbytesDrop w) sa
  | .inl (.len w) => pqOpEval (.pbytesLen w) sa
  | .inl (.eq m n) => pqOpEval (.pbytesEq m n) sa
  | .inl .varint => pqOpEval .pbVarint sa
  | .inr (.lit k) => pqOpEval (.pu32Lit k) sa
  | .inr .ofNat => pqOpEval .pu32OfNat sa
  | .inr .toNat => pqOpEval .pu32ToNat sa
  | .inr .eq => pqOpEval .pu32Eq sa

private def evalExprRPq (litNat : Bool := true) : ∀ {Γ t}, List FuelTag → REnvP Γ →
    Expr pqxdhOps Γ t → Option (RShp (embedTy t) × WorkP × List FuelTag)
  | _, _, ts, ε, .var v => some (ε.get v, WorkP.zero, ts)
  | _, _, ts, _, .unit => some ((), WorkP.zero, ts)
  | _, _, ts, _, .bool b => some (BoolAbs.ofBool b, WorkP.zero, ts)
  | _, _, ts, _, .nat k =>
      some (if litNat then (if k ≤ 1024 then NatB.const k else NatB.ofN) else NatB.ofN, WorkP.zero, ts)
  | _, _, ts, ε, .add a b => do
      let (sa, wa, ts1) ← evalExprRPq litNat ts ε a
      let (sb, wb, ts2) ← evalExprRPq litNat ts1 ε b
      let s := sa.add sb
      if s.fitsOk then some (s, wa.add wb, ts2) else none
  | _, _, ts, ε, .sub a b => do
      let (sa, wa, ts1) ← evalExprRPq litNat ts ε a
      let (_, wb, ts2) ← evalExprRPq litNat ts1 ε b
      some (sa, wa.add wb, ts2)
  | _, _, ts, ε, .mulK _ a => do
      let (sa, wa, ts1) ← evalExprRPq litNat ts ε a
      let s := sa.smul 1024
      if s.fitsOk then some (s, wa, ts1) else none
  | _, _, ts, ε, .divK _ a | _, _, ts, ε, .modK _ a => evalExprRPq litNat ts ε a
  | _, .tbl t, ts, ε, .tconst a => evalExprRPq (t := t) litNat ts ε a
  | _, _, ts, ε, .lt a b | _, _, ts, ε, .eqN a b => do
      let (_, wa, ts1) ← evalExprRPq litNat ts ε a
      let (_, wb, ts2) ← evalExprRPq litNat ts1 ε b
      some (.top, wa.add wb, ts2)
  | _, _, ts, ε, .not a => do
      let (sa, wa, ts1) ← evalExprRPq litNat ts ε a; some (BoolAbs.not sa, wa, ts1)
  | _, _, ts, ε, .and a b => do
      let (sa, wa, ts1) ← evalExprRPq litNat ts ε a
      let (sb, wb, ts2) ← evalExprRPq litNat ts1 ε b
      some (BoolAbs.and sa sb, wa.add wb, ts2)
  | _, _, ts, ε, .ite c a b => do
      let (sc, wc, ts1) ← evalExprRPq litNat ts ε c
      let (sa, wa, ts2) ← evalExprRPq litNat ts1 ε a
      let (sb, wb, ts3) ← evalExprRPq litNat ts2 ε b
      match sc with
      | BoolAbs.bot => some (RShp.bot _, wc, ts3)
      | _ => some (RShp.join _ sa sb, wc.add (wa.join wb), ts3)
  | _, _, ts, ε, .pair a b => do
      let (sa, wa, ts1) ← evalExprRPq litNat ts ε a
      let (sb, wb, ts2) ← evalExprRPq litNat ts1 ε b
      some ((sa, sb), wa.add wb, ts2)
  | _, _, ts, ε, .fst a => do
      let (sa, wa, ts1) ← evalExprRPq litNat ts ε a; some (sa.1, wa, ts1)
  | _, _, ts, ε, .snd a => do
      let (sa, wa, ts1) ← evalExprRPq litNat ts ε a; some (sa.2, wa, ts1)
  | _, _, ts, ε, .inl a => do
      let (sa, wa, ts1) ← evalExprRPq litNat ts ε a; some ((.inl, sa, RShp.bot _), wa, ts1)
  | _, _, ts, ε, .inr a => do
      let (sa, wa, ts1) ← evalExprRPq litNat ts ε a; some ((.inr, RShp.bot _, sa), wa, ts1)
  | _, _, ts, _, .none => some ((.none, RShp.bot _), WorkP.zero, ts)
  | _, _, ts, ε, .some a => do
      let (sa, wa, ts1) ← evalExprRPq litNat ts ε a; some ((.some, sa), wa, ts1)
  | _, _, ts, ε, .caseOpt e n s => do
      let ((tg, ae), we, ts1) ← evalExprRPq litNat ts ε e
      let (sn, wn, ts2) ← evalExprRPq litNat ts1 ε n
      let (ss, ws, ts3) ← evalExprRPq litNat ts2 (.cons ae ε) s
      match tg with
      | .bot => some (RShp.bot _, we, ts3)
      | .none => some (sn, we.add wn, ts3)
      | .some => some (ss, we.add ws, ts3)
      | .any => some (RShp.join _ sn ss, we.add (wn.join ws), ts3)
  | _, _, ts, ε, .caseSum e l r => do
      let ((tg, al, ar), we, ts1) ← evalExprRPq litNat ts ε e
      let (sl, wl, ts2) ← evalExprRPq litNat ts1 (.cons al ε) l
      let (sr, wr, ts3) ← evalExprRPq litNat ts2 (.cons ar ε) r
      match tg with
      | .bot => some (RShp.bot _, we, ts3)
      | .inl => some (sl, we.add wl, ts3)
      | .inr => some (sr, we.add wr, ts3)
      | .any => some (RShp.join _ sl sr, we.add (wl.join wr), ts3)
  | _, _, ts, ε, .letE a b => do
      let (sa, wa, ts1) ← evalExprRPq litNat ts ε a
      let (sb, wb, ts2) ← evalExprRPq litNat ts1 (.cons sa ε) b
      some (sb, wa.add wb, ts2)
  | _, _, ts, ε, .op o a => do
      let (sa, wa, ts1) ← evalExprRPq litNat ts ε a
      let (s', wo) ← evalPqOp o sa
      some (s', wa.add wo, ts1)
  | _, _, ts, _, .nil => some ((NatB.const 0, RShp.bot _), WorkP.zero, ts)
  | _, _, ts, ε, .cons x l => do
      let (sx, wx, ts1) ← evalExprRPq litNat ts ε x
      let ((ll, sl), wl, ts2) ← evalExprRPq litNat ts1 ε l
      let ll' := ll.add (NatB.const 1)
      if ll'.fitsOk then some ((ll', RShp.join _ sx sl), wx.add wl, ts2) else none
  | _, _, ts, ε, .len l => do
      let ((ll, _), wl, ts1) ← evalExprRPq litNat ts ε l; some (ll, wl, ts1)
  | _, _, ts, ε, .take n l => do
      let (_, wn, ts1) ← evalExprRPq litNat ts ε n
      let ((ll, sl), wl, ts2) ← evalExprRPq litNat ts1 ε l
      some ((ll, sl), wn.add wl, ts2)
  | _, _, ts, ε, .appendL _ a b => do
      let (tg, ts0) ← popTag ts
      let ((_, sa), wa, ts1) ← evalExprRPq litNat ts0 ε a
      let ((_, sb), wb, ts2) ← evalExprRPq litNat ts1 ε b
      some ((tg.toNatB, RShp.join _ sa sb), wa.add wb, ts2)
  | _, _, ts, ε, .findB _ l p => do
      let (tg, ts0) ← popTag ts
      let ((_, sl), wl, ts1) ← evalExprRPq litNat ts0 ε l
      let (_, wp, ts2) ← evalExprRPq litNat ts1 (.cons sl ε) p
      let wt ← WorkP.mulTag tg wp
      some ((.any, sl), wl.add wt, ts2)
  | _, _, ts, ε, .anyB _ l p => do
      let (tg, ts0) ← popTag ts
      let ((_, sl), wl, ts1) ← evalExprRPq litNat ts0 ε l
      let (_, wp, ts2) ← evalExprRPq litNat ts1 (.cons sl ε) p
      let wt ← WorkP.mulTag tg wp
      some (.top, wl.add wt, ts2)
  | _, _, ts, ε, .mapB _ l f => do
      let (tg, ts0) ← popTag ts
      let ((ll, sl), wl, ts1) ← evalExprRPq litNat ts0 ε l
      let (sf, wf, ts2) ← evalExprRPq litNat ts1 (.cons sl ε) f
      let wt ← WorkP.mulTag tg wf
      some ((ll, sf), wl.add wt, ts2)
  | _, _, ts, ε, .foldrB _ l z f => do
      let (tg, ts0) ← popTag ts
      let ((_, sl), wl, ts1) ← evalExprRPq litNat ts0 ε l
      let (sz, wz, ts2) ← evalExprRPq litNat ts1 ε z
      let (sf1, wf1, ts3) ← evalExprRPq litNat ts2 (.cons sl (.cons sz ε)) f
      if RShp.le _ sf1 sz then
        let wt ← WorkP.mulTag tg wf1; some (sz, (wl.add wz).add wt, ts3)
      else
        let inv0 := RShp.join _ sz sf1
        let (sf2, wf2, _) ← evalExprRPq litNat ts2 (.cons sl (.cons inv0 ε)) f
        if RShp.le _ sf2 inv0 then
          let wt ← WorkP.mulTag tg wf2; some (inv0, (wl.add wz).add wt, ts3)
        else if (REnvP.cons sl ε).noI then
          let invI := RShp.bumpDiff _ sf2 inv0
          let (sf3, wf3, _) ← evalExprRPq litNat ts2 (.cons sl (.cons invI ε)) f
          if RShp.leStep _ sf3 invI then
            let wt ← WorkP.mulTag tg wf3
            some (RShp.collapseI tg _ invI, (wl.add wz).add wt, ts3)
          else none
        else none
  | _, _, ts, ε, .tget m i => do
      let (sm, wm, ts1) ← evalExprRPq litNat ts ε m
      let (_, wi, ts2) ← evalExprRPq litNat ts1 ε i
      some (sm, wm.add wi, ts2)
  | _, _, ts, ε, .tset m i v => do
      let (sm, wm, ts1) ← evalExprRPq litNat ts ε m
      let (_, wi, ts2) ← evalExprRPq litNat ts1 ε i
      let (sv, wv, ts3) ← evalExprRPq litNat ts2 ε v
      some (RShp.join _ sm sv, (wm.add wi).add wv, ts3)

private theorem evalExprR_mapOpExpr (litNat : Bool) {Γ} (ts : List FuelTag) (ε : REnv Γ) :
    (o : pqxdhOps.Op) → (e' : Expr pqAtomicOps Γ (embedTy (pqxdhOps.dom o))) →
    evalExprR litNat ts ε (Computational.Proofs.SignalPqxdh.AtomicLift.mapOpExpr o e') =
      (do let (sa, wa, ts1) ← evalExprR litNat ts ε e'
          let (s', wo) ← evalPqOp o sa; some (s', wa.add wo, ts1))
  | .inl (.lit _ _), _ | .inl (.cat _ _), _ | .inl (.cons _ _), _ | .inl (.widen _ _), _
  | .inl (.takeK _ _), _ | .inl (.take _), _ | .inl (.drop _), _ | .inl (.len _), _
  | .inl (.eq _ _), _ | .inl .varint, _ | .inr (.lit _), _ | .inr .ofNat, _
  | .inr .toNat, _ | .inr .eq, _ => rfl

private theorem evalExprR_mapExpr (litNat : Bool) : ∀ {Γ t} (ts : List FuelTag) (ε : REnvP Γ)
    (e : Expr pqxdhOps Γ t),
    evalExprR litNat ts ε.toREnv (mapExpr e) = evalExprRPq litNat ts ε e
  | _, _, ts, ε, .var v => by simp only [mapExpr, evalExprR, evalExprRPq, REnvP.get_toREnv]
  | _, _, _, _, .unit | _, _, _, _, .bool _ | _, _, _, _, .nat _
  | _, _, _, _, .none | _, _, _, _, .nil => rfl
  | _, _, ts, ε, .divK _ a | _, _, ts, ε, .modK _ a | _, _, ts, ε, .tconst a =>
      evalExprR_mapExpr litNat ts ε a
  | _, _, ts, ε, .mulK _ a | _, _, ts, ε, .not a | _, _, ts, ε, .fst a | _, _, ts, ε, .snd a
  | _, _, ts, ε, .inl a | _, _, ts, ε, .inr a | _, _, ts, ε, .some a | _, _, ts, ε, .len a => by
      simp only [mapExpr, evalExprR, evalExprRPq, evalExprR_mapExpr litNat ts ε a]
  | _, _, ts, ε, .op o a => by
      rw [mapExpr, evalExprR_mapOpExpr, evalExprR_mapExpr litNat ts ε a]; rfl
  | _, _, ts, ε, .add a b | _, _, ts, ε, .sub a b | _, _, ts, ε, .lt a b | _, _, ts, ε, .eqN a b
  | _, _, ts, ε, .and a b | _, _, ts, ε, .pair a b | _, _, ts, ε, .cons a b | _, _, ts, ε, .take a b
  | _, _, ts, ε, .tget a b => by
      simp only [mapExpr, evalExprR, evalExprRPq, evalExprR_mapExpr litNat ts ε a]
      cases evalExprRPq litNat ts ε a with
      | none => rfl
      | some p => simp only [bind, Option.bind_some, evalExprR_mapExpr litNat _ ε b]
  | _, _, ts, ε, .letE a b => by
      dsimp only [mapExpr, evalExprR, evalExprRPq, bind, Option.bind]
      rw [evalExprR_mapExpr litNat ts ε a]
      cases evalExprRPq litNat ts ε a with
      | none => rfl
      | some p =>
          rcases p with ⟨sa, wa, ts1⟩
          dsimp only [Option.bind]
          rw [show REnv.cons sa ε.toREnv = (REnvP.cons sa ε).toREnv from rfl,
            evalExprR_mapExpr litNat ts1 (.cons sa ε) b]
  | _, _, ts, ε, .ite c a b => by
      dsimp only [mapExpr, evalExprR, evalExprRPq, bind, Option.bind]
      rw [evalExprR_mapExpr litNat ts ε c]
      cases evalExprRPq litNat ts ε c with
      | none => rfl
      | some p =>
          rcases p with ⟨sc, wc, ts1⟩
          dsimp only [Option.bind]
          rw [evalExprR_mapExpr litNat ts1 ε a]
          cases evalExprRPq litNat ts1 ε a with
          | none => rfl
          | some q =>
              rcases q with ⟨sa, wa, ts2⟩
              dsimp only [Option.bind]
              rw [evalExprR_mapExpr litNat ts2 ε b]
              cases sc <;> rfl
  | _, _, ts, ε, .tset c a b => by
      dsimp only [mapExpr, evalExprR, evalExprRPq, bind, Option.bind]
      rw [evalExprR_mapExpr litNat ts ε c]
      cases evalExprRPq litNat ts ε c with
      | none => rfl
      | some p =>
          rcases p with ⟨sc, wc, ts1⟩
          dsimp only [Option.bind]
          rw [evalExprR_mapExpr litNat ts1 ε a]
          cases evalExprRPq litNat ts1 ε a with
          | none => rfl
          | some q =>
              rcases q with ⟨sa, wa, ts2⟩
              dsimp only [Option.bind]
              rw [evalExprR_mapExpr litNat ts2 ε b]
  | _, _, ts, ε, .caseOpt e n s => by
      dsimp only [mapExpr, evalExprR, evalExprRPq, bind, Option.bind]
      rw [evalExprR_mapExpr litNat ts ε e]
      cases evalExprRPq litNat ts ε e with
      | none => rfl
      | some p =>
          rcases p with ⟨⟨tg, ae⟩, we, ts1⟩
          dsimp only [Option.bind]
          rw [evalExprR_mapExpr litNat ts1 ε n]
          cases evalExprRPq litNat ts1 ε n with
          | none => rfl
          | some q =>
              rcases q with ⟨sn, wn, ts2⟩
              dsimp only [Option.bind]
              rw [show REnv.cons ae ε.toREnv = (REnvP.cons ae ε).toREnv from rfl,
                evalExprR_mapExpr litNat ts2 (.cons ae ε) s]
              cases tg <;> rfl
  | _, _, ts, ε, .caseSum e l r => by
      dsimp only [mapExpr, evalExprR, evalExprRPq, bind, Option.bind]
      rw [evalExprR_mapExpr litNat ts ε e]
      cases evalExprRPq litNat ts ε e with
      | none => rfl
      | some p =>
          rcases p with ⟨⟨tg, al, ar⟩, we, ts1⟩
          dsimp only [Option.bind]
          rw [show REnv.cons al ε.toREnv = (REnvP.cons al ε).toREnv from rfl,
            evalExprR_mapExpr litNat ts1 (.cons al ε) l]
          cases evalExprRPq litNat ts1 (.cons al ε) l with
          | none => rfl
          | some q =>
              rcases q with ⟨sl, wl, ts2⟩
              dsimp only [Option.bind]
              rw [show REnv.cons ar ε.toREnv = (REnvP.cons ar ε).toREnv from rfl,
                evalExprR_mapExpr litNat ts2 (.cons ar ε) r]
              cases tg <;> rfl
  | _, _, ts, ε, .appendL _ a b => by
      dsimp only [mapExpr, evalExprR, evalExprRPq, bind, Option.bind]
      cases popTag ts with
      | none => rfl
      | some p =>
          rcases p with ⟨tg, ts0⟩
          dsimp only [Option.bind]
          rw [evalExprR_mapExpr litNat ts0 ε a]
          cases evalExprRPq litNat ts0 ε a with
          | none => rfl
          | some q =>
              rcases q with ⟨⟨la, sa⟩, wa, ts1⟩
              dsimp only [Option.bind]
              rw [evalExprR_mapExpr litNat ts1 ε b]
  | _, _, ts, ε, .findB _ l p | _, _, ts, ε, .anyB _ l p | _, _, ts, ε, .mapB _ l p => by
      dsimp only [mapExpr, evalExprR, evalExprRPq, bind, Option.bind]
      cases popTag ts with
      | none => rfl
      | some pt =>
          rcases pt with ⟨tg, ts0⟩
          dsimp only [Option.bind]
          rw [evalExprR_mapExpr litNat ts0 ε l]
          cases evalExprRPq litNat ts0 ε l with
          | none => rfl
          | some pl =>
              rcases pl with ⟨⟨ll, sl⟩, wl, ts1⟩
              dsimp only [Option.bind]
              rw [show REnv.cons sl ε.toREnv = (REnvP.cons sl ε).toREnv from rfl,
                evalExprR_mapExpr litNat ts1 (.cons sl ε) p]
  | _, _, ts, ε, .foldrB _ l z f => by
      dsimp only [mapExpr, evalExprR, evalExprRPq, bind, Option.bind]
      cases popTag ts with
      | none => rfl
      | some pt =>
          rcases pt with ⟨tg, ts0⟩
          dsimp only [Option.bind]
          rw [evalExprR_mapExpr litNat ts0 ε l]
          cases evalExprRPq litNat ts0 ε l with
          | none => rfl
          | some pl =>
              rcases pl with ⟨⟨ll, sl⟩, wl, ts1⟩
              dsimp only [Option.bind]
              rw [evalExprR_mapExpr litNat ts1 ε z]
              cases evalExprRPq litNat ts1 ε z with
              | none => rfl
              | some pz =>
                  rcases pz with ⟨sz, wz, ts2⟩
                  dsimp only [Option.bind]
                  have hF : ∀ x, evalExprR litNat ts2 (.cons sl (.cons x ε.toREnv)) (mapExpr f) =
                      evalExprRPq litNat ts2 (.cons sl (.cons x ε)) f := fun x =>
                    evalExprR_mapExpr litNat ts2 (.cons sl (.cons x ε)) f
                  rw [hF sz]
                  cases evalExprRPq litNat ts2 (.cons sl (.cons sz ε)) f with
                  | none => rfl
                  | some pf1 =>
                      rcases pf1 with ⟨sf1, wf1, ts3⟩
                      dsimp only [Option.bind]
                      by_cases h1 : RShp.le _ sf1 sz = true
                      · simp only [h1, ↓reduceIte]
                      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
                        rw [hF (RShp.join _ sz sf1)]
                        cases evalExprRPq litNat ts2 (.cons sl (.cons (RShp.join _ sz sf1) ε)) f with
                        | none => rfl
                        | some pf2 =>
                            rcases pf2 with ⟨sf2, wf2, ts4⟩
                            dsimp only [Option.bind]
                            by_cases h2 : RShp.le _ sf2 (RShp.join _ sz sf1) = true
                            · simp only [h2, ↓reduceIte]
                            · simp only [h2, Bool.false_eq_true, ↓reduceIte]
                              rw [show (REnv.cons sl ε.toREnv).noI = (REnvP.cons sl ε).noI from
                                REnvP.noI_toREnv (.cons sl ε)]
                              cases (REnvP.cons sl ε).noI with
                              | false => rfl
                              | true =>
                                  simp only [↓reduceIte]
                                  rw [hF (RShp.bumpDiff _ sf2 (RShp.join _ sz sf1))]

private def evalSampSd (H : RIfHooks SdI) : (s : PSamp) → Option (RShp (embedTy s.ty) × WorkP)
  | .bool => H.smpEval .bool ()
  | .index N => H.smpEval (.index N) ()
  | .bytes32 => do
      let (s0, w0) ← H.smpEval (.base .bv256) ()
      let (s1, w1) ← pqOpEval .bv256ToPbytes32 s0
      some (s1, w0.add w1)
  | .random64 => do
      let (s0, w0) ← H.smpEval (.base .bv256) ()
      let (s1, w1) ← H.smpEval (.base .bv256) ()
      let (a0, wa0) ← pqOpEval .bv256ToPbytes32 s0
      let (a1, wa1) ← pqOpEval .bv256ToPbytes32 s1
      let (sc, wc) ← pqOpEval (.pbytesCat 32 32) (a0, a1)
      some (sc, w0.add (w1.add ((wa0.add wa1).add wc)))
  | .drKey96 => do
      let (s0, w0) ← H.smpEval (.base .bv256) ()
      let (s1, w1) ← H.smpEval (.base .bv256) ()
      let (s2, w2) ← H.smpEval (.base .bv256) ()
      let (a0, wa0) ← pqOpEval .bv256ToPbytes32 s0
      let (a1, wa1) ← pqOpEval .bv256ToPbytes32 s1
      let (a2, wa2) ← pqOpEval .bv256ToPbytes32 s2
      some ((a0, (a1, a2)), w0.add (w1.add (w2.add (wa0.add (wa1.add wa2)))))
  | .msgKeys80 => do
      let (s0, w0) ← H.smpEval (.base .bv256) ()
      let (s1, w1) ← H.smpEval (.base .bv256) ()
      let (s2, w2) ← H.smpEval (.base .bv128) ()
      let (a0, wa0) ← pqOpEval .bv256ToPbytes32 s0
      let (a1, wa1) ← pqOpEval .bv256ToPbytes32 s1
      let (b2, wb2) ← pqOpEval .bv128ToBytes16 s2
      let (a2, wa2) ← pqOpEval (.bytesToPbytes 16) b2
      some ((a0, (a1, a2)), w0.add (w1.add (w2.add (wa0.add (wa1.add (wb2.add wa2))))))

private theorem evalCompR_mapSamp (H : RIfHooks SdI) (litNat : Bool)
    {Γ : List (Ty pqAtomicSig)} (ts : List FuelTag) (ε : REnv Γ) (s : PSamp) :
    evalCompR SdI H litNat ts ε (Computational.Proofs.SignalPqxdh.AtomicLift.mapSamp aiAuthSigDdh s) =
      (do let (so, ws) ← evalSampSd H s; some (so, ws, ts)) := by
  have hZero : ∀ w : WorkP, WorkP.zero.add w = w := fun ⟨_, _, _, _, _, _, _, _, _⟩ => by
    simp [WorkP.zero, WorkP.add]
  have hAssoc : ∀ a b c : WorkP, (a.add b).add c = a.add (b.add c) :=
    fun ⟨_, _, _, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _, _, _⟩ => by
      simp [WorkP.add, Nat.add_assoc]
  cases s with
  | bool =>
      dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.mapSamp, evalSampSd, evalCompR, evalExprR, bind, Option.bind]
      cases H.smpEval .bool () with | none => rfl | some p => rcases p with ⟨s0, w0⟩; dsimp only [Option.bind]; simp [hZero]
  | index N =>
      dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.mapSamp, evalSampSd, evalCompR, evalExprR, bind, Option.bind]
      cases H.smpEval (.index N) () with | none => rfl | some p => rcases p with ⟨s0, w0⟩; dsimp only [Option.bind]; simp [hZero]
  | bytes32 =>
      dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.mapSamp, Computational.Proofs.SignalPqxdh.AtomicLift.aop,
        evalSampSd, evalCompR, evalExprR, Expr.v0, bind, Option.bind]
      cases H.smpEval (.base .bv256) () with
      | none => rfl
      | some p0 =>
          rcases p0 with ⟨s0, w0⟩
          change RShp (.base .bv256) at s0
          dsimp only [Option.bind, REnv.get]
          cases pqOpEval .bv256ToPbytes32 s0 with
          | none => rfl | some pa => rcases pa with ⟨a0, wa0⟩; dsimp only [Option.bind]; simp [hZero]
  | random64 =>
      dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.mapSamp, Computational.Proofs.SignalPqxdh.AtomicLift.aop,
        evalSampSd, evalCompR, evalExprR, Expr.v0, Expr.v1, bind, Option.bind]
      cases H.smpEval (.base .bv256) () with
      | none => rfl
      | some p0 =>
          rcases p0 with ⟨s0, w0⟩
          change RShp (.base .bv256) at s0
          dsimp only [Option.bind, REnv.get]
          cases pqOpEval .bv256ToPbytes32 s0 with
          | none => rfl
          | some pa =>
              rcases pa with ⟨a0, wa0⟩
              dsimp only [Option.bind]
              cases pqOpEval (.pbytesCat 32 32) (a0, a0) with
              | none => rfl | some pc => rcases pc with ⟨c0, wc0⟩; dsimp only [Option.bind]; simp [hZero, hAssoc]
  | drKey96 =>
      dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.mapSamp, Computational.Proofs.SignalPqxdh.AtomicLift.aop,
        evalSampSd, evalCompR, evalExprR, Expr.v0, Expr.v1, Expr.v2, bind, Option.bind]
      cases H.smpEval (.base .bv256) () with
      | none => rfl
      | some p0 =>
          rcases p0 with ⟨s0, w0⟩
          change RShp (.base .bv256) at s0
          dsimp only [Option.bind, REnv.get]
          cases pqOpEval .bv256ToPbytes32 s0 with
          | none => rfl | some pa => rcases pa with ⟨a0, wa0⟩; dsimp only [Option.bind]; simp [hZero]
  | msgKeys80 =>
      dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.mapSamp, Computational.Proofs.SignalPqxdh.AtomicLift.aop,
        evalSampSd, evalCompR, evalExprR, Expr.v0, Expr.v1, Expr.v2, bind, Option.bind]
      cases H.smpEval (.base .bv256) () with
      | none => rfl
      | some p0 =>
          rcases p0 with ⟨s0, w0⟩
          change RShp (.base .bv256) at s0
          dsimp only [Option.bind, REnv.get]
          cases H.smpEval (.base .bv128) () with
          | none => rfl
          | some p2 =>
              rcases p2 with ⟨s2, w2⟩
              change RShp (.base .bv128) at s2
              dsimp only [Option.bind, REnv.get]
              cases pqOpEval .bv256ToPbytes32 s0 with
              | none => rfl
              | some pa =>
                  rcases pa with ⟨a0, wa0⟩
                  dsimp only [Option.bind]
                  cases pqOpEval .bv128ToBytes16 s2 with
                  | none => rfl
                  | some pb =>
                      rcases pb with ⟨b2, wb2⟩
                      dsimp only [Option.bind]
                      cases pqOpEval (.bytesToPbytes 16) b2 with
                      | none => rfl | some pc => rcases pc with ⟨c2, wc2⟩; dsimp only [Option.bind]; simp [hZero]

private def evalQryCs (H : RIfHooks SdI) :
    (g : pqSigAndDdhIface.Tag) → RShp (embedTy (pqSigAndDdhIface.dom g)) →
      Option (RShp (embedTy (pqSigAndDdhIface.cod g)) × WorkP)
  | .inl .x25519, sa => H.qryEval (.inl (.inl .x25519)) sa
  | .inl .x25519Base, sa => H.qryEval (.inl (.inl .x25519Base)) sa
  | .inl .isCanonical, sa => H.qryEval (.inl (.inl .isCanonical)) sa
  | .inl .pow8, sa => H.qryEval (.inl (.inl .pow8)) sa
  | .inl .sigPkGen, sa => H.qryEval (.inl (.inl .sigPkGen)) sa
  | .inl (.sigSign m), sa => H.qryEval (.inl (.inl (.sigSign m))) sa
  | .inl (.sigVerify m), sa => H.qryEval (.inl (.inl (.sigVerify m))) sa
  | .inl .kemKeyGen, sa => H.qryEval (.inl (.inl .kemKeyGen)) sa
  | .inl .kemEncaps, sa => H.qryEval (.inl (.inl .kemEncaps)) sa
  | .inl .kemDecaps, sa => H.qryEval (.inl (.inl .kemDecaps)) sa
  | .inl (.hkdfDerive96 w), sa => H.qryEval (.inl (.inl (.hkdfDerive96 w))) sa
  | .inl .rootCreateChain, sa => H.qryEval (.inl (.inr .rootCreateChain)) sa
  | .inl .chainKdfSeed, sa => H.qryEval (.inl (.inr .chainKdfSeed)) sa
  | .inl .chainKdfNext, sa => H.qryEval (.inl (.inr .chainKdfNext)) sa
  | .inl (.spqrInitSend p c), sa => H.qryEval (.inl (.inr (.spqrInitSend p c))) sa
  | .inl (.spqrInitRecv p c), sa => H.qryEval (.inl (.inr (.spqrInitRecv p c))) sa
  | .inl (.deriveMsgKeys s), sa => H.qryEval (.inl (.inr (.deriveMsgKeys s))) sa
  | .inl (.aeadEnc a m c), sa => H.qryEval (.inl (.inr (.aeadEnc a m c))) sa
  | .inl (.aeadDec a c m), sa => H.qryEval (.inl (.inr (.aeadDec a c m))) sa
  | .inr (.inl m), sa => H.qryEval (.inr (.inl m)) sa
  | .inr (.inr _), sa => H.qryEval (.inr (.inr ())) sa

private def evalQryGdh (H : RIfHooks SdI) :
    (g : pqGapDhIface.Tag) → RShp (embedTy (pqGapDhIface.dom g)) →
      Option (RShp (embedTy (pqGapDhIface.cod g)) × WorkP)
  | .inl t, sa => evalQryCs H (.inl t) sa
  | .inr _, sa => H.qryEval (.inr (.inr ())) sa

private def evalCompRPq {ι : Type} {T : OracleSpec ι} (I : Iface pqSig T)
    (evalS : (s : I.smp.Samp) → Option (RShp (embedTy (I.smp.sTy s)) × WorkP))
    (evalQ : (g : I.Tag) → RShp (embedTy (I.dom g)) → Option (RShp (embedTy (I.cod g)) × WorkP))
    (litNat : Bool := true) : ∀ {Γ t}, List FuelTag → REnvP Γ → Comp pqxdhOps I Γ t →
      Option (RShp (embedTy t) × WorkP × List FuelTag)
  | _, _, ts, ε, .ret e => evalExprRPq litNat ts ε e
  | _, _, ts, ε, .bind c k => do
      let (sc, wc, ts1) ← evalCompRPq I evalS evalQ litNat ts ε c
      let (sk, wk, ts2) ← evalCompRPq I evalS evalQ litNat ts1 (.cons sc ε) k
      some (sk, wc.add wk, ts2)
  | _, _, ts, ε, .ite b c d => do
      let (sb, wb, ts1) ← evalExprRPq litNat ts ε b
      let (sc, wc, ts2) ← evalCompRPq I evalS evalQ litNat ts1 ε c
      let (sd, wd, ts3) ← evalCompRPq I evalS evalQ litNat ts2 ε d
      match sb with
      | BoolAbs.bot => some (RShp.bot _, wb, ts3)
      | BoolAbs.tt => some (sc, wb.add wc, ts3)
      | BoolAbs.ff => some (sd, wb.add wd, ts3)
      | BoolAbs.top => some (RShp.join _ sc sd, wb.add (wc.join wd), ts3)
  | _, _, ts, ε, .caseOpt e n s => do
      let ((tg, ae), we, ts1) ← evalExprRPq litNat ts ε e
      let (sn, wn, ts2) ← evalCompRPq I evalS evalQ litNat ts1 ε n
      let (ss, ws, ts3) ← evalCompRPq I evalS evalQ litNat ts2 (.cons ae ε) s
      match tg with
      | .bot => some (RShp.bot _, we, ts3)
      | .none => some (sn, we.add wn, ts3)
      | .some => some (ss, we.add ws, ts3)
      | .any => some (RShp.join _ sn ss, we.add (wn.join ws), ts3)
  | _, _, ts, ε, .caseSum e l r => do
      let ((tg, al, ar), we, ts1) ← evalExprRPq litNat ts ε e
      let (sl, wl, ts2) ← evalCompRPq I evalS evalQ litNat ts1 (.cons al ε) l
      let (sr, wr, ts3) ← evalCompRPq I evalS evalQ litNat ts2 (.cons ar ε) r
      match tg with
      | .bot => some (RShp.bot _, we, ts3)
      | .inl => some (sl, we.add wl, ts3)
      | .inr => some (sr, we.add wr, ts3)
      | .any => some (RShp.join _ sl sr, we.add (wl.join wr), ts3)
  | _, _, ts, _, .sample s _ => do
      let (so, ws) ← evalS s
      some (so, ws, ts)
  | _, _, ts, ε, .query g e => do
      let (se, we, ts1) ← evalExprRPq litNat ts ε e
      let (so, wq) ← evalQ g se
      some (so, we.add wq, ts1)
  | _, _, ts, ε, .iter _ e bd => do
      let (tg, ts0) ← popTag ts
      let (se, we, ts1) ← evalExprRPq litNat ts0 ε e
      let (sb1, wb1, ts2) ← evalCompRPq I evalS evalQ litNat ts1 (.cons se ε) bd
      if RShp.le _ sb1 se then
        let wt ← WorkP.mulTag tg wb1; some (se, we.add wt, ts2)
      else
        let inv0 := RShp.join _ se sb1
        let (sb2, wb2, _) ← evalCompRPq I evalS evalQ litNat ts1 (.cons inv0 ε) bd
        if RShp.le _ sb2 inv0 then
          let wt ← WorkP.mulTag tg wb2; some (inv0, we.add wt, ts2)
        else if ε.noI then
          let invI := RShp.bumpI 2 _ inv0
          let (sb3, wb3, _) ← evalCompRPq I evalS evalQ litNat ts1 (.cons invI ε) bd
          if RShp.leStep _ sb3 invI then
            let wt ← WorkP.mulTag tg wb3; some (RShp.collapseI tg _ invI, we.add wt, ts2)
          else none
        else none
  | _, _, ts, ε, .findM _ l p => do
      let (tg, ts0) ← popTag ts
      let ((_, sl), wl, ts1) ← evalExprRPq litNat ts0 ε l
      let (_, wp, ts2) ← evalCompRPq I evalS evalQ litNat ts1 (.cons sl ε) p
      let wt ← WorkP.mulTag tg wp
      some ((.any, sl), wl.add wt, ts2)
  | _, _, ts, ε, .anyM _ l p => do
      let (tg, ts0) ← popTag ts
      let ((_, sl), wl, ts1) ← evalExprRPq litNat ts0 ε l
      let (_, wp, ts2) ← evalCompRPq I evalS evalQ litNat ts1 (.cons sl ε) p
      let wt ← WorkP.mulTag tg wp
      some (.top, wl.add wt, ts2)
  | _, _, ts, ε, .mapM _ l f => do
      let (tg, ts0) ← popTag ts
      let ((ll, sl), wl, ts1) ← evalExprRPq litNat ts0 ε l
      let (sf, wf, ts2) ← evalCompRPq I evalS evalQ litNat ts1 (.cons sl ε) f
      let wt ← WorkP.mulTag tg wf
      some ((ll, sf), wl.add wt, ts2)
  | _, _, ts, ε, .consumeFirstM _ l p mk => do
      let (tg, ts0) ← popTag ts
      let ((ll, sl), wl, ts1) ← evalExprRPq litNat ts0 ε l
      let (_, wp, ts2) ← evalCompRPq I evalS evalQ litNat ts1 (.cons sl ε) p
      let (sm, wm, ts3) ← evalExprRPq litNat ts2 (.cons sl ε) mk
      if RShp.le _ sm sl then
        let wt ← WorkP.mulTag tg (wp.add wm); some ((.top, (ll, sl)), wl.add wt, ts3)
      else
        let sj := RShp.join _ sl sm
        let (_, wp2, _) ← evalCompRPq I evalS evalQ litNat ts1 (.cons sj ε) p
        let (sm2, wm2, _) ← evalExprRPq litNat ts2 (.cons sj ε) mk
        if RShp.le _ sm2 sj then
          let wt ← WorkP.mulTag tg (wp2.add wm2); some ((.top, (ll, sj)), wl.add wt, ts3)
        else none
  | _, _, ts, ε, .foldM _ l z f => do
      let (tg, ts0) ← popTag ts
      let ((_, sl), wl, ts1) ← evalExprRPq litNat ts0 ε l
      let (sz, wz, ts2) ← evalExprRPq litNat ts1 ε z
      let (sf1, wf1, ts3) ← evalCompRPq I evalS evalQ litNat ts2 (.cons sl (.cons sz ε)) f
      if RShp.le _ sf1 sz then
        let wt ← WorkP.mulTag tg wf1; some (sz, (wl.add wz).add wt, ts3)
      else
        let inv0 := RShp.join _ sz sf1
        let (sf2, wf2, _) ← evalCompRPq I evalS evalQ litNat ts2 (.cons sl (.cons inv0 ε)) f
        if RShp.le _ sf2 inv0 then
          let wt ← WorkP.mulTag tg wf2; some (inv0, (wl.add wz).add wt, ts3)
        else if (REnvP.cons sl ε).noI then
          let invI := RShp.bumpI 2 _ inv0
          let (sf3, wf3, _) ← evalCompRPq I evalS evalQ litNat ts2 (.cons sl (.cons invI ε)) f
          if RShp.leStep _ sf3 invI then
            let wt ← WorkP.mulTag tg wf3
            some (RShp.collapseI tg _ invI, (wl.add wz).add wt, ts3)
          else none
        else none

private theorem evalCompRPq_liftGdh (H : RIfHooks SdI) (litNat : Bool) :
    ∀ {Γ t} (ts : List FuelTag) (ε : REnvP Γ) (c : Comp pqxdhOps pqGapDhIface Γ t),
      evalCompRPq pqSigAndDdhIface (evalSampSd H) (evalQryCs H) litNat ts ε (liftGdhComp c) =
        evalCompRPq pqGapDhIface (evalSampSd H) (evalQryGdh H) litNat ts ε c
  | _, _, _, _, .ret _ | _, _, _, _, .sample _ _ => rfl
  | _, _, _, _, .query g _ => by rcases g with t | ⟨⟩ <;> rfl
  | _, _, ts, ε, .bind c k => by
      dsimp only [liftGdhComp, evalCompRPq, bind, Option.bind]
      rw [evalCompRPq_liftGdh H litNat ts ε c]
      cases evalCompRPq pqGapDhIface (evalSampSd H) (evalQryGdh H) litNat ts ε c with
      | none => rfl
      | some p => rcases p with ⟨sc, wc, ts1⟩; dsimp only [Option.bind]; rw [evalCompRPq_liftGdh H litNat ts1 (.cons sc ε) k]
  | _, _, ts, ε, .ite b c d => by
      dsimp only [liftGdhComp, evalCompRPq, bind, Option.bind]
      cases evalExprRPq litNat ts ε b with
      | none => rfl
      | some pb =>
          rcases pb with ⟨sb, wb, ts1⟩; dsimp only [Option.bind]
          rw [evalCompRPq_liftGdh H litNat ts1 ε c]
          cases evalCompRPq pqGapDhIface (evalSampSd H) (evalQryGdh H) litNat ts1 ε c with
          | none => rfl
          | some pc => rcases pc with ⟨sc, wc, ts2⟩; dsimp only [Option.bind]; rw [evalCompRPq_liftGdh H litNat ts2 ε d]
  | _, _, ts, ε, .caseOpt e n s => by
      dsimp only [liftGdhComp, evalCompRPq, bind, Option.bind]
      cases evalExprRPq litNat ts ε e with
      | none => rfl
      | some pe =>
          rcases pe with ⟨⟨tg, ae⟩, we, ts1⟩; dsimp only [Option.bind]
          rw [evalCompRPq_liftGdh H litNat ts1 ε n]
          cases evalCompRPq pqGapDhIface (evalSampSd H) (evalQryGdh H) litNat ts1 ε n with
          | none => rfl
          | some pn => rcases pn with ⟨sn, wn, ts2⟩; dsimp only [Option.bind]; rw [evalCompRPq_liftGdh H litNat ts2 (.cons ae ε) s]
  | _, _, ts, ε, .caseSum e l r => by
      dsimp only [liftGdhComp, evalCompRPq, bind, Option.bind]
      cases evalExprRPq litNat ts ε e with
      | none => rfl
      | some pe =>
          rcases pe with ⟨⟨tg, al, ar⟩, we, ts1⟩; dsimp only [Option.bind]
          rw [evalCompRPq_liftGdh H litNat ts1 (.cons al ε) l]
          cases evalCompRPq pqGapDhIface (evalSampSd H) (evalQryGdh H) litNat ts1 (.cons al ε) l with
          | none => rfl
          | some pl => rcases pl with ⟨sl, wl, ts2⟩; dsimp only [Option.bind]; rw [evalCompRPq_liftGdh H litNat ts2 (.cons ar ε) r]
  | _, _, ts, ε, .iter _ e bd => by
      dsimp only [liftGdhComp, evalCompRPq, bind, Option.bind]
      cases popTag ts with
      | none => rfl
      | some pt =>
          rcases pt with ⟨tg, ts0⟩; dsimp only [Option.bind]
          cases evalExprRPq litNat ts0 ε e with
          | none => rfl
          | some pe =>
              rcases pe with ⟨se, we, ts1⟩; dsimp only [Option.bind]
              have hB : ∀ x, evalCompRPq pqSigAndDdhIface (evalSampSd H) (evalQryCs H) litNat ts1 (.cons x ε) (liftGdhComp bd) =
                  evalCompRPq pqGapDhIface (evalSampSd H) (evalQryGdh H) litNat ts1 (.cons x ε) bd := fun x =>
                evalCompRPq_liftGdh H litNat ts1 (.cons x ε) bd
              rw [hB se]
              cases evalCompRPq pqGapDhIface (evalSampSd H) (evalQryGdh H) litNat ts1 (.cons se ε) bd with
              | none => rfl
              | some pb1 =>
                  rcases pb1 with ⟨sb1, wb1, ts2⟩; dsimp only [Option.bind]
                  by_cases h1 : RShp.le _ sb1 se = true
                  · simp only [h1, ↓reduceIte]
                  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
                    rw [hB (RShp.join _ se sb1)]
                    cases evalCompRPq pqGapDhIface (evalSampSd H) (evalQryGdh H) litNat ts1 (.cons (RShp.join _ se sb1) ε) bd with
                    | none => rfl
                    | some pb2 =>
                        rcases pb2 with ⟨sb2, wb2, ts3⟩; dsimp only [Option.bind]
                        by_cases h2 : RShp.le _ sb2 (RShp.join _ se sb1) = true
                        · simp only [h2, ↓reduceIte]
                        · simp only [h2, Bool.false_eq_true, ↓reduceIte]
                          cases ε.noI with
                          | false => rfl
                          | true => simp only [↓reduceIte]; rw [hB (RShp.bumpI 2 _ (RShp.join _ se sb1))]
  | _, _, ts, ε, .findM _ l p | _, _, ts, ε, .anyM _ l p | _, _, ts, ε, .mapM _ l p => by
      dsimp only [liftGdhComp, evalCompRPq, bind, Option.bind]
      cases popTag ts with
      | none => rfl
      | some pt =>
          rcases pt with ⟨tg, ts0⟩; dsimp only [Option.bind]
          cases evalExprRPq litNat ts0 ε l with
          | none => rfl
          | some pl => rcases pl with ⟨⟨ll, sl⟩, wl, ts1⟩; dsimp only [Option.bind]; rw [evalCompRPq_liftGdh H litNat ts1 (.cons sl ε) p]
  | _, _, ts, ε, .consumeFirstM _ l p mk => by
      dsimp only [liftGdhComp, evalCompRPq, bind, Option.bind]
      cases popTag ts with
      | none => rfl
      | some pt =>
          rcases pt with ⟨tg, ts0⟩; dsimp only [Option.bind]
          cases evalExprRPq litNat ts0 ε l with
          | none => rfl
          | some pl =>
              rcases pl with ⟨⟨ll, sl⟩, wl, ts1⟩; dsimp only [Option.bind]
              have hP : ∀ x, evalCompRPq pqSigAndDdhIface (evalSampSd H) (evalQryCs H) litNat ts1 (.cons x ε) (liftGdhComp p) =
                  evalCompRPq pqGapDhIface (evalSampSd H) (evalQryGdh H) litNat ts1 (.cons x ε) p := fun x =>
                evalCompRPq_liftGdh H litNat ts1 (.cons x ε) p
              rw [hP sl]
              cases evalCompRPq pqGapDhIface (evalSampSd H) (evalQryGdh H) litNat ts1 (.cons sl ε) p with
              | none => rfl
              | some pp =>
                  rcases pp with ⟨sp, wp, ts2⟩; dsimp only [Option.bind]
                  cases evalExprRPq litNat ts2 (.cons sl ε) mk with
                  | none => rfl
                  | some pm =>
                      rcases pm with ⟨sm, wm, ts3⟩; dsimp only [Option.bind]
                      by_cases h1 : RShp.le _ sm sl = true
                      · simp only [h1, ↓reduceIte]
                      · simp only [h1, Bool.false_eq_true, ↓reduceIte]; rw [hP (RShp.join _ sl sm)]
  | _, _, ts, ε, .foldM _ l z f => by
      dsimp only [liftGdhComp, evalCompRPq, bind, Option.bind]
      cases popTag ts with
      | none => rfl
      | some pt =>
          rcases pt with ⟨tg, ts0⟩; dsimp only [Option.bind]
          cases evalExprRPq litNat ts0 ε l with
          | none => rfl
          | some pl =>
              rcases pl with ⟨⟨ll, sl⟩, wl, ts1⟩; dsimp only [Option.bind]
              cases evalExprRPq litNat ts1 ε z with
              | none => rfl
              | some pz =>
                  rcases pz with ⟨sz, wz, ts2⟩; dsimp only [Option.bind]
                  have hF : ∀ x, evalCompRPq pqSigAndDdhIface (evalSampSd H) (evalQryCs H) litNat ts2 (.cons sl (.cons x ε)) (liftGdhComp f) =
                      evalCompRPq pqGapDhIface (evalSampSd H) (evalQryGdh H) litNat ts2 (.cons sl (.cons x ε)) f := fun x =>
                    evalCompRPq_liftGdh H litNat ts2 (.cons sl (.cons x ε)) f
                  rw [hF sz]
                  cases evalCompRPq pqGapDhIface (evalSampSd H) (evalQryGdh H) litNat ts2 (.cons sl (.cons sz ε)) f with
                  | none => rfl
                  | some pf1 =>
                      rcases pf1 with ⟨sf1, wf1, ts3⟩; dsimp only [Option.bind]
                      by_cases h1 : RShp.le _ sf1 sz = true
                      · simp only [h1, ↓reduceIte]
                      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
                        rw [hF (RShp.join _ sz sf1)]
                        cases evalCompRPq pqGapDhIface (evalSampSd H) (evalQryGdh H) litNat ts2 (.cons sl (.cons (RShp.join _ sz sf1) ε)) f with
                        | none => rfl
                        | some pf2 =>
                            rcases pf2 with ⟨sf2, wf2, ts4⟩; dsimp only [Option.bind]
                            by_cases h2 : RShp.le _ sf2 (RShp.join _ sz sf1) = true
                            · simp only [h2, ↓reduceIte]
                            · simp only [h2, Bool.false_eq_true, ↓reduceIte]
                              cases (REnvP.cons sl ε).noI with
                              | false => rfl
                              | true => simp only [↓reduceIte]; rw [hF (RShp.bumpI 2 _ (RShp.join _ sz sf1))]

private theorem evalCompR_mapCs (H : RIfHooks SdI) (litNat : Bool) :
    ∀ {Γ t} (ts : List FuelTag) (ε : REnvP Γ) (c : Comp pqxdhOps pqSigAndDdhIface Γ t),
      evalCompR SdI H litNat ts ε.toREnv (mapComp tlAuthSigDdh c) =
        evalCompRPq pqSigAndDdhIface (evalSampSd H) (evalQryCs H) litNat ts ε c
  | _, _, ts, ε, .ret e => evalExprR_mapExpr litNat ts ε e
  | _, _, ts, ε, .sample s _ => evalCompR_mapSamp H litNat ts ε.toREnv s
  | _, _, ts, ε, .query g e => by
      have hQ : evalCompR SdI H litNat ts ε.toREnv (mapComp tlAuthSigDdh (.query g e)) =
          (do let (se, we, ts1) ← evalExprR litNat ts ε.toREnv (mapExpr e)
              let (so, wq) ← evalQryCs H g se; some (so, we.add wq, ts1)) := by
        rcases g with t | (m | ⟨⟩)
        · cases t <;> rfl
        · rfl
        · rfl
      exact hQ.trans (congrArg
        (fun r => do let (se, we, ts1) ← r; let (so, wq) ← evalQryCs H g se; some (so, we.add wq, ts1))
        (evalExprR_mapExpr litNat ts ε e))
  | _, _, ts, ε, .bind c k => by
      dsimp only [mapComp, evalCompR, evalCompRPq, bind, Option.bind]
      rw [evalCompR_mapCs H litNat ts ε c]
      cases evalCompRPq pqSigAndDdhIface (evalSampSd H) (evalQryCs H) litNat ts ε c with
      | none => rfl
      | some p =>
          rcases p with ⟨sc, wc, ts1⟩; dsimp only [Option.bind]
          rw [show REnv.cons sc ε.toREnv = (REnvP.cons sc ε).toREnv from rfl,
            evalCompR_mapCs H litNat ts1 (.cons sc ε) k]
  | _, _, ts, ε, .ite b c d => by
      dsimp only [mapComp, evalCompR, evalCompRPq, bind, Option.bind]
      rw [evalExprR_mapExpr litNat ts ε b]
      cases evalExprRPq litNat ts ε b with
      | none => rfl
      | some pb =>
          rcases pb with ⟨sb, wb, ts1⟩; dsimp only [Option.bind]
          rw [evalCompR_mapCs H litNat ts1 ε c]
          cases evalCompRPq pqSigAndDdhIface (evalSampSd H) (evalQryCs H) litNat ts1 ε c with
          | none => rfl
          | some pc =>
              rcases pc with ⟨sc, wc, ts2⟩; dsimp only [Option.bind]
              rw [evalCompR_mapCs H litNat ts2 ε d]
              cases evalCompRPq pqSigAndDdhIface (evalSampSd H) (evalQryCs H) litNat ts2 ε d with
              | none => rfl
              | some pd => rcases pd with ⟨sd, wd, ts3⟩; cases sb <;> rfl
  | _, _, ts, ε, .caseOpt e n s => by
      dsimp only [mapComp, evalCompR, evalCompRPq, bind, Option.bind]
      rw [evalExprR_mapExpr litNat ts ε e]
      cases evalExprRPq litNat ts ε e with
      | none => rfl
      | some pe =>
          rcases pe with ⟨⟨tg, ae⟩, we, ts1⟩; dsimp only [Option.bind]
          rw [evalCompR_mapCs H litNat ts1 ε n]
          cases evalCompRPq pqSigAndDdhIface (evalSampSd H) (evalQryCs H) litNat ts1 ε n with
          | none => rfl
          | some pn =>
              rcases pn with ⟨sn, wn, ts2⟩; dsimp only [Option.bind]
              rw [show REnv.cons ae ε.toREnv = (REnvP.cons ae ε).toREnv from rfl,
                evalCompR_mapCs H litNat ts2 (.cons ae ε) s]
              cases evalCompRPq pqSigAndDdhIface (evalSampSd H) (evalQryCs H) litNat ts2 (.cons ae ε) s with
              | none => rfl
              | some ps => rcases ps with ⟨ss, ws, ts3⟩; cases tg <;> rfl
  | _, _, ts, ε, .caseSum e l r => by
      dsimp only [mapComp, evalCompR, evalCompRPq, bind, Option.bind]
      rw [evalExprR_mapExpr litNat ts ε e]
      cases evalExprRPq litNat ts ε e with
      | none => rfl
      | some pe =>
          rcases pe with ⟨⟨tg, al, ar⟩, we, ts1⟩; dsimp only [Option.bind]
          rw [show REnv.cons al ε.toREnv = (REnvP.cons al ε).toREnv from rfl,
            evalCompR_mapCs H litNat ts1 (.cons al ε) l]
          cases evalCompRPq pqSigAndDdhIface (evalSampSd H) (evalQryCs H) litNat ts1 (.cons al ε) l with
          | none => rfl
          | some pl =>
              rcases pl with ⟨sl, wl, ts2⟩; dsimp only [Option.bind]
              rw [show REnv.cons ar ε.toREnv = (REnvP.cons ar ε).toREnv from rfl,
                evalCompR_mapCs H litNat ts2 (.cons ar ε) r]
              cases evalCompRPq pqSigAndDdhIface (evalSampSd H) (evalQryCs H) litNat ts2 (.cons ar ε) r with
              | none => rfl
              | some pr => rcases pr with ⟨sr, wr, ts3⟩; cases tg <;> rfl
  | _, _, ts, ε, .iter _ e bd => by
      dsimp only [mapComp, evalCompR, evalCompRPq, bind, Option.bind]
      cases popTag ts with
      | none => rfl
      | some pt =>
          rcases pt with ⟨tg, ts0⟩; dsimp only [Option.bind]
          rw [evalExprR_mapExpr litNat ts0 ε e]
          cases evalExprRPq litNat ts0 ε e with
          | none => rfl
          | some pe =>
              rcases pe with ⟨se, we, ts1⟩; dsimp only [Option.bind]
              have hB : ∀ x, evalCompR SdI H litNat ts1 (.cons x ε.toREnv) (mapComp tlAuthSigDdh bd) =
                  evalCompRPq pqSigAndDdhIface (evalSampSd H) (evalQryCs H) litNat ts1 (.cons x ε) bd := fun x =>
                evalCompR_mapCs H litNat ts1 (.cons x ε) bd
              rw [hB se]
              cases evalCompRPq pqSigAndDdhIface (evalSampSd H) (evalQryCs H) litNat ts1 (.cons se ε) bd with
              | none => rfl
              | some pb1 =>
                  rcases pb1 with ⟨sb1, wb1, ts2⟩; dsimp only [Option.bind]
                  by_cases h1 : RShp.le _ sb1 se = true
                  · simp only [h1, ↓reduceIte]
                  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
                    rw [hB (RShp.join _ se sb1)]
                    cases evalCompRPq pqSigAndDdhIface (evalSampSd H) (evalQryCs H) litNat ts1 (.cons (RShp.join _ se sb1) ε) bd with
                    | none => rfl
                    | some pb2 =>
                        rcases pb2 with ⟨sb2, wb2, ts3⟩; dsimp only [Option.bind]
                        by_cases h2 : RShp.le _ sb2 (RShp.join _ se sb1) = true
                        · simp only [h2, ↓reduceIte]
                        · simp only [h2, Bool.false_eq_true, ↓reduceIte, REnvP.noI_toREnv]
                          cases ε.noI with
                          | false => rfl
                          | true => simp only [↓reduceIte]; rw [hB (RShp.bumpI 2 _ (RShp.join _ se sb1))]
  | _, _, ts, ε, .findM _ l p | _, _, ts, ε, .anyM _ l p | _, _, ts, ε, .mapM _ l p => by
      dsimp only [mapComp, evalCompR, evalCompRPq, bind, Option.bind]
      cases popTag ts with
      | none => rfl
      | some pt =>
          rcases pt with ⟨tg, ts0⟩; dsimp only [Option.bind]
          rw [evalExprR_mapExpr litNat ts0 ε l]
          cases evalExprRPq litNat ts0 ε l with
          | none => rfl
          | some pl =>
              rcases pl with ⟨⟨ll, sl⟩, wl, ts1⟩; dsimp only [Option.bind]
              rw [show REnv.cons sl ε.toREnv = (REnvP.cons sl ε).toREnv from rfl,
                evalCompR_mapCs H litNat ts1 (.cons sl ε) p]
  | _, _, ts, ε, .consumeFirstM _ l p mk => by
      dsimp only [mapComp, evalCompR, evalCompRPq, bind, Option.bind]
      cases popTag ts with
      | none => rfl
      | some pt =>
          rcases pt with ⟨tg, ts0⟩; dsimp only [Option.bind]
          rw [evalExprR_mapExpr litNat ts0 ε l]
          cases evalExprRPq litNat ts0 ε l with
          | none => rfl
          | some pl =>
              rcases pl with ⟨⟨ll, sl⟩, wl, ts1⟩; dsimp only [Option.bind]
              have hP : ∀ x, evalCompR SdI H litNat ts1 (.cons x ε.toREnv) (mapComp tlAuthSigDdh p) =
                  evalCompRPq pqSigAndDdhIface (evalSampSd H) (evalQryCs H) litNat ts1 (.cons x ε) p := fun x =>
                evalCompR_mapCs H litNat ts1 (.cons x ε) p
              rw [hP sl]
              cases evalCompRPq pqSigAndDdhIface (evalSampSd H) (evalQryCs H) litNat ts1 (.cons sl ε) p with
              | none => rfl
              | some pp =>
                  rcases pp with ⟨sp, wp, ts2⟩; dsimp only [Option.bind]
                  have hM : ∀ x, evalExprR litNat ts2 (.cons x ε.toREnv) (mapExpr mk) =
                      evalExprRPq litNat ts2 (.cons x ε) mk := fun x =>
                    evalExprR_mapExpr litNat ts2 (.cons x ε) mk
                  rw [hM sl]
                  cases evalExprRPq litNat ts2 (.cons sl ε) mk with
                  | none => rfl
                  | some pm =>
                      rcases pm with ⟨sm, wm, ts3⟩; dsimp only [Option.bind]
                      by_cases h1 : RShp.le _ sm sl = true
                      · simp only [h1, ↓reduceIte]
                      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
                        rw [hP (RShp.join _ sl sm)]
                        cases evalCompRPq pqSigAndDdhIface (evalSampSd H) (evalQryCs H) litNat ts1 (.cons (RShp.join _ sl sm) ε) p with
                        | none => rfl
                        | some pp2 => rcases pp2 with ⟨sp2, wp2, ts4⟩; dsimp only [Option.bind]; rw [hM (RShp.join _ sl sm)]
  | _, _, ts, ε, .foldM _ l z f => by
      dsimp only [mapComp, evalCompR, evalCompRPq, bind, Option.bind]
      cases popTag ts with
      | none => rfl
      | some pt =>
          rcases pt with ⟨tg, ts0⟩; dsimp only [Option.bind]
          rw [evalExprR_mapExpr litNat ts0 ε l]
          cases evalExprRPq litNat ts0 ε l with
          | none => rfl
          | some pl =>
              rcases pl with ⟨⟨ll, sl⟩, wl, ts1⟩; dsimp only [Option.bind]
              rw [evalExprR_mapExpr litNat ts1 ε z]
              cases evalExprRPq litNat ts1 ε z with
              | none => rfl
              | some pz =>
                  rcases pz with ⟨sz, wz, ts2⟩; dsimp only [Option.bind]
                  have hF : ∀ x, evalCompR SdI H litNat ts2 (.cons sl (.cons x ε.toREnv)) (mapComp tlAuthSigDdh f) =
                      evalCompRPq pqSigAndDdhIface (evalSampSd H) (evalQryCs H) litNat ts2 (.cons sl (.cons x ε)) f := fun x =>
                    evalCompR_mapCs H litNat ts2 (.cons sl (.cons x ε)) f
                  rw [hF sz]
                  cases evalCompRPq pqSigAndDdhIface (evalSampSd H) (evalQryCs H) litNat ts2 (.cons sl (.cons sz ε)) f with
                  | none => rfl
                  | some pf1 =>
                      rcases pf1 with ⟨sf1, wf1, ts3⟩; dsimp only [Option.bind]
                      by_cases h1 : RShp.le _ sf1 sz = true
                      · simp only [h1, ↓reduceIte]
                      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
                        rw [hF (RShp.join _ sz sf1)]
                        cases evalCompRPq pqSigAndDdhIface (evalSampSd H) (evalQryCs H) litNat ts2 (.cons sl (.cons (RShp.join _ sz sf1) ε)) f with
                        | none => rfl
                        | some pf2 =>
                            rcases pf2 with ⟨sf2, wf2, ts4⟩; dsimp only [Option.bind]
                            by_cases h2 : RShp.le _ sf2 (RShp.join _ sz sf1) = true
                            · simp only [h2, ↓reduceIte]
                            · simp only [h2, Bool.false_eq_true, ↓reduceIte]
                              rw [show (REnv.cons sl ε.toREnv).noI = (REnvP.cons sl ε).noI from
                                REnvP.noI_toREnv (.cons sl ε)]
                              cases (REnvP.cons sl ε).noI with
                              | false => rfl
                              | true => simp only [↓reduceIte]; rw [hF (RShp.bumpI 2 _ (RShp.join _ sz sf1))]

private theorem evalCompR_mapGdh (H : RIfHooks SdI) (litNat : Bool)
    {Γ t} (ts : List FuelTag) (ε : REnvP Γ) (c : Comp pqxdhOps pqGapDhIface Γ t) :
    evalCompR SdI H litNat ts ε.toREnv (mapComp tlAuthSigDdh (liftGdhComp c)) =
      evalCompRPq pqGapDhIface (evalSampSd H) (evalQryGdh H) litNat ts ε c :=
  (evalCompR_mapCs H litNat ts ε (liftGdhComp c)).trans (evalCompRPq_liftGdh H litNat ts ε c)

end PqEvalDirect

/-! ## §3. Shared Inner Leg `krfl` Certificates & Polymorphic `fgCoreArm_*` Certs -/

private abbrev lGdh {a b : Ty pqSig} (c : Comp pqxdhOps pqGapDhIface [a] b) :=
  mapComp tlAuthSigDdh (liftGdhComp c)
private abbrev lCs {a b : Ty pqSig} (c : Comp pqxdhOps pqSigAndDdhIface [a] b) :=
  mapComp tlAuthSigDdh c

private abbrev sdCapsC (S : Setup) (F : AuthKindFuels) (pat : List FgCapPat) {Γ t} (c : SdComp Γ t) : Prop :=
  compLoopCaps SdI c = pat.map (fgCapPatVal S F)
private abbrev sdLitsC {Γ t} (c : SdComp Γ t) : Prop :=
  compLitsLeBI SdI rfl (2 ^ 32) c = true
private abbrev sdDomC {Γ t1 t2} (o1 : RShp t1) (o2 : RShp t2) (c0 c1 c2 c3 : ℕ)
    (pat : List FgCapPat) (ε : REnv Γ) (c : SdComp Γ (.prod t1 t2)) : Prop :=
  checkWp2 o1 o2 c0 c1 c2 c3 (evalCompR SdI pqSigDdhHooksDom true (pat.map fgCapPatTag) ε c) = true
private abbrev sdShC {Γ t} (pat : List FgCapPat) (ε : REnv Γ) (c : SdComp Γ t) : Prop :=
  checkShort (evalCompR SdI pqSigDdhHooksShort true (pat.map fgCapPatTag) ε c) = true
private abbrev sdHonC {Γ t1 t2} (o1 : RShp t1) (o2 : RShp t2) (pat : List FgCapPat) (ε : REnv Γ)
    (c : SdComp Γ (.prod t1 t2)) : Prop :=
  checkHon2 o1 o2 (evalCompR SdI pqSigDdhHooksHonest true (pat.map fgCapPatTag) ε c) = true

local macro "skrfl" : tactic =>
  `(tactic| (dsimp only [sdCapsC, sdLitsC, sdDomC, sdShC, sdHonC]; krfl))

section DirectLegCerts
attribute [local irreducible] checkWp2 checkShort checkHon2 evalCompR evalCompRPq
  compLoopCaps compLitsLeBI

private abbrev patInitPrin : List FgCapPat := [.o1]
private theorem legInitPrin_caps (S : Setup) (F : AuthKindFuels) : sdCapsC S F patInitPrin (lGdh (a1gInitPrin2LegC F)) := by
  dsimp only [sdCapsC, lGdh]; refine (compLoopCaps_mapGdh (a1gInitPrin2LegC F)).trans ?_; as_aux_lemma => krfl
private theorem legInitPrin_lits (F : AuthKindFuels) : sdLitsC (lGdh (a1gInitPrin2LegC F)) := by
  dsimp only [sdLitsC, lGdh]; refine (compLitsLeBI_mapGdh (2 ^ 32) (a1gInitPrin2LegC F)).trans ?_; as_aux_lemma => krfl
private theorem legInitPrin_dom (F : AuthKindFuels) :
    sdDomC respOnOutW (fgSimShpW nNext) 3699000000 299000000 2000000 0 patInitPrin (.cons (fgParams2Shp, (fgSimShpW n0N, n0N)) .nil) (lGdh (a1gInitPrin2LegC F)) := by
  dsimp only [sdDomC, lGdh]
  refine (congrArg (checkWp2 respOnOutW (fgSimShpW nNext) 3699000000 299000000 2000000 0)
    (evalCompR_mapGdh pqSigDdhHooksDom true (patInitPrin.map fgCapPatTag) (.cons (fgParams2Shp, (fgSimShpW n0N, n0N)) .nil) (a1gInitPrin2LegC F))).trans ?_
  as_aux_lemma => krfl
private theorem legInitPrin_short (F : AuthKindFuels) :
    sdShC patInitPrin (.cons (fgParams2Shp, (fgSimShpW n0N, n0N)) .nil) (lGdh (a1gInitPrin2LegC F)) := by
  dsimp only [sdShC, lGdh]
  refine (congrArg checkShort
    (evalCompR_mapGdh pqSigDdhHooksShort true (patInitPrin.map fgCapPatTag) (.cons (fgParams2Shp, (fgSimShpW n0N, n0N)) .nil) (a1gInitPrin2LegC F))).trans ?_
  as_aux_lemma => krfl
private theorem legInitPrin_hon (S : Setup) (F : AuthKindFuels) :
    sdHonC (respBaseOutH S) (fgSimShpH nNext) patInitPrin (.cons (fgParams2Shp, (fgSimShpH n0N, n0N)) .nil) (lGdh (a1gInitPrin2LegC F)) := by
  dsimp only [sdHonC, lGdh]
  refine (congrArg (checkHon2 (respBaseOutH S) (fgSimShpH nNext))
    (evalCompR_mapGdh pqSigDdhHooksHonest true (patInitPrin.map fgCapPatTag) (.cons (fgParams2Shp, (fgSimShpH n0N, n0N)) .nil) (a1gInitPrin2LegC F))).trans ?_
  as_aux_lemma => krfl

private abbrev patCorrupt : List FgCapPat := [.o1, .o1]
private theorem legCorrupt_caps (S : Setup) (F : AuthKindFuels) : sdCapsC S F patCorrupt (lGdh (fgCorruptLegC F)) := by
  dsimp only [sdCapsC, lGdh]; refine (compLoopCaps_mapGdh (fgCorruptLegC F)).trans ?_; as_aux_lemma => krfl
private theorem legCorrupt_lits (F : AuthKindFuels) : sdLitsC (lGdh (fgCorruptLegC F)) := by
  dsimp only [sdLitsC, lGdh]; refine (compLitsLeBI_mapGdh (2 ^ 32) (fgCorruptLegC F)).trans ?_; as_aux_lemma => krfl
private theorem legCorrupt_dom (F : AuthKindFuels) :
    sdDomC respOnOutW (fgSimShpW nNext) 3699000000 299000000 2000000 0 patCorrupt (.cons (fgSimShpW n0N, n0N) .nil) (lGdh (fgCorruptLegC F)) := by
  dsimp only [sdDomC, lGdh]
  refine (congrArg (checkWp2 respOnOutW (fgSimShpW nNext) 3699000000 299000000 2000000 0)
    (evalCompR_mapGdh pqSigDdhHooksDom true (patCorrupt.map fgCapPatTag) (.cons (fgSimShpW n0N, n0N) .nil) (fgCorruptLegC F))).trans ?_
  as_aux_lemma => krfl
private theorem legCorrupt_short (F : AuthKindFuels) :
    sdShC patCorrupt (.cons (fgSimShpW n0N, n0N) .nil) (lGdh (fgCorruptLegC F)) := by
  dsimp only [sdShC, lGdh]
  refine (congrArg checkShort
    (evalCompR_mapGdh pqSigDdhHooksShort true (patCorrupt.map fgCapPatTag) (.cons (fgSimShpW n0N, n0N) .nil) (fgCorruptLegC F))).trans ?_
  as_aux_lemma => krfl
private theorem legCorrupt_hon (S : Setup) (F : AuthKindFuels) :
    sdHonC (respBaseOutH S) (fgSimShpH nNext) patCorrupt (.cons (fgSimShpH n0N, n0N) .nil) (lGdh (fgCorruptLegC F)) := by
  dsimp only [sdHonC, lGdh]
  refine (congrArg (checkHon2 (respBaseOutH S) (fgSimShpH nNext))
    (evalCompR_mapGdh pqSigDdhHooksHonest true (patCorrupt.map fgCapPatTag) (.cons (fgSimShpH n0N, n0N) .nil) (fgCorruptLegC F))).trans ?_
  as_aux_lemma => krfl

private abbrev patGenSpk : List FgCapPat := [.o1, .o1, .o1, .o1]
private theorem legGenSpk_caps (S : Setup) (F : AuthKindFuels) : sdCapsC S F patGenSpk (lCs (a1gGenSpk2LegCH F)) := by
  dsimp only [sdCapsC, lCs]; refine (compLoopCaps_mapCs (a1gGenSpk2LegCH F)).trans ?_; as_aux_lemma => krfl
private theorem legGenSpk_lits (F : AuthKindFuels) : sdLitsC (lCs (a1gGenSpk2LegCH F)) := by
  dsimp only [sdLitsC, lCs]; refine (compLitsLeBI_mapCs (2 ^ 32) (a1gGenSpk2LegCH F)).trans ?_; as_aux_lemma => krfl
private theorem legGenSpk_dom (F : AuthKindFuels) :
    sdDomC respOnOutW (fgSimShpW nNext, n0N) 3699000000 299000000 2000000 0 patGenSpk (.cons (fgParams2Shp, (fgSimShpW n0N, (n0N, (n0N, n0N)))) .nil) (lCs (a1gGenSpk2LegCH F)) := by
  dsimp only [sdDomC, lCs]
  refine (congrArg (checkWp2 respOnOutW (fgSimShpW nNext, n0N) 3699000000 299000000 2000000 0)
    (evalCompR_mapCs pqSigDdhHooksDom true (patGenSpk.map fgCapPatTag) (.cons (fgParams2Shp, (fgSimShpW n0N, (n0N, (n0N, n0N)))) .nil) (a1gGenSpk2LegCH F))).trans ?_
  as_aux_lemma => krfl
private theorem legGenSpk_short (F : AuthKindFuels) :
    sdShC patGenSpk (.cons (fgParams2Shp, (fgSimShpW n0N, (n0N, (n0N, n0N)))) .nil) (lCs (a1gGenSpk2LegCH F)) := by
  dsimp only [sdShC, lCs]
  refine (congrArg checkShort
    (evalCompR_mapCs pqSigDdhHooksShort true (patGenSpk.map fgCapPatTag) (.cons (fgParams2Shp, (fgSimShpW n0N, (n0N, (n0N, n0N)))) .nil) (a1gGenSpk2LegCH F))).trans ?_
  as_aux_lemma => krfl
private theorem legGenSpk_hon (S : Setup) (F : AuthKindFuels) :
    sdHonC (respBaseOutH S) (fgSimShpH nNext, n0N) patGenSpk (.cons (fgParams2Shp, (fgSimShpH n0N, (n0N, (n0N, n0N)))) .nil) (lCs (a1gGenSpk2LegCH F)) := by
  dsimp only [sdHonC, lCs]
  refine (congrArg (checkHon2 (respBaseOutH S) (fgSimShpH nNext, n0N))
    (evalCompR_mapCs pqSigDdhHooksHonest true (patGenSpk.map fgCapPatTag) (.cons (fgParams2Shp, (fgSimShpH n0N, (n0N, (n0N, n0N)))) .nil) (a1gGenSpk2LegCH F))).trans ?_
  as_aux_lemma => krfl

private abbrev patGenOpk : List FgCapPat := [.o1]
private theorem legGenOpk_caps (S : Setup) (F : AuthKindFuels) : sdCapsC S F patGenOpk (lGdh (fgGenOpkLegC F)) := by
  dsimp only [sdCapsC, lGdh]; refine (compLoopCaps_mapGdh (fgGenOpkLegC F)).trans ?_; as_aux_lemma => krfl
private theorem legGenOpk_lits (F : AuthKindFuels) : sdLitsC (lGdh (fgGenOpkLegC F)) := by
  dsimp only [sdLitsC, lGdh]; refine (compLitsLeBI_mapGdh (2 ^ 32) (fgGenOpkLegC F)).trans ?_; as_aux_lemma => krfl
private theorem legGenOpk_dom (F : AuthKindFuels) :
    sdDomC respOnOutW (fgSimShpW nNext) 3699000000 299000000 2000000 0 patGenOpk (.cons (fgSimShpW n0N, (n0N, (n0N, n0N))) .nil) (lGdh (fgGenOpkLegC F)) := by
  dsimp only [sdDomC, lGdh]
  refine (congrArg (checkWp2 respOnOutW (fgSimShpW nNext) 3699000000 299000000 2000000 0)
    (evalCompR_mapGdh pqSigDdhHooksDom true (patGenOpk.map fgCapPatTag) (.cons (fgSimShpW n0N, (n0N, (n0N, n0N))) .nil) (fgGenOpkLegC F))).trans ?_
  as_aux_lemma => krfl
private theorem legGenOpk_short (F : AuthKindFuels) :
    sdShC patGenOpk (.cons (fgSimShpW n0N, (n0N, (n0N, n0N))) .nil) (lGdh (fgGenOpkLegC F)) := by
  dsimp only [sdShC, lGdh]
  refine (congrArg checkShort
    (evalCompR_mapGdh pqSigDdhHooksShort true (patGenOpk.map fgCapPatTag) (.cons (fgSimShpW n0N, (n0N, (n0N, n0N))) .nil) (fgGenOpkLegC F))).trans ?_
  as_aux_lemma => krfl
private theorem legGenOpk_hon (S : Setup) (F : AuthKindFuels) :
    sdHonC (respBaseOutH S) (fgSimShpH nNext) patGenOpk (.cons (fgSimShpH n0N, (n0N, (n0N, n0N))) .nil) (lGdh (fgGenOpkLegC F)) := by
  dsimp only [sdHonC, lGdh]
  refine (congrArg (checkHon2 (respBaseOutH S) (fgSimShpH nNext))
    (evalCompR_mapGdh pqSigDdhHooksHonest true (patGenOpk.map fgCapPatTag) (.cons (fgSimShpH n0N, (n0N, (n0N, n0N))) .nil) (fgGenOpkLegC F))).trans ?_
  as_aux_lemma => krfl

private abbrev patRegister : List FgCapPat := []
private theorem legRegister_caps (S : Setup) (F : AuthKindFuels) : sdCapsC S F patRegister (lGdh fgRegisterLegC) := by
  dsimp only [sdCapsC, lGdh]; refine (compLoopCaps_mapGdh fgRegisterLegC).trans ?_; as_aux_lemma => krfl
private theorem legRegister_lits : sdLitsC (lGdh fgRegisterLegC) := by
  dsimp only [sdLitsC, lGdh]; refine (compLitsLeBI_mapGdh (2 ^ 32) fgRegisterLegC).trans ?_; as_aux_lemma => krfl
private theorem legRegister_dom :
    sdDomC respOnOutW (fgSimShpW nNext) 3699000000 299000000 2000000 0 patRegister (.cons (fgSimShpW n0N, bMaxM) .nil) (lGdh fgRegisterLegC) := by
  dsimp only [sdDomC, lGdh]
  refine (congrArg (checkWp2 respOnOutW (fgSimShpW nNext) 3699000000 299000000 2000000 0)
    (evalCompR_mapGdh pqSigDdhHooksDom true (patRegister.map fgCapPatTag) (.cons (fgSimShpW n0N, bMaxM) .nil) fgRegisterLegC)).trans ?_
  as_aux_lemma => krfl
private theorem legRegister_short :
    sdShC patRegister (.cons (fgSimShpW n0N, bMaxM) .nil) (lGdh fgRegisterLegC) := by
  dsimp only [sdShC, lGdh]
  refine (congrArg checkShort
    (evalCompR_mapGdh pqSigDdhHooksShort true (patRegister.map fgCapPatTag) (.cons (fgSimShpW n0N, bMaxM) .nil) fgRegisterLegC)).trans ?_
  as_aux_lemma => krfl
private theorem legRegister_hon (S : Setup) :
    sdHonC (respBaseOutH S) (fgSimShpH nNext) patRegister (.cons (fgSimShpH n0N, bMaxM) .nil) (lGdh fgRegisterLegC) := by
  dsimp only [sdHonC, lGdh]
  refine (congrArg (checkHon2 (respBaseOutH S) (fgSimShpH nNext))
    (evalCompR_mapGdh pqSigDdhHooksHonest true (patRegister.map fgCapPatTag) (.cons (fgSimShpH n0N, bMaxM) .nil) fgRegisterLegC)).trans ?_
  as_aux_lemma => krfl

private abbrev patSendH : List FgCapPat :=
  [.o1, .o1, .minOnNdh, .minOnNdh, .o1, .minOnNdh, .o1, .minOnNdh, .o1, .minOnNdh, .minOnNdh,
   .o1, .r1, .r1, .o1, .o1]
private theorem legSendH_caps (S : Setup) (F : AuthKindFuels) (opk : Bool) : sdCapsC S F patSendH (lGdh (fgSend2ShadowCH S F opk)) := by
  dsimp only [sdCapsC, lGdh]; refine (compLoopCaps_mapGdh (fgSend2ShadowCH S F opk)).trans ?_; cases opk <;> as_aux_lemma => krfl
private theorem legSendH_lits (S : Setup) (F : AuthKindFuels) (opk : Bool) : sdLitsC (lGdh (fgSend2ShadowCH S F opk)) := by
  dsimp only [sdLitsC, lGdh]; refine (compLitsLeBI_mapGdh (2 ^ 32) (fgSend2ShadowCH S F opk)).trans ?_; cases opk <;> as_aux_lemma => krfl
private theorem legSendH_dom (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    sdDomC respOnOutW (fgSimShpW nNext, fgSessAuxShp nNext) 3699000000 299000000 2000000 0 patSendH
      (.cons (fgParams2Shp, (fgSimShpW n0N, (fgSessAuxShp n0N, sendShW))) .nil) (lGdh (fgSend2ShadowCH S F opk)) := by
  dsimp only [sdDomC, lGdh]
  refine (congrArg (checkWp2 respOnOutW (fgSimShpW nNext, fgSessAuxShp nNext) 3699000000 299000000 2000000 0)
    (evalCompR_mapGdh pqSigDdhHooksDom true (patSendH.map fgCapPatTag)
      (.cons (fgParams2Shp, (fgSimShpW n0N, (fgSessAuxShp n0N, sendShW))) .nil) (fgSend2ShadowCH S F opk))).trans ?_
  cases opk <;> as_aux_lemma => krfl
private theorem legSendH_short (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    sdShC patSendH (.cons (fgParams2Shp, (fgSimShpW n0N, (fgSessAuxShp n0N, sendShW))) .nil) (lGdh (fgSend2ShadowCH S F opk)) := by
  dsimp only [sdShC, lGdh]
  refine (congrArg checkShort
    (evalCompR_mapGdh pqSigDdhHooksShort true (patSendH.map fgCapPatTag)
      (.cons (fgParams2Shp, (fgSimShpW n0N, (fgSessAuxShp n0N, sendShW))) .nil) (fgSend2ShadowCH S F opk))).trans ?_
  cases opk <;> as_aux_lemma => krfl
private theorem legSendH_hon (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    sdHonC (respSendOutH S) (fgSimShpH nNext, fgSessAuxShp nNext) patSendH
      (.cons (fgParams2Shp, (fgSimShpH n0N, (fgSessAuxShp n0N, sendShH))) .nil) (lGdh (fgSend2ShadowCH S F opk)) := by
  dsimp only [sdHonC, lGdh]
  refine (congrArg (checkHon2 (respSendOutH S) (fgSimShpH nNext, fgSessAuxShp nNext))
    (evalCompR_mapGdh pqSigDdhHooksHonest true (patSendH.map fgCapPatTag)
      (.cons (fgParams2Shp, (fgSimShpH n0N, (fgSessAuxShp n0N, sendShH))) .nil) (fgSend2ShadowCH S F opk))).trans ?_
  cases opk <;> as_aux_lemma => krfl

private abbrev patRecv (opk : Bool) : List FgCapPat :=
  if opk then [.o1, .minOnNdh, .o1, .o1, .o1, .o1, .o1, .r1, .r1, .minOnNdh, .o1]
  else [.o1, .minOnNdh, .o1, .o1, .o1, .o1, .r1, .r1, .minOnNdh]
private theorem legRecv_caps (S : Setup) (F : AuthKindFuels) (opk : Bool) : sdCapsC S F (patRecv opk) (lGdh (fgRecvShadowB S F opk)) := by
  dsimp only [sdCapsC, lGdh]; refine (compLoopCaps_mapGdh (fgRecvShadowB S F opk)).trans ?_; cases opk <;> as_aux_lemma => krfl
private theorem legRecv_lits (S : Setup) (F : AuthKindFuels) (opk : Bool) : sdLitsC (lGdh (fgRecvShadowB S F opk)) := by
  dsimp only [sdLitsC, lGdh]; refine (compLitsLeBI_mapGdh (2 ^ 32) (fgRecvShadowB S F opk)).trans ?_; cases opk <;> as_aux_lemma => krfl
private theorem legRecv_dom (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    sdDomC respOnOutW (fgSimShpW nNext, fgSessAuxShp nNext) 3699000000 299000000 2000000 0 (patRecv opk)
      (.cons (fgSimShpW n0N, (fgSessAuxShp n0N, recvShW)) .nil) (lGdh (fgRecvShadowB S F opk)) := by
  dsimp only [sdDomC, lGdh]
  refine (congrArg (checkWp2 respOnOutW (fgSimShpW nNext, fgSessAuxShp nNext) 3699000000 299000000 2000000 0)
    (evalCompR_mapGdh pqSigDdhHooksDom true ((patRecv opk).map fgCapPatTag)
      (.cons (fgSimShpW n0N, (fgSessAuxShp n0N, recvShW)) .nil) (fgRecvShadowB S F opk))).trans ?_
  cases opk <;> as_aux_lemma => krfl
private theorem legRecv_short (S : Setup) (F : AuthKindFuels) (opk : Bool) (i : Fin 3) :
    sdShC (patRecv opk) (.cons (fgSimShpW n0N, (fgSessAuxShp n0N, recvSh3 i)) .nil) (lGdh (fgRecvShadowB S F opk)) := by
  dsimp only [sdShC, lGdh]
  refine (congrArg checkShort
    (evalCompR_mapGdh pqSigDdhHooksShort true ((patRecv opk).map fgCapPatTag)
      (.cons (fgSimShpW n0N, (fgSessAuxShp n0N, recvSh3 i)) .nil) (fgRecvShadowB S F opk))).trans ?_
  cases opk <;> fin_cases i <;> as_aux_lemma => krfl
private theorem legRecv_hon (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    sdHonC (respRecvOutH S) (fgSimShpH nNext, fgSessAuxShp nNext) (patRecv opk)
      (.cons (fgSimShpH n0N, (fgSessAuxShp n0N, recvShH)) .nil) (lGdh (fgRecvShadowB S F opk)) := by
  dsimp only [sdHonC, lGdh]
  refine (congrArg (checkHon2 (respRecvOutH S) (fgSimShpH nNext, fgSessAuxShp nNext))
    (evalCompR_mapGdh pqSigDdhHooksHonest true ((patRecv opk).map fgCapPatTag)
      (.cons (fgSimShpH n0N, (fgSessAuxShp n0N, recvShH)) .nil) (fgRecvShadowB S F opk))).trans ?_
  cases opk <;> as_aux_lemma => krfl
private theorem legRecv_shortKem_hon (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    sdHonC (respRecvShortKemOutH S) (fgSimShpH nNext, fgSessAuxShp nNext) (patRecv opk)
      (.cons (fgSimShpH n0N, (fgSessAuxShp n0N, recvShShortH)) .nil) (lGdh (fgRecvShadowB S F opk)) := by
  dsimp only [sdHonC, lGdh]
  refine (congrArg (checkHon2 (respRecvShortKemOutH S) (fgSimShpH nNext, fgSessAuxShp nNext))
    (evalCompR_mapGdh pqSigDdhHooksHonest true ((patRecv opk).map fgCapPatTag)
      (.cons (fgSimShpH n0N, (fgSessAuxShp n0N, recvShShortH)) .nil) (fgRecvShadowB S F opk))).trans ?_
  cases opk <;> as_aux_lemma => krfl

end DirectLegCerts

theorem auxSessSlice_ok {w M N0 : ℕ} {Γ : List SdT}
    (auxE : AtExpr Γ fgAuthShadowAuxTy) (ρ : Env Γ)
    (hF : EwF w auxE ρ) (hW : exprWork (SdOpX w) auxE ρ = 0)
    (hS : SatR w M N0 (fgAuxShpW n0N) (auxE.eval ρ)) :
    EwF w (auxSessSliceE auxE) ρ ∧
      SatR w M N0 (fgSessAuxShp n0N)
        ((auxSessSliceE auxE).eval ρ) ∧
      exprWork (SdOpX w) (auxSessSliceE auxE) ρ = 0 :=
  ⟨⟨hF, trivial, trivial, trivial, trivial⟩, ⟨hS.1, hS.2.1, hS.2.2.2.1, hS.2.2.2.2.1⟩, by
    simp [auxSessSliceE, auxFgSessE, auxFgCtrE, auxFgRootSessE, auxFgRootCtrE, exprWork, Expr.v0, hW]⟩

theorem auxPutSessSlice_ok {w M N0 : ℕ} {Γ : List SdT}
    (auxE : AtExpr Γ fgAuthShadowAuxTy)
    (sauxE : AtExpr Γ (embedTy sessAuxLegTy)) (ρ : Env Γ)
    (hF1 : EwF w auxE ρ) (hW1 : exprWork (SdOpX w) auxE ρ = 0)
    (hS1 : SatR w M N0 (fgAuxShpW n0N) (auxE.eval ρ))
    (hF2 : EwF w sauxE ρ) (hW2 : exprWork (SdOpX w) sauxE ρ = 0)
    (hS2 : SatR w M N0 (fgSessAuxShp nNext) (sauxE.eval ρ)) :
    EwF w (auxPutSessSliceE auxE sauxE) ρ ∧
      SatR w M N0 (fgAuxShpW nNext)
        ((auxPutSessSliceE auxE sauxE).eval ρ) ∧
      exprWork (SdOpX w) (auxPutSessSliceE auxE sauxE) ρ = 0 := by
  have h1 : SatR w M N0 (fgRoAvlShp nNext) (auxE.eval ρ).2.2.1 :=
    sat_of_le (by krfl) hS1.2.2.1
  have h2 : SatR w M N0 (fgRootRoAvlShp nNext)
      (auxE.eval ρ).2.2.2.2.2.1 := sat_of_le (by krfl) hS1.2.2.2.2.2.1
  have h3 : SatR w M N0 (fgRawAvlShp nNext)
      (auxE.eval ρ).2.2.2.2.2.2 := sat_of_le (by krfl) hS1.2.2.2.2.2.2
  exact ⟨⟨⟨hF1, hF2⟩, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩,
    ⟨hS2.1, hS2.2.1, h1, hS2.2.2.1, hS2.2.2.2, h2, h3⟩, by
      simp [auxPutSessSliceE, fgAuxMkE, auxFgRoAvlE, auxFgRootRoAvlE, auxRawAvlE, exprWork, Expr.v0, hW1, hW2]⟩

theorem fgAux_to_nNext {w M N0 : ℕ} {aux : fgAuthShadowAuxTy.denote}
    (h : SatR w M N0 (fgAuxShpW n0N) aux) :
    SatR w M N0 (fgAuxShpW nNext) aux :=
  sat_of_le (by krfl) h

theorem renSucc_ok {w : ℕ} {Γ : List SdT} {a t : SdT}
    (e : AtExpr Γ t) (x : a.denote) (ρ : Env Γ) :
    (exprRename Var.succ e).eval (.cons x ρ) = e.eval ρ ∧
      (EwF w e ρ → EwF w (exprRename Var.succ e) (.cons x ρ)) ∧
      exprWork (SdOpX w) (exprRename Var.succ e) (.cons x ρ) =
        exprWork (SdOpX w) e ρ := by
  have hp : pullEnv (.cons x ρ) (fun ⦃_⦄ => Var.succ (u := a)) = ρ := pullEnv_of_get _ _ _ fun _ _ => rfl
  exact ⟨by rw [exprRename_eval_pull, hp], fun h => exprRename_fits_pull Var.succ e _ (by rwa [hp]),
    by rw [exprRename_work_pull, hp]⟩

theorem renSuccSA {w : ℕ} {Γ : List SdT} {t : SdT}
    (e : AtExpr Γ t) (x : (Ty.prod .nat fgAuthShadowAuxTy).denote) (ρ : Env Γ) :
    (exprRename Var.succ e).eval (.cons (t := .prod .nat fgAuthShadowAuxTy) x ρ) = e.eval ρ ∧
      (EwF w e ρ → EwF w (exprRename Var.succ e) (.cons (t := .prod .nat fgAuthShadowAuxTy) x ρ)) ∧
      exprWork (SdOpX w) (exprRename Var.succ e) (.cons (t := .prod .nat fgAuthShadowAuxTy) x ρ) =
        exprWork (SdOpX w) e ρ :=
  renSucc_ok (w := w) (a := .prod .nat fgAuthShadowAuxTy) e x ρ

theorem envFitsW_singleton {w : ℕ} {a : SdT} {x : a.denote}
    (hx : VfW w a x) : EfW w (.cons (t := a) x .nil) := ⟨hx, trivial⟩

theorem absEnvSat_singleton {w M N0 : ℕ} {a : SdT} {s : RShp a} {x : a.denote}
    (hx : AbsVal.Sat pqBaseAbs w a (RShp.toAbsVal M 0 N0 a s) x) :
    AbsEnv.Sat pqBaseAbs w (REnv.toAbsEnv M 0 N0 (.cons s .nil)) (.cons (t := a) x .nil) :=
  ⟨hx, trivial⟩

abbrev fgCorePost (w M N0 : ℕ) (rS : RShp authRespAtomicTy)
    (simS : RShp (embedTy fgSimTy)) (o : fgCoreOutTy.denote) : Prop :=
  SatR w M N0 rS o.1 ∧ SatR w M N0 (simS, n0N) o.2.1 ∧ SatR w M N0 (fgAuxShpW nNext) o.2.2

/-- Polymorphic core-leg lifter through `.bind (.ret (.pair sigBE auxE)) (.bind (liftGdh1 leg argE) (.ret retE))`. -/
private theorem fgCoreWrapGdh {w : ℕ} {A : AnsPred SdI}
    {Q : ∀ g : SdI.Tag, (SdI.dom g).denote → Prop}
    {W : SiteD pqAtomicOps SdI} {Γ : List SdT} {a bTy : Ty pqSig}
    (leg : Comp pqxdhOps pqGapDhIface [a] bTy)
    (sigBE : AtExpr Γ .nat) (auxE : AtExpr Γ fgAuthShadowAuxTy)
    (argE : AtExpr (.prod .nat fgAuthShadowAuxTy :: Γ) (embedTy a))
    (retE : AtExpr (embedTy bTy :: .prod .nat fgAuthShadowAuxTy :: Γ) fgCoreOutTy)
    (ρ : Env Γ) (hF : EfW w ρ)
    (hsigF : EwF w sigBE ρ) (hauxF : EwF w auxE ρ) {wSA wArg : ℕ}
    (hsaW : exprWork W.f (.pair sigBE auxE) ρ ≤ wSA)
    (hargF : EwF w argE (Env.cons (t := .prod .nat fgAuthShadowAuxTy) (sigBE.eval ρ, auxE.eval ρ) ρ))
    (hargW : exprWork W.f argE (Env.cons (t := .prod .nat fgAuthShadowAuxTy) (sigBE.eval ρ, auxE.eval ρ) ρ) ≤ wArg)
    {P0 : (embedTy bTy).denote → Prop} {P : fgCoreOutTy.denote → Prop} {CapOK : ℕ → Prop}
    (hLeg : ∃ wLeg, CapOK wLeg ∧ CompOkAt SdI w A Q W (lGdh leg)
      (.cons (argE.eval (Env.cons (t := .prod .nat fgAuthShadowAuxTy) (sigBE.eval ρ, auxE.eval ρ) ρ)) .nil) P0 wLeg)
    (hRet : ∀ y, P0 y →
      let ρ2 : Env _ := .cons y (Env.cons (t := .prod .nat fgAuthShadowAuxTy) (sigBE.eval ρ, auxE.eval ρ) ρ)
      EwF w retE ρ2 ∧ P (retE.eval ρ2) ∧ exprWork W.f retE ρ2 ≤ 0) :
    ∃ wLeg, CapOK wLeg ∧ CompOkAt SdI w A Q W
      (.bind (.ret (.pair sigBE auxE)) (.bind (liftGdh1 leg argE) (.ret retE)))
      ρ P (wSA + (wArg + wLeg)) :=
  let ⟨wLeg, hCap, hL⟩ := hLeg
  ⟨wLeg, hCap, compOkAt_mono (compOkAt_bind hF
    (compOkAt_ret (e := .pair sigBE auxE) (P := fun x => x = (sigBE.eval ρ, auxE.eval ρ))
      ⟨hsigF, hauxF⟩ rfl hsaW)
    fun x hfx hx => by
      subst hx
      exact compOkAt_bind ⟨hfx, hF⟩ (compOkAt_liftGdh1 leg argE _ ⟨hfx, hF⟩ hargF hargW hL)
        fun y _ hy => let ⟨hf, hp, hw⟩ := hRet y hy; compOkAt_ret (cap := 0) hf hp hw)
    (fun _ h => h) (by omega)⟩

private theorem fgSliceRetWork {w : ℕ} {Γ : List SdT}
    (W : SiteD pqAtomicOps SdI)
    (ρ2 : Env (embedTy (.prod authRespTy (.prod fgSimTy sessAuxLegTy)) :: .prod .nat fgAuthShadowAuxTy :: Γ)) :
    let retE : AtExpr (embedTy (.prod authRespTy (.prod fgSimTy sessAuxLegTy)) :: .prod .nat fgAuthShadowAuxTy :: Γ) fgCoreOutTy :=
      .pair (.fst .v0) (.pair (.pair (.fst (.snd .v0)) (.fst .v1)) (auxPutSessSliceE (.snd .v1) (.snd (.snd .v0))))
    EwF w retE ρ2 ∧ exprWork W.f retE ρ2 ≤ 0 :=
  ⟨⟨trivial, ⟨trivial, trivial⟩, ⟨⟨trivial, trivial⟩, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩⟩,
   by simp [auxPutSessSliceE, fgAuxMkE, auxFgRoAvlE, auxFgRootRoAvlE, auxRawAvlE, exprWork, Expr.v0, Expr.v1]⟩

/-- Polymorphic `liftCs1` core-leg lifter (`a1gGenSpk2LegCH`). -/
private theorem fgCoreWrapCs1 {w : ℕ} {A : AnsPred SdI}
    {Q : ∀ g : SdI.Tag, (SdI.dom g).denote → Prop}
    {W : SiteD pqAtomicOps SdI} {Γ : List SdT} {a : Ty pqSig}
    (leg : Comp pqxdhOps pqSigAndDdhIface [a] (.prod authRespTy (.prod fgSimTy .nat)))
    (auxE : AtExpr Γ fgAuthShadowAuxTy) (argE : AtExpr (fgAuthShadowAuxTy :: Γ) (embedTy a))
    (ρ : Env Γ) (hF : EfW w ρ) (hauxF : EwF w auxE ρ) {wAux wArg : ℕ}
    (hauxW : exprWork W.f auxE ρ ≤ wAux) (hargF : EwF w argE (.cons (auxE.eval ρ) ρ))
    (hargW : exprWork W.f argE (.cons (auxE.eval ρ) ρ) ≤ wArg)
    {P0 : (Ty.prod ArTy (.prod (embedTy fgSimTy) .nat)).denote → Prop}
    {P : fgCoreOutTy.denote → Prop} {CapOK : ℕ → Prop}
    (hLeg : ∃ wLeg, CapOK wLeg ∧ CompOkAt SdI w A Q W (lCs leg)
      (.cons (argE.eval (.cons (auxE.eval ρ) ρ)) .nil) P0 wLeg)
    (hPost : ∀ y, P0 y → P (y.1, y.2, auxE.eval ρ)) :
    ∃ wLeg, CapOK wLeg ∧ CompOkAt SdI w A Q W
      (.bind (.ret auxE) (.bind (liftCs1 leg argE) (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v1)))))
      ρ P (wAux + (wArg + wLeg)) :=
  let ⟨wLeg, hCap, hL⟩ := hLeg
  ⟨wLeg, hCap, compOkAt_mono (compOkAt_bind hF
    (compOkAt_ret (P := fun x => x = auxE.eval ρ) hauxF rfl hauxW)
    fun x hfx hx => by
      subst hx
      exact compOkAt_bind ⟨hfx, hF⟩ (compOkAt_liftCs1 (wA := wArg) leg argE _ ⟨hfx, hF⟩ hargF hargW hL)
        fun y _ hy => compOkAt_ret (cap := 0) ⟨trivial, trivial, trivial⟩ (hPost y hy) le_rfl)
    (fun _ h => h) (by omega)⟩

/-- Polymorphic builder for 2-arg `(simE, xE)` core arms (`corrupt`, `genOPK`, `registerKey`). -/
private theorem fgCorePair2 {w : ℕ} {A : AnsPred SdI}
    {Q : ∀ g : SdI.Tag, (SdI.dom g).denote → Prop}
    {W : SiteD pqAtomicOps SdI} {xTy : Ty pqSig}
    (leg : Comp pqxdhOps pqGapDhIface [.prod fgSimTy xTy] (.prod authRespTy fgSimTy))
    {Γ : List SdT}
    (simE : AtExpr Γ (embedTy fgSimTy)) (sigBE : AtExpr Γ .nat)
    (auxE : AtExpr Γ fgAuthShadowAuxTy) (xE : AtExpr Γ (embedTy xTy))
    (ρ : Env Γ) (hF : EfW w ρ) (hsimF : EwF w simE ρ)
    (hsigF : EwF w sigBE ρ) (hauxF : EwF w auxE ρ) (hxF : EwF w xE ρ)
    {wSA wArg : ℕ} (hsaW : exprWork W.f (.pair sigBE auxE) ρ ≤ wSA)
    (hargW : exprWork W.f (.pair (exprRename Var.succ simE) (exprRename Var.succ xE))
      (Env.cons (t := .prod .nat fgAuthShadowAuxTy) (sigBE.eval ρ, auxE.eval ρ) ρ) ≤ wArg)
    {P0 : (Ty.prod ArTy (embedTy fgSimTy)).denote → Prop} {P : fgCoreOutTy.denote → Prop}
    {CapOK : ℕ → Prop}
    (hLeg : VfW w (.prod (embedTy fgSimTy) (embedTy xTy)) (simE.eval ρ, xE.eval ρ) →
      ∃ wLeg, CapOK wLeg ∧ CompOkAt SdI w A Q W (lGdh leg)
        (.cons (simE.eval ρ, xE.eval ρ) .nil) P0 wLeg)
    (hPost : ∀ y, P0 y → P (y.1, (y.2, sigBE.eval ρ), auxE.eval ρ)) :
    ∃ wLeg, CapOK wLeg ∧ CompOkAt SdI w A Q W
      (.bind (.ret (.pair sigBE auxE))
        (.bind (liftGdh1 leg (.pair (exprRename Var.succ simE) (exprRename Var.succ xE)))
          (.ret (.pair (.fst .v0) (.pair (.pair (.snd .v0) (.fst .v1)) (.snd .v1))))))
      ρ P (wSA + (wArg + wLeg)) := by
  have h1 := renSuccSA (w := w) simE (sigBE.eval ρ, auxE.eval ρ) ρ
  have h2 := renSuccSA (w := w) xE (sigBE.eval ρ, auxE.eval ρ) ρ
  let argE : AtExpr (.prod .nat fgAuthShadowAuxTy :: Γ) (.prod (embedTy fgSimTy) (embedTy xTy)) :=
    .pair (exprRename Var.succ simE) (exprRename Var.succ xE)
  have hEv : argE.eval (Env.cons (t := .prod .nat fgAuthShadowAuxTy) (sigBE.eval ρ, auxE.eval ρ) ρ) =
      (simE.eval ρ, xE.eval ρ) := by dsimp only [argE, Expr.eval]; rw [h1.1, h2.1]
  exact fgCoreWrapGdh leg sigBE auxE argE (.pair (.fst .v0) (.pair (.pair (.snd .v0) (.fst .v1)) (.snd .v1)))
    ρ hF hsigF hauxF hsaW ⟨h1.2.1 hsimF, h2.2.1 hxF⟩ hargW
    (by rw [hEv]; exact hLeg ⟨exprFitsW_val w sEnc simE ρ hF hsimF, exprFitsW_val w sEnc xE ρ hF hxF⟩)
    fun y hy => ⟨⟨trivial, ⟨trivial, trivial⟩, trivial⟩, hPost y hy, le_rfl⟩

/-- Polymorphic builder for `fgCoreArm_initPrin`. -/
private theorem fgCoreInitPrin {w : ℕ} {F : AuthKindFuels} {A : AnsPred SdI}
    {Q : ∀ g : SdI.Tag, (SdI.dom g).denote → Prop}
    {W : SiteD pqAtomicOps SdI} {Γ : List SdT}
    (paE : AtExpr Γ (embedTy a1gParams2Ty)) (simE : AtExpr Γ (embedTy fgSimTy))
    (sigBE : AtExpr Γ .nat) (auxE : AtExpr Γ fgAuthShadowAuxTy)
    (uE : AtExpr Γ .nat) (ρ : Env Γ) (hF : EfW w ρ)
    (hpaF : EwF w paE ρ) (hsimF : EwF w simE ρ)
    (hsigF : EwF w sigBE ρ) (hauxF : EwF w auxE ρ) (huF : EwF w uE ρ)
    {wSA wArg : ℕ} (hsaW : exprWork W.f (.pair sigBE auxE) ρ ≤ wSA)
    (hargW : exprWork W.f (.pair (exprRename Var.succ paE) (.pair (exprRename Var.succ simE) (exprRename Var.succ uE)))
      (Env.cons (t := .prod .nat fgAuthShadowAuxTy) (sigBE.eval ρ, auxE.eval ρ) ρ) ≤ wArg)
    {P0 : (Ty.prod ArTy (embedTy fgSimTy)).denote → Prop} {P : fgCoreOutTy.denote → Prop}
    {CapOK : ℕ → Prop}
    (hLeg : VfW w (embedTy (.prod a1gParams2Ty (.prod fgSimTy .nat))) (paE.eval ρ, simE.eval ρ, uE.eval ρ) →
      ∃ wLeg, CapOK wLeg ∧ CompOkAt SdI w A Q W (lGdh (a1gInitPrin2LegC F))
        (.cons (paE.eval ρ, simE.eval ρ, uE.eval ρ) .nil) P0 wLeg)
    (hPost : ∀ y, P0 y → P (y.1, (y.2, sigBE.eval ρ), auxE.eval ρ)) :
    ∃ wLeg, CapOK wLeg ∧ CompOkAt SdI w A Q W
      (fgCoreArm_initPrin F paE simE sigBE auxE uE) ρ P (wSA + (wArg + wLeg)) := by
  have h1 := renSuccSA (w := w) paE (sigBE.eval ρ, auxE.eval ρ) ρ
  have h2 := renSuccSA (w := w) simE (sigBE.eval ρ, auxE.eval ρ) ρ
  have h3 := renSuccSA (w := w) uE (sigBE.eval ρ, auxE.eval ρ) ρ
  let argE : AtExpr (.prod .nat fgAuthShadowAuxTy :: Γ) (embedTy (.prod a1gParams2Ty (.prod fgSimTy .nat))) :=
    .pair (exprRename Var.succ paE) (.pair (exprRename Var.succ simE) (exprRename Var.succ uE))
  have hEv : argE.eval (Env.cons (t := .prod .nat fgAuthShadowAuxTy) (sigBE.eval ρ, auxE.eval ρ) ρ) =
      (paE.eval ρ, simE.eval ρ, uE.eval ρ) := by dsimp only [argE, Expr.eval]; rw [h1.1, h2.1, h3.1]
  exact fgCoreWrapGdh (a1gInitPrin2LegC F) sigBE auxE argE
    (.pair (.fst .v0) (.pair (.pair (.snd .v0) (.fst .v1)) (.snd .v1)))
    ρ hF hsigF hauxF hsaW ⟨h1.2.1 hpaF, h2.2.1 hsimF, h3.2.1 huF⟩ hargW
    (by rw [hEv]; exact hLeg ⟨exprFitsW_val w sEnc paE ρ hF hpaF, exprFitsW_val w sEnc simE ρ hF hsimF, exprFitsW_val w sEnc uE ρ hF huF⟩)
    fun y hy => ⟨⟨trivial, ⟨trivial, trivial⟩, trivial⟩, hPost y hy, le_rfl⟩

/-- Polymorphic builder for `fgCoreArm_genSPKH`. -/
private theorem fgCoreGenSPKH {w : ℕ} {F : AuthKindFuels} {A : AnsPred SdI}
    {Q : ∀ g : SdI.Tag, (SdI.dom g).denote → Prop}
    {W : SiteD pqAtomicOps SdI} {Γ : List SdT}
    (paE : AtExpr Γ (embedTy a1gParams2Ty)) (simE : AtExpr Γ (embedTy fgSimTy))
    (sigBE : AtExpr Γ .nat) (auxE : AtExpr Γ fgAuthShadowAuxTy)
    (xE : AtExpr Γ (.prod .nat .nat)) (ρ : Env Γ) (hF : EfW w ρ)
    (hpaF : EwF w paE ρ) (hsimF : EwF w simE ρ)
    (hsigF : EwF w sigBE ρ) (hauxF : EwF w auxE ρ) (hxF : EwF w xE ρ)
    {wAux wArg : ℕ} (hauxW : exprWork W.f auxE ρ ≤ wAux)
    (hargW : exprWork W.f (.pair (exprRename Var.succ paE) (.pair (exprRename Var.succ simE)
        (.pair (exprRename Var.succ sigBE) (exprRename Var.succ xE)))) (.cons (auxE.eval ρ) ρ) ≤ wArg)
    {P0 : (Ty.prod ArTy (.prod (embedTy fgSimTy) .nat)).denote → Prop}
    {P : fgCoreOutTy.denote → Prop} {CapOK : ℕ → Prop}
    (hLeg : VfW w (embedTy (.prod a1gParams2Ty (.prod fgSimTy (.prod .nat (.prod .nat .nat)))))
        (paE.eval ρ, simE.eval ρ, sigBE.eval ρ, xE.eval ρ) →
      ∃ wLeg, CapOK wLeg ∧ CompOkAt SdI w A Q W (lCs (a1gGenSpk2LegCH F))
        (.cons (paE.eval ρ, simE.eval ρ, sigBE.eval ρ, xE.eval ρ) .nil) P0 wLeg)
    (hPost : ∀ y, P0 y → P (y.1, y.2, auxE.eval ρ)) :
    ∃ wLeg, CapOK wLeg ∧ CompOkAt SdI w A Q W
      (fgCoreArm_genSPKH F paE simE sigBE auxE xE) ρ P (wAux + (wArg + wLeg)) := by
  have h1 := renSucc_ok (w := w) paE (auxE.eval ρ) ρ
  have h2 := renSucc_ok (w := w) simE (auxE.eval ρ) ρ
  have h3 := renSucc_ok (w := w) sigBE (auxE.eval ρ) ρ
  have h4 := renSucc_ok (w := w) xE (auxE.eval ρ) ρ
  let argE : AtExpr (fgAuthShadowAuxTy :: Γ) (embedTy (.prod a1gParams2Ty (.prod fgSimTy (.prod .nat (.prod .nat .nat))))) :=
    .pair (exprRename Var.succ paE) (.pair (exprRename Var.succ simE)
      (.pair (exprRename Var.succ sigBE) (exprRename Var.succ xE)))
  have hEv : argE.eval (.cons (auxE.eval ρ) ρ) =
      (paE.eval ρ, simE.eval ρ, sigBE.eval ρ, xE.eval ρ) := by dsimp only [argE, Expr.eval]; rw [h1.1, h2.1, h3.1, h4.1]
  exact fgCoreWrapCs1 (a1gGenSpk2LegCH F) auxE argE ρ hF hauxF hauxW ⟨h1.2.1 hpaF, h2.2.1 hsimF, h3.2.1 hsigF, h4.2.1 hxF⟩ hargW
    (by rw [hEv]; exact hLeg ⟨exprFitsW_val w sEnc paE ρ hF hpaF, exprFitsW_val w sEnc simE ρ hF hsimF,
      exprFitsW_val w sEnc sigBE ρ hF hsigF, exprFitsW_val w sEnc xE ρ hF hxF⟩) hPost

/-- Polymorphic builder for `fgCoreArm_sendH`. -/
private theorem fgCoreSendH {S : Setup} {F : AuthKindFuels} {opk : Bool} {w M N0 : ℕ}
    {A : AnsPred SdI}
    {Q : ∀ g : SdI.Tag, (SdI.dom g).denote → Prop}
    {W : SiteD pqAtomicOps SdI} {Γ : List SdT}
    (paE : AtExpr Γ (embedTy a1gParams2Ty)) (simE : AtExpr Γ (embedTy fgSimTy))
    (sigBE : AtExpr Γ .nat) (auxE : AtExpr Γ fgAuthShadowAuxTy)
    (xE : AtExpr Γ authSendQAtomicTy) (ρ : Env Γ) (hF : EfW w ρ)
    (hpaF : EwF w paE ρ) (hsimF : EwF w simE ρ)
    (hsigF : EwF w sigBE ρ) (hauxF : EwF w auxE ρ) (hxF : EwF w xE ρ)
    (hauxS : SatR w M N0 (fgAuxShpW n0N) (auxE.eval ρ))
    {wSA wArg : ℕ} (hsaW : exprWork W.f (.pair sigBE auxE) ρ ≤ wSA)
    (hargW : exprWork W.f (.pair (exprRename Var.succ paE) (.pair (exprRename Var.succ simE)
        (.pair (auxSessSliceE (.snd .v0)) (exprRename Var.succ xE))))
      (Env.cons (t := .prod .nat fgAuthShadowAuxTy) (sigBE.eval ρ, auxE.eval ρ) ρ) ≤ wArg)
    {P0 : (Ty.prod ArTy (.prod (embedTy fgSimTy) (embedTy sessAuxLegTy))).denote → Prop}
    {P : fgCoreOutTy.denote → Prop} {CapOK : ℕ → Prop}
    (hLeg :
      let sl := (auxSessSliceE (.snd .v0)).eval (Env.cons (t := .prod .nat fgAuthShadowAuxTy) (sigBE.eval ρ, auxE.eval ρ) ρ)
      VfW w (embedTy (.prod a1gParams2Ty (.prod fgSimTy (.prod sessAuxLegTy sendQTy))))
        (paE.eval ρ, simE.eval ρ, sl, xE.eval ρ) →
      SatR w M N0 (fgSessAuxShp n0N) sl →
      ∃ wLeg, CapOK wLeg ∧ CompOkAt SdI w A Q W (lGdh (fgSend2ShadowCH S F opk))
        (.cons (paE.eval ρ, simE.eval ρ, sl, xE.eval ρ) .nil) P0 wLeg)
    (hPost : ∀ y, P0 y →
      let ρ2 : Env _ := .cons y (Env.cons (t := .prod .nat fgAuthShadowAuxTy) (sigBE.eval ρ, auxE.eval ρ) ρ)
      P (y.1, (y.2.1, sigBE.eval ρ), (auxPutSessSliceE (.snd .v1) (.snd (.snd .v0))).eval ρ2)) :
    ∃ wLeg, CapOK wLeg ∧ CompOkAt SdI w A Q W
      (fgCoreArm_sendH S F opk paE simE sigBE auxE xE) ρ P (wSA + (wArg + wLeg)) := by
  let ρSA := Env.cons (t := .prod .nat fgAuthShadowAuxTy) (sigBE.eval ρ, auxE.eval ρ) ρ
  have h1 := renSuccSA (w := w) paE (sigBE.eval ρ, auxE.eval ρ) ρ
  have h2 := renSuccSA (w := w) simE (sigBE.eval ρ, auxE.eval ρ) ρ
  have h3 := renSuccSA (w := w) xE (sigBE.eval ρ, auxE.eval ρ) ρ
  have hSl := auxSessSlice_ok (.snd .v0) ρSA trivial rfl hauxS
  have hArgF : EwF w (.pair (exprRename Var.succ paE) (.pair (exprRename Var.succ simE)
      (.pair (auxSessSliceE (.snd .v0)) (exprRename Var.succ xE)))) ρSA := ⟨h1.2.1 hpaF, h2.2.1 hsimF, hSl.1, h3.2.1 hxF⟩
  have hEv : (Expr.pair (exprRename Var.succ paE) (.pair (exprRename Var.succ simE)
      (.pair (auxSessSliceE (.snd .v0)) (exprRename Var.succ xE)))).eval ρSA =
      (paE.eval ρ, simE.eval ρ, (auxSessSliceE (.snd .v0)).eval ρSA, xE.eval ρ) := by dsimp only [Expr.eval]; rw [h1.1, h2.1, h3.1]
  have hvArg := exprFitsW_val w sEnc _ _
    (envFitsW_cons (a := .prod .nat fgAuthShadowAuxTy) ⟨exprFitsW_val w sEnc _ ρ hF hsigF, exprFitsW_val w sEnc _ ρ hF hauxF⟩ hF) hArgF
  rw [hEv] at hvArg
  exact fgCoreWrapGdh (fgSend2ShadowCH S F opk) sigBE auxE _ _ ρ hF hsigF hauxF hsaW hArgF hargW
    (by rw [hEv]; exact hLeg hvArg hSl.2.1)
    fun y hy => let hR := fgSliceRetWork (w := w) W (.cons y ρSA); ⟨hR.1, hPost y hy, hR.2⟩

/-- Polymorphic builder for `fgCoreArm_recv`. -/
private theorem fgCoreRecv {S : Setup} {F : AuthKindFuels} {opk : Bool} {w M N0 : ℕ}
    {A : AnsPred SdI}
    {Q : ∀ g : SdI.Tag, (SdI.dom g).denote → Prop}
    {W : SiteD pqAtomicOps SdI} {Γ : List SdT}
    (simE : AtExpr Γ (embedTy fgSimTy)) (sigBE : AtExpr Γ .nat)
    (auxE : AtExpr Γ fgAuthShadowAuxTy) (xE : AtExpr Γ authRecvQAtomicTy)
    (ρ : Env Γ) (hF : EfW w ρ) (hsimF : EwF w simE ρ)
    (hsigF : EwF w sigBE ρ) (hauxF : EwF w auxE ρ) (hxF : EwF w xE ρ)
    (hauxS : SatR w M N0 (fgAuxShpW n0N) (auxE.eval ρ))
    {wSA wArg : ℕ} (hsaW : exprWork W.f (.pair sigBE auxE) ρ ≤ wSA)
    (hargW : exprWork W.f (.pair (exprRename Var.succ simE)
        (.pair (auxSessSliceE (.snd .v0)) (exprRename Var.succ xE)))
      (Env.cons (t := .prod .nat fgAuthShadowAuxTy) (sigBE.eval ρ, auxE.eval ρ) ρ) ≤ wArg)
    {P0 : (Ty.prod ArTy (.prod (embedTy fgSimTy) (embedTy sessAuxLegTy))).denote → Prop}
    {P : fgCoreOutTy.denote → Prop} {CapOK : ℕ → Prop}
    (hLeg :
      let sl := (auxSessSliceE (.snd .v0)).eval (Env.cons (t := .prod .nat fgAuthShadowAuxTy) (sigBE.eval ρ, auxE.eval ρ) ρ)
      VfW w (embedTy (.prod fgSimTy (.prod sessAuxLegTy recvQTy))) (simE.eval ρ, sl, xE.eval ρ) →
      SatR w M N0 (fgSessAuxShp n0N) sl →
      ∃ wLeg, CapOK wLeg ∧ CompOkAt SdI w A Q W (lGdh (fgRecvShadowB S F opk))
        (.cons (simE.eval ρ, sl, xE.eval ρ) .nil) P0 wLeg)
    (hPost : ∀ y, P0 y →
      let ρ2 : Env _ := .cons y (Env.cons (t := .prod .nat fgAuthShadowAuxTy) (sigBE.eval ρ, auxE.eval ρ) ρ)
      P (y.1, (y.2.1, sigBE.eval ρ), (auxPutSessSliceE (.snd .v1) (.snd (.snd .v0))).eval ρ2)) :
    ∃ wLeg, CapOK wLeg ∧ CompOkAt SdI w A Q W
      (fgCoreArm_recv S F opk simE sigBE auxE xE) ρ P (wSA + (wArg + wLeg)) := by
  let ρSA := Env.cons (t := .prod .nat fgAuthShadowAuxTy) (sigBE.eval ρ, auxE.eval ρ) ρ
  have h1 := renSuccSA (w := w) simE (sigBE.eval ρ, auxE.eval ρ) ρ
  have h2 := renSuccSA (w := w) xE (sigBE.eval ρ, auxE.eval ρ) ρ
  have hSl := auxSessSlice_ok (.snd .v0) ρSA trivial rfl hauxS
  have hArgF : EwF w (.pair (exprRename Var.succ simE)
      (.pair (auxSessSliceE (.snd .v0)) (exprRename Var.succ xE))) ρSA := ⟨h1.2.1 hsimF, hSl.1, h2.2.1 hxF⟩
  have hEv : (Expr.pair (exprRename Var.succ simE)
      (.pair (auxSessSliceE (.snd .v0)) (exprRename Var.succ xE))).eval ρSA =
      (simE.eval ρ, (auxSessSliceE (.snd .v0)).eval ρSA, xE.eval ρ) := by dsimp only [Expr.eval]; rw [h1.1, h2.1]
  have hvArg := exprFitsW_val w sEnc _ _
    (envFitsW_cons (a := .prod .nat fgAuthShadowAuxTy) ⟨exprFitsW_val w sEnc _ ρ hF hsigF, exprFitsW_val w sEnc _ ρ hF hauxF⟩ hF) hArgF
  rw [hEv] at hvArg
  exact fgCoreWrapGdh (fgRecvShadowB S F opk) sigBE auxE _ _ ρ hF hsigF hauxF hsaW hArgF hargW
    (by rw [hEv]; exact hLeg hvArg hSl.2.1)
    fun y hy => let hR := fgSliceRetWork (w := w) W (.cons y ρSA); ⟨hR.1, hPost y hy, hR.2⟩

theorem fgCoreArm_sendH_dom {S : Setup} {b : QueryBudget} {w N0 : ℕ}
    (hc : RegimeCtx w 0 N0 (SdF S b)) (hN : 2 ^ 32 ≤ N0) (opk : Bool)
    {Γ : List SdT}
    (paE : AtExpr Γ (embedTy a1gParams2Ty)) (simE : AtExpr Γ (embedTy fgSimTy))
    (sigBE : AtExpr Γ .nat) (auxE : AtExpr Γ fgAuthShadowAuxTy)
    (xE : AtExpr Γ authSendQAtomicTy) (ρ : Env Γ) (hF : EfW w ρ) {wPa : ℕ}
    (hpaF : EwF w paE ρ) (hpaW : exprWork (SdOpX w) paE ρ ≤ wPa)
    (hpaS : SatR w 0 N0 fgParams2Shp (paE.eval ρ))
    (hsimF : EwF w simE ρ) (hsimW : exprWork (SdOpX w) simE ρ = 0)
    (hsimS : SatR w 0 N0 (fgSimShpW n0N) (simE.eval ρ))
    (hsigF : EwF w sigBE ρ) (hsigW : exprWork (SdOpX w) sigBE ρ = 0)
    (hsigS : SatR w 0 N0 n0N (sigBE.eval ρ))
    (hauxF : EwF w auxE ρ) (hauxW : exprWork (SdOpX w) auxE ρ = 0)
    (hauxS : SatR w 0 N0 (fgAuxShpW n0N) (auxE.eval ρ))
    (hxF : EwF w xE ρ) (hxW : exprWork (SdOpX w) xE ρ = 0)
    (hxS : SatR w 0 N0 sendShW (xE.eval ρ)) :
    let F := SdF S b
    SdDomOk w (fgCoreArm_sendH S F opk paE simE sigBE auxE xE) ρ
      (fgCorePost w 0 N0 respOnOutW (fgSimShpW nNext))
      (wPa + (3699000000 + 299000000 * F.K_on + 2000000 * F.K_ro)) := by
  let F := SdF S b
  obtain ⟨_, rfl, h⟩ := fgCoreSendH (CapOK := (· = 3699000000 + 299000000 * F.K_on + 2000000 * F.K_ro))
    (P0 := fun y => SatR w 0 N0 respOnOutW y.1 ∧ SatR w 0 N0 (fgSimShpW nNext) y.2.1 ∧ SatR w 0 N0 (fgSessAuxShp nNext) y.2.2)
    (P := fgCorePost w 0 N0 respOnOutW (fgSimShpW nNext))
    (wSA := 0) (wArg := wPa) paE simE sigBE auxE xE ρ hF hpaF hsimF hsigF hauxF hxF hauxS
    (by dsimp only [pqSigDdhRawSiteDPlus, exprWork]; omega)
    (by dsimp only [pqSigDdhRawSiteDPlus, exprWork]
        rw [(renSuccSA paE _ ρ).2.2, (renSuccSA simE _ ρ).2.2, (renSuccSA xE _ ρ).2.2,
          (auxSessSlice_ok (.snd .v0) (Env.cons (t := .prod .nat fgAuthShadowAuxTy) (sigBE.eval ρ, auxE.eval ρ) ρ)
            trivial rfl hauxS).2.2]; omega)
    (fun hvArg hSl => ⟨_, rfl, certSD_dom2 hc (legSendH_dom S _ opk) (fgCapsOk_of_patEq S b (legSendH_caps S _ opk))
      (fgTagsSmall_of_pat patSendH) (legSendH_lits S _ opk) hN _ (envFitsW_singleton hvArg)
      (absEnvSat_singleton ⟨hpaS, hsimS, hSl, hxS⟩) (fun _ h1 h2 => ⟨h1, h2.1, h2.2⟩) (by dsimp only [F]; omega)⟩)
    (fun y ⟨h1, h2, h3⟩ => ⟨h1, ⟨h2, hsigS⟩, (auxPutSessSlice_ok (.snd .v1) (.snd (.snd .v0))
      (Env.cons y (Env.cons (t := .prod .nat fgAuthShadowAuxTy) (sigBE.eval ρ, auxE.eval ρ) ρ))
      trivial rfl hauxS trivial rfl h3).2.1⟩)
  exact compOkAt_mono h (fun _ x => x) (by dsimp only [F]; omega)

theorem fgCoreArm_sendH_short {S : Setup} {b : QueryBudget} {w N0 : ℕ}
    (hc : RegimeCtx w 0 N0 (SdF S b)) (hN : 2 ^ 32 ≤ N0) (opk : Bool)
    {Γ : List SdT}
    (paE : AtExpr Γ (embedTy a1gParams2Ty)) (simE : AtExpr Γ (embedTy fgSimTy))
    (sigBE : AtExpr Γ .nat) (auxE : AtExpr Γ fgAuthShadowAuxTy)
    (xE : AtExpr Γ authSendQAtomicTy) (ρ : Env Γ) (hF : EfW w ρ)
    (hpaF : EwF w paE ρ) (hpaS : SatR w 0 N0 fgParams2Shp (paE.eval ρ))
    (hsimF : EwF w simE ρ) (hsimS : SatR w 0 N0 (fgSimShpW n0N) (simE.eval ρ))
    (hsigF : EwF w sigBE ρ) (hauxF : EwF w auxE ρ)
    (hauxS : SatR w 0 N0 (fgAuxShpW n0N) (auxE.eval ρ))
    (hxF : EwF w xE ρ) (hxS : SatR w 0 N0 sendShW (xE.eval ρ)) :
    let F := SdF S b
    ∃ cap, SdShOk w (fgCoreArm_sendH S F opk paE simE sigBE auxE xE) ρ (fun _ => True) cap :=
  let ⟨_, _, h⟩ := fgCoreSendH (CapOK := fun _ => True)
    paE simE sigBE auxE xE ρ hF
    hpaF hsimF hsigF hauxF hxF hauxS le_rfl le_rfl
    (fun hvArg hSl => Exists.imp (fun _ h => ⟨trivial, h⟩)
      (certSD_short hc (legSendH_short S _ opk) (fgCapsOk_of_patEq S b (legSendH_caps S _ opk))
        (fgTagsSmall_of_pat patSendH) (legSendH_lits S _ opk) hN _ (envFitsW_singleton hvArg)
        (absEnvSat_singleton ⟨hpaS, hsimS, hSl, hxS⟩))) (fun _ _ => trivial)
  ⟨_, h⟩

theorem fgCoreArm_sendH_hon {S : Setup} {b : QueryBudget} {w M N0 : ℕ}
    (hc : RegimeCtx w M N0 (SdF S b)) (hN : 2 ^ 32 ≤ N0) (opk : Bool)
    {Γ : List SdT}
    (paE : AtExpr Γ (embedTy a1gParams2Ty)) (simE : AtExpr Γ (embedTy fgSimTy))
    (sigBE : AtExpr Γ .nat) (auxE : AtExpr Γ fgAuthShadowAuxTy)
    (xE : AtExpr Γ authSendQAtomicTy) (ρ : Env Γ) (hF : EfW w ρ)
    (hpaF : EwF w paE ρ) (hpaS : SatR w M N0 fgParams2Shp (paE.eval ρ))
    (hsimF : EwF w simE ρ) (hsimS : SatR w M N0 (fgSimShpH n0N) (simE.eval ρ))
    (hsigF : EwF w sigBE ρ) (hsigS : SatR w M N0 n0N (sigBE.eval ρ))
    (hauxF : EwF w auxE ρ) (hauxS : SatR w M N0 (fgAuxShpW n0N) (auxE.eval ρ))
    (hxF : EwF w xE ρ) (hxS : SatR w M N0 sendShH (xE.eval ρ)) :
    let F := SdF S b
    ∃ cap, SdHonOk w (fgCoreArm_sendH S F opk paE simE sigBE auxE xE) ρ
      (fgCorePost w M N0 (respSendOutH S) (fgSimShpH nNext)) cap :=
  let ⟨_, _, h⟩ := fgCoreSendH (CapOK := fun _ => True)
    (P0 := fun y => SatR w M N0 (respSendOutH S) y.1 ∧ SatR w M N0 (fgSimShpH nNext) y.2.1 ∧ SatR w M N0 (fgSessAuxShp nNext) y.2.2)
    paE simE sigBE auxE xE ρ hF
    hpaF hsimF hsigF hauxF hxF hauxS le_rfl le_rfl
    (fun hvArg hSl => Exists.imp (fun _ h => ⟨trivial, h⟩)
      (certSD_hon2 hc (legSendH_hon S _ opk) (fgCapsOk_of_patEq S b (legSendH_caps S _ opk))
        (fgTagsSmall_of_pat patSendH) (legSendH_lits S _ opk) hN _ (envFitsW_singleton hvArg)
        (absEnvSat_singleton ⟨hpaS, hsimS, hSl, hxS⟩) (fun _ h1 h2 => ⟨h1, h2.1, h2.2⟩)))
    (fun y ⟨h1, h2, h3⟩ => ⟨h1, ⟨h2, hsigS⟩, (auxPutSessSlice_ok (.snd .v1) (.snd (.snd .v0))
      (Env.cons y (Env.cons (t := .prod .nat fgAuthShadowAuxTy) (sigBE.eval ρ, auxE.eval ρ) ρ))
      trivial rfl hauxS trivial rfl h3).2.1⟩)
  ⟨_, h⟩

section SendNeLen
set_option allowUnsafeReducibility true in
attribute [local implicit_reducible]
  sigAndDdhOracle
  aiAuthSigDdh
  embedCtx
  embedTy

/-- Polymorphic `gsupp` elimination for `liftGdh1 leg argE`. -/
theorem gsupp_liftGdh1_eq {a b : Ty pqSig}
    (leg : Comp pqxdhOps pqGapDhIface [a] b)
    {Γ : List SdT} (argE : AtExpr Γ (embedTy a)) (ρ : Env Γ)
    {A : AnsPred SdI} {y}
    (hy : y ∈ gsupp SdI A (wireEval (liftGdh1 leg argE) ρ)) :
    y ∈ gsupp SdI A
      (wireEval (mapComp tlAuthSigDdh (liftGdhComp leg)) (.cons (argE.eval ρ) .nil)) := by
  unfold liftGdh1 liftCs1 at hy; dsimp only [wireEval] at hy
  obtain ⟨z, hz, hy⟩ := mem_gsupp_bind hy; cases mem_gsupp_pure hz
  have hP : pullEnv (.cons (argE.eval ρ) ρ) (fun {_} => wk1) = .cons (argE.eval ρ) .nil :=
    pullEnv_of_get _ _ _ fun _ v => by cases v with | zero => rfl | succ v => nomatch v
  rw [wireEval_compRename_eq (fun {_} => wk1) (mapComp tlAuthSigDdh (liftGdhComp leg)) hP] at hy
  exact hy

theorem auxPutSessSliceE_cancel {Γ : List SdT}
    (eAux : AtExpr Γ fgAuthShadowAuxTy)
    (eSl : AtExpr Γ (embedTy sessAuxLegTy))
    (ρ : Env Γ) {aux : fgAuthShadowAuxTy.denote}
    (hA : eAux.eval ρ = aux)
    (hS : eSl.eval ρ = (aux.1, aux.2.1, aux.2.2.2.1, aux.2.2.2.2.1)) :
    (auxPutSessSliceE eAux eSl).eval ρ = aux := by
  dsimp only [auxPutSessSliceE, fgAuxMkE, auxFgRoAvlE, auxFgRootRoAvlE, auxRawAvlE, Expr.eval, Expr.v0]
  rw [hA, hS]; rfl

attribute [local irreducible] fgSend2ShadowCH

/-- When `m0.length ≠ m1.length`, `fgCoreArm_sendH` deterministically returns `aNone` leaving state unchanged. -/
theorem fgCoreArm_sendH_neLen_gsupp {S : Setup} {F : AuthKindFuels} {opk : Bool}
    {A : AnsPred SdI} {Γ : List SdT}
    (paE : AtExpr Γ (embedTy a1gParams2Ty)) (simE : AtExpr Γ (embedTy fgSimTy))
    (sigBE : AtExpr Γ .nat) (auxE : AtExpr Γ fgAuthShadowAuxTy)
    (xE : AtExpr Γ authSendQAtomicTy) (ρ : Env Γ)
    {o} (ho : o ∈ gsupp SdI A (wireEval (fgCoreArm_sendH S F opk paE simE sigBE auxE xE) ρ))
    (hne : (xE.eval ρ).2.2.2.1.length ≠ (xE.eval ρ).2.2.2.2.length) :
    o = (.inl (), ((simE.eval ρ, sigBE.eval ρ), auxE.eval ρ)) := by
  unfold fgCoreArm_sendH at ho; dsimp only [wireEval] at ho
  obtain ⟨x, hx, ho⟩ := mem_gsupp_bind ho; cases mem_gsupp_pure hx
  obtain ⟨y, hy, ho⟩ := mem_gsupp_bind ho
  have hy2 := gsupp_liftGdh1_eq (fgSend2ShadowCH S F opk) _ _ hy
  dsimp only [Expr.eval] at hy2
  rw [(renSuccSA (w := 64) paE _ ρ).1, (renSuccSA (w := 64) simE _ ρ).1, (renSuccSA (w := 64) xE _ ρ).1] at hy2
  rcases hxEq : xE.eval ρ with ⟨u, i, bu, m0, m1⟩
  rw [hxEq] at hy2 hne
  rw [fg_mem_gsupp_sendH_neLen hne hy2] at ho
  rw [mem_gsupp_pure ho]; simp only [Expr.eval, Expr.v0, Expr.v1, Env.get]
  exact congrArg (fun a => (Sum.inl (), (simE.eval ρ, sigBE.eval ρ), a)) (auxPutSessSliceE_cancel _ _ _ rfl rfl)

end SendNeLen

section FgRecvArms
attribute [local irreducible] fgRecvShadowB

theorem fgCoreArm_recv_dom {S : Setup} {b : QueryBudget} {w N0 : ℕ}
    (hc : RegimeCtx w 0 N0 (SdF S b)) (hN : 2 ^ 32 ≤ N0) (opk : Bool)
    {Γ : List SdT}
    (simE : AtExpr Γ (embedTy fgSimTy)) (sigBE : AtExpr Γ .nat)
    (auxE : AtExpr Γ fgAuthShadowAuxTy) (xE : AtExpr Γ authRecvQAtomicTy)
    (ρ : Env Γ) (hF : EfW w ρ)
    (hsimF : EwF w simE ρ) (hsimW : exprWork (SdOpX w) simE ρ = 0)
    (hsimS : SatR w 0 N0 (fgSimShpW n0N) (simE.eval ρ))
    (hsigF : EwF w sigBE ρ) (hsigW : exprWork (SdOpX w) sigBE ρ = 0)
    (hsigS : SatR w 0 N0 n0N (sigBE.eval ρ))
    (hauxF : EwF w auxE ρ) (hauxW : exprWork (SdOpX w) auxE ρ = 0)
    (hauxS : SatR w 0 N0 (fgAuxShpW n0N) (auxE.eval ρ))
    (hxF : EwF w xE ρ) (hxW : exprWork (SdOpX w) xE ρ = 0)
    (hxS : SatR w 0 N0 recvShW (xE.eval ρ)) :
    let F := SdF S b
    SdDomOk w (fgCoreArm_recv S F opk simE sigBE auxE xE) ρ
      (fgCorePost w 0 N0 respOnOutW (fgSimShpW nNext))
      (3699000000 + 299000000 * F.K_on + 2000000 * F.K_ro) := by
  let F := SdF S b
  obtain ⟨_, rfl, h⟩ := fgCoreRecv (CapOK := (· = 3699000000 + 299000000 * F.K_on + 2000000 * F.K_ro))
    (P0 := fun y => SatR w 0 N0 respOnOutW y.1 ∧ SatR w 0 N0 (fgSimShpW nNext) y.2.1 ∧ SatR w 0 N0 (fgSessAuxShp nNext) y.2.2)
    (P := fgCorePost w 0 N0 respOnOutW (fgSimShpW nNext))
    (wSA := 0) (wArg := 0) simE sigBE auxE xE ρ hF hsimF hsigF hauxF hxF hauxS
    (by dsimp only [pqSigDdhRawSiteDPlus, exprWork]; omega)
    (by dsimp only [pqSigDdhRawSiteDPlus, exprWork]
        rw [(renSuccSA simE _ ρ).2.2, (renSuccSA xE _ ρ).2.2,
          (auxSessSlice_ok (.snd .v0) (Env.cons (t := .prod .nat fgAuthShadowAuxTy) (sigBE.eval ρ, auxE.eval ρ) ρ)
            trivial rfl hauxS).2.2]; omega)
    (fun hvArg hSl => ⟨_, rfl, certSD_dom2 hc (legRecv_dom S _ opk) (fgCapsOk_of_patEq S b (legRecv_caps S _ opk))
      (fgTagsSmall_of_pat (patRecv opk)) (legRecv_lits S _ opk) hN _ (envFitsW_singleton hvArg)
      (absEnvSat_singleton ⟨hsimS, hSl, hxS⟩) (fun _ h1 h2 => ⟨h1, h2.1, h2.2⟩) (by dsimp only [F]; omega)⟩)
    (fun y ⟨h1, h2, h3⟩ => ⟨h1, ⟨h2, hsigS⟩, (auxPutSessSlice_ok (.snd .v1) (.snd (.snd .v0))
      (Env.cons y (Env.cons (t := .prod .nat fgAuthShadowAuxTy) (sigBE.eval ρ, auxE.eval ρ) ρ))
      trivial rfl hauxS trivial rfl h3).2.1⟩)
  exact compOkAt_mono h (fun _ x => x) (by dsimp only [F]; omega)

theorem fgCoreArm_recv_short {S : Setup} {b : QueryBudget} {w N0 : ℕ}
    (hc : RegimeCtx w 0 N0 (SdF S b)) (hN : 2 ^ 32 ≤ N0) (opk : Bool) (i : Fin 3)
    {Γ : List SdT}
    (simE : AtExpr Γ (embedTy fgSimTy)) (sigBE : AtExpr Γ .nat)
    (auxE : AtExpr Γ fgAuthShadowAuxTy) (xE : AtExpr Γ authRecvQAtomicTy)
    (ρ : Env Γ) (hF : EfW w ρ)
    (hsimF : EwF w simE ρ) (hsimS : SatR w 0 N0 (fgSimShpW n0N) (simE.eval ρ))
    (hsigF : EwF w sigBE ρ) (hauxF : EwF w auxE ρ)
    (hauxS : SatR w 0 N0 (fgAuxShpW n0N) (auxE.eval ρ))
    (hxF : EwF w xE ρ) (hxS : SatR w 0 N0 (recvSh3 i) (xE.eval ρ)) :
    let F := SdF S b
    ∃ cap, SdShOk w (fgCoreArm_recv S F opk simE sigBE auxE xE) ρ (fun _ => True) cap :=
  let ⟨_, _, h⟩ := fgCoreRecv (CapOK := fun _ => True)
    simE sigBE auxE xE ρ hF
    hsimF hsigF hauxF hxF hauxS le_rfl le_rfl
    (fun hvArg hSl => Exists.imp (fun _ h => ⟨trivial, h⟩)
      (certSD_short hc (legRecv_short S _ opk i) (fgCapsOk_of_patEq S b (legRecv_caps S _ opk))
        (fgTagsSmall_of_pat (patRecv opk)) (legRecv_lits S _ opk) hN _ (envFitsW_singleton hvArg)
        (absEnvSat_singleton ⟨hsimS, hSl, hxS⟩))) (fun _ _ => trivial)
  ⟨_, h⟩

theorem fgCoreArm_recv_hon {S : Setup} {b : QueryBudget} {w M N0 : ℕ}
    (hc : RegimeCtx w M N0 (SdF S b)) (hN : 2 ^ 32 ≤ N0) (opk shortKem : Bool)
    {Γ : List SdT}
    (simE : AtExpr Γ (embedTy fgSimTy)) (sigBE : AtExpr Γ .nat)
    (auxE : AtExpr Γ fgAuthShadowAuxTy) (xE : AtExpr Γ authRecvQAtomicTy)
    (ρ : Env Γ) (hF : EfW w ρ)
    (hsimF : EwF w simE ρ) (hsimS : SatR w M N0 (fgSimShpH n0N) (simE.eval ρ))
    (hsigF : EwF w sigBE ρ) (hsigS : SatR w M N0 n0N (sigBE.eval ρ))
    (hauxF : EwF w auxE ρ) (hauxS : SatR w M N0 (fgAuxShpW n0N) (auxE.eval ρ))
    (hxF : EwF w xE ρ)
    (hxS : SatR w M N0 (if shortKem then recvShShortH else recvShH) (xE.eval ρ)) :
    let F := SdF S b
    ∃ cap, SdHonOk w (fgCoreArm_recv S F opk simE sigBE auxE xE) ρ
      (fgCorePost w M N0 (if shortKem then respRecvShortKemOutH S else respRecvOutH S) (fgSimShpH nNext)) cap := by
  have hCert : checkHon2 (if shortKem then respRecvShortKemOutH S else respRecvOutH S)
      (fgSimShpH nNext, fgSessAuxShp nNext)
      (evalCompR SdI pqSigDdhHooksHonest true ((patRecv opk).map fgCapPatTag)
        (.cons (fgSimShpH n0N, (fgSessAuxShp n0N, if shortKem then recvShShortH else recvShH)) .nil)
        (lGdh (fgRecvShadowB S (SdF S b) opk))) = true := by
    cases shortKem; exact legRecv_hon S _ opk; exact legRecv_shortKem_hon S _ opk
  obtain ⟨_, _, h⟩ := fgCoreRecv (CapOK := fun _ => True)
    (P0 := fun y => SatR w M N0 (if shortKem then respRecvShortKemOutH S else respRecvOutH S) y.1 ∧
      SatR w M N0 (fgSimShpH nNext) y.2.1 ∧ SatR w M N0 (fgSessAuxShp nNext) y.2.2)
    (P := fgCorePost w M N0 (if shortKem then respRecvShortKemOutH S else respRecvOutH S) (fgSimShpH nNext))
    simE sigBE auxE xE ρ hF
    hsimF hsigF hauxF hxF hauxS le_rfl le_rfl
    (fun hvArg hSl => Exists.imp (fun _ h => ⟨trivial, h⟩)
      (certSD_hon2 hc hCert (fgCapsOk_of_patEq S b (legRecv_caps S _ opk))
        (fgTagsSmall_of_pat (patRecv opk)) (legRecv_lits S _ opk) hN _ (envFitsW_singleton hvArg)
        (absEnvSat_singleton ⟨hsimS, hSl, hxS⟩) (fun _ h1 h2 => ⟨h1, h2.1, h2.2⟩)))
    (fun y ⟨h1, h2, h3⟩ => ⟨h1, ⟨h2, hsigS⟩, (auxPutSessSlice_ok (.snd .v1) (.snd (.snd .v0))
      (Env.cons y (Env.cons (t := .prod .nat fgAuthShadowAuxTy) (sigBE.eval ρ, auxE.eval ρ) ρ))
      trivial rfl hauxS trivial rfl h3).2.1⟩)
  exact ⟨_, h⟩

end FgRecvArms

/-! ## §4. Unified 12-Arm `fgCoreDispatch_*` & `a1g2Dispatch_*` / `a1g2KindHandleH_*` Certs -/

private theorem fgSimW_leNext : RShp.le _ (fgSimShpW n0N) (fgSimShpW nNext) = true := by krfl
theorem fgSimH_leNext : RShp.le _ (fgSimShpH n0N) (fgSimShpH nNext) = true := by krfl

/-- Projection + wrapper bundle for the 6 shared core arms of `dispatchAuthQ`. -/
structure FgCoreView (sTy cTy : SdT) where
  paE : ∀ {pTy}, AtExpr [pTy, cTy, AqTy] (embedTy a1gParams2Ty)
  simE : ∀ {pTy}, AtExpr [pTy, cTy, AqTy] (embedTy fgSimTy)
  sigBE : ∀ {pTy}, AtExpr [pTy, cTy, AqTy] .nat
  auxE : ∀ {pTy}, AtExpr [pTy, cTy, AqTy] fgAuthShadowAuxTy
  wrap : ∀ {pTy}, SdComp [pTy, cTy, AqTy] fgCoreOutTy →
    SdComp [pTy, sTy, AqTy] (.prod ArTy sTy)

/-- Regime-specific send/recv/RO arms paired with `FgCoreView` inside `fgDispatchComp`. -/
structure FgSpecArms (sTy : SdT) where
  sendT : SdComp [authSendQAtomicTy, sTy, AqTy]
    (.prod ArTy sTy)
  sendF : SdComp [authSendQAtomicTy, sTy, AqTy]
    (.prod ArTy sTy)
  recvT : SdComp [authRecvQAtomicTy, sTy, AqTy]
    (.prod ArTy sTy)
  recvF : SdComp [authRecvQAtomicTy, sTy, AqTy]
    (.prod ArTy sTy)
  roQ : SdComp [PB 192, sTy, AqTy]
    (.prod ArTy sTy)
  roRoot : SdComp [.prod (PB 32) (PB 32), sTy, AqTy]
    (.prod ArTy sTy)

/-- Canonical 12-arm `dispatchAuthQ` sharing all 6 core arms across `sig`, `gdhSend`, `gdhRecv`. -/
@[expose] def fgDispatchComp (F : AuthKindFuels) {sTy cTy : SdT}
    (V : FgCoreView sTy cTy) (A : FgSpecArms sTy) :
    SdComp [sTy, AqTy] (.prod ArTy sTy) :=
  dispatchAuthQ .v1
    (V.wrap (fgCoreArm_initPrin F V.paE V.simE V.sigBE V.auxE .v0))
    (V.wrap (fgCoreArm_corrupt F V.simE V.sigBE V.auxE .v0))
    (V.wrap (fgCoreArm_genSPKH F V.paE V.simE V.sigBE V.auxE .v0))
    (V.wrap (fgCoreArm_genOPK F V.simE V.sigBE V.auxE .v0))
    A.sendT A.sendF A.recvT A.recvF A.roQ A.roRoot
    (V.wrap (fgCoreArm_revealDh V.simE V.sigBE V.auxE))
    (V.wrap (fgCoreArm_registerKey V.simE V.sigBE V.auxE .v0))

/-- Shared projection-expression fitness/work/shape bundle for `fgCoreDispatch_{dom,short,hon}`. -/
structure FgViewOk {S : Setup} {b : QueryBudget} {w k : ℕ} {sTy cTy : SdT}
    (V : FgCoreView sTy cTy) (c0 : cTy.denote) (t : AuthQuery S)
    (simShp : RShp (embedTy fgSimTy)) (wPa : ℕ) : Prop where
  pa : ∀ {pTy} (p : pTy.denote), VfW w pTy p →
    let ρ := Env.cons p (SdQEnv c0 t)
    EwF w V.paE ρ ∧ exprWork (SdOpX w) V.paE ρ ≤ wPa ∧
      SatR w 0 (fgN0 b k) fgParams2Shp (V.paE.eval ρ)
  sim : ∀ {pTy} (p : pTy.denote), VfW w pTy p →
    let ρ := Env.cons p (SdQEnv c0 t)
    EwF w V.simE ρ ∧ exprWork (SdOpX w) V.simE ρ = 0 ∧
      SatR w 0 (fgN0 b k) simShp (V.simE.eval ρ)
  sigB : ∀ {pTy} (p : pTy.denote), VfW w pTy p →
    let ρ := Env.cons p (SdQEnv c0 t)
    EwF w V.sigBE ρ ∧ exprWork (SdOpX w) V.sigBE ρ = 0 ∧
      SatR w 0 (fgN0 b k) n0N (V.sigBE.eval ρ)
  aux : ∀ {pTy} (p : pTy.denote), VfW w pTy p →
    let ρ := Env.cons p (SdQEnv c0 t)
    EwF w V.auxE ρ ∧ exprWork (SdOpX w) V.auxE ρ = 0 ∧
      SatR w 0 (fgN0 b k) (fgAuxShpW n0N) (V.auxE.eval ρ)

private theorem fgCoreDispatch_gen {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : UnboundedAuthSide S b w n) {sTy cTy : SdT}
    (V : FgCoreView sTy cTy) (A : FgSpecArms sTy) {s : sTy.denote} {c0 : cTy.denote}
    (t : AuthQuery S) (hlen : ((authGame S).encQ t).length ≤ n)
    {A_ans : AnsPred SdI}
    {Q_ans : ∀ g : SdI.Tag, (SdI.dom g).denote → Prop}
    {W : SiteD pqAtomicOps SdI}
    {simS : RShp (embedTy fgSimTy)} {wPa : ℕ}
    {P0 : (Ty.prod ArTy (embedTy fgSimTy)).denote → Prop}
    {P0spk : (Ty.prod ArTy (.prod (embedTy fgSimTy) .nat)).denote → Prop}
    {Pcore : fgCoreOutTy.denote → Prop} {CapOK : ℕ → Prop}
    (hC0F : VfW w cTy c0) (hV : FgViewOk (b := b) (w := w) (k := k) V c0 t simS wPa)
    (hWf : W.f = SdOpX w)
    (Goal : ∀ {Γ}, SdComp Γ (.prod ArTy sTy) → Env Γ → Prop)
    (hRen : ∀ {Γ Δ} (ξ : ∀ {a}, Var Γ a → Var Δ a) (c : SdComp Γ (.prod ArTy sTy))
      {ρ : Env Δ} {ρ0 : Env Γ}, pullEnv ρ (fun ⦃a⦄ => ξ (a := a)) = ρ0 → Goal c ρ0 → Goal (compRename ξ c) ρ)
    (hL : ∀ {Γ a b'} {v : Var Γ (.sum a b')} {l : SdComp (a :: Γ) (.prod ArTy sTy)}
      {r : SdComp (b' :: Γ) (.prod ArTy sTy)} {ρ : Env Γ} {x},
      ρ.get v = .inl x → Goal l (.cons x ρ) → Goal (.caseSum (.var v) l r) ρ)
    (hR : ∀ {Γ a b'} {v : Var Γ (.sum a b')} {l : SdComp (a :: Γ) (.prod ArTy sTy)}
      {r : SdComp (b' :: Γ) (.prod ArTy sTy)} {ρ : Env Γ} {y},
      ρ.get v = .inr y → Goal r (.cons y ρ) → Goal (.caseSum (.var v) l r) ρ)
    (hWrap : ∀ {pTy} {p : pTy.denote} {wCore : ℕ}
      (core : SdComp [pTy, cTy, AqTy] fgCoreOutTy),
      (authGame S).kind t = 0 → VfW w pTy p →
      (wCore = 0 ∨ ∃ wL, CapOK wL ∧ wCore ≤ wPa + wL) →
      CompOkAt SdI w A_ans Q_ans W core
        (SdPQE p c0 t) Pcore wCore →
      Goal (V.wrap core) (SdPQE p s t))
    (hPost2 : ∀ {sB a} y, SatR w 0 (fgN0 b k) (t := .nat) n0N sB →
      SatR w 0 (fgN0 b k) (fgAuxShpW n0N) a → P0 y → Pcore (y.1, (y.2, sB), a))
    (hPostSpk : ∀ {a} y, SatR w 0 (fgN0 b k) (fgAuxShpW n0N) a → P0spk y → Pcore (y.1, y.2, a))
    (hPostNone : ∀ {sim sB a}, SatR w 0 (fgN0 b k) simS sim →
      SatR w 0 (fgN0 b k) (t := .nat) n0N sB → SatR w 0 (fgN0 b k) (fgAuxShpW n0N) a →
      Pcore (.inl (), (sim, sB), a))
    (hCInit : ∀ v, VfW w (embedTy (.prod a1gParams2Ty (.prod fgSimTy .nat))) v →
      SatR w 0 (fgN0 b k) (fgParams2Shp, (simS, n0N)) v →
      ∃ wL, CapOK wL ∧ CompOkAt SdI w A_ans Q_ans W
        (lGdh (a1gInitPrin2LegC (SdF S b))) (.cons v .nil) P0 wL)
    (hCCorr : ∀ v, VfW w (embedTy (.prod fgSimTy .nat)) v →
      SatR w 0 (fgN0 b k) (simS, n0N) v →
      ∃ wL, CapOK wL ∧ CompOkAt SdI w A_ans Q_ans W
        (lGdh (fgCorruptLegC (SdF S b))) (.cons v .nil) P0 wL)
    (hCSpk : ∀ v, VfW w (embedTy (.prod a1gParams2Ty (.prod fgSimTy (.prod .nat (.prod .nat .nat))))) v →
      SatR w 0 (fgN0 b k) (fgParams2Shp, (simS, (n0N, (n0N, n0N)))) v →
      ∃ wL, CapOK wL ∧ CompOkAt SdI w A_ans Q_ans W
        (lCs (a1gGenSpk2LegCH (SdF S b))) (.cons v .nil) P0spk wL)
    (hCOpk : ∀ v, VfW w (embedTy (.prod fgSimTy (.prod .nat (.prod .nat .nat)))) v →
      SatR w 0 (fgN0 b k) (simS, (n0N, (n0N, n0N))) v →
      ∃ wL, CapOK wL ∧ CompOkAt SdI w A_ans Q_ans W
        (lGdh (fgGenOpkLegC (SdF S b))) (.cons v .nil) P0 wL)
    (hCReg : ∀ v, VfW w (.prod (embedTy fgSimTy) (PB 32)) v →
      SatR w 0 (fgN0 b k) (simS, bMaxM) v →
      ∃ wL, CapOK wL ∧ CompOkAt SdI w A_ans Q_ans W
        (lGdh fgRegisterLegC) (.cons v .nil) P0 wL)
    (hST : ∀ u i bu m0 m1, t = .sendOPK u i bu m0 m1 →
      Goal A.sendT (.cons (u.val, (i.val, (bundleV bu, (m0, m1)))) (SdQEnv s t)))
    (hSF : ∀ u i bu m0 m1, t = .sendNoOPK u i bu m0 m1 →
      Goal A.sendF (.cons (u.val, (i.val, (bundleV bu, (m0, m1)))) (SdQEnv s t)))
    (hRT : ∀ k0 j o msg, t = .recvOPK k0 j o msg →
      Goal A.recvT (.cons (k0.val, (j.val, (o.val, preKeyMsgV msg))) (SdQEnv s t)))
    (hRF : ∀ k0 j l msg, t = .recvNoOPK k0 j l msg →
      Goal A.recvF (.cons (k0.val, (j.val, (l.val, preKeyMsgV msg))) (SdQEnv s t)))
    (hRoQ : ∀ (sec : Bytes), t = .roQuery sec → VfW w (PB 192 : SdT) sec →
      SatR w 0 (fgN0 b k) (t := (PB 192 : SdT)) bMaxM sec →
      SatR w 0 (fgN0 b k) (authQueryOffShpC S) ((authCodec S).qenc t) →
      Goal A.roQ (.cons (t := (PB 192 : SdT)) sec (SdQEnv s t)))
    (hRoRoot : ∀ (rk dh : Bytes), t = .roRootQuery rk dh →
      VfW w (.prod (PB 32 : SdT) (PB 32 : SdT)) (rk, dh) →
      SatR w 0 (fgN0 b k) (t := .prod (PB 32 : SdT) (PB 32 : SdT)) (bMaxM, bMaxM) (rk, dh) →
      SatR w 0 (fgN0 b k) (authQueryOffShpC S) ((authCodec S).qenc t) →
      Goal A.roRoot (.cons (t := .prod (PB 32 : SdT) (PB 32 : SdT)) (rk, dh)
        (SdQEnv s t))) :
    Goal (fgDispatchComp (SdF S b) V A) (SdQEnv s t) := by
  have hN := fgN0_ge_2p32 b k; have hQF := fg_q_fits hs t hlen; have hS := hs.2.2.2.1
  have hPair2 : ∀ {xTy : Ty pqSig} (leg : Comp pqxdhOps pqGapDhIface [.prod fgSimTy xTy] (.prod authRespTy fgSimTy))
      (xS : RShp (embedTy xTy))
      (hC : ∀ v, VfW w (.prod (embedTy fgSimTy) (embedTy xTy)) v →
        SatR w 0 (fgN0 b k) (simS, xS) v →
        ∃ wL, CapOK wL ∧ CompOkAt SdI w A_ans Q_ans W (lGdh leg) (.cons v .nil) P0 wL)
      (p : (embedTy xTy).denote), (authGame S).kind t = 0 → VfW w (embedTy xTy) p → SatR w 0 (fgN0 b k) xS p →
      Goal (V.wrap (.bind (.ret (.pair V.sigBE V.auxE))
        (.bind (liftGdh1 leg (.pair (exprRename Var.succ V.simE) (exprRename Var.succ .v0)))
          (.ret (.pair (.fst .v0) (.pair (.pair (.snd .v0) (.fst .v1)) (.snd .v1)))))))
        (SdPQE p s t) := fun leg _ hC p hk0 hpF hpS => by
    let ρ := Env.cons p (SdQEnv c0 t)
    have ⟨hsF, hsW, hsS⟩ := hV.sim p hpF; have ⟨hgF, hgW, hgS⟩ := hV.sigB p hpF; have ⟨haF, haW, haS⟩ := hV.aux p hpF
    obtain ⟨wL, hCap, hArm⟩ := fgCorePair2 (A := A_ans) (Q := Q_ans) (W := W) (CapOK := CapOK) (wSA := 0) (wArg := 0)
      leg V.simE V.sigBE V.auxE .v0 ρ ⟨hpF, hC0F, hQF, trivial⟩ hsF hgF haF trivial
      (by rw [hWf]; dsimp only [exprWork]; exact Nat.add_le_add (le_of_eq hgW) (le_of_eq haW))
      (by rw [hWf]; dsimp only [exprWork]; rw [(renSuccSA (w := w) V.simE _ ρ).2.2]; exact Nat.add_le_add (le_of_eq hsW) (le_refl 0))
      (fun hvArg => hC _ hvArg ⟨hsS, hpS⟩) (fun y hy => hPost2 y hgS haS hy)
    exact hWrap _ hk0 hpF (Or.inr ⟨wL, hCap, by omega⟩) hArm
  refine dispatchAuthQ_elim Goal hRen hL hR _ _ _ _ _ _ _ _ _ _ _ _ s t
    (fun u ht => by
      subst ht; let ρ := Env.cons (t := .nat) u.val (.cons c0 (.cons ((authCodec S).qenc (.initPrin u)) .nil))
      have ⟨hpF, hpW, hpS⟩ := hV.pa (pTy := .nat) u.val hQF; have ⟨hsF, hsW, hsS⟩ := hV.sim (pTy := .nat) u.val hQF
      have ⟨hgF, hgW, hgS⟩ := hV.sigB (pTy := .nat) u.val hQF; have ⟨haF, haW, haS⟩ := hV.aux (pTy := .nat) u.val hQF
      obtain ⟨wL, hCap, hArm⟩ := fgCoreInitPrin (A := A_ans) (Q := Q_ans) (W := W) (CapOK := CapOK) (wSA := 0) (wArg := wPa)
        V.paE V.simE V.sigBE V.auxE .v0 ρ ⟨hQF, hC0F, hQF, trivial⟩ hpF hsF hgF haF trivial
        (by rw [hWf]; dsimp only [exprWork]; exact Nat.add_le_add (le_of_eq hgW) (le_of_eq haW))
        (by rw [hWf]; dsimp only [exprWork]; rw [(renSuccSA V.paE _ ρ).2.2, (renSuccSA V.simE _ ρ).2.2]
            exact Nat.add_le_add hpW (Nat.add_le_add (le_of_eq hsW) (le_refl 0)))
        (fun hvArg => hCInit _ hvArg ⟨hpS, hsS, fg_fin_sat (M := 0) hS.1 hN u⟩) (fun y hy => hPost2 y hgS haS hy)
      exact hWrap _ rfl hQF (Or.inr ⟨wL, hCap, by omega⟩) hArm)
    (fun u ht => by subst ht; exact hPair2 (fgCorruptLegC (SdF S b)) n0N hCCorr u.val rfl hQF (fg_fin_sat (M := 0) hS.1 hN u))
    (fun u j ht => by
      subst ht; let ρ := Env.cons (t := .prod .nat .nat) (u.val, j.val) (.cons c0 (.cons ((authCodec S).qenc (.genSPK u j)) .nil))
      have ⟨hpF, hpW, hpS⟩ := hV.pa (pTy := .prod .nat .nat) (u.val, j.val) hQF
      have ⟨hsF, hsW, hsS⟩ := hV.sim (pTy := .prod .nat .nat) (u.val, j.val) hQF
      have ⟨hgF, hgW, hgS⟩ := hV.sigB (pTy := .prod .nat .nat) (u.val, j.val) hQF
      have ⟨haF, haW, haS⟩ := hV.aux (pTy := .prod .nat .nat) (u.val, j.val) hQF
      obtain ⟨wL, hCap, hArm⟩ := fgCoreGenSPKH (A := A_ans) (Q := Q_ans) (W := W) (CapOK := CapOK) (wAux := 0) (wArg := wPa)
        V.paE V.simE V.sigBE V.auxE .v0 ρ ⟨hQF, hC0F, hQF, trivial⟩ hpF hsF hgF haF trivial (by rw [hWf]; exact le_of_eq haW)
        (by rw [hWf]; dsimp only [exprWork]; rw [(renSucc_ok V.paE _ ρ).2.2, (renSucc_ok V.simE _ ρ).2.2, (renSucc_ok V.sigBE _ ρ).2.2]
            exact Nat.add_le_add hpW (Nat.add_le_add (le_of_eq hsW) (Nat.add_le_add (le_of_eq hgW) (le_refl 0))))
        (fun hvArg => hCSpk _ hvArg ⟨hpS, hsS, hgS, fg_fin_sat (M := 0) hS.1 hN u, fg_fin_sat (M := 0) hS.2.1 hN j⟩)
        (fun y hy => hPostSpk y haS hy)
      exact hWrap _ rfl hQF (Or.inr ⟨wL, hCap, by omega⟩) hArm)
    (fun u j o ht => by subst ht; exact hPair2 (fgGenOpkLegC (SdF S b)) (n0N, (n0N, n0N)) hCOpk _ rfl hQF ⟨fg_fin_sat (M := 0) hS.1 hN u, fg_fin_sat (M := 0) hS.2.1 hN j, fg_fin_sat (M := 0) hS.2.2.1 hN o⟩)
    hST hSF hRT hRF
    (fun sec ht => by subst ht; have hq := authQueryOffShpC_sat (w := w) (N0 := fgN0 b k) (idx := 0) (M := 0) hs.2.2.1 _ rfl hlen; exact hRoQ sec rfl hQF hq hq)
    (fun rk dh ht => by subst ht; have hq := authQueryOffShpC_sat (w := w) (N0 := fgN0 b k) (idx := 0) (M := 0) hs.2.2.1 _ rfl hlen; exact hRoRoot rk dh rfl hQF hq hq)
    (fun ht => by
      subst ht
      have ⟨hsF, hsW, hsS⟩ := hV.sim (pTy := .unit) () trivial
      have ⟨hgF, hgW, hgS⟩ := hV.sigB (pTy := .unit) () trivial
      have ⟨haF, haW, haS⟩ := hV.aux (pTy := .unit) () trivial
      exact hWrap _ rfl trivial (Or.inl rfl)
        (compOkAt_ret (cap := 0) ⟨trivial, ⟨hsF, hgF⟩, haF⟩ (hPostNone hsS hgS haS)
          (by rw [hWf]; dsimp only [aNoneAtomicE, exprWork]
              exact Nat.add_le_add (le_refl 0) (Nat.add_le_add (Nat.add_le_add (le_of_eq hsW) (le_of_eq hgW)) (le_of_eq haW)))))
    (fun sk ht => by
      subst ht; obtain ⟨j, hj⟩ := authQueryOnShp3_sat (w := w) (N0 := fgN0 b k) (idx := 0) (M := 0) hS hN hs.2.2.1 _ rfl hlen
      exact hPair2 fgRegisterLegC bMaxM hCReg sk rfl hQF (by fin_cases j <;> exact hj))

/-- Unified 12-arm worst-case `CompOkAt` dispatcher (shared by `sig`, `gdhSend`, `gdhRecv`). -/
theorem fgCoreDispatch_dom {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : k ≤ 2 * b.q_total + 1)
    {sTy cTy : SdT} (V : FgCoreView sTy cTy) (A : FgSpecArms sTy)
    {s : sTy.denote} {c0 : cTy.denote} (t : AuthQuery S) (hlen : ((authGame S).encQ t).length ≤ n)
    (P : (Ty.prod ArTy sTy).denote → Prop) (wPa onCap offCap : ℕ)
    (hC0F : VfW w cTy c0) (hV : FgViewOk (b := b) (w := w) (k := k) V c0 t (fgSimShpW n0N) wPa)
    (hWrap : ∀ {pTy} {p : pTy.denote} {wCore : ℕ}
      (core : SdComp [pTy, cTy, AqTy] fgCoreOutTy),
      (authGame S).kind t = 0 → VfW w pTy p →
      wCore ≤ wPa + (3699000000 + 299000000 * (SdF S b).K_on +
        2000000 * (SdF S b).K_ro) →
      SdDomOk w core (SdPQE p c0 t)
        (fgCorePost w 0 (fgN0 b k) respOnOutW (fgSimShpW nNext)) wCore →
      SdDomOk w (V.wrap core) (SdPQE p s t) P onCap)
    (hSend : ∀ (opk : Bool) (x : authSendQAtomicTy.denote), (authGame S).kind t = 0 →
      VfW w authSendQAtomicTy x → SatR w 0 (fgN0 b k) sendShW x →
      SdDomOk w (if opk then A.sendT else A.sendF) (SdPQE x s t) P onCap)
    (hRecv : ∀ (opk : Bool) (x : authRecvQAtomicTy.denote), (authGame S).kind t = 0 →
      VfW w authRecvQAtomicTy x → SatR w 0 (fgN0 b k) recvShW x →
      SdDomOk w (if opk then A.recvT else A.recvF) (SdPQE x s t) P onCap)
    (hRoQ : ∀ (sec : Bytes), t = .roQuery sec → VfW w (PB 192 : SdT) sec →
      SatR w 0 (fgN0 b k) (t := (PB 192 : SdT)) bMaxM sec →
      SatR w 0 (fgN0 b k) (authQueryOffShpC S) ((authCodec S).qenc t) →
      SdDomOk w A.roQ (.cons (t := (PB 192 : SdT)) sec (SdQEnv s t)) P offCap)
    (hRoRoot : ∀ (rk dh : Bytes), t = .roRootQuery rk dh →
      VfW w (.prod (PB 32 : SdT) (PB 32 : SdT)) (rk, dh) →
      SatR w 0 (fgN0 b k) (t := .prod (PB 32 : SdT) (PB 32 : SdT)) (bMaxM, bMaxM) (rk, dh) →
      SatR w 0 (fgN0 b k) (authQueryOffShpC S) ((authCodec S).qenc t) →
      SdDomOk w A.roRoot (.cons (t := .prod (PB 32 : SdT) (PB 32 : SdT)) (rk, dh)
        (SdQEnv s t)) P offCap) :
    SdDomOk w (fgDispatchComp (SdF S b) V A)
      (SdQEnv s t) P (if (authGame S).kind t = 0 then onCap else offCap) := by
  let F := SdF S b; let cDom := 3699000000 + 299000000 * F.K_on + 2000000 * F.K_ro
  have hc := fgCtx hs (M := 0) (Nat.zero_le _) (by omega : k ≤ 2 * b.q_total + 2)
  have hN := fgN0_ge_2p32 b k; have hQF := fg_q_fits hs t hlen; have hS := hs.2.2.2.1
  let cap := if (authGame S).kind t = 0 then onCap else offCap
  let mkC := fun {a t2} (c : SdComp [a] (.prod ArTy t2)) (pat : List FgCapPat)
      (aS : RShp a) (o2 : RShp t2) (hD : sdDomC respOnOutW o2 3699000000 299000000 2000000 0 pat (.cons aS .nil) c)
      (hC : sdCapsC S F pat c) (hL : sdLitsC c) (v : a.denote) (hv : VfW w a v)
      (hSv : SatR w 0 (fgN0 b k) aS v) =>
    (⟨cDom, rfl, certSD_dom2 hc hD (fgCapsOk_of_patEq S b hC) (fgTagsSmall_of_pat pat) hL hN (.cons v .nil)
      (envFitsW_singleton hv) (absEnvSat_singleton (s := aS) hSv) (fun _ h1 h2 => ⟨h1, h2⟩) (by dsimp only [cDom, F]; omega)⟩ :
      ∃ wL, wL = cDom ∧ SdDomOk w c (.cons v .nil) (fun o => SatR w 0 (fgN0 b k) respOnOutW o.1 ∧ SatR w 0 (fgN0 b k) o2 o.2) wL)
  refine fgCoreDispatch_gen hs V A t hlen (W := pqSigDdhRawSiteDPlus w) (CapOK := (· = cDom))
    (P0 := fun o => SatR w 0 (fgN0 b k) respOnOutW o.1 ∧ SatR w 0 (fgN0 b k) (fgSimShpW nNext) o.2)
    (P0spk := fun o => SatR w 0 (fgN0 b k) respOnOutW o.1 ∧ SatR w 0 (fgN0 b k) (fgSimShpW nNext, n0N) o.2)
    hC0F hV rfl (fun c ρ => SdDomOk w c ρ P cap)
    (fun ξ _ _ _ heq h => PqAuthRegimeArms.compOkAt_compRename_eq ξ heq h)
    (fun he h => ⟨⟨trivial, by dsimp only [Expr.eval]; rw [he]; exact h.1⟩, fun v hv => by dsimp only [wireEval, Expr.eval] at hv; rw [he] at hv; exact h.2.1 v hv,
      by dsimp only [compQFit, Expr.eval]; rw [he]; exact h.2.2.1, by dsimp only [dynX, exprWork, Expr.eval]; rw [he]; simpa using h.2.2.2⟩)
    (fun he h => ⟨⟨trivial, by dsimp only [Expr.eval]; rw [he]; exact h.1⟩, fun v hv => by dsimp only [wireEval, Expr.eval] at hv; rw [he] at hv; exact h.2.1 v hv,
      by dsimp only [compQFit, Expr.eval]; rw [he]; exact h.2.2.1, by dsimp only [dynX, exprWork, Expr.eval]; rw [he]; simpa using h.2.2.2⟩)
    (fun core hk0 hpF hwC hArm => compOkAt_mono (hWrap core hk0 hpF (by rcases hwC with rfl | ⟨_, rfl, h⟩ <;> omega) hArm) (fun _ x => x) (by simp [cap, hk0]))
    (fun y hgS haS ⟨h1, h2⟩ => ⟨h1, ⟨h2, hgS⟩, fgAux_to_nNext haS⟩)
    (fun y haS ⟨h1, h2⟩ => ⟨h1, h2, fgAux_to_nNext haS⟩)
    (fun hsS hgS haS => ⟨trivial, ⟨sat_of_le fgSimW_leNext hsS, hgS⟩, fgAux_to_nNext haS⟩)
    (mkC _ patInitPrin _ _ (legInitPrin_dom F) (legInitPrin_caps S F) (legInitPrin_lits F))
    (mkC _ patCorrupt _ _ (legCorrupt_dom F) (legCorrupt_caps S F) (legCorrupt_lits F))
    (mkC _ patGenSpk _ _ (legGenSpk_dom F) (legGenSpk_caps S F) (legGenSpk_lits F))
    (mkC _ patGenOpk _ _ (legGenOpk_dom F) (legGenOpk_caps S F) (legGenOpk_lits F))
    (mkC _ patRegister _ _ legRegister_dom (legRegister_caps S F) legRegister_lits)
    (fun _ _ _ _ _ ht => by subst ht; exact compOkAt_mono (hSend true _ rfl hQF (fg_q_sendOpkW_sat (w := w) hS hN hs.2.2.1 hlen)) (fun _ x => x) (by dsimp only [cap]; rw [show (authGame S).kind _ = 0 from rfl]; simp))
    (fun _ _ _ _ _ ht => by subst ht; exact compOkAt_mono (hSend false _ rfl hQF (fg_q_sendNoOpkW_sat (w := w) hS hN hs.2.2.1 hlen)) (fun _ x => x) (by dsimp only [cap]; rw [show (authGame S).kind _ = 0 from rfl]; simp))
    (fun _ _ _ _ ht => by subst ht; obtain ⟨i, hi⟩ := fg_q_recv3_sat (w := w) hS hN hs.2.2.1 hlen; exact compOkAt_mono (hRecv true _ rfl hQF (fg_recv3_to_recvW i hi)) (fun _ x => x) (by dsimp only [cap]; rw [show (authGame S).kind _ = 0 from rfl]; simp))
    (fun _ _ _ _ ht => by subst ht; obtain ⟨i, hi⟩ := fg_q_recvNoOpk3_sat (w := w) hS hN hs.2.2.1 hlen; exact compOkAt_mono (hRecv false _ rfl hQF (fg_recv3_to_recvW i hi)) (fun _ x => x) (by dsimp only [cap]; rw [show (authGame S).kind _ = 0 from rfl]; simp))
    (fun sec ht hf h1 h2 => by subst ht; exact compOkAt_mono (hRoQ sec rfl hf h1 h2) (fun _ x => x) (by dsimp only [cap]; rw [show (authGame S).kind _ = 1 from rfl]; simp))
    (fun rk dh ht hf h1 h2 => by subst ht; exact compOkAt_mono (hRoRoot rk dh rfl hf h1 h2) (fun _ x => x) (by dsimp only [cap]; rw [show (authGame S).kind _ = 1 from rfl]; simp))

/-- Unified 12-arm short-query `compQFit` dispatcher (shared by `sig`, `gdhSend`, `gdhRecv`). -/
theorem fgCoreDispatch_short {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : k ≤ 2 * b.q_total + 1)
    {sTy cTy : SdT} (V : FgCoreView sTy cTy) (A : FgSpecArms sTy)
    {s : sTy.denote} {c0 : cTy.denote} (t : AuthQuery S) (hlen : ((authGame S).encQ t).length ≤ n)
    {wPa : ℕ} (hC0F : VfW w cTy c0)
    (hV : FgViewOk (b := b) (w := w) (k := k) V c0 t (fgSimShpW n0N) wPa)
    (hWrap : ∀ {pTy} {p : pTy.denote} (core : SdComp [pTy, cTy, AqTy] fgCoreOutTy),
      VfW w pTy p →
      (∃ cap, SdShOk w core (SdPQE p c0 t) (fun _ => True) cap) →
      compQFit SdShTr SigDdhDomQ (V.wrap core) (SdPQE p s t))
    (hSend : ∀ (opk : Bool) (x : authSendQAtomicTy.denote), VfW w authSendQAtomicTy x →
      SatR w 0 (fgN0 b k) sendShW x →
      compQFit SdShTr SigDdhDomQ (if opk then A.sendT else A.sendF)
        (SdPQE x s t))
    (hRecv : ∀ (opk : Bool) (i : Fin 3) (x : authRecvQAtomicTy.denote), VfW w authRecvQAtomicTy x →
      SatR w 0 (fgN0 b k) (recvSh3 i) x →
      compQFit SdShTr SigDdhDomQ (if opk then A.recvT else A.recvF)
        (SdPQE x s t))
    (hRoQ : ∀ (sec : Bytes), t = .roQuery sec → VfW w (PB 192 : SdT) sec →
      SatR w 0 (fgN0 b k) (t := (PB 192 : SdT)) bMaxM sec →
      SatR w 0 (fgN0 b k) (authQueryOffShpC S) ((authCodec S).qenc t) →
      compQFit SdShTr SigDdhDomQ A.roQ
        (.cons (t := (PB 192 : SdT)) sec (SdQEnv s t)))
    (hRoRoot : ∀ (rk dh : Bytes), t = .roRootQuery rk dh →
      VfW w (.prod (PB 32 : SdT) (PB 32 : SdT)) (rk, dh) →
      SatR w 0 (fgN0 b k) (t := .prod (PB 32 : SdT) (PB 32 : SdT)) (bMaxM, bMaxM) (rk, dh) →
      SatR w 0 (fgN0 b k) (authQueryOffShpC S) ((authCodec S).qenc t) →
      compQFit SdShTr SigDdhDomQ A.roRoot
        (.cons (t := .prod (PB 32 : SdT) (PB 32 : SdT)) (rk, dh)
          (SdQEnv s t))) :
    compQFit SdShTr SigDdhDomQ
      (fgDispatchComp (SdF S b) V A) (SdQEnv s t) := by
  let F := SdF S b
  have hc := fgCtx hs (M := 0) (Nat.zero_le _) (by omega : k ≤ 2 * b.q_total + 2)
  have hN := fgN0_ge_2p32 b k; have hQF := fg_q_fits hs t hlen; have hS := hs.2.2.2.1
  let mkC := fun {a out'} (c : SdComp [a] out') (pat : List FgCapPat) (aS : RShp a)
      (hSh : sdShC pat (.cons aS .nil) c) (hC : sdCapsC S F pat c) (hL : sdLitsC c)
      (v : a.denote) (hv : VfW w a v) (hSv : SatR w 0 (fgN0 b k) aS v) =>
    (Exists.imp (fun _ h => ⟨trivial, h⟩) (certSD_short hc hSh (fgCapsOk_of_patEq S b hC)
      (fgTagsSmall_of_pat pat) hL hN (.cons v .nil) (envFitsW_singleton hv) (absEnvSat_singleton (s := aS) hSv)) :
      ∃ wL, True ∧ SdShOk w c (.cons v .nil) (fun _ => True) wL)
  refine fgCoreDispatch_gen hs V A t hlen (W := pqSigDdhZeroSiteD w) (CapOK := fun _ => True)
    (P0 := fun _ => True) (P0spk := fun _ => True) (Pcore := fun _ => True)
    hC0F hV rfl (fun c ρ => compQFit SdShTr SigDdhDomQ c ρ)
    (fun ξ _ _ _ heq h => PqAuthRegimeArms.compQFit_compRename_eq ξ heq h)
    (fun he h => by dsimp only [compQFit, Expr.eval]; rw [he]; exact h) (fun he h => by dsimp only [compQFit, Expr.eval]; rw [he]; exact h)
    (fun core _ hpF _ hArm => hWrap core hpF ⟨_, hArm⟩)
    (fun _ _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => trivial)
    (mkC _ patInitPrin _ (legInitPrin_short F) (legInitPrin_caps S F) (legInitPrin_lits F))
    (mkC _ patCorrupt _ (legCorrupt_short F) (legCorrupt_caps S F) (legCorrupt_lits F))
    (mkC _ patGenSpk _ (legGenSpk_short F) (legGenSpk_caps S F) (legGenSpk_lits F))
    (mkC _ patGenOpk _ (legGenOpk_short F) (legGenOpk_caps S F) (legGenOpk_lits F))
    (mkC _ patRegister _ legRegister_short (legRegister_caps S F) legRegister_lits)
    (fun _ _ _ _ _ ht => by subst ht; exact hSend true _ hQF (fg_q_sendOpkW_sat (w := w) hS hN hs.2.2.1 hlen))
    (fun _ _ _ _ _ ht => by subst ht; exact hSend false _ hQF (fg_q_sendNoOpkW_sat (w := w) hS hN hs.2.2.1 hlen))
    (fun _ _ _ _ ht => by subst ht; obtain ⟨i, hi⟩ := fg_q_recv3_sat (w := w) hS hN hs.2.2.1 hlen; exact hRecv true i _ hQF hi)
    (fun _ _ _ _ ht => by subst ht; obtain ⟨i, hi⟩ := fg_q_recvNoOpk3_sat (w := w) hS hN hs.2.2.1 hlen; exact hRecv false i _ hQF hi)
    hRoQ hRoRoot

/-- Unified 12-arm honest-run `gsupp` dispatcher (shared by `sig`, `gdhSend`, `gdhRecv`). -/
theorem fgCoreDispatch_hon {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : k ≤ 2 * b.q_total + 1)
    {sTy cTy : SdT} (V : FgCoreView sTy cTy) (A : FgSpecArms sTy)
    {s : sTy.denote} {c0 : cTy.denote} (t : AuthQuery S) (hlen : ((authGame S).encQ t).length ≤ n)
    (P : (Ty.prod ArTy sTy).denote → Prop) {wPa : ℕ} (hC0F : VfW w cTy c0)
    (hV : FgViewOk (b := b) (w := w) (k := k) V c0 t (fgSimShpH n0N) wPa)
    (hWrap : ∀ {pTy} {p : pTy.denote} (core : SdComp [pTy, cTy, AqTy] fgCoreOutTy),
      VfW w pTy p →
      (∃ cap, SdHonOk w core (SdPQE p c0 t)
        (fgCorePost w 0 (fgN0 b k) (respBaseOutH S) (fgSimShpH nNext)) cap) →
      ∀ v ∈ gsupp SdI SdHonA
        (wireEval (V.wrap core) (SdPQE p s t)), P v)
    (hSendT : ∀ u i bu m0 m1, t = .sendOPK u i bu m0 m1 →
      ∀ v ∈ gsupp SdI SdHonA
        (wireEval A.sendT (.cons (u.val, (i.val, (bundleV bu, (m0, m1))))
          (SdQEnv s t))), P v)
    (hSendF : ∀ u i bu m0 m1, t = .sendNoOPK u i bu m0 m1 →
      ∀ v ∈ gsupp SdI SdHonA
        (wireEval A.sendF (.cons (u.val, (i.val, (bundleV bu, (m0, m1))))
          (SdQEnv s t))), P v)
    (hRecvT : ∀ k0 j o msg, t = .recvOPK k0 j o msg →
      ∀ v ∈ gsupp SdI SdHonA
        (wireEval A.recvT (.cons (k0.val, (j.val, (o.val, preKeyMsgV msg)))
          (SdQEnv s t))), P v)
    (hRecvF : ∀ k0 j l msg, t = .recvNoOPK k0 j l msg →
      ∀ v ∈ gsupp SdI SdHonA
        (wireEval A.recvF (.cons (k0.val, (j.val, (l.val, preKeyMsgV msg)))
          (SdQEnv s t))), P v)
    (hRoQ : ∀ (sec : Bytes), t = .roQuery sec → VfW w (PB 192 : SdT) sec →
      SatR w 0 (fgN0 b k) (t := (PB 192 : SdT)) bMaxM sec →
      SatR w 0 (fgN0 b k) (authQueryOffShpC S) ((authCodec S).qenc t) →
      ∀ v ∈ gsupp SdI SdHonA
        (wireEval A.roQ (.cons (t := (PB 192 : SdT)) sec (SdQEnv s t))), P v)
    (hRoRoot : ∀ (rk dh : Bytes), t = .roRootQuery rk dh →
      VfW w (.prod (PB 32 : SdT) (PB 32 : SdT)) (rk, dh) →
      SatR w 0 (fgN0 b k) (t := .prod (PB 32 : SdT) (PB 32 : SdT)) (bMaxM, bMaxM) (rk, dh) →
      SatR w 0 (fgN0 b k) (authQueryOffShpC S) ((authCodec S).qenc t) →
      ∀ v ∈ gsupp SdI SdHonA
        (wireEval A.roRoot (.cons (t := .prod (PB 32 : SdT) (PB 32 : SdT)) (rk, dh)
          (SdQEnv s t))), P v) :
    ∀ v ∈ gsupp SdI SdHonA
      (wireEval (fgDispatchComp (SdF S b) V A)
        (SdQEnv s t)), P v := by
  let F := SdF S b
  have hc0 := fgCtx hs (M := 0) (Nat.zero_le _) (by omega : k ≤ 2 * b.q_total + 2)
  have hN := fgN0_ge_2p32 b k
  let mkC := fun {a t2} (c : SdComp [a] (.prod ArTy t2)) (pat : List FgCapPat)
      (aS : RShp a) (o2 : RShp t2) (hH : sdHonC (respBaseOutH S) o2 pat (.cons aS .nil) c)
      (hC : sdCapsC S F pat c) (hL : sdLitsC c) (v : a.denote) (hv : VfW w a v)
      (hSv : SatR w 0 (fgN0 b k) aS v) =>
    (Exists.imp (fun _ h => ⟨trivial, h⟩) (certSD_hon2 hc0 hH (fgCapsOk_of_patEq S b hC)
      (fgTagsSmall_of_pat pat) hL hN (.cons v .nil) (envFitsW_singleton hv)
      (absEnvSat_singleton (s := aS) hSv) (fun _ h1 h2 => ⟨h1, h2⟩)) :
      ∃ wL, True ∧ SdHonOk w c (.cons v .nil) (fun o => SatR w 0 (fgN0 b k) (respBaseOutH S) o.1 ∧ SatR w 0 (fgN0 b k) o2 o.2) wL)
  refine fgCoreDispatch_gen hs V A t hlen (W := pqSigDdhZeroSiteD w) (CapOK := fun _ => True)
    (P0 := fun o => SatR w 0 (fgN0 b k) (respBaseOutH S) o.1 ∧ SatR w 0 (fgN0 b k) (fgSimShpH nNext) o.2)
    (P0spk := fun o => SatR w 0 (fgN0 b k) (respBaseOutH S) o.1 ∧ SatR w 0 (fgN0 b k) (fgSimShpH nNext, n0N) o.2)
    hC0F hV rfl
    (fun c ρ => ∀ v ∈ gsupp SdI SdHonA (wireEval c ρ), P v)
    (fun ξ c _ _ heq h v hv => by rw [wireEval_compRename_eq ξ c heq] at hv; exact h v hv)
    (fun he h v hv => by dsimp only [wireEval, Expr.eval] at hv; rw [he] at hv; exact h v hv)
    (fun he h v hv => by dsimp only [wireEval, Expr.eval] at hv; rw [he] at hv; exact h v hv)
    (fun core _ hpF _ hArm => hWrap core hpF ⟨_, hArm⟩)
    (fun y hgS haS ⟨h1, h2⟩ => ⟨h1, ⟨h2, hgS⟩, fgAux_to_nNext haS⟩)
    (fun y haS ⟨h1, h2⟩ => ⟨h1, h2, fgAux_to_nNext haS⟩)
    (fun hsS hgS haS => ⟨trivial, ⟨sat_of_le fgSimH_leNext hsS, hgS⟩, fgAux_to_nNext haS⟩)
    (mkC _ patInitPrin _ _ (legInitPrin_hon S F) (legInitPrin_caps S F) (legInitPrin_lits F))
    (mkC _ patCorrupt _ _ (legCorrupt_hon S F) (legCorrupt_caps S F) (legCorrupt_lits F))
    (mkC _ patGenSpk _ _ (legGenSpk_hon S F) (legGenSpk_caps S F) (legGenSpk_lits F))
    (mkC _ patGenOpk _ _ (legGenOpk_hon S F) (legGenOpk_caps S F) (legGenOpk_lits F))
    (mkC _ patRegister _ _ (legRegister_hon S) (legRegister_caps S F) legRegister_lits)
    hSendT hSendF hRecvT hRecvF hRoQ hRoRoot

private abbrev patRoQ : List FgCapPat := [.cK, .cK, .cK, .o1, .cK]
private abbrev patRoRoot : List FgCapPat := [.cK, .o1, .cK]

private abbrev a1gRoQCore (F : AuthKindFuels) :=
  fgCoreArm_roQuery (Γ := [PB 192, a1g2ShadowStTy, AqTy]) F
    (.snd (.fst (.fst .v1))) (.snd (.fst .v1)) (.snd .v1) .v0

private abbrev a1gRoRootCore (F : AuthKindFuels) :=
  fgCoreArm_roRootQueryH (Γ := [.prod (PB 32) (PB 32), a1g2ShadowStTy, AqTy]) F
    (.snd (.fst (.fst .v1))) (.snd (.fst .v1)) (.snd .v1) .v0

private theorem a1gRoQ_caps (S : Setup) (F : AuthKindFuels) : sdCapsC S F patRoQ (a1gRoQCore F) := by skrfl
private theorem a1gRoQ_lits (F : AuthKindFuels) : sdLitsC (a1gRoQCore F) := by skrfl
private theorem a1gRoQ_dom (S : Setup) (F : AuthKindFuels) :
    sdDomC respOffOutW ((fgSimShpW nNext, n0N), fgAuxShpW nNext) 55000000 800000 0 15000000 patRoQ
      (.cons bMaxM (.cons (fgA1gStShpW n0N) (.cons (authQueryOffShpC S) .nil))) (a1gRoQCore F) := by skrfl
private theorem a1gRoQ_short (S : Setup) (F : AuthKindFuels) :
    sdShC patRoQ (.cons bMaxM (.cons (fgA1gStShpW n0N) (.cons (authQueryOffShpC S) .nil))) (a1gRoQCore F) := by skrfl
private theorem a1gRoQ_hon (S : Setup) (F : AuthKindFuels) :
    sdHonC (respBaseOutH S) ((fgSimShpH nNext, n0N), fgAuxShpW nNext) patRoQ
      (.cons bMaxM (.cons (fgA1gStShpH n0N) (.cons (authQueryOffShpC S) .nil))) (a1gRoQCore F) := by skrfl

private theorem a1gRoRoot_caps (S : Setup) (F : AuthKindFuels) : sdCapsC S F patRoRoot (a1gRoRootCore F) := by skrfl
private theorem a1gRoRoot_lits (F : AuthKindFuels) : sdLitsC (a1gRoRootCore F) := by skrfl
private theorem a1gRoRoot_dom (S : Setup) (F : AuthKindFuels) :
    sdDomC respOffOutW ((fgSimShpW nNext, n0N), fgAuxShpW nNext) 55000000 800000 0 15000000 patRoRoot
      (.cons (bMaxM, bMaxM) (.cons (fgA1gStShpW n0N) (.cons (authQueryOffShpC S) .nil))) (a1gRoRootCore F) := by skrfl
private theorem a1gRoRoot_short (S : Setup) (F : AuthKindFuels) :
    sdShC patRoRoot (.cons (bMaxM, bMaxM) (.cons (fgA1gStShpW n0N) (.cons (authQueryOffShpC S) .nil))) (a1gRoRootCore F) := by skrfl
private theorem a1gRoRoot_hon (S : Setup) (F : AuthKindFuels) :
    sdHonC (respBaseOutH S) ((fgSimShpH nNext, n0N), fgAuxShpW nNext) patRoRoot
      (.cons (bMaxM, bMaxM) (.cons (fgA1gStShpH n0N) (.cons (authQueryOffShpC S) .nil))) (a1gRoRootCore F) := by skrfl

section A1gArmCerts
attribute [local irreducible] fgCoreArm_initPrin fgCoreArm_corrupt fgCoreArm_genSPKH fgCoreArm_genOPK
  fgCoreArm_sendH fgCoreArm_recv fgCoreArm_roQuery fgCoreArm_roRootQueryH fgCoreArm_revealDh
  fgCoreArm_registerKey a1gWrapCoreArm

private abbrev a1gView (F : AuthKindFuels) {sTy : Ty pqAtomicSig}
    (lift : ∀ {pTy : SdT},
      SdComp [pTy, a1g2ShadowStTy, AqTy]
        (.prod ArTy a1g2ShadowStTy) →
      SdComp [pTy, sTy, AqTy]
        (.prod ArTy sTy)) : FgCoreView sTy a1g2ShadowStTy where
  paE := .fst (.fst (.fst .v1))
  simE := .snd (.fst (.fst .v1))
  sigBE := .snd (.fst .v1)
  auxE := .snd .v1
  wrap core := lift (a1gWrapCoreArm F .v1 core)

private theorem a1gSt_to_nNext_W {w M N0 : ℕ} {st : a1g2ShadowStTy.denote}
    (h : SatR w M N0 (fgA1gStShpW n0N) st) :
    SatR w M N0 (fgA1gStShpW nNext) st := sat_of_le (by krfl) h

private theorem a1gSt_to_nNext_H {w M N0 : ℕ} {st : a1g2ShadowStTy.denote}
    (h : SatR w M N0 (fgA1gStShpH n0N) st) :
    SatR w M N0 (fgA1gStShpH nNext) st := sat_of_le (by krfl) h

private theorem a1gWrap_dom {w N0 : ℕ} {F : AuthKindFuels} (hc : RegimeCtx w 0 N0 F)
    (hN : 2 ^ 32 ≤ N0) {pTy : SdT} {p : pTy.denote} {st : a1g2ShadowStTy.denote}
    {q : AqTy.denote} {rS : RShp ArTy} {wCore cap : ℕ}
    (core : SdComp [pTy, a1g2ShadowStTy, AqTy] fgCoreOutTy)
    (hF : EfW w (.cons p (.cons st (.cons q .nil))))
    (hst : SatR w 0 N0 (fgA1gStShpW n0N) st)
    (hNone : SatR w 0 N0 rS (.inl ()))
    (hCore : SdDomOk w
      core (.cons p (.cons st (.cons q .nil)))
      (fun o => SatR w 0 N0 rS o.1 ∧
        SatR w 0 N0 (fgSimShpW nNext, n0N) o.2.1 ∧
        SatR w 0 N0 (fgAuxShpW nNext) o.2.2) wCore)
    (hCap : (100000 + 100000 * F.K_on) + wCore ≤ cap) :
    SdDomOk w
      (a1gWrapCoreArm F .v1 core) (.cons p (.cons st (.cons q .nil)))
      (fun o => SatR w 0 N0 rS o.1 ∧
        SatR w 0 N0 (fgA1gStShpW nNext) o.2) cap :=
  compOkAt_mono (compOkAt_a1gWrapCoreArm hc hN rfl core hF hst hNone (a1gSt_to_nNext_W hst)
    (compOkAt_mono hCore (fun _ ⟨h1, h2, h3⟩ => ⟨h1, ⟨⟨hst.1.1.1, h2.1⟩, h2.2⟩, h3⟩) le_rfl))
    (fun _ h => h) hCap

private theorem a1gWrap_short {w N0 : ℕ} {F : AuthKindFuels} (hc : RegimeCtx w 0 N0 F)
    (hN : 2 ^ 32 ≤ N0) {pTy : SdT} {p : pTy.denote} {st : a1g2ShadowStTy.denote}
    {q : AqTy.denote}
    (core : SdComp [pTy, a1g2ShadowStTy, AqTy] fgCoreOutTy)
    (hF : EfW w (.cons p (.cons st (.cons q .nil))))
    (hst : SatR w 0 N0 (fgA1gStShpW n0N) st)
    (hCore : ∃ cap, SdShOk w core (.cons p (.cons st (.cons q .nil))) (fun _ => True) cap) :
    ∃ cap, SdShOk w (a1gWrapCoreArm F .v1 core)
      (.cons p (.cons st (.cons q .nil))) (fun _ => True) cap :=
  let ⟨_, hC⟩ := hCore
  ⟨_, compOkAt_mono (compOkAt_a1gWrapCoreArm (Pr := fun _ => True) (Pst := fun _ => True)
    hc hN rfl core hF hst trivial trivial
    (compOkAt_mono hC (fun _ _ => ⟨trivial, trivial⟩) le_rfl)) (fun _ _ => trivial) le_rfl⟩

private theorem a1gWrap_hon {w M N0 : ℕ} {F : AuthKindFuels} (hc : RegimeCtx w M N0 F)
    (hN : 2 ^ 32 ≤ N0) {pTy : SdT} {p : pTy.denote} {st : a1g2ShadowStTy.denote}
    {q : AqTy.denote} {Pr : ArTy.denote → Prop}
    (core : SdComp [pTy, a1g2ShadowStTy, AqTy] fgCoreOutTy)
    (hF : EfW w (.cons p (.cons st (.cons q .nil))))
    (hst : SatR w M N0 (fgA1gStShpH n0N) st)
    (hNone : Pr (.inl ()))
    (hCore : ∃ cap, SdHonOk w core (.cons p (.cons st (.cons q .nil)))
      (fun o => Pr o.1 ∧ SatR w M N0 (fgSimShpH nNext, n0N) o.2.1 ∧
        SatR w M N0 (fgAuxShpW nNext) o.2.2) cap) :
    ∃ cap, SdHonOk w (a1gWrapCoreArm F .v1 core) (.cons p (.cons st (.cons q .nil)))
      (fun o => Pr o.1 ∧ SatR w M N0 (fgA1gStShpH nNext) o.2) cap :=
  let ⟨_, hC⟩ := hCore
  ⟨_, compOkAt_a1gWrapCoreArm hc hN rfl core hF (sat_of_le fgA1gStH_le_W hst) hNone
    (a1gSt_to_nNext_H hst) (compOkAt_mono hC (fun _ ⟨h1, h2, h3⟩ => ⟨h1, ⟨⟨hst.1.1.1, h2.1⟩, h2.2⟩, h3⟩) le_rfl)⟩

/-- Lifted `a1g` 12-arm bundle (`gdhSend` via `lift = id`, `gdhRecv` via `lift = a1gRecvLiftA1gArm`). -/
structure A1gLiftArms (sTy : SdT) where
  lift : ∀ {pTy : SdT},
    SdComp [pTy, a1g2ShadowStTy, AqTy] (.prod ArTy a1g2ShadowStTy) →
    SdComp [pTy, sTy, AqTy] (.prod ArTy sTy)
  sendT : SdComp [authSendQAtomicTy, sTy, AqTy] (.prod ArTy sTy)
  sendF : SdComp [authSendQAtomicTy, sTy, AqTy] (.prod ArTy sTy)
  recvT : SdComp [authRecvQAtomicTy, sTy, AqTy] (.prod ArTy sTy)
  recvF : SdComp [authRecvQAtomicTy, sTy, AqTy] (.prod ArTy sTy)

abbrev A1gLiftArms.dispatch {sTy : Ty pqAtomicSig} (L : A1gLiftArms sTy) (F : AuthKindFuels) :
    SdComp [sTy, AqTy] (.prod ArTy sTy) :=
  dispatchAuthQ .v1 (L.lift (a1gArm_initPrin F)) (L.lift (a1gArm_corrupt F))
    (L.lift (a1gArm_genSPKH F)) (L.lift (a1gArm_genOPK F)) L.sendT L.sendF L.recvT L.recvF
    (L.lift (a1gArm_roQuery F)) (L.lift (a1gArm_roRootQueryH F))
    (L.lift (a1gArm_revealDh F)) (L.lift (a1gArm_registerKey F))

private theorem a1gViewOk {S : Setup} {b : QueryBudget} {w k : ℕ} {sTy : SdT}
    (F : AuthKindFuels) (L : A1gLiftArms sTy) {s0 : a1g2ShadowStTy.denote} {t : AuthQuery S}
    {simS : RShp (embedTy fgSimTy)}
    (hSt0 : SatR w 0 (fgN0 b k) (((fgParams2Shp, simS), n0N), fgAuxShpW n0N) s0) :
    FgViewOk (b := b) (w := w) (k := k) (a1gView F L.lift) s0 t simS 0 :=
  ⟨fun _ _ => ⟨trivial, le_rfl, hSt0.1.1.1⟩, fun _ _ => ⟨trivial, rfl, hSt0.1.1.2⟩,
   fun _ _ => ⟨trivial, rfl, hSt0.1.2⟩, fun _ _ => ⟨trivial, rfl, hSt0.2⟩⟩

/-- Parameterized 12-arm worst-case dispatch sharing all 8 non-send/recv `a1gArm_*` certs. -/
theorem a1g2Dispatch_dom {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : k ≤ 2 * b.q_total + 1)
    {sTy : SdT} {s : sTy.denote} (t : AuthQuery S)
    (hlen : ((authGame S).encQ t).length ≤ n) (L : A1gLiftArms sTy)
    (P : (Ty.prod ArTy sTy).denote → Prop)
    (s0 : a1g2ShadowStTy.denote) (hSt0F : VfW w a1g2ShadowStTy s0)
    (hSt0 : SatR w 0 (fgN0 b k) (fgA1gStShpW n0N) s0)
    (hLift : ∀ {pTy : SdT} {p : pTy.denote} {rS : RShp ArTy} {cap : ℕ}
      (arm : SdComp [pTy, a1g2ShadowStTy, AqTy] (.prod ArTy a1g2ShadowStTy)),
      (rS = respOnOutW ∧ (authGame S).kind t = 0 ∧ cap = fgOnCap (SdF S b) ∨
       rS = respOffOutW ∧ (authGame S).kind t = 1 ∧ cap = fgOffCap (SdF S b)) →
      VfW w pTy p →
      SdDomOk w arm (SdPQE p s0 t)
        (fun o => SatR w 0 (fgN0 b k) rS o.1 ∧ SatR w 0 (fgN0 b k) (fgA1gStShpW nNext) o.2) cap →
      SdDomOk w (L.lift arm) (SdPQE p s t) P
        (if (authGame S).kind t = 0 then fgOnCap (SdF S b) else fgOffCap (SdF S b)))
    (hSend : ∀ (opk : Bool) (x : authSendQAtomicTy.denote), (authGame S).kind t = 0 →
      VfW w authSendQAtomicTy x → SatR w 0 (fgN0 b k) sendShW x →
      SdDomOk w (if opk then L.sendT else L.sendF) (SdPQE x s t)
        P (fgOnCap (SdF S b)))
    (hRecv : ∀ (opk : Bool) (x : authRecvQAtomicTy.denote), (authGame S).kind t = 0 →
      VfW w authRecvQAtomicTy x → SatR w 0 (fgN0 b k) recvShW x →
      SdDomOk w (if opk then L.recvT else L.recvF) (SdPQE x s t)
        P (fgOnCap (SdF S b))) :
    let F := SdF S b
    SdDomOk w (L.dispatch F) (SdQEnv s t) P
      (if (authGame S).kind t = 0 then fgOnCap F else fgOffCap F) := by
  let F := SdF S b
  have hc := fgCtx hs (M := 0) (Nat.zero_le _) (by omega : k ≤ 2 * b.q_total + 2)
  have hN := fgN0_ge_2p32 b k; have hQF := fg_q_fits hs t hlen
  have hOffC : (100000 + 100000 * F.K_on) + (55000000 + 800000 * F.K_on + 15000000 * (2 * bits F.K_cap + 2)) ≤ fgOffCap F := by
    dsimp only [fgOffCap, F]; clear * -; omega
  have hRo : ∀ {pTy : SdT} (p : pTy.denote) (pS : RShp pTy)
      (core : SdComp [pTy, a1g2ShadowStTy, AqTy] fgCoreOutTy) (pat : List FgCapPat),
      (authGame S).kind t = 1 →
      checkWp2 respOffOutW ((fgSimShpW nNext, n0N), fgAuxShpW nNext) 55000000 800000 0 15000000
        (evalCompR SdI pqSigDdhHooksDom true (pat.map fgCapPatTag)
          (.cons pS (.cons (fgA1gStShpW n0N) (.cons (authQueryOffShpC S) .nil))) core) = true →
      compLoopCaps SdI core = pat.map (fgCapPatVal S F) →
      compLitsLeBI SdI rfl (2 ^ 32) core = true →
      VfW w pTy p → SatR w 0 (fgN0 b k) pS p →
      SatR w 0 (fgN0 b k) (authQueryOffShpC S) ((authCodec S).qenc t) →
      SdDomOk w (L.lift (a1gWrapCoreArm F .v1 core)) (SdPQE p s t) P (fgOffCap F) :=
    fun p _ core pat hk1 hD hC hL hpF hpS hqS =>
      compOkAt_mono (hLift (a1gWrapCoreArm F .v1 core) (Or.inr ⟨rfl, hk1, rfl⟩) hpF
        (a1gWrap_dom (rS := respOffOutW) hc hN core ⟨hpF, hSt0F, hQF, trivial⟩ hSt0 trivial
          (certSD_dom2 (cap := 55000000 + 800000 * F.K_on + 15000000 * (2 * bits F.K_cap + 2))
            hc hD (fgCapsOk_of_patEq S b hC) (fgTagsSmall_of_pat pat) hL hN
            (SdPQE p s0 t)
            ⟨hpF, hSt0F, hQF, trivial⟩ ⟨hpS, hSt0, hqS, trivial⟩ (fun _ h1 h2 => ⟨h1, h2.1, h2.2⟩)
            (by dsimp only [F]; clear * -; omega)) hOffC)) (fun _ h => h) (by simp [hk1, F])
  exact fgCoreDispatch_dom hs hk (a1gView F L.lift)
    ⟨L.sendT, L.sendF, L.recvT, L.recvF, L.lift (a1gArm_roQuery F), L.lift (a1gArm_roRootQueryH F)⟩
    t hlen P 0 (fgOnCap F) (fgOffCap F) hSt0F (a1gViewOk F L hSt0)
    (fun core hk0 hpF hwC hCore => compOkAt_mono
      (hLift _ (Or.inl ⟨rfl, hk0, rfl⟩) hpF
        (a1gWrap_dom hc hN core ⟨hpF, hSt0F, hQF, trivial⟩ hSt0 trivial hCore
          (by dsimp only [fgOnCap, F] at hwC ⊢; clear * - hwC; omega)))
      (fun _ h => h) (by simp [hk0, F]))
    hSend hRecv
    (fun sec ht => by subst ht; exact hRo sec bMaxM (a1gRoQCore F) patRoQ rfl (a1gRoQ_dom S F) (a1gRoQ_caps S F) (a1gRoQ_lits F))
    (fun rk dh ht => by subst ht; exact hRo (rk, dh) (bMaxM, bMaxM) (a1gRoRootCore F) patRoRoot rfl (a1gRoRoot_dom S F) (a1gRoRoot_caps S F) (a1gRoRoot_lits F))

/-- Parameterized 12-arm short-query `compQFit` dispatch sharing all 8 non-send/recv arms. -/
theorem a1g2Dispatch_short {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : k ≤ 2 * b.q_total + 1)
    {sTy : SdT} {s : sTy.denote} (t : AuthQuery S)
    (hlen : ((authGame S).encQ t).length ≤ n) (L : A1gLiftArms sTy)
    (s0 : a1g2ShadowStTy.denote) (hSt0F : VfW w a1g2ShadowStTy s0)
    (hSt0 : SatR w 0 (fgN0 b k) (fgA1gStShpW n0N) s0)
    (hLift : ∀ {pTy : SdT} {p : pTy.denote}
      (arm : SdComp [pTy, a1g2ShadowStTy, AqTy] (.prod ArTy a1g2ShadowStTy)),
      VfW w pTy p →
      (∃ cap, SdShOk w arm (SdPQE p s0 t) (fun _ => True) cap) →
      compQFit SdShTr SigDdhDomQ (L.lift arm) (SdPQE p s t))
    (hSend : ∀ (opk : Bool) (x : authSendQAtomicTy.denote), VfW w authSendQAtomicTy x →
      SatR w 0 (fgN0 b k) sendShW x →
      compQFit SdShTr SigDdhDomQ (if opk then L.sendT else L.sendF)
        (SdPQE x s t))
    (hRecv : ∀ (opk : Bool) (i : Fin 3) (x : authRecvQAtomicTy.denote), VfW w authRecvQAtomicTy x →
      SatR w 0 (fgN0 b k) (recvSh3 i) x →
      compQFit SdShTr SigDdhDomQ (if opk then L.recvT else L.recvF)
        (SdPQE x s t)) :
    let F := SdF S b
    compQFit SdShTr SigDdhDomQ (L.dispatch F) (SdQEnv s t) := by
  let F := SdF S b
  have hc := fgCtx hs (M := 0) (Nat.zero_le _) (by omega : k ≤ 2 * b.q_total + 2)
  have hN := fgN0_ge_2p32 b k; have hQF := fg_q_fits hs t hlen
  have hRo : ∀ {pTy : SdT} (p : pTy.denote) (pS : RShp pTy)
      (core : SdComp [pTy, a1g2ShadowStTy, AqTy] fgCoreOutTy) (pat : List FgCapPat),
      checkShort (evalCompR SdI pqSigDdhHooksShort true (pat.map fgCapPatTag)
        (.cons pS (.cons (fgA1gStShpW n0N) (.cons (authQueryOffShpC S) .nil))) core) = true →
      compLoopCaps SdI core = pat.map (fgCapPatVal S F) →
      compLitsLeBI SdI rfl (2 ^ 32) core = true →
      VfW w pTy p → SatR w 0 (fgN0 b k) pS p →
      SatR w 0 (fgN0 b k) (authQueryOffShpC S) ((authCodec S).qenc t) →
      compQFit SdShTr SigDdhDomQ (L.lift (a1gWrapCoreArm F .v1 core))
        (SdPQE p s t) :=
    fun _ _ core pat hSh hC hL hpF hpS hqS =>
      hLift (a1gWrapCoreArm F .v1 core) hpF (a1gWrap_short hc hN core ⟨hpF, hSt0F, hQF, trivial⟩ hSt0
        (certSD_short hc hSh (fgCapsOk_of_patEq S b hC) (fgTagsSmall_of_pat pat) hL hN _
          ⟨hpF, hSt0F, hQF, trivial⟩ ⟨hpS, hSt0, hqS, trivial⟩))
  exact fgCoreDispatch_short hs hk (a1gView F L.lift)
    ⟨L.sendT, L.sendF, L.recvT, L.recvF, L.lift (a1gArm_roQuery F), L.lift (a1gArm_roRootQueryH F)⟩
    t hlen hSt0F (a1gViewOk F L hSt0)
    (fun core hpF hCore => hLift _ hpF (a1gWrap_short hc hN core ⟨hpF, hSt0F, hQF, trivial⟩ hSt0 hCore))
    hSend hRecv
    (fun sec _ => hRo sec bMaxM (a1gRoQCore F) patRoQ (a1gRoQ_short S F) (a1gRoQ_caps S F) (a1gRoQ_lits F))
    (fun rk dh _ => hRo (rk, dh) (bMaxM, bMaxM) (a1gRoRootCore F) patRoRoot (a1gRoRoot_short S F) (a1gRoRoot_caps S F) (a1gRoRoot_lits F))

/-- Parameterized 12-arm honest-run `gsupp` dispatch sharing all 8 non-send/recv arms. -/
theorem a1g2Dispatch_hon {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : k ≤ 2 * b.q_total + 1)
    {sTy : SdT} {s : sTy.denote} (t : AuthQuery S)
    (hlen : ((authGame S).encQ t).length ≤ n) (L : A1gLiftArms sTy)
    (P : (Ty.prod ArTy sTy).denote → Prop)
    (s0 : a1g2ShadowStTy.denote) (hSt0F : VfW w a1g2ShadowStTy s0)
    (hSt0 : SatR w 0 (fgN0 b k) (fgA1gStShpH n0N) s0)
    (hLift : ∀ {pTy : SdT} {p : pTy.denote}
      {arm : SdComp [pTy, a1g2ShadowStTy, AqTy] (.prod ArTy a1g2ShadowStTy)},
      VfW w pTy p →
      (∃ cap, SdHonOk w arm (SdPQE p s0 t)
        (fun o => SatR w 0 (fgN0 b k) (respBaseOutH S) o.1 ∧ SatR w 0 (fgN0 b k) (fgA1gStShpH nNext) o.2) cap) →
      ∀ v ∈ gsupp SdI SdHonA
        (wireEval (L.lift arm) (SdPQE p s t)), P v)
    (hSendT : ∀ u i bu m0 m1, t = .sendOPK u i bu m0 m1 →
      ∀ v ∈ gsupp SdI SdHonA
        (wireEval L.sendT (.cons (u.val, (i.val, (bundleV bu, (m0, m1))))
          (SdQEnv s t))), P v)
    (hSendF : ∀ u i bu m0 m1, t = .sendNoOPK u i bu m0 m1 →
      ∀ v ∈ gsupp SdI SdHonA
        (wireEval L.sendF (.cons (u.val, (i.val, (bundleV bu, (m0, m1))))
          (SdQEnv s t))), P v)
    (hRecvT : ∀ k0 j o msg, t = .recvOPK k0 j o msg →
      ∀ v ∈ gsupp SdI SdHonA
        (wireEval L.recvT (.cons (k0.val, (j.val, (o.val, preKeyMsgV msg)))
          (SdQEnv s t))), P v)
    (hRecvF : ∀ k0 j l msg, t = .recvNoOPK k0 j l msg →
      ∀ v ∈ gsupp SdI SdHonA
        (wireEval L.recvF (.cons (k0.val, (j.val, (l.val, preKeyMsgV msg)))
          (SdQEnv s t))), P v) :
    let F := SdF S b
    ∀ v ∈ gsupp SdI SdHonA
      (wireEval (L.dispatch F) (SdQEnv s t)), P v := by
  let F := SdF S b
  have hc0 := fgCtx hs (M := 0) (Nat.zero_le _) (by omega : k ≤ 2 * b.q_total + 2)
  have hN := fgN0_ge_2p32 b k; have hQF := fg_q_fits hs t hlen
  have hRo : ∀ {pTy : SdT} (p : pTy.denote) (pS : RShp pTy)
      (core : SdComp [pTy, a1g2ShadowStTy, AqTy] fgCoreOutTy) (pat : List FgCapPat),
      checkHon2 (respBaseOutH S) ((fgSimShpH nNext, n0N), fgAuxShpW nNext)
        (evalCompR SdI pqSigDdhHooksHonest true (pat.map fgCapPatTag)
          (.cons pS (.cons (fgA1gStShpH n0N) (.cons (authQueryOffShpC S) .nil))) core) = true →
      compLoopCaps SdI core = pat.map (fgCapPatVal S F) →
      compLitsLeBI SdI rfl (2 ^ 32) core = true →
      VfW w pTy p → SatR w 0 (fgN0 b k) pS p →
      SatR w 0 (fgN0 b k) (authQueryOffShpC S) ((authCodec S).qenc t) →
      ∀ v ∈ gsupp SdI SdHonA
        (wireEval (L.lift (a1gWrapCoreArm F .v1 core)) (SdPQE p s t)), P v :=
    fun p _ core pat hH hC hL hpF hpS hqS =>
      hLift (arm := a1gWrapCoreArm F .v1 core) hpF (a1gWrap_hon hc0 hN core ⟨hpF, hSt0F, hQF, trivial⟩ hSt0 trivial
        (certSD_hon2 hc0 hH (fgCapsOk_of_patEq S b hC) (fgTagsSmall_of_pat pat) hL hN
          (SdPQE p s0 t)
          ⟨hpF, hSt0F, hQF, trivial⟩ ⟨hpS, hSt0, hqS, trivial⟩ (fun _ h1 h2 => ⟨h1, h2.1, h2.2⟩)))
  exact fgCoreDispatch_hon hs hk (a1gView F L.lift)
    ⟨L.sendT, L.sendF, L.recvT, L.recvF, L.lift (a1gArm_roQuery F), L.lift (a1gArm_roRootQueryH F)⟩
    t hlen P hSt0F (a1gViewOk F L hSt0)
    (fun core hpF hCore => hLift hpF (a1gWrap_hon hc0 hN core ⟨hpF, hSt0F, hQF, trivial⟩ hSt0 trivial hCore))
    hSendT hSendF hRecvT hRecvF
    (fun sec _ => hRo sec bMaxM (a1gRoQCore F) patRoQ (a1gRoQ_hon S F) (a1gRoQ_caps S F) (a1gRoQ_lits F))
    (fun rk dh _ => hRo (rk, dh) (bMaxM, bMaxM) (a1gRoRootCore F) patRoRoot (a1gRoRoot_hon S F) (a1gRoRoot_caps S F) (a1gRoRoot_lits F))

/-- Shared honest send-arm query-unpacking lemma (reused by `gdhSend` and `sig`). -/
theorem fgHonSend_unpack {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : UnboundedAuthSide S b w n) {t : AuthQuery S} (hlen : ((authGame S).encQ t).length ≤ n)
    {u bu m0 m1} {x : authSendQAtomicTy.denote}
    (ht : (∃ i, t = .sendOPK u i bu m0 m1 ∧ x = (u.val, (i.val, (bundleV bu, (m0, m1))))) ∨
      (∃ i, t = .sendNoOPK u i bu m0 m1 ∧ x = (u.val, (i.val, (bundleV bu, (m0, m1))))))
    (hEq : m0.length = m1.length) :
    m0.length ≤ 2 ^ 20 ∧
      SatR w m0.length (fgN0 b k) sendShH x ∧
      ∀ r, SatR w m0.length (fgN0 b k) (respSendOutH S) r →
        (BitCodec.encode ((authCodec S).rdec t r)).length ≤ n := by
  have hN := fgN0_ge_2p32 b k; have hS := hs.2.2.2.1
  rcases ht with ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩
  · exact ⟨(fg_sendQ_lens_le hs.2.2.1 hlen).1,
      authQuerySendShpH_sat (w := w) (N0 := fgN0 b k) (idx := 0) (M := m0.length)
        hS hN hs.2.2.1 _ (Or.inl ⟨u, i, bu, m0, m1, rfl, le_rfl, hEq.symm.le⟩) hlen,
      fun r hr => encode_rdec_le_of_respFitR hs.2.1 _ hlen r
        (respSendOutH_to_respFitR (Or.inl ⟨u, i, bu, m0, m1, rfl, rfl, hEq.symm⟩) hr)⟩
  · exact ⟨(fg_sendNoOpkQ_lens_le hs.2.2.1 hlen).1,
      authQuerySendShpH_sat (w := w) (N0 := fgN0 b k) (idx := 0) (M := m0.length)
        hS hN hs.2.2.1 _ (Or.inr ⟨u, i, bu, m0, m1, rfl, le_rfl, hEq.symm.le⟩) hlen,
      fun r hr => encode_rdec_le_of_respFitR hs.2.1 _ hlen r
        (respSendOutH_to_respFitR (Or.inr ⟨u, i, bu, m0, m1, rfl, rfl, hEq.symm⟩) hr)⟩

/-- Shared honest recv-arm query-unpacking lemma (reused by `gdhSend` and `sig`). -/
theorem fgHonRecv_unpack {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : UnboundedAuthSide S b w n) {t : AuthQuery S} (hlen : ((authGame S).encQ t).length ≤ n)
    {k0 j msg} {x : authRecvQAtomicTy.denote}
    (ht : (∃ o, t = .recvOPK k0 j o msg ∧ x = (k0.val, (j.val, (o.val, preKeyMsgV msg)))) ∨
      (∃ l, t = .recvNoOPK k0 j l msg ∧ x = (k0.val, (j.val, (l.val, preKeyMsgV msg))))) :
    (165 ≤ msg.hdr.kemCt.length → msg.aeadCt.length ≤ 2 ^ 20 ∧
      SatR w msg.aeadCt.length (fgN0 b k) recvShH x ∧
      ∀ r, SatR w msg.aeadCt.length (fgN0 b k) (respRecvOutH S) r →
        (BitCodec.encode ((authCodec S).rdec t r)).length ≤ n) ∧
    (¬ 165 ≤ msg.hdr.kemCt.length →
      SatR w 0 (fgN0 b k) recvShShortH x) := by
  have hN := fgN0_ge_2p32 b k; have hS := hs.2.2.2.1
  rcases ht with ⟨o, rfl, rfl⟩ | ⟨l, rfl, rfl⟩
  · exact ⟨fun hKem => ⟨fg_recvQ_ct_le hs.2.2.1 hlen,
      authQueryRecvShpH_sat (w := w) (N0 := fgN0 b k) (idx := 0) (M := msg.aeadCt.length)
        hS hN hs.2.2.1 _ (Or.inl ⟨k0, j, o, msg, rfl, le_rfl⟩) hlen,
      fun r hr => encode_rdec_le_of_respFitR hs.2.1 _ hlen r
        (respRecvOutH_to_respFitR (Or.inl ⟨k0, j, o, msg, rfl, hKem, le_rfl⟩) hr)⟩,
      fun hKem => authQueryRecvShortKemShpH_sat (w := w) (N0 := fgN0 b k) (idx := 0) (M := 0)
        hS hN hs.2.2.1 _ (Or.inl ⟨k0, j, o, msg, rfl, by omega⟩) hlen⟩
  · exact ⟨fun hKem => ⟨fg_recvNoOpkQ_ct_le hs.2.2.1 hlen,
      authQueryRecvShpH_sat (w := w) (N0 := fgN0 b k) (idx := 0) (M := msg.aeadCt.length)
        hS hN hs.2.2.1 _ (Or.inr ⟨k0, j, l, msg, rfl, le_rfl⟩) hlen,
      fun r hr => encode_rdec_le_of_respFitR hs.2.1 _ hlen r
        (respRecvOutH_to_respFitR (Or.inr ⟨k0, j, l, msg, rfl, hKem, le_rfl⟩) hr)⟩,
      fun hKem => authQueryRecvShortKemShpH_sat (w := w) (N0 := fgN0 b k) (idx := 0) (M := 0)
        hS hN hs.2.2.1 _ (Or.inr ⟨k0, j, l, msg, rfl, by omega⟩) hlen⟩

/-- Full 12-arm `a1g2KindHandleH` worst-case `CompOkAt` (reused verbatim by `AuthM5GdhSendCert`). -/
theorem a1g2KindHandleH_dom {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : k ≤ 2 * b.q_total + 1)
    {s : a1g2ShadowStTy.denote} (t : AuthQuery S) (hlen : ((authGame S).encQ t).length ≤ n)
    (hSt : SatR w 0 (fgN0 b k) (fgA1gStShpW n0N) s) :
    let F := SdF S b
    SdDomOk w
      (a1g2KindHandleH S b) (SdQEnv s t)
      (fun v => NoDhSecretsAuth v.1 ∧
        SatR w 0 (fgN0 b (k + 1)) (fgA1gStShpW n0N) v.2 ∧
        (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤
          if (authGame S).kind t = 0 then fgRespOnMax else 3000)
      (if (authGame S).kind t = 0 then fgOnCap F else fgOffCap F) := by
  let F := SdF S b
  have hc := fgCtx hs (M := 0) (Nat.zero_le _) (by omega : k ≤ 2 * b.q_total + 2)
  have hN := fgN0_ge_2p32 b k; have hStF := sat_a1gStW_to_fits hc hSt; have hQF := fg_q_fits hs t hlen
  have hOnP : ∀ (o : ArTy.denote × a1g2ShadowStTy.denote), (authGame S).kind t = 0 →
      SatR w 0 (fgN0 b k) respOnOutW o.1 ∧
      SatR w 0 (fgN0 b k) (fgA1gStShpW nNext) o.2 →
      NoDhSecretsAuth o.1 ∧
        SatR w 0 (fgN0 b (k + 1)) (fgA1gStShpW n0N) o.2 ∧
        (BitCodec.encode ((authCodec S).rdec t o.1)).length ≤
          if (authGame S).kind t = 0 then fgRespOnMax else 3000 := fun o hk0 ⟨h1, h2⟩ => by
    obtain ⟨hno, hl⟩ := respOnOutW_noDh_and_len t h1
    exact ⟨hno, sat_noM_step fgA1gStW_nNext_noM fgA1gStW_leShift (fgN0_step b k) h2, by simp [hk0, fgRespOnMax, hl]⟩
  unfold a1g2KindHandleH
  refine a1g2Dispatch_dom hs hk t hlen
    ⟨fun arm => arm, a1gArm_sendH S F true, a1gArm_sendH S F false, a1gArm_recv S F true, a1gArm_recv S F false⟩
    _ s hStF hSt ?_ ?_ ?_
  · rintro _ _ _ _ arm (⟨rfl, hk0, rfl⟩ | ⟨rfl, hk1, rfl⟩) _ hArm
    · exact compOkAt_mono hArm (fun _ h => hOnP _ hk0 h) (by simp [hk0])
    · refine compOkAt_mono hArm (fun o ⟨h1, h2⟩ => ?_) (by simp [hk1])
      obtain ⟨hno, hl⟩ := respOffOutW_noDh_and_len t h1
      exact ⟨hno, sat_noM_step fgA1gStW_nNext_noM fgA1gStW_leShift (fgN0_step b k) h2,
        by rw [hk1]; simp only [Nat.one_ne_zero, ↓reduceIte]; exact hl.trans (by decide)⟩
  · intro opk x hk0 hxF hx
    let ρ := Env.cons (t := authSendQAtomicTy) x (SdQEnv s t)
    have hF : EfW w ρ := ⟨hxF, hStF, hQF, trivial⟩
    cases opk <;> exact compOkAt_mono
      (a1gWrap_dom (rS := respOnOutW) hc hN _ hF hSt trivial
        (fgCoreArm_sendH_dom hc hN _ (.fst (.fst (.fst .v1))) (.snd (.fst (.fst .v1)))
          (.snd (.fst .v1)) (.snd .v1) .v0 ρ hF trivial (le_refl 0)
          hSt.1.1.1 trivial rfl hSt.1.1.2 trivial rfl hSt.1.2 trivial rfl hSt.2 trivial rfl hx)
        (by dsimp only [fgOnCap, F]; clear * -; omega)) (fun _ h => hOnP _ hk0 h) le_rfl
  · intro opk x hk0 hxF hx
    let ρ := Env.cons (t := authRecvQAtomicTy) x (SdQEnv s t)
    have hF : EfW w ρ := ⟨hxF, hStF, hQF, trivial⟩
    cases opk <;> exact compOkAt_mono
      (a1gWrap_dom (rS := respOnOutW) hc hN _ hF hSt trivial
        (fgCoreArm_recv_dom hc hN _ (.snd (.fst (.fst .v1))) (.snd (.fst .v1)) (.snd .v1) .v0 ρ hF
          trivial rfl hSt.1.1.2 trivial rfl hSt.1.2 trivial rfl hSt.2 trivial rfl hx)
        (by dsimp only [fgOnCap, F]; clear * -; omega)) (fun _ h => hOnP _ hk0 h) le_rfl

/-- Full 12-arm `a1g2KindHandleH` short-query `compQFit` (reused verbatim by `AuthM5GdhSendCert`). -/
theorem a1g2KindHandleH_short {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : k ≤ 2 * b.q_total + 1)
    {s : a1g2ShadowStTy.denote} (t : AuthQuery S) (hlen : ((authGame S).encQ t).length ≤ n)
    (hSt : SatR w 0 (fgN0 b k) (fgA1gStShpW n0N) s) :
    compQFit SdShTr SigDdhDomQ
      (a1g2KindHandleH S b) (SdQEnv s t) := by
  let F := SdF S b
  have hc := fgCtx hs (M := 0) (Nat.zero_le _) (by omega : k ≤ 2 * b.q_total + 2)
  have hN := fgN0_ge_2p32 b k; have hStF := sat_a1gStW_to_fits hc hSt; have hQF := fg_q_fits hs t hlen
  unfold a1g2KindHandleH
  refine a1g2Dispatch_short hs hk t hlen
    ⟨fun arm => arm, a1gArm_sendH S F true, a1gArm_sendH S F false, a1gArm_recv S F true, a1gArm_recv S F false⟩
    s hStF hSt (fun _ _ ⟨_, h⟩ => h.2.2.1) ?_ ?_
  · intro opk x hxF hx
    let ρ := Env.cons (t := authSendQAtomicTy) x (SdQEnv s t)
    have hF : EfW w ρ := ⟨hxF, hStF, hQF, trivial⟩
    cases opk <;> exact (a1gWrap_short hc hN _ hF hSt
      (fgCoreArm_sendH_short hc hN _ (.fst (.fst (.fst .v1))) (.snd (.fst (.fst .v1)))
        (.snd (.fst .v1)) (.snd .v1) .v0 ρ hF trivial hSt.1.1.1
        trivial hSt.1.1.2 trivial trivial hSt.2 trivial hx)).choose_spec.2.2.1
  · intro opk i x hxF hx
    let ρ := Env.cons (t := authRecvQAtomicTy) x (SdQEnv s t)
    have hF : EfW w ρ := ⟨hxF, hStF, hQF, trivial⟩
    cases opk <;> exact (a1gWrap_short hc hN _ hF hSt
      (fgCoreArm_recv_short hc hN _ i (.snd (.fst (.fst .v1))) (.snd (.fst .v1)) (.snd .v1) .v0 ρ
        hF trivial hSt.1.1.2 trivial trivial hSt.2 trivial hx)).choose_spec.2.2.1

/-- Full 12-arm `a1g2KindHandleH` honest-run `gsupp` postcondition (reused verbatim by `AuthM5GdhSendCert`). -/
theorem a1g2KindHandleH_hon {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : k ≤ 2 * b.q_total + 1)
    {s : a1g2ShadowStTy.denote} (t : AuthQuery S) (hlen : ((authGame S).encQ t).length ≤ n)
    (hSt : SatR w 0 (fgN0 b k) (fgA1gStShpH n0N) s) :
    ∀ v ∈ gsupp SdI SdHonA
      (wireEval (a1g2KindHandleH S b) (SdQEnv s t)),
      (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ n ∧
        SatR w 0 (fgN0 b (k + 1)) (fgA1gStShpH n0N) v.2 := by
  let F := SdF S b
  have hc0 := fgCtx hs (M := 0) (Nat.zero_le _) (by omega : k ≤ 2 * b.q_total + 2)
  have hN := fgN0_ge_2p32 b k; have hStF := sat_a1gStW_to_fits hc0 (sat_of_le fgA1gStH_le_W hSt)
  have hQF := fg_q_fits hs t hlen
  have hStNext : SatR w 0 (fgN0 b (k + 1)) (fgA1gStShpH n0N) s :=
    sat_noM_step fgA1gStH_nNext_noM fgA1gStH_leShift (fgN0_step b k) (a1gSt_to_nNext_H hSt)
  have hPost : ∀ {M : ℕ} {Pr : ArTy.denote → Prop} {pTy : SdT}
      {arm : SdComp [pTy, a1g2ShadowStTy, AqTy]
        (.prod ArTy a1g2ShadowStTy)} {p : pTy.denote},
      (∀ r, Pr r → (BitCodec.encode ((authCodec S).rdec t r)).length ≤ n) →
      (∃ cap, SdHonOk w arm (SdPQE p s t)
        (fun v => Pr v.1 ∧ SatR w M (fgN0 b k) (fgA1gStShpH nNext) v.2) cap) →
      ∀ v ∈ gsupp SdI SdHonA
        (wireEval arm (SdPQE p s t)),
        (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ n ∧
          SatR w 0 (fgN0 b (k + 1)) (fgA1gStShpH n0N) v.2 :=
    fun hLen ⟨_, hC⟩ v hv => let ⟨h1, h2⟩ := hC.2.1 v hv
      ⟨hLen v.1 h1, sat_noM_step fgA1gStH_nNext_noM fgA1gStH_leShift (fgN0_step b k) h2⟩
  have hSendArm : ∀ (opk : Bool) {u bu m0 m1} {x : authSendQAtomicTy.denote},
      ((∃ i, t = .sendOPK u i bu m0 m1 ∧ x = (u.val, (i.val, (bundleV bu, (m0, m1))))) ∨
       (∃ i, t = .sendNoOPK u i bu m0 m1 ∧ x = (u.val, (i.val, (bundleV bu, (m0, m1)))))) →
      ∀ v ∈ gsupp SdI SdHonA
        (wireEval (a1gArm_sendH S F opk) (SdPQE x s t)),
        (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ n ∧
          SatR w 0 (fgN0 b (k + 1)) (fgA1gStShpH n0N) v.2 := by
    intro opk u bu m0 m1 x ht
    have hxF : VfW w authSendQAtomicTy x := by rcases ht with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> exact hQF
    let ρ := Env.cons (t := authSendQAtomicTy) x (SdQEnv s t)
    have hF : EfW w ρ := ⟨hxF, hStF, hQF, trivial⟩
    by_cases hEq : m0.length = m1.length
    · obtain ⟨hM, hq, hRLen⟩ := fgHonSend_unpack (k := k) hs hlen ht hEq
      have hcM := fgCtx hs hM (by omega : k ≤ 2 * b.q_total + 2)
      have hStM := sat_noM_mono (M2 := m0.length) fgA1gStH_noM le_rfl hSt
      exact hPost (M := m0.length) hRLen (a1gWrap_hon hcM hN _ hF hStM trivial
        (fgCoreArm_sendH_hon hcM hN opk _ _ _ _ _ ρ hF trivial hStM.1.1.1
          trivial hStM.1.1.2 trivial hStM.1.2 trivial hStM.2 trivial hq))
    · have hne0 := encode_rdec_le_of_respFitR hs.2.1 t hlen (.inl ()) trivial
      have hneX : ((Expr.v0 (O := pqAtomicOps)).eval ρ).2.2.2.1.length ≠
          ((Expr.v0 (O := pqAtomicOps)).eval ρ).2.2.2.2.length := by
        rcases ht with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> exact hEq
      exact gsupp_a1gWrapCoreArm (Pr := fun r => (BitCodec.encode ((authCodec S).rdec t r)).length ≤ n)
        (fgCoreArm_sendH S F opk (.fst (.fst (.fst .v1))) (.snd (.fst (.fst .v1)))
          (.snd (.fst .v1)) (.snd .v1) .v0) hne0 hStNext fun o ho => by
        rw [fgCoreArm_sendH_neLen_gsupp (.fst (.fst (.fst .v1))) (.snd (.fst (.fst .v1)))
          (.snd (.fst .v1)) (.snd .v1) .v0 ρ ho hneX]; exact ⟨hne0, hStNext⟩
  have hRecvArm : ∀ (opk : Bool) {k0 j msg} {x : authRecvQAtomicTy.denote},
      ((∃ o, t = .recvOPK k0 j o msg ∧ x = (k0.val, (j.val, (o.val, preKeyMsgV msg)))) ∨
       (∃ l, t = .recvNoOPK k0 j l msg ∧ x = (k0.val, (j.val, (l.val, preKeyMsgV msg))))) →
      ∀ v ∈ gsupp SdI SdHonA
        (wireEval (a1gArm_recv S F opk) (SdPQE x s t)),
        (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ n ∧
          SatR w 0 (fgN0 b (k + 1)) (fgA1gStShpH n0N) v.2 := by
    intro opk k0 j msg x ht
    have hxF : VfW w authRecvQAtomicTy x := by rcases ht with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> exact hQF
    obtain ⟨hLong, hShort⟩ := fgHonRecv_unpack (k := k) hs hlen ht
    let ρ := Env.cons (t := authRecvQAtomicTy) x (SdQEnv s t)
    have hF : EfW w ρ := ⟨hxF, hStF, hQF, trivial⟩
    by_cases hKem : 165 ≤ msg.hdr.kemCt.length
    · obtain ⟨hM, hq, hRLen⟩ := hLong hKem
      have hcM := fgCtx hs hM (by omega : k ≤ 2 * b.q_total + 2)
      have hStM := sat_noM_mono (M2 := msg.aeadCt.length) fgA1gStH_noM le_rfl hSt
      exact hPost (M := msg.aeadCt.length) hRLen (a1gWrap_hon hcM hN _ hF hStM trivial
        (fgCoreArm_recv_hon hcM hN opk false (.snd (.fst (.fst .v1))) (.snd (.fst .v1)) (.snd .v1) .v0 ρ
          hF trivial hStM.1.1.2 trivial hStM.1.2 trivial hStM.2 trivial hq))
    · exact hPost (M := 0) (fun r hr => encode_rdec_le_of_respFitR hs.2.1 t hlen r (respRecvShortKemOutH_to_respFitR hr))
        (a1gWrap_hon hc0 hN _ hF hSt trivial
          (fgCoreArm_recv_hon hc0 hN opk true (.snd (.fst (.fst .v1))) (.snd (.fst .v1)) (.snd .v1) .v0 ρ
            hF trivial hSt.1.1.2 trivial hSt.1.2 trivial hSt.2 trivial (hShort hKem)))
  unfold a1g2KindHandleH
  exact a1g2Dispatch_hon hs hk t hlen
    ⟨fun arm => arm, a1gArm_sendH S F true, a1gArm_sendH S F false, a1gArm_recv S F true, a1gArm_recv S F false⟩
    _ s hStF hSt
    (fun _ h => hPost (fun r hr => encode_rdec_le_of_respFitR hs.2.1 t hlen r (respBaseOutH_to_respFitR hr)) h)
    (fun _ i _ _ _ ht => hSendArm true (Or.inl ⟨i, ht, rfl⟩))
    (fun _ i _ _ _ ht => hSendArm false (Or.inr ⟨i, ht, rfl⟩))
    (fun _ _ o _ ht => hRecvArm true (Or.inl ⟨o, ht, rfl⟩))
    (fun _ _ l _ ht => hRecvArm false (Or.inr ⟨l, ht, rfl⟩))

end A1gArmCerts

/-- Shared `gdh58InRangeB` check across the 8 common `a1gArm_*` arms (reused by `gdhSend` and `gdhRecv`). -/
theorem a1g2Dispatch_gdh58 (F : AuthKindFuels) {sTy : SdT} (L : A1gLiftArms sTy)
    (hLift : ∀ {pTy : SdT}
      (c : SdComp [pTy, a1g2ShadowStTy, AqTy] (.prod ArTy a1g2ShadowStTy)),
      compTagsAllB gdh58InRangeB (L.lift c) =
        compTagsAllB gdh58InRangeB c)
    (hST : compTagsAllB gdh58InRangeB L.sendT = true)
    (hSF : compTagsAllB gdh58InRangeB L.sendF = true)
    (hRT : compTagsAllB gdh58InRangeB L.recvT = true)
    (hRF : compTagsAllB gdh58InRangeB L.recvF = true) :
    QueriesIn
      (fun g => gdh58InRangeB g = true) (L.dispatch F) := by
  have hL : ∀ {pTy} (c : SdComp [pTy, a1g2ShadowStTy, AqTy] (.prod ArTy a1g2ShadowStTy)),
      compTagsAllB gdh58InRangeB c = true →
      compTagsAllB gdh58InRangeB (L.lift c) = true :=
    fun c h => by rw [hLift c]; exact h
  exact queriesIn_of_compTagsAllB gdh58InRangeB _
    (compTagsAllB_dispatchAuthQ gdh58InRangeB .v1
      (hL _ (by kernel_rfl)) (hL _ (by kernel_rfl)) (hL _ (by kernel_rfl)) (hL _ (by kernel_rfl))
      hST hSF hRT hRF (hL _ (by kernel_rfl)) (hL _ (by kernel_rfl)) (hL _ (by kernel_rfl)) (hL _ (by kernel_rfl)))

/-! ## §5. Shared Close-Cert Factories (`sig`, `gdhSend`, `gdhRecv`) -/

section SharedCloseFactories

/-- Shared `kind = 1` short-query `compQFit` for any 12-arm `dispatchAuthQ` whose RO arms are
variable-tag-free (`sig`, `gdhSend`, `gdhRecv`). -/
theorem dispatchAuthQ_kind1_short {S : Setup} {sTy out : SdT}
    {a0 a1 : SdComp (.nat :: [sTy, AqTy]) out}
    {a2 : SdComp (.prod .nat .nat :: [sTy, AqTy]) out}
    {a3 : SdComp (.prod .nat (.prod .nat .nat) :: [sTy, AqTy]) out}
    {a4 a5 : SdComp (authSendQAtomicTy :: [sTy, AqTy]) out}
    {a6 a7 : SdComp (authRecvQAtomicTy :: [sTy, AqTy]) out}
    {a8 : SdComp (PB 192 :: [sTy, AqTy]) out}
    {a9 : SdComp (.prod (PB 32) (PB 32) :: [sTy, AqTy]) out}
    {a10 : SdComp (.unit :: [sTy, AqTy]) out}
    {a11 : SdComp (PB 32 :: [sTy, AqTy]) out}
    (s : sTy.denote) (t : AuthQuery S) (hk1 : (authGame S).kind t = 1)
    (h8 : compTagsAllB (fun g => !isVarSigDdhTagB g) a8 = true)
    (h9 : compTagsAllB (fun g => !isVarSigDdhTagB g) a9 = true) :
    compQFit SdShTr SigDdhDomQ
      (dispatchAuthQ .v1 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)
      (SdQEnv s t) :=
  compQFit_dispatchAuthQ _ _ _ _ _ _ _ _ _ _ _ _ s t
    (fun _ ht => by subst ht; cases hk1) (fun _ ht => by subst ht; cases hk1)
    (fun _ _ ht => by subst ht; cases hk1) (fun _ _ _ ht => by subst ht; cases hk1)
    (fun _ _ _ _ _ ht => by subst ht; cases hk1) (fun _ _ _ _ _ ht => by subst ht; cases hk1)
    (fun _ _ _ _ ht => by subst ht; cases hk1) (fun _ _ _ _ ht => by subst ht; cases hk1)
    (fun _ _ => compQFit_of_compTagsAllB _ sigDdhDomQ_of_not_var _ _ h8)
    (fun _ _ _ => compQFit_of_compTagsAllB _ sigDdhDomQ_of_not_var _ _ h9)
    (fun ht => by subst ht; cases hk1) (fun _ ht => by subst ht; cases hk1)

/-- Shared `GuardedQueriesWithin` for any 12-arm `dispatchAuthQ` handle phase. -/
theorem fg_handle_guardedQ {S : Setup} {b : QueryBudget} {w : ℕ} (hw0 : 0 < w)
    {sTy : SdT}
    (a1 a2 : SdComp [.nat, sTy, AqTy] (.prod ArTy sTy))
    (a3 : SdComp [.prod .nat .nat, sTy, AqTy] (.prod ArTy sTy))
    (a4 : SdComp [.prod .nat (.prod .nat .nat), sTy, AqTy] (.prod ArTy sTy))
    (a5 a6 : SdComp [authSendQAtomicTy, sTy, AqTy] (.prod ArTy sTy))
    (a7 a8 : SdComp [authRecvQAtomicTy, sTy, AqTy] (.prod ArTy sTy))
    (a9 : SdComp [PB 192, sTy, AqTy] (.prod ArTy sTy))
    (a10 : SdComp [.prod (PB 32) (PB 32), sTy, AqTy] (.prod ArTy sTy))
    (a11 : SdComp [.unit, sTy, AqTy] (.prod ArTy sTy))
    (a12 : SdComp [PB 32, sTy, AqTy] (.prod ArTy sTy))
    (s : sTy.denote) (t : AuthQuery S)
    (hQ : compQFit (I := kiSdJ w hw0) (SdShReS w hw0) SigDdhDomQ
      (reSampC (pqBaseSampFn w hw0) (canonAuTruncC tightWidths
        (dispatchAuthQ .v1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)))
      (SdQEnv s t))
    (h1 : a1.queries (fun _ => 1) (fun _ => 0) ≤ pqCanonQKind S b (b.q_ro + b.q_roRoot) 0)
    (h2 : a2.queries (fun _ => 1) (fun _ => 0) ≤ pqCanonQKind S b (b.q_ro + b.q_roRoot) 0)
    (h3 : a3.queries (fun _ => 1) (fun _ => 0) ≤ pqCanonQKind S b (b.q_ro + b.q_roRoot) 0)
    (h4 : a4.queries (fun _ => 1) (fun _ => 0) ≤ pqCanonQKind S b (b.q_ro + b.q_roRoot) 0)
    (h5 : a5.queries (fun _ => 1) (fun _ => 0) ≤ pqCanonQKind S b (b.q_ro + b.q_roRoot) 0)
    (h6 : a6.queries (fun _ => 1) (fun _ => 0) ≤ pqCanonQKind S b (b.q_ro + b.q_roRoot) 0)
    (h7 : a7.queries (fun _ => 1) (fun _ => 0) ≤ pqCanonQKind S b (b.q_ro + b.q_roRoot) 0)
    (h8 : a8.queries (fun _ => 1) (fun _ => 0) ≤ pqCanonQKind S b (b.q_ro + b.q_roRoot) 0)
    (h9 : a9.queries (fun _ => 1) (fun _ => 0) ≤ pqCanonQKind S b (b.q_ro + b.q_roRoot) 1)
    (h10 : a10.queries (fun _ => 1) (fun _ => 0) ≤ pqCanonQKind S b (b.q_ro + b.q_roRoot) 1)
    (h11 : a11.queries (fun _ => 1) (fun _ => 0) ≤ pqCanonQKind S b (b.q_ro + b.q_roRoot) 0)
    (h12 : a12.queries (fun _ => 1) (fun _ => 0) ≤ pqCanonQKind S b (b.q_ro + b.q_roRoot) 0) :
    GuardedQueriesWithin (kiSdJ w hw0) (SdShReS w hw0) SigDdhDomQ (fun _ => 1)
      (pqCanonQKind S b (b.q_ro + b.q_roRoot) (authQueryKind t))
      (wireEval (reSampC (pqBaseSampFn w hw0) (canonAuTruncC tightWidths
        (dispatchAuthQ .v1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)))
        (SdQEnv s t)) := by
  have hRes := nqDisp_sigDdh (S := S) hw0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 s t hQ
    h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  have hK : (if (authGame S).kind t = 0 then pqCanonQKind S b (b.q_ro + b.q_roRoot) 0
      else pqCanonQKind S b (b.q_ro + b.q_roRoot) 1) =
      pqCanonQKind S b (b.q_ro + b.q_roRoot) (authQueryKind t) := by
    by_cases h0 : (authGame S).kind t = 0
    · simp only [h0, ↓reduceIte]; rw [(authGame_kind_Zero_or_One S t).1.mp h0]
    · simp only [h0, ↓reduceIte]; rw [((authGame_kind_Zero_or_One S t).2.mp h0).2]
  rwa [hK] at hRes

/-- Shared `GuardedQueriesWithin` for lifted `a1g` 12-arm dispatch (`gdhSend`, `gdhRecv`). -/
theorem a1g_handle_guardedQ_of_lift {S : Setup} {b : QueryBudget} {w : ℕ} (hw0 : 0 < w)
    {sTy : SdT} (L : A1gLiftArms sTy)
    (hLiftQ : ∀ {pTy : SdT}
      (c : SdComp [pTy, a1g2ShadowStTy, AqTy] (.prod ArTy a1g2ShadowStTy)),
      (L.lift c).queries (fun _ => 1) (fun _ => 0) ≤ c.queries (fun _ => 1) (fun _ => 0))
    (s : sTy.denote) (t : AuthQuery S)
    (hQ : compQFit (I := kiSdJ w hw0) (SdShReS w hw0) SigDdhDomQ
      (reSampC (pqBaseSampFn w hw0) (canonAuTruncC tightWidths (L.dispatch (SdF S b))))
      (SdQEnv s t))
    (hST : L.sendT.queries (fun _ => 1) (fun _ => 0) ≤ pqCanonQKind S b (b.q_ro + b.q_roRoot) 0)
    (hSF : L.sendF.queries (fun _ => 1) (fun _ => 0) ≤ pqCanonQKind S b (b.q_ro + b.q_roRoot) 0)
    (hRT : L.recvT.queries (fun _ => 1) (fun _ => 0) ≤ pqCanonQKind S b (b.q_ro + b.q_roRoot) 0)
    (hRF : L.recvF.queries (fun _ => 1) (fun _ => 0) ≤ pqCanonQKind S b (b.q_ro + b.q_roRoot) 0) :
    GuardedQueriesWithin (kiSdJ w hw0) (SdShReS w hw0) SigDdhDomQ (fun _ => 1)
      (pqCanonQKind S b (b.q_ro + b.q_roRoot) (authQueryKind t))
      (wireEval (reSampC (pqBaseSampFn w hw0) (canonAuTruncC tightWidths (L.dispatch (SdF S b))))
        (SdQEnv s t)) := by
  let F := SdF S b
  have hF0 : F.K_on = min b.q_on b.q_total := AuthKindFuels.K_on_eq_M_on S b
  have hF1 : F.K_ro ≤ min (b.q_ro + b.q_roRoot) b.q_total + min b.q_on b.q_total :=
    AuthKindFuels.K_ro_le_sum S b
  have hQ0V : pqCanonQKind S b (b.q_ro + b.q_roRoot) 0 =
      8 * min (b.q_ro + b.q_roRoot) b.q_total + 16 * min b.q_on b.q_total +
      128 * (min (min b.q_on b.q_total) S.N_dh + min (min b.q_on b.q_total) S.N_sess_tot) + 2500 := rfl
  have hQ1V : pqCanonQKind S b (b.q_ro + b.q_roRoot) 1 = 16 * min b.q_on b.q_total + 2500 := rfl
  have hGenSpkPrim : (a1gArm_genSPKH F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 32 := by
    have h := a1g2KindHandleNS_primQueries_le S b
    simp only [a1g2KindHandleNS, dispatchAuthQ, Comp.queries, compRename_queries, max_le_iff] at h
    exact h.2.2.1
  have hLA : ∀ {qTy : SdT}
      (c : SdComp [qTy, a1g2ShadowStTy, AqTy] (.prod ArTy a1g2ShadowStTy)) {kp ks kd B : ℕ},
      c.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ kp →
      c.queries authChalIfaceSigQueryWeight samplerZeroQueryWeight ≤ ks →
      c.queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ kd →
      kp + ks + kd ≤ B → (L.lift c).queries (fun _ => 1) (fun _ => 0) ≤ B :=
    fun {_} c {_ _ _ _} hp hs hd hle => (hLiftQ c).trans ((queries_unit_le_sum c).trans (by omega))
  exact fg_handle_guardedQ hw0 _ _ _ _ L.sendT L.sendF L.recvT L.recvF _ _ _ _ s t hQ
    (hLA _ (a1gArm_initPrin_prim_le S F) (a1gArm_initPrin_sig_le F) (a1gArm_initPrin_ddh_le F) (by rw [hQ0V, hF0]; omega))
    (hLA _ (a1gArm_corrupt_prim_le S F) (a1gArm_corrupt_sig_le F) (a1gArm_corrupt_ddh_le F) (by rw [hQ0V, hF0]; omega))
    (hLA _ hGenSpkPrim (a1gArm_genSPKH_sig_le F) (a1gArm_genSPKH_ddh_le F) (by rw [hQ0V]; omega))
    (hLA _ (a1gArm_genOPK_prim_le S F) (a1gArm_genOPK_sig_le F) (a1gArm_genOPK_ddh_le F) (by rw [hQ0V, hF0]; omega))
    hST hSF hRT hRF
    (hLA _ (a1gArm_roQuery_prim_le F) (a1gArm_roQuery_sig_eq F).le (a1gArm_roQuery_ddh_le F) (by rw [hQ1V, hF0]; omega))
    (hLA _ (a1gArm_roRootQueryH_prim_le F) (a1gArm_roRootQueryH_sig_eq F).le (a1gArm_roRootQueryH_ddh_le F) (by rw [hQ1V, hF0]; omega))
    (hLA _ (a1gArm_revealDh_prim_le S F) (a1gArm_revealDh_sig_le F) (a1gArm_revealDh_ddh_le F) (by rw [hQ0V, hF0]; omega))
    (hLA _ (a1gArm_registerKey_prim_le S F) (a1gArm_registerKey_sig_le F) (a1gArm_registerKey_ddh_le F) (by rw [hQ0V, hF0]; omega))

/-- Shared `hStepTB` bound across `sig`, `gdhSend`, `gdhRecv`. -/
theorem sigDdh_stepTB_of {S : Setup} {b : QueryBudget} {w n c0 c1 : ℕ}
    (hs : UnboundedAuthSide S b w n) (hsum : c0 + c1 < b.q_total)
    {σ : SdT} (handle : SdComp [σ, AqTy]
      (.prod ArTy σ))
    (sp : ArmSplitNums) {onCap : ℕ} (s : σ.denote) (t : AuthQuery S)
    (h58 : QueriesIn (fun g => gdh58InRangeB g = true) handle)
    (hEx : exactX (SdReS w (pos64 hs.1.1)) (pqAuthEMF w)
        (pqECNatAuthSigDdhCapG w (pos64 hs.1.1) authAnsCap)
        (reSampC (pqBaseSampFn w (pos64 hs.1.1)) (canonAuTruncC tightWidths handle))
        (SdQEnv s t) ≤
      if (authGame S).kind t = 0 then onCap else fgOffCap (SdF S b))
    (hOnSplit : authQueryKind t = 0 → costAtS handle (SdQEnv s t) ≤ sp.cOn)
    (hOffSplit : authQueryKind t = 1 → costAtS handle (SdQEnv s t) ≤ sp.cOff)
    (hOnWP : ∀ {hCost cAt x}, cAt ≤ hCost → cAt ≤ 58 * sp.cOn → x ≤ onCap →
      35 * cAt + x ≤ fgTBOn b n hCost sp)
    (hOffWP : 1 ≤ b.q_total → ∀ {hCost cAt x}, cAt ≤ 58 * sp.cOff → x ≤ fgOffCap (SdF S b) →
      avlHeightCap (SdF S b).K_cap ≤ 390 →
      35 * cAt + x ≤ fgTBOff b n hCost sp) :
    let hw0 := pos64 hs.1.1
    let cm := reSampC (pqBaseSampFn w hw0) (canonAuTruncC tightWidths handle)
    35 * costAtS cm (SdQEnv s t) +
      exactX (SdReS w hw0) (pqAuthEMF w) (SdEC w hw0)
        cm (SdQEnv s t) ≤
      if (authGame S).kind t = 0 then fgTBOn b n cm.cost sp else fgTBOff b n cm.cost sp := by
  let hw0 := pos64 hs.1.1
  let cm := reSampC (pqBaseSampFn w hw0) (canonAuTruncC tightWidths handle)
  have hCAt : costAtS cm (SdQEnv s t) ≤
      58 * costAtS handle (SdQEnv s t) :=
    (costAtS_reSampC (pqBaseSampFn w hw0) (canonAuTruncC tightWidths handle) _).le.trans
      (canonAuTruncC_costAtS_le58 _ h58 _)
  have hCLe := costAtS_le_cost cm (SdQEnv s t)
  split_ifs with hk0
  · simp only [hk0, ↓reduceIte] at hEx
    exact hOnWP hCLe (hCAt.trans (Nat.mul_le_mul_left 58 (hOnSplit ((authGame_kind_Zero_or_One S t).1.mp hk0)))) hEx
  · simp only [hk0, ↓reduceIte] at hEx
    exact hOffWP (by omega) (hCAt.trans (Nat.mul_le_mul_left 58 (hOffSplit ((authGame_kind_Zero_or_One S t).2.mp hk0).2)))
      hEx (avlHeightCap_K_cap_le_390 hs (by omega))

/-- Shared `TransducerWireSpec` matching `SigGdhCoreInst.wire` (`sigWire` / `gdhWire`). -/
abbrev sigDdhWire (S : Setup) {rIn out : Ty pqAtomicSig}
    (cIn : WireCodec rIn.denote) (cOut : WireCodec out.denote) :
    TransducerWireSpec (authSpec S) (ChSpec)
      (SdSpec) rIn.denote Unit Bool out.denote :=
  { cIn := cIn, cAIn := _root_.MainSecurity.RAMBound.nativeWire (),
    cAOut := _root_.MainSecurity.RAMBound.nativeWire false,
    cOut := cOut, game := authGame S, bridge := (sigWire (authGame S)).bridge }

/-- Shared `OracleRAMTransducer` matching `SigGdhCoreInst.red`. -/
noncomputable abbrev sigDdhRed {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) {rIn out : SdT}
    (PH : CostedReduction pqAtomicOps SdI (authSpec S) (authCodec S)
      rIn .unit .bool out) (rc : RedCode) (sp : ArmSplitNums) :
    OracleRAMTransducer :=
  withKindFuels
    (compileRedB 35 w (pqAuthEMF w)
      (pqECNatAuthSigDdhCapG w (pos64 hs.1.1) authAnsCap)
      (reSampR (pqBaseSampFn w (pos64 hs.1.1)) (canonAuTruncR tightWidths (clampIn1 PH))) rc)
    (sigGdhKs b n sp)

/-- Canonical `natRC` expression shared by `SigGdhCoreInst`, `mkSigGdhClosed`, and `mkGdhClosed`. -/
noncomputable abbrev sigDdhNatRC {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) {rIn out : SdT}
    (PH : CostedReduction pqAtomicOps SdI (authSpec S) (authCodec S)
      rIn .unit .bool out)
    (xFin : ℕ) (LX : Lay rIn) (hLX : LayW w LX)
    (SR_out : NSerI w sEnc regLen out []) : RedCode :=
  natRC (pos64 hs.1.1) (pqAuthEMF w) (pqECNatAuthSigDdhCapG w (pos64 hs.1.1) authAnsCap)
    (reSampR (pqBaseSampFn w (pos64 hs.1.1)) (canonAuTruncR tightWidths (clampIn1 PH)))
    (wordsFor w (authNIO n) + 2) (wordsFor w (authNIO n) + 2 + 3 + 2000000)
    1000000000 (4000000000 * (b.q_total + 1) + 150 * (n + 1)) xFin
    (70 * (authNIO n + 1) + 30000) 10000 (70 * (n + 1) + 30000) (26 * (n + 1) + 3400000000)
    (70 * (authNIO n + 1) + 30000) (100 * (authNIO n + 1) + 40000000)
    LX hLX (unitSer w []) authQLay (layW_authQ hs.1.1) (authRSer w [])
    boolLay (layW_bool w) SR_out 3

/-- Canonical 3-phase `compReq ≤ 2000000` predicate for `sig`, `gdhSend`, `gdhRecv`. -/
abbrev sigDdhCompReqOk {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) {rIn out : SdT}
    (PH : CostedReduction pqAtomicOps SdI (authSpec S) (authCodec S)
      rIn .unit .bool out) : Prop :=
  let R := reSampR (pqBaseSampFn w (pos64 hs.1.1)) (canonAuTruncR tightWidths (clampIn1 PH))
  let ec := pqECNatAuthSigDdhCapG w (pos64 hs.1.1) authAnsCap
  compReq (pqAuthEMF w) ec R.init ≤ 2000000 ∧
  compReq (pqAuthEMF w) ec R.handle ≤ 2000000 ∧
  compReq (pqAuthEMF w) ec R.finish ≤ 2000000

/-- Prop-level closed package (`chain_halts`, `honestResp`, `queryCaps_fin3`, `KernelSim1`/`CanonDom1`)
proved in one pass over `compOkAt_canonAuTruncC_reSamp_dom` (reused by `sig`, `gdhSend`, `gdhRecv`). -/
structure SigGdhClosedPkg (S : Setup) (b : QueryBudget) (w n : ℕ)
    (hs : UnboundedAuthSide S b w n) {rIn out : SdT}
    (PH : CostedReduction pqAtomicOps SdI (authSpec S) (authCodec S)
      rIn .unit .bool out)
    (cIn : WireCodec rIn.denote) (cOut : WireCodec out.denote) (InHon : rIn.denote → Prop)
    (rc : RedCode) (sp : ArmSplitNums)
    (preds : Fin 3 → (ChSpec).Domain → Bool) (caps : Fin 3 → ℕ) : Prop where
  hHalts :
    let q_off := b.q_ro + b.q_roRoot
    let nIO := authNIO n
    UnboundedAssembly.RAMHandleChainHaltsByKind (sigDdhWire S cIn cOut) (sigDdhRed hs PH rc sp)
      w RAMMacros.none 2 b.q_total (authKindCounts b)
      (pqCanonQFix S b q_off) (pqCanonQKind S b q_off) (pqCanonQFix S b q_off)
      n nIO (PqCanonKeyIndExec.canonSpace S b q_off nIO) pqChalAnsBudget
  hHon : UnboundedAssembly.RAMHandleChainHonestResp (sigDdhWire S cIn cOut) (sigDdhRed hs PH rc sp)
    w RAMMacros.none 2 b.q_total (authKindCounts b) n InHon UnboundedAssembly.SigDdhAnsHonest
  hQC : ∀ x, InHon x → (cIn.encode x).length ≤ authNIO n → ∀ oa,
    AdvGameBounded (authGame S) b.q_total (authKindCounts b) n oa → AuthAdvOK S b oa →
    ∀ j : Fin 3,
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := ChSpec)
            pqChalAnsBudget)
          ((sigDdhRed hs PH rc sp).evalKernel w RAMMacros.none (sigDdhWire S cIn cOut)
            (fun _ => oa) x b.q_total))
        (fun q => liftChalPred (W := specAnsAt
            (ChSpec) pqChalAnsBudget) (preds j) q = true)
        (caps j)
  hKD : ∀ (A : BoundedAdv (AuthAdversary S) b),
    AllGameQueries
      (fun t => ((authGame S).encQ t).length ≤ n) A.1.run →
    ∀ x, InHon x →
      KernelSim1 (pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w (pos64 hs.1.1))
          (nativeAnsAG SdBr (auAuthSigDdhCapG authAnsCap))
          (canonAuTruncR tightWidths (clampIn1 PH)) (sigDdhWire S cIn cOut)
          (sigDdhRed hs PH rc sp) w b.q_total A.1.run x ∧
        CanonDom1 (pqBaseSampFn w (pos64 hs.1.1))
          (nativeAnsAG SdBr (auAuthSigDdhCapG authAnsCap))
          (SdDom17)
          (canonAuTruncR tightWidths (clampIn1 PH)) A.1.run x

section IrredBuilt
attribute [local irreducible]
  wireEval
  gsupp
  exactX
  compFitsW
  compQFit
  pqAuthEMF
  pqECNatAuthSigDdhCapG
  compReq
  CanonComp.mapQueryComp reSampC clampPhase1

/-- Shared close-cert obligations factored across `mkSigGdhClosed` (`sig`) and `mkGdhClosed` (`gdhSend`/`gdhRecv`). -/
structure SigGdhCloseCore {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) {rIn out : SdT}
    (PH : CostedReduction pqAtomicOps SdI (authSpec S) (authCodec S)
      rIn .unit .bool out)
    (InHon : rIn.denote → Prop) (sp : ArmSplitNums) (onCap M_H : ℕ)
    (stShpW stShpH : RShp PH.σ) : Prop where
  hSameNats : sameNats PH.σ stShpH stShpW = true
  hOps : redOpsB pqAuthMFOpB PH = true
  hInRange : RedQueriesIn (AuthSigDdhTagInRange tightWidths) PH
  hReq : sigDdhCompReqOk hs PH
  hFix : PH.init.cost + PH.finish.cost ≤ sp.cFix
  hSplit : sp.cFix + authKindCounts b 0 * sp.cOn + authKindCounts b 1 * sp.cOff ≤
    stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)
  hStFits : ∀ k s, k ≤ 2 * b.q_total + 1 → SatR w 0 (fgN0 b k) stShpW s → VfW w PH.σ s
  hStepDom : ∀ k s (t : AuthQuery S), k ≤ 2 * b.q_total + 1 → ((authGame S).encQ t).length ≤ n →
    SatR w 0 (fgN0 b k) stShpW s →
    SdDomOk w PH.handle (SdQEnv s t)
      (fun v => NoDhSecretsAuth v.1 ∧ SatR w 0 (fgN0 b (k + 1)) stShpW v.2 ∧
        (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤
          if (authGame S).kind t = 0 then fgRespOnMax else 3000)
      (if (authGame S).kind t = 0 then onCap else fgOffCap (SdF S b))
  hHandle58 : QueriesIn (fun g => gdh58InRangeB g = true) PH.handle
  hOnSplit : ∀ s (t : AuthQuery S), authQueryKind t = 0 → costAtS PH.handle (SdQEnv s t) ≤ sp.cOn
  hOffSplit : ∀ s (t : AuthQuery S), authQueryKind t = 1 → costAtS PH.handle (SdQEnv s t) ≤ sp.cOff
  hInitQ0 : PH.init.queries (fun _ => 1) (fun _ => 0) = 0
  hInitNoVar : compTagsAllB (fun g => !isVarSigDdhTagB g) (clampPhase1 PH.init) = true
  hFinNoVar : compTagsAllB (fun g => !isVarSigDdhTagB g) PH.finish = true
  hStepShort : ∀ k s (t : AuthQuery S), k ≤ 2 * b.q_total + 1 → ((authGame S).encQ t).length ≤ n →
    SatR w 0 (fgN0 b k) stShpW s →
    compQFit SdShTr SigDdhDomQ PH.handle (SdQEnv s t)
  hStepKind1 : ∀ s (t : AuthQuery S), (authGame S).kind t = 1 →
    compQFit SdShTr SigDdhDomQ PH.handle (SdQEnv s t)
  hGuardedQ : ∀ s (t : AuthQuery S),
    compQFit (I := kiSdJ w (pos64 hs.1.1)) (SdShReS w (pos64 hs.1.1)) SigDdhDomQ
      (reSampC (pqBaseSampFn w (pos64 hs.1.1)) (canonAuTruncC tightWidths PH.handle))
      (SdQEnv s t) →
    GuardedQueriesWithin (kiSdJ w (pos64 hs.1.1)) (SdShReS w (pos64 hs.1.1))
      SigDdhDomQ (fun _ => 1) (pqCanonQKind S b (b.q_ro + b.q_roRoot) (authQueryKind t))
      (wireEval (reSampC (pqBaseSampFn w (pos64 hs.1.1)) (canonAuTruncC tightWidths PH.handle))
        (SdQEnv s t))
  hInitHon : ∀ x, InHon x →
    ∀ v ∈ gsupp SdI SdHonA (wireEval (clampPhase1 PH.init) (.cons x .nil)),
      SatR w M_H (fgN0 b 0) stShpH v.2
  hStepHon : ∀ k s (t : AuthQuery S), k ≤ 2 * b.q_total + 1 → ((authGame S).encQ t).length ≤ n →
    SatR w M_H (fgN0 b k) stShpH s →
    ∀ v ∈ gsupp SdI SdHonA (wireEval PH.handle (SdQEnv s t)),
      (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ n ∧ SatR w M_H (fgN0 b (k + 1)) stShpH v.2

/-- Polymorphic closer for `SigGdhClosedPkg` across `sig`, `gdhSend`, `gdhRecv`. -/
theorem mkSigGdhClosed {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) {rIn out : SdT}
    (PH : CostedReduction pqAtomicOps SdI (authSpec S) (authCodec S)
      rIn .unit .bool out)
    (cIn : WireCodec rIn.denote) (cOut : WireCodec out.denote) (InHon : rIn.denote → Prop)
    (rc : RedCode) (sp : ArmSplitNums) (xInit xFin xFinCap onCap M_H : ℕ)
    (LX : Lay rIn) (hLX : LayW w LX) (hnX : NoListLay LX = true)
    (SR_out : NSerI w sEnc regLen out [])
    (hSR_out_t : NSerIT SR_out) (POut : out.denote → Prop) (stShpW stShpH : RShp PH.σ)
    (core : SigGdhCloseCore hs PH InHon sp onCap M_H stShpW stShpH)
    (hRC : rc = sigDdhNatRC hs PH xFin LX hLX SR_out)
    (hCt : PqCanonClampIn.clampTypeCost rIn ≤ 10000)
    (hXInit : xInit ≤ 1000000000) (hXFinCap : xFinCap ≤ xFin)
    (hXFin : xFin ≤ 1000000000 + 500000000 * (authKindCounts b 0 * (authKindCounts b 0 + 1)) +
      50000000 * authKindCounts b 1)
    (hFinSer : ∀ o, POut o → 5 + SR_out.time o + 5 ≤ 100 * (authNIO n + 1) + 40000000)
    (hFinDec : ∀ o, POut o → cOut.decode (SR_out.bits o) = some (o, []) ∧ cOut.decodeOut (SR_out.bits o) = o)
    (hInHonLen : ∀ x, InHon x → (cIn.encode x).length ≤ authNIO n)
    (hInLay : ∀ x, (cIn.encode x).length ≤ authNIO n →
      cIn.encode x = layEnc sEnc LX x ∧ LayOK sEnc LX x ∧ VfW w rIn x ∧
        ndesSlopeTD LX w (cIn.encode x).length ≤ 70 * (authNIO n + 1) + 30000)
    (hInitDom : ∀ x, (cIn.encode x).length ≤ authNIO n →
      SdDomOk w (clampPhase1 PH.init) (.cons x .nil) (fun v => SatR w 0 (fgN0 b 0) stShpW v.2) xInit)
    (hFinDom : ∀ k s bv, k ≤ 2 * b.q_total + 1 → SatR w 0 (fgN0 b k) stShpW s →
      SdDomOk w PH.finish (.cons s (.cons bv .nil)) POut xFinCap)
    (hOnWP : ∀ {hCost cAt x}, cAt ≤ hCost → cAt ≤ 58 * sp.cOn → x ≤ onCap → 35 * cAt + x ≤ fgTBOn b n hCost sp)
    (hOffWP : 1 ≤ b.q_total → ∀ {hCost cAt x}, cAt ≤ 58 * sp.cOff → x ≤ fgOffCap (SdF S b) →
      avlHeightCap (SdF S b).K_cap ≤ 390 → 35 * cAt + x ≤ fgTBOff b n hCost sp)
    (hFinQ : ∀ s bv, GuardedQueriesWithin (kiSdJ w (pos64 hs.1.1)) (SdShReS w (pos64 hs.1.1))
      SigDdhDomQ (fun _ => 1) (pqCanonQFix S b (b.q_ro + b.q_roRoot))
      (wireEval (reSampC (pqBaseSampFn w (pos64 hs.1.1)) (canonAuTruncC tightWidths PH.finish)) (.cons s (.cons bv .nil))))
    (preds : Fin 3 → (ChSpec).Domain → Bool)
    (p0 p1 p2 : (SdSpec).Domain → Bool) (caps : Fin 3 → ℕ)
    (hpCan : ∀ j z, assocSigDdhPred (preds j) (.inl (.inr (.isCanonical z))) =
      assocSigDdhPred (preds j) (.inl (.inr (.isCanonical []))))
    (hpDdh : ∀ j X Y Z, assocSigDdhPred (preds j) (.inr (.inr (X, Y, Z))) =
      assocSigDdhPred (preds j) (.inr (.inr ([], [], Z))))
    (hM0 : ∀ q, assocSigDdhPred (preds 0) q = true → p0 q = true)
    (hM1 : ∀ q, assocSigDdhPred (preds 1) q = true → p1 q = true)
    (hM2 : ∀ q, assocSigDdhPred (preds 2) q = true → p2 q = true)
    (hB0 : ∀ (A : BoundedAdv (AuthAdversary S) b) (x' : rIn.denote),
      @IsQueryBoundP _ _ _ (PH.eval (fun _ => A.1.run) x') (fun q => p0 q = true) (fun _ => instDecidableEqBool _ true) (caps 0))
    (hB1 : ∀ (A : BoundedAdv (AuthAdversary S) b) (x' : rIn.denote),
      @IsQueryBoundP _ _ _ (PH.eval (fun _ => A.1.run) x') (fun q => p1 q = true) (fun _ => instDecidableEqBool _ true) (caps 1))
    (hB2 : ∀ (A : BoundedAdv (AuthAdversary S) b) (x' : rIn.denote),
      @IsQueryBoundP _ _ _ (PH.eval (fun _ => A.1.run) x') (fun q => p2 q = true) (fun _ => instDecidableEqBool _ true) (caps 2)) :
    SigGdhClosedPkg S b w n hs PH cIn cOut InHon rc sp preds caps := by
  subst hRC; let hw0 := pos64 hs.1.1
  let R := reSampR (pqBaseSampFn w hw0) (canonAuTruncR tightWidths (clampIn1 PH))
  have hOpsR : RedOps (fun o => pqAuthMFOpB o = true) R :=
    redOps_of_redOpsB pqAuthMFOpB R (by
      dsimp only [R]; rw [redOpsB_reSampR, redOpsB_canonAuTruncR_pqAuthMFOpB, redOpsB_pqAuthMFOpB_clampIn1]; exact core.hOps)
  have hInC := redQueriesIn_clampIn1 _ _ core.hInRange
  have hID : ∀ x (hx : (cIn.encode x).length ≤ authNIO n), _ := fun x hx =>
    compOkAt_canonAuTruncC_reSamp_dom hs.1.1 hs.1.2 (clampPhase1 PH.init) hInC.init hOpsR.1
      (envFitsW_singleton (hInLay x hx).2.2.1) (hInitDom x hx)
  have hSD : ∀ k (hk : k ≤ 2 * b.q_total + 1) s t (hlen : ((authGame S).encQ t).length ≤ n)
      (hR : SatR w 0 (fgN0 b k) stShpW s), _ := fun k hk s t hlen hR =>
    compOkAt_canonAuTruncC_reSamp_dom hs.1.1 hs.1.2 PH.handle hInC.handle hOpsR.2.1
      (envFitsW_cons (core.hStFits k s hk hR) (envFitsW_singleton (fg_q_fits hs t hlen))) (core.hStepDom k s t hk hlen hR)
  have hFD : ∀ k (hk : k ≤ 2 * b.q_total + 1) s bv (hR : SatR w 0 (fgN0 b k) stShpW s), _ := fun k hk s bv hR =>
    compOkAt_canonAuTruncC_reSamp_dom hs.1.1 hs.1.2 PH.finish hInC.finish hOpsR.2.2
      (envFitsW_cons (core.hStFits k s hk hR) (envFitsW_singleton (a := .bool) (x := bv) trivial)) (hFinDom k s bv hk hR)
  let C : SigGdhCoreInst S b w n hs rIn out :=
    { cIn := cIn, cOut := cOut, InHon := InHon, R := R, rc := sigDdhNatRC hs PH xFin LX hLX SR_out
      sp := sp, xFin := xFin, tSOn := fgTSOn, respOnMax := fgRespOnMax
      tBOn := fgTBOn b n R.handle.cost sp, tBOff := fgTBOff b n R.handle.cost sp
      LX := LX, hLX := hLX, hnX := hnX, SR_out := SR_out, hSR_out_t := hSR_out_t, POut := POut
      Reach := fun c0 c1 s => SatR w 0 (fgN0 b (c0 + c1)) stShpW s
      HonSt := fun s => ∃ k : ℕ, SatR w M_H (fgN0 b k) stShpH s
      hRC := rfl, hGen := sigDdh_redGenOK1HT hs.1.1 hs.1.2 (clampIn1 PH) ((redOpsB_pqAuthMFOpB_clampIn1 PH).trans core.hOps)
      hReq := core.hReq
      hHpFin := fun _ _ hc0 hc1 => sigDdh_hHpFin_of_fix hs PH sp core.hInRange hCt core.hFix core.hSplit hXFin hc0 hc1
      htSOn_max := fg_tSOn_le_max _, hSerOn := fun t r _ hno hl => fg_serOn_ok w t r hno hl
      hTBOn_delta := fg_tBOn_le_delta0 b n R.handle.cost sp, hTBOff_delta := fg_tBOff_le_delta1 b n R.handle.cost sp
      hFuelOn := fun t hk0 => fg_stepFuel_ge_on S b n R.handle.cost sp t hk0
      hFuelOff := fun t hk1 => fg_stepFuel_ge_off S b n R.handle.cost sp t hk1
      hFinSer := hFinSer, hFinDec := hFinDec
      hInitIn := fun x hx => let ⟨h1, h2, h3, h4⟩ := hInLay x hx; let hOk := hID x hx
        ⟨inOK_pqCanonHB_of_len_le hw0 hs.2.2.2.2 hx, h1, h2, h3, h4, hOk.2.2.2.trans hXInit, hOk.1⟩
      hStep := fun c0 c1 s t _ _ hsum _ _ hlen hR =>
        let hS := hSD _ (by omega) s t hlen hR
        ⟨hS.1, fun v hv => by
          obtain ⟨hno, hSt', hl⟩ := hS.2.1 v hv
          have hAdd : c0 + (if (authGame S).kind t = 0 then 1 else 0) +
              (c1 + (if (authGame S).kind t = 0 then 0 else 1)) = c0 + c1 + 1 := by split_ifs <;> omega
          exact ⟨hno, by rw [hAdd]; exact hSt', hl⟩,
         sigDdh_stepTB_of hs hsum PH.handle sp s t core.hHandle58 hS.2.2.2
          (core.hOnSplit s t) (core.hOffSplit s t) hOnWP hOffWP⟩
      hFin := fun _ _ s bv _ _ hsum hR =>
        let hF := hFD _ (by omega) s bv hR; ⟨hF.1, hF.2.1, hF.2.2.2.trans hXFinCap⟩
      hInHonLen := hInHonLen
      hInitQ0 := (reSampC_queries_unit (pqBaseSampFn w hw0) _).trans
        ((canonAuTruncC_queries_unit tightWidths _).trans ((clampPhase1_queries_unit PH.init).trans core.hInitQ0))
      hFinQ := fun _ _ s bv _ _ _ _ => hFinQ s bv
      hStepQ0 := fun _ _ s t _ _ hsum hk0 hlen hR => by
        have hG := core.hGuardedQ s t (compQFit_canonAuTruncC_reSamp_short hw0 PH.handle core.hInRange.handle
          (core.hStepShort _ s t (by omega) hlen hR))
        rwa [(authGame_kind_Zero_or_One S t).1.mp hk0] at hG
      hStepQ1 := fun s t hk1 => by
        have hG := core.hGuardedQ s t (compQFit_canonAuTruncC_reSamp_short hw0 PH.handle core.hInRange.handle
          (core.hStepKind1 s t hk1))
        rwa [((authGame_kind_Zero_or_One S t).2.mp (by omega)).2] at hG
      hInitReach := fun x hx v hv => (hID x hx).2.1 v hv
      hInitHon := fun x hx v hv => ⟨0, gsupp_canonAuTruncC_reSamp_honest hw0 (clampPhase1 PH.init) hInC.init
        (core.hInitHon x hx) v hv⟩
      hStepHon := fun c0 c1 _ t _ _ hsum _ _ hlen hR ⟨_, hSt0⟩ v hv => by
        have hSt := sat_inter_N0_M PH.σ stShpH stShpW core.hSameNats hSt0 hR
        obtain ⟨hl, hSt'⟩ := gsupp_canonAuTruncC_reSamp_honest hw0 PH.handle hInC.handle
          (core.hStepHon _ _ t (by omega) hlen hSt) v hv
        exact ⟨hl, ⟨c0 + c1 + 1, hSt'⟩⟩ }
  have hCH := C.chain_halts_and_honestResp
  refine ⟨hCH.1, hCH.2, C.queryCaps_fin3 PH rfl core.hInRange preds caps hpCan hpDdh core.hInitNoVar core.hFinNoVar
    (fun _ _ s t hsum hlen hR => compQFit_canonAuTruncC_reSamp_short hw0 PH.handle hInC.handle
      (core.hStepShort _ s t (by omega) hlen hR))
    (fun A x' j => by
      rcases j with ⟨_ | _ | _ | k, hk⟩
      · exact @isQueryBoundP_mono_pred _ _ _ _ (fun q => assocSigDdhPred (preds 0) q = true)
          (fun q => p0 q = true) (fun _ => instDecidableEqBool _ true) (fun _ => instDecidableEqBool _ true) _ hM0 (hB0 A x')
      · exact @isQueryBoundP_mono_pred _ _ _ _ (fun q => assocSigDdhPred (preds 1) q = true)
          (fun q => p1 q = true) (fun _ => instDecidableEqBool _ true) (fun _ => instDecidableEqBool _ true) _ hM1 (hB1 A x')
      · exact @isQueryBoundP_mono_pred _ _ _ _ (fun q => assocSigDdhPred (preds 2) q = true)
          (fun q => p2 q = true) (fun _ => instDecidableEqBool _ true) (fun _ => instDecidableEqBool _ true) _ hM2 (hB2 A x')
      · omega),
    fun A hFit x hx => by
      obtain ⟨hQ, hQ0, hQ1⟩ := PqCanonAuthChalLeaf.authAdv_kind_bounds A
      exact C.toKernelSimAndCanonDom PH rfl hQ hQ0 hQ1 hFit
        (fun x' hx' => (hID x' (hInHonLen x' hx')).2.2.1)
        (fun _ _ s t hsum hlen hR => (hSD _ (by omega) s t hlen hR).2.2.1)
        (fun _ _ s bv hsum hR => (hFD _ (by omega) s bv hR).2.2.1) x hx⟩

/-- GDH-specialized `mkSigGdhClosed` (`gdhSend` and `gdhRecv`). -/
theorem mkGdhClosed {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n)
    (PH : CostedReduction pqAtomicOps SdI (authSpec S) (authCodec S)
      (.prod (PB 32) (PB 32)) .unit .bool (PB 32))
    (rc : RedCode) (sp : ArmSplitNums) (M_H : ℕ) (stShpW stShpH : RShp PH.σ)
    (core : SigGdhCloseCore hs PH GdhInHonest sp (fgOnCap (SdF S b)) M_H stShpW stShpH)
    (hRC : rc = sigDdhNatRC hs PH
      (1000000000 + 500000000 * (authKindCounts b 0 * (authKindCounts b 0 + 1)) + 50000000 * authKindCounts b 1)
      (pbPairLay 32 32) (layW_pbPair (by have := hs.1.1; omega) 32 32) (pbSer w 32 []))
    (hInitDom : ∀ uv : Bytes × Bytes, uv.1.length ≤ 2 ^ 20 → uv.2.length ≤ 2 ^ 20 →
      SdDomOk w (clampPhase1 PH.init) (.cons uv .nil) (fun v => SatR w 0 (fgN0 b 0) stShpW v.2) 100000000)
    (hFinDom : ∀ k s bv, k ≤ 2 * b.q_total + 1 → SatR w 0 (fgN0 b k) stShpW s →
      SdDomOk w PH.finish (.cons s (.cons bv .nil)) (fun o => o.length ≤ 32)
        (1000000000 + 500000000 * (authKindCounts b 0 * (authKindCounts b 0 + 1)) + 50000000 * authKindCounts b 1))
    (hCOn : sp.cOn = 1800 * (SdF S b).K_ro + 40000 * (SdF S b).K_on +
      30000 * min (SdF S b).K_on S.N_dh + 200026)
    (hCOff : sp.cOff = 4500 * bits (SdF S b).K_cap + 1375 * (SdF S b).K_on + 6026)
    (hFinTot : PH.finish.cost ≤ stepCostBudgetRAM S b)
    (hFinSp : PH.finish.cost ≤ stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot))
    (hDdhB : ∀ (A : BoundedAdv (AuthAdversary S) b) (uv' : Bytes × Bytes),
      @IsQueryBoundP _ _ _ (PH.eval (fun _ => A.1.run) uv') (fun q => isDdhChalQuery q = true)
        (fun _ => instDecidableEqBool _ true) (authGdhQueryBudget S b))
    (hSigB : ∀ (A : BoundedAdv (AuthAdversary S) b) (uv' : Bytes × Bytes),
      @IsQueryBoundP _ _ _ (PH.eval (fun _ => A.1.run) uv') (fun q => isSigChalQuery q = true)
        (fun _ => instDecidableEqBool _ true) (2 * min S.N_spk_tot S.N_recv))
    (hPrimB : ∀ (A : BoundedAdv (AuthAdversary S) b) (uv' : Bytes × Bytes),
      @IsQueryBoundP _ _ _ (PH.eval (fun _ => A.1.run) uv') (fun q => isPrimQuery q = true)
        (fun _ => instDecidableEqBool _ true) (gdhPrimQueryBudget S b)) :
    SigGdhClosedPkg S b w n hs PH (gdhWire (authGame S)).cIn (gdhWire (authGame S)).cOut
      GdhInHonest rc sp gdhChalPreds
      ![authGdhQueryBudget S b, 2 * min S.N_spk_tot S.N_recv,
        gdhPrimQueryBudget S b] :=
  mkSigGdhClosed hs PH (gdhWire (authGame S)).cIn (gdhWire (authGame S)).cOut GdhInHonest rc sp
    100000000 (1000000000 + 500000000 * (authKindCounts b 0 * (authKindCounts b 0 + 1)) + 50000000 * authKindCounts b 1)
    _ (fgOnCap (SdF S b)) M_H (pbPairLay 32 32) (layW_pbPair (by have := hs.1.1; omega) 32 32) rfl
    (pbSer w 32 []) (pbSer_t w 32 []) (fun o => o.length ≤ 32) stShpW stShpH core hRC (by decide) (by decide) le_rfl le_rfl
    (fun o ho => by have h0 := pbSer_time_le w 32 o; have he := encode_bytes_len o; change 5 + (pbSer w 32 []).time o + 5 ≤ _; omega)
    (fun o _ => by
      have hd : (gdhWire (authGame S)).cOut.decode ((pbSer w 32 []).bits o) = some (o, []) := by
        rw [pbSer_bits]; change BitCodec.decode _ = _; simpa using dec_enc lawful_bytes o []
      exact ⟨hd, by unfold WireCodec.decodeOut; rw [hd]⟩)
    (fun _ huv => gdhInHonest_cIn_len_le (S := S) huv)
    (fun uv huv => let ⟨h1, h2⟩ := gdhIn_lens_le hs huv
      ⟨(pbPair_layEnc 32 32 uv).symm, pbPair_layOK 32 32 uv, pbPair32_valFitsW hs.1.1 h1 h2, pbPairLay_ndesSlopeTD_le hs.1.2 huv⟩)
    (fun uv huv => let ⟨h1, h2⟩ := gdhIn_lens_le hs huv; hInitDom uv h1 h2) hFinDom
    (fun {_ _ _} h1 h2 h3 => fg_tB_on_of_wp h1 h2 h3 hCOn) (fun hq1 {_ _ _} h1 h2 h3 => fg_tB_off_of_wp hq1 h1 h2 h3 hCOff)
    (fun s bv => sigDdh_finQ_of_cost (pos64 hs.1.1) PH.finish core.hInRange.finish core.hFinNoVar hFinTot hFinSp s bv)
    gdhChalPreds isDdhChalQuery isSigChalQuery isPrimQuery
    ![authGdhQueryBudget S b, 2 * min S.N_spk_tot S.N_recv, gdhPrimQueryBudget S b]
    (fun j _ => by fin_cases j <;> rfl) (fun j _ _ _ => by fin_cases j <;> rfl)
    (fun q hq => by rcases q with (_ | _) | (_ | _) <;> exact hq)
    (fun q hq => by rcases q with (_ | _) | (_ | _) <;> exact hq)
    (fun q hq => by rcases q with (_ | _) | (_ | _) <;> exact hq) hDdhB hSigB hPrimB

end IrredBuilt

end SharedCloseFactories

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhReach2
