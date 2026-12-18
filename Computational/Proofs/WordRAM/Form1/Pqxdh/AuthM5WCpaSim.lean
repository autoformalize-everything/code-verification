/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`authM5CpaRed`, `authM5CpaTrans`, `canonAuCpaM5R2` in signatures)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaIntBase
-- proof-setup: allow-public-import (`AuthDomShort` in exported signature)
public import Computational.Proofs.WordRAM.Form1.PqAuthAnsBg
-- proof-setup: allow-public-import (`canonAuthPrimR2`, `pqAuthPrimWireSecW`, `tightWidths` in signatures)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp
-- proof-setup: allow-public-import (`KernelSim2Q` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile
-- proof-setup: allow-public-import (`pqBaseSampFn` in exported signature)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.Link
-- proof-setup: allow-public-import (`hw0OfSide` in exported signature)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegime2Stage
-- proof-setup: allow-public-import (`Arm2ChainHonest` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline
-- proof-setup: allow-public-import (`auAuthPrimCapG`, `nativeAnsAG` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG
-- proof-setup: allow-public-import (`UnboundedAuthSide`, `AdvGameBounded`, `AuthAdvOK`, `cpaChOK` in signatures)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly
-- proof-setup: allow-public-import (`pqAuthPrimAnsBridge` in exported signature)
public import Computational.Proofs.WordRAM.Native.PqAnsBridge
-- proof-setup: allow-public-import (`aeadCpaM5_1KeyKindProg` in `auCpaM5_hChooseLen`)
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpa
-- proof-setup: allow-public-import (`aeadCpaM5_1KeyKindProgH` in exported signatures)
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaH
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaHCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaHRefine
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompileCodec2
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.DynSites
import Computational.Proofs.WordRAM.Compile.GsuppFiniteA
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.PqMFAuthM5CpaStats
import Computational.Proofs.WordRAM.Compile.PqMFSampR
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.Touched.NativePhase
import Computational.Proofs.WordRAM.Form1.GenOKCAt
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthC3aRes
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeArms
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArm2Phase
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHoles2
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt
import Computational.Proofs.WordRAM.Native.DesSlope
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.PqPhaseCodec
import Computational.Proofs.WordRAM.Native.PqPhaseCodecAt
import Computational.Proofs.WordRAM.Native.PqPhaseLaySer

/-!
# Audit-M5 `Auth.cpa` `KernelSim2Q`, `Arm2ChainHonest`, `queryCap`, & `hChooseLen` (`AuthM5WCpaSim`)

Untrusted, proof-side only (`Computational/Proofs/WordRAM/Form1/Pqxdh/`, `std3` axioms only).
Certifies `aeadCpaM5_1KeyKindProgH` via `PqAuthRegimeArms` (`evalCompR`) and closes all four
obligations required by `AuthM5WCpaCert` via `PqAuthRegime2Stage.{Auth2StagePack,Auth2StageHonestPack}`:
1. `auCpaM5_hChooseLen`: stage-1 plaintext-length bound;
2. `auCpaM5_kernelSim2Q_closed`: full 2-stage `KernelSim2Q` simulation;
3. `auCpaM5_chainHonest_closed`: worst-case `chain_halts` + honest-run `honestResp` (`Arm2ChainHonest`);
4. `auCpaM5_queryCap_closed`: answer-bounded primitive query-cap (`primQueryBudget S b`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaSim

open Classical (propDecidable)
open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec Fits LawfulBitCodec RAMMacros RAMSnapshot
  ramRunPhase stepFuel)
open _root_.ReductionDsl (AtomicPureOp Comp Env Expr Iface PB Ty Var bits pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthAdversary AuthQuery BoundedAdv Bytes Primitives QueryBudget Setup
  SetupFits32 authMaxAdLen authMaxMsgLen authMaxWireLen authPrimIfacePrimQueryWeight authSpec
  primBaseImpl primQueryBudget)
open _root_.SignalPqxdh.Costed (authCodec pqAuthPrimIface)
open _root_.SignalPqxdh.LegacyCosted (B authRT authRdec pqPrimIface pqxdhOps)
open _root_.SignalPqxdh.NativeCodecs (enc)
open _root_.SignalPqxdh.Security (authKindCounts authQueryKind samplerZeroQueryWeight
  stepCostBudgetRAM stepCostBudgetSplitRAM)
open _root_.SignalPqxdh.Security.RAM (authGame cpaWire)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (Ext PT authHybridStateTy authRespTy
  idealAuthSessionTy idealShadowTy letV recvQTy sendQTy)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_prod_length lawfulBitCodec_prod)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.SignalPqxdh.AtomicLift (AtomicIface TagLift aiAuthPrim aop compRename
  embedCtx embedTy embedVar mapComp mapExpr mapOpExpr mapSamp one_le_authPTag_qCost projVal
  tlAuthPrim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  aDrKeyAtomicE aNoneAtomicE aRootKdfAtomicE authRecvQAtomicTy authRespAtomicTy authSendQAtomicTy
  emptyRoBothAvlE roBothAvlTy roRootShadowStepC roShadowStepC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCost
  (ofBudget_bits_K_cap_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (RSM5
  authM5AtomicTy authM5ShadowStTy authM5StateTy finalizeAuthM5ClosedKC liftM5Comp1 m5CorruptB
  m5GenOpkB m5GenSpkB m5InitPrin1KeyB m5RegisterB m5RoCacheE m5RootRoCacheE m5SetRoCacheE
  m5SetRootRoCacheE preparedM5SendTy roM5ShadowArmC roRootM5ShadowArmC syncM5ShadowRespC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH (shA
  prepareAuthM5SendHC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpa
  (aeadCpaM5_1KeyKindProg cmIncSend cpaM5BaseArmC cpaM5KindChDoneC cpaM5KindFinishC cpaM5KindInitC
  cpaM5RoArmC cpaM5RoRootArmC m5CpaChDoneLegC m5CpaChOutAtomTy m5CpaInitLegC m5CpaMetaTy
  m5CpaPayloadAtomTy m5CpaPayloadTy m5CpaResLegTy m5CpaShadowStTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaH
  (aeadCpaM5_1KeyKindProgH cpaM5KindChDoneHC cpaM5KindFinishHC cpaM5KindHandlePostHC
  cpaM5KindHandlePreHC cpaM5KindInitHC cpaM5KindResumeHC cpaM5RecvArmHC cpaM5SendPostArmHC
  cpaM5SendPreArmHC cpaM5WrapInlH m5CpaPreLegHTy m5CpaRecvClosedHC m5CpaResLegHTy
  m5CpaResumeLegHC m5CpaSendPostClosedHC m5CpaSendPostHC m5CpaSendPreClosedHC m5CpaSendPreHC
  m5CpaShadowStHTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaHCost
  (aeadCpaM5_1KeyKindProgH_q_prim aeadCpaM5_1KeyKindProgH_totalCost_le_stepCostBudget
  cpaM5KindChDoneHC_queries_eq cpaM5KindFinishHC_queries_le cpaM5KindHandlePostHC_queries_le
  cpaM5KindHandlePreHC_queries_le cpaM5KindInitHC_queries_eq cpaM5KindResumeHC_queries_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaHRefine
  (AllGameQueriesM5 aeadCpaM5_1KeyKindProg_choose_msgs_pred)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shadowArmC
  shadowBindC shadowInitC)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bytes_len)
open Computational.Proofs.WordRAM.Compile.Auto.AbsDomain (AbsVal BoolAbs OptTag SumTag)
open Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.RelAbsDomain (pullEnv_get wireEval_renameM)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (desSerOKG_of_V)
open Computational.Proofs.WordRAM.Compile.CompileRed (phaseFuel)
open Computational.Proofs.WordRAM.Compile.CompileSim (PhaseOKG compQFit)
open Computational.Proofs.WordRAM.Compile.CompCompile (compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompXBExact (compXB_exactX exactX)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  numRegs wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (LayoutOK)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF pqAuthMFOpB)
open Computational.Proofs.WordRAM.Compile.PqMFAuthM5CpaStats (cpaM5H_inRange cpaM5H_pqAuthMFOpB)
open Computational.Proofs.WordRAM.Compile.PqMFSampR (redOps2_of_redOps2B)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC totalQueries_reSampR2)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (boolSer_t pbTripleSer_t unitSer_t)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS costAtS_le_cost)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (lawful_bytes)
open Computational.Proofs.WordRAM.Form1.PqAuthAnsBg (AuthDomShort)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthC3aRes (queries_unit_le_cost)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaIntBase (aeadCpaM5_1KeyKindProgH_splitCert
  authM5CpaKs authM5CpaRed authM5CpaRed_of_ge64 authM5CpaSplitNums authM5CpaSplitNums_eq
  authM5CpaTrans authM5CpaXF authM5CpaXR canonAuCpaM5G_redGenOK2HT canonAuCpaM5NatRC2
  canonAuCpaM5R2 canonAuCpaM5_costAtS_on_le canonAuCpaM5_hp_le_hm cpaM5H_phases_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonAuthPrimC canonAuthPrimR2
  canonAuthPrimR2_totalQueries pqAuthPrimWireSecW tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (KernelSim2Q)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegime2Stage (Auth2StageHonestPack
  Auth2StagePack CapPat and_imp_intro au2Stage_inOK auPrim_gsuppFinite authGame_kind_eq authN0
  authN0_ge32 authN0_mono_succ authN0_succ auth_ctx auth_q_fit capsOk_of_patEq cert_prim_dom1
  cert_prim_dom2 cert_prim_domM cert_prim_hon1 cert_prim_hon2 compNatLitsOk_prim_of_leBI
  compOkAt_syncM5ShadowResp compQFit_syncM5ShadowResp dispatchAuthQ_prePost_domShort
  fin2_eq_one_of_ne_zero gsupp_dispatchAuthQ_prePost hw0OfSide imp_comp kStep
  kStep_le_two_q kStep_upd mkRamPostPair mkRamPrePair mkRamResPair o4 phaseOKG_congr_prog
  phaseOKG_out_elim_imp prim_dispatch_canonPrim_costAtS_off prim_kind1_guarded
  prim_reSamp_dom_short q_total_pos_of_rem sat_rshp_le sat_rshp_mono_noM sat_rshp_step
  sat_rshp_step_sameM sat_rshp_to_next_noM tagsSmall_of_smallB valFitsW_of_sat_rshp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeArms (CompOkAt authPTagInRangeB
  authStShpH b1568 b32 b93 bC bW cK capsOk_of_rawEq checkFin checkHon1 checkHon2 checkShort checkWp1
  checkWp2 checkWpM compLitsLeBI compNatLitsOk_of_leBI compOkAt_bind compOkAt_caseSum
  compOkAt_compRename_eq compOkAt_liftM5Comp1_raw compOkAt_mono compOkAt_of_checkFin
  compOkAt_of_checkShort compOkAt_of_checkWp1 compOkAt_ret compOkAt_shadowArmC compOkAt_shadowBindC
  compOkAt_shadowFstC compOkAt_shadowInitC compQFit_compRename_eq compQFit_of_noQueriesB compQPred
  compQPred_compRename compRename_eq_renameM drKeyShpW eval_m5Corrupt_dom eval_m5Corrupt_hon
  eval_m5GenOpk_dom eval_m5GenOpk_hon eval_m5GenOpk_short eval_m5GenSpk_dom eval_m5GenSpk_hon
  eval_m5GenSpk_short eval_m5InitPrin_dom eval_m5InitPrin_hon eval_m5InitPrin_short
  eval_m5Register_dom eval_m5Register_hon eval_m5Register_short gsupp_canonAuthPrimC_reSamp_honest
  iasShpH idealShpW initKemRecShpW m5StShpH m5StShpW msgKeysShpH n0N nNext o1 p8PeerShpH prinShpH
  prinShpW pullEnv_of_get r1 rawPrimLift1 recvKemRecShpW recvSh3 recvShH recvShShortH recvShW
  renHead respOffOutW respOffOutW_noDh_and_len respOnOutW respOnOutW_noDh_and_len roBothAvlShpW
  sendShH sendShW sidShp snap_touched_lt_max syncBodyC tsSync)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeComp (CompNatLitsOk RIfHooks compLoopCaps
  evalCompR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeDomain (FuelTag LinB NatB REnv RShp
  WorkP pqBaseAbs sat_pbDom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeExpr (CapsOk RegimeCtx TagsSmall)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimePrim (AuthAtomicSmpOk AuthPTagDomQ
  AuthPTagDomSmall HonestPrimAnsR RespFitR authAdv_isGameKindB_bounds authAtomicSmpEval
  authGame_kind_lt_two
  authQueryBaseShpH_sat authQueryOffShpC_sat authQueryOnShp3_sat authQueryRecvShortKemShpH_sat
  authQueryRecvShpH_sat authQuerySendShpH_sat bMaxM bundleShp canonPrimReSamp_queries_unit linOfM
  pqPrimHonestSiteD pqPrimHooksDom pqPrimHooksDom_sound_plus pqPrimHooksHonest
  pqPrimHooksHonest_sound pqPrimHooksShort pqPrimHooksShort_sound pqPrimRawAns pqPrimRawSiteDPlus
  pqPrimReSampAns pqPrimShortRawAns pqPrimShortReSampAns respBaseOutH respBaseOutH_to_respFitR
  respRecvOutH respRecvOutH_to_respFitR respRecvShortKemOutH respRecvShortKemOutH_to_respFitR
  respSendOutH respSendOutH_to_respFitR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArm2Phase (phaseOKG_rel_mono)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHoles2 (arm2T)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (ArmSplitNums authNIO_ge_n
  costAtS_reSampC pqCanonKindList)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (Arm2ChainHonest Arm2QueryCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiPrJ kiPrWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (canonSpace)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps (redOps2B_canonAuthPrimR2_pqAuthMFOpB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (pqCanonQKind)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (canonSpace_lt_two_pow_w_of_ramWidthOK
  natCD_phaseOKG_and_touched_at natFin2_phaseOKG_and_touched_at natInit_phaseOKG_and_touched_at
  phaseOKG_of_genOKCF pqCanon2Hp pqCanonDelta pqCanonFB pqCanonHB pqCanonHm pqCanonHm_add_ts_le
  pqCanonHm_natWidthAt_of_ramWidthOK pqCanonLayoutOK pqCanonTSMax
  q_total_le_two_pow_192_of_ramWidthOK wireAnsPred)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthPrimCapG nativeAnsAG
  pqECNatAuthPrimG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AuthAdvOK CpaIn₂Honest
  UnboundedAuthSide UnitInHonest authNIO cpaChOK)
open Computational.Proofs.WordRAM.Native.DesSlope (layConst laySlope ndesSlopeTD)
open Computational.Proofs.WordRAM.Native.Layout (Lay)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge valFitsW_of_layNoNat)
open Computational.Proofs.WordRAM.Native.PqLay (bytes_encode_length)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (authQ_ndesSlopeTD_le authRSer_pre_tS_le
  authRSer_tS_le boolSer_tS_le layW_bool layW_fin2Pair layW_optPb layW_unit natFin2PC unitSer_tS_le)
open Computational.Proofs.WordRAM.Native.PqPhaseCodecAt (NatInvAt natDesSerOK_fin2VR_at)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsAuth boolLay boolSer
  bool_layEnc bool_layOK fin2PairLay fin2Pair_layEnc fin2Pair_layOK nativeWire_decodeOut_encode
  optPbLay optPb_layEnc optPb_layOK pbTripleSer pbTripleSer_bits pbTripleSer_time_le unitLay
  unitSer unit_layEnc unit_layOK)

attribute [local instance] propDecidable

private abbrev FK (S : Setup) (b : QueryBudget) : AuthKindFuels := AuthKindFuels.ofBudget S b
private abbrev SatW (w M N0 : ℕ) {t} (s : RShp t) (v : t.denote) : Prop :=
  AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M 0 N0 t s) v
private abbrev DomOk (w : ℕ) {Γ t} (c : Comp pqAtomicOps pqAuthPrimIface Γ t) :=
  CompOkAt pqAuthPrimIface w pqPrimRawAns
    (fun g u => AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17) g u ∧ AuthPTagDomSmall g u)
    (pqPrimRawSiteDPlus w) c
private abbrev HonOk (w : ℕ) {Γ t} (c : Comp pqAtomicOps pqAuthPrimIface Γ t) :=
  CompOkAt pqAuthPrimIface w HonestPrimAnsR (fun _ _ => True) (pqPrimHonestSiteD w) c

/-! ## §1. CPA Shapes, Opaque Core Comps, Fuel Patterns, & `krfl` Certificates -/

section ShapesAndCerts

private def tsSend : List FuelTag := List.replicate 16 o1 ++ [r1, r1]
private def tsRecv (opk : Bool) : List FuelTag :=
  List.replicate (if opk then 9 else 8) o1 ++ [r1, r1] ++ List.replicate 6 o1
private def tsFin : List FuelTag :=
  List.replicate 4 o1 ++ List.replicate 5 o4 ++ List.replicate 7 o1

private def cpaIasShpH : RShp (embedTy idealAuthSessionTy) :=
  (sidShp, (b32, (bMaxM, (bMaxM, ((.any, bMaxM), (b32, (bMaxM, (b1568, (b32, ((.any, b32),
    (bC 8192, (bC 126000, (bC 1080000, (bC 0, (drKeyShpW,
      (b32, (b32, (b32, (b32, msgKeysShpH)))))))))))))))))))

private def cpaHybShpH (nL : NatB) : RShp (embedTy authHybridStateTy) :=
  (authStShpH nL, ((nL, initKemRecShpW), ((nL, recvKemRecShpW), (nL, cpaIasShpH))))

private def cpaM5StShpH (nL : NatB) : RShp authM5AtomicTy :=
  (cpaHybShpH nL, ((nL, ((sidShp, b32), (b32, b32))), (nL, ((sidShp, b32), msgKeysShpH))))

private def cpaIdealShpH (nL : NatB) : RShp shA := (nL, (cpaIasShpH, p8PeerShpH))
private def cpaMetaShp (nL : NatB) : RShp (embedTy m5CpaMetaTy) := (nL, (nL, BoolAbs.top))

private def cpaStW (nL : NatB) : RShp m5CpaShadowStHTy :=
  (((m5StShpW nL, roBothAvlShpW nL), cpaMetaShp nL), idealShpW nL)

private def cpaStH (nL : NatB) : RShp m5CpaShadowStHTy :=
  (((cpaM5StShpH nL, roBothAvlShpW nL), cpaMetaShp nL), cpaIdealShpH nL)

private def prepSendShpW (nL : NatB) : RShp (embedTy preparedM5SendTy) :=
  (sidShp, (prinShpW, ((.any, (n0N, prinShpW)),
    ((BoolAbs.top, (BoolAbs.top, (BoolAbs.top, (BoolAbs.top, BoolAbs.top)))),
      (bundleShp bMaxM, ((linOfM, linOfM),
        ((b32, (bW, (bMaxM, (bMaxM, (b32, (bW, b32)))))),
          (drKeyShpW, ((b32, b32), (linOfM,
            ((nL, (bMaxM, drKeyShpW)), (nL, ((bMaxM, bMaxM), (b32, b32))))))))))))))

private def prepSendShpH (nL : NatB) : RShp (embedTy preparedM5SendTy) :=
  (sidShp, (prinShpH, ((.any, (n0N, prinShpH)),
    ((BoolAbs.top, (BoolAbs.top, (BoolAbs.top, (BoolAbs.top, BoolAbs.top)))),
      (bundleShp bMaxM, ((linOfM, linOfM),
        ((b32, (b32, (b32, (b1568, (b32, (b32, b32)))))),
          (drKeyShpW, ((b32, b32), (linOfM,
            ((nL, (bMaxM, drKeyShpW)), (nL, ((bMaxM, bMaxM), (b32, b32))))))))))))))

private def cpaPayShpW (nL : NatB) : RShp m5CpaPayloadAtomTy :=
  (prepSendShpW nL, (bW, (bW, ((.any, b93), (b93, bC 1080000)))))

private def cpaPayShpH (nL : NatB) : RShp m5CpaPayloadAtomTy :=
  (prepSendShpH nL, (b32, (b32, ((.any, b32), (bC 8192, bC 126000)))))

private def cpaChOutShpW : RShp m5CpaChOutAtomTy := (bC 1080000, (linOfM, linOfM))
private def cpaChOutShpH : RShp m5CpaChOutAtomTy := (bC 126000, (linOfM, linOfM))
private def sendShM : RShp authSendQAtomicTy :=
  (NatB.ofN, (NatB.ofN, (bundleShp bMaxM, (linOfM, linOfM))))

private def cpaResShpW : RShp (embedTy m5CpaResLegHTy) :=
  (((respOnOutW, m5StShpW nNext), cpaMetaShp nNext), idealShpW nNext)

private def cpaResShpH (S : Setup) : RShp (embedTy m5CpaResLegHTy) :=
  (((respSendOutH S, cpaM5StShpH nNext), cpaMetaShp nNext), cpaIdealShpH nNext)

private def cpaPreOutShpW : RShp (embedTy m5CpaPreLegHTy) :=
  (SumTag.any, cpaResShpW, (cpaChOutShpW, cpaPayShpW nNext))

private def cpaPreOutShpH (S : Setup) : RShp (embedTy m5CpaPreLegHTy) :=
  (SumTag.any, cpaResShpH S, (cpaChOutShpH, cpaPayShpH nNext))

private theorem cpaStW_noM : RShp.noM _ (cpaStW n0N) = true := by krfl
private theorem cpaStW_shift : RShp.leShift 1560 _ (cpaStW nNext) (cpaStW n0N) = true := by krfl
private theorem cpaStW_caps : RShp.capsOk _ (cpaStW n0N) = true := by krfl
private theorem cpaStH_noM : RShp.noM _ (cpaStH n0N) = true := by krfl
private theorem cpaStH_shift : RShp.leShift 1560 _ (cpaStH nNext) (cpaStH n0N) = true := by krfl
private theorem cpaStH_caps : RShp.capsOk _ (cpaStH n0N) = true := by krfl
private theorem cpaPayW_shift :
    RShp.leShift 1560 _ (cpaPayShpW nNext) (cpaPayShpW n0N) = true := by krfl
private theorem cpaPayW_caps : RShp.capsOk _ (cpaPayShpW n0N) = true := by krfl
private theorem cpaPayH_shift :
    RShp.leShift 1560 _ (cpaPayShpH nNext) (cpaPayShpH n0N) = true := by krfl
private theorem cpaPayH_caps : RShp.capsOk _ (cpaPayShpH n0N) = true := by krfl
private theorem cpaMeta_noM : RShp.noM _ (cpaMetaShp n0N) = true := by krfl
private theorem cpaMeta_le : RShp.le _ (cpaMetaShp n0N) (cpaMetaShp nNext) = true := by krfl
private theorem cpaIdealH_noM : RShp.noM _ (cpaIdealShpH n0N) = true := by krfl
private theorem cpaIdealH_le : RShp.le _ (cpaIdealShpH n0N) (cpaIdealShpH nNext) = true := by krfl
private theorem idealW_noM : RShp.noM _ (idealShpW n0N) = true := by krfl
private theorem idealW_le : RShp.le _ (idealShpW n0N) (idealShpW nNext) = true := by krfl
private theorem roBoth_noM : RShp.noM _ (roBothAvlShpW n0N) = true := by krfl
private theorem roBoth_le : RShp.le _ (roBothAvlShpW n0N) (roBothAvlShpW nNext) = true := by krfl
private theorem cpaM5StH_le : RShp.le _ (cpaM5StShpH n0N) (cpaM5StShpH nNext) = true := by krfl
private theorem cpaIasH_le : RShp.le _ cpaIasShpH iasShpH = true := by krfl

private theorem cpaM5StH_to_m5StH0 {w N0 : ℕ} {nL : NatB} {mst : authM5AtomicTy.denote}
    (h : SatW w 0 N0 (cpaM5StShpH nL) mst) :
    SatW w 0 N0 (m5StShpH nL) mst :=
  ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1,
    ⟨h.1.2.2.2.1, fun _ hx => sat_rshp_le cpaIasH_le (h.1.2.2.2.2 _ hx)⟩⟩, h.2⟩

private theorem m5StH0_to_cpaM5StH {w N0 : ℕ} {nL : NatB} {mst : authM5AtomicTy.denote}
    (h : SatW w 0 N0 (m5StShpH nL) mst) :
    SatW w 0 N0 (cpaM5StShpH nL) mst :=
  ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1,
    ⟨h.1.2.2.2.1, fun _ hx =>
      let z := h.1.2.2.2.2 _ hx
      ⟨z.1, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2.1, z.2.2.2.2.2.2.1,
       z.2.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2.2.2.1,
       z.2.2.2.2.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2.2.2.2.2.2.1,
       z.2.2.2.2.2.2.2.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩⟩, h.2⟩

private theorem sat_cpaMeta_incSend {w N0 : ℕ} {m : (embedTy m5CpaMetaTy).denote}
    (h : SatW w 0 N0 (cpaMetaShp n0N) m) :
    SatW w 0 N0 (cpaMetaShp nNext)
      (m.1, m.2.1 + 1, m.2.2) :=
  ⟨Nat.le_trans (show m.1 ≤ 0 + 0 * 0 + 1 * N0 from h.1) (Nat.add_le_add_right (Nat.zero_le _) _),
   Nat.le_trans (Nat.add_le_add_right (show m.2.1 ≤ 0 + 0 * 0 + 1 * N0 from h.2.1) 1)
     (show 0 + 0 * 0 + 1 * N0 + 1 ≤ 1560 + 0 * 0 + 1 * N0 by omega),
   trivial⟩

private abbrev env1 {a : PT} (s : RShp (embedTy a)) : REnv [embedTy a] := .cons s .nil

private abbrev cpaBaseC {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5) :
    Comp pqAtomicOps pqAuthPrimIface [embedTy (.prod authM5StateTy arg)] (embedTy RSM5) :=
  rawPrimLift1 (a := .prod authM5StateTy arg)
    (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.fst (.var .zero)) fun mst =>
     _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.snd (.var (.succ .zero))) fun x =>
     step mst x)

private abbrev cpaInitTailC :
    Comp pqAtomicOps pqAuthPrimIface [embedTy (.prod .unit (.prod authM5StateTy m5CpaMetaTy)), .unit]
      (.prod .unit m5CpaShadowStTy) :=
  .ret (.pair (.fst .v0) (.pair (.pair (.fst (.snd .v0)) emptyRoBothAvlE) (.snd (.snd .v0))))

private def cpaResCoreC :
    Comp pqAtomicOps pqAuthPrimIface
      [embedTy (.prod (.prod (.prod authM5StateTy m5CpaMetaTy)
        (.prod m5CpaPayloadTy (.opt (B authMaxWireLen)))) idealShadowTy)]
      (embedTy m5CpaResLegHTy) :=
  rawPrimLift1 m5CpaResumeLegHC

private def cpaFinCoreC (S : Setup) (K : ℕ) :
    Comp pqAtomicOps pqAuthPrimIface [embedTy (.prod authM5StateTy (.prod .bool .bool))] .bool :=
  rawPrimLift1 (finalizeAuthM5ClosedKC false S K)

private def cpaSendPreCoreC (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    Comp pqAtomicOps pqAuthPrimIface
      [embedTy (.prod (.prod (.prod authM5StateTy m5CpaMetaTy) sendQTy) idealShadowTy)]
      (embedTy m5CpaPreLegHTy) :=
  rawPrimLift1 (m5CpaSendPreClosedHC S K_on K_ro opk)

private def cpaSendPostCoreC (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    Comp pqAtomicOps pqAuthPrimIface
      [embedTy (.prod (.prod (.prod authM5StateTy m5CpaMetaTy) sendQTy) idealShadowTy)]
      (embedTy m5CpaResLegHTy) :=
  rawPrimLift1 (m5CpaSendPostClosedHC S K_on K_ro opk)

private def cpaRecvCoreC (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    Comp pqAtomicOps pqAuthPrimIface
      [embedTy (.prod (.prod authM5StateTy recvQTy) idealShadowTy)] (embedTy RSM5) :=
  rawPrimLift1 (m5CpaRecvClosedHC S K_on K_ro opk)

private def cpaRoBodyC (cap : ℕ) :
    Comp pqAtomicOps pqAuthPrimIface [.prod authM5ShadowStTy (PB 192)]
      (.prod authRespAtomicTy authM5ShadowStTy) :=
  .bind (roShadowStepC aiAuthPrim cap (m5RoCacheE (.fst (.fst .v0))) (.fst (.snd (.fst .v0)))
      (.snd .v0))
    (.ret (.pair (aDrKeyAtomicE (.fst .v0))
      (.pair (m5SetRoCacheE (.fst (.fst .v1)) (.fst (.snd .v0)))
        (.pair (.snd (.snd .v0)) (.snd (.snd (.fst .v1)))))))

private def cpaRoRootBodyC (cap : ℕ) :
    Comp pqAtomicOps pqAuthPrimIface [.prod authM5ShadowStTy (.prod (PB 32) (PB 32))]
      (.prod authRespAtomicTy authM5ShadowStTy) :=
  .bind (roRootShadowStepC aiAuthPrim cap (m5RootRoCacheE (.fst (.fst .v0)))
      (.snd (.snd (.fst .v0))) (.snd .v0))
    (.ret (.pair (aRootKdfAtomicE (.fst .v0))
      (.pair (m5SetRootRoCacheE (.fst (.fst .v1)) (.fst (.snd .v0)))
        (.pair (.fst (.snd (.fst .v1))) (.snd (.snd .v0))))))

private theorem cpaResCoreC_eq : cpaResCoreC = rawPrimLift1 m5CpaResumeLegHC := rfl
private theorem cpaFinCoreC_eq (S : Setup) (K : ℕ) :
    cpaFinCoreC S K = rawPrimLift1 (finalizeAuthM5ClosedKC false S K) := rfl
private theorem cpaSendPreCoreC_eq (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    cpaSendPreCoreC S K_on K_ro opk = rawPrimLift1 (m5CpaSendPreClosedHC S K_on K_ro opk) := rfl
private theorem cpaSendPostCoreC_eq (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    cpaSendPostCoreC S K_on K_ro opk = rawPrimLift1 (m5CpaSendPostClosedHC S K_on K_ro opk) := rfl
private theorem cpaRecvCoreC_eq (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    cpaRecvCoreC S K_on K_ro opk = rawPrimLift1 (m5CpaRecvClosedHC S K_on K_ro opk) := rfl

private theorem cpaRoArm_eq {Γ : List (Ty pqAtomicSig)} (cap : ℕ) :
    roM5ShadowArmC (Γ := PB 192 :: m5CpaShadowStTy :: Γ) aiAuthPrim false cap (.fst .v1) .v0 =
      .bind (.ret (.pair (.fst .v1) .v0))
        (compRename (renHead (Γ := PB 192 :: m5CpaShadowStTy :: Γ)) (cpaRoBodyC cap)) := rfl

private theorem cpaRoRootArm_eq {Γ : List (Ty pqAtomicSig)} (cap : ℕ) :
    roRootM5ShadowArmC (Γ := .prod (PB 32) (PB 32) :: m5CpaShadowStTy :: Γ)
      aiAuthPrim false cap (.fst .v1) .v0 =
      .bind (.ret (.pair (.fst .v1) .v0))
        (compRename (renHead (Γ := .prod (PB 32) (PB 32) :: m5CpaShadowStTy :: Γ))
          (cpaRoRootBodyC cap)) := rfl

section FastRecEval

private abbrev primI0 := _root_.SignalPqxdh.LegacyCosted.pqPrimIface

private def castLegacySamp {ι : Type} {T : OracleSpec ι}
    {I : Iface _root_.SignalPqxdh.LegacyCosted.pqSig T}
    (hsmp : I.smp = _root_.SignalPqxdh.LegacyCosted.pqSamplers)
    (s : I.smp.Samp) : _root_.SignalPqxdh.LegacyCosted.PSamp :=
  cast (congrArg _root_.ReductionDsl.Samplers.Samp hsmp) s

private theorem castLegacySamp_ty {ι : Type} {T : OracleSpec ι}
    {I : Iface _root_.SignalPqxdh.LegacyCosted.pqSig T}
    (hsmp : I.smp = _root_.SignalPqxdh.LegacyCosted.pqSamplers)
    (s : I.smp.Samp) : (castLegacySamp hsmp s).ty = I.smp.sTy s := by
  rcases I with ⟨Tag, dom, cod, smp, tagSpec, toQ, toR, qCost, hI⟩
  dsimp only at hsmp s ⊢; subst hsmp; rfl

private theorem opt_bind_congr {α β : Type} {x y : Option α} {f g : α → Option β}
    (hxy : x = y) (hfg : ∀ a, f a = g a) : (x >>= f) = (y >>= g) := by
  rw [hxy]; cases y with | none => rfl | some a => exact hfg a

private theorem opt_bind_congr_map {α α' β γ : Type}
    {x : Option (α' × WorkP × List FuelTag)} {y : Option (α × WorkP × List FuelTag)}
    {f : α → α'} {g : α' × WorkP × List FuelTag → Option (β × WorkP × List FuelTag)}
    {h : α × WorkP × List FuelTag → Option (γ × WorkP × List FuelTag)} {k : γ → β}
    (hxy : x = y.map (fun (r : _ × WorkP × List FuelTag) => (f r.1, r.2)))
    (hgh : ∀ a w ts, g (f a, w, ts) = (h (a, w, ts)).map (fun (r : _ × WorkP × List FuelTag) => (k r.1, r.2))) :
    (x >>= g) = (y >>= h).map (fun (r : _ × WorkP × List FuelTag) => (k r.1, r.2)) := by
  rw [hxy]; rcases y with _ | ⟨a, w, ts⟩
  · rfl
  · exact hgh a w ts

private theorem opt_bind_congr_pop {α β γ : Type}
    {x : Option α} {g : α → Option (β × WorkP × List FuelTag)}
    {h : α → Option (γ × WorkP × List FuelTag)} {k : γ → β}
    (hgh : ∀ a, g a = (h a).map (fun (r : _ × WorkP × List FuelTag) => (k r.1, r.2))) :
    (x >>= g) = (x >>= h).map (fun (r : _ × WorkP × List FuelTag) => (k r.1, r.2)) := by
  cases x with | none => rfl | some a => exact hgh a

private theorem op_step_eq {α β : Type} (f : α → Option (β × WorkP))
    (g : α → α) (h : β → β) (hg : ∀ a, g a = a) (hh : ∀ b, h b = b)
    (sa : α) (wa : WorkP) (ts1 : List FuelTag) :
    ((f (g sa)).bind fun r => some (r.1, wa.add r.2, ts1)) =
    ((f sa).bind fun r => some (r.1, wa.add r.2, ts1)).map (fun (r : _ × WorkP × List FuelTag) => (h r.1, r.2)) := by
  rw [hg sa]; cases f sa with
  | none => rfl
  | some r => simp only [Option.bind, Option.map, hh]

private noncomputable def rBot (t : Ty pqAtomicSig) : RShp t :=
  @Ty.rec pqAtomicSig RShp (fun b => PqAuthRegimeDomain.BaseShp.bot b) () BoolAbs.bot (NatB.const 0)
    (fun _ r => (OptTag.bot, r)) (fun _ _ r1 r2 => (r1, r2))
    (fun _ _ r1 r2 => (SumTag.bot, r1, r2)) (fun _ r => (NatB.const 0, r)) (fun _ r => r) t

private noncomputable def rJoin (t : Ty pqAtomicSig) : RShp t → RShp t → RShp t :=
  @Ty.rec pqAtomicSig (fun t => RShp t → RShp t → RShp t) (fun b => PqAuthRegimeDomain.BaseShp.join b)
    (fun _ _ => ()) BoolAbs.join NatB.join
    (fun _ r a b => (OptTag.join a.1 b.1, r a.2 b.2))
    (fun _ _ r1 r2 a b => (r1 a.1 b.1, r2 a.2 b.2))
    (fun _ _ r1 r2 a b => (SumTag.join a.1 b.1, r1 a.2.1 b.2.1, r2 a.2.2 b.2.2))
    (fun _ r a b => (NatB.join a.1 b.1, r a.2 b.2)) (fun _ r => r) t

private noncomputable def rLe (t : Ty pqAtomicSig) : RShp t → RShp t → Bool :=
  @Ty.rec pqAtomicSig (fun t => RShp t → RShp t → Bool) (fun b => PqAuthRegimeDomain.BaseShp.le b)
    (fun _ _ => true) PqAuthRegimeDomain.boolLeB NatB.le
    (fun _ r a b => PqAuthRegimeDomain.optLeB a.1 b.1 && r a.2 b.2)
    (fun _ _ r1 r2 a b => r1 a.1 b.1 && r2 a.2 b.2)
    (fun _ _ r1 r2 a b => PqAuthRegimeDomain.sumLeB a.1 b.1 && r1 a.2.1 b.2.1 && r2 a.2.2 b.2.2)
    (fun _ r a b => NatB.le a.1 b.1 && r a.2 b.2) (fun _ r => r) t

private noncomputable def rLeStep (t : Ty pqAtomicSig) : RShp t → RShp t → Bool :=
  @Ty.rec pqAtomicSig (fun t => RShp t → RShp t → Bool) (fun b => PqAuthRegimeDomain.BaseShp.le b)
    (fun _ _ => true) PqAuthRegimeDomain.boolLeB NatB.leStep
    (fun _ r a b => PqAuthRegimeDomain.optLeB a.1 b.1 && r a.2 b.2)
    (fun _ _ r1 r2 a b => r1 a.1 b.1 && r2 a.2 b.2)
    (fun _ _ r1 r2 a b => PqAuthRegimeDomain.sumLeB a.1 b.1 && r1 a.2.1 b.2.1 && r2 a.2.2 b.2.2)
    (fun _ r a b => NatB.leStep a.1 b.1 && r a.2 b.2) (fun _ r => r) t

private noncomputable def rBumpI (d : ℕ) (t : Ty pqAtomicSig) : RShp t → RShp t :=
  @Ty.rec pqAtomicSig (fun t => RShp t → RShp t) (fun _ => id) id id (NatB.bumpI d)
    (fun _ r a => (a.1, r a.2)) (fun _ _ r1 r2 a => (r1 a.1, r2 a.2))
    (fun _ _ r1 r2 a => (a.1, r1 a.2.1, r2 a.2.2)) (fun _ r a => (NatB.bumpI d a.1, r a.2))
    (fun _ r => r) t

private noncomputable def rBumpDiff (t : Ty pqAtomicSig) : RShp t → RShp t → RShp t :=
  @Ty.rec pqAtomicSig (fun t => RShp t → RShp t → RShp t) (fun _ _ a => a)
    (fun _ _ => ()) (fun _ b => b) NatB.bumpDiff
    (fun _ r s a => (a.1, r s.2 a.2)) (fun _ _ r1 r2 s a => (r1 s.1 a.1, r2 s.2 a.2))
    (fun _ _ r1 r2 s a => (a.1, r1 s.2.1 a.2.1, r2 s.2.2 a.2.2))
    (fun _ r s a => (NatB.bumpDiff s.1 a.1, r s.2 a.2)) (fun _ r => r) t

private noncomputable def rCollapseI (tag : FuelTag) (t : Ty pqAtomicSig) : RShp t → RShp t :=
  @Ty.rec pqAtomicSig (fun t => RShp t → RShp t) (fun _ => id) id id (FuelTag.collapseI tag)
    (fun _ r a => (a.1, r a.2)) (fun _ _ r1 r2 a => (r1 a.1, r2 a.2))
    (fun _ _ r1 r2 a => (a.1, r1 a.2.1, r2 a.2.2)) (fun _ r a => (FuelTag.collapseI tag a.1, r a.2))
    (fun _ r => r) t

private noncomputable def rEnvGet {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ε : REnv Γ) (v : Var Γ t) : RShp t :=
  @Var.rec pqAtomicSig (fun Γ t _ => REnv Γ → RShp t)
    (fun {_ _} ε => match ε with | .cons a _ => a)
    (fun {_ _ _} _ ih ε => match ε with | .cons _ ε' => ih ε') Γ t v ε

private noncomputable def rEnvNoI {Γ : List (Ty pqAtomicSig)} (ε : REnv Γ) : Bool :=
  @REnv.rec (fun _ _ => Bool) true
    (fun {t _} a _ ih => rLe t a (rCollapseI (.const 0) t a) && ih) Γ ε

private theorem rBot_eq (t : Ty pqAtomicSig) : RShp.bot t = rBot t := by
  induction t <;> simp [RShp.bot, rBot, *]
private theorem rJoin_eq (t : Ty pqAtomicSig) (a b : RShp t) : RShp.join t a b = rJoin t a b := by
  induction t <;> simp [RShp.join, rJoin, *]
private theorem rLe_eq (t : Ty pqAtomicSig) (a b : RShp t) : RShp.le t a b = rLe t a b := by
  induction t <;> simp [RShp.le, rLe, *]
private theorem rLeStep_eq (t : Ty pqAtomicSig) (a b : RShp t) :
    RShp.leStep t a b = rLeStep t a b := by
  induction t <;> simp [RShp.leStep, rLeStep, *]
private theorem rBumpI_eq (d : ℕ) (t : Ty pqAtomicSig) (a : RShp t) :
    RShp.bumpI d t a = rBumpI d t a := by
  induction t <;> simp [RShp.bumpI, rBumpI, *]
private theorem rBumpDiff_eq (t : Ty pqAtomicSig) (s a : RShp t) :
    RShp.bumpDiff t s a = rBumpDiff t s a := by
  induction t <;> simp [RShp.bumpDiff, rBumpDiff, *]
private theorem rCollapseI_eq (tag : FuelTag) (t : Ty pqAtomicSig) (a : RShp t) :
    RShp.collapseI tag t a = rCollapseI tag t a := by
  induction t <;> simp [RShp.collapseI, rCollapseI, *]
private theorem rEnvGet_eq {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ε : REnv Γ) (v : Var Γ t) : ε.get v = rEnvGet ε v := by
  induction v with
  | zero => cases ε; rfl
  | succ _ ih => cases ε; exact ih _
private theorem rEnvNoI_eq {Γ : List (Ty pqAtomicSig)} (ε : REnv Γ) : ε.noI = rEnvNoI ε := by
  induction ε <;> simp [REnv.noI, rEnvNoI, rLe_eq, rCollapseI_eq, *]

private noncomputable def evalExprRec (litNat : Bool) {Γ : List (Ty pqAtomicSig)}
    {t : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ t) :
    List FuelTag → REnv Γ → Option (RShp t × WorkP × List FuelTag) :=
  @Expr.rec pqAtomicSig pqAtomicOps
    (fun Γ t _ => List FuelTag → REnv Γ → Option (RShp t × WorkP × List FuelTag))
    (fun v ts ε => some (rEnvGet ε v, WorkP.zero, ts))
    (fun ts _ => some ((), WorkP.zero, ts))
    (fun b ts _ => some (BoolAbs.ofBool b, WorkP.zero, ts))
    (fun k ts _ => some (if litNat then (if k ≤ 1024 then NatB.const k else NatB.ofN) else NatB.ofN, WorkP.zero, ts))
    (fun _ _ fa fb ts ε => do
      let (sa, wa, ts1) ← fa ts ε; let (sb, wb, ts2) ← fb ts1 ε
      let s := sa.add sb; if s.fitsOk then some (s, wa.add wb, ts2) else none)
    (fun _ _ fa fb ts ε => do
      let (sa, wa, ts1) ← fa ts ε; let (_, wb, ts2) ← fb ts1 ε; some (sa, wa.add wb, ts2))
    (fun _ _ fa ts ε => do
      let (sa, wa, ts1) ← fa ts ε; let s := sa.smul 1024; if s.fitsOk then some (s, wa, ts1) else none)
    (fun _ _ fa ts ε => fa ts ε) (fun _ _ fa ts ε => fa ts ε)
    (fun _ _ fa fb ts ε => do
      let (_, wa, ts1) ← fa ts ε; let (_, wb, ts2) ← fb ts1 ε; some (BoolAbs.top, wa.add wb, ts2))
    (fun _ _ fa fb ts ε => do
      let (_, wa, ts1) ← fa ts ε; let (_, wb, ts2) ← fb ts1 ε; some (BoolAbs.top, wa.add wb, ts2))
    (fun _ fa ts ε => do let (sa, wa, ts1) ← fa ts ε; some (BoolAbs.not sa, wa, ts1))
    (fun _ _ fa fb ts ε => do
      let (sa, wa, ts1) ← fa ts ε; let (sb, wb, ts2) ← fb ts1 ε; some (BoolAbs.and sa sb, wa.add wb, ts2))
    (fun {_ t} _ _ _ fc fa fb ts ε => do
      let (sc, wc, ts1) ← fc ts ε; let (sa, wa, ts2) ← fa ts1 ε; let (sb, wb, ts3) ← fb ts2 ε
      match sc with
      | BoolAbs.bot => some (rBot t, wc, ts3)
      | _ => some (rJoin t sa sb, wc.add (wa.join wb), ts3))
    (fun _ _ fa fb ts ε => do
      let (sa, wa, ts1) ← fa ts ε; let (sb, wb, ts2) ← fb ts1 ε; some ((sa, sb), wa.add wb, ts2))
    (fun _ fa ts ε => do let (sa, wa, ts1) ← fa ts ε; some (sa.1, wa, ts1))
    (fun _ fa ts ε => do let (sa, wa, ts1) ← fa ts ε; some (sa.2, wa, ts1))
    (fun {_ _ b} _ fa ts ε => do let (sa, wa, ts1) ← fa ts ε; some ((SumTag.inl, sa, rBot b), wa, ts1))
    (fun {_ a _} _ fa ts ε => do let (sa, wa, ts1) ← fa ts ε; some ((SumTag.inr, rBot a, sa), wa, ts1))
    (fun {_ a} ts _ => some ((OptTag.none, rBot a), WorkP.zero, ts))
    (fun _ fa ts ε => do let (sa, wa, ts1) ← fa ts ε; some ((OptTag.some, sa), wa, ts1))
    (fun {_ _ t} _ _ _ fe fn fs ts ε => do
      let ((tg, ae), we, ts1) ← fe ts ε; let (sn, wn, ts2) ← fn ts1 ε; let (ss, ws, ts3) ← fs ts2 (.cons ae ε)
      match tg with
      | .bot => some (rBot t, we, ts3) | .none => some (sn, we.add wn, ts3)
      | .some => some (ss, we.add ws, ts3) | .any => some (rJoin t sn ss, we.add (wn.join ws), ts3))
    (fun {_ _ _ t} _ _ _ fe fl fr ts ε => do
      let ((tg, al, ar), we, ts1) ← fe ts ε; let (sl, wl, ts2) ← fl ts1 (.cons al ε); let (sr, wr, ts3) ← fr ts2 (.cons ar ε)
      match tg with
      | .bot => some (rBot t, we, ts3) | .inl => some (sl, we.add wl, ts3)
      | .inr => some (sr, we.add wr, ts3) | .any => some (rJoin t sl sr, we.add (wl.join wr), ts3))
    (fun _ _ fa fb ts ε => do let (sa, wa, ts1) ← fa ts ε; let (sb, wb, ts2) ← fb ts1 (.cons sa ε); some (sb, wa.add wb, ts2))
    (fun o _ fa ts ε => do let (sa, wa, ts1) ← fa ts ε; let (s', wo) ← PqAuthRegimeDomain.pqOpEval o sa; some (s', wa.add wo, ts1))
    (fun {_ a} ts _ => some ((NatB.const 0, rBot a), WorkP.zero, ts))
    (fun {_ a} _ _ fx fl ts ε => do
      let (sx, wx, ts1) ← fx ts ε; let ((ll, sl), wl, ts2) ← fl ts1 ε
      let ll' := ll.add (NatB.const 1)
      if ll'.fitsOk then some ((ll', rJoin a sx sl), wx.add wl, ts2) else none)
    (fun _ fl ts ε => do let ((ll, _), wl, ts1) ← fl ts ε; some (ll, wl, ts1))
    (fun _ _ fn fl ts ε => do
      let (_, wn, ts1) ← fn ts ε; let ((ll, sl), wl, ts2) ← fl ts1 ε
      some ((ll, sl), wn.add wl, ts2))
    (fun {_ a} _ _ _ fa fb ts ε => do
      let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
      let ((_, sa), wa, ts1) ← fa ts0 ε; let ((_, sb), wb, ts2) ← fb ts1 ε
      some ((tg.toNatB, rJoin a sa sb), wa.add wb, ts2))
    (fun _ _ _ fl fp ts ε => do
      let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
      let ((_, sl), wl, ts1) ← fl ts0 ε; let (_, wp, ts2) ← fp ts1 (.cons sl ε)
      let wt ← WorkP.mulTag tg wp; some ((OptTag.any, sl), wl.add wt, ts2))
    (fun _ _ _ fl fp ts ε => do
      let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
      let ((_, sl), wl, ts1) ← fl ts0 ε; let (_, wp, ts2) ← fp ts1 (.cons sl ε)
      let wt ← WorkP.mulTag tg wp; some (BoolAbs.top, wl.add wt, ts2))
    (fun _ _ _ fl ff ts ε => do
      let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
      let ((ll, sl), wl, ts1) ← fl ts0 ε; let (sf, wf, ts2) ← ff ts1 (.cons sl ε)
      let wt ← WorkP.mulTag tg wf; some ((ll, sf), wl.add wt, ts2))
    (fun {_ _ b} _ _ _ _ fl fz ff ts ε => do
      let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
      let ((_, sl), wl, ts1) ← fl ts0 ε; let (sz, wz, ts2) ← fz ts1 ε
      let (sf1, wf1, ts3) ← ff ts2 (.cons sl (.cons sz ε))
      if rLe b sf1 sz then let wt ← WorkP.mulTag tg wf1; some (sz, (wl.add wz).add wt, ts3)
      else
        let inv0 := rJoin b sz sf1
        let (sf2, wf2, _) ← ff ts2 (.cons sl (.cons inv0 ε))
        if rLe b sf2 inv0 then let wt ← WorkP.mulTag tg wf2; some (inv0, (wl.add wz).add wt, ts3)
        else if rEnvNoI (.cons sl ε) then
          let invI := rBumpDiff b sf2 inv0
          let (sf3, wf3, _) ← ff ts2 (.cons sl (.cons invI ε))
          if rLeStep b sf3 invI then
            let wt ← WorkP.mulTag tg wf3; some (rCollapseI tg b invI, (wl.add wz).add wt, ts3)
          else none
        else none)
    (fun _ fa ts ε => fa ts ε)
    (fun _ _ fm fi ts ε => do let (sm, wm, ts1) ← fm ts ε; let (_, wi, ts2) ← fi ts1 ε; some (sm, wm.add wi, ts2))
    (fun {_ t} _ _ _ fm fi fv ts ε => do
      let (sm, wm, ts1) ← fm ts ε; let (_, wi, ts2) ← fi ts1 ε; let (sv, wv, ts3) ← fv ts2 ε
      some (rJoin t sm sv, (wm.add wi).add wv, ts3))
    Γ t e

private noncomputable abbrev evalExprRecF (litNat : Bool) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ts : List FuelTag) (ε : REnv Γ) (e : Expr pqAtomicOps Γ t) :=
  evalExprRec litNat e ts ε

private theorem evalExprRec_op (litNat : Bool) {Γ : List (Ty pqAtomicSig)}
    (o : pqAtomicOps.Op) (a : Expr pqAtomicOps Γ (pqAtomicOps.dom o)) (ts : List FuelTag) (ε : REnv Γ) :
    evalExprRecF litNat ts ε (.op o a) =
      (do let (sa, wa, ts1) ← evalExprRecF litNat ts ε a
          let (s', wo) ← PqAuthRegimeDomain.pqOpEval o sa
          some (s', wa.add wo, ts1)) := rfl

private theorem evalExprR_eq_rec (litNat : Bool) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) (ts : List FuelTag) (ε : REnv Γ) :
    PqAuthRegimeExpr.evalExprR litNat ts ε e = evalExprRec litNat e ts ε := by
  induction e generalizing ts with
  | var v => exact congrArg (fun x => some (x, WorkP.zero, ts)) (rEnvGet_eq ε v)
  | unit | bool _ | nat _ => rfl
  | none => exact congrArg (fun x => some ((OptTag.none, x), WorkP.zero, ts)) (rBot_eq _)
  | nil => exact congrArg (fun x => some ((NatB.const 0, x), WorkP.zero, ts)) (rBot_eq _)
  | divK _ _ iha | modK _ _ iha | tconst _ iha => exact iha ts ε
  | add _ _ iha ihb => exact opt_bind_congr (iha ts ε) fun ⟨_, _, ts1⟩ => opt_bind_congr (ihb ts1 ε) fun _ => rfl
  | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb | pair _ _ iha ihb
  | take _ _ iha ihb | tget _ _ iha ihb =>
      exact opt_bind_congr (iha ts ε) fun ⟨_, _, ts1⟩ => opt_bind_congr (ihb ts1 ε) fun _ => rfl
  | mulK _ _ iha | not _ iha | fst _ iha | snd _ iha | some _ iha | op _ _ iha | len _ iha =>
      exact opt_bind_congr (iha ts ε) fun _ => rfl
  | inl _ iha => exact opt_bind_congr (iha ts ε) fun ⟨sa, wa, ts1⟩ => congrArg (fun x => some ((SumTag.inl, sa, x), wa, ts1)) (rBot_eq _)
  | inr _ iha => exact opt_bind_congr (iha ts ε) fun ⟨sa, wa, ts1⟩ => congrArg (fun x => some ((SumTag.inr, x, sa), wa, ts1)) (rBot_eq _)
  | letE _ _ iha ihb => exact opt_bind_congr (iha ts ε) fun ⟨sa, _, ts1⟩ => opt_bind_congr (ihb ts1 (.cons sa ε)) fun _ => rfl
  | ite _ _ _ ihc iha ihb =>
      exact opt_bind_congr (ihc ts ε) fun ⟨sc, _, ts1⟩ =>
        opt_bind_congr (iha ts1 ε) fun ⟨_, _, ts2⟩ =>
          opt_bind_congr (ihb ts2 ε) fun ⟨_, _, _⟩ => by dsimp only; cases sc <;> simp only [rBot_eq, rJoin_eq]
  | caseOpt _ _ _ ihe ihn ihs =>
      exact opt_bind_congr (ihe ts ε) fun ⟨⟨tg, ae⟩, _, ts1⟩ =>
        opt_bind_congr (ihn ts1 ε) fun ⟨_, _, ts2⟩ =>
          opt_bind_congr (ihs ts2 (.cons ae ε)) fun ⟨_, _, _⟩ => by dsimp only; cases tg <;> simp only [rBot_eq, rJoin_eq]
  | caseSum _ _ _ ihe ihl ihr =>
      exact opt_bind_congr (ihe ts ε) fun ⟨⟨tg, al, ar⟩, _, ts1⟩ =>
        opt_bind_congr (ihl ts1 (.cons al ε)) fun ⟨_, _, ts2⟩ =>
          opt_bind_congr (ihr ts2 (.cons ar ε)) fun ⟨_, _, _⟩ => by dsimp only; cases tg <;> simp only [rBot_eq, rJoin_eq]
  | cons _ _ ihx ihl =>
      exact opt_bind_congr (ihx ts ε) fun ⟨sx, _, ts1⟩ =>
        opt_bind_congr (ihl ts1 ε) fun ⟨⟨ll, sl⟩, _, _⟩ => by dsimp only; simp only [rJoin_eq]
  | appendL _ _ _ iha ihb =>
      exact opt_bind_congr rfl fun ⟨_, ts0⟩ =>
        opt_bind_congr (iha ts0 ε) fun ⟨_, _, ts1⟩ =>
          opt_bind_congr (ihb ts1 ε) fun ⟨_, _, _⟩ => by dsimp only; simp only [rJoin_eq]
  | findB _ _ _ ihl ihp | anyB _ _ _ ihl ihp | mapB _ _ _ ihl ihp =>
      exact opt_bind_congr rfl fun ⟨_, ts0⟩ =>
        opt_bind_congr (ihl ts0 ε) fun ⟨⟨_, sl⟩, _, ts1⟩ =>
          opt_bind_congr (ihp ts1 (.cons sl ε)) fun _ => rfl
  | foldrB _ _ _ _ ihl ihz ihf =>
      exact opt_bind_congr rfl fun ⟨tg, ts0⟩ =>
        opt_bind_congr (ihl ts0 ε) fun ⟨⟨_, sl⟩, _, ts1⟩ =>
          opt_bind_congr (ihz ts1 ε) fun ⟨sz, _, ts2⟩ =>
            opt_bind_congr (ihf ts2 (.cons sl (.cons sz ε))) fun ⟨sf1, _, _⟩ => by
              dsimp only; simp only [rLe_eq, rJoin_eq, rEnvNoI_eq, rBumpDiff_eq, rLeStep_eq, rCollapseI_eq]
              split
              · rfl
              · exact opt_bind_congr (ihf ts2 (.cons sl (.cons (rJoin _ sz sf1) ε))) fun ⟨sf2, _, _⟩ => by
                  dsimp only; split
                  · rfl
                  · split
                    · exact opt_bind_congr (ihf ts2 (.cons sl (.cons (rBumpDiff _ sf2 (rJoin _ sz sf1)) ε))) fun _ => rfl
                    · rfl
  | tset _ _ _ ihm ihi ihv =>
      exact opt_bind_congr (ihm ts ε) fun ⟨sm, wm, ts1⟩ =>
        opt_bind_congr (ihi ts1 ε) fun ⟨_, wi, ts2⟩ =>
          opt_bind_congr (ihv ts2 ε) fun ⟨sv, wv, ts3⟩ =>
            congrArg (fun y => some (y, (wm.add wi).add wv, ts3)) (rJoin_eq _ sm sv)

private noncomputable def evalCompRec {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T)
    (H : RIfHooks I) (litNat : Bool) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I Γ t) :
    List FuelTag → REnv Γ → Option (RShp t × WorkP × List FuelTag) :=
  @Comp.rec pqAtomicSig ι T pqAtomicOps I
    (fun Γ t _ => List FuelTag → REnv Γ → Option (RShp t × WorkP × List FuelTag))
    (fun e ts ε => evalExprRec litNat e ts ε)
    (fun _ _ fc fk ts ε => do
      let (sc, wc, ts1) ← fc ts ε; let (sk, wk, ts2) ← fk ts1 (.cons sc ε); some (sk, wc.add wk, ts2))
    (fun {_ t} b _ _ fc fd ts ε => do
      let (sb, wb, ts1) ← evalExprRec litNat b ts ε; let (sc, wc, ts2) ← fc ts1 ε; let (sd, wd, ts3) ← fd ts2 ε
      match sb with
      | BoolAbs.bot => some (rBot t, wb, ts3) | BoolAbs.tt => some (sc, wb.add wc, ts3)
      | BoolAbs.ff => some (sd, wb.add wd, ts3) | BoolAbs.top => some (rJoin t sc sd, wb.add (wc.join wd), ts3))
    (fun {_ _ t} e _ _ fn fs ts ε => do
      let ((tg, ae), we, ts1) ← evalExprRec litNat e ts ε; let (sn, wn, ts2) ← fn ts1 ε
      let (ss, ws, ts3) ← fs ts2 (.cons ae ε)
      match tg with
      | .bot => some (rBot t, we, ts3) | .none => some (sn, we.add wn, ts3)
      | .some => some (ss, we.add ws, ts3) | .any => some (rJoin t sn ss, we.add (wn.join ws), ts3))
    (fun {_ _ _ t} e _ _ fl fr ts ε => do
      let ((tg, al, ar), we, ts1) ← evalExprRec litNat e ts ε
      let (sl, wl, ts2) ← fl ts1 (.cons al ε); let (sr, wr, ts3) ← fr ts2 (.cons ar ε)
      match tg with
      | .bot => some (rBot t, we, ts3) | .inl => some (sl, we.add wl, ts3)
      | .inr => some (sr, we.add wr, ts3) | .any => some (rJoin t sl sr, we.add (wl.join wr), ts3))
    (fun s e ts ε => do
      let (se, we, ts1) ← evalExprRec litNat e ts ε; let (so, ws) ← H.smpEval s se; some (so, we.add ws, ts1))
    (fun g e ts ε => do
      let (se, we, ts1) ← evalExprRec litNat e ts ε; let (so, wq) ← H.qryEval g se; some (so, we.add wq, ts1))
    (fun {_ t} _ e _ fb ts ε => do
      let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
      let (se, we, ts1) ← evalExprRec litNat e ts0 ε
      let (sb1, wb1, ts2) ← fb ts1 (.cons se ε)
      if rLe t sb1 se then let wt ← WorkP.mulTag tg wb1; some (se, we.add wt, ts2)
      else
        let inv0 := rJoin t se sb1
        let (sb2, wb2, _) ← fb ts1 (.cons inv0 ε)
        if rLe t sb2 inv0 then let wt ← WorkP.mulTag tg wb2; some (inv0, we.add wt, ts2)
        else if rEnvNoI ε then
          let invI := rBumpI 2 t inv0
          let (sb3, wb3, _) ← fb ts1 (.cons invI ε)
          if rLeStep t sb3 invI then let wt ← WorkP.mulTag tg wb3; some (rCollapseI tg t invI, we.add wt, ts2)
          else none
        else none)
    (fun _ l _ fp ts ε => do
      let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
      let ((_, sl), wl, ts1) ← evalExprRec litNat l ts0 ε
      let (_, wp, ts2) ← fp ts1 (.cons sl ε)
      let wt ← WorkP.mulTag tg wp; some ((OptTag.any, sl), wl.add wt, ts2))
    (fun _ l _ fp ts ε => do
      let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
      let ((_, sl), wl, ts1) ← evalExprRec litNat l ts0 ε
      let (_, wp, ts2) ← fp ts1 (.cons sl ε)
      let wt ← WorkP.mulTag tg wp; some (BoolAbs.top, wl.add wt, ts2))
    (fun _ l _ ff ts ε => do
      let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
      let ((ll, sl), wl, ts1) ← evalExprRec litNat l ts0 ε
      let (sf, wf, ts2) ← ff ts1 (.cons sl ε)
      let wt ← WorkP.mulTag tg wf; some ((ll, sf), wl.add wt, ts2))
    (fun {_ a} _ l _ mk fp ts ε => do
      let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
      let ((ll, sl), wl, ts1) ← evalExprRec litNat l ts0 ε
      let (_, wp, ts2) ← fp ts1 (.cons sl ε)
      let (sm, wm, ts3) ← evalExprRec litNat mk ts2 (.cons sl ε)
      if rLe a sm sl then let wt ← WorkP.mulTag tg (wp.add wm); some ((BoolAbs.top, (ll, sl)), wl.add wt, ts3)
      else
        let sj := rJoin a sl sm
        let (_, wp2, _) ← fp ts1 (.cons sj ε)
        let (sm2, wm2, _) ← evalExprRec litNat mk ts2 (.cons sj ε)
        if rLe a sm2 sj then let wt ← WorkP.mulTag tg (wp2.add wm2); some ((BoolAbs.top, (ll, sj)), wl.add wt, ts3)
        else none)
    (fun {_ _ u} _ l z _ ff ts ε => do
      let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
      let ((_, sl), wl, ts1) ← evalExprRec litNat l ts0 ε
      let (sz, wz, ts2) ← evalExprRec litNat z ts1 ε
      let (sf1, wf1, ts3) ← ff ts2 (.cons sl (.cons sz ε))
      if rLe u sf1 sz then let wt ← WorkP.mulTag tg wf1; some (sz, (wl.add wz).add wt, ts3)
      else
        let inv0 := rJoin u sz sf1
        let (sf2, wf2, _) ← ff ts2 (.cons sl (.cons inv0 ε))
        if rLe u sf2 inv0 then let wt ← WorkP.mulTag tg wf2; some (inv0, (wl.add wz).add wt, ts3)
        else if rEnvNoI (.cons sl ε) then
          let invI := rBumpI 2 u inv0
          let (sf3, wf3, _) ← ff ts2 (.cons sl (.cons invI ε))
          if rLeStep u sf3 invI then
            let wt ← WorkP.mulTag tg wf3; some (rCollapseI tg u invI, (wl.add wz).add wt, ts3)
          else none
        else none)
    Γ t c

private noncomputable abbrev evalCompRecF {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T)
    (H : RIfHooks I) (litNat : Bool) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ts : List FuelTag) (ε : REnv Γ) (c : Comp pqAtomicOps I Γ t) :=
  evalCompRec I H litNat c ts ε

private theorem evalCompRec_query {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T)
    (H : RIfHooks I) (litNat : Bool) {Γ : List (Ty pqAtomicSig)}
    (g : I.Tag) (e : Expr pqAtomicOps Γ (I.dom g)) (ts : List FuelTag) (ε : REnv Γ) :
    evalCompRecF I H litNat ts ε (.query g e) =
      (do let (se, we, ts1) ← evalExprRecF litNat ts ε e
          let (so, wq) ← H.qryEval g se
          some (so, we.add wq, ts1)) := rfl

private theorem evalCompR_eq_rec {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T)
    (H : RIfHooks I) (litNat : Bool) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I Γ t) (ts : List FuelTag) (ε : REnv Γ) :
    evalCompR I H litNat ts ε c = evalCompRec I H litNat c ts ε := by
  induction c generalizing ts with
  | ret e => exact evalExprR_eq_rec litNat e ts ε
  | sample _ e => exact opt_bind_congr (evalExprR_eq_rec litNat e ts ε) fun _ => rfl
  | query _ e => exact opt_bind_congr (evalExprR_eq_rec litNat e ts ε) fun _ => rfl
  | bind _ _ ihc ihk => exact opt_bind_congr (ihc ts ε) fun ⟨sc, _, ts1⟩ => opt_bind_congr (ihk ts1 (.cons sc ε)) fun _ => rfl
  | ite b _ _ ihc ihd =>
      exact opt_bind_congr (evalExprR_eq_rec litNat b ts ε) fun ⟨sb, _, ts1⟩ =>
        opt_bind_congr (ihc ts1 ε) fun ⟨_, _, ts2⟩ =>
          opt_bind_congr (ihd ts2 ε) fun _ => by cases sb <;> simp only [rBot_eq, rJoin_eq]
  | caseOpt e _ _ ihn ihs =>
      exact opt_bind_congr (evalExprR_eq_rec litNat e ts ε) fun ⟨⟨tg, ae⟩, _, ts1⟩ =>
        opt_bind_congr (ihn ts1 ε) fun ⟨_, _, ts2⟩ =>
          opt_bind_congr (ihs ts2 (.cons ae ε)) fun _ => by cases tg <;> simp only [rBot_eq, rJoin_eq]
  | caseSum e _ _ ihl ihr =>
      exact opt_bind_congr (evalExprR_eq_rec litNat e ts ε) fun ⟨⟨tg, al, ar⟩, _, ts1⟩ =>
        opt_bind_congr (ihl ts1 (.cons al ε)) fun ⟨_, _, ts2⟩ =>
          opt_bind_congr (ihr ts2 (.cons ar ε)) fun _ => by cases tg <;> simp only [rBot_eq, rJoin_eq]
  | iter _ e _ ihb =>
      exact opt_bind_congr rfl fun ⟨_, ts0⟩ =>
        opt_bind_congr (evalExprR_eq_rec litNat e ts0 ε) fun ⟨se, _, ts1⟩ =>
          opt_bind_congr (ihb ts1 (.cons se ε)) fun ⟨sb1, _, _⟩ => by
            simp only [rLe_eq, rJoin_eq, rEnvNoI_eq, rBumpI_eq, rLeStep_eq, rCollapseI_eq]
            split
            · rfl
            · exact opt_bind_congr (ihb ts1 (.cons (rJoin _ se sb1) ε)) fun _ => by
                split
                · rfl
                · split
                  · exact opt_bind_congr (ihb ts1 (.cons (rBumpI 2 _ (rJoin _ se sb1)) ε)) fun _ => rfl
                  · rfl
  | findM _ l _ ihp | anyM _ l _ ihp | mapM _ l _ ihp =>
      exact opt_bind_congr rfl fun ⟨_, ts0⟩ =>
        opt_bind_congr (evalExprR_eq_rec litNat l ts0 ε) fun ⟨⟨_, sl⟩, _, ts1⟩ =>
          opt_bind_congr (ihp ts1 (.cons sl ε)) fun _ => rfl
  | consumeFirstM _ l _ mk ihp =>
      exact opt_bind_congr rfl fun ⟨_, ts0⟩ =>
        opt_bind_congr (evalExprR_eq_rec litNat l ts0 ε) fun ⟨⟨_, sl⟩, _, ts1⟩ =>
          opt_bind_congr (ihp ts1 (.cons sl ε)) fun ⟨_, _, ts2⟩ =>
            opt_bind_congr (evalExprR_eq_rec litNat mk ts2 (.cons sl ε)) fun ⟨sm, _, _⟩ => by
              simp only [rLe_eq, rJoin_eq]
              split
              · rfl
              · exact opt_bind_congr (ihp ts1 (.cons (rJoin _ sl sm) ε)) fun _ =>
                  opt_bind_congr (evalExprR_eq_rec litNat mk ts2 (.cons (rJoin _ sl sm) ε)) fun _ => rfl
  | foldM _ l z _ ihf =>
      exact opt_bind_congr rfl fun ⟨_, ts0⟩ =>
        opt_bind_congr (evalExprR_eq_rec litNat l ts0 ε) fun ⟨⟨_, sl⟩, _, ts1⟩ =>
          opt_bind_congr (evalExprR_eq_rec litNat z ts1 ε) fun ⟨sz, _, ts2⟩ =>
            opt_bind_congr (ihf ts2 (.cons sl (.cons sz ε))) fun ⟨sf1, _, _⟩ => by
              simp only [rLe_eq, rJoin_eq, rEnvNoI_eq, rBumpI_eq, rLeStep_eq, rCollapseI_eq]
              split
              · rfl
              · exact opt_bind_congr (ihf ts2 (.cons sl (.cons (rJoin _ sz sf1) ε))) fun _ => by
                  split
                  · rfl
                  · split
                    · exact opt_bind_congr (ihf ts2 (.cons sl (.cons (rBumpI 2 _ (rJoin _ sz sf1)) ε))) fun _ => rfl
                    · rfl

private noncomputable def legExprLoopCaps {Γ : List PT} {t : PT} (e : Expr pqxdhOps Γ t) : List ℕ :=
  @Expr.rec _root_.SignalPqxdh.LegacyCosted.pqSig pqxdhOps (fun _ _ _ => List ℕ)
    (fun _ => []) [] (fun _ => []) (fun _ => [])
    (fun _ _ ra rb => ra ++ rb) (fun _ _ ra rb => ra ++ rb)
    (fun _ _ ra => ra) (fun _ _ ra => ra) (fun _ _ ra => ra)
    (fun _ _ ra rb => ra ++ rb) (fun _ _ ra rb => ra ++ rb)
    (fun _ ra => ra) (fun _ _ ra rb => ra ++ rb)
    (fun _ _ _ rc ra rb => rc ++ ra ++ rb)
    (fun _ _ ra rb => ra ++ rb) (fun _ ra => ra) (fun _ ra => ra)
    (fun _ ra => ra) (fun _ ra => ra) [] (fun _ ra => ra)
    (fun _ _ _ re rn rs => re ++ rn ++ rs) (fun _ _ _ re rl rr => re ++ rl ++ rr)
    (fun _ _ ra rb => ra ++ rb) (fun _ _ ra => ra)
    [] (fun _ _ rx rl => rx ++ rl) (fun _ rl => rl) (fun _ _ rn rl => rn ++ rl)
    (fun K _ _ ra rb => K :: (ra ++ rb))
    (fun K _ _ rl rp => K :: (rl ++ rp)) (fun K _ _ rl rp => K :: (rl ++ rp))
    (fun K _ _ rl rf => K :: (rl ++ rf)) (fun K _ _ _ rl rz rf => K :: (rl ++ rz ++ rf))
    (fun _ ra => ra) (fun _ _ rm ri => rm ++ ri) (fun _ _ _ rm ri rv => rm ++ ri ++ rv)
    Γ t e

private theorem exprLoopCaps_mapExpr {Γ : List PT} {t : PT} (e : Expr pqxdhOps Γ t) :
    PqAuthRegimeExpr.exprLoopCaps (mapExpr e) = legExprLoopCaps e := by
  induction e with
  | op o _ iha => rcases o with o | o <;> cases o <;> exact iha
  | _ => simp [mapExpr, PqAuthRegimeExpr.exprLoopCaps, legExprLoopCaps, *]

private noncomputable def legCompLoopCaps {ι : Type} {T : OracleSpec ι}
    (I : Iface _root_.SignalPqxdh.LegacyCosted.pqSig T) {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps I Γ t) : List ℕ :=
  @Comp.rec _root_.SignalPqxdh.LegacyCosted.pqSig ι T pqxdhOps I (fun _ _ _ => List ℕ)
    (fun e => legExprLoopCaps e)
    (fun _ _ rc rk => rc ++ rk) (fun b _ _ rc rd => legExprLoopCaps b ++ rc ++ rd)
    (fun e _ _ rn rs => legExprLoopCaps e ++ rn ++ rs) (fun e _ _ rl rr => legExprLoopCaps e ++ rl ++ rr)
    (fun _ _ => []) (fun _ e => legExprLoopCaps e)
    (fun K e _ rb => K :: (legExprLoopCaps e ++ rb)) (fun K l _ rp => K :: (legExprLoopCaps l ++ rp))
    (fun K l _ rp => K :: (legExprLoopCaps l ++ rp)) (fun K l _ rf => K :: (legExprLoopCaps l ++ rf))
    (fun K l _ mk rp => K :: (legExprLoopCaps l ++ rp ++ legExprLoopCaps mk))
    (fun K l z _ rf => K :: (legExprLoopCaps l ++ legExprLoopCaps z ++ rf))
    Γ t c

private theorem compLoopCaps_mapComp_tlAuthPrim {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps primI0 Γ t) :
    compLoopCaps pqAuthPrimIface (mapComp tlAuthPrim c) = legCompLoopCaps primI0 c := by
  induction c with
  | ret e => exact exprLoopCaps_mapExpr e
  | sample s _ => cases s <;> krfl
  | query g e => cases g <;> exact exprLoopCaps_mapExpr e
  | bind _ _ ihc ihk => simp only [mapComp, compLoopCaps, legCompLoopCaps, ihc, ihk]
  | ite _ _ _ ihc ihd | caseOpt _ _ _ ihc ihd | caseSum _ _ _ ihc ihd =>
      simp only [mapComp, compLoopCaps, legCompLoopCaps, exprLoopCaps_mapExpr, ihc, ihd]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih
  | foldM _ _ _ _ ih =>
      simp only [mapComp, compLoopCaps, legCompLoopCaps, exprLoopCaps_mapExpr, ih]

private noncomputable def legExprLitsLeB (B : ℕ) {Γ : List PT} {t : PT}
    (e : Expr pqxdhOps Γ t) : Bool :=
  @Expr.rec _root_.SignalPqxdh.LegacyCosted.pqSig pqxdhOps (fun _ _ _ => Bool)
    (fun _ => true) true (fun _ => true) (fun n => decide (n ≤ B))
    (fun _ _ ra rb => ra && rb) (fun _ _ ra rb => ra && rb)
    (fun k _ ra => decide (k ≤ 1024) && ra) (fun k _ ra => decide (k ≤ B) && ra)
    (fun k _ ra => decide (k ≤ B) && ra) (fun _ _ ra rb => ra && rb)
    (fun _ _ ra rb => ra && rb) (fun _ ra => ra) (fun _ _ ra rb => ra && rb)
    (fun _ _ _ rc ra rb => rc && ra && rb) (fun _ _ ra rb => ra && rb)
    (fun _ ra => ra) (fun _ ra => ra) (fun _ ra => ra) (fun _ ra => ra)
    true (fun _ ra => ra) (fun _ _ _ re rn rs => re && rn && rs)
    (fun _ _ _ re rl rr => re && rl && rr) (fun _ _ ra rb => ra && rb)
    (fun _ _ ra => ra) true (fun _ _ rx rl => rx && rl) (fun _ rl => rl)
    (fun _ _ rn rl => rn && rl) (fun _ _ _ ra rb => ra && rb)
    (fun _ _ _ rl rp => rl && rp) (fun _ _ _ rl rp => rl && rp)
    (fun _ _ _ rl rf => rl && rf) (fun _ _ _ _ rl rz rf => rl && rz && rf)
    (fun _ ra => ra) (fun _ _ rm ri => rm && ri) (fun _ _ _ rm ri rv => rm && ri && rv)
    Γ t e

private theorem exprLitsLeB_mapExpr (B : ℕ) {Γ : List PT} {t : PT} (e : Expr pqxdhOps Γ t) :
    PqAuthRegimeArms.exprLitsLeB B (mapExpr e) = legExprLitsLeB B e := by
  induction e with
  | op o _ iha => rcases o with o | o <;> cases o <;> exact iha
  | _ => simp [mapExpr, PqAuthRegimeArms.exprLitsLeB, legExprLitsLeB, *]

private def legSampLitsLeB (B : ℕ) : _root_.SignalPqxdh.LegacyCosted.PSamp → Bool
  | .index k => decide (k ≤ B)
  | _ => true

private noncomputable def legCompLitsLeB {ι : Type} {T : OracleSpec ι}
    {I : Iface _root_.SignalPqxdh.LegacyCosted.pqSig T}
    (hsmp : I.smp = _root_.SignalPqxdh.LegacyCosted.pqSamplers) (B : ℕ)
    {Γ : List PT} {t : PT} (c : Comp pqxdhOps I Γ t) : Bool :=
  @Comp.rec _root_.SignalPqxdh.LegacyCosted.pqSig ι T pqxdhOps I (fun _ _ _ => Bool)
    (fun e => legExprLitsLeB B e)
    (fun _ _ rc rk => rc && rk)
    (fun b _ _ rc rd => legExprLitsLeB B b && rc && rd)
    (fun e _ _ rn rs => legExprLitsLeB B e && rn && rs)
    (fun e _ _ rl rr => legExprLitsLeB B e && rl && rr)
    (fun s _ => legSampLitsLeB B (castLegacySamp hsmp s))
    (fun _ e => legExprLitsLeB B e)
    (fun _ e _ rb => legExprLitsLeB B e && rb) (fun _ l _ rp => legExprLitsLeB B l && rp)
    (fun _ l _ rp => legExprLitsLeB B l && rp) (fun _ l _ rf => legExprLitsLeB B l && rf)
    (fun _ l _ mk rp => legExprLitsLeB B l && rp && legExprLitsLeB B mk)
    (fun _ l z _ rf => legExprLitsLeB B l && legExprLitsLeB B z && rf)
    Γ t c

private theorem compLitsLeBI_mapComp_tlAuthPrim (B : ℕ) {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps primI0 Γ t) :
    compLitsLeBI pqAuthPrimIface rfl B (mapComp tlAuthPrim c) = legCompLitsLeB rfl B c := by
  induction c with
  | ret e => exact exprLitsLeB_mapExpr B e
  | sample s _ =>
      change compLitsLeBI pqAuthPrimIface rfl B (mapSamp aiAuthPrim s) = legSampLitsLeB B s
      cases s <;> simp [mapSamp, aop, compLitsLeBI, PqAuthRegimeArms.exprLitsLeB, legSampLitsLeB, Expr.v0, Expr.v1, Expr.v2]
  | query g e => cases g <;> exact exprLitsLeB_mapExpr B e
  | bind _ _ ihc ihk => simp only [mapComp, compLitsLeBI, legCompLitsLeB, ihc, ihk]
  | ite _ _ _ ihc ihd | caseOpt _ _ _ ihc ihd | caseSum _ _ _ ihc ihd =>
      simp only [mapComp, compLitsLeBI, legCompLitsLeB, exprLitsLeB_mapExpr, ihc, ihd]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih
  | foldM _ _ _ _ ih =>
      simp only [mapComp, compLitsLeBI, legCompLitsLeB, exprLitsLeB_mapExpr, ih]

@[reducible] private noncomputable def LShp (t : PT) : Type :=
  @Ty.rec _root_.SignalPqxdh.LegacyCosted.pqSig (fun _ => Type)
    (fun s => match s with | .bytes _ => LinB | .u32 => Unit)
    Unit BoolAbs NatB (fun _ r => OptTag × r) (fun _ _ r1 r2 => r1 × r2)
    (fun _ _ r1 r2 => SumTag × r1 × r2) (fun _ r => NatB × r) (fun _ r => r) t

private noncomputable def lToR (t : PT) : LShp t → RShp (embedTy t) :=
  @Ty.rec _root_.SignalPqxdh.LegacyCosted.pqSig (fun t => LShp t → RShp (embedTy t))
    (fun s => match s with | .bytes _ => id | .u32 => id) id id id
    (fun _ r a => (a.1, r a.2)) (fun _ _ r1 r2 a => (r1 a.1, r2 a.2))
    (fun _ _ r1 r2 a => (a.1, r1 a.2.1, r2 a.2.2)) (fun _ r a => (a.1, r a.2)) (fun _ r => r) t

private noncomputable def lOfR (t : PT) : RShp (embedTy t) → LShp t :=
  @Ty.rec _root_.SignalPqxdh.LegacyCosted.pqSig (fun t => RShp (embedTy t) → LShp t)
    (fun s => match s with | .bytes _ => id | .u32 => id) id id id
    (fun _ r a => (a.1, r a.2)) (fun _ _ r1 r2 a => (r1 a.1, r2 a.2))
    (fun _ _ r1 r2 a => (a.1, r1 a.2.1, r2 a.2.2)) (fun _ r a => (a.1, r a.2)) (fun _ r => r) t

private noncomputable def lBot (t : PT) : LShp t :=
  @Ty.rec _root_.SignalPqxdh.LegacyCosted.pqSig LShp
    (fun s => match s with | .bytes _ => LinB.const 0 | .u32 => ()) () BoolAbs.bot (NatB.const 0)
    (fun _ r => (OptTag.bot, r)) (fun _ _ r1 r2 => (r1, r2))
    (fun _ _ r1 r2 => (SumTag.bot, r1, r2)) (fun _ r => (NatB.const 0, r)) (fun _ r => r) t

private noncomputable def lJoin (t : PT) : LShp t → LShp t → LShp t :=
  @Ty.rec _root_.SignalPqxdh.LegacyCosted.pqSig (fun t => LShp t → LShp t → LShp t)
    (fun s => match s with | .bytes _ => LinB.join | .u32 => fun _ _ => ())
    (fun _ _ => ()) BoolAbs.join NatB.join
    (fun _ r a b => (OptTag.join a.1 b.1, r a.2 b.2))
    (fun _ _ r1 r2 a b => (r1 a.1 b.1, r2 a.2 b.2))
    (fun _ _ r1 r2 a b => (SumTag.join a.1 b.1, r1 a.2.1 b.2.1, r2 a.2.2 b.2.2))
    (fun _ r a b => (NatB.join a.1 b.1, r a.2 b.2)) (fun _ r => r) t

private noncomputable def lLe (t : PT) : LShp t → LShp t → Bool :=
  @Ty.rec _root_.SignalPqxdh.LegacyCosted.pqSig (fun t => LShp t → LShp t → Bool)
    (fun s => match s with | .bytes _ => LinB.le | .u32 => fun _ _ => true)
    (fun _ _ => true) PqAuthRegimeDomain.boolLeB NatB.le
    (fun _ r a b => PqAuthRegimeDomain.optLeB a.1 b.1 && r a.2 b.2)
    (fun _ _ r1 r2 a b => r1 a.1 b.1 && r2 a.2 b.2)
    (fun _ _ r1 r2 a b => PqAuthRegimeDomain.sumLeB a.1 b.1 && r1 a.2.1 b.2.1 && r2 a.2.2 b.2.2)
    (fun _ r a b => NatB.le a.1 b.1 && r a.2 b.2) (fun _ r => r) t

private noncomputable def lLeStep (t : PT) : LShp t → LShp t → Bool :=
  @Ty.rec _root_.SignalPqxdh.LegacyCosted.pqSig (fun t => LShp t → LShp t → Bool)
    (fun s => match s with | .bytes _ => LinB.le | .u32 => fun _ _ => true)
    (fun _ _ => true) PqAuthRegimeDomain.boolLeB NatB.leStep
    (fun _ r a b => PqAuthRegimeDomain.optLeB a.1 b.1 && r a.2 b.2)
    (fun _ _ r1 r2 a b => r1 a.1 b.1 && r2 a.2 b.2)
    (fun _ _ r1 r2 a b => PqAuthRegimeDomain.sumLeB a.1 b.1 && r1 a.2.1 b.2.1 && r2 a.2.2 b.2.2)
    (fun _ r a b => NatB.leStep a.1 b.1 && r a.2 b.2) (fun _ r => r) t

private noncomputable def lBumpI (d : ℕ) (t : PT) : LShp t → LShp t :=
  @Ty.rec _root_.SignalPqxdh.LegacyCosted.pqSig (fun t => LShp t → LShp t)
    (fun s => match s with | .bytes _ => id | .u32 => id) id id (NatB.bumpI d)
    (fun _ r a => (a.1, r a.2)) (fun _ _ r1 r2 a => (r1 a.1, r2 a.2))
    (fun _ _ r1 r2 a => (a.1, r1 a.2.1, r2 a.2.2)) (fun _ r a => (NatB.bumpI d a.1, r a.2))
    (fun _ r => r) t

private noncomputable def lBumpDiff (t : PT) : LShp t → LShp t → LShp t :=
  @Ty.rec _root_.SignalPqxdh.LegacyCosted.pqSig (fun t => LShp t → LShp t → LShp t)
    (fun s => match s with | .bytes _ => fun _ a => a | .u32 => fun _ _ => ())
    (fun _ _ => ()) (fun _ b => b) NatB.bumpDiff
    (fun _ r s a => (a.1, r s.2 a.2)) (fun _ _ r1 r2 s a => (r1 s.1 a.1, r2 s.2 a.2))
    (fun _ _ r1 r2 s a => (a.1, r1 s.2.1 a.2.1, r2 s.2.2 a.2.2))
    (fun _ r s a => (NatB.bumpDiff s.1 a.1, r s.2 a.2)) (fun _ r => r) t

private noncomputable def lCollapseI (tag : FuelTag) (t : PT) : LShp t → LShp t :=
  @Ty.rec _root_.SignalPqxdh.LegacyCosted.pqSig (fun t => LShp t → LShp t)
    (fun s => match s with | .bytes _ => id | .u32 => id) id id (FuelTag.collapseI tag)
    (fun _ r a => (a.1, r a.2)) (fun _ _ r1 r2 a => (r1 a.1, r2 a.2))
    (fun _ _ r1 r2 a => (a.1, r1 a.2.1, r2 a.2.2)) (fun _ r a => (FuelTag.collapseI tag a.1, r a.2))
    (fun _ r => r) t

private theorem lToR_ofR (t : PT) (x : RShp (embedTy t)) : lToR t (lOfR t x) = x := by
  induction t with
  | base s => cases s <;> rfl
  | unit | bool | nat => rfl
  | opt _ ih => exact Prod.ext rfl (ih x.2)
  | prod _ _ ih1 ih2 => exact Prod.ext (ih1 x.1) (ih2 x.2)
  | sum _ _ ih1 ih2 => exact Prod.ext rfl (Prod.ext (ih1 x.2.1) (ih2 x.2.2))
  | list _ ih => exact Prod.ext rfl (ih x.2)
  | tbl _ ih => exact ih x

private theorem lToR_bot (t : PT) : lToR t (lBot t) = rBot (embedTy t) := by
  rw [← rBot_eq]; induction t with
  | base s => cases s <;> rfl
  | unit | bool | nat => rfl
  | opt _ ih => exact Prod.ext rfl ih
  | prod _ _ ih1 ih2 => exact Prod.ext ih1 ih2
  | sum _ _ ih1 ih2 => exact Prod.ext rfl (Prod.ext ih1 ih2)
  | list _ ih => exact Prod.ext rfl ih
  | tbl _ ih => exact ih

private theorem lToR_join (t : PT) (a b : LShp t) :
    lToR t (lJoin t a b) = rJoin (embedTy t) (lToR t a) (lToR t b) := by
  rw [← rJoin_eq]; induction t with
  | base s => cases s <;> rfl
  | unit | bool | nat => rfl
  | opt _ ih => exact Prod.ext rfl (ih a.2 b.2)
  | prod _ _ ih1 ih2 => exact Prod.ext (ih1 a.1 b.1) (ih2 a.2 b.2)
  | sum _ _ ih1 ih2 => exact Prod.ext rfl (Prod.ext (ih1 a.2.1 b.2.1) (ih2 a.2.2 b.2.2))
  | list _ ih => exact Prod.ext rfl (ih a.2 b.2)
  | tbl _ ih => exact ih a b

private theorem lLe_toR (t : PT) (a b : LShp t) :
    rLe (embedTy t) (lToR t a) (lToR t b) = lLe t a b := by
  rw [← rLe_eq]; induction t with
  | base s => cases s <;> rfl
  | unit | bool | nat => rfl
  | opt _ ih => exact congrArg (PqAuthRegimeDomain.optLeB a.1 b.1 && ·) (ih a.2 b.2)
  | prod _ _ ih1 ih2 => exact congrArg₂ (· && ·) (ih1 a.1 b.1) (ih2 a.2 b.2)
  | sum _ _ ih1 ih2 =>
      exact congrArg₂ (· && ·)
        (congrArg (PqAuthRegimeDomain.sumLeB a.1 b.1 && ·) (ih1 a.2.1 b.2.1)) (ih2 a.2.2 b.2.2)
  | list _ ih => exact congrArg (NatB.le a.1 b.1 && ·) (ih a.2 b.2)
  | tbl _ ih => exact ih a b

private theorem lLe_toR_ofR (t : PT) (a : LShp t) (b : RShp (embedTy t)) :
    RShp.le (embedTy t) (lToR t a) b = lLe t a (lOfR t b) := by
  rw [rLe_eq]; conv_lhs => rw [← lToR_ofR t b]
  exact lLe_toR t a (lOfR t b)

private theorem lLeStep_toR (t : PT) (a b : LShp t) :
    rLeStep (embedTy t) (lToR t a) (lToR t b) = lLeStep t a b := by
  rw [← rLeStep_eq]; induction t with
  | base s => cases s <;> rfl
  | unit | bool | nat => rfl
  | opt _ ih => exact congrArg (PqAuthRegimeDomain.optLeB a.1 b.1 && ·) (ih a.2 b.2)
  | prod _ _ ih1 ih2 => exact congrArg₂ (· && ·) (ih1 a.1 b.1) (ih2 a.2 b.2)
  | sum _ _ ih1 ih2 =>
      exact congrArg₂ (· && ·)
        (congrArg (PqAuthRegimeDomain.sumLeB a.1 b.1 && ·) (ih1 a.2.1 b.2.1)) (ih2 a.2.2 b.2.2)
  | list _ ih => exact congrArg (NatB.leStep a.1 b.1 && ·) (ih a.2 b.2)
  | tbl _ ih => exact ih a b

private theorem lToR_bumpI (d : ℕ) (t : PT) (a : LShp t) :
    lToR t (lBumpI d t a) = rBumpI d (embedTy t) (lToR t a) := by
  rw [← rBumpI_eq]; induction t with
  | base s => cases s <;> rfl
  | unit | bool | nat => rfl
  | opt _ ih => exact Prod.ext rfl (ih a.2)
  | prod _ _ ih1 ih2 => exact Prod.ext (ih1 a.1) (ih2 a.2)
  | sum _ _ ih1 ih2 => exact Prod.ext rfl (Prod.ext (ih1 a.2.1) (ih2 a.2.2))
  | list _ ih => exact Prod.ext rfl (ih a.2)
  | tbl _ ih => exact ih a

private theorem lToR_bumpDiff (t : PT) (s a : LShp t) :
    lToR t (lBumpDiff t s a) = rBumpDiff (embedTy t) (lToR t s) (lToR t a) := by
  rw [← rBumpDiff_eq]; induction t with
  | base s' => cases s' <;> rfl
  | unit | bool | nat => rfl
  | opt _ ih => exact Prod.ext rfl (ih s.2 a.2)
  | prod _ _ ih1 ih2 => exact Prod.ext (ih1 s.1 a.1) (ih2 s.2 a.2)
  | sum _ _ ih1 ih2 => exact Prod.ext rfl (Prod.ext (ih1 s.2.1 a.2.1) (ih2 s.2.2 a.2.2))
  | list _ ih => exact Prod.ext rfl (ih s.2 a.2)
  | tbl _ ih => exact ih s a

private theorem lToR_collapseI (tag : FuelTag) (t : PT) (a : LShp t) :
    lToR t (lCollapseI tag t a) = rCollapseI tag (embedTy t) (lToR t a) := by
  rw [← rCollapseI_eq]; induction t with
  | base s => cases s <;> rfl
  | unit | bool | nat => rfl
  | opt _ ih => exact Prod.ext rfl (ih a.2)
  | prod _ _ ih1 ih2 => exact Prod.ext (ih1 a.1) (ih2 a.2)
  | sum _ _ ih1 ih2 => exact Prod.ext rfl (Prod.ext (ih1 a.2.1) (ih2 a.2.2))
  | list _ ih => exact Prod.ext rfl (ih a.2)
  | tbl _ ih => exact ih a

private inductive LEnv : List PT → Type
  | nil : LEnv []
  | cons {t Γ} : LShp t → LEnv Γ → LEnv (t :: Γ)

private noncomputable def lEnvGet {Γ : List PT} {t : PT} (ε : LEnv Γ) (v : Var Γ t) : LShp t :=
  @Var.rec _root_.SignalPqxdh.LegacyCosted.pqSig (fun Γ t _ => LEnv Γ → LShp t)
    (fun {_ _} ε => match ε with | .cons a _ => a)
    (fun {_ _ _} _ ih ε => match ε with | .cons _ ε' => ih ε') Γ t v ε

private noncomputable def lEnvNoI {Γ : List PT} (ε : LEnv Γ) : Bool :=
  @LEnv.rec (fun _ _ => Bool) true
    (fun {t _} a _ ih => lLe t a (lCollapseI (.const 0) t a) && ih) Γ ε

private noncomputable def lEnvToR : ∀ {Γ : List PT}, LEnv Γ → REnv (embedCtx Γ)
  | _, .nil => .nil
  | _, .cons a ε => .cons (lToR _ a) (lEnvToR ε)

private theorem lEnvGet_toR {Γ : List PT} {t : PT} (ε : LEnv Γ) (v : Var Γ t) :
    rEnvGet (lEnvToR ε) (embedVar v) = lToR t (lEnvGet ε v) := by
  rw [← rEnvGet_eq]; induction v with
  | zero => cases ε; rfl
  | succ _ ih => cases ε; exact ih _

private theorem lEnvNoI_toR {Γ : List PT} (ε : LEnv Γ) :
    rEnvNoI (lEnvToR ε) = lEnvNoI ε := by
  rw [← rEnvNoI_eq]; induction ε with
  | nil => rfl
  | cons a ε ih => simp only [lEnvToR, REnv.noI, lEnvNoI, ih, rLe_eq, rCollapseI_eq, ← lToR_collapseI, lLe_toR]

private noncomputable def legOpEval :
    (o : pqxdhOps.Op) → LShp (pqxdhOps.dom o) → Option (LShp (pqxdhOps.cod o) × WorkP)
  | .inl (.lit w v), a => PqAuthRegimeDomain.pqOpEval (.pbytesLit w v) a
  | .inl (.cat m n), a => PqAuthRegimeDomain.pqOpEval (.pbytesCat m n) a
  | .inl (.cons b w), a => PqAuthRegimeDomain.pqOpEval (.pbytesCons b w) a
  | .inl (.widen w d), a => PqAuthRegimeDomain.pqOpEval (.pbytesWiden w d) a
  | .inl (.takeK w k), a => PqAuthRegimeDomain.pqOpEval (.pbytesTakeK w k) a
  | .inl (.take w), a => PqAuthRegimeDomain.pqOpEval (.pbytesTake w) a
  | .inl (.drop w), a => PqAuthRegimeDomain.pqOpEval (.pbytesDrop w) a
  | .inl (.len w), a => PqAuthRegimeDomain.pqOpEval (.pbytesLen w) a
  | .inl (.eq m n), a => PqAuthRegimeDomain.pqOpEval (.pbytesEq m n) a
  | .inl .varint, a => PqAuthRegimeDomain.pqOpEval .pbVarint a
  | .inr (.lit k), a => PqAuthRegimeDomain.pqOpEval (.pu32Lit k) a
  | .inr .ofNat, a => PqAuthRegimeDomain.pqOpEval .pu32OfNat a
  | .inr .toNat, a => PqAuthRegimeDomain.pqOpEval .pu32ToNat a
  | .inr .eq, a => PqAuthRegimeDomain.pqOpEval .pu32Eq a

private noncomputable def evalLegExprRec (litNat : Bool) {Γ : List PT} {t : PT}
    (e : Expr pqxdhOps Γ t) : List FuelTag → LEnv Γ → Option (LShp t × WorkP × List FuelTag) :=
  @Expr.rec _root_.SignalPqxdh.LegacyCosted.pqSig pqxdhOps
    (fun Γ t _ => List FuelTag → LEnv Γ → Option (LShp t × WorkP × List FuelTag))
    (fun v ts ε => some (lEnvGet ε v, WorkP.zero, ts))
    (fun ts _ => some ((), WorkP.zero, ts))
    (fun b ts _ => some (BoolAbs.ofBool b, WorkP.zero, ts))
    (fun k ts _ => some (if litNat then (if k ≤ 1024 then NatB.const k else NatB.ofN) else NatB.ofN, WorkP.zero, ts))
    (fun _ _ fa fb ts ε => do
      let (sa, wa, ts1) ← fa ts ε; let (sb, wb, ts2) ← fb ts1 ε
      let s := sa.add sb; if s.fitsOk then some (s, wa.add wb, ts2) else none)
    (fun _ _ fa fb ts ε => do
      let (sa, wa, ts1) ← fa ts ε; let (_, wb, ts2) ← fb ts1 ε; some (sa, wa.add wb, ts2))
    (fun _ _ fa ts ε => do
      let (sa, wa, ts1) ← fa ts ε; let s := sa.smul 1024; if s.fitsOk then some (s, wa, ts1) else none)
    (fun _ _ fa ts ε => fa ts ε) (fun _ _ fa ts ε => fa ts ε)
    (fun _ _ fa fb ts ε => do
      let (_, wa, ts1) ← fa ts ε; let (_, wb, ts2) ← fb ts1 ε; some (BoolAbs.top, wa.add wb, ts2))
    (fun _ _ fa fb ts ε => do
      let (_, wa, ts1) ← fa ts ε; let (_, wb, ts2) ← fb ts1 ε; some (BoolAbs.top, wa.add wb, ts2))
    (fun _ fa ts ε => do let (sa, wa, ts1) ← fa ts ε; some (BoolAbs.not sa, wa, ts1))
    (fun _ _ fa fb ts ε => do
      let (sa, wa, ts1) ← fa ts ε; let (sb, wb, ts2) ← fb ts1 ε; some (BoolAbs.and sa sb, wa.add wb, ts2))
    (fun {_ t} _ _ _ fc fa fb ts ε => do
      let (sc, wc, ts1) ← fc ts ε; let (sa, wa, ts2) ← fa ts1 ε; let (sb, wb, ts3) ← fb ts2 ε
      match sc with
      | BoolAbs.bot => some (lBot t, wc, ts3) | _ => some (lJoin t sa sb, wc.add (wa.join wb), ts3))
    (fun _ _ fa fb ts ε => do
      let (sa, wa, ts1) ← fa ts ε; let (sb, wb, ts2) ← fb ts1 ε; some ((sa, sb), wa.add wb, ts2))
    (fun _ fa ts ε => do let (sa, wa, ts1) ← fa ts ε; some (sa.1, wa, ts1))
    (fun _ fa ts ε => do let (sa, wa, ts1) ← fa ts ε; some (sa.2, wa, ts1))
    (fun {_ _ b} _ fa ts ε => do let (sa, wa, ts1) ← fa ts ε; some ((SumTag.inl, sa, lBot b), wa, ts1))
    (fun {_ a _} _ fa ts ε => do let (sa, wa, ts1) ← fa ts ε; some ((SumTag.inr, lBot a, sa), wa, ts1))
    (fun {_ a} ts _ => some ((OptTag.none, lBot a), WorkP.zero, ts))
    (fun _ fa ts ε => do let (sa, wa, ts1) ← fa ts ε; some ((OptTag.some, sa), wa, ts1))
    (fun {_ _ t} _ _ _ fe fn fs ts ε => do
      let ((tg, ae), we, ts1) ← fe ts ε; let (sn, wn, ts2) ← fn ts1 ε; let (ss, ws, ts3) ← fs ts2 (.cons ae ε)
      match tg with
      | .bot => some (lBot t, we, ts3) | .none => some (sn, we.add wn, ts3)
      | .some => some (ss, we.add ws, ts3) | .any => some (lJoin t sn ss, we.add (wn.join ws), ts3))
    (fun {_ _ _ t} _ _ _ fe fl fr ts ε => do
      let ((tg, al, ar), we, ts1) ← fe ts ε; let (sl, wl, ts2) ← fl ts1 (.cons al ε); let (sr, wr, ts3) ← fr ts2 (.cons ar ε)
      match tg with
      | .bot => some (lBot t, we, ts3) | .inl => some (sl, we.add wl, ts3)
      | .inr => some (sr, we.add wr, ts3) | .any => some (lJoin t sl sr, we.add (wl.join wr), ts3))
    (fun _ _ fa fb ts ε => do let (sa, wa, ts1) ← fa ts ε; let (sb, wb, ts2) ← fb ts1 (.cons sa ε); some (sb, wa.add wb, ts2))
    (fun o _ fa ts ε => do let (sa, wa, ts1) ← fa ts ε; let (s', wo) ← legOpEval o sa; some (s', wa.add wo, ts1))
    (fun {_ a} ts _ => some ((NatB.const 0, lBot a), WorkP.zero, ts))
    (fun {_ a} _ _ fx fl ts ε => do
      let (sx, wx, ts1) ← fx ts ε; let ((ll, sl), wl, ts2) ← fl ts1 ε
      let ll' := ll.add (NatB.const 1)
      if ll'.fitsOk then some ((ll', lJoin a sx sl), wx.add wl, ts2) else none)
    (fun _ fl ts ε => do let ((ll, _), wl, ts1) ← fl ts ε; some (ll, wl, ts1))
    (fun _ _ fn fl ts ε => do
      let (_, wn, ts1) ← fn ts ε; let ((ll, sl), wl, ts2) ← fl ts1 ε; some ((ll, sl), wn.add wl, ts2))
    (fun {_ a} _ _ _ fa fb ts ε => do
      let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
      let ((_, sa), wa, ts1) ← fa ts0 ε; let ((_, sb), wb, ts2) ← fb ts1 ε
      some ((tg.toNatB, lJoin a sa sb), wa.add wb, ts2))
    (fun _ _ _ fl fp ts ε => do
      let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
      let ((_, sl), wl, ts1) ← fl ts0 ε; let (_, wp, ts2) ← fp ts1 (.cons sl ε)
      let wt ← WorkP.mulTag tg wp; some ((OptTag.any, sl), wl.add wt, ts2))
    (fun _ _ _ fl fp ts ε => do
      let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
      let ((_, sl), wl, ts1) ← fl ts0 ε; let (_, wp, ts2) ← fp ts1 (.cons sl ε)
      let wt ← WorkP.mulTag tg wp; some (BoolAbs.top, wl.add wt, ts2))
    (fun _ _ _ fl ff ts ε => do
      let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
      let ((ll, sl), wl, ts1) ← fl ts0 ε; let (sf, wf, ts2) ← ff ts1 (.cons sl ε)
      let wt ← WorkP.mulTag tg wf; some ((ll, sf), wl.add wt, ts2))
    (fun {_ _ b} _ _ _ _ fl fz ff ts ε => do
      let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
      let ((_, sl), wl, ts1) ← fl ts0 ε; let (sz, wz, ts2) ← fz ts1 ε
      let (sf1, wf1, ts3) ← ff ts2 (.cons sl (.cons sz ε))
      if lLe b sf1 sz then let wt ← WorkP.mulTag tg wf1; some (sz, (wl.add wz).add wt, ts3)
      else
        let inv0 := lJoin b sz sf1
        let (sf2, wf2, _) ← ff ts2 (.cons sl (.cons inv0 ε))
        if lLe b sf2 inv0 then let wt ← WorkP.mulTag tg wf2; some (inv0, (wl.add wz).add wt, ts3)
        else if lEnvNoI (.cons sl ε) then
          let invI := lBumpDiff b sf2 inv0
          let (sf3, wf3, _) ← ff ts2 (.cons sl (.cons invI ε))
          if lLeStep b sf3 invI then
            let wt ← WorkP.mulTag tg wf3; some (lCollapseI tg b invI, (wl.add wz).add wt, ts3)
          else none
        else none)
    (fun _ fa ts ε => fa ts ε)
    (fun _ _ fm fi ts ε => do let (sm, wm, ts1) ← fm ts ε; let (_, wi, ts2) ← fi ts1 ε; some (sm, wm.add wi, ts2))
    (fun {_ t} _ _ _ fm fi fv ts ε => do
      let (sm, wm, ts1) ← fm ts ε; let (_, wi, ts2) ← fi ts1 ε; let (sv, wv, ts3) ← fv ts2 ε
      some (lJoin t sm sv, (wm.add wi).add wv, ts3))
    Γ t e

private theorem evalExprRec_op_step (litNat : Bool) {Γ : List (Ty pqAtomicSig)}
    (o : pqAtomicOps.Op) (a : Expr pqAtomicOps Γ (pqAtomicOps.dom o))
    (ts : List FuelTag) (ε : REnv Γ)
    (ra : Option (RShp (pqAtomicOps.dom o) × WorkP × List FuelTag))
    {g : RShp (pqAtomicOps.dom o) → RShp (pqAtomicOps.dom o)}
    {h : RShp (pqAtomicOps.cod o) → RShp (pqAtomicOps.cod o)}
    (hA : evalExprRecF litNat ts ε a = ra.map (fun (r : _ × WorkP × List FuelTag) => (g r.1, r.2)))
    (hg : ∀ x, g x = x) (hh : ∀ y, h y = y) :
    evalExprRecF litNat ts ε (.op o a) =
      (do let (sa, wa, ts1) ← ra
          let (s', wo) ← PqAuthRegimeDomain.pqOpEval o sa
          some (s', wa.add wo, ts1)).map (fun (r : _ × WorkP × List FuelTag) => (h r.1, r.2)) := by
  rw [evalExprRec_op, hA]
  rcases ra with _ | ⟨sa, wa, ts1⟩
  · rfl
  · exact op_step_eq (PqAuthRegimeDomain.pqOpEval o) g h hg hh sa wa ts1

private theorem evalExprRec_mapOpExpr (litNat : Bool) {Γ : List PT}
    (o : pqxdhOps.Op) (a : Expr pqxdhOps Γ (pqxdhOps.dom o)) (ts : List FuelTag) (ε : LEnv Γ)
    (hA : evalExprRecF litNat ts (lEnvToR ε) (mapExpr a) =
      (evalLegExprRec litNat a ts ε).map (fun (r : _ × WorkP × List FuelTag) => (lToR (pqxdhOps.dom o) r.1, r.2))) :
    evalExprRecF litNat ts (lEnvToR ε) (mapOpExpr o (mapExpr a)) =
      (do let (sa, wa, ts1) ← evalLegExprRec litNat a ts ε
          let (s', wo) ← legOpEval o sa
          some (s', wa.add wo, ts1)).map
        (fun (r : _ × WorkP × List FuelTag) => (lToR (pqxdhOps.cod o) r.1, r.2)) := by
  rcases o with o | o
  · cases o with
    | lit w v => refine evalExprRec_op_step litNat (.pbytesLit w v) (mapExpr a) ts (lEnvToR ε) (evalLegExprRec litNat a ts ε) hA ?_ ?_ <;> (intro _; rfl)
    | cat m n => refine evalExprRec_op_step litNat (.pbytesCat m n) (mapExpr a) ts (lEnvToR ε) (evalLegExprRec litNat a ts ε) hA ?_ ?_ <;> (intro _; rfl)
    | cons b w => refine evalExprRec_op_step litNat (.pbytesCons b w) (mapExpr a) ts (lEnvToR ε) (evalLegExprRec litNat a ts ε) hA ?_ ?_ <;> (intro _; rfl)
    | widen w d => refine evalExprRec_op_step litNat (.pbytesWiden w d) (mapExpr a) ts (lEnvToR ε) (evalLegExprRec litNat a ts ε) hA ?_ ?_ <;> (intro _; rfl)
    | takeK w k => refine evalExprRec_op_step litNat (.pbytesTakeK w k) (mapExpr a) ts (lEnvToR ε) (evalLegExprRec litNat a ts ε) hA ?_ ?_ <;> (intro _; rfl)
    | take w => refine evalExprRec_op_step litNat (.pbytesTake w) (mapExpr a) ts (lEnvToR ε) (evalLegExprRec litNat a ts ε) hA ?_ ?_ <;> (intro _; rfl)
    | drop w => refine evalExprRec_op_step litNat (.pbytesDrop w) (mapExpr a) ts (lEnvToR ε) (evalLegExprRec litNat a ts ε) hA ?_ ?_ <;> (intro _; rfl)
    | len w => refine evalExprRec_op_step litNat (.pbytesLen w) (mapExpr a) ts (lEnvToR ε) (evalLegExprRec litNat a ts ε) hA ?_ ?_ <;> (intro _; rfl)
    | eq m n => refine evalExprRec_op_step litNat (.pbytesEq m n) (mapExpr a) ts (lEnvToR ε) (evalLegExprRec litNat a ts ε) hA ?_ ?_ <;> (intro _; rfl)
    | varint => refine evalExprRec_op_step litNat .pbVarint (mapExpr a) ts (lEnvToR ε) (evalLegExprRec litNat a ts ε) hA ?_ ?_ <;> (intro _; rfl)
  · cases o with
    | lit k => refine evalExprRec_op_step litNat (.pu32Lit k) (mapExpr a) ts (lEnvToR ε) (evalLegExprRec litNat a ts ε) hA ?_ ?_ <;> (intro _; rfl)
    | ofNat => refine evalExprRec_op_step litNat .pu32OfNat (mapExpr a) ts (lEnvToR ε) (evalLegExprRec litNat a ts ε) hA ?_ ?_ <;> (intro _; rfl)
    | toNat => refine evalExprRec_op_step litNat .pu32ToNat (mapExpr a) ts (lEnvToR ε) (evalLegExprRec litNat a ts ε) hA ?_ ?_ <;> (intro _; rfl)
    | eq => refine evalExprRec_op_step litNat .pu32Eq (mapExpr a) ts (lEnvToR ε) (evalLegExprRec litNat a ts ε) hA ?_ ?_ <;> (intro _; rfl)

private theorem evalExprRec_mapExpr (litNat : Bool) {Γ : List PT} {t : PT}
    (e : Expr pqxdhOps Γ t) (ts : List FuelTag) (ε : LEnv Γ) :
    evalExprRecF litNat ts (lEnvToR ε) (mapExpr e) =
      (evalLegExprRec litNat e ts ε).map (fun (r : _ × WorkP × List FuelTag) => (lToR t r.1, r.2)) := by
  induction e generalizing ts with
  | var v => exact congrArg (fun x => some (x, WorkP.zero, ts)) (lEnvGet_toR ε v)
  | unit | bool _ | nat _ => rfl
  | none => exact congrArg (fun x => some ((OptTag.none, x), WorkP.zero, ts)) (lToR_bot _).symm
  | nil => exact congrArg (fun x => some ((NatB.const 0, x), WorkP.zero, ts)) (lToR_bot _).symm
  | divK _ _ iha | modK _ _ iha | tconst _ iha => exact iha ts ε
  | op o a iha => exact evalExprRec_mapOpExpr litNat o a ts ε (iha ts ε)
  | add _ _ iha ihb =>
      exact opt_bind_congr_map (iha ts ε) fun sa wa ts1 =>
        opt_bind_congr_map (ihb ts1 ε) fun sb wb ts2 => by
          have hIf : ∀ b : Bool, (if b = true then some (sa.add sb, wa.add wb, ts2) else none) =
              (if b = true then some (sa.add sb, wa.add wb, ts2) else none).map (fun (r : _ × WorkP × List FuelTag) => (lToR .nat r.1, r.2)) :=
            fun b => by cases b <;> rfl
          exact hIf (sa.add sb).fitsOk
  | mulK _ _ iha =>
      exact opt_bind_congr_map (iha ts ε) fun sa wa ts1 => by
        have hIf : ∀ b : Bool, (if b = true then some (sa.smul 1024, wa, ts1) else none) =
            (if b = true then some (sa.smul 1024, wa, ts1) else none).map (fun (r : _ × WorkP × List FuelTag) => (lToR .nat r.1, r.2)) :=
          fun b => by cases b <;> rfl
        exact hIf (sa.smul 1024).fitsOk
  | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb | pair _ _ iha ihb
  | take _ _ iha ihb | tget _ _ iha ihb =>
      exact opt_bind_congr_map (iha ts ε) fun _ _ ts1 => opt_bind_congr_map (ihb ts1 ε) fun _ _ _ => rfl
  | not _ iha | fst _ iha | snd _ iha | some _ iha | len _ iha =>
      exact opt_bind_congr_map (iha ts ε) fun _ _ _ => rfl
  | inl _ iha =>
      exact opt_bind_congr_map (iha ts ε) fun sa wa ts1 =>
        congrArg (fun x => some ((SumTag.inl, lToR _ sa, x), wa, ts1)) (lToR_bot _).symm
  | inr _ iha =>
      exact opt_bind_congr_map (iha ts ε) fun sa wa ts1 =>
        congrArg (fun x => some ((SumTag.inr, x, lToR _ sa), wa, ts1)) (lToR_bot _).symm
  | letE _ _ iha ihb =>
      exact opt_bind_congr_map (iha ts ε) fun sa _ ts1 => opt_bind_congr_map (ihb ts1 (.cons sa ε)) fun _ _ _ => rfl
  | ite _ _ _ ihc iha ihb =>
      exact opt_bind_congr_map (ihc ts ε) fun sc _ ts1 =>
        opt_bind_congr_map (iha ts1 ε) fun _ _ ts2 =>
          opt_bind_congr_map (ihb ts2 ε) fun _ _ _ => by
            dsimp only; rw [show lToR .bool sc = sc from rfl]
            cases sc <;> simp only [Option.map, lToR_bot, lToR_join]
  | caseOpt _ _ _ ihe ihn ihs =>
      exact opt_bind_congr_map (ihe ts ε) fun p _ ts1 => by
        rcases p with ⟨tg, ae⟩; dsimp only
        rw [show lToR (.opt _) (tg, ae) = (tg, lToR _ ae) from rfl]
        exact opt_bind_congr_map (ihn ts1 ε) fun _ _ ts2 =>
          opt_bind_congr_map (ihs ts2 (.cons ae ε)) fun _ _ _ => by
            dsimp only; cases tg <;> simp only [Option.map, lToR_bot, lToR_join]
  | caseSum _ _ _ ihe ihl ihr =>
      exact opt_bind_congr_map (ihe ts ε) fun p _ ts1 => by
        rcases p with ⟨tg, al, ar⟩; dsimp only
        rw [show lToR (.sum _ _) (tg, al, ar) = (tg, lToR _ al, lToR _ ar) from rfl]
        exact opt_bind_congr_map (ihl ts1 (.cons al ε)) fun _ _ ts2 =>
          opt_bind_congr_map (ihr ts2 (.cons ar ε)) fun _ _ _ => by
            dsimp only; cases tg <;> simp only [Option.map, lToR_bot, lToR_join]
  | cons x l ihx ihl =>
      change (do let (sx, wx, ts1) ← evalExprRecF litNat ts (lEnvToR ε) (mapExpr x)
                 let ((ll, sl), wl, ts2) ← evalExprRecF litNat ts1 (lEnvToR ε) (mapExpr l)
                 let ll' := ll.add (NatB.const 1)
                 if ll'.fitsOk then some ((ll', rJoin _ sx sl), wx.add wl, ts2) else none) =
             (do let (sx, wx, ts1) ← evalLegExprRec litNat x ts ε
                 let ((ll, sl), wl, ts2) ← evalLegExprRec litNat l ts1 ε
                 let ll' := ll.add (NatB.const 1)
                 if ll'.fitsOk then some ((ll', lJoin _ sx sl), wx.add wl, ts2) else none).map
               (fun (r : _ × WorkP × List FuelTag) => (lToR (.list _) r.1, r.2))
      exact opt_bind_congr_map (ihx ts ε) fun sx wx ts1 =>
        opt_bind_congr_map (ihl ts1 ε) fun p wl ts2 => by
          rcases p with ⟨ll, sl⟩; dsimp only
          rw [show lToR (.list _) (ll, sl) = (ll, lToR _ sl) from rfl]
          split
          · exact congrArg (fun y => some ((ll.add (NatB.const 1), y), wx.add wl, ts2)) (lToR_join _ sx sl).symm
          · rfl
  | appendL _ _ _ iha ihb =>
      refine opt_bind_congr_pop fun ⟨tg, ts0⟩ => ?_
      exact opt_bind_congr_map (iha ts0 ε) fun ⟨_, sa⟩ wa ts1 =>
        opt_bind_congr_map (ihb ts1 ε) fun ⟨_, sb⟩ wb ts2 =>
          congrArg (fun y => some ((tg.toNatB, y), wa.add wb, ts2)) (lToR_join _ sa sb).symm
  | findB _ _ _ ihl ihp =>
      refine opt_bind_congr_pop fun ⟨tg, ts0⟩ => ?_
      exact opt_bind_congr_map (ihl ts0 ε) fun ⟨_, sl⟩ wl ts1 =>
        opt_bind_congr_map (ihp ts1 (.cons sl ε)) fun _ wp ts2 => by dsimp only; cases WorkP.mulTag tg wp <;> rfl
  | anyB _ _ _ ihl ihp =>
      refine opt_bind_congr_pop fun ⟨tg, ts0⟩ => ?_
      exact opt_bind_congr_map (ihl ts0 ε) fun ⟨_, sl⟩ wl ts1 =>
        opt_bind_congr_map (ihp ts1 (.cons sl ε)) fun _ wp ts2 => by dsimp only; cases WorkP.mulTag tg wp <;> rfl
  | mapB _ _ _ ihl ihf =>
      refine opt_bind_congr_pop fun ⟨tg, ts0⟩ => ?_
      exact opt_bind_congr_map (ihl ts0 ε) fun ⟨_, sl⟩ wl ts1 =>
        opt_bind_congr_map (ihf ts1 (.cons sl ε)) fun _ wf ts2 => by dsimp only; cases WorkP.mulTag tg wf <;> rfl
  | foldrB _ _ _ _ ihl ihz ihf =>
      refine opt_bind_congr_pop fun ⟨tg, ts0⟩ => ?_
      exact opt_bind_congr_map (ihl ts0 ε) fun p wl ts1 => by
        rcases p with ⟨ll, sl⟩; dsimp only
        rw [show lToR (.list _) (ll, sl) = (ll, lToR _ sl) from rfl]
        exact opt_bind_congr_map (ihz ts1 ε) fun sz wz ts2 =>
          opt_bind_congr_map (ihf ts2 (.cons sl (.cons sz ε))) fun sf1 wf1 ts3 => by
            dsimp only; rw [lLe_toR]; split
            · cases WorkP.mulTag tg wf1 <;> rfl
            · rw [← lToR_join]
              exact opt_bind_congr_map (ihf ts2 (.cons sl (.cons (lJoin _ sz sf1) ε))) fun sf2 wf2 _ => by
                dsimp only; rw [lLe_toR]; split
                · cases WorkP.mulTag tg wf2 <;> rfl
                · have hnoI : rEnvNoI (.cons (lToR _ sl) (lEnvToR ε)) = lEnvNoI (.cons sl ε) := lEnvNoI_toR (.cons sl ε)
                  rw [hnoI]; split
                  · rw [← lToR_bumpDiff]
                    exact opt_bind_congr_map (ihf ts2 (.cons sl (.cons (lBumpDiff _ sf2 (lJoin _ sz sf1)) ε))) fun sf3 wf3 _ => by
                      dsimp only; rw [lLeStep_toR]; split
                      · cases WorkP.mulTag tg wf3 with
                        | none => rfl
                        | some wt => exact congrArg (fun y => some (y, (wl.add wz).add wt, ts3)) (lToR_collapseI tg _ _).symm
                      · rfl
                  · rfl
  | tset _ _ _ ihm ihi ihv =>
      exact opt_bind_congr_map (ihm ts ε) fun sm wm ts1 =>
        opt_bind_congr_map (ihi ts1 ε) fun _ wi ts2 =>
          opt_bind_congr_map (ihv ts2 ε) fun sv wv ts3 =>
            congrArg (fun y => some (y, (wm.add wi).add wv, ts3)) (lToR_join _ sm sv).symm

private noncomputable def legSmpEval :
    (s : _root_.SignalPqxdh.LegacyCosted.PSamp) → Option (LShp s.ty × WorkP)
  | .bool => some (BoolAbs.top, WorkP.const 6)
  | .index _ => some (NatB.ofN, WorkP.const 6)
  | .bytes32 => some (LinB.const 32, WorkP.const 1442)
  | .random64 => some (LinB.const 64, WorkP.const 5382)
  | .drKey96 => some ((LinB.const 32, (LinB.const 32, LinB.const 32)), WorkP.const 4326)
  | .msgKeys80 => some ((LinB.const 32, (LinB.const 32, LinB.const 16)), WorkP.const 60724)

private theorem evalCompR_mapSamp_prim (H : RIfHooks pqAuthPrimIface)
    (hSmp : H.smpEval = authAtomicSmpEval) (litNat : Bool)
    {Γ : List (Ty pqAtomicSig)} (ts : List FuelTag) (ε : REnv Γ)
    (s : _root_.SignalPqxdh.LegacyCosted.PSamp) :
    evalCompRec pqAuthPrimIface H litNat (mapSamp aiAuthPrim s) ts ε =
      (legSmpEval s).map (fun (r : _ × WorkP) => (lToR s.ty r.1, r.2, ts)) := by
  rcases H with ⟨smp, qry⟩; dsimp only at hSmp; subst hSmp
  cases s <;> krfl

private noncomputable def legPrimQryEval (H : RIfHooks pqAuthPrimIface) :
    (g : primI0.Tag) → LShp (primI0.dom g) → Option (LShp (primI0.cod g) × WorkP)
  | .x25519, a => H.qryEval (.inl .x25519) a
  | .x25519Base, a => H.qryEval (.inl .x25519Base) a
  | .isCanonical, a => H.qryEval (.inl .isCanonical) a
  | .pow8, a => H.qryEval (.inl .pow8) a
  | .sigPkGen, a => H.qryEval (.inl .sigPkGen) a
  | .sigSign m, a => H.qryEval (.inl (.sigSign m)) a
  | .sigVerify m, a => H.qryEval (.inl (.sigVerify m)) a
  | .kemKeyGen, a => H.qryEval (.inl .kemKeyGen) a
  | .kemEncaps, a => H.qryEval (.inl .kemEncaps) a
  | .kemDecaps, a => H.qryEval (.inl .kemDecaps) a
  | .hkdfDerive96 w, a => H.qryEval (.inl (.hkdfDerive96 w)) a
  | .rootCreateChain, a => H.qryEval (.inr .rootCreateChain) a
  | .chainKdfSeed, a => H.qryEval (.inr .chainKdfSeed) a
  | .chainKdfNext, a => H.qryEval (.inr .chainKdfNext) a
  | .spqrInitSend p c, a => H.qryEval (.inr (.spqrInitSend p c)) a
  | .spqrInitRecv p c, a => H.qryEval (.inr (.spqrInitRecv p c)) a
  | .deriveMsgKeys s, a => H.qryEval (.inr (.deriveMsgKeys s)) a
  | .aeadEnc a' m c, a => H.qryEval (.inr (.aeadEnc a' m c)) a
  | .aeadDec a' c m, a => H.qryEval (.inr (.aeadDec a' c m)) a

private noncomputable def evalLegCompRec {ι : Type} {T : OracleSpec ι}
    (I : Iface _root_.SignalPqxdh.LegacyCosted.pqSig T)
    (hsmp : I.smp = _root_.SignalPqxdh.LegacyCosted.pqSamplers)
    (qryEval : (g : I.Tag) → LShp (I.dom g) → Option (LShp (I.cod g) × WorkP))
    (litNat : Bool) {Γ : List PT} {t : PT} (c : Comp pqxdhOps I Γ t) :
    List FuelTag → LEnv Γ → Option (LShp t × WorkP × List FuelTag) :=
  @Comp.rec _root_.SignalPqxdh.LegacyCosted.pqSig ι T pqxdhOps I
    (fun Γ t _ => List FuelTag → LEnv Γ → Option (LShp t × WorkP × List FuelTag))
    (fun e ts ε => evalLegExprRec litNat e ts ε)
    (fun _ _ fc fk ts ε => do
      let (sc, wc, ts1) ← fc ts ε; let (sk, wk, ts2) ← fk ts1 (.cons sc ε); some (sk, wc.add wk, ts2))
    (fun {_ t} b _ _ fc fd ts ε => do
      let (sb, wb, ts1) ← evalLegExprRec litNat b ts ε; let (sc, wc, ts2) ← fc ts1 ε; let (sd, wd, ts3) ← fd ts2 ε
      match sb with
      | BoolAbs.bot => some (lBot t, wb, ts3) | BoolAbs.tt => some (sc, wb.add wc, ts3)
      | BoolAbs.ff => some (sd, wb.add wd, ts3) | BoolAbs.top => some (lJoin t sc sd, wb.add (wc.join wd), ts3))
    (fun {_ _ t} e _ _ fn fs ts ε => do
      let ((tg, ae), we, ts1) ← evalLegExprRec litNat e ts ε; let (sn, wn, ts2) ← fn ts1 ε
      let (ss, ws, ts3) ← fs ts2 (.cons ae ε)
      match tg with
      | .bot => some (lBot t, we, ts3) | .none => some (sn, we.add wn, ts3)
      | .some => some (ss, we.add ws, ts3) | .any => some (lJoin t sn ss, we.add (wn.join ws), ts3))
    (fun {_ _ _ t} e _ _ fl fr ts ε => do
      let ((tg, al, ar), we, ts1) ← evalLegExprRec litNat e ts ε
      let (sl, wl, ts2) ← fl ts1 (.cons al ε); let (sr, wr, ts3) ← fr ts2 (.cons ar ε)
      match tg with
      | .bot => some (lBot t, we, ts3) | .inl => some (sl, we.add wl, ts3)
      | .inr => some (sr, we.add wr, ts3) | .any => some (lJoin t sl sr, we.add (wl.join wr), ts3))
    (fun s _ ts _ => do
      let s' := castLegacySamp hsmp s; let (so, ws) ← legSmpEval s'
      some (castLegacySamp_ty hsmp s ▸ so, ws, ts))
    (fun g e ts ε => do
      let (se, we, ts1) ← evalLegExprRec litNat e ts ε; let (so, wq) ← qryEval g se; some (so, we.add wq, ts1))
    (fun {_ t} _ e _ fb ts ε => do
      let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
      let (se, we, ts1) ← evalLegExprRec litNat e ts0 ε
      let (sb1, wb1, ts2) ← fb ts1 (.cons se ε)
      if lLe t sb1 se then let wt ← WorkP.mulTag tg wb1; some (se, we.add wt, ts2)
      else
        let inv0 := lJoin t se sb1
        let (sb2, wb2, _) ← fb ts1 (.cons inv0 ε)
        if lLe t sb2 inv0 then let wt ← WorkP.mulTag tg wb2; some (inv0, we.add wt, ts2)
        else if lEnvNoI ε then
          let invI := lBumpI 2 t inv0
          let (sb3, wb3, _) ← fb ts1 (.cons invI ε)
          if lLeStep t sb3 invI then let wt ← WorkP.mulTag tg wb3; some (lCollapseI tg t invI, we.add wt, ts2)
          else none
        else none)
    (fun _ l _ fp ts ε => do
      let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
      let ((_, sl), wl, ts1) ← evalLegExprRec litNat l ts0 ε
      let (_, wp, ts2) ← fp ts1 (.cons sl ε)
      let wt ← WorkP.mulTag tg wp; some ((OptTag.any, sl), wl.add wt, ts2))
    (fun _ l _ fp ts ε => do
      let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
      let ((_, sl), wl, ts1) ← evalLegExprRec litNat l ts0 ε
      let (_, wp, ts2) ← fp ts1 (.cons sl ε)
      let wt ← WorkP.mulTag tg wp; some (BoolAbs.top, wl.add wt, ts2))
    (fun _ l _ ff ts ε => do
      let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
      let ((ll, sl), wl, ts1) ← evalLegExprRec litNat l ts0 ε
      let (sf, wf, ts2) ← ff ts1 (.cons sl ε)
      let wt ← WorkP.mulTag tg wf; some ((ll, sf), wl.add wt, ts2))
    (fun {_ a} _ l _ mk fp ts ε => do
      let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
      let ((ll, sl), wl, ts1) ← evalLegExprRec litNat l ts0 ε
      let (_, wp, ts2) ← fp ts1 (.cons sl ε)
      let (sm, wm, ts3) ← evalLegExprRec litNat mk ts2 (.cons sl ε)
      if lLe a sm sl then let wt ← WorkP.mulTag tg (wp.add wm); some ((BoolAbs.top, (ll, sl)), wl.add wt, ts3)
      else
        let sj := lJoin a sl sm
        let (_, wp2, _) ← fp ts1 (.cons sj ε)
        let (sm2, wm2, _) ← evalLegExprRec litNat mk ts2 (.cons sj ε)
        if lLe a sm2 sj then let wt ← WorkP.mulTag tg (wp2.add wm2); some ((BoolAbs.top, (ll, sj)), wl.add wt, ts3)
        else none)
    (fun {_ _ u} _ l z _ ff ts ε => do
      let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
      let ((_, sl), wl, ts1) ← evalLegExprRec litNat l ts0 ε
      let (sz, wz, ts2) ← evalLegExprRec litNat z ts1 ε
      let (sf1, wf1, ts3) ← ff ts2 (.cons sl (.cons sz ε))
      if lLe u sf1 sz then let wt ← WorkP.mulTag tg wf1; some (sz, (wl.add wz).add wt, ts3)
      else
        let inv0 := lJoin u sz sf1
        let (sf2, wf2, _) ← ff ts2 (.cons sl (.cons inv0 ε))
        if lLe u sf2 inv0 then let wt ← WorkP.mulTag tg wf2; some (inv0, (wl.add wz).add wt, ts3)
        else if lEnvNoI (.cons sl ε) then
          let invI := lBumpI 2 u inv0
          let (sf3, wf3, _) ← ff ts2 (.cons sl (.cons invI ε))
          if lLeStep u sf3 invI then
            let wt ← WorkP.mulTag tg wf3; some (lCollapseI tg u invI, (wl.add wz).add wt, ts3)
          else none
        else none)
    Γ t c

private theorem evalCompRec_query_step {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T)
    (H : RIfHooks I) (litNat : Bool) {Γ : List (Ty pqAtomicSig)}
    (g : I.Tag) (e : Expr pqAtomicOps Γ (I.dom g)) (ts : List FuelTag) (ε : REnv Γ)
    (re : Option (RShp (I.dom g) × WorkP × List FuelTag))
    {fDom : RShp (I.dom g) → RShp (I.dom g)} {fCod : RShp (I.cod g) → RShp (I.cod g)}
    (hE : evalExprRecF litNat ts ε e = re.map (fun (r : _ × WorkP × List FuelTag) => (fDom r.1, r.2)))
    (hDom : ∀ x, fDom x = x) (hCod : ∀ y, fCod y = y) :
    evalCompRecF I H litNat ts ε (.query g e) =
      (do let (se, we, ts1) ← re
          let (so, wq) ← H.qryEval g se
          some (so, we.add wq, ts1)).map (fun (r : _ × WorkP × List FuelTag) => (fCod r.1, r.2)) := by
  rw [evalCompRec_query, hE]
  rcases re with _ | ⟨se, we, ts1⟩
  · rfl
  · exact op_step_eq (H.qryEval g) fDom fCod hDom hCod se we ts1

private theorem evalCompRec_mapQuery_prim (H : RIfHooks pqAuthPrimIface) (litNat : Bool)
    {Γ : List PT} (g : primI0.Tag) (e : Expr pqxdhOps Γ (primI0.dom g)) (ts : List FuelTag) (ε : LEnv Γ) :
    evalCompRecF pqAuthPrimIface H litNat ts (lEnvToR ε) (tlAuthPrim.mapQuery g (mapExpr e)) =
      (do let (se, we, ts1) ← evalLegExprRec litNat e ts ε
          let (so, wq) ← legPrimQryEval H g se; some (so, we.add wq, ts1)).map
        (fun (r : _ × WorkP × List FuelTag) => (lToR (primI0.cod g) r.1, r.2)) := by
  cases g with
  | x25519 => refine evalCompRec_query_step pqAuthPrimIface H litNat (.inl .x25519) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
  | x25519Base => refine evalCompRec_query_step pqAuthPrimIface H litNat (.inl .x25519Base) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
  | isCanonical => refine evalCompRec_query_step pqAuthPrimIface H litNat (.inl .isCanonical) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
  | pow8 => refine evalCompRec_query_step pqAuthPrimIface H litNat (.inl .pow8) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
  | sigPkGen => refine evalCompRec_query_step pqAuthPrimIface H litNat (.inl .sigPkGen) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
  | sigSign m => refine evalCompRec_query_step pqAuthPrimIface H litNat (.inl (.sigSign m)) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
  | sigVerify m => refine evalCompRec_query_step pqAuthPrimIface H litNat (.inl (.sigVerify m)) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
  | kemKeyGen => refine evalCompRec_query_step pqAuthPrimIface H litNat (.inl .kemKeyGen) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
  | kemEncaps => refine evalCompRec_query_step pqAuthPrimIface H litNat (.inl .kemEncaps) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
  | kemDecaps => refine evalCompRec_query_step pqAuthPrimIface H litNat (.inl .kemDecaps) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
  | hkdfDerive96 w => refine evalCompRec_query_step pqAuthPrimIface H litNat (.inl (.hkdfDerive96 w)) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
  | rootCreateChain => refine evalCompRec_query_step pqAuthPrimIface H litNat (.inr .rootCreateChain) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
  | chainKdfSeed => refine evalCompRec_query_step pqAuthPrimIface H litNat (.inr .chainKdfSeed) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
  | chainKdfNext => refine evalCompRec_query_step pqAuthPrimIface H litNat (.inr .chainKdfNext) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
  | spqrInitSend p c => refine evalCompRec_query_step pqAuthPrimIface H litNat (.inr (.spqrInitSend p c)) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
  | spqrInitRecv p c => refine evalCompRec_query_step pqAuthPrimIface H litNat (.inr (.spqrInitRecv p c)) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
  | deriveMsgKeys s => refine evalCompRec_query_step pqAuthPrimIface H litNat (.inr (.deriveMsgKeys s)) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
  | aeadEnc a m c => refine evalCompRec_query_step pqAuthPrimIface H litNat (.inr (.aeadEnc a m c)) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
  | aeadDec a c m => refine evalCompRec_query_step pqAuthPrimIface H litNat (.inr (.aeadDec a c m)) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)

private theorem evalCompRec_mapComp_tlAuthPrim (H : RIfHooks pqAuthPrimIface)
    (hSmp : H.smpEval = authAtomicSmpEval) (litNat : Bool)
    {Γ : List PT} {t : PT} (c : Comp pqxdhOps primI0 Γ t) (ts : List FuelTag) (ε : LEnv Γ) :
    evalCompRecF pqAuthPrimIface H litNat ts (lEnvToR ε) (mapComp tlAuthPrim c) =
      (evalLegCompRec primI0 rfl (legPrimQryEval H) litNat c ts ε).map (fun (r : _ × WorkP × List FuelTag) => (lToR t r.1, r.2)) := by
  induction c generalizing ts with
  | ret e => exact evalExprRec_mapExpr litNat e ts ε
  | sample s _ =>
      change evalCompRec pqAuthPrimIface H litNat (mapSamp aiAuthPrim s) ts (lEnvToR ε) =
        (do let (so, ws) ← legSmpEval s; some (so, ws, ts)).map (fun (r : _ × WorkP × List FuelTag) => (lToR s.ty r.1, r.2))
      rw [evalCompR_mapSamp_prim H hSmp litNat ts (lEnvToR ε) s]
      cases legSmpEval s <;> rfl
  | query g e => exact evalCompRec_mapQuery_prim H litNat g e ts ε
  | bind _ _ ihc ihk =>
      exact opt_bind_congr_map (ihc ts ε) fun sc _ ts1 => opt_bind_congr_map (ihk ts1 (.cons sc ε)) fun _ _ _ => rfl
  | ite b _ _ ihc ihd =>
      exact opt_bind_congr_map (evalExprRec_mapExpr litNat b ts ε) fun sb _ ts1 =>
        opt_bind_congr_map (ihc ts1 ε) fun _ _ ts2 =>
          opt_bind_congr_map (ihd ts2 ε) fun _ _ _ => by
            dsimp only; rw [show lToR .bool sb = sb from rfl]
            cases sb <;> simp only [Option.map, lToR_bot, lToR_join]
  | caseOpt e _ _ ihn ihs =>
      exact opt_bind_congr_map (evalExprRec_mapExpr litNat e ts ε) fun p _ ts1 => by
        rcases p with ⟨tg, ae⟩; dsimp only
        rw [show lToR (.opt _) (tg, ae) = (tg, lToR _ ae) from rfl]
        exact opt_bind_congr_map (ihn ts1 ε) fun _ _ ts2 =>
          opt_bind_congr_map (ihs ts2 (.cons ae ε)) fun _ _ _ => by
            dsimp only; cases tg <;> simp only [Option.map, lToR_bot, lToR_join]
  | caseSum e _ _ ihl ihr =>
      exact opt_bind_congr_map (evalExprRec_mapExpr litNat e ts ε) fun p _ ts1 => by
        rcases p with ⟨tg, al, ar⟩; dsimp only
        rw [show lToR (.sum _ _) (tg, al, ar) = (tg, lToR _ al, lToR _ ar) from rfl]
        exact opt_bind_congr_map (ihl ts1 (.cons al ε)) fun _ _ ts2 =>
          opt_bind_congr_map (ihr ts2 (.cons ar ε)) fun _ _ _ => by
            dsimp only; cases tg <;> simp only [Option.map, lToR_bot, lToR_join]
  | iter _ e _ ihb =>
      refine opt_bind_congr_pop fun ⟨tg, ts0⟩ => ?_
      exact opt_bind_congr_map (evalExprRec_mapExpr litNat e ts0 ε) fun se we ts1 =>
        opt_bind_congr_map (ihb ts1 (.cons se ε)) fun sb1 wb1 ts2 => by
          dsimp only; rw [lLe_toR]
          cases lLe _ sb1 se
          · rw [← lToR_join]
            exact opt_bind_congr_map (ihb ts1 (.cons (lJoin _ se sb1) ε)) fun sb2 wb2 _ => by
              dsimp only; rw [lLe_toR]
              cases lLe _ sb2 (lJoin _ se sb1)
              · rw [lEnvNoI_toR]
                cases lEnvNoI ε
                · rfl
                · rw [← lToR_bumpI]
                  exact opt_bind_congr_map (ihb ts1 (.cons (lBumpI 2 _ (lJoin _ se sb1)) ε)) fun sb3 wb3 _ => by
                    dsimp only; rw [lLeStep_toR]
                    cases lLeStep _ sb3 (lBumpI 2 _ (lJoin _ se sb1))
                    · rfl
                    · cases WorkP.mulTag tg wb3 with
                      | none => rfl
                      | some wt => exact congrArg (fun y => some (y, we.add wt, ts2)) (lToR_collapseI tg _ _).symm
              · cases WorkP.mulTag tg wb2 <;> rfl
          · cases WorkP.mulTag tg wb1 <;> rfl
  | findM _ l _ ihp | anyM _ l _ ihp | mapM _ l _ ihp =>
      refine opt_bind_congr_pop fun ⟨tg, ts0⟩ => ?_
      exact opt_bind_congr_map (evalExprRec_mapExpr litNat l ts0 ε) fun p _ ts1 => by
        rcases p with ⟨ll, sl⟩; dsimp only
        rw [show lToR (.list _) (ll, sl) = (ll, lToR _ sl) from rfl]
        exact opt_bind_congr_map (ihp ts1 (.cons sl ε)) fun _ wp _ => by dsimp only; cases WorkP.mulTag tg wp <;> rfl
  | consumeFirstM _ l _ mk ihp =>
      refine opt_bind_congr_pop fun ⟨tg, ts0⟩ => ?_
      exact opt_bind_congr_map (evalExprRec_mapExpr litNat l ts0 ε) fun p wl ts1 => by
        rcases p with ⟨ll, sl⟩; dsimp only
        rw [show lToR (.list _) (ll, sl) = (ll, lToR _ sl) from rfl]
        exact opt_bind_congr_map (ihp ts1 (.cons sl ε)) fun _ wp ts2 =>
          opt_bind_congr_map (evalExprRec_mapExpr litNat mk ts2 (.cons sl ε)) fun sm wm ts3 => by
            dsimp only; rw [lLe_toR]
            cases lLe _ sm sl
            · rw [← lToR_join]
              exact opt_bind_congr_map (ihp ts1 (.cons (lJoin _ sl sm) ε)) fun _ wp2 _ =>
                opt_bind_congr_map (evalExprRec_mapExpr litNat mk ts2 (.cons (lJoin _ sl sm) ε)) fun sm2 wm2 _ => by
                  dsimp only; rw [lLe_toR]
                  cases lLe _ sm2 (lJoin _ sl sm)
                  · rfl
                  · cases WorkP.mulTag tg (wp2.add wm2) <;> rfl
            · cases WorkP.mulTag tg (wp.add wm) <;> rfl
  | foldM _ l z _ ihf =>
      refine opt_bind_congr_pop fun ⟨tg, ts0⟩ => ?_
      exact opt_bind_congr_map (evalExprRec_mapExpr litNat l ts0 ε) fun p wl ts1 => by
        rcases p with ⟨ll, sl⟩; dsimp only
        rw [show lToR (.list _) (ll, sl) = (ll, lToR _ sl) from rfl]
        exact opt_bind_congr_map (evalExprRec_mapExpr litNat z ts1 ε) fun sz wz ts2 =>
          opt_bind_congr_map (ihf ts2 (.cons sl (.cons sz ε))) fun sf1 wf1 ts3 => by
            dsimp only; rw [lLe_toR]
            cases lLe _ sf1 sz
            · rw [← lToR_join]
              exact opt_bind_congr_map (ihf ts2 (.cons sl (.cons (lJoin _ sz sf1) ε))) fun sf2 wf2 _ => by
                dsimp only; rw [lLe_toR]
                cases lLe _ sf2 (lJoin _ sz sf1)
                · have hnoI : rEnvNoI (.cons (lToR _ sl) (lEnvToR ε)) = lEnvNoI (.cons sl ε) := lEnvNoI_toR (.cons sl ε)
                  rw [hnoI]
                  cases lEnvNoI (.cons sl ε)
                  · rfl
                  · rw [← lToR_bumpI]
                    exact opt_bind_congr_map (ihf ts2 (.cons sl (.cons (lBumpI 2 _ (lJoin _ sz sf1)) ε))) fun sf3 wf3 _ => by
                      dsimp only; rw [lLeStep_toR]
                      cases lLeStep _ sf3 (lBumpI 2 _ (lJoin _ sz sf1))
                      · rfl
                      · cases WorkP.mulTag tg wf3 with
                        | none => rfl
                        | some wt => exact congrArg (fun y => some (y, (wl.add wz).add wt, ts3)) (lToR_collapseI tg _ _).symm
                · cases WorkP.mulTag tg wf2 <;> rfl
            · cases WorkP.mulTag tg wf1 <;> rfl

private theorem evalCompR_rawPrimLift1 {a b : PT} (H : RIfHooks pqAuthPrimIface)
    (hSmp : H.smpEval = authAtomicSmpEval) (ts : List FuelTag)
    (s : RShp (embedTy a)) (c : Comp pqxdhOps primI0 [a] b) :
    evalCompR pqAuthPrimIface H true ts (.cons s .nil) (rawPrimLift1 c) =
      (evalLegCompRec primI0 rfl (legPrimQryEval H) true c ts (.cons (lOfR a s) .nil)).map
        (fun r => (lToR b r.1, r.2)) := by
  have hEnv : lEnvToR (.cons (lOfR a s) .nil) = .cons s .nil := by simp only [lEnvToR, lToR_ofR]
  rw [← hEnv, evalCompR_eq_rec]
  exact evalCompRec_mapComp_tlAuthPrim H hSmp true c ts (.cons (lOfR a s) .nil)

private noncomputable def checkWp1L {t : PT} (outS : LShp t) (c0 c1 c2 c3 : ℕ) :
    Option (LShp t × WorkP × List FuelTag) → Bool
  | some (s, wp, []) => lLe t s outS && PqAuthRegimeArms.wpOk c0 c1 c2 c3 wp
  | _ => false

private noncomputable def checkWpML {t : PT} (outS : LShp t) (c0 cM cOn cRo cCap : ℕ) :
    Option (LShp t × WorkP × List FuelTag) → Bool
  | some (s, wp, []) => lLe t s outS && PqAuthRegimeArms.wpOkM c0 cM cOn cRo cCap wp
  | _ => false

private noncomputable def checkHon1L {t : PT} (outS : LShp t) :
    Option (LShp t × WorkP × List FuelTag) → Bool
  | some (s, _, []) => lLe t s outS
  | _ => false

private noncomputable def checkShortL {t : PT} : Option (LShp t × WorkP × List FuelTag) → Bool
  | some (_, _, []) => true
  | _ => false

private noncomputable def checkFinL (c0 cOn cOn2 : ℕ) :
    Option (LShp .bool × WorkP × List FuelTag) → Bool
  | some (_, wp, []) => PqAuthRegimeArms.wpOkFin c0 cOn cOn2 wp
  | _ => false

private theorem checkWp1_rawPrimLift1 {a b : PT} (H : RIfHooks pqAuthPrimIface)
    (hSmp : H.smpEval = authAtomicSmpEval) (c : Comp pqxdhOps primI0 [a] b)
    (ts : List FuelTag) (s : RShp (embedTy a)) (outS : RShp (embedTy b)) (c0 c1 c2 c3 : ℕ)
    (h : checkWp1L (lOfR b outS) c0 c1 c2 c3
      (evalLegCompRec primI0 rfl (legPrimQryEval H) true c ts (.cons (lOfR a s) .nil)) = true) :
    checkWp1 outS c0 c1 c2 c3
      (evalCompR pqAuthPrimIface H true ts (.cons s .nil) (rawPrimLift1 c)) = true := by
  rw [evalCompR_rawPrimLift1 H hSmp ts s c]
  generalize evalLegCompRec primI0 rfl (legPrimQryEval H) true c ts (.cons (lOfR a s) .nil) = r at h ⊢
  rcases r with _ | ⟨x, wp, _ | ⟨_, _⟩⟩ <;> simp [checkWp1, checkWp1L, lLe_toR_ofR] at h ⊢; exact h

private theorem checkWpM_rawPrimLift1 {a b : PT} (H : RIfHooks pqAuthPrimIface)
    (hSmp : H.smpEval = authAtomicSmpEval) (c : Comp pqxdhOps primI0 [a] b)
    (ts : List FuelTag) (s : RShp (embedTy a)) (outS : RShp (embedTy b)) (c0 cM cOn cRo cCap : ℕ)
    (h : checkWpML (lOfR b outS) c0 cM cOn cRo cCap
      (evalLegCompRec primI0 rfl (legPrimQryEval H) true c ts (.cons (lOfR a s) .nil)) = true) :
    checkWpM outS c0 cM cOn cRo cCap
      (evalCompR pqAuthPrimIface H true ts (.cons s .nil) (rawPrimLift1 c)) = true := by
  rw [evalCompR_rawPrimLift1 H hSmp ts s c]
  generalize evalLegCompRec primI0 rfl (legPrimQryEval H) true c ts (.cons (lOfR a s) .nil) = r at h ⊢
  rcases r with _ | ⟨x, wp, _ | ⟨_, _⟩⟩ <;> simp [checkWpM, checkWpML, lLe_toR_ofR] at h ⊢; exact h

private theorem checkHon1_rawPrimLift1 {a b : PT} (H : RIfHooks pqAuthPrimIface)
    (hSmp : H.smpEval = authAtomicSmpEval) (c : Comp pqxdhOps primI0 [a] b)
    (ts : List FuelTag) (s : RShp (embedTy a)) (outS : RShp (embedTy b))
    (h : checkHon1L (lOfR b outS)
      (evalLegCompRec primI0 rfl (legPrimQryEval H) true c ts (.cons (lOfR a s) .nil)) = true) :
    checkHon1 outS
      (evalCompR pqAuthPrimIface H true ts (.cons s .nil) (rawPrimLift1 c)) = true := by
  rw [evalCompR_rawPrimLift1 H hSmp ts s c]
  generalize evalLegCompRec primI0 rfl (legPrimQryEval H) true c ts (.cons (lOfR a s) .nil) = r at h ⊢
  rcases r with _ | ⟨x, wp, _ | ⟨_, _⟩⟩ <;> simp [checkHon1, checkHon1L, lLe_toR_ofR] at h ⊢; exact h

private theorem checkShort_rawPrimLift1 {a b : PT} (H : RIfHooks pqAuthPrimIface)
    (hSmp : H.smpEval = authAtomicSmpEval) (c : Comp pqxdhOps primI0 [a] b)
    (ts : List FuelTag) (s : RShp (embedTy a))
    (h : checkShortL
      (evalLegCompRec primI0 rfl (legPrimQryEval H) true c ts (.cons (lOfR a s) .nil)) = true) :
    checkShort (evalCompR pqAuthPrimIface H true ts (.cons s .nil) (rawPrimLift1 c)) = true := by
  rw [evalCompR_rawPrimLift1 H hSmp ts s c]
  generalize evalLegCompRec primI0 rfl (legPrimQryEval H) true c ts (.cons (lOfR a s) .nil) = r at h ⊢
  rcases r with _ | ⟨x, wp, _ | ⟨_, _⟩⟩ <;> simp [checkShort, checkShortL] at h ⊢

private theorem checkFin_rawPrimLift1 {a : PT} (H : RIfHooks pqAuthPrimIface)
    (hSmp : H.smpEval = authAtomicSmpEval) (c : Comp pqxdhOps primI0 [a] .bool)
    (ts : List FuelTag) (s : RShp (embedTy a)) (c0 cOn cOn2 : ℕ)
    (h : checkFinL c0 cOn cOn2
      (evalLegCompRec primI0 rfl (legPrimQryEval H) true c ts (.cons (lOfR a s) .nil)) = true) :
    checkFin c0 cOn cOn2
      (evalCompR pqAuthPrimIface H true ts (.cons s .nil) (rawPrimLift1 c)) = true := by
  rw [evalCompR_rawPrimLift1 H hSmp ts s c]
  generalize evalLegCompRec primI0 rfl (legPrimQryEval H) true c ts (.cons (lOfR a s) .nil) = r at h ⊢
  rcases r with _ | ⟨x, wp, _ | ⟨_, _⟩⟩ <;> simp [checkFin, checkFinL] at h ⊢; exact h

private theorem compQPred_of_queriesIn {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {U : I.Tag → Prop} {p : I.Tag → Bool} (h : ∀ g, U g → p g = true)
    {Γ t} (c : Comp pqAtomicOps I Γ t)
    (hc : Computational.Proofs.WordRAM.Compile.CompCompileOn.QueriesIn U c) :
    compQPred p c = true := by
  induction c with
  | ret _ | sample _ _ => rfl
  | query g _ => exact h g hc
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp only [compQPred, Bool.and_eq_true]; exact ⟨ih1 hc.1, ih2 hc.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih hc

private theorem authPTagInRangeB_of_prop (g : _root_.SignalPqxdh.Costed.AuthPTag)
    (h : Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.AuthPTagInRange tightWidths g) :
    authPTagInRangeB tightWidths g = true := by
  rcases g with g | g <;> cases g <;>
    simp only [Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.AuthPTagInRange,
      authPTagInRangeB, decide_eq_true_eq] at h ⊢ <;> exact h

end FastRecEval

private theorem eval_cpaInitLeg_dom (S : Setup) (qTot : ℕ) :
    checkWp1 ((), (m5StShpW n0N, cpaMetaShp n0N)) 900000 0 0 0
      (evalCompR pqAuthPrimIface pqPrimHooksDom true [] (.cons () .nil)
        (rawPrimLift1 (m5CpaInitLegC S qTot))) = true :=
  checkWp1_rawPrimLift1 pqPrimHooksDom rfl (m5CpaInitLegC S qTot) [] () _ _ _ _ _ (by krfl)

private theorem eval_cpaInitLeg_hon (S : Setup) (qTot : ℕ) :
    checkHon1 ((), (cpaM5StShpH n0N, cpaMetaShp n0N))
      (evalCompR pqAuthPrimIface pqPrimHooksHonest true [] (.cons () .nil)
        (rawPrimLift1 (m5CpaInitLegC S qTot))) = true :=
  checkHon1_rawPrimLift1 pqPrimHooksHonest rfl (m5CpaInitLegC S qTot) [] () _ (by krfl)

private theorem eval_cpaInitTail_dom :
    checkWp1 ((), ((m5StShpW n0N, roBothAvlShpW n0N), cpaMetaShp n0N)) 700000 0 0 0
      (evalCompR pqAuthPrimIface pqPrimHooksDom true []
        (.cons ((), (m5StShpW n0N, cpaMetaShp n0N)) (.cons () .nil)) cpaInitTailC) = true := by
  krfl

private theorem eval_cpaInitTail_hon :
    checkHon1 ((), ((cpaM5StShpH n0N, roBothAvlShpW n0N), cpaMetaShp n0N))
      (evalCompR pqAuthPrimIface pqPrimHooksHonest true []
        (.cons ((), (cpaM5StShpH n0N, cpaMetaShp n0N)) (.cons () .nil)) cpaInitTailC) = true := by
  krfl

private theorem eval_cpaChDone_dom :
    checkWp1 (t := m5CpaChOutAtomTy) (bC 0, (bC 0, bC 0)) 30000000 0 0 0
      (evalCompR pqAuthPrimIface pqPrimHooksDom true [] (.cons () .nil)
        (rawPrimLift1 m5CpaChDoneLegC)) = true :=
  checkWp1_rawPrimLift1 pqPrimHooksDom rfl m5CpaChDoneLegC [] () _ _ _ _ _ (by krfl)

private theorem eval_cpaRes_dom :
    checkWpM cpaResShpW 200000000 10 0 0 0
      (evalCompR pqAuthPrimIface pqPrimHooksDom true []
        (env1 ((((m5StShpW n0N, cpaMetaShp n0N), (cpaPayShpW n0N, (.any, bC 145635))),
          idealShpW n0N))) cpaResCoreC) = true :=
  checkWpM_rawPrimLift1 pqPrimHooksDom rfl m5CpaResumeLegHC [] _ _ _ _ _ _ _ (by krfl)

private theorem eval_cpaRes_short :
    checkShort (evalCompR pqAuthPrimIface pqPrimHooksShort true []
      (env1 ((((m5StShpW n0N, cpaMetaShp n0N), (cpaPayShpW n0N, (.any, bC 145635))),
        idealShpW n0N))) cpaResCoreC) = true :=
  checkShort_rawPrimLift1 pqPrimHooksShort rfl m5CpaResumeLegHC [] _ (by krfl)

private theorem eval_cpaRes_hon (S : Setup) :
    checkHon1 (cpaResShpH S)
      (evalCompR pqAuthPrimIface pqPrimHooksHonest true []
        (env1 ((((cpaM5StShpH n0N, cpaMetaShp n0N), (cpaPayShpH n0N, (.any, LinB.mk 24 1))),
          cpaIdealShpH n0N))) cpaResCoreC) = true :=
  checkHon1_rawPrimLift1 pqPrimHooksHonest rfl m5CpaResumeLegHC [] _ _ (by krfl)

private theorem eval_cpaFin_dom (S : Setup) (K : ℕ) :
    checkFin 1000 72000000 1000000
      (evalCompR pqAuthPrimIface pqPrimHooksDom true tsFin
        (env1 (m5StShpW n0N, (BoolAbs.top, BoolAbs.top))) (cpaFinCoreC S K)) = true :=
  checkFin_rawPrimLift1 pqPrimHooksDom rfl (finalizeAuthM5ClosedKC false S K) tsFin _ _ _ _ (by krfl)

private theorem eval_cpaFin_short (S : Setup) (K : ℕ) :
    checkShort (evalCompR pqAuthPrimIface pqPrimHooksShort true tsFin
      (env1 (m5StShpW n0N, (BoolAbs.top, BoolAbs.top))) (cpaFinCoreC S K)) = true :=
  checkShort_rawPrimLift1 pqPrimHooksShort rfl (finalizeAuthM5ClosedKC false S K) tsFin _ (by krfl)

private theorem eval_cpaSendPre_dom (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    checkWpM cpaPreOutShpW 3860000000 500 140000000 230000 0
      (evalCompR pqAuthPrimIface pqPrimHooksDom true tsSend
        (env1 ((((m5StShpW n0N, cpaMetaShp n0N), sendShM), idealShpW n0N)))
        (cpaSendPreCoreC S K_on K_ro opk)) = true :=
  checkWpM_rawPrimLift1 pqPrimHooksDom rfl (m5CpaSendPreClosedHC S K_on K_ro opk) tsSend _ _ _ _ _ _ _ (by cases opk <;> krfl)

private theorem eval_cpaSendPre_short (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    checkShort (evalCompR pqAuthPrimIface pqPrimHooksShort true tsSend
      (env1 ((((m5StShpW n0N, cpaMetaShp n0N), sendShM), idealShpW n0N)))
      (cpaSendPreCoreC S K_on K_ro opk)) = true :=
  checkShort_rawPrimLift1 pqPrimHooksShort rfl (m5CpaSendPreClosedHC S K_on K_ro opk) tsSend _ (by cases opk <;> krfl)

private theorem eval_cpaSendPre_hon (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    checkHon1 (cpaPreOutShpH S)
      (evalCompR pqAuthPrimIface pqPrimHooksHonest true tsSend
        (env1 ((((cpaM5StShpH n0N, cpaMetaShp n0N), sendShH), cpaIdealShpH n0N)))
        (cpaSendPreCoreC S K_on K_ro opk)) = true :=
  checkHon1_rawPrimLift1 pqPrimHooksHonest rfl (m5CpaSendPreClosedHC S K_on K_ro opk) tsSend _ _ (by cases opk <;> krfl)

private theorem eval_cpaSendPost_dom (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    checkWp1 cpaResShpW 3910000000 140000000 230000 0
      (evalCompR pqAuthPrimIface pqPrimHooksDom true tsSend
        (env1 ((((m5StShpW n0N, cpaMetaShp n0N), sendShW), idealShpW n0N)))
        (cpaSendPostCoreC S K_on K_ro opk)) = true :=
  checkWp1_rawPrimLift1 pqPrimHooksDom rfl (m5CpaSendPostClosedHC S K_on K_ro opk) tsSend _ _ _ _ _ _ (by cases opk <;> krfl)

private theorem eval_cpaSendPost_short (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    checkShort (evalCompR pqAuthPrimIface pqPrimHooksShort true tsSend
      (env1 ((((m5StShpW n0N, cpaMetaShp n0N), sendShW), idealShpW n0N)))
      (cpaSendPostCoreC S K_on K_ro opk)) = true :=
  checkShort_rawPrimLift1 pqPrimHooksShort rfl (m5CpaSendPostClosedHC S K_on K_ro opk) tsSend _ (by cases opk <;> krfl)

private theorem eval_cpaSendPost_hon (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    checkHon1 (cpaResShpH S)
      (evalCompR pqAuthPrimIface pqPrimHooksHonest true tsSend
        (env1 ((((cpaM5StShpH n0N, cpaMetaShp n0N), sendShH), cpaIdealShpH n0N)))
        (cpaSendPostCoreC S K_on K_ro opk)) = true :=
  checkHon1_rawPrimLift1 pqPrimHooksHonest rfl (m5CpaSendPostClosedHC S K_on K_ro opk) tsSend _ _ (by cases opk <;> krfl)

private theorem eval_cpaRecv_dom (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    checkWp1 (t := embedTy RSM5) (respOnOutW, m5StShpW nNext) 2600000000 900000000 200000 0
      (evalCompR pqAuthPrimIface pqPrimHooksDom true (tsRecv opk)
        (env1 (((m5StShpW n0N, recvShW), idealShpW n0N)))
        (cpaRecvCoreC S K_on K_ro opk)) = true :=
  checkWp1_rawPrimLift1 pqPrimHooksDom rfl (m5CpaRecvClosedHC S K_on K_ro opk) (tsRecv opk) _ _ _ _ _ _ (by cases opk <;> krfl)

private theorem eval_cpaRecv_short (S : Setup) (K_on K_ro : ℕ) (opk : Bool) (i : Fin 3) :
    checkShort (evalCompR pqAuthPrimIface pqPrimHooksShort true (tsRecv opk)
      (env1 (((m5StShpW n0N, recvSh3 i), idealShpW n0N)))
      (cpaRecvCoreC S K_on K_ro opk)) = true :=
  checkShort_rawPrimLift1 pqPrimHooksShort rfl (m5CpaRecvClosedHC S K_on K_ro opk) (tsRecv opk) _ (by cases opk <;> fin_cases i <;> krfl)

private theorem eval_cpaRecv_hon (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    checkHon1 (t := embedTy RSM5) (respRecvOutH S, cpaM5StShpH nNext)
      (evalCompR pqAuthPrimIface pqPrimHooksHonest true (tsRecv opk)
        (env1 (((cpaM5StShpH n0N, recvShH), cpaIdealShpH n0N)))
        (cpaRecvCoreC S K_on K_ro opk)) = true :=
  checkHon1_rawPrimLift1 pqPrimHooksHonest rfl (m5CpaRecvClosedHC S K_on K_ro opk) (tsRecv opk) _ _ (by cases opk <;> krfl)

private theorem eval_cpaRecvShort_hon (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    checkHon1 (t := embedTy RSM5) (respRecvShortKemOutH S, cpaM5StShpH nNext)
      (evalCompR pqAuthPrimIface pqPrimHooksHonest true (tsRecv opk)
        (env1 (((cpaM5StShpH n0N, recvShShortH), cpaIdealShpH n0N)))
        (cpaRecvCoreC S K_on K_ro opk)) = true :=
  checkHon1_rawPrimLift1 pqPrimHooksHonest rfl (m5CpaRecvClosedHC S K_on K_ro opk) (tsRecv opk) _ _ (by cases opk <;> krfl)

private theorem eval_m5Corrupt_short (K : ℕ) :
    checkShort (evalCompR pqAuthPrimIface pqPrimHooksShort true [o1, o1]
      (.cons (m5StShpW n0N, NatB.ofN) .nil) (cpaBaseC fun mst u => m5CorruptB false K mst u)) = true := by
  unfold cpaBaseC
  exact checkShort_rawPrimLift1 (a := .prod authM5StateTy .nat) (b := RSM5)
    pqPrimHooksShort rfl _ [o1, o1] (m5StShpW n0N, NatB.ofN) (by krfl)

private theorem eval_cpaRoBody_dom (cap : ℕ) :
    checkWp2 respOffOutW (m5StShpW nNext, roBothAvlShpW nNext) 600000 0 0 15000000
      (evalCompR pqAuthPrimIface pqPrimHooksDom true [cK, cK]
        (.cons ((m5StShpW n0N, roBothAvlShpW n0N), bMaxM) .nil) (cpaRoBodyC cap)) = true := by krfl

private theorem eval_cpaRoRootBody_dom (cap : ℕ) :
    checkWp2 respOffOutW (m5StShpW nNext, roBothAvlShpW nNext) 600000 0 0 15000000
      (evalCompR pqAuthPrimIface pqPrimHooksDom true [cK, cK]
        (.cons ((m5StShpW n0N, roBothAvlShpW n0N), (bMaxM, bMaxM)) .nil)
        (cpaRoRootBodyC cap)) = true := by krfl

private theorem eval_cpaRoBody_hon (S : Setup) (cap : ℕ) :
    checkHon2 (respBaseOutH S) (cpaM5StShpH nNext, roBothAvlShpW nNext)
      (evalCompR pqAuthPrimIface pqPrimHooksHonest true [cK, cK]
        (.cons ((cpaM5StShpH n0N, roBothAvlShpW n0N), bMaxM) .nil)
        (cpaRoBodyC cap)) = true := by krfl

private theorem eval_cpaRoRootBody_hon (S : Setup) (cap : ℕ) :
    checkHon2 (respBaseOutH S) (cpaM5StShpH nNext, roBothAvlShpW nNext)
      (evalCompR pqAuthPrimIface pqPrimHooksHonest true [cK, cK]
        (.cons ((cpaM5StShpH n0N, roBothAvlShpW n0N), (bMaxM, bMaxM)) .nil)
        (cpaRoRootBodyC cap)) = true := by krfl

private theorem eval_syncBody_dom (cap : ℕ) :
    checkWp1 (roBothAvlShpW nNext) 759800 0 0 22274000
      (evalCompR pqAuthPrimIface pqPrimHooksDom true tsSync
        (.cons ((nNext, (bMaxM, (b32, (b32, b32)))),
          ((nNext, ((bMaxM, bMaxM), (b32, b32))), roBothAvlShpW n0N)) .nil)
        (syncBodyC (I := pqAuthPrimIface) cap)) = true := by krfl

private theorem eval_syncBody_hon (cap : ℕ) :
    checkWp1 (roBothAvlShpW nNext) 759800 0 0 22274000
      (evalCompR pqAuthPrimIface pqPrimHooksHonest true tsSync
        (.cons ((nNext, (bMaxM, (b32, (b32, b32)))),
          ((nNext, ((bMaxM, bMaxM), (b32, b32))), roBothAvlShpW n0N)) .nil)
        (syncBodyC (I := pqAuthPrimIface) cap)) = true := by krfl

private theorem lits_cpaChDone :
    compLitsLeBI pqAuthPrimIface rfl 4096 (rawPrimLift1 m5CpaChDoneLegC) = true := by
  rw [rawPrimLift1, compLitsLeBI_mapComp_tlAuthPrim]; krfl
private theorem lits_cpaRes : compLitsLeBI pqAuthPrimIface rfl 4096 cpaResCoreC = true := by
  rw [cpaResCoreC_eq, rawPrimLift1, compLitsLeBI_mapComp_tlAuthPrim]; krfl
private theorem lits_cpaFin (S : Setup) (K : ℕ) :
    compLitsLeBI pqAuthPrimIface rfl 4096 (cpaFinCoreC S K) = true := by
  rw [cpaFinCoreC_eq, rawPrimLift1, compLitsLeBI_mapComp_tlAuthPrim]; krfl
private theorem lits_cpaSendPre (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    compLitsLeBI pqAuthPrimIface rfl 4096 (cpaSendPreCoreC S K_on K_ro opk) = true := by
  rw [cpaSendPreCoreC_eq, rawPrimLift1, compLitsLeBI_mapComp_tlAuthPrim]; cases opk <;> krfl
private theorem lits_cpaSendPost (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    compLitsLeBI pqAuthPrimIface rfl 4096 (cpaSendPostCoreC S K_on K_ro opk) = true := by
  rw [cpaSendPostCoreC_eq, rawPrimLift1, compLitsLeBI_mapComp_tlAuthPrim]; cases opk <;> krfl
private theorem lits_cpaRecv (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    compLitsLeBI pqAuthPrimIface rfl 4096 (cpaRecvCoreC S K_on K_ro opk) = true := by
  rw [cpaRecvCoreC_eq, rawPrimLift1, compLitsLeBI_mapComp_tlAuthPrim]; cases opk <;> krfl
private theorem lits_cpaRoBody (cap : ℕ) :
    compLitsLeBI pqAuthPrimIface rfl 4096 (cpaRoBodyC cap) = true := by krfl
private theorem lits_cpaRoRootBody (cap : ℕ) :
    compLitsLeBI pqAuthPrimIface rfl 4096 (cpaRoRootBodyC cap) = true := by krfl
private theorem lits_syncBody (cap : ℕ) :
    compLitsLeBI pqAuthPrimIface rfl 4096 (syncBodyC (I := pqAuthPrimIface) cap) = true := by krfl
private theorem syncBody_noQ (cap : ℕ) :
    compQPred (fun _ => false) (syncBodyC (I := pqAuthPrimIface) cap) = true := by krfl
private theorem lits_cpaInitTail :
    compLitsLeBI pqAuthPrimIface rfl 4096 cpaInitTailC = true := by krfl
private theorem lits_m5Base (K : ℕ) :
    compLitsLeBI pqAuthPrimIface rfl 4096 (cpaBaseC fun mst u => m5InitPrin1KeyB false K mst u) = true ∧
    compLitsLeBI pqAuthPrimIface rfl 4096 (cpaBaseC fun mst u => m5CorruptB false K mst u) = true ∧
    compLitsLeBI pqAuthPrimIface rfl 4096 (cpaBaseC fun mst x => m5GenSpkB false K mst x) = true ∧
    compLitsLeBI pqAuthPrimIface rfl 4096 (cpaBaseC fun mst x => m5GenOpkB false K mst x) = true ∧
    compLitsLeBI pqAuthPrimIface rfl 4096 (cpaBaseC fun mst sk => m5RegisterB false mst sk) = true :=
  ⟨by rw [cpaBaseC, rawPrimLift1, compLitsLeBI_mapComp_tlAuthPrim]; krfl,
   by rw [cpaBaseC, rawPrimLift1, compLitsLeBI_mapComp_tlAuthPrim]; krfl,
   by rw [cpaBaseC, rawPrimLift1, compLitsLeBI_mapComp_tlAuthPrim]; krfl,
   by rw [cpaBaseC, rawPrimLift1, compLitsLeBI_mapComp_tlAuthPrim]; krfl,
   by rw [cpaBaseC, rawPrimLift1, compLitsLeBI_mapComp_tlAuthPrim]; krfl⟩

private theorem lits_cpaInitLeg {S : Setup} {qTot N0 : ℕ}
    (hq : min qTot S.N_send_tot ≤ N0) (hN : 4096 ≤ N0) :
    CompNatLitsOk pqAuthPrimIface N0 (AuthAtomicSmpOk N0) (rawPrimLift1 (m5CpaInitLegC S qTot)) := by
  dsimp only [rawPrimLift1, m5CpaInitLegC, mapComp, CompNatLitsOk, AuthAtomicSmpOk]
  exact ⟨⟨hq, trivial⟩, compNatLitsOk_of_leBI _ rfl hN _ (by rw [compLitsLeBI_mapComp_tlAuthPrim]; krfl)⟩

private theorem cpa_inRange_all (S : Setup) (b : QueryBudget) :
    compQPred (authPTagInRangeB tightWidths) (aeadCpaM5_1KeyKindProgH S b).init = true ∧
    compQPred (authPTagInRangeB tightWidths) (aeadCpaM5_1KeyKindProgH S b).handlePre = true ∧
    compQPred (authPTagInRangeB tightWidths) (aeadCpaM5_1KeyKindProgH S b).chDone = true ∧
    compQPred (authPTagInRangeB tightWidths) (aeadCpaM5_1KeyKindProgH S b).resume = true ∧
    compQPred (authPTagInRangeB tightWidths) (aeadCpaM5_1KeyKindProgH S b).handlePost = true ∧
    compQPred (authPTagInRangeB tightWidths) (aeadCpaM5_1KeyKindProgH S b).finish = true := by
  have h := cpaM5H_inRange S b
  exact ⟨compQPred_of_queriesIn authPTagInRangeB_of_prop _ h.init,
    compQPred_of_queriesIn authPTagInRangeB_of_prop _ h.handlePre,
    compQPred_of_queriesIn authPTagInRangeB_of_prop _ h.chDone,
    compQPred_of_queriesIn authPTagInRangeB_of_prop _ h.resume,
    compQPred_of_queriesIn authPTagInRangeB_of_prop _ h.handlePost,
    compQPred_of_queriesIn authPTagInRangeB_of_prop _ h.finish⟩

private def patSend : List CapPat :=
  [.tag o1, .tag o1, .minOnNdh, .minOnNdh, .tag o1, .minOnNdh, .tag o1, .minOnNdh, .tag o1,
   .minOnNdh, .minOnNdh, .tag o1, .tag o1, .minOnNdh, .minOnNdh, .minOnNdh, .tag r1, .tag r1]

private def patRecv (opk : Bool) : List CapPat :=
  [.tag o1, .minOnNdh] ++ List.replicate (if opk then 5 else 4) (.tag o1) ++
    [.minOnNdh, .minOnNdh, .tag r1, .tag r1, .tag o1, .tag o1, .minOnNdh, .minOnNdh, .minOnNdh, .minOnNdh]

private def patFin : List CapPat :=
  [.minOnNdh, .minOnNdh, .minOnNdh, .minOnNdh, .minOnNdh4, .minOnNdh4, .minOnNdh4, .minOnNdh4,
   .minOnNdh4, .tag o1, .tag o1, .tag o1, .tag o1, .tag o1, .tag o1, .tag o1]

private theorem capsOk_tsSend (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    CapsOk F (compLoopCaps pqAuthPrimIface (cpaSendPreCoreC S F.K_on F.K_ro opk)) tsSend ∧
    CapsOk F (compLoopCaps pqAuthPrimIface (cpaSendPostCoreC S F.K_on F.K_ro opk)) tsSend := by
  rw [cpaSendPreCoreC_eq, cpaSendPostCoreC_eq, rawPrimLift1, rawPrimLift1,
    compLoopCaps_mapComp_tlAuthPrim, compLoopCaps_mapComp_tlAuthPrim]
  cases opk <;>
    exact ⟨capsOk_of_patEq (S := S) (ps := patSend) (by krfl) rfl,
      capsOk_of_patEq (S := S) (ps := patSend) (by krfl) rfl⟩

private theorem capsOk_tsRecv (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    CapsOk F (compLoopCaps pqAuthPrimIface (cpaRecvCoreC S F.K_on F.K_ro opk)) (tsRecv opk) := by
  rw [cpaRecvCoreC_eq, rawPrimLift1, compLoopCaps_mapComp_tlAuthPrim]
  cases opk
  · exact capsOk_of_patEq (S := S) (ps := patRecv false) (by krfl) rfl
  · exact capsOk_of_patEq (S := S) (ps := patRecv true) (by krfl) rfl

private theorem capsOk_tsFin (S : Setup) (F : AuthKindFuels) :
    CapsOk F (compLoopCaps pqAuthPrimIface (cpaFinCoreC S F.K_on)) tsFin := by
  rw [cpaFinCoreC_eq, rawPrimLift1, compLoopCaps_mapComp_tlAuthPrim]
  exact capsOk_of_patEq (S := S) (ps := patFin) (by krfl) rfl

private theorem capsOk_cpaRes (F : AuthKindFuels) :
    CapsOk F (compLoopCaps pqAuthPrimIface cpaResCoreC) [] := by
  rw [cpaResCoreC_eq, rawPrimLift1, compLoopCaps_mapComp_tlAuthPrim]; exact capsOk_of_rawEq (by krfl)

private theorem capsOk_cpaRoBody (F : AuthKindFuels) :
    CapsOk F (compLoopCaps pqAuthPrimIface (cpaRoBodyC F.K_cap)) [cK, cK] ∧
    CapsOk F (compLoopCaps pqAuthPrimIface (cpaRoRootBodyC F.K_cap)) [cK, cK] :=
  ⟨capsOk_of_rawEq (by krfl), capsOk_of_rawEq (by krfl)⟩

private theorem capsOk_syncBody (F : AuthKindFuels) :
    CapsOk F (compLoopCaps pqAuthPrimIface (syncBodyC (I := pqAuthPrimIface) F.K_cap)) tsSync :=
  capsOk_of_rawEq (by krfl)

private theorem capsOk_m5Base (F : AuthKindFuels) :
    CapsOk F (compLoopCaps pqAuthPrimIface (cpaBaseC fun mst u => m5InitPrin1KeyB false F.K_on mst u)) [o1] ∧
    CapsOk F (compLoopCaps pqAuthPrimIface (cpaBaseC fun mst u => m5CorruptB false F.K_on mst u)) [o1, o1] ∧
    CapsOk F (compLoopCaps pqAuthPrimIface (cpaBaseC fun mst x => m5GenSpkB false F.K_on mst x)) [o1, o1] ∧
    CapsOk F (compLoopCaps pqAuthPrimIface (cpaBaseC fun mst x => m5GenOpkB false F.K_on mst x)) [o1] ∧
    CapsOk F (compLoopCaps pqAuthPrimIface (cpaBaseC fun mst sk => m5RegisterB false mst sk)) [] :=
  ⟨by rw [cpaBaseC, rawPrimLift1, compLoopCaps_mapComp_tlAuthPrim]; exact capsOk_of_rawEq (by krfl),
   by rw [cpaBaseC, rawPrimLift1, compLoopCaps_mapComp_tlAuthPrim]; exact capsOk_of_rawEq (by krfl),
   by rw [cpaBaseC, rawPrimLift1, compLoopCaps_mapComp_tlAuthPrim]; exact capsOk_of_rawEq (by krfl),
   by rw [cpaBaseC, rawPrimLift1, compLoopCaps_mapComp_tlAuthPrim]; exact capsOk_of_rawEq (by krfl),
   by rw [cpaBaseC, rawPrimLift1, compLoopCaps_mapComp_tlAuthPrim]; exact capsOk_of_rawEq (by krfl)⟩

private theorem capsOk_cpaInitLeg (S : Setup) (qTot : ℕ) (F : AuthKindFuels) :
    CapsOk F (compLoopCaps pqAuthPrimIface (rawPrimLift1 (m5CpaInitLegC S qTot))) [] := by
  rw [rawPrimLift1, compLoopCaps_mapComp_tlAuthPrim]; exact capsOk_of_rawEq (by krfl)

private theorem cpa_ro_noQ {Γ : List (Ty pqAtomicSig)} (cap : ℕ) :
    compQPred (fun _ => false) (shadowArmC (sh := shA) (cpaM5RoArmC (Γ := Γ) cap)) = true ∧
    compQPred (fun _ => false) (shadowArmC (sh := shA) (cpaM5RoRootArmC (Γ := Γ) cap)) = true := by
  constructor <;> (
    dsimp only [shadowArmC, cpaM5RoArmC, cpaM5RoRootArmC, roM5ShadowArmC, roRootM5ShadowArmC,
      Bool.false_eq_true, ↓reduceIte, compQPred]
    rw [compQPred_compRename]
    krfl)

private theorem cpa_init_noQ (S : Setup) (b : QueryBudget) :
    compQPred (fun _ => false) (cpaM5KindInitHC S b) = true := by krfl

private theorem cpa_cd_noQ :
    compQPred (fun _ => false) cpaM5KindChDoneHC = true := by krfl

end ShapesAndCerts

attribute [local irreducible] cpaResCoreC cpaFinCoreC cpaSendPreCoreC cpaSendPostCoreC
  cpaRecvCoreC cpaRoBodyC cpaRoRootBodyC

/-! ## §2. Compositional Arm Builders & Per-Phase Worst-Case / Short / Honest Semantics -/

section PhaseSemantics

private theorem cpa_ops_phases (S : Setup) (b : QueryBudget) :
    let R := canonAuthPrimR2 tightWidths (aeadCpaM5_1KeyKindProgH S b)
    CompOps (fun o => pqAuthMFOpB o = true) R.init ∧
    CompOps (fun o => pqAuthMFOpB o = true) R.handlePre ∧
    CompOps (fun o => pqAuthMFOpB o = true) R.chDone ∧
    CompOps (fun o => pqAuthMFOpB o = true) R.resume ∧
    CompOps (fun o => pqAuthMFOpB o = true) R.handlePost ∧
    CompOps (fun o => pqAuthMFOpB o = true) R.finish := by
  have h := redOps2_of_redOps2B (O := pqAtomicOps) pqAuthMFOpB
    (canonAuthPrimR2 tightWidths (aeadCpaM5_1KeyKindProgH S b))
    (by rw [redOps2B_canonAuthPrimR2_pqAuthMFOpB]; exact cpaM5H_pqAuthMFOpB S b)
  exact ⟨h.init, h.handlePre, h.chDone, h.resume, h.handlePost, h.finish⟩

private theorem compOkAt_syncM5_dom {w M N0 : ℕ} {F : AuthKindFuels}
    (hCtx : RegimeCtx w M N0 F) (hN : 2 ^ 32 ≤ N0) (hM : M ≤ 116508)
    {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ)
    (rsmE : Expr pqAtomicOps Γ (embedTy RSM5)) (roE : Expr pqAtomicOps Γ roBothAvlTy)
    (hrsmF : exprFitsW w sEnc rsmE ρ) (hroF : exprFitsW w sEnc roE ρ)
    (hrsmW : exprWork (pqAuthEMF w).opX rsmE ρ = 0) (hroW : exprWork (pqAuthEMF w).opX roE ρ = 0)
    (hMstW : SatW w M N0 (m5StShpW nNext) (rsmE.eval ρ).2)
    (hroS : SatW w M N0 (roBothAvlShpW n0N) (roE.eval ρ)) :
    DomOk w (syncM5ShadowRespC F.K_cap rsmE roE) ρ
      (fun p => p.1 = (rsmE.eval ρ).1 ∧ p.2.1 = (rsmE.eval ρ).2 ∧
        SatW w M N0 (roBothAvlShpW nNext) p.2.2)
      (45307800 + 44548000 * bits F.K_cap) :=
  compOkAt_syncM5ShadowResp
    (fun z hz hzs =>
      cert_prim_dom1 hCtx hM (eval_syncBody_dom F.K_cap) (capsOk_syncBody F)
        (tagsSmall_of_smallB (by omega) tsSync rfl)
        (compNatLitsOk_prim_of_leBI (by omega) _ (lits_syncBody F.K_cap))
        (.cons z .nil) ⟨hz, trivial⟩ ⟨hzs, trivial⟩ (fun _ h => h) (by clear * -; omega))
    ρ hF rsmE roE hrsmF hroF hrsmW hroW
    hMstW.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hMstW.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hroS

private theorem compOkAt_syncM5_hon {w M N0 : ℕ} {F : AuthKindFuels}
    (hCtx : RegimeCtx w M N0 F) (hN : 2 ^ 32 ≤ N0)
    {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ)
    (rsmE : Expr pqAtomicOps Γ (embedTy RSM5)) (roE : Expr pqAtomicOps Γ roBothAvlTy)
    (hrsmF : exprFitsW w sEnc rsmE ρ) (hroF : exprFitsW w sEnc roE ρ)
    (hrsmW : exprWork (pqAuthEMF w).opX rsmE ρ = 0) (hroW : exprWork (pqAuthEMF w).opX roE ρ = 0)
    (hMstH : SatW w M N0 (cpaM5StShpH nNext) (rsmE.eval ρ).2)
    (hroS : SatW w M N0 (roBothAvlShpW n0N) (roE.eval ρ)) :
    HonOk w
      (syncM5ShadowRespC F.K_cap rsmE roE) ρ
      (fun p => p.1 = (rsmE.eval ρ).1 ∧ p.2.1 = (rsmE.eval ρ).2 ∧
        SatW w M N0 (roBothAvlShpW nNext) p.2.2)
      (45307800 + 44548000 * bits F.K_cap) :=
  compOkAt_syncM5ShadowResp
    (fun z hz hzs =>
      compOkAt_of_checkWp1 pqAuthPrimIface rfl hCtx pqPrimHooksHonest_sound
        (eval_syncBody_hon F.K_cap) (capsOk_syncBody F) (tagsSmall_of_smallB (by omega) tsSync rfl)
        (compNatLitsOk_prim_of_leBI (by omega) _ (lits_syncBody F.K_cap))
        (.cons z .nil) ⟨hz, trivial⟩ ⟨hzs, trivial⟩ (fun _ h => h) (by clear * -; omega))
    ρ hF rsmE roE hrsmF hroF hrsmW hroW
    hMstH.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hMstH.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hroS

attribute [local irreducible] syncM5ShadowRespC

private theorem compOkAt_cpaBaseArm {w : ℕ} {A : AnsPred pqAuthPrimIface}
    {Q : ∀ g : pqAuthPrimIface.Tag, (pqAuthPrimIface.dom g).denote → Prop}
    {W : SiteD pqAtomicOps pqAuthPrimIface} {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5)
    {Γ : List (Ty pqAtomicSig)} (av : (embedTy arg).denote) (s : m5CpaShadowStHTy.denote)
    (ρ : Env Γ) {P1 : (embedTy RSM5).denote → Prop}
    {Pout : (authRespAtomicTy.prod m5CpaShadowStHTy).denote → Prop} {cap : ℕ}
    (hCore : CompOkAt pqAuthPrimIface w A Q W (cpaBaseC step) (.cons (s.1.1.1, av) .nil) P1 cap)
    (hF : EnvFitsW w sEnc (.cons av (.cons s ρ)))
    (hRet : ∀ y, P1 y → Pout (y.1, ((y.2, s.1.1.2), s.1.2), s.2)) :
    CompOkAt pqAuthPrimIface w A Q W (shadowArmC (sh := shA) (cpaM5BaseArmC step))
      (.cons av (.cons s ρ)) Pout cap := by
  have hInner : CompOkAt pqAuthPrimIface w A Q W (cpaM5BaseArmC step) (.cons av (.cons s.1 ρ))
      (fun u => Pout (u.1, u.2, s.2)) cap := by
    unfold cpaM5BaseArmC
    refine compOkAt_mono ?_ (fun _ h => h) (by omega : cap + 0 ≤ cap)
    exact compOkAt_bind ⟨hF.1, hF.2.1.1, hF.2.2⟩
      (compOkAt_liftM5Comp1_raw tlAuthPrim
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.fst (.var .zero)) fun mst =>
         _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.snd (.var (.succ .zero))) fun x =>
         step mst x)
        (.pair (.fst (.fst .v1)) .v0) (.cons av (.cons s.1 ρ))
        ⟨hF.1, hF.2.1.1, hF.2.2⟩ ⟨trivial, trivial⟩ rfl hCore)
      fun y _ hy => compOkAt_ret ⟨trivial, ⟨trivial, trivial⟩, trivial⟩ (hRet y hy) (by rfl)
  exact compOkAt_mono (compOkAt_shadowArmC (cpaM5BaseArmC step) av s.1 s.2 ρ hF hInner)
    (fun ⟨_, _, _⟩ ⟨h1, h2⟩ => by dsimp only at h2; subst h2; exact h1) le_rfl

private theorem compOkAt_cpaRoAny {w : ℕ} {A : AnsPred pqAuthPrimIface}
    {Q : ∀ g : pqAuthPrimIface.Tag, (pqAuthPrimIface.dom g).denote → Prop}
    {W : SiteD pqAtomicOps pqAuthPrimIface} {inT : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {arm : Comp pqAtomicOps pqAuthPrimIface (inT :: m5CpaShadowStTy :: Γ)
      (.prod authRespAtomicTy authM5ShadowStTy)}
    {body : Comp pqAtomicOps pqAuthPrimIface [.prod authM5ShadowStTy inT]
      (.prod authRespAtomicTy authM5ShadowStTy)}
    (hEq : arm = .bind (.ret (.pair (.fst .v1) .v0))
      (compRename (renHead (Γ := inT :: m5CpaShadowStTy :: Γ)) body))
    (x : inT.denote) (s : m5CpaShadowStHTy.denote) (ρ : Env Γ)
    {P1 : (authRespAtomicTy.prod authM5ShadowStTy).denote → Prop}
    {Pout : (authRespAtomicTy.prod m5CpaShadowStHTy).denote → Prop} {cap : ℕ}
    (hBody : CompOkAt pqAuthPrimIface w A Q W body (.cons (s.1.1, x) .nil) P1 cap)
    (hF : EnvFitsW w sEnc (.cons x (.cons s ρ)))
    (hRet : ∀ p, P1 p → Pout (p.1, (p.2, s.1.2), s.2)) :
    CompOkAt pqAuthPrimIface w A Q W
      (shadowArmC (sh := shA) (.bind arm (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v2))))))
      (.cons x (.cons s ρ)) Pout cap := by
  have hF1 : EnvFitsW w sEnc (.cons x (.cons s.1 ρ)) := ⟨hF.1, hF.2.1.1, hF.2.2⟩
  have hArm : CompOkAt pqAuthPrimIface w A Q W arm (.cons x (.cons s.1 ρ)) P1 cap := by
    rw [hEq]
    refine compOkAt_mono ?_ (fun _ h => h) (by omega : 0 + cap ≤ cap)
    exact compOkAt_bind (w1 := 0) (w2 := cap) hF1
      (compOkAt_ret (P := fun z => z = (s.1.1, x)) ⟨trivial, trivial⟩ rfl (by rfl))
      fun _ _ hzeq => by
        subst hzeq
        exact compOkAt_compRename_eq (renHead (Γ := inT :: m5CpaShadowStTy :: Γ)) (by krfl) hBody
  have hInner : CompOkAt pqAuthPrimIface w A Q W
      (.bind arm (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v2)))))
      (.cons x (.cons s.1 ρ)) (fun u => Pout (u.1, u.2, s.2)) cap :=
    compOkAt_mono (compOkAt_bind hF1 hArm fun p _ hp =>
      compOkAt_ret ⟨trivial, trivial, trivial⟩ (hRet p hp) (by rfl))
      (fun _ h => h) (by omega : cap + 0 ≤ cap)
  exact compOkAt_mono (compOkAt_shadowArmC _ x s.1 s.2 ρ hF hInner)
    (fun ⟨_, _, _⟩ ⟨h1, h2⟩ => by dsimp only at h2; subst h2; exact h1) le_rfl

private theorem cpa_sendQ_len_le {S : Setup} {n : ℕ} {t : AuthQuery S}
    (hq : ((authGame S).encQ t).length ≤ n) :
    (∀ u i bu m0 m1, t = .sendOPK u i bu m0 m1 → m0.length ≤ n / 9 ∧ m1.length ≤ n / 9) ∧
    (∀ u i bu m0 m1, t = .sendNoOPK u i bu m0 m1 → m0.length ≤ n / 9 ∧ m1.length ≤ n / 9) := by
  have henc : (BitCodec.encode t).length ≤ n := hq
  refine ⟨?_, ?_⟩ <;> (
    rintro u i bu m0 m1 rfl
    change (enc (_ : Nat) ++ enc u ++ enc i ++ enc bu ++ enc m0 ++ enc m1).length ≤ n at henc
    simp only [List.length_append, enc, encode_bytes_len] at henc; omega)

private theorem cpa_sendShM_sat {S : Setup} {w n N0 : ℕ} (hS : SetupFits32 S)
    (hN0 : 2 ^ 32 ≤ N0) (hn : n ≤ 2 ^ 20) {t : AuthQuery S} (hq : ((authGame S).encQ t).length ≤ n)
    {xv : authSendQAtomicTy.denote}
    (ht : (authCodec S).qenc t = .inr (.inr (.inr (.inr (.inl xv)))) ∨
          (authCodec S).qenc t = .inr (.inr (.inr (.inr (.inr (.inl xv)))))) :
    SatW w (n / 9) N0 sendShM xv := by
  obtain ⟨j, h3⟩ := authQueryOnShp3_sat (w := w) (M := n / 9) (idx := 0) hS hN0 hn t
    (by rcases ht with h | h <;> cases t <;> cases h <;> rfl) hq
  have hlen := cpa_sendQ_len_le hq
  rcases ht with h | h <;> cases t <;> cases h <;> (
    rename_i u i bu m0 m1
    have h3' : SatW w (n / 9) N0 sendShW (u.val, (i.val, (_root_.ReductionDsl.bundleV bu, (m0, m1)))) := by
      fin_cases j <;> exact h3
    obtain ⟨hm0, hm1⟩ := by first | exact hlen.1 _ _ _ _ _ rfl | exact hlen.2 _ _ _ _ _ rfl
    exact ⟨h3'.1, h3'.2.1, h3'.2.2.1,
      sat_pbDom (w := w) (by dsimp [linOfM, LinB.eval]; omega),
      sat_pbDom (w := w) (by dsimp [linOfM, LinB.eval]; omega)⟩)

private theorem cpa_cpaChOutW_props {w M N0 n : ℕ} (hM : M = n / 9) (hn : n ≤ 2 ^ 20)
    {ch : m5CpaChOutAtomTy.denote}
    (h : SatW w M N0 cpaChOutShpW ch) :
    cpaChOK n ch ∧ (BitCodec.encode ch).length ≤ 12000000 := by
  have had : ch.1.length ≤ 1080000 := by
    have h1 : ch.1.length ≤ (bC 1080000).eval M := h.1.1
    simp only [bC, LinB.const, LinB.eval] at h1; omega
  have hm0 : ch.2.1.length ≤ n / 9 := by
    have h0 : ch.2.1.length ≤ linOfM.eval M := h.2.1.1
    simp only [hM, linOfM, LinB.eval] at h0; omega
  have hm1 : ch.2.2.length ≤ n / 9 := by
    have h1 : ch.2.2.length ≤ linOfM.eval M := h.2.2.1
    simp only [hM, linOfM, LinB.eval] at h1; omega
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  rw [encode_prod_length, encode_prod_length,
    bytes_encode_length, bytes_encode_length, bytes_encode_length]
  omega

private theorem cpa_optCt_dom_sat {S : Setup} {w M N0 n : ℕ} (hn : n ≤ 2 ^ 20)
    {y : Option Bytes} (hy : ((cpaWire (authGame S)).cIn₂.encode y).length ≤ authNIO n) :
    SatW w M N0 (t := (.opt (PB authMaxWireLen))) (.any, bC 145635) y := by
  have hnio : authNIO n ≤ 1310720 := by unfold authNIO; omega
  cases y with
  | none => trivial
  | some ct =>
      have hlen : (BitCodec.encode ct).length + 1 ≤ authNIO n := hy
      rw [bytes_encode_length] at hlen
      exact sat_pbDom (w := w) (by dsimp [bC, LinB.const, LinB.eval]; omega)

private theorem cpa_optCt_hon_sat {w M N0 : ℕ} {ch : Bytes × Bytes × Bytes}
    (h0 : ch.2.1.length ≤ M) (h1 : ch.2.2.length ≤ M)
    {y : Option Bytes} (hy : CpaIn₂Honest ch y) :
    SatW w M N0 (t := (.opt (PB authMaxWireLen))) (.any, LinB.mk 24 1) y := by
  cases y with
  | none => trivial
  | some ct =>
      have hct := hy ct rfl
      exact sat_pbDom (w := w) (by dsimp [LinB.eval]; omega)

private def cpaOnWorkBound (S : Setup) (b : QueryBudget) (n : ℕ) : ℕ :=
  min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
    (9100 * (authM5CpaSplitNums S b).cOn + 4000000000 * (authKindCounts b 0 + 1) + 150 * (n + 1))

private def cpaOffWorkBound (S : Setup) (b : QueryBudget) (n : ℕ) : ℕ :=
  min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
    (10000 * (authM5CpaSplitNums S b).cOff + 30 * (n + 1) + 400000000)

private theorem cpa_onWork_le {S : Setup} {b : QueryBudget} {n c0 cM cOn cRo cCap : ℕ}
    (hq1 : 1 ≤ b.q_total) (h0 : c0 ≤ 3960000000) (hM : cM ≤ 500) (hOn : cOn ≤ 900000000)
    (hRo : cRo ≤ 230000) (hCap : cCap ≤ 45000000) :
    let F := FK S b
    c0 + cM * (n / 9) + cOn * F.K_on + cRo * F.K_ro + cCap * bits F.K_cap ≤
      cpaOnWorkBound S b n := by
  dsimp only [FK]
  have hKon : (AuthKindFuels.ofBudget S b).K_on = authKindCounts b 0 :=
    AuthKindFuels.K_on_eq_M_on S b
  have hKonQ : (AuthKindFuels.ofBudget S b).K_on ≤ b.q_total :=
    AuthKindFuels.K_on_le_q_total S b
  have hKroQ : (AuthKindFuels.ofBudget S b).K_ro ≤ b.q_total :=
    AuthKindFuels.K_ro_le_q_total S b
  have hBitsQ : bits (AuthKindFuels.ofBudget S b).K_cap ≤ b.q_total + 3 :=
    ofBudget_bits_K_cap_le S b
  have hm1 := Nat.mul_le_mul_right (n / 9) hM
  have hm2 := Nat.mul_le_mul_right (AuthKindFuels.ofBudget S b).K_on hOn
  have hm3 := Nat.mul_le_mul_right (AuthKindFuels.ofBudget S b).K_ro hRo
  have hm4 := Nat.mul_le_mul_right (bits (AuthKindFuels.ofBudget S b).K_cap) hCap
  have hdiv : 500 * (n / 9) ≤ 150 * (n + 1) := by clear * -; omega
  refine le_min (by clear * - hq1 h0 hKonQ hKroQ hBitsQ hm1 hm2 hm3 hm4 hdiv; omega) ?_
  dsimp only [cpaOnWorkBound, authM5CpaSplitNums]
  rw [← hKon]
  clear * - h0 hm1 hm2 hm3 hm4 hdiv; omega

private theorem cpa_offWork_le {S : Setup} {b : QueryBudget} {n : ℕ} :
    let F := FK S b
    600000 + 15000000 * (2 * bits F.K_cap + 2) ≤ cpaOffWorkBound S b n := by
  dsimp only [FK]
  have hBitsQ := ofBudget_bits_K_cap_le S b
  exact le_min (by omega) (by dsimp only [cpaOffWorkBound, authM5CpaSplitNums]; omega)

private theorem mem_gsupp_wireEval_bind {ι : Type} {T : OracleSpec ι} {I : _root_.ReductionDsl.Iface pqAtomicSig T}
    {A : AnsPred I} {Γ : List (Ty pqAtomicSig)} {t₁ t₂ : Ty pqAtomicSig}
    {c₁ : Comp pqAtomicOps I Γ t₁} {c₂ : Comp pqAtomicOps I (t₁ :: Γ) t₂}
    {ρ : Env Γ} {y : t₂.denote}
    (h : y ∈ gsupp I A (wireEval (.bind c₁ c₂) ρ)) :
    ∃ x ∈ gsupp I A (wireEval c₁ ρ), y ∈ gsupp I A (wireEval c₂ (.cons x ρ)) :=
  mem_gsupp_bind h

private theorem mem_gsupp_wireEval_ret {ι : Type} {T : OracleSpec ι} {I : _root_.ReductionDsl.Iface pqAtomicSig T}
    {A : AnsPred I} {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ t} {ρ : Env Γ} {y : t.denote}
    (h : y ∈ gsupp I A (wireEval (.ret e) ρ)) : y = e.eval ρ :=
  mem_gsupp_pure h

private theorem gsupp_wireEval_ret_imp {ι : Type} {T : OracleSpec ι} {I : _root_.ReductionDsl.Iface pqAtomicSig T}
    {A : AnsPred I} {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ t} {ρ : Env Γ} {P : t.denote → Prop} (h : P (e.eval ρ)) :
    ∀ y ∈ gsupp I A (wireEval (.ret e) ρ), P y :=
  fun _ hy => (mem_gsupp_pure hy).symm ▸ h

private theorem canonAuCpaM5R2_init_eq (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) :
    (canonAuCpaM5R2 S b w hw0).init =
      reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (aeadCpaM5_1KeyKindProgH S b).init) := rfl

private theorem canonAuCpaM5R2_resume_eq (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) :
    (canonAuCpaM5R2 S b w hw0).resume =
      reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (aeadCpaM5_1KeyKindProgH S b).resume) := rfl

private theorem canonAuCpaM5R2_handlePost_eq (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) :
    (canonAuCpaM5R2 S b w hw0).handlePost =
      reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (aeadCpaM5_1KeyKindProgH S b).handlePost) := rfl

private theorem canonAuCpaM5R2_handlePre_eq (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) :
    (canonAuCpaM5R2 S b w hw0).handlePre =
      reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (aeadCpaM5_1KeyKindProgH S b).handlePre) := rfl

private theorem compQFit_cpaRes_bind {S : Setup} {b : QueryBudget} {w cap : ℕ}
    {W : SiteD pqAtomicOps pqAuthPrimIface} {P : _ → Prop}
    {s : m5CpaShadowStHTy.denote} {pv : m5CpaPayloadAtomTy.denote} {y : Option Bytes}
    (hF0 : EnvFitsW w sEnc (.cons s (.cons pv (.cons (t := .opt (PB authMaxWireLen)) y .nil))))
    (hOK : CompOkAt pqAuthPrimIface w pqPrimShortRawAns AuthPTagDomQ W (rawPrimLift1 m5CpaResumeLegHC)
      (.cons (((s.1.1.1, s.1.2), (pv, y)), s.2) .nil) P cap) :
    compQFit pqPrimShortRawAns AuthPTagDomQ (aeadCpaM5_1KeyKindProgH S b).resume
      (.cons s (.cons pv (.cons (t := .opt (PB authMaxWireLen)) y .nil))) :=
  ⟨(compOkAt_liftM5Comp1_raw tlAuthPrim m5CpaResumeLegHC
      (.pair (.pair (.pair (.fst (.fst (.fst .v0))) (.snd (.fst .v0))) (.pair .v1 .v2)) (.snd .v0))
      (.cons s (.cons pv (.cons (t := .opt (PB authMaxWireLen)) y .nil))) hF0
      ⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩, trivial⟩ rfl hOK).2.2.1,
   fun _ _ => trivial⟩

section IrredCpaInitRes
attribute [local irreducible] wireEval gsupp exactX compFitsW compQFit m5CpaResumeLegHC

private theorem cpa_init_all {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    let hw0 := hw0OfSide hs
    let Rd := canonAuCpaM5R2 S b w hw0
    let Ans := pqPrimReSampAns w hw0
    compFitsW w sEnc Ans Rd.init (.cons () .nil) ∧
    (∀ v ∈ gsupp (kiPrJ w hw0) Ans (wireEval Rd.init (.cons () .nil)),
      SatW w 0 (authN0 b 0) (cpaStW n0N) v.2) ∧
    compQFit (I := kiPrJ w hw0) Ans (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      Rd.init (.cons () .nil) ∧
    compQFit (I := kiPrJ w hw0) (pqPrimShortReSampAns w hw0) AuthPTagDomQ
      Rd.init (.cons () .nil) ∧
    exactX Ans (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
      Rd.init (.cons () .nil) ≤ 1000000000 ∧
    (∀ v ∈ gsupp (kiPrJ w hw0) HonestPrimAnsR (wireEval Rd.init (.cons () .nil)),
      SatW w 0 (authN0 b 0) (cpaStH n0N) v.2) := by
  intro hw0 Rd Ans; dsimp only [Rd]; rw [canonAuCpaM5R2_init_eq]
  have hCtx := auth_ctx hs (M := 0) (k := 0) (Nat.zero_le _) (Nat.zero_le _)
  have hN := authN0_ge32 b 0
  have hqN : min b.q_total S.N_send_tot ≤ authN0 b 0 := by unfold authN0; omega
  have hF0 : EnvFitsW w sEnc (.cons (t := (.unit : Ty pqAtomicSig)) () .nil) := ⟨trivial, trivial⟩
  have hInitC : DomOk w (cpaM5KindInitC S b) (.cons (t := (.unit : Ty pqAtomicSig)) () .nil)
      (fun u => SatW w 0 (authN0 b 0) ((), ((m5StShpW n0N, roBothAvlShpW n0N), cpaMetaShp n0N)) u)
      1000000000 := by
    dsimp only [cpaM5KindInitC]
    refine compOkAt_mono
      (compOkAt_bind hF0
        (compOkAt_liftM5Comp1_raw tlAuthPrim (m5CpaInitLegC S b.q_total) .v0
          (.cons (t := (.unit : Ty pqAtomicSig)) () .nil) hF0 trivial rfl
          (cert_prim_dom1 hCtx (Nat.zero_le _) (eval_cpaInitLeg_dom S b.q_total)
            (capsOk_cpaInitLeg S b.q_total _) trivial (lits_cpaInitLeg hqN (by omega))
            (.cons (t := (.unit : Ty pqAtomicSig)) () .nil) hF0 ⟨trivial, trivial⟩
            (cap := 900000) (fun _ h => h) (by clear * -; omega)))
        fun x hfx hx =>
          cert_prim_dom1 hCtx (Nat.zero_le _) eval_cpaInitTail_dom trivial trivial
            (compNatLitsOk_prim_of_leBI (by omega) _ lits_cpaInitTail)
            (.cons (t := embedTy (.prod .unit (.prod authM5StateTy m5CpaMetaTy))) x
              (.cons (t := (.unit : Ty pqAtomicSig)) () .nil))
            ⟨hfx, hF0⟩ ⟨hx, trivial, trivial⟩ (cap := 700000) (fun _ h => h) (by clear * -; omega))
      (fun _ h => h) (by clear * -; omega)
  have hRaw : DomOk w (aeadCpaM5_1KeyKindProgH S b).init (.cons () .nil)
      (fun u => SatW w 0 (authN0 b 0) (cpaStW n0N) u.2)
      1000000000 := by
    dsimp only [aeadCpaM5_1KeyKindProgH, cpaM5KindInitHC]
    exact compOkAt_mono
      (compOkAt_shadowInitC (cpaM5KindInitC S b) .nil
        (.cons (t := (.unit : Ty pqAtomicSig)) () .nil) hF0 hInitC (fun _ _ => trivial) (fun _ => rfl))
      (fun _ hu => ⟨hu.1.2, hu.2.symm ▸ ⟨Nat.zero_le _, fun _ h => nomatch h⟩⟩) le_rfl
  have hAll := prim_reSamp_dom_short hs (aeadCpaM5_1KeyKindProgH S b).init (.cons () .nil)
    (cpa_inRange_all S b).1 (cpa_ops_phases S b).1 hF0 hRaw
    (compQFit_of_noQueriesB (aeadCpaM5_1KeyKindProgH S b).init (cpa_init_noQ S b) (.cons () .nil))
  have hHon : ∀ v ∈ gsupp (kiPrJ w hw0) HonestPrimAnsR
      (wireEval (reSampC (pqBaseSampFn w hw0)
        (canonAuthPrimC tightWidths (aeadCpaM5_1KeyKindProgH S b).init)) (.cons () .nil)),
      SatW w 0 (authN0 b 0) (cpaStH n0N) v.2 := by
    refine gsupp_canonAuthPrimC_reSamp_honest hw0 _ (cpa_inRange_all S b).1 ?_
    obtain ⟨_, hLeg⟩ := cert_prim_hon1 hCtx (eval_cpaInitLeg_hon S b.q_total)
      (capsOk_cpaInitLeg S b.q_total _) trivial (lits_cpaInitLeg hqN (by omega))
      (.cons (t := (.unit : Ty pqAtomicSig)) () .nil) hF0 ⟨trivial, trivial⟩
    have hLegL := compOkAt_liftM5Comp1_raw tlAuthPrim (m5CpaInitLegC S b.q_total) .v0
      (.cons (t := (.unit : Ty pqAtomicSig)) () .nil) hF0 trivial rfl hLeg
    intro v hv
    dsimp only [aeadCpaM5_1KeyKindProgH, cpaM5KindInitHC, shadowInitC, cpaM5KindInitC] at hv
    obtain ⟨u, hu, hvu⟩ := mem_gsupp_wireEval_bind hv; cases mem_gsupp_wireEval_ret hvu
    obtain ⟨x, hx, hux⟩ := mem_gsupp_wireEval_bind hu
    have hfx : ValFitsW w sEnc _ x :=
      Computational.Proofs.WordRAM.Compile.CompFitsVal.compFitsW_val w sEnc _ _ _ hF0 hLegL.1 x hx
    obtain ⟨_, hTail⟩ := cert_prim_hon1 hCtx eval_cpaInitTail_hon trivial trivial
      (compNatLitsOk_prim_of_leBI (by omega) _ lits_cpaInitTail)
      (.cons (t := embedTy (.prod .unit (.prod authM5StateTy m5CpaMetaTy))) x
        (.cons (t := (.unit : Ty pqAtomicSig)) () .nil)) ⟨hfx, hF0⟩
      ⟨hLegL.2.1 x hx, trivial, trivial⟩
    exact ⟨(hTail.2.1 u hux).2, Nat.zero_le _, fun _ h => nomatch h⟩
  exact ⟨hAll.1, hAll.2.1, hAll.2.2.1, hAll.2.2.2.1, hAll.2.2.2.2, hHon⟩

private theorem cpa_cd_all {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : k ≤ 2 * b.q_total + 1)
    (s : m5CpaShadowStHTy.denote) (c₀ : Bool)
    (hS : SatW w 0 (authN0 b k) (cpaStW n0N) s) :
    let hw0 := hw0OfSide hs
    let Rd := canonAuCpaM5R2 S b w hw0
    let Ans := pqPrimReSampAns w hw0
    compFitsW w sEnc Ans Rd.chDone (.cons s (.cons c₀ .nil)) ∧
    (∀ v ∈ gsupp (kiPrJ w hw0) Ans (wireEval Rd.chDone (.cons s (.cons c₀ .nil))),
      cpaChOK n v ∧ (BitCodec.encode v).length ≤ 1000) ∧
    compQFit (I := kiPrJ w hw0) Ans (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      Rd.chDone (.cons s (.cons c₀ .nil)) ∧
    compQFit (I := kiPrJ w hw0) (pqPrimShortReSampAns w hw0) AuthPTagDomQ
      Rd.chDone (.cons s (.cons c₀ .nil)) ∧
    exactX Ans (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
      Rd.chDone (.cons s (.cons c₀ .nil)) ≤ 1000000000 := by
  have hw0 := hw0OfSide hs
  have hCtx := auth_ctx hs (M := 0) (k := k) (Nat.zero_le _) (hk.trans (Nat.le_succ _))
  have hN := authN0_ge32 b k
  have hFs : ValFitsW w sEnc m5CpaShadowStHTy s := valFitsW_of_sat_rshp hCtx cpaStW_caps hS
  have hF0 : EnvFitsW w sEnc
      (.cons (t := m5CpaShadowStHTy) s (.cons (t := (.bool : Ty pqAtomicSig)) c₀ .nil)) :=
    ⟨hFs, trivial, trivial⟩
  have hRaw : DomOk w (aeadCpaM5_1KeyKindProgH S b).chDone (.cons s (.cons c₀ .nil))
      (fun ch => cpaChOK n ch ∧ (BitCodec.encode ch).length ≤ 1000) 1000000000 := by
    dsimp only [aeadCpaM5_1KeyKindProgH, cpaM5KindChDoneHC]
    refine compOkAt_shadowFstC cpaM5KindChDoneC s.1 s.2 (.cons c₀ .nil) hF0 ?_
    dsimp only [cpaM5KindChDoneC]
    refine compOkAt_liftM5Comp1_raw tlAuthPrim m5CpaChDoneLegC .unit
      (.cons (t := m5CpaShadowStTy) s.1 (.cons (t := (.bool : Ty pqAtomicSig)) c₀ .nil))
      ⟨hFs.1, trivial, trivial⟩ trivial rfl ?_
    exact cert_prim_dom1 hCtx (Nat.zero_le _) eval_cpaChDone_dom trivial trivial
      (compNatLitsOk_prim_of_leBI (by omega) _ lits_cpaChDone)
      (.cons () .nil) ⟨trivial, trivial⟩ ⟨trivial, trivial⟩
      (fun ch hc => by
        have had : ch.1.length = 0 := Nat.eq_zero_of_le_zero hc.1.1
        have hm0 : ch.2.1.length = 0 := Nat.eq_zero_of_le_zero hc.2.1.1
        have hm1 : ch.2.2.length = 0 := Nat.eq_zero_of_le_zero hc.2.2.1
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [encode_prod_length, encode_prod_length,
          bytes_encode_length, bytes_encode_length, bytes_encode_length]
        omega) (by clear * -; omega)
  have hAll := prim_reSamp_dom_short hs (aeadCpaM5_1KeyKindProgH S b).chDone (.cons s (.cons c₀ .nil))
    (cpa_inRange_all S b).2.2.1 (cpa_ops_phases S b).2.2.1 hF0 hRaw
    (compQFit_of_noQueriesB (aeadCpaM5_1KeyKindProgH S b).chDone cpa_cd_noQ (.cons s (.cons c₀ .nil)))
  exact ⟨hAll.1, hAll.2.1, hAll.2.2.1, hAll.2.2.2.1, hAll.2.2.2.2⟩

private theorem cpa_res_all {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : k ≤ 2 * b.q_total + 1)
    (pv : m5CpaPayloadAtomTy.denote) (s : m5CpaShadowStHTy.denote) (y : Option Bytes)
    (hS : SatW w 0 (authN0 b k) (cpaStW n0N) s)
    (hPv : SatW w (n / 9) (authN0 b k) (cpaPayShpW n0N) pv)
    (hy : ((cpaWire (authGame S)).cIn₂.encode y).length ≤ authNIO n) :
    let hw0 := hw0OfSide hs
    let Rd := canonAuCpaM5R2 S b w hw0
    let Ans := pqPrimReSampAns w hw0
    compFitsW w sEnc Ans Rd.resume (.cons s (.cons pv (.cons y .nil))) ∧
    (∀ v ∈ gsupp (kiPrJ w hw0) Ans (wireEval Rd.resume (.cons s (.cons pv (.cons y .nil)))),
      SatW w (n / 9) (authN0 b k) respOnOutW v.1 ∧
      SatW w 0 (authN0 b (k + 1)) (cpaStW n0N) v.2) ∧
    compQFit (I := kiPrJ w hw0) Ans (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) Rd.resume
      (.cons s (.cons pv (.cons y .nil))) ∧
    compQFit (I := kiPrJ w hw0) (pqPrimShortReSampAns w hw0) AuthPTagDomQ Rd.resume
      (.cons s (.cons pv (.cons y .nil))) ∧
    exactX Ans (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap) Rd.resume
      (.cons s (.cons pv (.cons y .nil))) ≤ authM5CpaXR n := by
  intro hw0 Rd Ans; dsimp only [Rd]; rw [canonAuCpaM5R2_resume_eq]
  have hn : n ≤ 2 ^ 20 := hs.2.2.1
  have hM : n / 9 ≤ 116508 := by omega
  have hCtx := auth_ctx hs (M := n / 9) (k := k) (by omega) (hk.trans (Nat.le_succ _))
  have hN := authN0_ge32 b k
  have hSM := sat_rshp_mono_noM (M2 := n / 9) cpaStW_noM le_rfl hS
  have hFs : ValFitsW w sEnc m5CpaShadowStHTy s := valFitsW_of_sat_rshp hCtx cpaStW_caps hSM
  have hFpv : ValFitsW w sEnc m5CpaPayloadAtomTy pv := valFitsW_of_sat_rshp hCtx cpaPayW_caps hPv
  have hOy := cpa_optCt_dom_sat (w := w) (M := n / 9) (N0 := authN0 b k) hn hy
  have hFy : ValFitsW w sEnc (.opt (PB authMaxWireLen)) y :=
    valFitsW_of_sat_rshp hCtx (by krfl) hOy
  have hF0 : EnvFitsW w sEnc (.cons (t := m5CpaShadowStHTy) s (.cons (t := m5CpaPayloadAtomTy) pv
      (.cons (t := (.opt (PB authMaxWireLen) : Ty pqAtomicSig)) y .nil))) :=
    ⟨hFs, hFpv, hFy, trivial⟩
  let wRes := 200000000 + 10 * (n / 9)
  have hCoreD := cert_prim_domM hCtx hM eval_cpaRes_dom (capsOk_cpaRes _) trivial
    (compNatLitsOk_prim_of_leBI (by omega) _ lits_cpaRes)
    (.cons (((s.1.1.1, s.1.2), (pv, y)), s.2) .nil)
    ⟨⟨⟨⟨hFs.1.1.1, hFs.1.2⟩, ⟨hFpv, hFy⟩⟩, hFs.2⟩, trivial⟩
    ⟨⟨⟨⟨hSM.1.1.1, hSM.1.2⟩, ⟨hPv, hOy⟩⟩, hSM.2⟩, trivial⟩
    (cap := wRes) (fun _ h => h) (by dsimp only [wRes]; clear * -; omega)
  rw [cpaResCoreC_eq] at hCoreD
  have hRaw : DomOk w (aeadCpaM5_1KeyKindProgH S b).resume
      (.cons s (.cons pv (.cons y .nil)))
      (fun v => SatW w (n / 9) (authN0 b k) respOnOutW v.1 ∧
        SatW w 0 (authN0 b (k + 1)) (cpaStW n0N) v.2)
      (authM5CpaXR n) := by
    dsimp only [aeadCpaM5_1KeyKindProgH, cpaM5KindResumeHC]
    refine compOkAt_mono ?_ (fun _ h => h)
      (by unfold authM5CpaXR; have := authNIO_ge_n n; clear * - this hM; omega :
        wRes + 0 ≤ authM5CpaXR n)
    refine compOkAt_bind (w1 := wRes) hF0
      (compOkAt_liftM5Comp1_raw tlAuthPrim m5CpaResumeLegHC
        (.pair (.pair (.pair (.fst (.fst (.fst .v0))) (.snd (.fst .v0))) (.pair .v1 .v2)) (.snd .v0))
        (.cons s (.cons pv (.cons y .nil))) hF0
        ⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩, trivial⟩ rfl hCoreD)
      fun _ _ hz => compOkAt_ret ⟨trivial, ⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩
        ⟨hz.1.1.1, sat_rshp_step cpaStW_shift cpaStW_noM (authN0_succ b k).le
          ⟨⟨⟨hz.1.1.2, sat_rshp_to_next_noM roBoth_noM roBoth_le hSM.1.1.2⟩, hz.1.2⟩, hz.2⟩⟩
        (by rfl)
  obtain ⟨_, hOK⟩ := compOkAt_of_checkShort pqAuthPrimIface rfl hCtx (pqPrimHooksShort_sound hM)
    eval_cpaRes_short (capsOk_cpaRes _) trivial
    (compNatLitsOk_prim_of_leBI (by omega) _ lits_cpaRes)
    (.cons (((s.1.1.1, s.1.2), (pv, y)), s.2) .nil)
    ⟨⟨⟨⟨hFs.1.1.1, hFs.1.2⟩, ⟨hFpv, hFy⟩⟩, hFs.2⟩, trivial⟩
    ⟨⟨⟨⟨hSM.1.1.1, hSM.1.2⟩, ⟨hPv, hOy⟩⟩, hSM.2⟩, trivial⟩
  rw [cpaResCoreC_eq] at hOK
  have hAll := prim_reSamp_dom_short hs (aeadCpaM5_1KeyKindProgH S b).resume
    (.cons s (.cons pv (.cons y .nil))) (cpa_inRange_all S b).2.2.2.1
    (cpa_ops_phases S b).2.2.2.1 hF0 hRaw (compQFit_cpaRes_bind hF0 hOK)
  exact ⟨hAll.1, hAll.2.1, hAll.2.2.1, hAll.2.2.2.1, hAll.2.2.2.2⟩

end IrredCpaInitRes

private theorem cpa_fin_all {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : k ≤ 2 * b.q_total + 1)
    (s : m5CpaShadowStHTy.denote) (c₀ : Bool) (y : Option Bytes)
    (hS : SatW w 0 (authN0 b k) (cpaStW n0N) s)
    (hy : ((cpaWire (authGame S)).cIn₂.encode y).length ≤ authNIO n) :
    let hw0 := hw0OfSide hs
    let Rd := canonAuCpaM5R2 S b w hw0
    let Ans := pqPrimReSampAns w hw0
    compFitsW w sEnc Ans Rd.finish (.cons s (.cons c₀ (.cons y .nil))) ∧
    compQFit (I := kiPrJ w hw0) Ans (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) Rd.finish
      (.cons s (.cons c₀ (.cons y .nil))) ∧
    compQFit (I := kiPrJ w hw0) (pqPrimShortReSampAns w hw0) AuthPTagDomQ Rd.finish
      (.cons s (.cons c₀ (.cons y .nil))) ∧
    exactX Ans (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap) Rd.finish
      (.cons s (.cons c₀ (.cons y .nil))) ≤ authM5CpaXF b n := by
  have hw0 := hw0OfSide hs
  have hCtx := auth_ctx hs (M := 0) (k := k) (Nat.zero_le _) (hk.trans (Nat.le_succ _))
  have hN := authN0_ge32 b k
  have hFs : ValFitsW w sEnc m5CpaShadowStHTy s := valFitsW_of_sat_rshp hCtx cpaStW_caps hS
  have hFy : ValFitsW w sEnc (.opt (PB authMaxWireLen)) y :=
    valFitsW_of_sat_rshp hCtx (by krfl)
      (cpa_optCt_dom_sat (w := w) (M := 0) (N0 := authN0 b k) hs.2.2.1 hy)
  let ρ1 : Env [m5CpaShadowStTy, (.bool : Ty pqAtomicSig),
      (.opt (PB authMaxWireLen) : Ty pqAtomicSig)] := .cons s.1 (.cons c₀ (.cons y .nil))
  have hF0 : EnvFitsW w sEnc (.cons (t := m5CpaShadowStHTy) s
      (.cons (t := (.bool : Ty pqAtomicSig)) c₀
        (.cons (t := (.opt (PB authMaxWireLen) : Ty pqAtomicSig)) y .nil))) :=
    ⟨hFs, trivial, hFy, trivial⟩
  have hF1 : EnvFitsW w sEnc ρ1 := ⟨hFs.1, trivial, hFy, trivial⟩
  have hAf : exprFitsW w sEnc
      (Expr.pair (.fst (.fst .v0)) (.pair .v1 (.snd (.snd (.snd .v0)))) : Expr pqAtomicOps _ _)
      ρ1 := ⟨trivial, ⟨trivial, trivial⟩⟩
  let F := FK S b
  have hKon : F.K_on = authKindCounts b 0 := AuthKindFuels.K_on_eq_M_on S b
  have hCoreD := compOkAt_of_checkFin pqAuthPrimIface rfl hCtx
    (pqPrimHooksDom_sound_plus hCtx.hw192 (Nat.zero_le _))
    (eval_cpaFin_dom S F.K_on) (capsOk_tsFin S F) (tagsSmall_of_smallB (by omega) tsFin rfl)
    (compNatLitsOk_prim_of_leBI (by omega) _ (lits_cpaFin S F.K_on))
    (.cons (s.1.1.1, (c₀, s.1.2.2.2)) .nil) ⟨⟨hFs.1.1.1, trivial, trivial⟩, trivial⟩
    ⟨⟨hS.1.1.1, trivial, trivial⟩, trivial⟩ (cap := authM5CpaXF b n) (by
      unfold authM5CpaXF; rw [hKon]
      have hsq : authKindCounts b 0 * authKindCounts b 0 ≤
          authKindCounts b 0 * (authKindCounts b 0 + 1) :=
        Nat.mul_le_mul_left _ (Nat.le_succ _)
      have hlin : authKindCounts b 0 ≤ authKindCounts b 0 * (authKindCounts b 0 + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      clear * - hsq hlin; omega)
  rw [cpaFinCoreC_eq] at hCoreD
  have hRaw : DomOk w (aeadCpaM5_1KeyKindProgH S b).finish
      (.cons s (.cons c₀ (.cons y .nil))) (fun _ => True) (authM5CpaXF b n) := by
    dsimp only [aeadCpaM5_1KeyKindProgH, cpaM5KindFinishHC]
    refine compOkAt_shadowFstC (cpaM5KindFinishC S F) s.1 s.2 (.cons c₀ (.cons y .nil)) hF0 ?_
    dsimp only [cpaM5KindFinishC]
    exact compOkAt_liftM5Comp1_raw tlAuthPrim (finalizeAuthM5ClosedKC false S F.K_on)
      (.pair (.fst (.fst .v0)) (.pair .v1 (.snd (.snd (.snd .v0))))) ρ1 hF1 hAf rfl hCoreD
  obtain ⟨_, hOK⟩ := compOkAt_of_checkShort pqAuthPrimIface rfl hCtx
    (pqPrimHooksShort_sound (Nat.zero_le _)) (eval_cpaFin_short S F.K_on) (capsOk_tsFin S F)
    (tagsSmall_of_smallB (by omega) tsFin rfl)
    (compNatLitsOk_prim_of_leBI (by omega) _ (lits_cpaFin S F.K_on))
    (.cons (s.1.1.1, (c₀, s.1.2.2.2)) .nil) ⟨⟨hFs.1.1.1, trivial, trivial⟩, trivial⟩
    ⟨⟨hS.1.1.1, trivial, trivial⟩, trivial⟩
  rw [cpaFinCoreC_eq] at hOK
  have hLift := compOkAt_liftM5Comp1_raw tlAuthPrim (finalizeAuthM5ClosedKC false S F.K_on)
    (.pair (.fst (.fst .v0)) (.pair .v1 (.snd (.snd (.snd .v0))))) ρ1 hF1 hAf rfl hOK
  have hAll := prim_reSamp_dom_short hs (aeadCpaM5_1KeyKindProgH S b).finish
    (.cons s (.cons c₀ (.cons y .nil)))
    (cpa_inRange_all S b).2.2.2.2.2 (cpa_ops_phases S b).2.2.2.2.2 hF0 hRaw
    (compOkAt_shadowFstC (cpaM5KindFinishC S F) s.1 s.2 (.cons c₀ (.cons y .nil)) hF0 hLift).2.2.1
  exact ⟨hAll.1, hAll.2.2.1, hAll.2.2.2.1, hAll.2.2.2.2⟩

private theorem compQFit_shadowBindC_sync {a σR sh t r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (pre : Comp pqAtomicOps pqAuthPrimIface (a :: σR :: sh :: Γ) (.prod t sh))
    (post : Comp pqAtomicOps pqAuthPrimIface (t :: a :: σR :: Γ) (.prod r σR))
    (av : a.denote) (s : (σR.prod sh).denote) (ρ : Env Γ)
    (hPre : compQFit pqPrimShortRawAns AuthPTagDomQ pre (.cons av (.cons s.1 (.cons s.2 ρ))))
    (hPost : ∀ z, compQFit pqPrimShortRawAns AuthPTagDomQ post (.cons z (.cons av (.cons s.1 ρ)))) :
    compQFit pqPrimShortRawAns AuthPTagDomQ (shadowBindC pre post) (.cons av (.cons s ρ)) := by
  unfold shadowBindC
  refine ⟨trivial, fun _ h1 => ?_⟩; cases mem_gsupp_pure h1
  refine ⟨trivial, fun _ h2 => ?_⟩; cases mem_gsupp_pure h2
  refine ⟨compQFit_compRename_eq _ (pullEnv_of_get _ _ _ fun _ v => by
    cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v <;> rfl) hPre,
    fun z _ => ⟨⟨trivial, fun _ ht => by
      cases mem_gsupp_pure ht
      exact compQFit_compRename_eq _ (pullEnv_of_get _ _ _ fun _ v => by
        cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v <;> rfl)
        (hPost z.1)⟩, fun _ _ => trivial⟩⟩

private abbrev CpaDomP1 (S : Setup) (b : QueryBudget) (w n k : ℕ) (t : AuthQuery S)
    (u : (authRespAtomicTy.prod m5CpaShadowStHTy).denote) : Prop :=
  SatW w (n / 9) (authN0 b k) (if (authGame S).kind t = 0 then respOnOutW else respOffOutW) u.1 ∧
  SatW w 0 (authN0 b (k + 1)) (cpaStW n0N) u.2

private abbrev CpaDomP2 (S : Setup) (b : QueryBudget) (w n k : ℕ) (t : AuthQuery S)
    (u : (m5CpaChOutAtomTy.prod (m5CpaPayloadAtomTy.prod m5CpaShadowStHTy)).denote) : Prop :=
  (authGame S).kind t = 0 ∧ cpaChOK n u.1 ∧ (BitCodec.encode u.1).length ≤ 12000000 ∧
  SatW w (n / 9) (authN0 b (k + 1)) (cpaPayShpW n0N) u.2.1 ∧
  SatW w 0 (authN0 b (k + 1)) (cpaStW n0N) u.2.2

private abbrev CpaDomCap (S : Setup) (b : QueryBudget) (n : ℕ) (t : AuthQuery S) : ℕ :=
  if (authGame S).kind t = 0 then cpaOnWorkBound S b n else cpaOffWorkBound S b n

private theorem cpa_sendBoth_domShort {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : k ≤ 2 * b.q_total + 1) (hq1 : 1 ≤ b.q_total)
    (s : m5CpaShadowStHTy.denote) (t : AuthQuery S) (hq : ((authGame S).encQ t).length ≤ n)
    (hS : SatW w 0 (authN0 b k) (cpaStW n0N) s)
    (opk : Bool) (xv : authSendQAtomicTy.denote)
    (ht : if opk then (authCodec S).qenc t = .inr (.inr (.inr (.inr (.inl xv))))
          else (authCodec S).qenc t = .inr (.inr (.inr (.inr (.inr (.inl xv))))))
    (hk0 : (authGame S).kind t = 0) :
    let F := FK S b
    let ρ := Env.cons xv (.cons s (.cons ((authCodec S).qenc t) .nil))
    (DomOk w (cpaM5SendPostArmHC S F opk) ρ (CpaDomP1 S b w n k t) (CpaDomCap S b n t) ∧
      compQFit pqPrimShortRawAns AuthPTagDomQ (cpaM5SendPostArmHC S F opk) ρ) ∧
    (DomOk w (cpaM5SendPreArmHC S F opk) ρ (Sum.elim (CpaDomP1 S b w n k t) (CpaDomP2 S b w n k t))
        (CpaDomCap S b n t) ∧
      compQFit pqPrimShortRawAns AuthPTagDomQ (cpaM5SendPreArmHC S F opk) ρ) := by
  intro F ρ
  let P1 := CpaDomP1 S b w n k t; let P2 := CpaDomP2 S b w n k t; let cap := CpaDomCap S b n t
  have hn : n ≤ 2 ^ 20 := hs.2.2.1
  have hM : n / 9 ≤ 116508 := by omega
  have hCtx := auth_ctx hs (M := n / 9) (k := k) (by omega) (hk.trans (Nat.le_succ _))
  have hN := authN0_ge32 b k
  have hSM := sat_rshp_mono_noM (M2 := n / 9) cpaStW_noM le_rfl hS
  have hFs : ValFitsW w sEnc m5CpaShadowStHTy s := valFitsW_of_sat_rshp hCtx cpaStW_caps hSM
  have hFq : ValFitsW w sEnc (authCodec S).Q ((authCodec S).qenc t) := auth_q_fit hs hq
  have hFv : ValFitsW w sEnc authSendQAtomicTy xv := by
    cases opk <;> (simp only [Bool.false_eq_true, ↓reduceIte] at ht; rw [ht] at hFq; exact hFq)
  have hF : EnvFitsW w sEnc ρ := ⟨hFv, hFs, hFq, trivial⟩
  have hxvM : SatW w (n / 9) (authN0 b k) sendShM xv :=
    cpa_sendShM_sat (w := w) hs.2.2.2.1 hN hn hq (by cases opk <;> [exact Or.inr ht; exact Or.inl ht])
  have hxvW : SatW w (n / 9) (authN0 b k) sendShW xv :=
    ⟨hxvM.1, hxvM.2.1, hxvM.2.2.1,
     sat_pbDom (w := w) (by
       have h1 : xv.2.2.2.1.length ≤ linOfM.eval (n / 9) := hxvM.2.2.2.1.1
       dsimp [linOfM, LinB.eval, bMaxM, bC, LinB.const] at h1 ⊢; omega),
     sat_pbDom (w := w) (by
       have h2 : xv.2.2.2.2.length ≤ linOfM.eval (n / 9) := hxvM.2.2.2.2.1
       dsimp [linOfM, LinB.eval, bMaxM, bC, LinB.const] at h2 ⊢; omega)⟩
  have hStep : ∀ {u}, SatW w (n / 9) (authN0 b k) (cpaStW nNext) u →
      SatW w 0 (authN0 b (k + 1)) (cpaStW n0N) u :=
    sat_rshp_step cpaStW_shift cpaStW_noM (authN0_succ b k).le
  have hSm := tagsSmall_of_smallB (N0 := authN0 b k) (by omega) tsSend rfl
  let w2 := 45307800 + 44548000 * bits F.K_cap
  have hPostDom : DomOk w (cpaM5SendPostArmHC S F opk) ρ P1 cap := by
    let w1 := 3910000000 + 140000000 * F.K_on + 230000 * F.K_ro
    have hCore := cert_prim_dom1 hCtx hM (eval_cpaSendPost_dom S F.K_on F.K_ro opk)
      (capsOk_tsSend S F opk).2 hSm (compNatLitsOk_prim_of_leBI (by omega) _ (lits_cpaSendPost S F.K_on F.K_ro opk))
      (.cons (((s.1.1.1, s.1.2), xv), s.2) .nil)
      ⟨⟨⟨⟨hFs.1.1.1, hFs.1.2⟩, hFv⟩, hFs.2⟩, trivial⟩
      ⟨⟨⟨⟨hSM.1.1.1, hSM.1.2⟩, hxvW⟩, hSM.2⟩, trivial⟩ (cap := w1) (fun _ h => h)
      (by dsimp only [w1, F, FK]; clear * -; omega)
    rw [cpaSendPostCoreC_eq] at hCore
    unfold cpaM5SendPostArmHC
    refine compOkAt_mono (cap := w1 + (w2 + 0)) ?_ (fun _ h => h) (by
      simp only [cap, CpaDomCap, hk0, ↓reduceIte]
      exact le_trans (by dsimp only [w1, w2, F]; clear * -; omega)
        (cpa_onWork_le (S := S) (b := b) (n := n) (c0 := 3955307800) (cM := 0)
          (cOn := 140000000) (cRo := 230000) (cCap := 44548000)
          hq1 (by decide) (by decide) (by decide) (by decide) (by decide)))
    refine compOkAt_shadowBindC _ _ xv s.1 s.2 (.cons ((authCodec S).qenc t) .nil) hF
      (P1 := fun tv sh' => SatW w (n / 9) (authN0 b k) cpaResShpW (tv, sh'))
      (P2 := fun r st1 sh' => P1 (r, (st1, sh'))) (w1 := w1)
      (compOkAt_liftM5Comp1_raw tlAuthPrim (m5CpaSendPostClosedHC S F.K_on F.K_ro opk)
        (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2)
        (.cons xv (.cons s.1 (.cons s.2 (.cons ((authCodec S).qenc t) .nil))))
        ⟨hFv, hFs.1, hFs.2, hFq, trivial⟩ ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩ rfl hCore)
      fun tv _ hftv _ htv =>
        compOkAt_bind ⟨hftv, hFv, hFs.1, hFq, trivial⟩
          (compOkAt_syncM5_dom hCtx hN hM (.cons tv (.cons xv (.cons s.1 (.cons ((authCodec S).qenc t) .nil))))
            ⟨hftv, hFv, hFs.1, hFq, trivial⟩ (.fst .v0) (.snd (.fst .v2))
            trivial trivial rfl rfl htv.1.1.2 hSM.1.1.2)
          fun p _ hp => compOkAt_ret ⟨trivial, ⟨trivial, trivial⟩⟩
            ⟨by dsimp only [P1]; simp only [hk0, ↓reduceIte]; exact hp.1.symm ▸ htv.1.1.1,
             hStep ⟨⟨⟨hp.2.1.symm ▸ htv.1.1.2, hp.2.2⟩, htv.1.2⟩, htv.2⟩⟩ (by rfl)
  have hPostShort : compQFit pqPrimShortRawAns AuthPTagDomQ (cpaM5SendPostArmHC S F opk) ρ := by
    obtain ⟨_, hOK⟩ := compOkAt_of_checkShort pqAuthPrimIface rfl hCtx (pqPrimHooksShort_sound hM)
      (eval_cpaSendPost_short S F.K_on F.K_ro opk) (capsOk_tsSend S F opk).2 hSm
      (compNatLitsOk_prim_of_leBI (by omega) _ (lits_cpaSendPost S F.K_on F.K_ro opk))
      (.cons (((s.1.1.1, s.1.2), xv), s.2) .nil)
      ⟨⟨⟨⟨hFs.1.1.1, hFs.1.2⟩, hFv⟩, hFs.2⟩, trivial⟩
      ⟨⟨⟨⟨hSM.1.1.1, hSM.1.2⟩, hxvW⟩, hSM.2⟩, trivial⟩
    rw [cpaSendPostCoreC_eq] at hOK
    have hLift := compOkAt_liftM5Comp1_raw tlAuthPrim (m5CpaSendPostClosedHC S F.K_on F.K_ro opk)
      (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2)
      (.cons xv (.cons s.1 (.cons s.2 (.cons ((authCodec S).qenc t) .nil))))
      ⟨hFv, hFs.1, hFs.2, hFq, trivial⟩ ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩ rfl hOK
    exact compQFit_shadowBindC_sync _ _ xv s _ hLift.2.2.1 fun _ =>
      ⟨compQFit_syncM5ShadowResp _ (syncBody_noQ _) _ _ _, fun _ _ => trivial⟩
  have hPreDom : DomOk w (cpaM5SendPreArmHC S F opk) ρ (Sum.elim P1 P2) cap := by
    let w1 := 3860000000 + 500 * (n / 9) + 140000000 * F.K_on + 230000 * F.K_ro
    have hCore := cert_prim_domM hCtx hM (eval_cpaSendPre_dom S F.K_on F.K_ro opk)
      (capsOk_tsSend S F opk).1 hSm (compNatLitsOk_prim_of_leBI (by omega) _ (lits_cpaSendPre S F.K_on F.K_ro opk))
      (.cons (((s.1.1.1, s.1.2), xv), s.2) .nil)
      ⟨⟨⟨⟨hFs.1.1.1, hFs.1.2⟩, hFv⟩, hFs.2⟩, trivial⟩
      ⟨⟨⟨⟨hSM.1.1.1, hSM.1.2⟩, hxvM⟩, hSM.2⟩, trivial⟩ (cap := w1) (fun _ h => h)
      (by dsimp only [w1, F, FK]; clear * -; omega)
    rw [cpaSendPreCoreC_eq] at hCore
    unfold cpaM5SendPreArmHC
    refine compOkAt_mono (cap := w1 + (0 + (w2 + 0))) ?_ (fun _ h => h) (by
      simp only [cap, CpaDomCap, hk0, ↓reduceIte]
      exact le_trans (by dsimp only [w1, w2, F]; clear * -; omega)
        (cpa_onWork_le (S := S) (b := b) (n := n) (c0 := 3905307800) (cM := 500)
          (cOn := 140000000) (cRo := 230000) (cCap := 44548000)
          hq1 (by decide) (by decide) (by decide) (by decide) (by decide)))
    refine compOkAt_bind hF
      (compOkAt_liftM5Comp1_raw tlAuthPrim (m5CpaSendPreClosedHC S F.K_on F.K_ro opk)
        (.pair (.pair (.pair (.fst (.fst (.fst .v1))) (.snd (.fst .v1))) .v0) (.snd .v1))
        ρ hF ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩ rfl hCore)
      fun v hfv hv =>
        compOkAt_caseSum ⟨hfv, hF⟩ (e := .v0) trivial le_rfl
          (fun a ha hfa => by
            change v = .inl a at ha; rw [ha] at hv
            exact compOkAt_bind ⟨hfa, hfv, hF⟩
              (compOkAt_syncM5_dom hCtx hN hM (.cons a (.cons v ρ)) ⟨hfa, hfv, hF⟩
                (.fst (.fst .v0)) (.snd (.fst (.fst .v3))) trivial trivial rfl rfl hv.1.1.2 hSM.1.1.2)
              fun p _ hp => compOkAt_ret ⟨trivial, ⟨trivial, trivial⟩, trivial⟩
                ⟨by simp only [hk0, ↓reduceIte]; exact hp.1.symm ▸ hv.1.1.1,
                 hStep ⟨⟨⟨hp.2.1.symm ▸ hv.1.1.2, hp.2.2⟩, hv.1.2⟩, hv.2⟩⟩ (by rfl))
          (fun b' hb _ => by
            change v = .inr b' at hb; rw [hb] at hv
            obtain ⟨hc1, hc2⟩ := cpa_cpaChOutW_props rfl hn hv.1
            exact compOkAt_mono (compOkAt_ret ⟨trivial, trivial, trivial⟩
              ⟨hk0, hc1, hc2, sat_rshp_step_sameM cpaPayW_shift (authN0_succ b k).le hv.2,
               sat_rshp_mono_noM cpaStW_noM (authN0_mono_succ b k) hS⟩ (by rfl))
              (fun _ h => h) (Nat.zero_le _))
  have hPreShort : compQFit pqPrimShortRawAns AuthPTagDomQ (cpaM5SendPreArmHC S F opk) ρ := by
    obtain ⟨_, hOK⟩ := compOkAt_of_checkShort pqAuthPrimIface rfl hCtx (pqPrimHooksShort_sound hM)
      (eval_cpaSendPre_short S F.K_on F.K_ro opk) (capsOk_tsSend S F opk).1 hSm
      (compNatLitsOk_prim_of_leBI (by omega) _ (lits_cpaSendPre S F.K_on F.K_ro opk))
      (.cons (((s.1.1.1, s.1.2), xv), s.2) .nil)
      ⟨⟨⟨⟨hFs.1.1.1, hFs.1.2⟩, hFv⟩, hFs.2⟩, trivial⟩
      ⟨⟨⟨⟨hSM.1.1.1, hSM.1.2⟩, hxvM⟩, hSM.2⟩, trivial⟩
    rw [cpaSendPreCoreC_eq] at hOK
    have hLift := compOkAt_liftM5Comp1_raw tlAuthPrim (m5CpaSendPreClosedHC S F.K_on F.K_ro opk)
      (.pair (.pair (.pair (.fst (.fst (.fst .v1))) (.snd (.fst .v1))) .v0) (.snd .v1))
      ρ hF ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩ rfl hOK
    unfold cpaM5SendPreArmHC
    refine ⟨hLift.2.2.1, fun v _ => ?_⟩
    cases v with
    | inl _ => exact ⟨compQFit_syncM5ShadowResp _ (syncBody_noQ _) _ _ _, fun _ _ => trivial⟩
    | inr _ => trivial
  exact ⟨⟨hPostDom, hPostShort⟩, ⟨hPreDom, hPreShort⟩⟩

private theorem cpa_recv_domShort {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : k ≤ 2 * b.q_total + 1) (hq1 : 1 ≤ b.q_total)
    (s : m5CpaShadowStHTy.denote) (t : AuthQuery S) (hq : ((authGame S).encQ t).length ≤ n)
    (hS : SatW w 0 (authN0 b k) (cpaStW n0N) s)
    (opk : Bool) (xv : authRecvQAtomicTy.denote) (i : Fin 3)
    (hFv : ValFitsW w sEnc authRecvQAtomicTy xv)
    (hx3 : SatW w (n / 9) (authN0 b k) (recvSh3 i) xv)
    (hk0 : (authGame S).kind t = 0) :
    let F := FK S b
    let ρ := Env.cons xv (.cons s (.cons ((authCodec S).qenc t) .nil))
    DomOk w (cpaM5RecvArmHC S F opk) ρ (CpaDomP1 S b w n k t) (CpaDomCap S b n t) ∧
    compQFit pqPrimShortRawAns AuthPTagDomQ (cpaM5RecvArmHC S F opk) ρ := by
  intro F ρ
  have hn : n ≤ 2 ^ 20 := hs.2.2.1
  have hM : n / 9 ≤ 116508 := by omega
  have hCtx := auth_ctx hs (M := n / 9) (k := k) (by omega) (hk.trans (Nat.le_succ _))
  have hN := authN0_ge32 b k
  have hSM := sat_rshp_mono_noM (M2 := n / 9) cpaStW_noM le_rfl hS
  have hFs : ValFitsW w sEnc m5CpaShadowStHTy s := valFitsW_of_sat_rshp hCtx cpaStW_caps hSM
  have hFq : ValFitsW w sEnc (authCodec S).Q ((authCodec S).qenc t) := auth_q_fit hs hq
  have hF : EnvFitsW w sEnc ρ := ⟨hFv, hFs, hFq, trivial⟩
  have hxw : SatW w (n / 9) (authN0 b k) recvShW xv :=
    sat_rshp_le (by fin_cases i <;> krfl) hx3
  have hSm : TagsSmall (authN0 b k) (tsRecv opk) := by
    cases opk <;> exact tagsSmall_of_smallB (by omega) _ rfl
  let w1 := 2600000000 + 900000000 * F.K_on + 200000 * F.K_ro
  let w2 := 45307800 + 44548000 * bits F.K_cap
  have hCoreD := cert_prim_dom1 hCtx hM (eval_cpaRecv_dom S F.K_on F.K_ro opk)
    (capsOk_tsRecv S F opk) hSm (compNatLitsOk_prim_of_leBI (by omega) _ (lits_cpaRecv S F.K_on F.K_ro opk))
    (.cons ((s.1.1.1, xv), s.2) .nil) ⟨⟨⟨hFs.1.1.1, hFv⟩, hFs.2⟩, trivial⟩
    ⟨⟨⟨hSM.1.1.1, hxw⟩, hSM.2⟩, trivial⟩ (cap := w1) (fun _ h => h)
    (by dsimp only [w1, F, FK]; clear * -; omega)
  rw [cpaRecvCoreC_eq] at hCoreD
  have hDom : DomOk w (cpaM5RecvArmHC S F opk) ρ (CpaDomP1 S b w n k t) (CpaDomCap S b n t) := by
    unfold cpaM5RecvArmHC
    refine compOkAt_mono (cap := (w1 + 0) + (w2 + 0)) ?_ (fun _ h => h) (by
      simp only [CpaDomCap, hk0, ↓reduceIte]
      exact le_trans (by dsimp only [w1, w2, F]; clear * -; omega)
        (cpa_onWork_le (S := S) (b := b) (n := n) (c0 := 2645307800) (cM := 0)
          (cOn := 900000000) (cRo := 200000) (cCap := 44548000)
          hq1 (by decide) (by decide) (by decide) (by decide) (by decide)))
    refine compOkAt_shadowBindC _ _ xv s.1 s.2 (.cons ((authCodec S).qenc t) .nil) hF
      (P1 := fun tv sh' =>
        SatW w (n / 9) (authN0 b k) (t := (.prod authRespAtomicTy authM5AtomicTy)) (respOnOutW, m5StShpW nNext) tv ∧
        SatW w (n / 9) (authN0 b k) (t := shA) (idealShpW nNext) sh')
      (P2 := fun r st1 sh' =>
        SatW w (n / 9) (authN0 b k) (if (authGame S).kind t = 0 then respOnOutW else respOffOutW) r ∧
        SatW w 0 (authN0 b (k + 1)) (cpaStW n0N) (st1, sh'))
      (w1 := w1 + 0)
      (compOkAt_bind ⟨hFv, hFs.1, hFs.2, hFq, trivial⟩
        (compOkAt_liftM5Comp1_raw tlAuthPrim (m5CpaRecvClosedHC S F.K_on F.K_ro opk)
          (.pair (.pair (.fst (.fst .v1)) .v0) .v2)
          (.cons xv (.cons s.1 (.cons s.2 (.cons ((authCodec S).qenc t) .nil))))
          ⟨hFv, hFs.1, hFs.2, hFq, trivial⟩ ⟨⟨trivial, trivial⟩, trivial⟩ rfl hCoreD)
        fun _ _ hy => compOkAt_ret ⟨trivial, trivial⟩
          ⟨hy, sat_rshp_to_next_noM idealW_noM idealW_le hSM.2⟩ (by rfl))
      fun tv _ hftv _ htv =>
        compOkAt_bind ⟨hftv, hFv, hFs.1, hFq, trivial⟩
          (compOkAt_syncM5_dom hCtx hN hM (.cons tv (.cons xv (.cons s.1 (.cons ((authCodec S).qenc t) .nil))))
            ⟨hftv, hFv, hFs.1, hFq, trivial⟩ .v0 (.snd (.fst .v2))
            trivial trivial rfl rfl htv.1.2 hSM.1.1.2)
          fun p _ hp => compOkAt_ret ⟨trivial, ⟨trivial, trivial⟩⟩
            ⟨by simp only [hk0, ↓reduceIte]; exact hp.1.symm ▸ htv.1.1,
             sat_rshp_step cpaStW_shift cpaStW_noM (authN0_succ b k).le
               ⟨⟨⟨hp.2.1.symm ▸ htv.1.2, hp.2.2⟩, sat_rshp_to_next_noM cpaMeta_noM cpaMeta_le hSM.1.2⟩, htv.2⟩⟩
            (by rfl)
  have hShort : compQFit pqPrimShortRawAns AuthPTagDomQ (cpaM5RecvArmHC S F opk) ρ := by
    obtain ⟨_, hOK⟩ := compOkAt_of_checkShort pqAuthPrimIface rfl hCtx (pqPrimHooksShort_sound hM)
      (eval_cpaRecv_short S F.K_on F.K_ro opk i) (capsOk_tsRecv S F opk) hSm
      (compNatLitsOk_prim_of_leBI (by omega) _ (lits_cpaRecv S F.K_on F.K_ro opk))
      (.cons ((s.1.1.1, xv), s.2) .nil) ⟨⟨⟨hFs.1.1.1, hFv⟩, hFs.2⟩, trivial⟩
      ⟨⟨⟨hSM.1.1.1, hx3⟩, hSM.2⟩, trivial⟩
    rw [cpaRecvCoreC_eq] at hOK
    have hLift := compOkAt_liftM5Comp1_raw tlAuthPrim (m5CpaRecvClosedHC S F.K_on F.K_ro opk)
      (.pair (.pair (.fst (.fst .v1)) .v0) .v2)
      (.cons xv (.cons s.1 (.cons s.2 (.cons ((authCodec S).qenc t) .nil))))
      ⟨hFv, hFs.1, hFs.2, hFq, trivial⟩ ⟨⟨trivial, trivial⟩, trivial⟩ rfl hOK
    exact compQFit_shadowBindC_sync _ _ xv s _ ⟨hLift.2.2.1, fun _ _ => trivial⟩ fun _ =>
      ⟨compQFit_syncM5ShadowResp _ (syncBody_noQ _) _ _ _, fun _ _ => trivial⟩
  exact ⟨hDom, hShort⟩

private theorem cpa_baseArm_domShort {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : k ≤ 2 * b.q_total + 1) (hq1 : 1 ≤ b.q_total)
    (s : m5CpaShadowStHTy.denote) (t : AuthQuery S) (hq : ((authGame S).encQ t).length ≤ n)
    (hS : SatW w 0 (authN0 b k) (cpaStW n0N) s)
    {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5)
    (argShp : RShp (embedTy arg)) (ts : List FuelTag) (c0 : ℕ)
    (hD : checkWp2 (t1 := embedTy authRespTy) (t2 := embedTy authM5StateTy) respOnOutW (m5StShpW nNext)
      c0 0 0 0 (evalCompR pqAuthPrimIface pqPrimHooksDom true ts
        (.cons (m5StShpW n0N, argShp) .nil) (cpaBaseC step)) = true)
    (hSh : checkShort (evalCompR pqAuthPrimIface pqPrimHooksShort true ts
      (.cons (m5StShpW n0N, argShp) .nil) (cpaBaseC step)) = true)
    (hCp : CapsOk (FK S b) (compLoopCaps pqAuthPrimIface (cpaBaseC step)) ts)
    (hSm : TagsSmall (authN0 b k) ts)
    (hL : compLitsLeBI pqAuthPrimIface rfl 4096 (cpaBaseC step) = true)
    (hc0 : c0 ≤ 3960000000) (av : (embedTy arg).denote)
    (hFv : ValFitsW w sEnc (embedTy arg) av)
    (ha : SatW w (n / 9) (authN0 b k) argShp av)
    (hk0 : (authGame S).kind t = 0) :
    DomOk w (shadowArmC (sh := shA) (cpaM5BaseArmC step))
      (.cons av (.cons s (.cons ((authCodec S).qenc t) .nil))) (CpaDomP1 S b w n k t) (CpaDomCap S b n t) ∧
    compQFit pqPrimShortRawAns AuthPTagDomQ (shadowArmC (sh := shA) (cpaM5BaseArmC step))
      (.cons av (.cons s (.cons ((authCodec S).qenc t) .nil))) := by
  have hn : n ≤ 2 ^ 20 := hs.2.2.1; have hM : n / 9 ≤ 116508 := by omega
  have hCtx := auth_ctx hs (M := n / 9) (k := k) (by omega) (hk.trans (Nat.le_succ _))
  have hN := authN0_ge32 b k
  have hSM := sat_rshp_mono_noM (M2 := n / 9) cpaStW_noM le_rfl hS
  have hFs : ValFitsW w sEnc m5CpaShadowStHTy s := valFitsW_of_sat_rshp hCtx cpaStW_caps hSM
  have hFq : ValFitsW w sEnc (authCodec S).Q ((authCodec S).qenc t) := auth_q_fit hs hq
  have hL' := compNatLitsOk_prim_of_leBI (N0 := authN0 b k) (by clear * - hN; omega) _ hL
  have hCoreD := cert_prim_dom2 hCtx hM hD hCp hSm hL'
    (.cons (s.1.1.1, av) .nil) ⟨⟨hFs.1.1.1, hFv⟩, trivial⟩ ⟨⟨hSM.1.1.1, ha⟩, trivial⟩
    (cap := c0) (by clear * -; omega)
  obtain ⟨_, hCoreS⟩ := compOkAt_of_checkShort pqAuthPrimIface rfl hCtx (pqPrimHooksShort_sound hM)
    hSh hCp hSm hL' (.cons (s.1.1.1, av) .nil) ⟨⟨hFs.1.1.1, hFv⟩, trivial⟩ ⟨⟨hSM.1.1.1, ha⟩, trivial⟩
  refine ⟨compOkAt_mono (compOkAt_cpaBaseArm step av s (.cons ((authCodec S).qenc t) .nil) hCoreD
      ⟨hFv, hFs, hFq, trivial⟩
    fun _ hy => ⟨by simp only [hk0, ↓reduceIte]; exact hy.1,
      sat_rshp_step cpaStW_shift cpaStW_noM (authN0_succ b k).le
        ⟨⟨⟨hy.2, sat_rshp_to_next_noM roBoth_noM roBoth_le hSM.1.1.2⟩,
          sat_rshp_to_next_noM cpaMeta_noM cpaMeta_le hSM.1.2⟩,
          sat_rshp_to_next_noM idealW_noM idealW_le hSM.2⟩⟩)
    (fun _ h => h) (by
      simp only [CpaDomCap, hk0, ↓reduceIte]
      exact le_trans (by omega) (cpa_onWork_le (S := S) (b := b) (n := n) (c0 := c0)
        (cM := 0) (cOn := 0) (cRo := 0) (cCap := 0)
        hq1 hc0 (by decide) (by decide) (by decide) (by decide))),
    (compOkAt_cpaBaseArm step av s (.cons ((authCodec S).qenc t) .nil) hCoreS
      ⟨hFv, hFs, hFq, trivial⟩ (Pout := fun _ => True) fun _ _ => trivial).2.2.1⟩

private theorem cpa_roArm_domShort {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : k ≤ 2 * b.q_total + 1)
    (s : m5CpaShadowStHTy.denote) (t : AuthQuery S) (hq : ((authGame S).encQ t).length ≤ n)
    (hS : SatW w 0 (authN0 b k) (cpaStW n0N) s)
    (hk1 : (authGame S).kind t = 1) :
    let F := FK S b
    (∀ (sec : (PB 192 : Ty pqAtomicSig).denote), t = .roQuery sec →
      DomOk w (shadowArmC (sh := shA) (cpaM5RoArmC F.K_cap))
        (.cons sec (.cons s (.cons ((authCodec S).qenc t) .nil))) (CpaDomP1 S b w n k t) (CpaDomCap S b n t) ∧
      compQFit pqPrimShortRawAns AuthPTagDomQ (shadowArmC (sh := shA) (cpaM5RoArmC F.K_cap))
        (.cons sec (.cons s (.cons ((authCodec S).qenc t) .nil)))) ∧
    (∀ (rk : (PB 32 : Ty pqAtomicSig).denote) (dh : (PB 32 : Ty pqAtomicSig).denote),
      t = .roRootQuery rk dh →
      DomOk w (shadowArmC (sh := shA) (cpaM5RoRootArmC F.K_cap))
        (.cons (rk, dh) (.cons s (.cons ((authCodec S).qenc t) .nil))) (CpaDomP1 S b w n k t) (CpaDomCap S b n t) ∧
      compQFit pqPrimShortRawAns AuthPTagDomQ (shadowArmC (sh := shA) (cpaM5RoRootArmC F.K_cap))
        (.cons (rk, dh) (.cons s (.cons ((authCodec S).qenc t) .nil)))) := by
  intro F
  let P1 := CpaDomP1 S b w n k t; let cap := CpaDomCap S b n t
  have hn : n ≤ 2 ^ 20 := hs.2.2.1; have hM : n / 9 ≤ 116508 := by omega
  have hCtx := auth_ctx hs (M := n / 9) (k := k) (by omega) (hk.trans (Nat.le_succ _))
  have hN := authN0_ge32 b k
  have hk1_ne : (authGame S).kind t ≠ 0 := by rw [hk1]; decide
  have hSM := sat_rshp_mono_noM (M2 := n / 9) cpaStW_noM le_rfl hS
  have hFs : ValFitsW w sEnc m5CpaShadowStHTy s := valFitsW_of_sat_rshp hCtx cpaStW_caps hSM
  have hFq : ValFitsW w sEnc (authCodec S).Q ((authCodec S).qenc t) := auth_q_fit hs hq
  have hStep : ∀ {u}, SatW w (n / 9) (authN0 b k) (cpaStW nNext) u →
      SatW w 0 (authN0 b (k + 1)) (cpaStW n0N) u :=
    sat_rshp_step cpaStW_shift cpaStW_noM (authN0_succ b k).le
  have hOff := authQueryOffShpC_sat (w := w) (M := n / 9) (idx := 0) (N0 := authN0 b k) hn t hk1 hq
  have hRoArm : ∀ {inT : Ty pqAtomicSig} {argS : RShp inT}
      {arm : Comp pqAtomicOps pqAuthPrimIface (inT :: m5CpaShadowStTy :: [(authCodec S).Q])
        (.prod authRespAtomicTy authM5ShadowStTy)}
      {body : Comp pqAtomicOps pqAuthPrimIface [.prod authM5ShadowStTy inT]
        (.prod authRespAtomicTy authM5ShadowStTy)},
      arm = .bind (.ret (.pair (.fst .v1) .v0)) (compRename (renHead (Γ := inT :: m5CpaShadowStTy :: [(authCodec S).Q])) body) →
      checkWp2 respOffOutW (m5StShpW nNext, roBothAvlShpW nNext) 600000 0 0 15000000
        (evalCompR pqAuthPrimIface pqPrimHooksDom true [cK, cK]
          (.cons ((m5StShpW n0N, roBothAvlShpW n0N), argS) .nil) body) = true →
      CapsOk F (compLoopCaps pqAuthPrimIface body) [cK, cK] →
      compLitsLeBI pqAuthPrimIface rfl 4096 body = true →
      compQPred (fun _ => false) (shadowArmC (sh := shA)
        (.bind arm (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v2)))))) = true →
      ∀ (x : inT.denote), ValFitsW w sEnc inT x →
        SatW w (n / 9) (authN0 b k) argS x →
        DomOk w (shadowArmC (sh := shA)
            (.bind arm (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v2))))))
          (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil))) P1 cap ∧
        compQFit pqPrimShortRawAns AuthPTagDomQ (shadowArmC (sh := shA)
          (.bind arm (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v2))))))
          (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil))) := fun hEq hC hCp hL hNoQ x hFv hx => by
    have hBody := cert_prim_dom2 hCtx hM hC hCp (tagsSmall_of_smallB (by omega) _ rfl)
      (compNatLitsOk_prim_of_leBI (by omega) _ hL) (.cons (s.1.1, x) .nil)
      ⟨⟨hFs.1.1, hFv⟩, trivial⟩ ⟨⟨hSM.1.1, hx⟩, trivial⟩
      (cap := 600000 + 15000000 * (2 * bits F.K_cap + 2)) (by dsimp only [F, FK]; clear * -; omega)
    exact ⟨compOkAt_mono (compOkAt_cpaRoAny hEq x s (.cons ((authCodec S).qenc t) .nil) hBody
        ⟨hFv, hFs, hFq, trivial⟩ fun _ hp =>
          ⟨by dsimp only [P1]; simp only [hk1_ne, ↓reduceIte]; exact hp.1,
           hStep ⟨⟨hp.2, sat_rshp_to_next_noM cpaMeta_noM cpaMeta_le hSM.1.2⟩,
             sat_rshp_to_next_noM idealW_noM idealW_le hSM.2⟩⟩)
      (fun _ h => h) (by dsimp only [cap, CpaDomCap]; simp only [hk1_ne, ↓reduceIte]; exact cpa_offWork_le),
      compQFit_of_noQueriesB _ hNoQ _⟩
  exact ⟨fun sec ht => hRoArm (cpaRoArm_eq F.K_cap) (eval_cpaRoBody_dom F.K_cap) (capsOk_cpaRoBody F).1
      (lits_cpaRoBody F.K_cap) (cpa_ro_noQ F.K_cap).1 sec (by rw [ht] at hFq; exact hFq) (by rw [ht] at hOff; exact hOff),
    fun rk dh ht => hRoArm (cpaRoRootArm_eq F.K_cap) (eval_cpaRoRootBody_dom F.K_cap) (capsOk_cpaRoBody F).2
      (lits_cpaRoRootBody F.K_cap) (cpa_ro_noQ F.K_cap).2 (rk, dh) (by rw [ht] at hFq; exact hFq)
      (by rw [ht] at hOff; exact hOff)⟩

local macro "cpa_eval " t:term : tactic =>
  `(tactic| (have h := $t; dsimp only [cpaBaseC]; generalize evalCompR _ _ _ _ _ _ = r at h ⊢; rcases r with _ | ⟨_, _, _ | _⟩ <;> exact h))

section StepDomShortWrap
attribute [local irreducible] cpaM5SendPostArmHC cpaM5SendPreArmHC cpaM5RecvArmHC
  cpaM5BaseArmC cpaM5RoArmC cpaM5RoRootArmC shadowArmC

private theorem cpa_step_raw_dom_short {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : k ≤ 2 * b.q_total + 1) (hq1 : 1 ≤ b.q_total)
    (s : m5CpaShadowStHTy.denote) (t : AuthQuery S) (hq : ((authGame S).encQ t).length ≤ n)
    (hS : SatW w 0 (authN0 b k) (cpaStW n0N) s) :
    (DomOk w (aeadCpaM5_1KeyKindProgH S b).handlePost
        (.cons s (.cons ((authCodec S).qenc t) .nil)) (CpaDomP1 S b w n k t) (CpaDomCap S b n t) ∧
      compQFit pqPrimShortRawAns AuthPTagDomQ (aeadCpaM5_1KeyKindProgH S b).handlePost
        (.cons s (.cons ((authCodec S).qenc t) .nil))) ∧
    (DomOk w (aeadCpaM5_1KeyKindProgH S b).handlePre
        (.cons s (.cons ((authCodec S).qenc t) .nil))
        (Sum.elim (CpaDomP1 S b w n k t) (CpaDomP2 S b w n k t)) (CpaDomCap S b n t) ∧
      compQFit pqPrimShortRawAns AuthPTagDomQ (aeadCpaM5_1KeyKindProgH S b).handlePre
        (.cons s (.cons ((authCodec S).qenc t) .nil))) := by
  let P1 := CpaDomP1 S b w n k t; let P2 := CpaDomP2 S b w n k t; let cap := CpaDomCap S b n t
  have hn : n ≤ 2 ^ 20 := hs.2.2.1; let F := FK S b
  have hCtx := auth_ctx hs (M := n / 9) (k := k) (by omega) (hk.trans (Nat.le_succ _))
  have hN := authN0_ge32 b k
  have hSM := sat_rshp_mono_noM (M2 := n / 9) cpaStW_noM le_rfl hS
  have hFs : ValFitsW w sEnc m5CpaShadowStHTy s := valFitsW_of_sat_rshp hCtx cpaStW_caps hSM
  have hFq : ValFitsW w sEnc (authCodec S).Q ((authCodec S).qenc t) := auth_q_fit hs hq
  have hOn3 := fun (hk0 : (authGame S).kind t = 0) =>
    authQueryOnShp3_sat (w := w) (M := n / 9) (idx := 0) hs.2.2.2.1 hN hn t hk0 hq
  have hSm1 := tagsSmall_of_smallB (N0 := authN0 b k) (by clear * - hN; omega) [o1] rfl
  have hSm2 := tagsSmall_of_smallB (N0 := authN0 b k) (by clear * - hN; omega) [o1, o1] rfl
  dsimp only [aeadCpaM5_1KeyKindProgH, cpaM5KindHandlePostHC, cpaM5KindHandlePreHC, cpaM5WrapInlH]
  refine dispatchAuthQ_prePost_domShort _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s t ⟨hFs, hFq, trivial⟩ P1 P2 cap
    (fun u ht => by
      subst ht; obtain ⟨i, h3⟩ := hOn3 rfl
      exact cpa_baseArm_domShort hs hk hq1 s _ hq hS (fun mst u => m5InitPrin1KeyB false F.K_on mst u)
        NatB.ofN [o1] 20000000 (by cpa_eval eval_m5InitPrin_dom false F.K_on)
        (by cpa_eval eval_m5InitPrin_short false F.K_on) (capsOk_m5Base F).1 hSm1
        (lits_m5Base F.K_on).1 (by decide) u.val hFq (by fin_cases i <;> exact h3) rfl)
    (fun u ht => by
      subst ht; obtain ⟨i, h3⟩ := hOn3 rfl
      exact cpa_baseArm_domShort hs hk hq1 s _ hq hS (fun mst u => m5CorruptB false F.K_on mst u)
        NatB.ofN [o1, o1] 1000000 (by cpa_eval eval_m5Corrupt_dom false F.K_on)
        (eval_m5Corrupt_short F.K_on) (capsOk_m5Base F).2.1 hSm2
        (lits_m5Base F.K_on).2.1 (by decide) u.val hFq (by fin_cases i <;> exact h3) rfl)
    (fun u j ht => by
      subst ht; obtain ⟨i, h3⟩ := hOn3 rfl
      exact cpa_baseArm_domShort hs hk hq1 s _ hq hS (fun mst x => m5GenSpkB false F.K_on mst x)
        (NatB.ofN, NatB.ofN) [o1, o1] 85000000 (by cpa_eval eval_m5GenSpk_dom false F.K_on)
        (by cpa_eval eval_m5GenSpk_short false F.K_on) (capsOk_m5Base F).2.2.1 hSm2
        (lits_m5Base F.K_on).2.2.1 (by decide) (u.val, j.val) hFq (by fin_cases i <;> exact h3) rfl)
    (fun u j o ht => by
      subst ht; obtain ⟨i, h3⟩ := hOn3 rfl
      exact cpa_baseArm_domShort hs hk hq1 s _ hq hS (fun mst x => m5GenOpkB false F.K_on mst x)
        (NatB.ofN, (NatB.ofN, NatB.ofN)) [o1] 20000000 (by cpa_eval eval_m5GenOpk_dom false F.K_on)
        (by cpa_eval eval_m5GenOpk_short false F.K_on) (capsOk_m5Base F).2.2.2.1 hSm1
        (lits_m5Base F.K_on).2.2.2.1 (by decide) (u.val, (j.val, o.val)) hFq
        (by fin_cases i <;> exact h3) rfl)
    (fun _ _ _ _ _ ht => by subst ht; exact cpa_sendBoth_domShort hs hk hq1 s _ hq hS true _ rfl rfl)
    (fun _ _ _ _ _ ht => by subst ht; exact cpa_sendBoth_domShort hs hk hq1 s _ hq hS false _ rfl rfl)
    (fun _ _ _ _ ht => by
      subst ht; obtain ⟨i, h3⟩ := hOn3 rfl
      exact cpa_recv_domShort hs hk hq1 s _ hq hS true _ i hFq (by fin_cases i <;> exact h3) rfl)
    (fun _ _ _ _ ht => by
      subst ht; obtain ⟨i, h3⟩ := hOn3 rfl
      exact cpa_recv_domShort hs hk hq1 s _ hq hS false _ i hFq (by fin_cases i <;> exact h3) rfl)
    (fun sec ht => by subst ht; exact (cpa_roArm_domShort hs hk s _ hq hS rfl).1 sec rfl)
    (fun rk dh ht => by subst ht; exact (cpa_roArm_domShort hs hk s _ hq hS rfl).2 rk dh rfl)
    (fun ht => by
      subst ht
      have hR : P1 (aNoneAtomicE.eval (.cons (t := (.unit : Ty pqAtomicSig)) () .nil), s) :=
        ⟨trivial, sat_rshp_mono_noM cpaStW_noM (authN0_mono_succ b k) hS⟩
      exact ⟨⟨compOkAt_ret ⟨trivial, trivial⟩ hR (Nat.zero_le _), trivial⟩,
        ⟨compOkAt_ret ⟨trivial, trivial⟩ hR (Nat.zero_le _), trivial⟩⟩)
    (fun sk ht => by
      subst ht; obtain ⟨i, h3⟩ := hOn3 rfl
      exact cpa_baseArm_domShort hs hk hq1 s _ hq hS (fun mst sk => m5RegisterB false mst sk)
        bMaxM [] 80000000 (by cpa_eval eval_m5Register_dom false)
        (by cpa_eval eval_m5Register_short false) (capsOk_m5Base F).2.2.2.2 trivial
        (lits_m5Base F.K_on).2.2.2.2 (by decide) sk hFq (by fin_cases i <;> exact h3) rfl)

end StepDomShortWrap

private theorem cpa_step_dom_short {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : k ≤ 2 * b.q_total + 1) (hq1 : 1 ≤ b.q_total)
    (s : m5CpaShadowStHTy.denote) (t : AuthQuery S) (hq : ((authGame S).encQ t).length ≤ n)
    (hS : SatW w 0 (authN0 b k) (cpaStW n0N) s) :
    let hw0 := hw0OfSide hs
    let Rd := canonAuCpaM5R2 S b w hw0
    let Ans := pqPrimReSampAns w hw0
    let ρ := Env.cons s (.cons ((authCodec S).qenc t) .nil)
    (compFitsW w sEnc Ans Rd.handlePost ρ ∧
      (∀ v ∈ gsupp (kiPrJ w hw0) Ans (wireEval Rd.handlePost ρ), CpaDomP1 S b w n k t v) ∧
      compQFit (I := kiPrJ w hw0) Ans (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) Rd.handlePost ρ ∧
      compQFit (I := kiPrJ w hw0) (pqPrimShortReSampAns w hw0) AuthPTagDomQ Rd.handlePost ρ ∧
      exactX Ans (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap) Rd.handlePost ρ ≤ CpaDomCap S b n t) ∧
    (compFitsW w sEnc Ans Rd.handlePre ρ ∧
      (∀ v ∈ gsupp (kiPrJ w hw0) Ans (wireEval Rd.handlePre ρ),
        Sum.elim (CpaDomP1 S b w n k t) (CpaDomP2 S b w n k t) v) ∧
      compQFit (I := kiPrJ w hw0) Ans (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) Rd.handlePre ρ ∧
      compQFit (I := kiPrJ w hw0) (pqPrimShortReSampAns w hw0) AuthPTagDomQ Rd.handlePre ρ ∧
      exactX Ans (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap) Rd.handlePre ρ ≤ CpaDomCap S b n t) := by
  have hCtx := auth_ctx hs (M := 0) (k := k) (Nat.zero_le _) (hk.trans (Nat.le_succ _))
  have hEnv : EnvFitsW w sEnc (.cons s (.cons ((authCodec S).qenc t) .nil)) :=
    ⟨valFitsW_of_sat_rshp hCtx cpaStW_caps hS, auth_q_fit hs hq, trivial⟩
  obtain ⟨⟨hPostD, hPostS⟩, ⟨hPreD, hPreS⟩⟩ := cpa_step_raw_dom_short hs hk hq1 s t hq hS
  exact ⟨prim_reSamp_dom_short hs _ _ (cpa_inRange_all S b).2.2.2.2.1 (cpa_ops_phases S b).2.2.2.2.1 hEnv hPostD hPostS,
    prim_reSamp_dom_short hs _ _ (cpa_inRange_all S b).2.1 (cpa_ops_phases S b).2.1 hEnv hPreD hPreS⟩

/-! ### §2b. Honest-Run `gsupp` Helpers & Unequal-Length Send Branch -/

private structure InGsuppAP {Γ : List PT} {t : PT} (c : Comp pqxdhOps pqPrimIface Γ t)
    (ρ : Env (embedCtx Γ)) (y : (embedTy t).denote) : Prop where
  mem : y ∈ gsupp pqAuthPrimIface HonestPrimAnsR (wireEval (mapComp tlAuthPrim c) ρ)

private theorem mem_gsuppAP_letV {Γ : List PT} {a b : PT} {e : Expr pqxdhOps Γ a}
    {k : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) b} {ρ : Env (embedCtx Γ)}
    {y : (embedTy b).denote} (hy : InGsuppAP (letV e k) ρ y) :
    ∃ x, x = (mapExpr e).eval ρ ∧ InGsuppAP (k .zero) (.cons x ρ) y :=
  let ⟨x, hx, hy1⟩ := mem_gsupp_bind hy.mem; ⟨x, mem_gsupp_pure hx, ⟨hy1⟩⟩

private theorem mem_gsuppAP_ite {Γ : List PT} {t : PT} {b : Expr pqxdhOps Γ .bool}
    {c d : Comp pqxdhOps pqPrimIface Γ t} {ρ : Env (embedCtx Γ)} {y : (embedTy t).denote}
    (hy : InGsuppAP (.ite b c d) ρ y) :
    ((mapExpr b).eval ρ = true ∧ InGsuppAP c ρ y) ∨
      ((mapExpr b).eval ρ = false ∧ InGsuppAP d ρ y) := by
  have h := hy.mem; dsimp only [mapComp, wireEval] at h
  cases hb : (mapExpr b).eval ρ
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h; exact Or.inr ⟨rfl, ⟨h⟩⟩
  · simp only [hb, ↓reduceIte] at h; exact Or.inl ⟨rfl, ⟨h⟩⟩

private theorem mem_gsuppAP_bind {Γ : List PT} {a b : PT} {c : Comp pqxdhOps pqPrimIface Γ a}
    {k : Comp pqxdhOps pqPrimIface (a :: Γ) b} {ρ : Env (embedCtx Γ)} {y : (embedTy b).denote}
    (hy : InGsuppAP (.bind c k) ρ y) : ∃ x, InGsuppAP c ρ x ∧ InGsuppAP k (.cons x ρ) y :=
  let ⟨x, hx, hy1⟩ := mem_gsupp_bind hy.mem; ⟨x, ⟨hx⟩, ⟨hy1⟩⟩

private theorem mem_gsuppAP_caseOpt {Γ : List PT} {a b : PT} {e : Expr pqxdhOps Γ (.opt a)}
    {n : Comp pqxdhOps pqPrimIface Γ b} {s : Comp pqxdhOps pqPrimIface (a :: Γ) b}
    {ρ : Env (embedCtx Γ)} {y : (embedTy b).denote} (hy : InGsuppAP (.caseOpt e n s) ρ y) :
    ((mapExpr e).eval ρ = none ∧ InGsuppAP n ρ y) ∨
      ∃ v, (mapExpr e).eval ρ = some v ∧ InGsuppAP s (.cons v ρ) y := by
  have h := hy.mem; dsimp only [mapComp, wireEval] at h
  cases he : (mapExpr e).eval ρ with
  | none => rw [he] at h; exact Or.inl ⟨rfl, ⟨h⟩⟩
  | some v => rw [he] at h; exact Or.inr ⟨v, rfl, ⟨h⟩⟩

private theorem mem_gsupp_liftM5Comp1 {a b : PT} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqPrimIface [a] b) (argE : Expr pqAtomicOps Γ (embedTy a))
    {ρ : Env Γ} {y : (embedTy b).denote}
    (h : y ∈ gsupp pqAuthPrimIface HonestPrimAnsR (wireEval (liftM5Comp1 tlAuthPrim c argE) ρ)) :
    InGsuppAP c (.cons (argE.eval ρ) .nil) y := by
  unfold liftM5Comp1 at h
  obtain ⟨_, hx0, hz0⟩ := mem_gsupp_bind h; cases mem_gsupp_pure hx0
  rw [compRename_eq_renameM, wireEval_renameM _ _ _ _ (fun _ v => (pullEnv_get _ _ v).symm)] at hz0
  exact ⟨hz0⟩

private theorem mem_gsupp_shadowBindC {a σR sh t r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (pre : Comp pqAtomicOps pqAuthPrimIface (a :: σR :: sh :: Γ) (.prod t sh))
    (post : Comp pqAtomicOps pqAuthPrimIface (t :: a :: σR :: Γ) (.prod r σR))
    (av : a.denote) (sR : σR.denote) (sH : sh.denote) (ρ : Env Γ) {v : (r.prod (σR.prod sh)).denote}
    (hv : v ∈ gsupp pqAuthPrimIface HonestPrimAnsR
      (wireEval (shadowBindC pre post) (.cons av (.cons (t := .prod σR sh) (sR, sH) ρ)))) :
    ∃ z, z ∈ gsupp pqAuthPrimIface HonestPrimAnsR (wireEval pre (.cons av (.cons sR (.cons sH ρ)))) ∧
      ∃ q, q ∈ gsupp pqAuthPrimIface HonestPrimAnsR (wireEval post (.cons z.1 (.cons av (.cons sR ρ)))) ∧
        v = (q.1, (q.2, z.2)) := by
  unfold shadowBindC at hv
  obtain ⟨_, h1, hv⟩ := mem_gsupp_bind hv; cases mem_gsupp_pure h1
  obtain ⟨_, h2, hv⟩ := mem_gsupp_bind hv; cases mem_gsupp_pure h2
  obtain ⟨z, hz, hv⟩ := mem_gsupp_bind hv
  rw [compRename_eq_renameM, wireEval_renameM _ _ _ _ (fun _ v => (pullEnv_get _ _ v).symm),
    pullEnv_of_get _ _ (.cons av (.cons sR (.cons sH ρ))) fun _ v => by
      cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v <;> rfl] at hz
  obtain ⟨q, hq1, hq2⟩ := mem_gsupp_bind hv; cases mem_gsupp_pure hq2
  obtain ⟨_, ht1, hq1⟩ := mem_gsupp_bind hq1; cases mem_gsupp_pure ht1
  rw [compRename_eq_renameM, wireEval_renameM _ _ _ _ (fun _ v => (pullEnv_get _ _ v).symm),
    pullEnv_of_get _ _ (.cons z.1 (.cons av (.cons sR ρ))) fun _ v => by
      cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v <;> rfl] at hq1
  exact ⟨z, hz, q, hq1, rfl⟩

private theorem prepareAuthM5SendHC_none_of_len_ne (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] (idealFreshAead : Expr pqxdhOps Δ .bool)
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ sendQTy) (ρ : Env (embedCtx Δ))
    (hne : (ρ.get (embedVar (Ext.wk x))).2.2.2.1.length ≠ (ρ.get (embedVar (Ext.wk x))).2.2.2.2.length)
    {p? : (embedTy (.opt preparedM5SendTy)).denote}
    (hp : InGsuppAP (prepareAuthM5SendHC false S K_on K_ro opk idealFreshAead mst x) ρ p?) :
    p? = none := by
  dsimp only [prepareAuthM5SendHC] at hp
  obtain ⟨_, _, hp⟩ := mem_gsuppAP_letV hp; obtain ⟨_, _, hp⟩ := mem_gsuppAP_letV hp
  simp only [Bool.false_eq_true, ↓reduceIte, id] at hp
  obtain ⟨_, _, hp⟩ := mem_gsuppAP_letV hp; obtain ⟨_, _, hp⟩ := mem_gsuppAP_letV hp
  obtain ⟨_, _, hp⟩ := mem_gsuppAP_letV hp; obtain ⟨m0, hm0, hp⟩ := mem_gsuppAP_letV hp
  obtain ⟨m1, hm1, hp⟩ := mem_gsuppAP_letV hp; obtain ⟨_, _, hp⟩ := mem_gsuppAP_letV hp
  rcases mem_gsuppAP_ite hp with ⟨_, ht⟩ | ⟨hf, _⟩
  · exact mem_gsupp_pure ht.mem
  · exfalso
    have hm0' : m0 = (ρ.get (embedVar (Ext.wk x))).2.2.2.1 := hm0
    have hm1' : m1 = (ρ.get (embedVar (Ext.wk x))).2.2.2.2 := hm1
    change (!decide (m0.length = m1.length)) = false at hf
    rw [hm0', hm1'] at hf
    exact hne (of_decide_eq_true (by simpa using hf))

private theorem m5CpaSend_hon_ne {S : Setup} {w N0 : ℕ} {F : AuthKindFuels} (opk : Bool)
    {s : m5CpaShadowStHTy.denote} {xv : authSendQAtomicTy.denote}
    (hne : xv.2.2.2.1.length ≠ xv.2.2.2.2.length)
    (hS : SatW w 0 N0 (cpaStH n0N) s) :
    (∀ v, InGsuppAP (m5CpaSendPreClosedHC S F.K_on F.K_ro opk)
        (.cons (((s.1.1.1, s.1.2), xv), s.2) .nil) v →
      ∃ u, v = .inl u ∧ u.1.1.1 = aNoneAtomicE.eval (.cons (t := (.unit : Ty pqAtomicSig)) () .nil) ∧
        u.1.1.2 = s.1.1.1 ∧ u.2 = s.2 ∧
        SatW w 0 N0 (cpaMetaShp nNext) u.1.2) ∧
    (∀ v, InGsuppAP (m5CpaSendPostClosedHC S F.K_on F.K_ro opk)
        (.cons (((s.1.1.1, s.1.2), xv), s.2) .nil) v →
      v.1.1.1 = aNoneAtomicE.eval (.cons (t := (.unit : Ty pqAtomicSig)) () .nil) ∧
        v.1.1.2 = s.1.1.1 ∧ v.2 = s.2 ∧
        SatW w 0 N0 (cpaMetaShp nNext) v.1.2) := by
  have hInc := sat_cpaMeta_incSend hS.1.2
  have hIncSimp : ∀ {Γ' : List PT} {e : Expr pqxdhOps Γ' m5CpaMetaTy} {ρ' : Env (embedCtx Γ')},
      (mapExpr e).eval ρ' = s.1.2 →
      SatW w 0 N0 (cpaMetaShp nNext) ((mapExpr (cmIncSend e)).eval ρ') :=
    fun he => by simpa [cmIncSend, mapExpr, mapOpExpr, Expr.eval, AtomicPureOp.eval, he] using hInc
  constructor <;> (
    intro v hv; dsimp only [m5CpaSendPreClosedHC, m5CpaSendPreHC, m5CpaSendPostClosedHC, m5CpaSendPostHC] at hv
    obtain ⟨mst0, hmst, hv⟩ := mem_gsuppAP_letV hv; obtain ⟨meta0, hmeta, hv⟩ := mem_gsuppAP_letV hv
    obtain ⟨x0, hx0, hv⟩ := mem_gsuppAP_letV hv; obtain ⟨sh0, hsh, hv⟩ := mem_gsuppAP_letV hv
    obtain ⟨_, _, hv⟩ := mem_gsuppAP_letV hv
    have hmst' : mst0 = s.1.1.1 := hmst; have hmeta' : meta0 = s.1.2 := hmeta
    have hx0' : x0 = xv := hx0; have hsh' : sh0 = s.2 := hsh
    rcases mem_gsuppAP_ite hv with ⟨_, ht⟩ | ⟨_, hf⟩
    · have hret := mem_gsupp_pure ht.mem
      first | exact ⟨_, hret, rfl, hmst', hsh', hIncSimp hmeta'⟩
            | exact ⟨by rw [hret]; rfl, by rw [hret]; exact hmst', by rw [hret]; exact hsh', by rw [hret]; exact hIncSimp hmeta'⟩
    · obtain ⟨p?, hp?, hk⟩ := mem_gsuppAP_bind hf
      have hpN := prepareAuthM5SendHC_none_of_len_ne S F.K_on F.K_ro opk _ _ _ _
        (by simpa [Env.get, embedVar, Ext.wk, hx0'] using hne) hp?
      rcases mem_gsuppAP_caseOpt hk with ⟨_, hn⟩ | ⟨_, hs', _⟩
      · have hret := mem_gsupp_pure hn.mem
        first | exact ⟨_, hret, rfl, hmst', hsh', hIncSimp hmeta'⟩
              | exact ⟨by rw [hret]; rfl, by rw [hret]; exact hmst', by rw [hret]; exact hsh', by rw [hret]; exact hIncSimp hmeta'⟩
      · have : p? = some _ := hs'; rw [hpN] at this; exact nomatch this)

private theorem gsupp_cpaSendPre_ne_gen
    {Γ : List (Ty pqAtomicSig)} {xv : authSendQAtomicTy.denote}
    {s : m5CpaShadowStHTy.denote} {ρ : Env Γ}
    (c : Comp pqxdhOps pqPrimIface
      [.prod (.prod (.prod authM5StateTy m5CpaMetaTy) sendQTy) idealShadowTy] m5CpaPreLegHTy)
    (sync : Comp pqAtomicOps pqAuthPrimIface
      (embedTy m5CpaResLegHTy :: embedTy m5CpaPreLegHTy :: authSendQAtomicTy :: m5CpaShadowStHTy :: Γ)
      (.prod authRespAtomicTy authM5ShadowStTy))
    {P : (Ty.prod authRespAtomicTy m5CpaShadowStHTy).denote → Prop}
    {Q : (Ty.prod m5CpaChOutAtomTy (.prod m5CpaPayloadAtomTy m5CpaShadowStHTy)).denote → Prop}
    (hPre : ∀ z, InGsuppAP c (.cons (((s.1.1.1, s.1.2), xv), s.2) .nil) z →
      ∃ u, z = .inl u ∧
        ∀ p ∈ gsupp pqAuthPrimIface HonestPrimAnsR
            (wireEval sync (.cons u (.cons (t := embedTy m5CpaPreLegHTy) (.inl u) (.cons xv (.cons s ρ))))),
          P (p.1, ((p.2, u.1.2), u.2))) :
    ∀ v ∈ gsupp pqAuthPrimIface HonestPrimAnsR
        (wireEval
          (.bind (liftM5Comp1 tlAuthPrim c
              (.pair (.pair (.pair (.fst (.fst (.fst .v1))) (.snd (.fst .v1))) .v0) (.snd .v1)))
            (.caseSum .v0
              (.bind sync
                (.ret (.inl (.pair (.fst .v0) (.pair (.pair (.snd .v0) (.snd (.fst .v1))) (.snd .v1))))))
              (.ret (.inr (.pair (.fst .v0) (.pair (.snd .v0) .v3))))))
          (.cons xv (.cons s ρ))),
      Sum.elim P Q v := by
  intro v hv
  obtain ⟨z, hz, hvz⟩ := mem_gsupp_bind hv
  obtain ⟨u, rfl, hp⟩ := hPre z (mem_gsupp_liftM5Comp1 c _ hz)
  have hvz' : v ∈ gsupp pqAuthPrimIface HonestPrimAnsR
      (wireEval (.bind sync
        (.ret (.inl (.pair (.fst .v0) (.pair (.pair (.snd .v0) (.snd (.fst .v1))) (.snd .v1))))))
        (.cons u (.cons (t := embedTy m5CpaPreLegHTy) (.inl u) (.cons xv (.cons s ρ))))) := hvz
  obtain ⟨p, hpg, hvp⟩ := mem_gsupp_bind hvz'; cases mem_gsupp_pure hvp
  exact hp p hpg

private theorem gsupp_cpaSendPost_ne_gen
    {Γ : List (Ty pqAtomicSig)} {xv : authSendQAtomicTy.denote}
    {s : m5CpaShadowStHTy.denote} {ρ : Env Γ}
    (c : Comp pqxdhOps pqPrimIface
      [.prod (.prod (.prod authM5StateTy m5CpaMetaTy) sendQTy) idealShadowTy] m5CpaResLegHTy)
    (sync : Comp pqAtomicOps pqAuthPrimIface
      (embedTy m5CpaResLegTy :: authSendQAtomicTy :: m5CpaShadowStTy :: Γ)
      (.prod authRespAtomicTy authM5ShadowStTy))
    {P : (Ty.prod authRespAtomicTy m5CpaShadowStHTy).denote → Prop}
    (hPost : ∀ z, InGsuppAP c (.cons (((s.1.1.1, s.1.2), xv), s.2) .nil) z →
      ∀ p ∈ gsupp pqAuthPrimIface HonestPrimAnsR
          (wireEval sync (.cons (t := embedTy m5CpaResLegTy) z.1 (.cons xv (.cons s.1 ρ)))),
        P (p.1, ((p.2, z.1.2), z.2))) :
    ∀ v ∈ gsupp pqAuthPrimIface HonestPrimAnsR
        (wireEval (shadowBindC (t := embedTy m5CpaResLegTy)
            (liftM5Comp1 tlAuthPrim c
              (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2))
            (.bind sync (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v1))))))
          (.cons xv (.cons s ρ))), P v := by
  intro v hv
  obtain ⟨z, hz, q, hq1, hvEq⟩ := mem_gsupp_shadowBindC _ _ xv s.1 s.2 ρ hv
  obtain ⟨p, hpg, hqp⟩ := mem_gsupp_bind hq1; cases mem_gsupp_pure hqp
  rw [hvEq]
  exact hPost z (mem_gsupp_liftM5Comp1 c _ hz) p hpg

section IrredCpaHon
attribute [local irreducible] wireEval gsupp

private theorem cpa_res_hon {S : Setup} {b : QueryBudget} {w n k M : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : k ≤ 2 * b.q_total + 1) (hM : M ≤ 116508)
    {ch : Bytes × Bytes × Bytes} {t : AuthQuery S}
    (ht : (∃ u i bu m0 m1, t = .sendOPK u i bu m0 m1 ∧ m0.length = M ∧ m1.length = M) ∨
          (∃ u i bu m0 m1, t = .sendNoOPK u i bu m0 m1 ∧ m0.length = M ∧ m1.length = M))
    (hch0 : ch.2.1.length ≤ M) (hch1 : ch.2.2.length ≤ M)
    {pv : m5CpaPayloadAtomTy.denote} {s : m5CpaShadowStHTy.denote} {y : Option Bytes}
    (hS : SatW w 0 (authN0 b k) (cpaStH n0N) s)
    (hPv : SatW w M (authN0 b k) (cpaPayShpH n0N) pv)
    (hy : CpaIn₂Honest ch y) :
    let hw0 := hw0OfSide hs
    ∀ v ∈ gsupp (kiPrJ w hw0) HonestPrimAnsR
        (wireEval (canonAuCpaM5R2 S b w hw0).resume (.cons s (.cons pv (.cons y .nil)))),
      RespFitR t (authRdec (projVal authRT v.1)) ∧
      SatW w 0 (authN0 b (k + 1)) (cpaStH n0N) v.2 := by
  intro hw0; rw [canonAuCpaM5R2_resume_eq]
  refine gsupp_canonAuthPrimC_reSamp_honest hw0 _ (cpa_inRange_all S b).2.2.2.1 ?_
  have hCtx := auth_ctx hs (M := M) (k := k) (by omega) (hk.trans (Nat.le_succ _))
  have hN := authN0_ge32 b k
  have hSM := sat_rshp_mono_noM (M2 := M) cpaStH_noM le_rfl hS
  have hOy := cpa_optCt_hon_sat (w := w) (N0 := authN0 b k) hch0 hch1 hy
  have hFs : ValFitsW w sEnc m5CpaShadowStHTy s := valFitsW_of_sat_rshp hCtx cpaStH_caps hSM
  have hFpv : ValFitsW w sEnc m5CpaPayloadAtomTy pv := valFitsW_of_sat_rshp hCtx cpaPayH_caps hPv
  have hFy : ValFitsW w sEnc (.opt (PB authMaxWireLen)) y :=
    valFitsW_of_sat_rshp hCtx (by krfl) hOy
  have hF0 : EnvFitsW w sEnc (.cons (t := m5CpaShadowStHTy) s (.cons (t := m5CpaPayloadAtomTy) pv
      (.cons (t := (.opt (PB authMaxWireLen) : Ty pqAtomicSig)) y .nil))) :=
    ⟨hFs, hFpv, hFy, trivial⟩
  obtain ⟨w0, hCore⟩ := cert_prim_hon1 hCtx (eval_cpaRes_hon S) (capsOk_cpaRes _) trivial
    (compNatLitsOk_prim_of_leBI (by omega) _ lits_cpaRes)
    (.cons (((s.1.1.1, s.1.2), (pv, y)), s.2) .nil)
    ⟨⟨⟨⟨hFs.1.1.1, hFs.1.2⟩, ⟨hFpv, hFy⟩⟩, hFs.2⟩, trivial⟩
    ⟨⟨⟨⟨hSM.1.1.1, hSM.1.2⟩, ⟨hPv, hOy⟩⟩, hSM.2⟩, trivial⟩
  rw [cpaResCoreC_eq] at hCore
  have hAll : HonOk w
      (aeadCpaM5_1KeyKindProgH S b).resume (.cons s (.cons pv (.cons y .nil)))
      (fun v => RespFitR t (authRdec (projVal authRT v.1)) ∧
        SatW w 0 (authN0 b (k + 1)) (cpaStH n0N) v.2)
      (w0 + 0) := by
    dsimp only [aeadCpaM5_1KeyKindProgH, cpaM5KindResumeHC]
    exact compOkAt_bind (w1 := w0) hF0
      (compOkAt_liftM5Comp1_raw tlAuthPrim m5CpaResumeLegHC
        (.pair (.pair (.pair (.fst (.fst (.fst .v0))) (.snd (.fst .v0))) (.pair .v1 .v2)) (.snd .v0))
        (.cons s (.cons pv (.cons y .nil))) hF0
        ⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩, trivial⟩ rfl hCore)
      fun _ _ hz => compOkAt_ret ⟨trivial, ⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩
        ⟨respSendOutH_to_respFitR ht hz.1.1.1,
         sat_rshp_step cpaStH_shift cpaStH_noM (authN0_succ b k).le
           ⟨⟨⟨hz.1.1.2, sat_rshp_to_next_noM roBoth_noM roBoth_le hSM.1.1.2⟩, hz.1.2⟩, hz.2⟩⟩
        (by rfl)
  exact hAll.2.1

private theorem cpa_recvArm_hon {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : k ≤ 2 * b.q_total + 1)
    (s : m5CpaShadowStHTy.denote) (t : AuthQuery S) (hq : ((authGame S).encQ t).length ≤ n)
    (hS : SatW w 0 (authN0 b k) (cpaStH n0N) s)
    (opk : Bool) (k' : Fin S.N_id) (j : Fin S.N_recv) (oVal : ℕ)
    (msg : _root_.SignalPqxdh.PreKeyMsg)
    (htEq : if opk then ∃ o : Fin S.N_opk, o.val = oVal ∧ t = .recvOPK k' j o msg
            else ∃ l : Fin S.N_no_opk, l.val = oVal ∧ t = .recvNoOPK k' j l msg) :
    let F := FK S b
    let xv : authRecvQAtomicTy.denote :=
      (k'.val, (j.val, (oVal, _root_.SignalPqxdh.Costed.preKeyMsgV msg)))
    ∀ u ∈ gsupp pqAuthPrimIface HonestPrimAnsR
        (wireEval (cpaM5RecvArmHC S F opk) (.cons xv (.cons s (.cons ((authCodec S).qenc t) .nil)))),
      RespFitR t (authRdec (projVal authRT u.1)) ∧
      SatW w 0 (authN0 b (k + 1)) (cpaStH n0N) u.2 := by
  intro F xv
  have hn : n ≤ 2 ^ 20 := hs.2.2.1
  have hN := authN0_ge32 b k
  have hCtx0 := auth_ctx hs (M := 0) (k := k) (Nat.zero_le _) (hk.trans (Nat.le_succ _))
  have hFs : ValFitsW w sEnc m5CpaShadowStHTy s := valFitsW_of_sat_rshp hCtx0 cpaStH_caps hS
  have hFq : ValFitsW w sEnc (authCodec S).Q ((authCodec S).qenc t) := auth_q_fit hs hq
  have hFxv : ValFitsW w sEnc authRecvQAtomicTy xv := by
    cases opk <;> (rcases htEq with ⟨o, rfl, hte⟩; rw [hte] at hFq; exact hFq)
  have hM17 : msg.aeadCt.length ≤ 116508 := by
    have henc : (BitCodec.encode t).length ≤ n := hq
    cases opk <;> (
      rcases htEq with ⟨o, _, hte⟩; rw [hte] at henc
      change (enc (_ : Nat) ++ enc k' ++ enc j ++ enc o ++
        ((enc msg.hdr.ikAPk ++ enc msg.hdr.ekAPk ++ enc msg.hdr.spkId ++ enc msg.hdr.opkId? ++
          enc msg.hdr.pqspkId ++ enc msg.hdr.kemCt) ++ enc msg.ephAPk ++
          enc msg.pqRatchetMsg ++ enc msg.aeadCt)).length ≤ n at henc
      simp only [List.length_append, enc, encode_bytes_len] at henc; omega)
  have hCtx := auth_ctx hs (M := msg.aeadCt.length) (k := k) (by omega) (hk.trans (Nat.le_succ _))
  have hSM := sat_rshp_mono_noM (M2 := msg.aeadCt.length) cpaStH_noM le_rfl hS
  have hSm : TagsSmall (authN0 b k) (tsRecv opk) := by
    cases opk <;> exact tagsSmall_of_smallB (by omega) _ rfl
  have hFinish : ∀ {outR : RShp authRespAtomicTy} {w0 : ℕ}
      (_ : HonOk w
        (rawPrimLift1 (m5CpaRecvClosedHC S F.K_on F.K_ro opk)) (.cons ((s.1.1.1, xv), s.2) .nil)
        (fun z => SatW w msg.aeadCt.length (authN0 b k) (t := (embedTy RSM5)) (outR, cpaM5StShpH nNext) z) w0)
      (_ : ∀ r, SatW w msg.aeadCt.length (authN0 b k) outR r →
        RespFitR t (authRdec (projVal authRT r))),
      ∀ u ∈ gsupp pqAuthPrimIface HonestPrimAnsR
          (wireEval (cpaM5RecvArmHC S F opk) (.cons xv (.cons s (.cons ((authCodec S).qenc t) .nil)))),
        RespFitR t (authRdec (projVal authRT u.1)) ∧
        SatW w 0 (authN0 b (k + 1)) (cpaStH n0N) u.2 :=
    fun {outR w0} hCore hFit => by
      suffices ∃ cap, HonOk w (cpaM5RecvArmHC S F opk) (.cons xv (.cons s (.cons ((authCodec S).qenc t) .nil)))
          (fun u => RespFitR t (authRdec (projVal authRT u.1)) ∧ SatW w 0 (authN0 b (k + 1)) (cpaStH n0N) u.2) cap
        from this.choose_spec.2.1
      unfold cpaM5RecvArmHC
      exact ⟨_, compOkAt_shadowBindC (I := pqAuthPrimIface) _ _ xv s.1 s.2 (.cons ((authCodec S).qenc t) .nil)
        ⟨hFxv, hFs, hFq, trivial⟩
        (P1 := fun tv sh' =>
          SatW w msg.aeadCt.length (authN0 b k) (t := (.prod authRespAtomicTy authM5AtomicTy)) (outR, cpaM5StShpH nNext) tv ∧
          SatW w msg.aeadCt.length (authN0 b k) (t := shA) (cpaIdealShpH nNext) sh')
        (P2 := fun r st1 sh' => RespFitR t (authRdec (projVal authRT r)) ∧
          SatW w 0 (authN0 b (k + 1)) (cpaStH n0N) (st1, sh'))
        (w1 := w0 + 0)
        (compOkAt_bind ⟨hFxv, hFs.1, hFs.2, hFq, trivial⟩
          (compOkAt_liftM5Comp1_raw tlAuthPrim (m5CpaRecvClosedHC S F.K_on F.K_ro opk)
            (.pair (.pair (.fst (.fst .v1)) .v0) .v2)
            (.cons xv (.cons s.1 (.cons s.2 (.cons ((authCodec S).qenc t) .nil))))
            ⟨hFxv, hFs.1, hFs.2, hFq, trivial⟩ ⟨⟨trivial, trivial⟩, trivial⟩ rfl hCore)
          fun _ _ hy => compOkAt_ret ⟨trivial, trivial⟩ ⟨hy, sat_rshp_to_next_noM cpaIdealH_noM cpaIdealH_le hSM.2⟩ (by rfl))
        fun tv _ hftv _ htv =>
          compOkAt_bind ⟨hftv, hFxv, hFs.1, hFq, trivial⟩
            (compOkAt_syncM5_hon hCtx hN (.cons tv (.cons xv (.cons s.1 (.cons ((authCodec S).qenc t) .nil))))
              ⟨hftv, hFxv, hFs.1, hFq, trivial⟩ .v0 (.snd (.fst .v2))
              trivial trivial rfl rfl htv.1.2 hSM.1.1.2)
            fun p _ hp => compOkAt_ret ⟨trivial, ⟨trivial, trivial⟩⟩
              ⟨hFit p.1 (hp.1.symm ▸ htv.1.1),
               sat_rshp_step cpaStH_shift cpaStH_noM (authN0_succ b k).le
                 ⟨⟨⟨hp.2.1.symm ▸ htv.1.2, hp.2.2⟩,
                   sat_rshp_to_next_noM cpaMeta_noM cpaMeta_le hSM.1.2⟩, htv.2⟩⟩ (by rfl)⟩
  by_cases hkem : 165 ≤ msg.hdr.kemCt.length
  · have hqH := authQueryRecvShpH_sat (w := w) (M := msg.aeadCt.length) (idx := 0) hs.2.2.2.1 hN hn t
      (by cases opk <;> (rcases htEq with ⟨o, _, hte⟩; first | exact Or.inl ⟨k', j, o, msg, hte, le_rfl⟩ | exact Or.inr ⟨k', j, o, msg, hte, le_rfl⟩)) hq
    have hxv : SatW w msg.aeadCt.length (authN0 b k) recvShH xv := by
      cases opk <;> (rcases htEq with ⟨o, rfl, hte⟩; rw [hte] at hqH; exact hqH)
    obtain ⟨_, hCore⟩ := cert_prim_hon1 hCtx (eval_cpaRecv_hon S F.K_on F.K_ro opk)
      (capsOk_tsRecv S F opk) hSm (compNatLitsOk_prim_of_leBI (by omega) _ (lits_cpaRecv S F.K_on F.K_ro opk))
      (.cons ((s.1.1.1, xv), s.2) .nil) ⟨⟨⟨hFs.1.1.1, hFxv⟩, hFs.2⟩, trivial⟩
      ⟨⟨⟨hSM.1.1.1, hxv⟩, hSM.2⟩, trivial⟩
    rw [cpaRecvCoreC_eq] at hCore
    exact hFinish hCore (fun _ => respRecvOutH_to_respFitR (by
      cases opk <;> (rcases htEq with ⟨o, _, hte⟩; first | exact Or.inl ⟨k', j, o, msg, hte, hkem, le_rfl⟩ | exact Or.inr ⟨k', j, o, msg, hte, hkem, le_rfl⟩)))
  · have hqH := authQueryRecvShortKemShpH_sat (w := w) (M := msg.aeadCt.length) (idx := 0)
      hs.2.2.2.1 hN hn t
      (by cases opk <;> (rcases htEq with ⟨o, _, hte⟩; first | exact Or.inl ⟨k', j, o, msg, hte, by omega⟩ | exact Or.inr ⟨k', j, o, msg, hte, by omega⟩)) hq
    have hxv : SatW w msg.aeadCt.length (authN0 b k) recvShShortH xv := by
      cases opk <;> (rcases htEq with ⟨o, rfl, hte⟩; rw [hte] at hqH; exact hqH)
    obtain ⟨_, hCore⟩ := cert_prim_hon1 hCtx (eval_cpaRecvShort_hon S F.K_on F.K_ro opk)
      (capsOk_tsRecv S F opk) hSm (compNatLitsOk_prim_of_leBI (by omega) _ (lits_cpaRecv S F.K_on F.K_ro opk))
      (.cons ((s.1.1.1, xv), s.2) .nil) ⟨⟨⟨hFs.1.1.1, hFxv⟩, hFs.2⟩, trivial⟩
      ⟨⟨⟨hSM.1.1.1, hxv⟩, hSM.2⟩, trivial⟩
    rw [cpaRecvCoreC_eq] at hCore
    exact hFinish hCore (fun _ => respRecvShortKemOutH_to_respFitR (q := t))

private abbrev CpaHonP1 (S : Setup) (b : QueryBudget) (w k : ℕ) (t : AuthQuery S)
    (u : (authRespAtomicTy.prod m5CpaShadowStHTy).denote) : Prop :=
  RespFitR t (authRdec (projVal authRT u.1)) ∧ SatW w 0 (authN0 b (k + 1)) (cpaStH n0N) u.2

private abbrev CpaHonP2 (S : Setup) (b : QueryBudget) (w n k : ℕ) (t : AuthQuery S)
    (u : (m5CpaChOutAtomTy.prod (m5CpaPayloadAtomTy.prod m5CpaShadowStHTy)).denote) : Prop :=
  cpaChOK n u.1 ∧ ∃ M ≤ 116508,
    ((∃ u' i bu m0 m1, t = .sendOPK u' i bu m0 m1 ∧ m0.length = M ∧ m1.length = M) ∨
     (∃ u' i bu m0 m1, t = .sendNoOPK u' i bu m0 m1 ∧ m0.length = M ∧ m1.length = M)) ∧
    u.1.2.1.length ≤ M ∧ u.1.2.2.length ≤ M ∧
    SatW w M (authN0 b (k + 1)) (cpaPayShpH n0N) u.2.1 ∧ SatW w 0 (authN0 b (k + 1)) (cpaStH n0N) u.2.2

section SendHonNeWrap
attribute [local irreducible] m5CpaSendPostClosedHC m5CpaSendPreClosedHC

private theorem cpa_sendBoth_hon_ne {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : k ≤ 2 * b.q_total + 1)
    (s : m5CpaShadowStHTy.denote) (t : AuthQuery S) (hq : ((authGame S).encQ t).length ≤ n)
    (hS : SatW w 0 (authN0 b k) (cpaStH n0N) s)
    (opk : Bool) (u' : Fin S.N_id) (iVal : ℕ) (bu : _root_.SignalPqxdh.PreKeyBundleInput)
    (m0 m1 : Bytes) (hmEq : m0.length ≠ m1.length)
    (htEq : if opk then ∃ i : Fin S.N_send_opk, i.val = iVal ∧ t = .sendOPK u' i bu m0 m1
            else ∃ i : Fin S.N_send_no_opk, i.val = iVal ∧ t = .sendNoOPK u' i bu m0 m1) :
    let F := FK S b
    let xv : authSendQAtomicTy.denote :=
      (u'.val, (iVal, (_root_.ReductionDsl.bundleV bu, (m0, m1))))
    let ρ := Env.cons xv (.cons s (.cons ((authCodec S).qenc t) .nil))
    (∀ v ∈ gsupp pqAuthPrimIface HonestPrimAnsR (wireEval (cpaM5SendPostArmHC S F opk) ρ),
      CpaHonP1 S b w k t v) ∧
    (∀ v ∈ gsupp pqAuthPrimIface HonestPrimAnsR (wireEval (cpaM5SendPreArmHC S F opk) ρ),
      Sum.elim (CpaHonP1 S b w k t) (CpaHonP2 S b w n k t) v) := by
  intro F xv ρ
  have hN := authN0_ge32 b k
  have hCtx0 := auth_ctx hs (M := 0) (k := k) (Nat.zero_le _) (hk.trans (Nat.le_succ _))
  have hFs : ValFitsW w sEnc m5CpaShadowStHTy s := valFitsW_of_sat_rshp hCtx0 cpaStH_caps hS
  have hFq : ValFitsW w sEnc (authCodec S).Q ((authCodec S).qenc t) := auth_q_fit hs hq
  have hFxv : ValFitsW w sEnc authSendQAtomicTy xv := by
    cases opk <;> (rcases htEq with ⟨i, rfl, hte⟩; rw [hte] at hFq; exact hFq)
  have hStep : ∀ {M : ℕ} {u},
      SatW w M (authN0 b k) (cpaStH nNext) u →
      SatW w 0 (authN0 b (k + 1)) (cpaStH n0N) u :=
    sat_rshp_step cpaStH_shift cpaStH_noM (authN0_succ b k).le
  have hNe := m5CpaSend_hon_ne (S := S) (F := F) opk (show xv.2.2.2.1.length ≠ xv.2.2.2.2.length from hmEq) hS
  have hNoneFit : RespFitR t (authRdec (projVal authRT
      (aNoneAtomicE.eval (.cons (t := (.unit : Ty pqAtomicSig)) () .nil)))) := by
    cases opk <;> (rcases htEq with ⟨_, _, hte⟩; simp [hte, RespFitR, authRdec, projVal, aNoneAtomicE, Expr.eval])
  constructor
  · refine gsupp_cpaSendPost_ne_gen (m5CpaSendPostClosedHC S F.K_on F.K_ro opk)
        (syncM5ShadowRespC F.K_cap (.fst .v0) (.snd (.fst .v2))) fun z hz => ?_
    obtain ⟨hr1, hr2, hr3, hr4⟩ := hNe.2 z hz
    have hFz1 : ValFitsW w sEnc (embedTy m5CpaResLegTy) z.1 :=
      ⟨⟨by rw [hr1]; trivial, hr2.symm ▸ hFs.1.1.1⟩, valFitsW_of_sat_rshp hCtx0 (by krfl) hr4⟩
    have hSync := compOkAt_syncM5_hon hCtx0 hN
      (.cons (t := embedTy m5CpaResLegTy) z.1 (.cons xv (.cons s.1 (.cons ((authCodec S).qenc t) .nil))))
      ⟨hFz1, hFxv, hFs.1, hFq, trivial⟩ (.fst .v0) (.snd (.fst .v2))
      trivial trivial rfl rfl (hr2.symm ▸ sat_rshp_le cpaM5StH_le hS.1.1.1) hS.1.1.2
    exact fun p hpv =>
      let ⟨hp1, hp21, hp22⟩ := hSync.2.1 p hpv
      ⟨by rw [hp1.trans hr1]; exact hNoneFit,
       hStep ⟨⟨⟨hp21.trans hr2 ▸ sat_rshp_le cpaM5StH_le hS.1.1.1, hp22⟩, hr4⟩,
         hr3.symm ▸ sat_rshp_to_next_noM cpaIdealH_noM cpaIdealH_le hS.2⟩⟩
  · refine gsupp_cpaSendPre_ne_gen (m5CpaSendPreClosedHC S F.K_on F.K_ro opk)
        (syncM5ShadowRespC F.K_cap (.fst (.fst .v0)) (.snd (.fst (.fst .v3)))) fun z hz => ?_
    obtain ⟨u, hzu, h1, h2, h3, h4⟩ := hNe.1 z hz
    have hFu : ValFitsW w sEnc (embedTy m5CpaResLegHTy) u :=
      ⟨⟨⟨by rw [h1]; trivial, h2.symm ▸ hFs.1.1.1⟩, valFitsW_of_sat_rshp hCtx0 (by krfl) h4⟩,
        h3.symm ▸ hFs.2⟩
    have hSync := compOkAt_syncM5_hon hCtx0 hN
      (.cons u (.cons (t := embedTy m5CpaPreLegHTy) (.inl u) ρ))
      ⟨hFu, hFu, hFxv, hFs, hFq, trivial⟩ (.fst (.fst .v0)) (.snd (.fst (.fst .v3)))
      trivial trivial rfl rfl (h2.symm ▸ sat_rshp_le cpaM5StH_le hS.1.1.1) hS.1.1.2
    exact ⟨u, hzu, fun p hpv =>
      let ⟨hp1, hp21, hp22⟩ := hSync.2.1 p hpv
      ⟨by rw [hp1.trans h1]; exact hNoneFit,
       hStep ⟨⟨⟨hp21.trans h2 ▸ sat_rshp_le cpaM5StH_le hS.1.1.1, hp22⟩, h4⟩,
         h3.symm ▸ sat_rshp_to_next_noM cpaIdealH_noM cpaIdealH_le hS.2⟩⟩⟩

end SendHonNeWrap

private theorem cpa_sendBoth_hon {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : k ≤ 2 * b.q_total + 1)
    (s : m5CpaShadowStHTy.denote) (t : AuthQuery S) (hq : ((authGame S).encQ t).length ≤ n)
    (hS : SatW w 0 (authN0 b k) (cpaStH n0N) s)
    (opk : Bool) (u' : Fin S.N_id) (iVal : ℕ) (bu : _root_.SignalPqxdh.PreKeyBundleInput)
    (m0 m1 : Bytes)
    (htEq : if opk then ∃ i : Fin S.N_send_opk, i.val = iVal ∧ t = .sendOPK u' i bu m0 m1
            else ∃ i : Fin S.N_send_no_opk, i.val = iVal ∧ t = .sendNoOPK u' i bu m0 m1) :
    let F := FK S b
    let xv : authSendQAtomicTy.denote :=
      (u'.val, (iVal, (_root_.ReductionDsl.bundleV bu, (m0, m1))))
    let ρ := Env.cons xv (.cons s (.cons ((authCodec S).qenc t) .nil))
    (∀ v ∈ gsupp pqAuthPrimIface HonestPrimAnsR (wireEval (cpaM5SendPostArmHC S F opk) ρ),
      CpaHonP1 S b w k t v) ∧
    (∀ v ∈ gsupp pqAuthPrimIface HonestPrimAnsR (wireEval (cpaM5SendPreArmHC S F opk) ρ),
      Sum.elim (CpaHonP1 S b w k t) (CpaHonP2 S b w n k t) v) := by
  intro F xv ρ
  let P1 := CpaHonP1 S b w k t; let P2 := CpaHonP2 S b w n k t
  have hn : n ≤ 2 ^ 20 := hs.2.2.1
  have hN := authN0_ge32 b k
  have hCtx0 := auth_ctx hs (M := 0) (k := k) (Nat.zero_le _) (hk.trans (Nat.le_succ _))
  have hFs : ValFitsW w sEnc m5CpaShadowStHTy s := valFitsW_of_sat_rshp hCtx0 cpaStH_caps hS
  have hFq : ValFitsW w sEnc (authCodec S).Q ((authCodec S).qenc t) := auth_q_fit hs hq
  have hFxv : ValFitsW w sEnc authSendQAtomicTy xv := by
    cases opk <;> (rcases htEq with ⟨i, rfl, hte⟩; rw [hte] at hFq; exact hFq)
  have hStep : ∀ {M : ℕ} {u},
      SatW w M (authN0 b k) (cpaStH nNext) u →
      SatW w 0 (authN0 b (k + 1)) (cpaStH n0N) u :=
    sat_rshp_step cpaStH_shift cpaStH_noM (authN0_succ b k).le
  by_cases hmEq : m0.length = m1.length
  · have hlen := cpa_sendQ_len_le hq
    have hM : m0.length ≤ n / 9 := by
      cases opk <;> (rcases htEq with ⟨i, _, hte⟩; first | exact (hlen.1 _ _ _ _ _ hte).1 | exact (hlen.2 _ _ _ _ _ hte).1)
    have hM17 : m0.length ≤ 116508 := by omega
    have hCtx := auth_ctx hs (M := m0.length) (k := k) (by omega) (hk.trans (Nat.le_succ _))
    have hSM := sat_rshp_mono_noM (M2 := m0.length) cpaStH_noM le_rfl hS
    have htEx :
        (∃ u'' i' bu' m0' m1', t = .sendOPK u'' i' bu' m0' m1' ∧ m0'.length = m0.length ∧ m1'.length = m0.length) ∨
        (∃ u'' i' bu' m0' m1', t = .sendNoOPK u'' i' bu' m0' m1' ∧ m0'.length = m0.length ∧ m1'.length = m0.length) := by
      cases opk <;> (rcases htEq with ⟨i, _, hte⟩; first | exact Or.inl ⟨u', i, bu, m0, m1, hte, rfl, hmEq.symm⟩ | exact Or.inr ⟨u', i, bu, m0, m1, hte, rfl, hmEq.symm⟩)
    have hqH := authQuerySendShpH_sat (w := w) (M := m0.length) (idx := 0) hs.2.2.2.1 hN hn t
      (by cases opk <;> (rcases htEq with ⟨i, _, hte⟩; first | exact Or.inl ⟨u', i, bu, m0, m1, hte, le_rfl, hmEq.symm.le⟩ | exact Or.inr ⟨u', i, bu, m0, m1, hte, le_rfl, hmEq.symm.le⟩)) hq
    have hxv : SatW w m0.length (authN0 b k) sendShH xv := by
      cases opk <;> (rcases htEq with ⟨i, rfl, hte⟩; rw [hte] at hqH; exact hqH)
    have hSm := tagsSmall_of_smallB (N0 := authN0 b k) (by omega) tsSend rfl
    constructor
    · obtain ⟨w0, hCore⟩ := cert_prim_hon1 hCtx (eval_cpaSendPost_hon S F.K_on F.K_ro opk)
        (capsOk_tsSend S F opk).2 hSm (compNatLitsOk_prim_of_leBI (by omega) _ (lits_cpaSendPost S F.K_on F.K_ro opk))
        (.cons (((s.1.1.1, s.1.2), xv), s.2) .nil)
        ⟨⟨⟨⟨hFs.1.1.1, hFs.1.2⟩, hFxv⟩, hFs.2⟩, trivial⟩
        ⟨⟨⟨⟨hSM.1.1.1, hSM.1.2⟩, hxv⟩, hSM.2⟩, trivial⟩
      rw [cpaSendPostCoreC_eq] at hCore
      suffices ∃ cap, HonOk w (cpaM5SendPostArmHC S F opk) ρ P1 cap from this.choose_spec.2.1
      unfold cpaM5SendPostArmHC
      exact ⟨_, compOkAt_shadowBindC (I := pqAuthPrimIface) _ _ xv s.1 s.2 (.cons ((authCodec S).qenc t) .nil)
        ⟨hFxv, hFs, hFq, trivial⟩
        (P1 := fun tv sh' => SatW w m0.length (authN0 b k) (cpaResShpH S) (tv, sh'))
        (P2 := fun r st1 sh' => P1 (r, (st1, sh'))) (w1 := w0)
        (compOkAt_liftM5Comp1_raw tlAuthPrim (m5CpaSendPostClosedHC S F.K_on F.K_ro opk)
          (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2)
          (.cons xv (.cons s.1 (.cons s.2 (.cons ((authCodec S).qenc t) .nil))))
          ⟨hFxv, hFs.1, hFs.2, hFq, trivial⟩ ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩ rfl hCore)
        fun tv _ hftv _ htv =>
          compOkAt_bind ⟨hftv, hFxv, hFs.1, hFq, trivial⟩
            (compOkAt_syncM5_hon hCtx hN (.cons tv (.cons xv (.cons s.1 (.cons ((authCodec S).qenc t) .nil))))
              ⟨hftv, hFxv, hFs.1, hFq, trivial⟩ (.fst .v0) (.snd (.fst .v2))
              trivial trivial rfl rfl htv.1.1.2 hSM.1.1.2)
            fun p _ hp => compOkAt_ret ⟨trivial, ⟨trivial, trivial⟩⟩
              ⟨respSendOutH_to_respFitR htEx (hp.1.symm ▸ htv.1.1.1),
               hStep ⟨⟨⟨hp.2.1.symm ▸ htv.1.1.2, hp.2.2⟩, htv.1.2⟩, htv.2⟩⟩ (by rfl)⟩
    · obtain ⟨w0, hCore⟩ := cert_prim_hon1 hCtx (eval_cpaSendPre_hon S F.K_on F.K_ro opk)
        (capsOk_tsSend S F opk).1 hSm (compNatLitsOk_prim_of_leBI (by omega) _ (lits_cpaSendPre S F.K_on F.K_ro opk))
        (.cons (((s.1.1.1, s.1.2), xv), s.2) .nil)
        ⟨⟨⟨⟨hFs.1.1.1, hFs.1.2⟩, hFxv⟩, hFs.2⟩, trivial⟩
        ⟨⟨⟨⟨hSM.1.1.1, hSM.1.2⟩, hxv⟩, hSM.2⟩, trivial⟩
      rw [cpaSendPreCoreC_eq] at hCore
      suffices ∃ cap, HonOk w (cpaM5SendPreArmHC S F opk) ρ (Sum.elim P1 P2) cap from this.choose_spec.2.1
      unfold cpaM5SendPreArmHC
      exact ⟨_, compOkAt_bind (w2 := 0 + ((45307800 + 44548000 * bits F.K_cap) + 0)) ⟨hFxv, hFs, hFq, trivial⟩
        (compOkAt_liftM5Comp1_raw tlAuthPrim (m5CpaSendPreClosedHC S F.K_on F.K_ro opk)
          (.pair (.pair (.pair (.fst (.fst (.fst .v1))) (.snd (.fst .v1))) .v0) (.snd .v1))
          ρ ⟨hFxv, hFs, hFq, trivial⟩ ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩ rfl hCore)
        fun z hfz hz =>
          compOkAt_caseSum ⟨hfz, hFxv, hFs, hFq, trivial⟩ (e := .v0) trivial le_rfl
            (fun a ha hfa => by
              change z = .inl a at ha; rw [ha] at hz
              exact compOkAt_bind ⟨hfa, hfz, hFxv, hFs, hFq, trivial⟩
                (compOkAt_syncM5_hon hCtx hN (.cons a (.cons z ρ)) ⟨hfa, hfz, hFxv, hFs, hFq, trivial⟩
                  (.fst (.fst .v0)) (.snd (.fst (.fst .v3))) trivial trivial rfl rfl hz.1.1.2 hSM.1.1.2)
                fun p _ hp => compOkAt_ret ⟨trivial, ⟨trivial, trivial⟩, trivial⟩
                  ⟨respSendOutH_to_respFitR htEx (hp.1.symm ▸ hz.1.1.1),
                   hStep ⟨⟨⟨hp.2.1.symm ▸ hz.1.1.2, hp.2.2⟩, hz.1.2⟩, hz.2⟩⟩ (by rfl))
            (fun b' hb _ => by
              change z = .inr b' at hb; rw [hb] at hz
              have hc0 : b'.1.2.1.length ≤ m0.length := by have h0 : b'.1.2.1.length ≤ linOfM.eval m0.length := hz.1.2.1.1; simp only [linOfM, LinB.eval] at h0; omega
              have hc1 : b'.1.2.2.length ≤ m0.length := by have h1 : b'.1.2.2.length ≤ linOfM.eval m0.length := hz.1.2.2.1; simp only [linOfM, LinB.eval] at h1; omega
              exact compOkAt_mono (compOkAt_ret ⟨trivial, trivial, trivial⟩ (by
                change (9 * b'.1.2.1.length ≤ n ∧ 9 * b'.1.2.2.length ≤ n) ∧ _
                exact ⟨⟨by clear * - hc0 hM; omega, by clear * - hc1 hM; omega⟩, m0.length, hM17, htEx, hc0, hc1,
                  sat_rshp_step_sameM cpaPayH_shift (authN0_succ b k).le hz.2,
                  sat_rshp_mono_noM cpaStH_noM (authN0_mono_succ b k) hS⟩) (by rfl))
                (fun _ h => h) (Nat.zero_le _))⟩
  · exact cpa_sendBoth_hon_ne hs hk s t hq hS opk u' iVal bu m0 m1 hmEq htEq

private theorem cpa_step_hon {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : k ≤ 2 * b.q_total + 1)
    (s : m5CpaShadowStHTy.denote) (t : AuthQuery S) (hq : ((authGame S).encQ t).length ≤ n)
    (hS : SatW w 0 (authN0 b k) (cpaStH n0N) s) :
    let hw0 := hw0OfSide hs
    let ρ := Env.cons s (.cons ((authCodec S).qenc t) .nil)
    (∀ v ∈ gsupp (kiPrJ w hw0) HonestPrimAnsR
        (wireEval (canonAuCpaM5R2 S b w hw0).handlePost ρ), CpaHonP1 S b w k t v) ∧
    (∀ v ∈ gsupp (kiPrJ w hw0) HonestPrimAnsR
        (wireEval (canonAuCpaM5R2 S b w hw0).handlePre ρ),
      Sum.elim (CpaHonP1 S b w k t) (CpaHonP2 S b w n k t) v) := by
  intro hw0 ρ
  let P1 := CpaHonP1 S b w k t; let P2 := CpaHonP2 S b w n k t
  rw [canonAuCpaM5R2_handlePost_eq, canonAuCpaM5R2_handlePre_eq]
  have hn : n ≤ 2 ^ 20 := hs.2.2.1; have hN := authN0_ge32 b k; let F := FK S b
  have hCtx0 := auth_ctx hs (M := 0) (k := k) (Nat.zero_le _) (hk.trans (Nat.le_succ _))
  have hFs : ValFitsW w sEnc m5CpaShadowStHTy s := valFitsW_of_sat_rshp hCtx0 cpaStH_caps hS
  have hFq : ValFitsW w sEnc (authCodec S).Q ((authCodec S).qenc t) := auth_q_fit hs hq
  have hStep : ∀ {u}, SatW w 0 (authN0 b k) (cpaStH nNext) u →
      SatW w 0 (authN0 b (k + 1)) (cpaStH n0N) u :=
    sat_rshp_step cpaStH_shift cpaStH_noM (authN0_succ b k).le
  have hBaseH : ∀ {arg : PT}
      (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
        Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5)
      (argShp : RShp (embedTy arg)) (ts : List FuelTag),
      checkHon2 (t1 := embedTy authRespTy) (t2 := embedTy authM5StateTy) (respBaseOutH S) (m5StShpH nNext)
        (evalCompR pqAuthPrimIface pqPrimHooksHonest true ts (.cons (m5StShpH n0N, argShp) .nil) (cpaBaseC step)) = true →
      CapsOk F (compLoopCaps pqAuthPrimIface (cpaBaseC step)) ts → TagsSmall (authN0 b k) ts →
      compLitsLeBI pqAuthPrimIface rfl 4096 (cpaBaseC step) = true →
      ∀ (av : (embedTy arg).denote), ValFitsW w sEnc (embedTy arg) av →
        SatW w 0 (authN0 b k) argShp av →
        ∀ u ∈ gsupp pqAuthPrimIface HonestPrimAnsR
            (wireEval (shadowArmC (sh := shA) (cpaM5BaseArmC step)) (.cons av ρ)), P1 u :=
    fun step argShp ts hH hCp hSm hL av hFv ha => by
      obtain ⟨_, hCore⟩ := cert_prim_hon2 hCtx0 hH hCp hSm
        (compNatLitsOk_prim_of_leBI (by clear * - hN; omega) _ hL)
        (.cons (s.1.1.1, av) .nil) ⟨⟨hFs.1.1.1, hFv⟩, trivial⟩ ⟨⟨cpaM5StH_to_m5StH0 hS.1.1.1, ha⟩, trivial⟩
      exact (compOkAt_cpaBaseArm step av s (.cons ((authCodec S).qenc t) .nil) hCore ⟨hFv, hFs, hFq, trivial⟩ fun _ hy =>
        ⟨respBaseOutH_to_respFitR (q := t) hy.1,
         hStep ⟨⟨⟨m5StH0_to_cpaM5StH hy.2, sat_rshp_to_next_noM roBoth_noM roBoth_le hS.1.1.2⟩,
           sat_rshp_to_next_noM cpaMeta_noM cpaMeta_le hS.1.2⟩,
           sat_rshp_to_next_noM cpaIdealH_noM cpaIdealH_le hS.2⟩⟩).2.1
  have hBaseQ : ∀ (t' : AuthQuery S), t = t' →
      (match t' with | .sendOPK .. | .sendNoOPK .. | .recvOPK .. | .recvNoOPK .. => False | _ => True) →
      SatW w 0 (authN0 b k) (PqAuthRegimePrim.authQueryBaseShpH S) ((authCodec S).qenc t') :=
    fun t' ht hne => authQueryBaseShpH_sat (w := w) (M := 0) (idx := 0) hs.2.2.2.1 hN hn t'
      ⟨(by rintro _ _ _ _ _ rfl; cases hne), (by rintro _ _ _ _ _ rfl; cases hne)⟩
      ⟨(by rintro _ _ _ _ rfl; cases hne), (by rintro _ _ _ _ rfl; cases hne)⟩ (ht ▸ hq)
  have hSm1 := tagsSmall_of_smallB (N0 := authN0 b k) (by clear * - hN; omega) [o1] rfl
  have hSm2 := tagsSmall_of_smallB (N0 := authN0 b k) (by clear * - hN; omega) [o1, o1] rfl
  have hRoH : ∀ {inT : Ty pqAtomicSig} {argS : RShp inT}
      {arm : Comp pqAtomicOps pqAuthPrimIface (inT :: m5CpaShadowStTy :: [(authCodec S).Q])
        (.prod authRespAtomicTy authM5ShadowStTy)}
      {body : Comp pqAtomicOps pqAuthPrimIface [.prod authM5ShadowStTy inT]
        (.prod authRespAtomicTy authM5ShadowStTy)},
      arm = .bind (.ret (.pair (.fst .v1) .v0)) (compRename (renHead (Γ := inT :: m5CpaShadowStTy :: [(authCodec S).Q])) body) →
      checkHon2 (respBaseOutH S) (cpaM5StShpH nNext, roBothAvlShpW nNext)
        (evalCompR pqAuthPrimIface pqPrimHooksHonest true [cK, cK]
          (.cons ((cpaM5StShpH n0N, roBothAvlShpW n0N), argS) .nil) body) = true →
      CapsOk F (compLoopCaps pqAuthPrimIface body) [cK, cK] →
      compLitsLeBI pqAuthPrimIface rfl 4096 body = true →
      ∀ (x : inT.denote), ValFitsW w sEnc inT x →
        SatW w 0 (authN0 b k) argS x →
        ∀ u ∈ gsupp pqAuthPrimIface HonestPrimAnsR
            (wireEval (shadowArmC (sh := shA) (.bind arm (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v2))))))
              (.cons x ρ)), P1 u := fun hEq hC hCp hL x hFv hx => by
    obtain ⟨_, hBody⟩ := cert_prim_hon2 hCtx0 hC hCp (tagsSmall_of_smallB (by omega) _ rfl)
      (compNatLitsOk_prim_of_leBI (by omega) _ hL) (.cons (s.1.1, x) .nil)
      ⟨⟨hFs.1.1, hFv⟩, trivial⟩ ⟨⟨hS.1.1, hx⟩, trivial⟩
    exact (compOkAt_cpaRoAny hEq x s (.cons ((authCodec S).qenc t) .nil) hBody ⟨hFv, hFs, hFq, trivial⟩ fun _ hp =>
      ⟨respBaseOutH_to_respFitR (q := t) hp.1,
       hStep ⟨⟨hp.2, sat_rshp_to_next_noM cpaMeta_noM cpaMeta_le hS.1.2⟩,
         sat_rshp_to_next_noM cpaIdealH_noM cpaIdealH_le hS.2⟩⟩).2.1
  have hRaw :
      (∀ v ∈ gsupp pqAuthPrimIface HonestPrimAnsR (wireEval (aeadCpaM5_1KeyKindProgH S b).handlePost ρ), P1 v) ∧
      (∀ v ∈ gsupp pqAuthPrimIface HonestPrimAnsR (wireEval (aeadCpaM5_1KeyKindProgH S b).handlePre ρ),
        Sum.elim P1 P2 v) := by
    dsimp only [aeadCpaM5_1KeyKindProgH, cpaM5KindHandlePostHC, cpaM5KindHandlePreHC, cpaM5WrapInlH]
    refine gsupp_dispatchAuthQ_prePost _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s t P1 P2
      (fun u ht => by
        subst ht
        exact hBaseH (fun mst u => m5InitPrin1KeyB false F.K_on mst u) NatB.ofN [o1]
          (by cpa_eval eval_m5InitPrin_hon false F.K_on S) (capsOk_m5Base F).1 hSm1
          (lits_m5Base F.K_on).1 u.val hFq (hBaseQ _ rfl trivial))
      (fun u ht => by
        subst ht
        exact hBaseH (fun mst u => m5CorruptB false F.K_on mst u) NatB.ofN [o1, o1]
          (by cpa_eval eval_m5Corrupt_hon false F.K_on S) (capsOk_m5Base F).2.1 hSm2
          (lits_m5Base F.K_on).2.1 u.val hFq (hBaseQ _ rfl trivial))
      (fun u j ht => by
        subst ht
        exact hBaseH (fun mst x => m5GenSpkB false F.K_on mst x) (NatB.ofN, NatB.ofN) [o1, o1]
          (by cpa_eval eval_m5GenSpk_hon false F.K_on S) (capsOk_m5Base F).2.2.1 hSm2
          (lits_m5Base F.K_on).2.2.1 (u.val, j.val) hFq (hBaseQ _ rfl trivial))
      (fun u j o ht => by
        subst ht
        exact hBaseH (fun mst x => m5GenOpkB false F.K_on mst x) (NatB.ofN, (NatB.ofN, NatB.ofN)) [o1]
          (by cpa_eval eval_m5GenOpk_hon false F.K_on S) (capsOk_m5Base F).2.2.2.1 hSm1
          (lits_m5Base F.K_on).2.2.2.1 (u.val, (j.val, o.val)) hFq (hBaseQ _ rfl trivial))
      (fun u' i bu m0 m1 ht => cpa_sendBoth_hon hs hk s t hq hS true u' i.val bu m0 m1 ⟨i, rfl, ht⟩)
      (fun u' i bu m0 m1 ht => cpa_sendBoth_hon hs hk s t hq hS false u' i.val bu m0 m1 ⟨i, rfl, ht⟩)
      (fun k' j o msg ht => cpa_recvArm_hon hs hk s t hq hS true k' j o.val msg ⟨o, rfl, ht⟩)
      (fun k' j l msg ht => cpa_recvArm_hon hs hk s t hq hS false k' j l.val msg ⟨l, rfl, ht⟩)
      (fun sec ht => by
        subst ht
        exact hRoH (cpaRoArm_eq F.K_cap) (eval_cpaRoBody_hon S F.K_cap) (capsOk_cpaRoBody F).1
          (lits_cpaRoBody F.K_cap) sec hFq (authQueryOffShpC_sat (w := w) (M := 0) (idx := 0) (N0 := authN0 b k) hn _ rfl hq))
      (fun rk dh ht => by
        subst ht
        exact hRoH (cpaRoRootArm_eq F.K_cap) (eval_cpaRoRootBody_hon S F.K_cap) (capsOk_cpaRoBody F).2
          (lits_cpaRoRootBody F.K_cap) (rk, dh) hFq (authQueryOffShpC_sat (w := w) (M := 0) (idx := 0) (N0 := authN0 b k) hn _ rfl hq))
      (fun ht =>
        have hP : P1 (aNoneAtomicE.eval (.cons (t := (.unit : Ty pqAtomicSig)) () .nil), s) :=
          ⟨by simp [ht, RespFitR, authRdec, projVal, aNoneAtomicE, Expr.eval],
           sat_rshp_mono_noM cpaStH_noM (authN0_mono_succ b k) hS⟩
        ⟨gsupp_wireEval_ret_imp hP, gsupp_wireEval_ret_imp hP⟩)
      (fun sk ht => by
        subst ht
        exact hBaseH (fun mst sk => m5RegisterB false mst sk) bMaxM []
          (by cpa_eval eval_m5Register_hon false S) (capsOk_m5Base F).2.2.2.2 trivial
          (lits_m5Base F.K_on).2.2.2.2 sk hFq (hBaseQ _ rfl trivial))
  exact ⟨gsupp_canonAuthPrimC_reSamp_honest hw0 _ (cpa_inRange_all S b).2.2.2.2.1 hRaw.1,
    gsupp_canonAuthPrimC_reSamp_honest hw0 _ (cpa_inRange_all S b).2.1 hRaw.2⟩

end IrredCpaHon

end PhaseSemantics

/-! ## §3. Cumulative Heap Schedule, Offline `costAtS`, Step Fuel, & Strict Challenge Decoder -/

section HeapAndHelpers

private def auCpaDelta (S : Setup) (b : QueryBudget) (n : ℕ) (k : Fin 2) : ℕ :=
  pqCanonDelta 10850 (authKindCounts b 0) n 280 100 6800050000 (authM5CpaSplitNums S b) k

private def auCpaHm (S : Setup) (b : QueryBudget) (n : ℕ) : ℕ :=
  pqCanonHm S b (b.q_ro + b.q_roRoot) (authNIO n) n

private def auCpaHp1 (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) (n c0 c1 : ℕ) : ℕ :=
  pqCanonHB w (authNIO n) +
    ((70 * (authNIO n + 1) + 30000) + (35 * (canonAuCpaM5R2 S b w hw0).init.cost + 1000000000)) +
    c0 * auCpaDelta S b n 0 + c1 * auCpaDelta S b n 1

private def auCpaHpCD (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) (n c0 c1 : ℕ) : ℕ :=
  auCpaHp1 S b w hw0 n c0 c1 + (30000 + (35 * (canonAuCpaM5R2 S b w hw0).chDone.cost + 1000000000))

private def auCpaHp2 (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) (n c0 c1 : ℕ) : ℕ :=
  auCpaHp1 S b w hw0 n c0 c1 +
    ((70 * (authNIO n + 1) + 30000) + (35 * (canonAuCpaM5R2 S b w hw0).resume.cost + authM5CpaXR n))

private def auCpaDeltaFin (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) (n : ℕ) : ℕ :=
  (70 * (authNIO n + 1) + 30000) + (35 * (canonAuCpaM5R2 S b w hw0).finish.cost + authM5CpaXF b n)

private theorem nat_hp2_split {hB tI tC tR p0 p1 tF hM : ℕ}
    (h : hB + tI + tC + tR + p0 + p1 + tF ≤ hM) :
    hB + tI + p0 + p1 + tC + tF ≤ hM ∧ hB + tI + p0 + p1 + tR + tF ≤ hM := by omega

private theorem auCpaHp_le_hm {S : Setup} {b : QueryBudget} {w n c0 c1 : ℕ}
    (hs : UnboundedAuthSide S b w n)
    (hc0 : c0 ≤ authKindCounts b 0) (hc1 : c1 ≤ authKindCounts b 1) :
    let hw0 := hw0OfSide hs
    auCpaHpCD S b w hw0 n c0 c1 + auCpaDeltaFin S b w hw0 n ≤ auCpaHm S b n ∧
    auCpaHp2 S b w hw0 n c0 c1 + auCpaDeltaFin S b w hw0 n ≤ auCpaHm S b n := by
  intro hw0
  have h := canonAuCpaM5_hp_le_hm S b (n := n) hw0
    (q_total_le_two_pow_192_of_ramWidthOK hs.1 hs.2.2.2.2) hc0 hc1
  dsimp only [auCpaHpCD, auCpaHp2, auCpaHp1, auCpaDeltaFin, auCpaDelta, auCpaHm, authM5CpaXR,
    pqCanon2Hp, PqCanonTouchedAt.pqCanon2HpRes] at h ⊢
  exact nat_hp2_split h

private theorem cpa_valFitsW_y {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) {y : Option Bytes}
    (hy : ((cpaWire (authGame S)).cIn₂.encode y).length ≤ authNIO n) :
    ValFitsW w sEnc (.opt (PB authMaxWireLen) : Ty pqAtomicSig) y := by
  have hsp := canonSpace_lt_two_pow_w_of_ramWidthOK hs.2.2.2.2
  have hF : Fits w (authNIO n) := by unfold canonSpace at hsp; unfold Fits; omega
  exact valFitsW_of_layNoNat (optPbLay authMaxWireLen) rfl y
    (Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by rw [optPb_layEnc]; exact hy) hF)

private theorem lay_ndesSlopeTD_le {t : Ty pqAtomicSig} (L : Lay t) {w nIO len : ℕ}
    (hs : laySlope L + 2 ≤ 70) (hc : layConst L ≤ 29000) (hw192 : w ≤ 192) (hlen : len ≤ nIO + 1) :
    ndesSlopeTD L w len ≤ 70 * (nIO + 1) + 30000 := by
  have hm := Nat.mul_le_mul hs hlen; simp only [ndesSlopeTD]; omega

private theorem boolLay_ndesSlopeTD_le {w : ℕ} (hw192 : w ≤ 192) (bv : Bool) :
    ndesSlopeTD boolLay w (BitCodec.encode bv).length ≤ 30000 := by
  have hlen : (BitCodec.encode bv).length = 1 := by cases bv <;> rfl
  rw [hlen]; simp only [boolLay, ndesSlopeTD, laySlope, layConst]; omega

private theorem cpaChSer_time_le (w : ℕ) (a b c : ℕ+) (x : Bytes × Bytes × Bytes) :
    (pbTripleSer w a b c [true]).time x ≤ 48 * (BitCodec.encode x).length + 270 := by
  rw [← pbTripleSer_bits w a b c [true] x]
  simpa [pbTripleSer, Computational.Proofs.WordRAM.DslBitCodecProofs.tyNodes] using
    Computational.Proofs.WordRAM.Native.PqPhaseLaySer.flatSer_time_bits_le (S := pqAtomicSig)
      (w := w) Computational.Proofs.WordRAM.Native.PqPhaseLaySer.regLen_ge13
      (.prod (PB a) (.prod (PB b) (PB c))) ⟨trivial, trivial, trivial⟩ [true] x

private theorem lawful_cpaCh : LawfulBitCodec (Bytes × Bytes × Bytes) :=
  lawfulBitCodec_prod lawful_bytes (lawfulBitCodec_prod lawful_bytes lawful_bytes)

private noncomputable def cpaImpossibleCh : Bytes × Bytes × Bytes :=
  (List.replicate 12000001 0, [], [])

private noncomputable def cpaStrictDecCh (S : Setup) (bs : List Bool) : Bytes × Bytes × Bytes :=
  match (cpaWire (authGame S)).cCh.decode bs with
  | some (c, _) => c
  | none => cpaImpossibleCh

private theorem cpaStrictDecCh_encode (S : Setup) (c : Bytes × Bytes × Bytes) :
    cpaStrictDecCh S (BitCodec.encode c) = c := by
  unfold cpaStrictDecCh
  have hd : (cpaWire (authGame S)).cCh.decode (BitCodec.encode c) = some (c, []) := by
    change BitCodec.decode (BitCodec.encode c) = some (c, [])
    simpa only [List.append_nil] using lawful_cpaCh c []
  rw [hd]

private theorem cpaCh_decode_some_of_strictDec (S : Setup) {bs : List Bool}
    {c : Bytes × Bytes × Bytes} (hEq : cpaStrictDecCh S bs = c)
    (hlen : (BitCodec.encode c).length ≤ 12000000) :
    ∃ tail, (cpaWire (authGame S)).cCh.decode bs = some (c, tail) := by
  unfold cpaStrictDecCh at hEq
  rcases hd : (cpaWire (authGame S)).cCh.decode bs with _ | ⟨c', tail⟩
  · simp only [hd] at hEq; subst hEq; rw [encode_prod_length] at hlen
    have h1 : (BitCodec.encode cpaImpossibleCh.1).length = 9 * 12000001 + 1 := by
      simpa only [cpaImpossibleCh, List.length_replicate] using
        bytes_encode_length (List.replicate 12000001 (0 : UInt8))
    rw [h1] at hlen; omega
  · simp only [hd] at hEq; subst hEq; exact ⟨tail, rfl⟩

private theorem cpaM5TS_all_le_max (n : ℕ) :
    let nIO := authNIO n
    10000 ≤ pqCanonTSMax nIO ∧ 150000 ≤ pqCanonTSMax nIO ∧
    (30 * (nIO + 1) + 40000000) ≤ pqCanonTSMax nIO ∧
    (26 * (n + 1) + 3400000000) ≤ pqCanonTSMax nIO ∧
    (26 * (nIO + 1) + 3400000000) ≤ pqCanonTSMax nIO := by
  have hn := authNIO_ge_n n; unfold pqCanonTSMax
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

private theorem cpa_costAtS_off_le (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w)
    (st : m5CpaShadowStHTy.denote) (t : AuthQuery S) (h1 : authQueryKind t = 1) :
    35 * costAtS (canonAuCpaM5R2 S b w hw0).handlePre (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤
      35 * (authM5CpaSplitNums S b).cOff ∧
    35 * costAtS (canonAuCpaM5R2 S b w hw0).handlePost (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤
      35 * (authM5CpaSplitNums S b).cOff := by
  let F := FK S b
  let ρ : Env [m5CpaShadowStHTy, (authCodec S).Q] := .cons st (.cons ((authCodec S).qenc t) .nil)
  have hOffEq : (aeadCpaM5_1KeyKindProgH_splitCert S b).cOff = (authM5CpaSplitNums S b).cOff :=
    congrArg ArmSplitNums.cOff (authM5CpaSplitNums_eq S b)
  refine ⟨Nat.mul_le_mul_left 35 (le_trans (le_of_eq ((costAtS_reSampC (I := pqAuthPrimIface) (pqBaseSampFn w hw0) _ ρ).trans ?_))
            (hOffEq ▸ (aeadCpaM5_1KeyKindProgH_splitCert S b).pre_off_le st t h1)),
          Nat.mul_le_mul_left 35 (le_trans (le_of_eq ((costAtS_reSampC (I := pqAuthPrimIface) (pqBaseSampFn w hw0) _ ρ).trans ?_))
            (hOffEq ▸ (aeadCpaM5_1KeyKindProgH_splitCert S b).post_off_le st t h1))⟩
  · dsimp only [aeadCpaM5_1KeyKindProgH, cpaM5KindHandlePreHC]
    exact prim_dispatch_canonPrim_costAtS_off st t h1 _ _ _ _ _ _ _ _ _ _ _ _
      (by simp only [cpaM5WrapInlH, compQPred, Bool.and_true]; exact (cpa_ro_noQ F.K_cap).1)
      (by simp only [cpaM5WrapInlH, compQPred, Bool.and_true]; exact (cpa_ro_noQ F.K_cap).2)
  · dsimp only [aeadCpaM5_1KeyKindProgH, cpaM5KindHandlePostHC]
    exact prim_dispatch_canonPrim_costAtS_off st t h1 _ _ _ _ _ _ _ _ _ _ _ _
      (cpa_ro_noQ F.K_cap).1 (cpa_ro_noQ F.K_cap).2

private theorem cpa_stepFuel_arith (S : Setup) (b : QueryBudget) (w n hCost cAdd : ℕ)
    (t : AuthQuery S) (hcAdd : cAdd ≤ 15) :
    let sp := authM5CpaSplitNums S b
    let m0 := authKindCounts b 0
    let tD := 70 * (n + 1) + 30000
    let tS := if (authGame S).kind t = 0 then 26 * (n + 1) + 3400000000 else 150000
    let tB := if (authGame S).kind t = 0 then
        min (35 * hCost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
          (10725 * sp.cOn + 4000000000 * (m0 + 1) + 150 * (n + 1))
      else
        min (35 * hCost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
          (10035 * sp.cOff + 30 * (n + 1) + 400000000)
    (tD + 5) + tB + (cAdd + (2 + 2 * tS)) + 1 ≤
      stepFuel w ((tD + 5) + (35 * hCost + (4000000000 * (b.q_total + 1) + 150 * (n + 1))) +
        (cAdd + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1) (authM5CpaKs S b n) (authGame S) t := by
  intro sp m0 tD tS tB
  dsimp only [tD, tB, tS, stepFuel, authM5CpaKs, pqCanonKindList]
  by_cases h0 : (authGame S).kind t = 0
  · simp only [h0, ↓reduceIte, List.getD_cons_zero]
    have hb1 := Nat.min_le_left (35 * hCost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
      (10725 * sp.cOn + 4000000000 * (m0 + 1) + 150 * (n + 1))
    have hb2 := Nat.min_le_right (35 * hCost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
      (10725 * sp.cOn + 4000000000 * (m0 + 1) + 150 * (n + 1))
    dsimp only [m0, sp] at hb1 hb2 ⊢; clear * - hb1 hb2 hcAdd; omega
  · simp only [h0, ↓reduceIte]
    have hk1 : (authGame S).kind t = 1 := by have := authGame_kind_lt_two S t; omega
    rw [hk1]; simp only [List.getD_cons_succ, List.getD_cons_zero]
    have hb1 := Nat.min_le_left (35 * hCost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
      (10035 * sp.cOff + 30 * (n + 1) + 400000000)
    have hb2 := Nat.min_le_right (35 * hCost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
      (10035 * sp.cOff + 30 * (n + 1) + 400000000)
    dsimp only [sp] at hb1 hb2 ⊢; clear * - hb1 hb2 hcAdd; omega

private theorem cpaIn2Honest_encode_le_authNIO {S : Setup} {n : ℕ} {ch : Bytes × Bytes × Bytes}
    (hch : cpaChOK n ch) {c? : Option Bytes} (hc : CpaIn₂Honest ch c?) :
    ((cpaWire (authGame S)).cIn₂.encode c?).length ≤ authNIO n := by
  have h18 : n + 2 ^ 18 ≤ authNIO n := le_max_left _ _
  cases c? with
  | none => change (1 : ℕ) ≤ authNIO n; omega
  | some ct =>
      have := hc ct rfl; obtain ⟨hc1, hc2⟩ := hch
      change (BitCodec.encode ct).length + 1 ≤ authNIO n
      rw [encode_bytes_len ct]; omega

end HeapAndHelpers

/-! ## §4. `Auth2StagePack`, `Auth2StageHonestPack`, & Exported Closed Certificates -/

section ExportedClosed

private theorem cpa_qBounds (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) :
    let Rd := canonAuCpaM5R2 S b w hw0
    Rd.init.queries (fun _ => 1) (fun _ => 0) ≤ min (stepCostBudgetRAM S b) (stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) ∧
    Rd.chDone.queries (fun _ => 1) (fun _ => 0) ≤ min (stepCostBudgetRAM S b) (stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) ∧
    Rd.resume.queries (fun _ => 1) (fun _ => 0) ≤ min (stepCostBudgetRAM S b) (stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) ∧
    Rd.finish.queries (fun _ => 1) (fun _ => 0) ≤ min (stepCostBudgetRAM S b) (stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) ∧
    Rd.handlePre.queries (fun _ => 1) (fun _ => 0) ≤ pqCanonQKind S b (b.q_ro + b.q_roRoot) 0 ∧
    Rd.handlePost.queries (fun _ => 1) (fun _ => 0) ≤ pqCanonQKind S b (b.q_ro + b.q_roRoot) 0 ∧
    (∀ s t, (authGame S).kind t = 1 → ∀ A
      (Q : ∀ g : _root_.SignalPqxdh.Costed.AuthPTag, g.dom.denote → Prop) Q_cap,
      Computational.Proofs.WordRAM.Compile.CompileSim.GuardedQueriesWithin (kiPrJ w hw0) A Q (fun _ => 1) Q_cap
        (wireEval Rd.handlePre (.cons s (.cons ((authCodec S).qenc t) .nil)))) ∧
    (∀ s t, (authGame S).kind t = 1 → ∀ A
      (Q : ∀ g : _root_.SignalPqxdh.Costed.AuthPTag, g.dom.denote → Prop) Q_cap,
      Computational.Proofs.WordRAM.Compile.CompileSim.GuardedQueriesWithin (kiPrJ w hw0) A Q (fun _ => 1) Q_cap
        (wireEval Rd.handlePost (.cons s (.cons ((authCodec S).qenc t) .nil)))) := by
  have hQFix : ∀ {Γ τ} (c : Comp pqAtomicOps pqAuthPrimIface Γ τ),
      c.cost ≤ (aeadCpaM5_1KeyKindProgH S b).totalCost b.q_total →
      c.cost ≤ (aeadCpaM5_1KeyKindProgH_splitCert S b).cFix →
      (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths c)).queries (fun _ => 1) (fun _ => 0) ≤
        min (stepCostBudgetRAM S b) (stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) :=
    fun c hU hF => by
      rw [canonPrimReSamp_queries_unit]
      have hle := queries_unit_le_cost one_le_authPTag_qCost c
      have ht := aeadCpaM5_1KeyKindProgH_totalCost_le_stepCostBudget S b
      change _ ≤ stepCostBudgetRAM S b at ht
      have hsp := (aeadCpaM5_1KeyKindProgH_splitCert S b).split_le
      have hfix := (aeadCpaM5_1KeyKindProgH_splitCert S b).fix_le
      exact le_min (by clear * - hle hU ht; omega) (by clear * - hle hF hsp hfix; omega)
  have hQOn0 : ∀ {Γ τ} (c : Comp pqAtomicOps pqAuthPrimIface Γ τ),
      c.queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
        23 * min (FK S b).K_on S.N_dh + 33 →
      (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths c)).queries (fun _ => 1) (fun _ => 0) ≤
        pqCanonQKind S b (b.q_ro + b.q_roRoot) 0 := fun c hq => by
    rw [canonPrimReSamp_queries_unit]
    change c.queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ _
    have hKon : (FK S b).K_on = min b.q_on b.q_total := AuthKindFuels.K_on_eq_M_on S b
    dsimp only [pqCanonQKind, Matrix.cons_val_zero]; rw [hKon] at hq
    have hmin := Nat.min_le_left (min b.q_on b.q_total) S.N_dh; clear * - hq hmin; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (aeadCpaM5_1KeyKindProgH S b).init)).queries (fun _ => 1) (fun _ => 0) ≤ _
    rw [canonPrimReSamp_queries_unit]; exact (cpaM5KindInitHC_queries_eq S b).trans_le (Nat.zero_le _)
  · change (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (aeadCpaM5_1KeyKindProgH S b).chDone)).queries (fun _ => 1) (fun _ => 0) ≤ _
    rw [canonPrimReSamp_queries_unit]; exact cpaM5KindChDoneHC_queries_eq.trans_le (Nat.zero_le _)
  · exact hQFix (aeadCpaM5_1KeyKindProgH S b).resume
      (by unfold _root_.ReductionDsl.TwoStageCostedReduction.totalCost; omega)
      (by have hf := (aeadCpaM5_1KeyKindProgH_splitCert S b).fix_le; omega)
  · exact hQFix (aeadCpaM5_1KeyKindProgH S b).finish
      (by unfold _root_.ReductionDsl.TwoStageCostedReduction.totalCost; omega)
      (by have hf := (aeadCpaM5_1KeyKindProgH_splitCert S b).fix_le; omega)
  · exact hQOn0 (aeadCpaM5_1KeyKindProgH S b).handlePre (cpaM5KindHandlePreHC_queries_le S _)
  · exact hQOn0 (aeadCpaM5_1KeyKindProgH S b).handlePost (cpaM5KindHandlePostHC_queries_le S _)
  · exact fun s t hk A Q Q_cap =>
      prim_kind1_guarded hw0 (aeadCpaM5_1KeyKindProgH S b).handlePre
        _ _ _ _ _ _ _ _ _ _ _ _ rfl
        (by simp only [cpaM5WrapInlH, compQPred, Bool.and_true]; exact (cpa_ro_noQ (Γ := [(authCodec S).Q]) _).1)
        (by simp only [cpaM5WrapInlH, compQPred, Bool.and_true]; exact (cpa_ro_noQ (Γ := [(authCodec S).Q]) _).2)
        A Q Q_cap s t hk
  · exact fun s t hk A Q Q_cap =>
      prim_kind1_guarded hw0 (aeadCpaM5_1KeyKindProgH S b).handlePost
        _ _ _ _ _ _ _ _ _ _ _ _ rfl (cpa_ro_noQ _).1 (cpa_ro_noQ _).2 A Q Q_cap s t hk

attribute [local irreducible] cpaM5KindInitHC cpaM5KindChDoneHC cpaM5KindResumeHC
  cpaM5KindFinishHC cpaM5KindHandlePreHC cpaM5KindHandlePostHC pqBaseSampFn pqAuthEMF
  pqECNatAuthPrimG authM5CpaSplitNums wireEval gsupp exactX compFitsW compQFit

set_option linter.style.haveILetI false in
private noncomputable def auCpaM5Pack {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    Auth2StagePack S b hs (canonAuthPrimR2 tightWidths (aeadCpaM5_1KeyKindProgH S b))
      (cpaWire (authGame S)) (canonAuCpaM5NatRC2 S b hs.1.1 n)
      (authM5CpaKs S b n) (authM5CpaKs S b n) (cpaChOK n) := by
  have hw0 := hw0OfSide hs; have hw64 := hs.1.1; have hw192 := hs.1.2
  letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec
  let Rd := canonAuCpaM5R2 S b w hw0; let rc := canonAuCpaM5NatRC2 S b hw64 n
  let EC := pqECNatAuthPrimG w hw0 authAnsCap; let Ans := pqPrimReSampAns w hw0
  let Sp := canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)
  let TR := arm2T 35 w (pqAuthEMF w) EC Rd rc (authM5CpaKs S b n) (authM5CpaKs S b n)
  let hb := pqCanonHB w (authNIO n); let hm := auCpaHm S b n
  let hGen := canonAuCpaM5G_redGenOK2HT S b hw64 hw192
  have hPh := cpaM5H_phases_le S b hw64 hw0
  have hFinAll : GsuppFiniteAll (kiPrJ w hw0) Ans := auPrim_gsuppFinite hw0
  have hLay : ∀ {room}, room ≤ 2000000 → LayoutOK (pqCanonFB w (authNIO n)) hb 3 room :=
    fun h => pqCanonLayoutOK h
  have hLayInit := hLay hPh.1.2; have hLayPre := hLay hPh.2.1.2
  have hLayCD := hLay hPh.2.2.1.2; have hLayRes := hLay hPh.2.2.2.1.2
  have hLayPost := hLay hPh.2.2.2.2.1.2; have hLayFin := hLay hPh.2.2.2.2.2.2
  clear hPh hLay
  let hp1Of (rem : Fin 2 → ℕ) : ℕ :=
    auCpaHp1 S b w hw0 n (authKindCounts b 0 - rem 0) (authKindCounts b 1 - rem 1)
  let hp2Of (rem : Fin 2 → ℕ) : ℕ :=
    auCpaHp2 S b w hw0 n (authKindCounts b 0 - rem 0) (authKindCounts b 1 - rem 1)
  let updRem (rem : Fin 2 → ℕ) (kk : Fin 2) : Fin 2 → ℕ := Function.update rem kk (rem kk - 1)
  let cpaTD : ℕ := 70 * (n + 1) + 30000
  let cpaTS (t : AuthQuery S) : ℕ := if (authGame S).kind t = 0 then 26 * (n + 1) + 3400000000 else 150000
  let cpaTB (hCost : ℕ) (t : AuthQuery S) : ℕ :=
    if (authGame S).kind t = 0 then
      min (35 * hCost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
        (10725 * (authM5CpaSplitNums S b).cOn + 4000000000 * (authKindCounts b 0 + 1) + 150 * (n + 1))
    else
      min (35 * hCost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
        (10035 * (authM5CpaSplitNums S b).cOff + 30 * (n + 1) + 400000000)
  let hInv₁ : ℕ → (Fin 2 → ℕ) → RAMSnapshot numRegs → m5CpaShadowStHTy.denote → Prop :=
    fun _ rem snap s => rem 0 ≤ authKindCounts b 0 ∧ rem 1 ≤ authKindCounts b 1 ∧
      NatInvAt w sEnc hb (hp1Of rem) hm m5CpaShadowStHTy snap s
  let hReach₁ : (Fin 2 → ℕ) → m5CpaShadowStHTy.denote → Prop := fun rem s =>
    rem 0 ≤ authKindCounts b 0 ∧ rem 1 ≤ authKindCounts b 1 ∧ SatW w 0 (authN0 b (kStep b rem)) (cpaStW n0N) s
  let hReach₂ : (Fin 2 → ℕ) → m5CpaShadowStHTy.denote → Prop := fun rem s =>
    rem 0 ≤ authKindCounts b 0 ∧ rem 1 ≤ authKindCounts b 1 ∧ SatW w 0 (authN0 b (kStep b rem + 1)) (cpaStW n0N) s
  let hInvD : Bool → RAMSnapshot numRegs → m5CpaShadowStHTy.denote → Prop := fun _ snap s =>
    NatInvAt w sEnc hb (auCpaHpCD S b w hw0 n (authKindCounts b 0) (authKindCounts b 1)) hm m5CpaShadowStHTy snap s
  let hInvP : (Fin 2 → ℕ) → AuthQuery S → RAMSnapshot numRegs → m5CpaPayloadAtomTy.denote →
      m5CpaShadowStHTy.denote → Prop := fun rem _ snap pv s =>
    rem 0 ≤ authKindCounts b 0 ∧ rem 1 ≤ authKindCounts b 1 ∧
      NatInvAt w sEnc hb (hp1Of rem) hm (.prod m5CpaPayloadAtomTy m5CpaShadowStHTy) snap (pv, s)
  let hReachP : (Fin 2 → ℕ) → m5CpaPayloadAtomTy.denote → m5CpaShadowStHTy.denote → Prop :=
    fun rem pv s => rem 0 ≤ authKindCounts b 0 ∧ rem 1 ≤ authKindCounts b 1 ∧
      SatW w (n / 9) (authN0 b (kStep b rem)) (cpaPayShpW n0N) pv ∧ SatW w 0 (authN0 b (kStep b rem)) (cpaStW n0N) s
  let hInv₂ : Option Bytes → ℕ → (Fin 2 → ℕ) → RAMSnapshot numRegs → m5CpaShadowStHTy.denote → Prop :=
    fun _ _ rem snap s => rem 0 ≤ authKindCounts b 0 ∧ rem 1 ≤ authKindCounts b 1 ∧
      NatInvAt w sEnc hb (hp2Of rem) hm m5CpaShadowStHTy snap s
  have hCD_at : ∀ (B : ℕ) (_ : Sp ≤ B) (dec : List Bool → Bytes × Bytes × Bytes)
      (_ : ∀ c : Bytes × Bytes × Bytes, (BitCodec.encode c).length ≤ 12000000 → dec (BitCodec.encode c) = c)
      (k : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs) (s : m5CpaShadowStHTy.denote) (c₀ : Bool),
      hInv₁ k rem snap s → hReach₁ rem s → (∀ a ∈ snap.touched, a < B) →
      PhaseOKG (I := kiPrJ w hw0) w RAMMacros.none sEnc Ans TR.chDoneP TR.tCD snap
        ((cpaWire (authGame S)).cAOut.encode c₀) Rd.chDone (.cons s (.cons c₀ .nil)) id
        (fun p chV => dec p.1 = chV ∧ hInvD c₀ p.2 s) ∧
      (∀ {outB c}, some (outB, c) ∈ supportWhere (wireAnsPred Ans)
        (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none TR.chDoneP TR.tCD snap
          ((cpaWire (authGame S)).cAOut.encode c₀)) → ∀ a ∈ c.touched, a < B) :=
    fun B hSpB dec hOut _ rem snap s c₀ ⟨_, _, hN⟩ ⟨_, _, hS⟩ hTch => by
      have hall := cpa_cd_all hs ((kStep_le_two_q b rem).trans (Nat.le_succ _)) s c₀ hS
      have hts := (cpaM5TS_all_le_max n).2.2.1
      have hΔ : auCpaHp1 S b w hw0 n (authKindCounts b 0 - rem 0) (authKindCounts b 1 - rem 1) +
          (30000 + (35 * Rd.chDone.cost + 1000000000)) ≤
          auCpaHpCD S b w hw0 n (authKindCounts b 0) (authKindCounts b 1) := by
        dsimp only [auCpaHpCD, auCpaHp1, Rd]
        have h0 := Nat.mul_le_mul_right (auCpaDelta S b n 0) (Nat.sub_le (authKindCounts b 0) (rem 0))
        have h1 := Nat.mul_le_mul_right (auCpaDelta S b n 1) (Nat.sub_le (authKindCounts b 1) (rem 1))
        clear * - h0 h1; omega
      exact natCD_phaseOKG_and_touched_at (B := B) hw0 RAMMacros.none sEnc Ans (pqAuthEMF w) EC
        (pqCanonFB w (authNIO n)) hb 3 (compReq (pqAuthEMF w) EC Rd.chDone)
        (auCpaHp1 S b w hw0 n (authKindCounts b 0 - rem 0) (authKindCounts b 1 - rem 1))
        (auCpaHpCD S b w hw0 n (authKindCounts b 0) (authKindCounts b 1)) hm
        1000000000 (35 * Rd.chDone.cost + 1000000000) 30000 (30 * (authNIO n + 1) + 40000000) TR.tCD
        ((pqCanonHm_add_ts_le S b hts).trans hSpB) boolLay (layW_bool w) rfl
        (pbTripleSer w authMaxAdLen authMaxMsgLen authMaxMsgLen [])
        (pbTripleSer_t w authMaxAdLen authMaxMsgLen authMaxMsgLen []) Rd.chDone
        (hGen.chDone (compXB_exactX Ans (pqAuthEMF w) EC hFinAll Rd.chDone)) le_rfl dec
        (fun ch => (BitCodec.encode ch).length ≤ 1000) (fun v => imp_comp (fun h => h.2) (hall.2.1 v))
        (pqCanonHm_natWidthAt_of_ramWidthOK hw0 hts hs.2.2.2.2) hLayCD hΔ
        (Nat.le_of_add_right_le (auCpaHp_le_hm hs le_rfl le_rfl).1)
        (fun ch hch => by
          have ht := pbTripleSer_time_le w authMaxAdLen authMaxMsgLen authMaxMsgLen ch
          clear * - ht hch; omega)
        (fun ch hch => by rw [pbTripleSer_bits]; exact hOut ch (hch.trans (by decide)))
        snap hTch hN ((cpaWire (authGame S)).cAOut.encode c₀)
        (au2Stage_inOK hs (by change (BitCodec.encode c₀).length ≤ _; cases c₀ <;> simp [BitCodec.encode]))
        (bool_layEnc c₀).symm (bool_layOK c₀) trivial (boolLay_ndesSlopeTD_le hw192 c₀)
        (Nat.add_le_add_left hall.2.2.2.2 _) le_rfl hall.1
  have hFin_at : ∀ (B : ℕ) (_ : Sp ≤ B) (hp_cur : ℕ) (rem : Fin 2 → ℕ)
      (snap : RAMSnapshot numRegs) (s : m5CpaShadowStHTy.denote) (c₀ : Bool) (y : Option Bytes),
      NatInvAt w sEnc hb hp_cur hm m5CpaShadowStHTy snap s →
      hReach₂ rem s → ((cpaWire (authGame S)).cIn₂.encode y).length ≤ authNIO n →
      hp_cur + auCpaDeltaFin S b w hw0 n ≤ hm → (∀ a ∈ snap.touched, a < B) →
      let bs := (cpaWire (authGame S)).cAOut.encode c₀ ++ (cpaWire (authGame S)).cIn₂.encode y
      PhaseOKG (I := kiPrJ w hw0) w RAMMacros.none sEnc Ans TR.finishP TR.tFin snap bs
        Rd.finish (.cons s (.cons c₀ (.cons y .nil))) id (fun p o => p.1 = (boolSer w []).bits o) ∧
      (∀ {outB c}, some (outB, c) ∈ supportWhere (wireAnsPred Ans)
        (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none TR.finishP TR.tFin snap bs) →
        ∀ a ∈ c.touched, a < B) :=
    fun B hSpB hp_cur rem snap s c₀ y hN ⟨_, _, hS⟩ hy hΔ hTch => by
      have hall := cpa_fin_all hs (Nat.add_le_add_right (kStep_le_two_q b rem) 1) s c₀ y hS hy
      have hts := (cpaM5TS_all_le_max n).2.2.1
      have hbsLen : ((cpaWire (authGame S)).cAOut.encode c₀ ++ (cpaWire (authGame S)).cIn₂.encode y).length ≤
          authNIO n + 1 := by
        rw [List.length_append]
        have hc1 : ((cpaWire (authGame S)).cAOut.encode c₀).length = 1 := by cases c₀ <;> rfl
        omega
      let LBY := fin2PairLay (optPbLay authMaxWireLen)
      let hLBY := layW_fin2Pair (layW_optPb (w := w) (by omega) authMaxWireLen)
      let pc := natFin2PC hw0 (pqCanonFB w (authNIO n)) (compReq (pqAuthEMF w) EC Rd.finish)
        (authM5CpaXF b n) (compLen (pqAuthEMF w) EC Rd.finish)
        (70 * (authNIO n + 1) + 30000) (30 * (authNIO n + 1) + 40000000) LBY hLBY (boolSer w []) 3
      have hg := hGen.finish (compXB_exactX Ans (pqAuthEMF w) EC hFinAll Rd.finish)
      have hbyEnc : (cpaWire (authGame S)).cAOut.encode c₀ ++ (cpaWire (authGame S)).cIn₂.encode y =
          Computational.Proofs.WordRAM.Native.Layout.layEnc sEnc LBY (c₀, y) := by
        rw [fin2Pair_layEnc, optPb_layEnc]; rfl
      have hbyOK := fin2Pair_layOK (optPbLay authMaxWireLen) (b := c₀) (optPb_layOK authMaxWireLen y)
      have hbyFit : ValFitsW w sEnc (.prod .bool (.opt (PB authMaxWireLen))) (c₀, y) :=
        ⟨trivial, cpa_valFitsW_y hs hy⟩
      have hTd := lay_ndesSlopeTD_le LBY (by decide) (by decide) hw192 hbsLen
      have hdsBits := desSerOKG_of_V (I := kiPrJ w hw0) (O := pqAtomicOps) (A := Ans) (cm := Rd.finish)
        (natDesSerOK_fin2VR_at (I := kiPrJ w hw0) hw0 RAMMacros.none sEnc
          (pqCanonFB w (authNIO n)) hb 3 (compReq (pqAuthEMF w) EC Rd.finish)
          hp_cur hm (authM5CpaXF b n) (compLen (pqAuthEMF w) EC Rd.finish)
          (35 * Rd.finish.cost + authM5CpaXF b n) (70 * (authNIO n + 1) + 30000)
          (30 * (authNIO n + 1) + 40000000) LBY hLBY rfl (boolSer w [])
          (compileComp w (pqAuthEMF w) EC Rd.finish pc.offs pc.dst pc.pre.length) (hg.toGenOKCF.1 _ _ _)
          (fun bs' o => bs' = (boolSer w []).bits o) (fun _ => True)
          (fun v => v ∈ gsupp (kiPrJ w hw0) Ans (wireEval Rd.finish (.cons s (.cons c₀ (.cons y .nil)))))
          (fun _ _ => trivial) (pqCanonHm_natWidthAt_of_ramWidthOK hw0 hts hs.2.2.2.2) hLayFin
          (by decide) hΔ (fun o _ => boolSer_tS_le w (authNIO n) o) (fun _ _ => rfl)
          snap s hN _ (au2Stage_inOK hs hbsLen) hbyEnc hbyOK hbyFit hTd)
      have hPhaseBits := phaseOKG_of_genOKCF hg.toGenOKCF pc le_rfl snap _
        (.cons s (.cons c₀ (.cons y .nil))) (Nat.add_le_add_left hall.2.2.2 _) le_rfl
        id (fun p o => p.1 = (boolSer w []).bits o) hdsBits hall.1
      have hFinBoth := natFin2_phaseOKG_and_touched_at (B := B) hw0 RAMMacros.none sEnc Ans
        (pqAuthEMF w) EC (pqCanonFB w (authNIO n)) hb 3
        (compReq (pqAuthEMF w) EC Rd.finish) hp_cur hm (authM5CpaXF b n)
        (35 * Rd.finish.cost + authM5CpaXF b n) (70 * (authNIO n + 1) + 30000)
        (30 * (authNIO n + 1) + 40000000) TR.tFin
        ((pqCanonHm_add_ts_le S b hts).trans hSpB) LBY hLBY rfl (boolSer w []) (boolSer_t w [])
        Rd.finish hg le_rfl (cpaWire (authGame S)).cOut.decodeOut (fun _ => True) (fun _ _ => trivial)
        (pqCanonHm_natWidthAt_of_ramWidthOK hw0 hts hs.2.2.2.2) hLayFin (by decide) hΔ
        (fun o _ => boolSer_tS_le w (authNIO n) o) (fun o _ => by cases o <;> rfl)
        snap hTch hN _ (au2Stage_inOK hs hbsLen) hbyEnc hbyOK hbyFit hTd
        (Nat.add_le_add_left hall.2.2.2 _) le_rfl hall.1
      exact ⟨phaseOKG_congr_prog rfl hPhaseBits, fun ho => hFinBoth.2 ho⟩
  have hFinPair : ∀ (hp_cur : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs)
      (s : m5CpaShadowStHTy.denote) (c₀ : Bool) (y : Option Bytes),
      NatInvAt w sEnc hb hp_cur hm m5CpaShadowStHTy snap s →
      hReach₂ rem s → ((cpaWire (authGame S)).cIn₂.encode y).length ≤ authNIO n →
      hp_cur + auCpaDeltaFin S b w hw0 n ≤ hm →
      let bs := (cpaWire (authGame S)).cAOut.encode c₀ ++ (cpaWire (authGame S)).cIn₂.encode y
      PhaseOKG (I := kiPrJ w hw0) w RAMMacros.none sEnc Ans TR.finishP TR.tFin snap bs
        Rd.finish (.cons s (.cons c₀ (.cons y .nil))) id
        (fun p o => (cpaWire (authGame S)).cOut.decodeOut p.1 = o) ∧
      (∀ (_ : ∀ a ∈ snap.touched, a < Sp) {outB c}, some (outB, c) ∈ supportWhere (wireAnsPred Ans)
        (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none TR.finishP TR.tFin snap bs) →
        (∀ a ∈ c.touched, a < Sp) ∧ ∃ o tail, (cpaWire (authGame S)).cOut.decode outB = some (o, tail)) :=
    fun hp_cur rem snap s c₀ y hN hR hy hΔ =>
      ⟨phaseOKG_rel_mono (fun _ o heq => by rw [heq]; cases o <;> rfl)
        (hFin_at (max Sp (snap.touched.sup id + 1)) (Nat.le_max_left _ _) hp_cur rem snap s c₀ y
          hN hR hy hΔ (snap_touched_lt_max Sp snap)).1,
       fun hT {outB _} =>
        let hS := hFin_at Sp le_rfl hp_cur rem snap s c₀ y hN hR hy hΔ hT
        and_imp_intro hS.2 (phaseOKG_out_elim_imp hS.1 fun v _ hrel =>
          ⟨v, [], by dsimp only [id] at hrel; rw [hrel]; cases v <;> rfl⟩)⟩
  have hStepSched : ∀ (rem : Fin 2 → ℕ) (kk : Fin 2) (_ : 0 < rem kk)
      (_ : rem 0 ≤ authKindCounts b 0) (_ : rem 1 ≤ authKindCounts b 1)
      (t : AuthQuery S) (_ : (authGame S).kind t = kk.val) (hCost cAdd : ℕ) (_ : cAdd ≤ 15)
      (cAt xVal : ℕ) (_ : cAt ≤ hCost)
      (_ : (authGame S).kind t = 0 → 35 * cAt ≤ 1575 * (authM5CpaSplitNums S b).cOn)
      (_ : authQueryKind t = 1 → 35 * cAt ≤ 35 * (authM5CpaSplitNums S b).cOff)
      (_ : xVal ≤ if (authGame S).kind t = 0 then cpaOnWorkBound S b n else cpaOffWorkBound S b n),
      cpaTS t ≤ pqCanonTSMax (authNIO n) ∧
      35 * cAt + xVal ≤ cpaTB hCost t ∧
      ((cpaTD + 5) + cpaTB hCost t + (cAdd + (2 + 2 * cpaTS t)) + 1 ≤
        stepFuel w ((cpaTD + 5) + (35 * hCost + (4000000000 * (b.q_total + 1) + 150 * (n + 1))) +
          (cAdd + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1) (authM5CpaKs S b n) (authGame S) t) ∧
      (hp1Of rem + (cpaTD + cpaTB hCost t + 2) ≤ hp1Of (updRem rem kk)) ∧
      (hp2Of rem + (cpaTD + cpaTB hCost t) ≤ hp2Of (updRem rem kk)) :=
    fun rem kk hrem hr0 hr1 t hk hCost cAdd hcAdd cAt xVal hUnif hOn hOff hX => by
      obtain ⟨_, _, _, hU0, hU1⟩ := kStep_upd b rem kk hrem hr0 hr1
      have hts0 := cpaM5TS_all_le_max n
      have hExB : 35 * cAt + xVal ≤ cpaTB hCost t := by
        have hu := Nat.mul_le_mul_left 35 hUnif
        by_cases h0 : (authGame S).kind t = 0
        · simp only [cpaTB, h0, ↓reduceIte] at hX ⊢; dsimp only [cpaOnWorkBound] at hX
          have hc := hOn h0; have h1 := le_trans hX (Nat.min_le_left _ _)
          have h2 := le_trans hX (Nat.min_le_right _ _); exact le_min (by omega) (by omega)
        · simp only [cpaTB, h0, ↓reduceIte] at hX ⊢; dsimp only [cpaOffWorkBound] at hX
          have hk1 : authQueryKind t = 1 :=
            Fin.ext (by rw [authGame_kind_eq] at h0; have := (authQueryKind t).isLt; omega)
          have hc := hOff hk1; have h1 := le_trans hX (Nat.min_le_left _ _)
          have h2 := le_trans hX (Nat.min_le_right _ _); exact le_min (by omega) (by omega)
      have hD1 : hp1Of rem + (cpaTD + cpaTB hCost t + 2) ≤ hp1Of (updRem rem kk) := by
        dsimp only [hp1Of, updRem, auCpaHp1, cpaTD, cpaTB]
        by_cases hkk : kk = 0
        · subst hkk; obtain ⟨_, _, e0, e1⟩ := hU0 rfl
          simp only [hk, Fin.val_zero, ↓reduceIte]; rw [e0, e1, Nat.add_mul, Nat.one_mul]
          have hmr := Nat.min_le_right (35 * hCost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
            (10725 * (authM5CpaSplitNums S b).cOn + 4000000000 * (authKindCounts b 0 + 1) + 150 * (n + 1))
          dsimp only [auCpaDelta, pqCanonDelta] at hmr ⊢; clear * - hmr; omega
        · obtain rfl := fin2_eq_one_of_ne_zero hkk; obtain ⟨e0, e1⟩ := hU1 rfl
          have hk1 : (authGame S).kind t ≠ 0 := by rw [hk]; decide
          simp only [hk1, ↓reduceIte]; rw [e0, e1, Nat.add_mul, Nat.one_mul]
          have hmr := Nat.min_le_right (35 * hCost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
            (10035 * (authM5CpaSplitNums S b).cOff + 30 * (n + 1) + 400000000)
          dsimp only [auCpaDelta, pqCanonDelta] at hmr ⊢; clear * - hmr; omega
      refine ⟨by dsimp only [cpaTS]; split_ifs <;> [exact hts0.2.2.2.1; exact hts0.2.1], hExB,
        cpa_stepFuel_arith S b w n hCost cAdd t hcAdd, hD1,
        by dsimp only [hp2Of, auCpaHp2, hp1Of] at *; clear * - hD1; omega⟩
  have hRespPser : ∀ (t : AuthQuery S) (k' : ℕ) (r : authRespAtomicTy.denote),
      SatW w (n / 9) (authN0 b k') (if (authGame S).kind t = 0 then respOnOutW else respOffOutW) r →
      NoDhSecretsAuth r ∧ (BitCodec.encode ((authCodec S).rdec t r)).length ≤
        (if (authGame S).kind t = 0 then 36000000 else 2720) := fun t _ r hr => by
    by_cases h0 : (authGame S).kind t = 0 <;> simp only [h0, ↓reduceIte] at hr ⊢
    · exact respOnOutW_noDh_and_len t hr
    · exact respOffOutW_noDh_and_len t hr
  have hqb := cpa_qBounds S b hw0
  refine
    { hGame := rfl
      hAIn := fun bs => ⟨(), bs, rfl⟩
      Inv₁ := hInv₁
      Reach₁ := hReach₁
      InvD := hInvD
      InvP := hInvP
      ReachP := hReachP
      Inv₂ := hInv₂
      Reach₂ := hReach₂
      reach1_to_reach2 := fun rem _ ⟨h0, h1, hS⟩ =>
        ⟨h0, h1, sat_rshp_mono_noM cpaStW_noM (authN0_mono_succ b (kStep b rem)) hS⟩
      qInit := hqb.1
      qCD := hqb.2.1
      qRes := hqb.2.2.1
      qFin := hqb.2.2.2.1
      qPre0 := hqb.2.2.2.2.1
      qPost0 := hqb.2.2.2.2.2.1
      qPre1 := fun s t hk => hqb.2.2.2.2.2.2.1 s t hk _ _ _
      qPost1 := fun s t hk => hqb.2.2.2.2.2.2.2 s t hk _ _ _
      totalQ := ((totalQueries_reSampR2 _ _ _ _ _).trans (canonAuthPrimR2_totalQueries tightWidths
        (fun t => by rcases t with t | t <;> cases t <;> rfl) _ _)).trans_le
        (aeadCpaM5_1KeyKindProgH_q_prim S b)
      dslInit := fun x₁ _ => by
        cases x₁; have hall := cpa_init_all hs; have h0 : kStep b (authKindCounts b) = 0 := by simp [kStep]
        exact ⟨hall.2.2.1, hall.2.2.2.1, fun v => imp_comp (fun h => ⟨le_rfl, le_rfl, h0.symm ▸ h⟩) (hall.2.1 v)⟩
      dslCD := fun rem s c₀ ⟨_, _, hS⟩ =>
        let hall := cpa_cd_all hs ((kStep_le_two_q b rem).trans (Nat.le_succ _)) s c₀ hS
        ⟨hall.2.2.1, hall.2.2.2.1⟩
      dslPre := fun rem s t kk _ hrem hq ⟨hr0, hr1, hS⟩ => by
        have hall := (cpa_step_dom_short hs ((kStep_le_two_q b rem).trans (Nat.le_succ _))
          (q_total_pos_of_rem hrem hr0 hr1) s t hq hS).2
        obtain ⟨hr0', hr1', hks', _, _⟩ := kStep_upd b rem kk hrem hr0 hr1
        refine ⟨hall.2.2.1, hall.2.2.2.1, fun v => imp_comp (fun hv' => ?_) (hall.2.1 v)⟩
        rcases v with ⟨_, s'⟩ | ⟨_, pv, s'⟩
        · exact ⟨hr0', hr1', hks'.symm ▸ hv'.2⟩
        · exact ⟨hr0', hr1', hks'.symm ▸ hv'.2.2.2.1, hks'.symm ▸ hv'.2.2.2.2⟩
      dslRes := fun rem pv s ⟨hr0, hr1, hPv, hS⟩ y hy =>
        let hall := cpa_res_all hs ((kStep_le_two_q b rem).trans (Nat.le_succ _)) pv s y hS hPv hy
        ⟨hall.2.2.1, hall.2.2.2.1, fun v => imp_comp (fun h => ⟨hr0, hr1, h.2⟩) (hall.2.1 v)⟩
      dslPost := fun rem s t kk _ hrem hq ⟨hr0, hr1, hS⟩ => by
        have hall := (cpa_step_dom_short hs (Nat.add_le_add_right (kStep_le_two_q b rem) 1)
          (q_total_pos_of_rem hrem hr0 hr1) s t hq hS).1
        obtain ⟨hr0', hr1', hks', _, _⟩ := kStep_upd b rem kk hrem hr0 hr1
        exact ⟨hall.2.2.1, hall.2.2.2.1,
          fun v => imp_comp (fun h => ⟨hr0', hr1', (congrArg (· + 1) hks').symm ▸ h.2⟩) (hall.2.1 v)⟩
      dslFin := fun rem s c₀ ⟨_, _, hS⟩ y hy =>
        let hall := cpa_fin_all hs (Nat.add_le_add_right (kStep_le_two_q b rem) 1) s c₀ y hS hy
        ⟨hall.2.1, hall.2.2.1⟩
      ramInit := fun x₁ hx₁ => by
        cases x₁; have hall := cpa_init_all hs; have hts := (cpaM5TS_all_le_max n).1
        have hHp0 : hp1Of (authKindCounts b) = auCpaHp1 S b w hw0 n 0 0 := by
          dsimp only [hp1Of]; rw [Nat.sub_self, Nat.sub_self]
        have hinit := natInit_phaseOKG_and_touched_at (B := Sp) hw0 RAMMacros.none sEnc Ans
          (pqAuthEMF w) EC (pqCanonFB w (authNIO n)) hb 3 (compReq (pqAuthEMF w) EC Rd.init)
          (auCpaHp1 S b w hw0 n 0 0) hm 1000000000 (35 * Rd.init.cost + 1000000000)
          (70 * (authNIO n + 1) + 30000) 10000 TR.tInit
          (pqCanonHm_add_ts_le S b hts) unitLay (layW_unit w) rfl (unitSer w []) (unitSer_t w []) Rd.init
          (hGen.init (compXB_exactX Ans (pqAuthEMF w) EC hFinAll Rd.init)) le_rfl
          (cpaWire (authGame S)).cAIn.decodeOut (pqCanonHm_natWidthAt_of_ramWidthOK hw0 hts hs.2.2.2.2)
          hLayInit (by dsimp only [auCpaHp1, Rd]; clear * -; omega)
          (Nat.le_of_add_right_le (Nat.le_of_add_right_le (auCpaHp_le_hm hs (Nat.zero_le _) (Nat.zero_le _)).1))
          ((cpaWire (authGame S)).cIn₁.encode ()) (au2Stage_inOK hs (hx₁.trans (Nat.le_succ _)))
          (unit_layEnc ()).symm (unit_layOK ()) trivial
          (lay_ndesSlopeTD_le unitLay (by decide) (by decide) hw192 (hx₁.trans (Nat.le_succ _)))
          (unitSer_tS_le w) (fun a => by cases a; rfl)
          (Nat.add_le_add_left hall.2.2.2.2.1 _) le_rfl hall.1
        exact ⟨phaseOKG_rel_mono (fun _ _ h => ⟨h.1, le_rfl, le_rfl, hHp0.symm ▸ h.2⟩) hinit.1, hinit.2⟩
      ramCD := fun k rem snap s c₀ hI hR =>
        ⟨(hCD_at (max Sp (snap.touched.sup id + 1)) (Nat.le_max_left _ _)
            (cpaWire (authGame S)).cCh.decodeOut
            (fun c _ => nativeWire_decodeOut_encode lawful_cpaCh ([], [], []) c)
            k rem snap s c₀ hI hR (snap_touched_lt_max Sp snap)).1,
         fun hT {outB _} =>
          let hS := hCD_at Sp le_rfl (cpaStrictDecCh S) (fun c _ => cpaStrictDecCh_encode S c)
            k rem snap s c₀ hI hR hT
          and_imp_intro hS.2 (phaseOKG_out_elim_imp hS.1 fun v =>
            imp_comp (fun hlen hrel =>
              let ⟨tail, hd⟩ := cpaCh_decode_some_of_strictDec S hrel.1 (hlen.2.trans (by decide))
              ⟨v, tail, hd, hlen.1⟩)
              ((cpa_cd_all hs ((kStep_le_two_q b rem).trans (Nat.le_succ _)) s c₀ hR.2.2).2.1 v))⟩
      ramDone := fun c₀ snap s rem hI hR y hy =>
        hFinPair (auCpaHpCD S b w hw0 n (authKindCounts b 0) (authKindCounts b 1)) rem snap s c₀ y
          hI hR hy (auCpaHp_le_hm hs le_rfl le_rfl).1
      ramPre := fun k rem snap s t kk hk hrem hq ⟨hr0, hr1, hN⟩ ⟨_, _, hS⟩ => by
        obtain ⟨hr0', hr1', _, _, _⟩ := kStep_upd b rem kk hrem hr0 hr1
        have hall := (cpa_step_dom_short hs ((kStep_le_two_q b rem).trans (Nat.le_succ _))
          (q_total_pos_of_rem hrem hr0 hr1) s t hq hS).2
        obtain ⟨hts, hExB, hFuel, hΔ, _⟩ := hStepSched rem kk hrem hr0 hr1 t hk Rd.handlePre.cost 15 le_rfl
          (costAtS Rd.handlePre (.cons s (.cons ((authCodec S).qenc t) .nil)))
          (exactX Ans (pqAuthEMF w) EC Rd.handlePre (.cons s (.cons ((authCodec S).qenc t) .nil)))
          (costAtS_le_cost Rd.handlePre _)
          (fun h0 => (canonAuCpaM5_costAtS_on_le S b w hw0 s t (Fin.ext h0)).1)
          (fun h1 => (cpa_costAtS_off_le S b w hw0 s t h1).1) hall.2.2.2.2
        exact mkRamPrePair hs Rd (cpaWire (authGame S)).cCh (cpaChOK n) Sp
          (hp1Of rem) (hp1Of (updRem rem kk)) hm 0 (cpaTB Rd.handlePre.cost t) cpaTD (cpaTS t)
          (26 * (n + 1) + 3400000000)
          (stepFuel w (phaseFuel 35 rc.pre Rd.handlePre) (authM5CpaKs S b n) (authGame S) t)
          (pqCanonHm_add_ts_le S b hts) (pqCanonHm_natWidthAt_of_ramWidthOK hw0 hts hs.2.2.2.2) hLayPre
          (pbTripleSer w authMaxAdLen authMaxMsgLen authMaxMsgLen [true])
          (pbTripleSer_t w authMaxAdLen authMaxMsgLen authMaxMsgLen [true]) (cpaStrictDecCh S)
          (hGen.handlePreAt (compXB_exactX Ans (pqAuthEMF w) EC hFinAll Rd.handlePre)) t s snap hq hN hΔ
          (Nat.le_of_add_right_le (Nat.le_of_add_right_le (auCpaHp_le_hm hs (Nat.sub_le _ _) (Nat.sub_le _ _)).2))
          (Sum.elim (fun r => NoDhSecretsAuth r ∧ (BitCodec.encode ((authCodec S).rdec t r)).length ≤
              (if (authGame S).kind t = 0 then 36000000 else 2720))
            (fun ch => (authGame S).kind t = 0 ∧ cpaChOK n ch ∧ (BitCodec.encode ch).length ≤ 12000000))
          (fun r s' => imp_comp (fun h => hRespPser t _ r h.1) (hall.2.1 (.inl (r, s'))))
          (fun ch pv s' => imp_comp (fun h => ⟨h.1, h.2.1, h.2.2.1⟩) (hall.2.1 (.inr (ch, pv, s'))))
          (fun _ hr => hr.1)
          (fun r hr => by
            dsimp only [cpaTS]
            split_ifs with h0 <;> (simp only [h0, ↓reduceIte] at hr; exact (authRSer_pre_tS_le w t hr.1 hr.2).trans (by omega)))
          (fun ch ⟨h0, _, hclen⟩ => by
            have ht := cpaChSer_time_le w authMaxAdLen authMaxMsgLen authMaxMsgLen ch
            dsimp only [cpaTS]; simp only [h0, ↓reduceIte]; omega)
          (fun ch _ => by rw [pbTripleSer_bits]; exact nativeWire_decodeOut_encode lawful_cpaCh ([], [], []) ch)
          (fun ch _ => by rw [pbTripleSer_bits]; exact cpaStrictDecCh_encode S ch)
          (fun ch chB hp hch => let ⟨tail, hd⟩ := cpaCh_decode_some_of_strictDec S hch hp.2.2; ⟨ch, tail, hd, hp.2.1⟩)
          ((authQ_ndesSlopeTD_le t hq).trans (by dsimp only [cpaTD]; omega)) hExB hFuel hall.1
          (hInv₁ k (updRem rem kk)) (hInvP (updRem rem kk) t)
          (fun _ _ h => ⟨hr0', hr1', h⟩) (fun _ _ _ h => ⟨hr0', hr1', h⟩)
      ramRes := fun rem t snap pv s ⟨hr0, hr1, hN⟩ ⟨_, _, hPv, hS⟩ y hy => by
        have hall := cpa_res_all hs ((kStep_le_two_q b rem).trans (Nat.le_succ _)) pv s y hS hPv hy
        have hts := (cpaM5TS_all_le_max n).2.2.2.2
        exact mkRamResPair hs Rd.resume (cpaWire (authGame S)).cIn₂ Sp (hp1Of rem) (hp2Of rem)
          hm (authM5CpaXR n) (70 * (authNIO n + 1) + 30000) (26 * (authNIO n + 1) + 3400000000) TR.tRes
          (pqCanonHm_add_ts_le S b hts) (pqCanonHm_natWidthAt_of_ramWidthOK hw0 hts hs.2.2.2.2) hLayRes
          (optPbLay authMaxWireLen) (layW_optPb (w := w) (by omega) authMaxWireLen) rfl
          (hGen.resume (compXB_exactX Ans (pqAuthEMF w) EC hFinAll Rd.resume))
          t pv s y snap hy hN le_rfl
          (Nat.le_of_add_right_le (auCpaHp_le_hm hs (Nat.sub_le _ _) (Nat.sub_le _ _)).2)
          (fun v => imp_comp (fun h => respOnOutW_noDh_and_len t h.1) (hall.2.1 v))
          (fun r hr => (authRSer_tS_le w t hr.1 hr.2).trans (by clear * -; omega))
          (optPb_layEnc authMaxWireLen y).symm (optPb_layOK authMaxWireLen y) (cpa_valFitsW_y hs hy)
          (lay_ndesSlopeTD_le _ (by decide) (by decide) hw192 (hy.trans (Nat.le_succ _)))
          hall.2.2.2.2 le_rfl hall.1 (hInv₂ y b.q_total rem) (fun _ _ h => ⟨hr0, hr1, h⟩)
      ramPostFin := fun y _ rem snap s ⟨_, _, hN⟩ hR hy c₀ =>
        hFinPair (hp2Of rem) rem snap s c₀ y hN hR hy (auCpaHp_le_hm hs (Nat.sub_le _ _) (Nat.sub_le _ _)).2
      ramPost := fun y k rem snap s t kk hk hrem hq ⟨hr0, hr1, hN⟩ ⟨_, _, hS⟩ _ => by
        obtain ⟨hr0', hr1', _, _, _⟩ := kStep_upd b rem kk hrem hr0 hr1
        have hall := (cpa_step_dom_short hs (Nat.add_le_add_right (kStep_le_two_q b rem) 1)
          (q_total_pos_of_rem hrem hr0 hr1) s t hq hS).1
        obtain ⟨hts, hExB, hFuel, _, hΔ⟩ := hStepSched rem kk hrem hr0 hr1 t hk Rd.handlePost.cost 7 (by decide)
          (costAtS Rd.handlePost (.cons s (.cons ((authCodec S).qenc t) .nil)))
          (exactX Ans (pqAuthEMF w) EC Rd.handlePost (.cons s (.cons ((authCodec S).qenc t) .nil)))
          (costAtS_le_cost Rd.handlePost _)
          (fun h0 => (canonAuCpaM5_costAtS_on_le S b w hw0 s t (Fin.ext h0)).2)
          (fun h1 => (cpa_costAtS_off_le S b w hw0 s t h1).2) hall.2.2.2.2
        exact mkRamPostPair hs Rd.handlePost Sp (hp2Of rem) (hp2Of (updRem rem kk))
          hm 0 (cpaTB Rd.handlePost.cost t) cpaTD (cpaTS t) (26 * (n + 1) + 3400000000)
          (stepFuel w (phaseFuel 35 rc.post Rd.handlePost) (authM5CpaKs S b n) (authGame S) t)
          (pqCanonHm_add_ts_le S b hts) (pqCanonHm_natWidthAt_of_ramWidthOK hw0 hts hs.2.2.2.2) hLayPost
          (hGen.handlePostAt (compXB_exactX Ans (pqAuthEMF w) EC hFinAll Rd.handlePost)) t s snap hq hN hΔ
          (Nat.le_of_add_right_le (auCpaHp_le_hm hs (Nat.sub_le _ _) (Nat.sub_le _ _)).2)
          (fun r => NoDhSecretsAuth r ∧ (BitCodec.encode ((authCodec S).rdec t r)).length ≤
            (if (authGame S).kind t = 0 then 36000000 else 2720))
          (fun v => imp_comp (fun h => hRespPser t _ v.1 h.1) (hall.2.1 v))
          (fun _ hr => hr.1)
          (fun r hr => by
            dsimp only [cpaTS]
            split_ifs with h0 <;> (simp only [h0, ↓reduceIte] at hr; exact (authRSer_tS_le w t hr.1 hr.2).trans (by omega)))
          ((authQ_ndesSlopeTD_le t hq).trans (by dsimp only [cpaTD]; omega)) hExB hFuel hall.1
          (hInv₂ y k (updRem rem kk)) (fun _ _ h => ⟨hr0', hr1', h⟩) }

private noncomputable def auCpaM5HonestPack {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    Auth2StageHonestPack S b hs (canonAuthPrimR2 tightWidths (aeadCpaM5_1KeyKindProgH S b))
      (cpaWire (authGame S)) (cpaChOK n) UnitInHonest CpaIn₂Honest where
  HSt := fun rem s => rem 0 ≤ authKindCounts b 0 ∧ rem 1 ≤ authKindCounts b 1 ∧
    SatW w 0 (authN0 b (kStep b rem)) (cpaStH n0N) s
  HSt₂ := fun rem s => rem 0 ≤ authKindCounts b 0 ∧ rem 1 ≤ authKindCounts b 1 ∧
    SatW w 0 (authN0 b (kStep b rem + 1)) (cpaStH n0N) s
  HPause := fun rem ch t pv s =>
    rem 0 ≤ authKindCounts b 0 ∧ rem 1 ≤ authKindCounts b 1 ∧
    ∃ M ≤ 116508,
      ((∃ u' i bu m0 m1, t = .sendOPK u' i bu m0 m1 ∧ m0.length = M ∧ m1.length = M) ∨
       (∃ u' i bu m0 m1, t = .sendNoOPK u' i bu m0 m1 ∧ m0.length = M ∧ m1.length = M)) ∧
      ch.2.1.length ≤ M ∧ ch.2.2.length ≤ M ∧
      SatW w M (authN0 b (kStep b rem)) (cpaPayShpH n0N) pv ∧
      SatW w 0 (authN0 b (kStep b rem)) (cpaStH n0N) s
  hIn₁_fit := fun x _ => by cases x; exact Nat.zero_le _
  hIn₂_fit := fun _ _ hch hy => cpaIn2Honest_encode_le_authNIO hch hy
  hInit := fun x _ v => by
    cases x; have h0 : kStep b (authKindCounts b) = 0 := by simp [kStep]
    exact imp_comp (fun h => ⟨le_rfl, le_rfl, h0.symm ▸ h⟩) ((cpa_init_all hs).2.2.2.2.2 v)
  hPre := fun rem s t kk _ hrem ⟨hr0, hr1, hS⟩ hq v =>
    let ⟨hr0', hr1', hks', _, _⟩ := kStep_upd b rem kk hrem hr0 hr1
    imp_comp (fun hv' => by
      rcases v with ⟨_, _⟩ | ⟨_, _, _⟩
      · exact ⟨hv'.1, hr0', hr1', hks'.symm ▸ hv'.2⟩
      · obtain ⟨hch, M, hM, hTag, hc0, hc1, hPv, hSt⟩ := hv'
        exact ⟨hch, hr0', hr1', M, hM, hTag, hc0, hc1, hks'.symm ▸ hPv, hks'.symm ▸ hSt⟩)
      ((cpa_step_hon hs ((kStep_le_two_q b rem).trans (Nat.le_succ _)) s t hq hS).2 v)
  hRes := fun rem _ _ _ _ _ ⟨hr0, hr1, _, hM, hTag, hc0, hc1, hPv, hS⟩ _ hy v =>
    imp_comp (fun ⟨hR, hSt⟩ => ⟨hR, hr0, hr1, hSt⟩)
      (cpa_res_hon hs ((kStep_le_two_q b rem).trans (Nat.le_succ _)) hM hTag hc0 hc1 hS hPv hy v)
  hPost := fun rem s t kk _ hrem ⟨hr0, hr1, hS⟩ hq v =>
    let ⟨hr0', hr1', hks', _, _⟩ := kStep_upd b rem kk hrem hr0 hr1
    imp_comp (fun hv' => ⟨hv'.1, hr0', hr1', (congrArg (· + 1) hks').symm ▸ hv'.2⟩)
      ((cpa_step_hon hs (Nat.add_le_add_right (kStep_le_two_q b rem) 1) s t hq hS).1 v)

private theorem mem_support_of_mem_support_simulateQ {ι₁ ι₂ : Type}
    {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂}
    (impl : QueryImpl spec₁ (OracleComp spec₂)) {α : Type}
    (oa : OracleComp spec₁ α) {x : α} (hx : x ∈ support (simulateQ impl oa)) :
    x ∈ support oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simpa using hx
  | query_bind q k ih =>
      rw [simulateQ_bind, simulateQ_query, mem_support_bind_iff] at hx
      obtain ⟨u, _, hxu⟩ := hx
      rw [mem_support_bind_iff]; exact ⟨u, mem_support_query q u, ih u hxu⟩

private theorem allGameQueriesM5_of_fit {S : Setup} {n : ℕ}
    (oa : OracleComp (unifSpec + authSpec S) Bool) (hFit : AllGameQueriesFit n oa) :
    AllGameQueriesM5 (fun t : AuthQuery S => match t with
      | .sendOPK _ _ _ m0 m1 | .sendNoOPK _ _ _ m0 m1 =>
          9 * m0.length + 256 ≤ authNIO n ∧ 9 * m1.length + 256 ≤ authNIO n
      | _ => True) oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind q k ih =>
      rcases q with uq | t
      · simp only [AllGameQueriesM5, construct_query_bind]
        simp only [AllGameQueriesFit, construct_query_bind] at hFit
        exact fun u => ih u (hFit u)
      · simp only [AllGameQueriesM5, construct_query_bind]
        simp only [AllGameQueriesFit, construct_query_bind] at hFit
        refine ⟨?_, fun u => ih u (hFit.2 u)⟩
        have hlen : (BitCodec.encode t).length ≤ n := hFit.1
        have hnio : n + 256 ≤ authNIO n := by dsimp only [authNIO]; omega
        cases t with
        | sendOPK u i bu m0 m1 =>
            change (enc (4 : Nat) ++ enc u ++ enc i ++ enc bu ++ enc m0 ++ enc m1).length ≤ n at hlen
            simp only [List.length_append, enc, encode_bytes_len] at hlen; omega
        | sendNoOPK u i bu m0 m1 =>
            change (enc (5 : Nat) ++ enc u ++ enc i ++ enc bu ++ enc m0 ++ enc m1).length ≤ n at hlen
            simp only [List.length_append, enc, encode_bytes_len] at hlen; omega
        | _ => trivial

/-- Stage-1 plaintext-length bound for `AuthM5WBase.authM5_cpa_adv_eq`. -/
theorem auCpaM5_hChooseLen {S : Setup} {b : QueryBudget} {n : ℕ}
    {A : BoundedAdv (AuthAdversary S) b} (hFit : AllGameQueriesFit n A.1.run) (P : Primitives) :
    ∀ cm ∈ support (simulateQ (primBaseImpl P)
      ((aeadCpaM5_1KeyKindProg S b).eval1 (fun _ => A.1.run) () b.q_total false)),
      9 * cm.1.2.1.length + 256 ≤ authNIO n ∧ 9 * cm.1.2.2.length + 256 ≤ authNIO n := by
  intro cm hcm
  exact aeadCpaM5_1KeyKindProg_choose_msgs_pred S b
    (fun bs => 9 * bs.length + 256 ≤ authNIO n)
    (by simp only [List.length_nil, authNIO]; omega)
    b.q_total A.1.run (allGameQueriesM5_of_fit A.1.run hFit) cm
    (mem_support_of_mem_support_simulateQ (primBaseImpl P) _ hcm)

/-- **Closed `KernelSim2Q`** for Audit-M5 `Auth.cpa` (`0` open hypotheses). -/
theorem auCpaM5_kernelSim2Q_closed (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n)
    (A : BoundedAdv (AuthAdversary S) b) (hFit : AllGameQueriesFit n A.1.run) :
    KernelSim2Q (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w (hw0OfSide hs))
      (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
      (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      (canonAuthPrimR2 tightWidths (aeadCpaM5_1KeyKindProgH S b))
      (fun c? => ((cpaWire (authGame S)).cIn₂.encode c?).length ≤ authNIO n)
      (cpaWire (authGame S)) (authM5CpaRed S b w n) w b.q_total A.1.run () := by
  rw [authM5CpaRed_of_ge64 S b hs.1.1 n]
  exact (auCpaM5Pack hs).kernelSim2Q (fun _ h => h) (Nat.zero_le _) hFit (authAdv_isGameKindB_bounds A)

/-- **Closed `Arm2ChainHonest`** for Audit-M5 `Auth.cpa` (`0` open hypotheses). -/
theorem auCpaM5_chainHonest_closed (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    Arm2ChainHonest S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b)
      UnitInHonest CpaIn₂Honest (cpaWire (authGame S)) (authM5CpaTrans S b hs.1.1 n) (cpaChOK n) :=
  (auCpaM5Pack hs).chainHonest (auCpaM5HonestPack hs)

/-- **Closed primitive query-cap** (`primQueryBudget S b`) for Audit-M5 `Auth.cpa` (`0` open hypotheses). -/
theorem auCpaM5_queryCap_closed (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    Arm2QueryCap b w n (authNIO n) (authKindCounts b) (primQueryBudget S b)
      (cpaWire (authGame S)) (authM5CpaTrans S b hs.1.1 n) (AuthAdvOK S b) :=
  (auCpaM5Pack hs).queryCap (advOK := AuthAdvOK S b)

end ExportedClosed

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaSim
