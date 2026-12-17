/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LibsignalCli.HeadlineSession  -- proof-setup: allow-public-import v1SessionRedsHaltedClamped, ratchetCostBudgetN, and Fig8AdvDF appear in public signatures
public import Computational.Proofs.ReductionDsl.OpQuery  -- proof-setup: allow-public-import TEmbed and liftRed appear in public signatures
public import Computational.Proofs.ReductionDsl.OpQuerySessBij  -- proof-setup: allow-public-import sessTblL appears in public signatures
public import Computational.Proofs.ReductionDsl.OpQueryWire  -- proof-setup: allow-public-import WireBij appears in public signatures
public import Computational.Proofs.WordRAM.Compile.CompCompile  -- proof-setup: allow-public-import CompXB and compReq appear in public signatures
public import Computational.Proofs.WordRAM.Compile.CompileSim  -- proof-setup: allow-public-import RedGenOK1 appears in public signatures
public import Computational.Proofs.WordRAM.Compile.ExtAssembleC  -- proof-setup: allow-public-import QueryCode appears in public signatures
public import Computational.Proofs.WordRAM.Compile.InlineOps  -- proof-setup: allow-public-import InlineTbl appears in public default parameters
public import Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit  -- proof-setup: allow-public-import atomicSpqrStateSplitTbl appears in public default parameters
public import Computational.Proofs.WordRAM.Compile.Interface  -- proof-setup: allow-public-import AnsPred, gsupp, and wireEval appear in public signatures
public import Computational.Proofs.WordRAM.Compile.Phase  -- proof-setup: allow-public-import Hmax and LayoutOK appear in public signatures
public import Computational.Proofs.WordRAM.Compile.ReSamp  -- proof-setup: allow-public-import reSampI and reSampR appear in public signatures
public import Computational.Proofs.WordRAM.Compile.Spec  -- proof-setup: allow-public-import compFitsW appears in public signatures
public import Computational.Proofs.WordRAM.Native.PqLay  -- proof-setup: allow-public-import aEnc appears in public signatures
public import Computational.Proofs.WordRAM.Native.SessLayPt  -- proof-setup: allow-public-import ptBitsOf appears in public signatures
public import Computational.Proofs.WordRAM.Session.DslMaps  -- proof-setup: allow-public-import dslMaps appears in public congruence and agreement signatures
public import Computational.Proofs.WordRAM.Session.DynIdBase
public import Computational.Proofs.WordRAM.Session.DynIdsCompile  -- proof-setup: allow-public-import dynFig8SingleRed, and dynChallSimDF/dynBCka/dynBPrng/dynBCkaU/dynBPrngU appear in public signatures
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers  -- proof-setup: allow-public-import dynFig8SmDFCodecCode, dynFig8XS, dynSessionRAMReds, and mkDynOuterDFRedParams appear in public signatures
public import Computational.Proofs.WordRAM.Session.DynSessionBounded  -- proof-setup: allow-public-import dynSessionMapsAt appears in public signatures
public import Computational.Proofs.WordRAM.Session.DynSessionSlices  -- proof-setup: allow-public-import DynSinglePair, DynSessAdvSimHolesAt, and dynCanonicalWFits appear in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs  -- proof-setup: allow-public-import fig8CapNat appears in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8Compile  -- proof-setup: allow-public-import fig8ToSessOps, liftSessBaseRed, ptStbl, reSampEC, sessBaseIface, sessReSampFn, sessReSampWireBij, and withAtomicSmp appear in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8ExtCode  -- proof-setup: allow-public-import sessBaseExtCodeC and sessPureExtCode appear in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped  -- proof-setup: allow-public-import wOpSamp appears in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs  -- proof-setup: allow-public-import Fig8DFRMatch appears in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8SimBridge  -- proof-setup: allow-public-import Fig8ROutBound appears in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8WireBij  -- proof-setup: allow-public-import ckaWireBij, fig8SmDFWireBij, and prngWireBij appear in public signatures
public import Computational.Proofs.WordRAM.Session.LiftCompile  -- proof-setup: allow-public-import wireBridgeT appears in public signatures
public import Computational.Proofs.WordRAM.Session.LinkInst  -- proof-setup: allow-public-import pos_of_ramWordWindow appears in public signatures
public import Computational.Proofs.WordRAM.Session.LinkSlices  -- proof-setup: allow-public-import fig8DFAnsCap, sessQueryMaxF8, sessionClassesAbs, and sharedWF_df appear in public signatures
public import Computational.Proofs.WordRAM.Session.MapsCongr  -- proof-setup: allow-public-import AdvEq and AdvEqW appear in public signatures
public import Computational.Proofs.WordRAM.Session.NatFieldsFit  -- proof-setup: allow-public-import natFieldsFit appears in public signatures
public import Computational.Proofs.WordRAM.Session.OuterDFCongrW  -- proof-setup: allow-public-import DslRedWFit appears in shared dynOuterDF_congr_and_agree_of_nat signature
public import Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift  -- proof-setup: allow-public-import DFSimPkg, Fig8DFROutBound, dfStepTD, and dfStepTS appear in public signatures
public import Computational.Proofs.WordRAM.Session.OuterDFReachWFCodec  -- proof-setup: allow-public-import dfQueryFit appears in shared dynOuterDF_congr_and_agree_of_nat signature
public import Computational.Proofs.WordRAM.Session.OuterDFSimResidualInst  -- proof-setup: allow-public-import outerDFQinOf appears in public signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSliceInst  -- proof-setup: allow-public-import outerDFDelta, outerDFTD, outerDFTS, outerDFXF, outerDFXI, outerDFXS, outerDst, outerFB, and outerHB appear in public signatures
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap  -- proof-setup: allow-public-import ckaChalAnsA_opCap, ckaPrngAnsCap, ckaSessQueryCode_opCap, dfChalAnsA_opCap, dfSessQueryCode_opCap, prngChalAnsA_opCap, prngSessQueryCode_opCap, sessAnsPred_opCap, sessOpAnsCap, and sessOpOfBaseTag appear in public signatures
public import Computational.Proofs.WordRAM.Session.SpkCompile  -- proof-setup: allow-public-import SessBaseRedParams and SessCoinBaseRedParams appear in public default parameters
public import Computational.Proofs.WordRAM.Session.SpkExtCode  -- proof-setup: allow-public-import NatCodecHolesRB appears in public signatures
public import Computational.Proofs.WordRAM.Session.SpkOuterCoinSim  -- proof-setup: allow-public-import mkSpkSessBaseParamsSpqr and mkSpkSessCoinParamsSpqr appear in public default parameters
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgeBucketPRNGDefs
import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedReds
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.Fig8Atomic
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.ReductionDsl.PureAuxMacroLift
import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperCKA
import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperPRNG
import Computational.Proofs.SessionCostedDF
import Computational.Proofs.SessionCostedFig8.Bundles
import Computational.Proofs.SessionCostedFig8.DFProgBoundsPaper
import Computational.Proofs.SessionCostedFig8.DFProgBucketBounds
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.InlineKeySerOps
import Computational.Proofs.WordRAM.DslWordCodecProofs
import Computational.Proofs.WordRAM.Session.ChallSimDFInst
import Computational.Proofs.WordRAM.Session.ClassesInst
import Computational.Proofs.WordRAM.Session.Fig8LiftCosts
import Computational.Proofs.WordRAM.Session.Fig8LiftNodes
import Computational.Proofs.WordRAM.Session.Fig8RedNodes
import Computational.Proofs.WordRAM.Session.Fig8RedParamsInst
import Computational.Proofs.WordRAM.Session.Fig8TightCodecs
import Computational.Proofs.WordRAM.Session.OuterDFChalAt
import Computational.Proofs.WordRAM.Session.OuterDFCkaPkg
import Computational.Proofs.WordRAM.Session.OuterDFCkaUPkg
import Computational.Proofs.WordRAM.Session.OuterDFPrngBucketPkg
import Computational.Proofs.WordRAM.Session.OuterDFPrngPkg
import Computational.Proofs.WordRAM.Session.OuterDFReachWFSem
import Computational.Proofs.WordRAM.Session.OuterDFRedNodes
import Computational.Proofs.WordRAM.Session.OuterDFSimHCost
import Computational.Proofs.WordRAM.Session.SpkSessQuery

/-!
# Dynamic Single-Reduction `OuterDF` (`s4`, `Fig8DFG`) Closers

**Not trusted.** Discharges `DynSinglePair`, query / `wOpSamp` bounds,
standalone `LayoutOK` + `Δ` bounds, `NatCodecHolesRB` + `outMatch` 6-tuples,
shared abstract `NatCodecHolesRB` / `AdvEqW` assembly helpers, and
`dynSessionMapsAt` congruence + agreement for `#53–#55, #57–#58`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (FSAEADScheme Party)
open CryptoGames.CKA (CKAOp DHFun ckaIface ckaOps ckaSchemeOps ckaSig)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.PRFPRNG (prngIface)
open CryptoGames.SM (admissibleLastLeakGuesses boolEq healedByE isSomeE leN ltOptE maxAccGet
  maxAccSet maxN maxOptE minN optNatEqE orE otherE pGet pSet posEpoch posEq posIdx posSender
  receiverOfE sendsInE validGuessE)
open CryptoGames.SM.Construction (Header Mode bucketParPaperAuthCfgEC ckaRevealC healEpoch
  hooksCKABucketParPaperC hooksCKAC hooksCKAShiftedC hooksPRNGBucketSplitPaperC hooksPRNGC
  initPRNGBucketHybridEStateC isHonestHdrPRNGBucketE privValidUniE prngBucketHsCache
  prngBucketHsLc prngBucketRevealSplitC redCKAAuthDFPaperBucketProgGen redCKAAuthDFPaperProg
  redCKAAuthDFShiftedPaperGenProg redPRNGAuthDFPaperBucketSplitProgGen redPRNGAuthDFPaperProg
  redPRNGAuthDFShiftedPaperGenProg)
open CryptoGames.SM.Engine (ConfigEC HooksC Policy authOutE cAcceptE cAfterCorrE
  cAfterCorrShiftedE cAuthOKE cCanonE cChallContainsE cCompContainsE cCompDeleteE cCompInsertE
  cCompSetE cCorrAllowedE cCorrAllowedPaperE cDeleteE cEpMgmtE cGsB cGsChall cGsComp cGsCorrs
  cGsEpoch cGsIdx cGsLeaks cGsMaxAcc cGsMk cGsSetStP cGsSetWin cGsSt cGsTL cGsTrans cGsTy cGsWin
  cInTransitE cLeakE cMustBeCorrectE cRecCt cRecMsg cRecPos cRecordE cSafeChE cSafeInjE
  cTrivialB1E cTrivialE challEC commitEC corrDoomE corrECPaper corrECShiftedPaper deliverEC
  deliverForgeEC deliverForgeECB1 deliverForgeECGen esAbort esG esH esMk esSetAbort esSetG esSetH
  esTy hdrCtEqE hdrEqE implECDFPaper implECDFShiftedPaperGen implECPaper implECShiftedPaperGen
  injectEC injectECB1 injectECGen leakDoomE modeCfgEC optNatLit optTEqE privValidE transmitEC
  vRecvC vRecvStep1C vSendC vSendStep1C vpId vpMk vpRoot vpSetVR vpSetVS vpTcur vpTcurNat
  vpVR vpVS vpΓ)
open CryptoVerification.E2E (Bytes Fig8AdvDF idsOf ratchetCostBudgetN
  v1SessionRedsHaltedClamped v1SessionRedsHaltedClamped_bounded
  v1SessionRedsHaltedClamped_eq v1SessionRedsHaltedRaw_eq)
open CryptoVerification.E2E.RAM (CkaG Fig8DFG PrngG SessPrimArgs advWire gameOf
  runAdv sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec OracleRangeCodec RAMMacros
  RAMWidthOK RAMWordWindow TransducerWireSpec nativeGameCodecR)
open MainSecurity.RAMBound (nativeGameCodec nativeWire)
open ReductionDsl (Comp CostedReduction Expr GameCodec Iface Ops Sig
  Ty Var atomicFig8Ops atomicSessionOps atomicSig ckaTargetIface fig8SmCodecDF
  fig8SmIfaceDF prngTargetIface)
open SessionPrim (SessOp sessPrimSpec)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bool_length
  encode_unit_length lawfulBitCodec_bool)
open Computational.Proofs.ReductionDsl.Fig8Atomic (fsAtomicB)
open Computational.Proofs.ReductionDsl.MacroLift (guardRed mapTy)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed WireBij liftRed)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle
  compilePureAuxComp compilePureAuxExpr compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.Bundles (ckaDFToFig8Adapters ckaOpMacro
  ckaPureAuxBundle compileCkaDFAtomic compilePrngDFAtomic fSortCKA fig8CkaOpsShallow
  prngPureAuxBundle)
open Computational.Proofs.SessionCostedFig8.DFProgBoundsPaper
  (redCKAAuthDFCasePaperAtomicProg redPRNGAuthDFCasePaperAtomicProg)
open Computational.Proofs.SessionCostedFig8.DFProgBucketBounds
  (dummyPrngDFShallowProg dummyPrngStage2AtomicProg
  redCKAAuthDFPaperBucketAtomicProg redPRNGAuthDFPaperBucketHybridAtomicProg)
open Computational.Proofs.SessionCostedHalt (clampDFRed
  clampSessionCostedReductionFamily clampSessionCostedReductions)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_prod_len)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB compReq)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compMFTbl)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase)
open Computational.Proofs.WordRAM.Compile.CompileSim (RedGenOK1)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryR)
open Computational.Proofs.WordRAM.Compile.InlineKeySerOps (encode_idKey_length)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp
  wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax InvN LayoutOK)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length_le)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf ptBitsOf_spec)
open Computational.Proofs.WordRAM.Session.ChallSimDFInst (outerDFBudgetOK_ruled)
open Computational.Proofs.WordRAM.Session.ClassesInst (qbClasses)
open Computational.Proofs.WordRAM.Session.DslMaps (dslMaps)
open Computational.Proofs.WordRAM.Session.DynIdBase (defaultIdKey dynInTy)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (castOpsComp castOpsExpr
  dynBCka dynBCka_eval dynBCkaU dynBCkaU_eval dynBPrng dynBPrng_eval dynBPrngU
  dynBPrngU_eval dynChallSimDF dynFig8SingleRed dynPureAuxBind dynPureAuxInit
  mkInitOnlyDynRed)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers
  (dynBCka_gen_session dynBCkaU_gen_session dynBPrng_gen_session
  dynBPrngU_gen_session dynFig8SmDFCodecCode dynSessionRAMReds
  mkDynOuterDFRedParams phaseDesCode_dynInUnit_desOK)
open Computational.Proofs.WordRAM.Session.DynSessionBounded (dynSessionMapsAt)
open Computational.Proofs.WordRAM.Session.DynSessionSlices (DynSessAdvSimHolesAt
  DynSinglePair compNodes_dynPureAuxInit_le compileDynFig8Adv_congrW_at
  compileDynFig8Adv_runAdv_wOpSamp dynCanonicalWFits dynPureAuxInit_lifted_cost_le
  dynSessAdvSimHolesAt_of_redHolesRB_opCap dynSinglePair_challSimDF
  dynSinglePair_init_transfer)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (compileFig8Adv
  fig8ToSessOps fig8ToSessOps_eval inlOpsRed liftSessBaseRed ptStbl reSampEC
  sessBaseIface sessReSampFn sessReSampWireBij withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (mkSessRedParams reSampQC
  sessBaseExtCodeC sessPureExtCode sessWireAnsA)
open Computational.Proofs.WordRAM.Session.Fig8LiftCosts
  (outerDFQOutBounds_clamped outerDFQOutBounds_of_bounded)
open Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped (wOpSamp)
open Computational.Proofs.WordRAM.Session.Fig8LiftNodes (fig8_lifted_compNodes_le)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (Fig8DFRMatch
  fig8SmDFR_decR_eq_rdec fig8SmRTSer fig8SmSer_bool_serNatOKP
  fig8SmSer_unit_serNatOKP nativeWire_decodeOut_eq phaseDesCode_bool_desOK)
open Computational.Proofs.WordRAM.Session.Fig8RedNodes
  (compNodes_phases_le_fig8SrcNodes_of_le fig8SrcNodes)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (fig8_hQMaxFit)
open Computational.Proofs.WordRAM.Session.Fig8SimBridge (Fig8ROutBound)
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs
  (fig8SmDFCodecCode_step_desOK_tight)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (ckaTarget_fwdU
  ckaWireBij fig8SmDFWireBij prngTarget_fwdU prngWireBij)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8DFAnsCap
  sessQueryMaxF8 sessionClassesAbs sharedWF_df)
open Computational.Proofs.WordRAM.Session.MapsCongr (AdvEq AdvEqW
  advEqW_true_iff)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (natFieldsFit)
open Computational.Proofs.WordRAM.Session.OuterDFChalAt (dfChalQC_at
  dfChalQC_at_rQ_le)
open Computational.Proofs.WordRAM.Session.OuterDFCkaPkg (dfPkg_B_cka2
  dfPkg_B_cka3)
open Computational.Proofs.WordRAM.Session.OuterDFCkaUPkg (B_cka_u_pkg_ruled)
open Computational.Proofs.WordRAM.Session.OuterDFCongrW (DslRedWFit)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (DFSimPkg
  Fig8DFROutBound dfStepTD dfStepTS fig8SmRSerCode_serNatOKP_outBound)
open Computational.Proofs.WordRAM.Session.OuterDFPrngBucketPkg (dfPkg_B_prng_u)
open Computational.Proofs.WordRAM.Session.OuterDFPrngPkg (dfPkg_B_prng2
  dfPkg_B_prng3)
open Computational.Proofs.WordRAM.Session.OuterDFReachWFCodec
  (allGameQueries_dfQueryFit_of_sessionClassesAbs dfQueryFit)
open Computational.Proofs.WordRAM.Session.OuterDFReachWFSem
  (v1SessionRedsHaltedClamped_B_cka_dslRedWFit
  v1SessionRedsHaltedClamped_B_cka_u_dslRedWFit
  v1SessionRedsHaltedClamped_B_prng_dslRedWFit
  v1SessionRedsHaltedClamped_B_prng_u_dslRedWFit)
open Computational.Proofs.WordRAM.Session.OuterDFRedNodes (ckaOpCap_queryR
  outerHLay_of_nodes prngOpCap_queryR)
open Computational.Proofs.WordRAM.Session.OuterDFSimHCost (outerDFHCost_B_cka2
  outerDFHCost_B_cka3 outerDFHCost_B_cka_u outerDFHCost_B_prng2
  outerDFHCost_B_prng3 outerDFHCost_B_prng_u outerDFHCost_challSimDF)
open Computational.Proofs.WordRAM.Session.OuterDFSimResidualInst (OuterDFHCost
  outerDFClass_hAdv outerDFQinOf outerDFQinOf_hQin)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (outerDFDelta
  outerDFTD outerDFTS outerDFXF outerDFXI outerDFXS outerDst outerFB outerHB
  outerPhaseCostCap)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (ckaChalAnsA_opCap
  ckaPrngAnsCap ckaSessQueryCode_opCap cka_chalAns_opCap dfChalQC_tight
  dfSessQueryCode_opCap mkSessQueryCodeOfChal_opCap_queryR prngChalAnsA_opCap
  prngSessQueryCode_opCap prng_chalAns_opCap sessAnsPred_opCap sessOpAnsCap
  sessOpOfBaseTag)
open Computational.Proofs.WordRAM.Session.SpkExtCode (NatCodecHolesRB
  blockAt_finN_des blockAt_finN_ser blockAt_initN_des blockAt_initN_ser
  blockAt_stepN_des blockAt_stepN_ser nativeRC
  sessInlineExtCode_extOKOn_false)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (nativeRC_reSampR_eq)

namespace Computational.Proofs.WordRAM.Session.OuterDFDynSingleHoles

/-! ## §1. `DynSinglePair` for `compile{CkaDF,PrngDF}Atomic` and `#54, #55, #57, #58` -/

section CastPureAux

private theorem compilePureAuxExpr_castOpsExpr {S₁ S₂ : Sig} {Op : Type}
    {dom cod : Op → Ty S₁}
    {ev₁ ev₂ : (o : Op) → (dom o).denote → (cod o).denote}
    {cost₁ cost₂ : Op → ℕ} {sz₁ sz₂ : Op → ℕ} {O₂ : Ops S₂} {ι : Type}
    {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (fS : S₁.Base → Ty S₂)
    (opM₁ opM₂ : (o : Op) → Expr O₂ [mapTy fS (dom o), auxT] (mapTy fS (cod o)))
    (sM : (s : I₁.smp.Samp) →
      Comp O₂ I₂ [mapTy fS (I₁.smp.sDom s), auxT] (mapTy fS (I₁.smp.sTy s)))
    (qM : (g : I₁.Tag) →
      Comp O₂ I₂ [mapTy fS (I₁.dom g), auxT] (mapTy fS (I₁.cod g)))
    (hop : ∀ o, opM₁ o = opM₂ o) {Γ : List (Ty S₁)} {t : Ty S₁}
    (e : Expr ⟨Op, dom, cod, ev₁, cost₁, sz₁⟩ Γ t) :
    compilePureAuxExpr
      (PureAuxBundle.mk (O₁ := ⟨Op, dom, cod, ev₁, cost₁, sz₁⟩) fS opM₁ sM qM) e =
      compilePureAuxExpr
        (PureAuxBundle.mk (O₁ := ⟨Op, dom, cod, ev₂, cost₂, sz₂⟩) fS opM₂ sM qM)
        (castOpsExpr (ev₂ := ev₂) (cost₂ := cost₂) (sz₂ := sz₂) e) := by
  cases funext hop
  induction e <;> simp only [castOpsExpr, compilePureAuxExpr, *]

private theorem compilePureAuxComp_castOpsComp {S₁ S₂ : Sig} {Op : Type}
    {dom cod : Op → Ty S₁}
    {ev₁ ev₂ : (o : Op) → (dom o).denote → (cod o).denote}
    {cost₁ cost₂ : Op → ℕ} {sz₁ sz₂ : Op → ℕ} {O₂ : Ops S₂} {ι : Type}
    {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (fS : S₁.Base → Ty S₂)
    (opM₁ opM₂ : (o : Op) → Expr O₂ [mapTy fS (dom o), auxT] (mapTy fS (cod o)))
    (sM : (s : I₁.smp.Samp) →
      Comp O₂ I₂ [mapTy fS (I₁.smp.sDom s), auxT] (mapTy fS (I₁.smp.sTy s)))
    (qM : (g : I₁.Tag) →
      Comp O₂ I₂ [mapTy fS (I₁.dom g), auxT] (mapTy fS (I₁.cod g)))
    (hop : ∀ o, opM₁ o = opM₂ o) {Γ : List (Ty S₁)} {t : Ty S₁}
    (c : Comp ⟨Op, dom, cod, ev₁, cost₁, sz₁⟩ I₁ Γ t) :
    compilePureAuxComp
      (PureAuxBundle.mk (O₁ := ⟨Op, dom, cod, ev₁, cost₁, sz₁⟩) fS opM₁ sM qM) c =
      compilePureAuxComp
        (PureAuxBundle.mk (O₁ := ⟨Op, dom, cod, ev₂, cost₂, sz₂⟩) fS opM₂ sM qM)
        (castOpsComp (ev₂ := ev₂) (cost₂ := cost₂) (sz₂ := sz₂) c) := by
  induction c <;>
    simp only [castOpsComp, compilePureAuxComp,
      compilePureAuxExpr_castOpsExpr (ev₂ := ev₂) (cost₂ := cost₂) (sz₂ := sz₂)
        fS opM₁ opM₂ sM qM hop, *]

private theorem ckaOpMacro_idOf_eq {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    [Zero Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf₁ idOf₂ : Party → IdentityKey) (lam : Pt)
    (B0 : ℕ) (o : CKAOp) :
    ckaOpMacro ℓ Pt C Dh encPt encT idOf₁ lam B0 o =
      ckaOpMacro ℓ Pt C Dh encPt encT idOf₂ lam B0 o := by
  cases o <;> rfl

end CastPureAux

section EngineCast

variable {KC Γ CCoins T I KR RSt K SS RS M E : Type}
  {ckaInitA : KC → Γ} {ckaInitB : KC → Γ}
  {ckaSend : Γ → CCoins → Γ × T × I} {ckaReceive : Γ → T → Γ × I}
  {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
  (fs₁ fs₂ : FSAEADScheme K SS RS (Header T) M E)
  {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
  {lam : I} {defaultE : E}
  {sampKR : ProbComp KR} {sampKC : ProbComp KC}
  {sampCCoins : ProbComp CCoins} {sampI : ProbComp I} {sampK : ProbComp K}

local notation "S₀" => ckaSig KC Γ CCoins T I KR RSt K SS RS M E
local notation "OO₁" => ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
  fs₁.initSender fs₁.initReceiver fs₁.send fs₁.receive eqT eqI eqM eqE lam defaultE
local notation "OO₂" => ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
  fs₂.initSender fs₂.initReceiver fs₂.send fs₂.receive eqT eqI eqM eqE lam defaultE
local notation "II_cka" =>
  ckaIface KC Γ CCoins T I KR RSt K SS RS M E sampKR sampKC sampCCoins sampI sampK
local notation "II_prng" =>
  prngIface KC Γ CCoins T I KR RSt K SS RS M E sampKR sampKC sampCCoins sampI sampK

private structure CastRedEqData
    {ι κ : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S₀ TSpec}
    {G : OracleSpec.{0, 0} κ} {Cd : GameCodec S₀ G} (P₁ : CostedReduction OO₁ I' G Cd .unit .unit .bool .bool)
    (P₂ : CostedReduction OO₂ I' G Cd .unit .unit .bool .bool) : Type where
  σ₀ : Ty S₀
  init₁ : Comp OO₁ I' [.unit] (.prod .unit σ₀)
  hdl₁ : Comp OO₁ I' [σ₀, Cd.Q] (.prod Cd.R σ₀)
  fin₁ : Comp OO₁ I' [σ₀, .bool] .bool
  init₂ : Comp OO₂ I' [.unit] (.prod .unit σ₀)
  hdl₂ : Comp OO₂ I' [σ₀, Cd.Q] (.prod Cd.R σ₀)
  fin₂ : Comp OO₂ I' [σ₀, .bool] .bool
  hP₁ : P₁ = ⟨σ₀, init₁, hdl₁, fin₁⟩
  hP₂ : P₂ = ⟨σ₀, init₂, hdl₂, fin₂⟩
  hInit : castOpsComp init₁ = init₂
  hHdl : castOpsComp hdl₁ = hdl₂
  hFin : castOpsComp fin₁ = fin₂

section CastSplit
set_option linter.unusedSimpArgs false

local notation "CE" => castOpsExpr
local notation "CC" => castOpsComp

private theorem castE_optNatLit {Γ'} (o : Option ℕ) :
    (CE (optNatLit (O' := OO₁) (Γ' := Γ') o) : Expr OO₂ Γ' _) = optNatLit o := by
  cases o <;> rfl
private theorem castE_leakDoomE {vpT : Ty S₀} {Γ'} (L : ℕ) (π : Policy)
    (g g' : Expr OO₁ Γ' (cGsTy vpT)) :
    (CE (leakDoomE L π g g') : Expr OO₂ Γ' _) = leakDoomE L π (CE g) (CE g') := by
  rcases π with ⟨a, tL, tS⟩; cases a <;> cases tL <;> rfl
private theorem castE_corrDoomE {vpT : Ty S₀} {Γ'} (π : Policy)
    (g : Expr OO₁ Γ' (cGsTy vpT)) (p : Expr OO₁ Γ' .bool) :
    (CE (corrDoomE π g p) : Expr OO₂ Γ' _) = corrDoomE π (CE g) (CE p) := by
  rcases π with ⟨a, tL, tS⟩; cases a <;> cases tL <;> rfl
private theorem castE_authOutE {vpT hsT : Ty S₀} {Γ'} (L Δ : ℕ) (π : Policy)
    (es : Expr OO₁ Γ' (esTy vpT hsT)) :
    (CE (authOutE L Δ π es) : Expr OO₂ Γ' _) = authOutE L Δ π (CE es) := by
  rcases π with ⟨a, tL, tS⟩; cases a <;> cases tL <;> rfl
private theorem castE_privValidE {vpT hsT : Ty S₀} {Γ'} (L Δ : ℕ) (π : Policy)
    (es : Expr OO₁ Γ' (esTy vpT hsT)) :
    (CE (privValidE L Δ π es) : Expr OO₂ Γ' _) = privValidE L Δ π (CE es) := by
  rcases π with ⟨a, tL, tS⟩; cases a <;> cases tL <;> rfl
private theorem castE_cEpMgmtE {vpT : Ty S₀} {Γ'} (Δ qep : ℕ) (g p b) :
    (CE (cEpMgmtE (O' := OO₁) (vpT := vpT) (Γ' := Γ') Δ qep g p b) : Expr OO₂ Γ' _) =
      cEpMgmtE Δ qep (CE g) (CE p) (CE b) := rfl
private theorem castE_cRecordE {vpT : Ty S₀} {Γ'} (L Δ : ℕ) (g p s r ch) :
    (CE (cRecordE (O' := OO₁) (vpT := vpT) (Γ' := Γ') L Δ g p s r ch) : Expr OO₂ Γ' _) =
      cRecordE L Δ (CE g) (CE p) (CE s) (CE r) (CE ch) := rfl
private theorem castE_cCorrAllowedPaperE {vpT : Ty S₀} {Γ'} (L : ℕ) (g p) :
    (CE (cCorrAllowedPaperE (O' := OO₁) (vpT := vpT) (Γ' := Γ') L g p) : Expr OO₂ Γ' _) =
      cCorrAllowedPaperE L (CE g) (CE p) := rfl
private theorem castE_cAfterCorrE {vpT : Ty S₀} {Γ'} (L : ℕ) (g p) :
    (CE (cAfterCorrE (O' := OO₁) (vpT := vpT) (Γ' := Γ') L g p) : Expr OO₂ Γ' _) =
      cAfterCorrE L (CE g) (CE p) := rfl
private theorem castE_cAfterCorrShiftedE {vpT : Ty S₀} {Γ'} (L l : ℕ) (g p) :
    (CE (cAfterCorrShiftedE (O' := OO₁) (vpT := vpT) (Γ' := Γ') L l g p) : Expr OO₂ Γ' _) =
      cAfterCorrShiftedE L l (CE g) (CE p) := rfl
private theorem castE_cAcceptE {vpT : Ty S₀} {Γ'} (L : ℕ) (g s p r) :
    (CE (cAcceptE (O' := OO₁) (vpT := vpT) (Γ' := Γ') L g s p r) : Expr OO₂ Γ' _) =
      cAcceptE L (CE g) (CE s) (CE p) (CE r) := rfl

local macro "cast_eng" : tactic =>
  `(tactic| (
    simp only [ckaOps, castOpsComp, castOpsExpr, castE_optNatLit, castE_leakDoomE,
      castE_corrDoomE, castE_authOutE, castE_privValidE, castE_cEpMgmtE, castE_cRecordE,
      castE_cCorrAllowedPaperE, castE_cAfterCorrE, castE_cAfterCorrShiftedE, castE_cAcceptE,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, Expr.v7,
      orE, otherE, isSomeE, boolEq, pGet, pSet, sendsInE, posEpoch, posIdx, posEq, posSender,
      healedByE, leN, maxN, maxOptE, minN, maxAccGet, maxAccSet, validGuessE, optNatEqE, ltOptE,
      receiverOfE, cSafeChE, cSafeInjE, cInTransitE, cMustBeCorrectE, cDeleteE, cCanonE,
      cChallContainsE, cCompContainsE, cCompDeleteE, cCompInsertE, cCompSetE, cLeakE, cTrivialE,
      cTrivialB1E, hdrEqE, hdrCtEqE, optTEqE, cCorrAllowedE, cAuthOKE, privValidUniE,
      prngBucketHsCache, esAbort, esG, esH, esMk, esSetAbort, esSetG, esSetH, cGsWin, cGsB,
      cGsSt, cGsEpoch, cGsIdx, cGsSetWin, cGsSetStP, cGsLeaks, cGsCorrs, cGsChall, cGsComp,
      cGsMaxAcc, cGsMk, cGsTL, cGsTrans, cRecPos, cRecMsg, cRecCt,
      vpId, vpTcurNat, vpTcur, vpΓ, vpRoot, vpVS, vpVR, vpMk, vpSetVS, vpSetVR]))

variable {fs₁ fs₂}

private def castHooksC {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S₀ (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT : Ty S₀}
    (hk₁ : HooksC OO₁ I' γvT svT ssvT rsvT hsT) (hk₂ : HooksC OO₂ I' γvT svT ssvT rsvT hsT) : Prop :=
  (∀ {Γ'} e1 e2 e3 e4 e5 e6 e7,
      CC (hk₁.startSend (Γ' := Γ') e1 e2 e3 e4 e5 e6 e7) =
        hk₂.startSend (CE e1) (CE e2) (CE e3) (CE e4) (CE e5) (CE e6) (CE e7)) ∧
  (∀ {Γ'} e1 e2 e3 e4 e5 e6 e7,
      CC (hk₁.startRecv (Γ' := Γ') e1 e2 e3 e4 e5 e6 e7) =
        hk₂.startRecv (CE e1) (CE e2) (CE e3) (CE e4) (CE e5) (CE e6) (CE e7)) ∧
  (∀ {Γ'} e1 e2 e3 e4 e5 e6 e7 e8,
      CC (hk₁.fsSend (Γ' := Γ') e1 e2 e3 e4 e5 e6 e7 e8) =
        hk₂.fsSend (CE e1) (CE e2) (CE e3) (CE e4) (CE e5) (CE e6) (CE e7) (CE e8)) ∧
  (∀ {Γ'} e1 e2 e3 e4 e5 e6 e7 e8,
      CC (hk₁.fsRecv (Γ' := Γ') e1 e2 e3 e4 e5 e6 e7 e8) =
        hk₂.fsRecv (CE e1) (CE e2) (CE e3) (CE e4) (CE e5) (CE e6) (CE e7) (CE e8)) ∧
  (∀ {Γ'} e1 e2 e3 e4 e5,
      CC (hk₁.commit (Γ' := Γ') e1 e2 e3 e4 e5) =
        hk₂.commit (CE e1) (CE e2) (CE e3) (CE e4) (CE e5)) ∧
  (∀ {Γ'} e1 e2 e3 e4,
      CC (hk₁.reveal (Γ' := Γ') e1 e2 e3 e4) = hk₂.reveal (CE e1) (CE e2) (CE e3) (CE e4))

private def castConfigEC (cfg₁ : ConfigEC OO₁) (cfg₂ : ConfigEC OO₂) : Prop :=
  cfg₁.deliverWin = cfg₂.deliverWin ∧
  (∀ {Γ'} e, CE (cfg₁.injectFullE (Γ' := Γ') e) = cfg₂.injectFullE (CE e)) ∧
  (∀ {Γ'} e, CE (cfg₁.challOKE (Γ' := Γ') e) = cfg₂.challOKE (CE e)) ∧
  (∀ {Γ'} e1 e2 e3 e4,
      CE (cfg₁.challMsgE (Γ' := Γ') e1 e2 e3 e4) =
        cfg₂.challMsgE (CE e1) (CE e2) (CE e3) (CE e4))

section Comps
variable {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
  {I' : Iface (ckaSig KC Γ CCoins T I KR RSt K SS RS M E) (unifSpec + TSpec)}
  {γvT svT ssvT rsvT hsT : Ty (ckaSig KC Γ CCoins T I KR RSt K SS RS M E)}
  {hk₁ : HooksC (ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fs₁.initSender fs₁.initReceiver fs₁.send fs₁.receive eqT eqI eqM eqE lam defaultE)
    I' γvT svT ssvT rsvT hsT}
  {hk₂ : HooksC (ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fs₂.initSender fs₂.initReceiver fs₂.send fs₂.receive eqT eqI eqM eqE lam defaultE)
    I' γvT svT ssvT rsvT hsT}
  {cfg₁ : ConfigEC (ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fs₁.initSender fs₁.initReceiver fs₁.send fs₁.receive eqT eqI eqM eqE lam defaultE)}
  {cfg₂ : ConfigEC (ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fs₂.initSender fs₂.initReceiver fs₂.send fs₂.receive eqT eqI eqM eqE lam defaultE)}

private theorem castC_vSendC (hhk : castHooksC (fs₁ := fs₁) (fs₂ := fs₂) hk₁ hk₂)
    {Γ'} (h ctx p s m pair r) :
    CC (vSendC hk₁ (Γ' := Γ') h ctx p s m pair r) =
      vSendC hk₂ (CE h) (CE ctx) (CE p) (CE s) (CE m) (CE pair) (CE r) := by
  dsimp only [vSendC, vSendStep1C]; simp only [ckaOps, castOpsComp, hhk.1, hhk.2.2.1]; cast_eng
private theorem castC_vRecvC (hhk : castHooksC (fs₁ := fs₁) (fs₂ := fs₂) hk₁ hk₂)
    {Γ'} (h ctx p s c rec_) :
    CC (vRecvC hk₁ (Γ' := Γ') h ctx p s c rec_) =
      vRecvC hk₂ (CE h) (CE ctx) (CE p) (CE s) (CE c) (CE rec_) := by
  dsimp only [vRecvC, vRecvStep1C]; simp only [ckaOps, castOpsComp, hhk.2.1, hhk.2.2.2.1]; cast_eng
private theorem castC_commitEC (hhk : castHooksC (fs₁ := fs₁) (fs₂ := fs₂) hk₁ hk₂)
    (L : ℕ) {Γ'} (es s p old new pos) :
    CC (commitEC hk₁ L (Γ' := Γ') es s p old new pos) =
      commitEC hk₂ L (CE es) (CE s) (CE p) (CE old) (CE new) (CE pos) := by
  dsimp only [commitEC]; simp only [ckaOps, castOpsComp, hhk.2.2.2.2.1]; cast_eng
private theorem castC_deliverEC (hhk : castHooksC (fs₁ := fs₁) (fs₂ := fs₂) hk₁ hk₂)
    (hcfg : castConfigEC (fs₁ := fs₁) (fs₂ := fs₂) cfg₁ cfg₂) (L maxSkip : ℕ) {Γ'} (es arg) :
    CC (deliverEC hk₁ L maxSkip cfg₁ (Γ' := Γ') es arg) =
      deliverEC hk₂ L maxSkip cfg₂ (CE es) (CE arg) := by
  dsimp only [deliverEC]
  simp only [ckaOps, castOpsComp, castC_vRecvC hhk, castC_commitEC hhk, hcfg.1]; cast_eng
private theorem castC_injectEC (hhk : castHooksC (fs₁ := fs₁) (fs₂ := fs₂) hk₁ hk₂)
    (hcfg : castConfigEC (fs₁ := fs₁) (fs₂ := fs₂) cfg₁ cfg₂) (L Δ qep : ℕ) {Γ'} (es arg) :
    CC (injectEC hk₁ L Δ qep cfg₁ (Γ' := Γ') es arg) =
      injectEC hk₂ L Δ qep cfg₂ (CE es) (CE arg) := by
  dsimp only [injectEC]; simp only [ckaOps, castOpsComp, castC_vRecvC hhk, castC_commitEC hhk]
  cast_eng; simp only [hcfg.2.1]; cast_eng
private theorem castC_deliverForgeEC (hhk : castHooksC (fs₁ := fs₁) (fs₂ := fs₂) hk₁ hk₂)
    (hcfg : castConfigEC (fs₁ := fs₁) (fs₂ := fs₂) cfg₁ cfg₂) (L Δ qep : ℕ) {Γ'} (es arg) :
    CC (deliverForgeEC hk₁ L Δ qep cfg₁ (Γ' := Γ') es arg) =
      deliverForgeEC hk₂ L Δ qep cfg₂ (CE es) (CE arg) := by
  dsimp only [deliverForgeEC]; simp only [ckaOps, castOpsComp, castC_vRecvC hhk, castC_commitEC hhk]
  cast_eng; simp only [hcfg.2.1]; cast_eng
private theorem castC_injectECB1 (hhk : castHooksC (fs₁ := fs₁) (fs₂ := fs₂) hk₁ hk₂)
    (hcfg : castConfigEC (fs₁ := fs₁) (fs₂ := fs₂) cfg₁ cfg₂) (L qep tStar : ℕ) {Γ'} (es arg) :
    CC (injectECB1 hk₁ L qep tStar cfg₁ (Γ' := Γ') es arg) =
      injectECB1 hk₂ L qep tStar cfg₂ (CE es) (CE arg) := by
  dsimp only [injectECB1]; simp only [ckaOps, castOpsComp, castC_vRecvC hhk, castC_commitEC hhk]
  cast_eng; simp only [hcfg.2.1]; cast_eng
private theorem castC_deliverForgeECB1 (hhk : castHooksC (fs₁ := fs₁) (fs₂ := fs₂) hk₁ hk₂)
    (hcfg : castConfigEC (fs₁ := fs₁) (fs₂ := fs₂) cfg₁ cfg₂) (L qep tStar : ℕ) {Γ'} (es arg) :
    CC (deliverForgeECB1 hk₁ L qep tStar cfg₁ (Γ' := Γ') es arg) =
      deliverForgeECB1 hk₂ L qep tStar cfg₂ (CE es) (CE arg) := by
  dsimp only [deliverForgeECB1]
  simp only [ckaOps, castOpsComp, castC_vRecvC hhk, castC_commitEC hhk]
  cast_eng; simp only [hcfg.2.1]; cast_eng
private theorem castC_transmitEC (hhk : castHooksC (fs₁ := fs₁) (fs₂ := fs₂) hk₁ hk₂)
    (L Δ qep : ℕ) (π : Policy) {Γ'} (es arg) :
    CC (transmitEC hk₁ L Δ qep π (Γ' := Γ') es arg) =
      transmitEC hk₂ L Δ qep π (CE es) (CE arg) := by
  dsimp only [transmitEC]; simp only [ckaOps, castOpsComp, castC_vSendC hhk]; cast_eng
private theorem castC_challEC (hhk : castHooksC (fs₁ := fs₁) (fs₂ := fs₂) hk₁ hk₂)
    (hcfg : castConfigEC (fs₁ := fs₁) (fs₂ := fs₂) cfg₁ cfg₂)
    (L Δ qep : ℕ) (π : Policy) {Γ'} (es arg) :
    CC (challEC hk₁ L Δ qep cfg₁ π (Γ' := Γ') es arg) =
      challEC hk₂ L Δ qep cfg₂ π (CE es) (CE arg) := by
  dsimp only [challEC]; simp only [ckaOps, castOpsComp, castC_vSendC hhk]
  cast_eng; simp only [hcfg.2.2.1, hcfg.2.2.2]; cast_eng
private theorem castC_corrECShiftedPaper (hhk : castHooksC (fs₁ := fs₁) (fs₂ := fs₂) hk₁ hk₂)
    (L l : ℕ) (π : Policy) {Γ'} (es p) :
    CC (corrECShiftedPaper hk₁ L l π (Γ' := Γ') es p) =
      corrECShiftedPaper hk₂ L l π (CE es) (CE p) := by
  dsimp only [corrECShiftedPaper]; simp only [ckaOps, castOpsComp, hhk.2.2.2.2.2]; cast_eng
private theorem castC_implECDFPaper (hhk : castHooksC (fs₁ := fs₁) (fs₂ := fs₂) hk₁ hk₂)
    (hcfg : castConfigEC (fs₁ := fs₁) (fs₂ := fs₂) cfg₁ cfg₂)
    (L Δ qep maxSkip : ℕ) (π : Policy) {Γ'} (es q) :
    CC (implECDFPaper hk₁ L Δ qep maxSkip cfg₁ π (Γ' := Γ') es q) =
      implECDFPaper hk₂ L Δ qep maxSkip cfg₂ π (CE es) (CE q) := by
  dsimp only [implECDFPaper, implECPaper, corrECPaper]
  simp only [ckaOps, castOpsComp, castC_transmitEC hhk, castC_challEC hhk hcfg,
    castC_deliverEC hhk hcfg, castC_injectEC hhk hcfg, castC_deliverForgeEC hhk hcfg,
    hhk.2.2.2.2.2]
  cast_eng
private theorem castC_implECDFShiftedPaperGen (hhk : castHooksC (fs₁ := fs₁) (fs₂ := fs₂) hk₁ hk₂)
    (hcfg : castConfigEC (fs₁ := fs₁) (fs₂ := fs₂) cfg₁ cfg₂) (b1 : Bool)
    (L l Δ qep maxSkip tStar : ℕ) (π : Policy) {Γ'} (es q) :
    CC (implECDFShiftedPaperGen b1 hk₁ L l Δ qep maxSkip tStar cfg₁ π (Γ' := Γ') es q) =
      implECDFShiftedPaperGen b1 hk₂ L l Δ qep maxSkip tStar cfg₂ π (CE es) (CE q) := by
  cases b1 <;> (
    dsimp only [implECDFShiftedPaperGen, implECShiftedPaperGen, injectECGen, deliverForgeECGen]
    simp only [Bool.false_eq_true, ↓reduceIte, ckaOps, castOpsComp, castC_transmitEC hhk,
      castC_challEC hhk hcfg, castC_deliverEC hhk hcfg, castC_injectEC hhk hcfg,
      castC_injectECB1 hhk hcfg, castC_corrECShiftedPaper hhk, castC_deliverForgeEC hhk hcfg,
      castC_deliverForgeECB1 hhk hcfg]
    cast_eng)

end Comps

local macro "hooks_rfl" : tactic =>
  `(tactic| exact ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl,
    fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩)

variable (fs₁ fs₂)

private theorem castConfigEC_modeCfgEC (mo : Mode) :
    castConfigEC (modeCfgEC OO₁ mo) (modeCfgEC OO₂ mo) := by
  rcases mo with ⟨a, _, _⟩
  cases a <;> exact ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl⟩
private theorem castConfigEC_bucketParPaperAuthCfgEC (Δb : ℕ) (tL : Option ℕ) (par : Bool) :
    castConfigEC (bucketParPaperAuthCfgEC Δb tL par : ConfigEC OO₁)
      (bucketParPaperAuthCfgEC Δb tL par : ConfigEC OO₂) := by
  cases tL <;> exact ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl⟩
private theorem castHooksC_hooksCKAC (B Δcka : ℕ) (mo : Mode) :
    castHooksC (hooksCKAC B Δcka mo : HooksC OO₁ II_cka _ _ _ _ _)
      (hooksCKAC B Δcka mo : HooksC OO₂ II_cka _ _ _ _ _) := by hooks_rfl
private theorem castHooksC_hooksPRNGC (B : ℕ) (mo : Mode) :
    castHooksC (hooksPRNGC B mo : HooksC OO₁ II_prng _ _ _ _ _)
      (hooksPRNGC B mo : HooksC OO₂ II_prng _ _ _ _ _) := by hooks_rfl
private theorem castHooksC_hooksCKAShiftedC (B l tStar : ℕ) :
    castHooksC (hooksCKAShiftedC B l tStar : HooksC OO₁ II_cka _ _ _ _ _)
      (hooksCKAShiftedC B l tStar : HooksC OO₂ II_cka _ _ _ _ _) := by hooks_rfl
private theorem castHooksC_hooksCKABucketParPaperC (B Δcka Δb : ℕ) (tL : Option ℕ) (par : Bool) :
    castHooksC (hooksCKABucketParPaperC B Δcka Δb tL par : HooksC OO₁ II_cka _ _ _ _ _)
      (hooksCKABucketParPaperC B Δcka Δb tL par : HooksC OO₂ II_cka _ _ _ _ _) := by
  cases tL <;> hooks_rfl
private theorem castC_prngBucketRevealSplitC (tL : Option ℕ) (par gMain : Bool)
    {Γ'} (hE ctxE pE vpE) :
    CC (prngBucketRevealSplitC tL par gMain (Γ' := Γ') hE ctxE pE vpE : Comp OO₁ II_prng _ _) =
      (prngBucketRevealSplitC tL par gMain (CE hE) (CE ctxE) (CE pE) (CE vpE) :
        Comp OO₂ II_prng _ _) := by
  cases gMain <;> cases tL <;> rfl
private theorem castHooksC_hooksPRNGBucketSplitPaperC (L B Δb qep : ℕ)
    (tL : Option ℕ) (par gMain : Bool) (t0 : ℕ) :
    castHooksC
      (hooksPRNGBucketSplitPaperC L B Δb qep tL par gMain t0 : HooksC OO₁ II_prng _ _ _ _ _)
      (hooksPRNGBucketSplitPaperC L B Δb qep tL par gMain t0 : HooksC OO₂ II_prng _ _ _ _ _) :=
  ⟨fun _ _ _ _ _ _ _ => by cases tL <;> rfl,
   fun _ _ _ _ _ _ _ => by cases gMain <;> cases tL <;> rfl,
   fun _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
   fun a1 a2 a3 a4 => castC_prngBucketRevealSplitC fs₁ fs₂ tL par gMain a1 a2 a3 a4⟩
private theorem castC_initPRNGBucketHybridEStateC (L Δb : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ)
    {Γ'} (bE) :
    CC (initPRNGBucketHybridEStateC L Δb tL par t (Γ' := Γ') bE : Comp OO₁ II_prng _ _) =
      (initPRNGBucketHybridEStateC L Δb tL par t (CE bE) : Comp OO₂ II_prng _ _) := by
  cases par <;> cases tL <;> rfl
private theorem castC_ckaRevealC {Γ'} (hE ctxE pE vpE) :
    CC (ckaRevealC (Γ' := Γ') hE ctxE pE vpE : Comp OO₁ II_cka _ _) =
      (ckaRevealC (CE hE) (CE ctxE) (CE pE) (CE vpE) : Comp OO₂ II_cka _ _) := rfl
private theorem castE_isHonestHdrPRNGBucketE {Γ'} (hE hdrE) :
    (CE (isHonestHdrPRNGBucketE (Γ' := Γ') hE hdrE : Expr OO₁ Γ' .bool) : Expr OO₂ Γ' .bool) =
      isHonestHdrPRNGBucketE (CE hE) (CE hdrE) := rfl
private theorem castE_prngBucketHsLc {Γ'} (hE) :
    (CE (prngBucketHsLc (O := OO₁) (Γ' := Γ') hE) : Expr OO₂ Γ' _) =
      prngBucketHsLc (O := OO₂) (CE hE) := rfl

private def mkCastRed {ι κ : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S₀ TSpec}
    {G : OracleSpec.{0, 0} κ} {Cd : GameCodec S₀ G} {σ : Ty S₀}
    {i₁ : Comp OO₁ I' [.unit] (.prod .unit σ)} {h₁ : Comp OO₁ I' [σ, Cd.Q] (.prod Cd.R σ)}
    {f₁ : Comp OO₁ I' [σ, .bool] .bool} {i₂ : Comp OO₂ I' [.unit] (.prod .unit σ)}
    {h₂ : Comp OO₂ I' [σ, Cd.Q] (.prod Cd.R σ)} {f₂ : Comp OO₂ I' [σ, .bool] .bool}
    (hI : CC i₁ = i₂) (hH : CC h₁ = h₂) (hF : CC f₁ = f₂) :
    CastRedEqData fs₁ fs₂ ⟨σ, i₁, h₁, f₁⟩ ⟨σ, i₂, h₂, f₂⟩ :=
  ⟨_, _, _, _, _, _, _, rfl, rfl, hI, hH, hF⟩

local notation "CR1" I':max => CostedReduction OO₁ I' _ _ _ _ _ _
local notation "CR2" I':max => CostedReduction OO₂ I' _ _ _ _ _ _

private def cast_redCKAAuthDFPaperProg (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (t : ℕ) :
    CastRedEqData fs₁ fs₂ (redCKAAuthDFPaperProg L B Δcka qep maxSkip tL t : CR1 II_cka)
      (redCKAAuthDFPaperProg L B Δcka qep maxSkip tL t : CR2 II_cka) :=
  mkCastRed fs₁ fs₂ rfl (by rw [castC_implECDFPaper (castHooksC_hooksCKAC fs₁ fs₂ B Δcka _)
    (castConfigEC_modeCfgEC fs₁ fs₂ _)]; rfl) (by cast_eng)

private def cast_redCKAAuthDFShiftedPaperGenProg (L B Δcka qep maxSkip l tStarH tStar : ℕ) :
    CastRedEqData fs₁ fs₂
      (redCKAAuthDFShiftedPaperGenProg L B Δcka qep maxSkip l tStarH tStar : CR1 II_cka)
      (redCKAAuthDFShiftedPaperGenProg L B Δcka qep maxSkip l tStarH tStar : CR2 II_cka) :=
  mkCastRed fs₁ fs₂ rfl (by rw [castC_implECDFShiftedPaperGen
    (castHooksC_hooksCKAShiftedC fs₁ fs₂ B l tStarH)
    (castConfigEC_modeCfgEC fs₁ fs₂ _)]; rfl) (by cast_eng)

private def cast_redPRNGAuthDFPaperProg (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (t : ℕ) :
    CastRedEqData fs₁ fs₂ (redPRNGAuthDFPaperProg L B Δcka qep maxSkip tL t : CR1 II_prng)
      (redPRNGAuthDFPaperProg L B Δcka qep maxSkip tL t : CR2 II_prng) :=
  mkCastRed fs₁ fs₂ rfl (by rw [castC_implECDFPaper (castHooksC_hooksPRNGC fs₁ fs₂ B _)
    (castConfigEC_modeCfgEC fs₁ fs₂ _)]; rfl) (by cast_eng)

private def cast_redPRNGAuthDFShiftedPaperGenProg (L B Δcka qep maxSkip l tStar : ℕ)
    (authH : Bool) : CastRedEqData fs₁ fs₂
      (redPRNGAuthDFShiftedPaperGenProg L B Δcka qep maxSkip l tStar authH : CR1 II_prng)
      (redPRNGAuthDFShiftedPaperGenProg L B Δcka qep maxSkip l tStar authH : CR2 II_prng) :=
  mkCastRed fs₁ fs₂ rfl (by rw [castC_implECDFShiftedPaperGen
    (castHooksC_hooksPRNGC fs₁ fs₂ B _) (castConfigEC_modeCfgEC fs₁ fs₂ _)]; rfl) (by cast_eng)

private def cast_redCKAAuthDFPaperBucketProgGen (L B Δcka Δbucket qep maxSkip : ℕ)
    (tL : Option ℕ) (par : Bool) : CastRedEqData fs₁ fs₂
      (redCKAAuthDFPaperBucketProgGen L B Δcka Δbucket qep maxSkip tL par : CR1 II_cka)
      (redCKAAuthDFPaperBucketProgGen L B Δcka Δbucket qep maxSkip tL par : CR2 II_cka) :=
  mkCastRed fs₁ fs₂ rfl (by
    have hhk : castHooksC
        (hooksCKABucketParPaperC B Δcka Δbucket tL par : HooksC OO₁ II_cka _ _ _ _ _)
        (hooksCKABucketParPaperC B Δcka Δbucket tL par : HooksC OO₂ II_cka _ _ _ _ _) :=
      castHooksC_hooksCKABucketParPaperC fs₁ fs₂ B Δcka Δbucket tL par
    have hcfg : castConfigEC (bucketParPaperAuthCfgEC Δbucket tL par : ConfigEC OO₁)
        (bucketParPaperAuthCfgEC Δbucket tL par : ConfigEC OO₂) :=
      castConfigEC_bucketParPaperAuthCfgEC fs₁ fs₂ Δbucket tL par
    simp only [ckaOps, castOpsComp, castC_vSendC hhk, castC_deliverEC hhk hcfg,
      castC_injectEC hhk hcfg, castC_deliverForgeEC hhk hcfg, castC_ckaRevealC fs₁ fs₂]; cast_eng)
    (by cast_eng)

private def cast_redPRNGAuthDFPaperBucketSplitProgGen (L B Δcka Δbucket qep maxSkip : ℕ)
    (tL : Option ℕ) (par gMain : Bool) (t0 : ℕ) : CastRedEqData fs₁ fs₂
      (redPRNGAuthDFPaperBucketSplitProgGen L B Δcka Δbucket qep maxSkip tL par gMain t0 : CR1 II_prng)
      (redPRNGAuthDFPaperBucketSplitProgGen L B Δcka Δbucket qep maxSkip tL par gMain t0 : CR2 II_prng) :=
  mkCastRed fs₁ fs₂
    (by simp only [ckaOps, castOpsComp, castC_initPRNGBucketHybridEStateC fs₁ fs₂]; cast_eng)
    (by
      have hhk : castHooksC
          (hooksPRNGBucketSplitPaperC L B Δbucket qep tL par gMain t0 : HooksC OO₁ II_prng _ _ _ _ _)
          (hooksPRNGBucketSplitPaperC L B Δbucket qep tL par gMain t0 : HooksC OO₂ II_prng _ _ _ _ _) :=
        castHooksC_hooksPRNGBucketSplitPaperC fs₁ fs₂ L B Δbucket qep tL par gMain t0
      have hcfg : castConfigEC (bucketParPaperAuthCfgEC Δbucket tL par : ConfigEC OO₁)
          (bucketParPaperAuthCfgEC Δbucket tL par : ConfigEC OO₂) :=
        castConfigEC_bucketParPaperAuthCfgEC fs₁ fs₂ Δbucket tL par
      simp only [ckaOps, castOpsComp, castC_vSendC hhk, castC_deliverEC hhk hcfg,
        castC_injectEC hhk hcfg, castC_deliverForgeEC hhk hcfg,
        castC_prngBucketRevealSplitC fs₁ fs₂]; cast_eng
      simp only [castE_isHonestHdrPRNGBucketE fs₁ fs₂]; cast_eng)
    (by cast_eng; simp only [castE_prngBucketHsLc fs₁ fs₂]; cast_eng)

private def cast_dummyPrngDFShallowProg {Pt : Type} [DecidableEq Pt] [SampleableType Pt]
    (ℓ : ℕ) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (idA idB : IdentityKey) (lam : Pt) :
    CastRedEqData (fsAtomicB C ℓ encT (idsOf idA idB) 0)
      (fsAtomicB C ℓ encT (idsOf defaultIdKey defaultIdKey) 0)
      (dummyPrngDFShallowProg Dh encPt C ℓ encT (idsOf idA idB) lam)
      (dummyPrngDFShallowProg Dh encPt C ℓ encT (idsOf defaultIdKey defaultIdKey) lam) :=
  mkCastRed _ _ rfl rfl rfl

end CastSplit
end EngineCast

section SinglePairs

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
  (lam : Pt) (qep q : ℕ)

local notation "DSP" W_:max I_:max R1:max R2:max =>
  DynSinglePair (W := W_) (I := I_) (G := Fig8DFG Pt ℓ) (Cd := fig8SmCodecDF ℓ Pt) idA idB R1 R2
local notation "v1Cl" a:max b:max =>
  v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K a b Dh encPt encT decT lam qep q

omit K decT qep q in
private def pair_pureAux_of_castData {ι : Type} {W : OracleSpec ι}
    {I_tgt : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {I_s : Iface (ckaSig _ _ _ _ _ _ _ _ _ _ _ _) (unifSpec + W)}
    (B0 : ℕ) {sM qM} {R₀ R_id}
    (hc : CastRedEqData (fsAtomicB C ℓ encT (idsOf idA idB) B0)
      (fsAtomicB C ℓ encT (idsOf defaultIdKey defaultIdKey) B0) R_id R₀) :
    DSP W I_tgt
      (guardRed (ℓ < 10 ^ 6)
        (compilePureAuxRed (C₂ := fig8SmCodecDF ℓ Pt)
          (PureAuxBundle.mk (O₁ := fig8CkaOpsShallow ℓ Pt C Dh encPt encT
            (idsOf defaultIdKey defaultIdKey) lam B0) (I₁ := I_s) (I₂ := withAtomicSmp I_tgt)
            (fSortCKA ℓ Pt) (ckaOpMacro ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam B0)
            sM qM)
          (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam) R₀)
        .unit (.inl .none) (.bool false))
      (guardRed (ℓ < 10 ^ 6)
        (compilePureAuxRed (C₂ := fig8SmCodecDF ℓ Pt)
          (PureAuxBundle.mk (O₁ := fig8CkaOpsShallow ℓ Pt C Dh encPt encT
            (idsOf idA idB) lam B0) (I₁ := I_s) (I₂ := withAtomicSmp I_tgt)
            (fSortCKA ℓ Pt) (ckaOpMacro ℓ Pt C Dh encPt encT (idsOf idA idB) lam B0)
            sM qM)
          (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT (idsOf idA idB) lam) R_id)
        .unit (.inl .none) (.bool false)) := by
  rcases hc with ⟨_, _, _, _, _, _, _, rfl, rfl, hI, hH, hF⟩
  have hop := ckaOpMacro_idOf_eq (ℓ := ℓ) C Dh encPt encT (idsOf idA idB)
    (idsOf defaultIdKey defaultIdKey) lam B0
  have hEq : ∀ {Γ t}
      (c₁ : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT (idsOf idA idB) lam B0) I_s Γ t)
      (c₀ : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT
        (idsOf defaultIdKey defaultIdKey) lam B0) I_s Γ t),
      castOpsComp c₁ = c₀ →
      compilePureAuxComp (PureAuxBundle.mk (O₁ := fig8CkaOpsShallow ℓ Pt C Dh encPt encT
        (idsOf idA idB) lam B0) (I₁ := I_s) (I₂ := withAtomicSmp I_tgt)
        (fSortCKA ℓ Pt) (ckaOpMacro ℓ Pt C Dh encPt encT (idsOf idA idB) lam B0) sM qM) c₁ =
      compilePureAuxComp (PureAuxBundle.mk (O₁ := fig8CkaOpsShallow ℓ Pt C Dh encPt encT
        (idsOf defaultIdKey defaultIdKey) lam B0) (I₁ := I_s) (I₂ := withAtomicSmp I_tgt)
        (fSortCKA ℓ Pt) (ckaOpMacro ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam B0)
        sM qM) c₀ := fun c₁ c₀ h => by
    rw [← h]; dsimp only [fig8CkaOpsShallow, ckaSchemeOps, ckaOps]
    exact compilePureAuxComp_castOpsComp _ _ _ _ _ hop c₁
  unfold guardRed; split_ifs
  · dsimp only [compilePureAuxRed]; rw [hEq _ _ hI, hEq _ _ hH, hEq _ _ hF]; exact .splitTail _ _ _ _
  · exact .dummyRet _ _ (by simp [Comp.cost, Expr.cost, Expr.wkClosed])
      (by simp [Comp.cost, Expr.cost, Expr.wkClosed])

local macro "clamped_pair_finish " hRaw:ident qep:ident q:ident : tactic => `(tactic|
  (rw [v1SessionRedsHaltedClamped_eq]; unfold clampSessionCostedReductionFamily
   split_ifs
   · rw [v1SessionRedsHaltedRaw_eq, v1SessionRedsHaltedRaw_eq]; exact $hRaw ($qep + 1)
   · rw [v1SessionRedsHaltedRaw_eq, v1SessionRedsHaltedRaw_eq]
     dsimp only [clampSessionCostedReductions, clampDFRed]; split_ifs
     · exact $hRaw (($q + 4) + 1)
     · exact DynSinglePair.dummyRet _ _ (by simp [Comp.cost, Expr.cost]) (by simp [Comp.cost, Expr.cost])))

/-- `DynSinglePair` for `v1SessionRedsHaltedClamped.B_cka tL t` (`#54`). -/
def dynSinglePair_B_cka (tL : Option ℕ) (t : ℕ) :
    DSP (CkaG Pt) (ckaTargetIface ℓ Pt) ((v1Cl defaultIdKey defaultIdKey).B_cka tL t)
      ((v1Cl idA idB).B_cka tL t) := by
  let B0 := (q + 1) * (maxForwardJumps + 1)
  have hRaw : ∀ qep', DSP (CkaG Pt) (ckaTargetIface ℓ Pt)
      (redCKAAuthDFCasePaperAtomicProg (Pt := Pt) Dh encPt C ℓ encT (idsOf defaultIdKey defaultIdKey) lam qep' q tL t)
      (redCKAAuthDFCasePaperAtomicProg (Pt := Pt) Dh encPt C ℓ encT (idsOf idA idB) lam qep' q tL t) := fun qep' => by
    unfold redCKAAuthDFCasePaperAtomicProg; dsimp only []; split_ifs
    · exact pair_pureAux_of_castData C idA idB Dh encPt encT lam B0
        (cast_redCKAAuthDFShiftedPaperGenProg _ _ (q + 1) B0 0 qep' maxForwardJumps (t - 1) 0 t)
    · exact pair_pureAux_of_castData C idA idB Dh encPt encT lam B0
        (cast_redCKAAuthDFShiftedPaperGenProg _ _ (q + 1) B0 1 qep' maxForwardJumps (t - 2) t t)
    · exact pair_pureAux_of_castData C idA idB Dh encPt encT lam B0
        (cast_redCKAAuthDFPaperProg _ _ (q + 1) B0 1 qep' maxForwardJumps tL t)
  clamped_pair_finish hRaw qep q

/-- `DynSinglePair` for `v1SessionRedsHaltedClamped.B_prng tL t` (`#55`). -/
def dynSinglePair_B_prng (tL : Option ℕ) (t : ℕ) :
    DSP (PrngG Pt) (prngTargetIface ℓ Pt) ((v1Cl defaultIdKey defaultIdKey).B_prng tL t)
      ((v1Cl idA idB).B_prng tL t) := by
  let B0 := (q + 1) * (maxForwardJumps + 1)
  have hRaw : ∀ qep', DSP (PrngG Pt) (prngTargetIface ℓ Pt)
      (redPRNGAuthDFCasePaperAtomicProg (Pt := Pt) Dh encPt C ℓ encT (idsOf defaultIdKey defaultIdKey) lam qep' q tL t)
      (redPRNGAuthDFCasePaperAtomicProg (Pt := Pt) Dh encPt C ℓ encT (idsOf idA idB) lam qep' q tL t) := fun qep' => by
    unfold redPRNGAuthDFCasePaperAtomicProg; dsimp only []; split_ifs
    · exact pair_pureAux_of_castData C idA idB Dh encPt encT lam B0
        (cast_redPRNGAuthDFShiftedPaperGenProg _ _ (q + 1) B0 0 qep' maxForwardJumps (t - 1) t false)
    · exact pair_pureAux_of_castData C idA idB Dh encPt encT lam B0
        (cast_redPRNGAuthDFShiftedPaperGenProg _ _ (q + 1) B0 1 qep' maxForwardJumps (t - 2) t true)
    · exact pair_pureAux_of_castData C idA idB Dh encPt encT lam B0
        (cast_redPRNGAuthDFPaperProg _ _ (q + 1) B0 1 qep' maxForwardJumps tL t)
  clamped_pair_finish hRaw qep q

/-- `DynSinglePair` for `v1SessionRedsHaltedClamped.B_cka_u tL par` (`#57`). -/
def dynSinglePair_B_cka_u (tL : Option ℕ) (par : Bool) :
    DSP (CkaG Pt) (ckaTargetIface ℓ Pt) ((v1Cl defaultIdKey defaultIdKey).B_cka_u tL par)
      ((v1Cl idA idB).B_cka_u tL par) := by
  let B0 := (q + 1) * (maxForwardJumps + 1)
  have hRaw : ∀ qep', DSP (CkaG Pt) (ckaTargetIface ℓ Pt)
      (redCKAAuthDFPaperBucketAtomicProg (Pt := Pt) Dh encPt C ℓ encT (idsOf defaultIdKey defaultIdKey) lam qep' q tL par)
      (redCKAAuthDFPaperBucketAtomicProg (Pt := Pt) Dh encPt C ℓ encT (idsOf idA idB) lam qep' q tL par) := fun qep' =>
    pair_pureAux_of_castData C idA idB Dh encPt encT lam B0
      (cast_redCKAAuthDFPaperBucketProgGen _ _ (q + 1) B0 1 (3 + 1) qep' maxForwardJumps tL par)
  clamped_pair_finish hRaw qep q

/-- `DynSinglePair` for `v1SessionRedsHaltedClamped.B_prng_u tL par t` (`#58`). -/
def dynSinglePair_B_prng_u (tL : Option ℕ) (par : Bool) (t : ℕ) :
    DSP (PrngG Pt) (prngTargetIface ℓ Pt) ((v1Cl defaultIdKey defaultIdKey).B_prng_u tL par t)
      ((v1Cl idA idB).B_prng_u tL par t) := by
  let B0 := (q + 1) * (maxForwardJumps + 1)
  have hRaw : ∀ qep', DSP (PrngG Pt) (prngTargetIface ℓ Pt)
      (redPRNGAuthDFPaperBucketHybridAtomicProg (Pt := Pt) Dh encPt C ℓ encT (idsOf defaultIdKey defaultIdKey) lam qep' q tL par t)
      (redPRNGAuthDFPaperBucketHybridAtomicProg (Pt := Pt) Dh encPt C ℓ encT (idsOf idA idB) lam qep' q tL par t) := fun qep' => by
    unfold redPRNGAuthDFPaperBucketHybridAtomicProg; dsimp only []; split_ifs
    · exact pair_pureAux_of_castData C idA idB Dh encPt encT lam B0
        (cast_redPRNGAuthDFPaperBucketSplitProgGen _ _ (q + 1) B0 1 (3 + 1) qep' maxForwardJumps tL par false t)
    · exact pair_pureAux_of_castData C idA idB Dh encPt encT lam B0
        (cast_redPRNGAuthDFPaperBucketSplitProgGen _ _ (q + 1) B0 1 (3 + 1) qep' maxForwardJumps tL par true (t - 1))
    · unfold dummyPrngStage2AtomicProg
      exact pair_pureAux_of_castData C idA idB Dh encPt encT lam 0
        (cast_dummyPrngDFShallowProg ℓ C Dh encPt encT idA idB lam)
  clamped_pair_finish hRaw qep q

end SinglePairs

/-! ## §2. Syntactic `totalQueries`, Semantic `.eval` `qOut`, & Lifted `wOpSamp` -/

theorem comp_queries_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (wTag : I.Tag → ℕ) (wSamp : I.smp.Samp → ℕ) :
    ∀ {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S}
      (cm : Comp O I Γ t),
      (cm.renameM ξ).queries wTag wSamp = cm.queries wTag wSamp := by
  intro Γ Δ ξ t cm
  induction cm generalizing Δ <;> simp only [Comp.renameM, Comp.queries, *]

theorem dynFig8SingleRed_totalQueries_eq {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} {ι κ : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction O I G Cd .unit aIn aOut out) (wTag : I.Tag → ℕ)
    (wSamp : I.smp.Samp → ℕ) (qF : ℕ) :
    (dynFig8SingleRed R₀).totalQueries wTag wSamp qF =
      R₀.totalQueries wTag wSamp qF := by
  have hq : ∀ {t : Ty (atomicSig ℓ Pt)} (c : Comp O I [.unit] t),
      (dynPureAuxInit c).queries wTag wSamp = c.queries wTag wSamp := by
    intro t c; cases c with
    | bind c₁ _ =>
      cases c₁ with
      | ret _ =>
          dsimp only [dynPureAuxInit]; unfold dynPureAuxBind
          split <;> simp only [Comp.queries, comp_queries_renameM, Nat.zero_add]
      | _ => simp only [dynPureAuxInit, Comp.queries, comp_queries_renameM, Nat.zero_add]
    | _ => simp only [dynPureAuxInit, Comp.queries, comp_queries_renameM, Nat.zero_add]
  dsimp only [dynFig8SingleRed, mkInitOnlyDynRed, CostedReduction.totalQueries]
  rw [hq]

private theorem ratchetCostBudgetN_ge_linear (q qep : ℕ) :
    10 * q + 20 ≤ ratchetCostBudgetN q qep := by
  unfold ratchetCostBudgetN
  have h1 : q + 1 ≤ (q + 1) ^ 2 := Nat.le_self_pow (by decide) _
  have h2 : 1 ≤ maxForwardJumps + (Nat.log 2 qep + 1) := by omega
  have h3 := Nat.mul_le_mul (Nat.mul_le_mul_left (2 ^ 12) h1) h2; omega

private theorem df0_of_isQueryBoundP {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ℓ q : ℕ} {Z : Fig8AdvDF Pt ℓ}
    (hZ : IsQueryBoundP Z (fun qy => qy.isRight = true) q) :
    (qbClasses Pt ℓ 0 q).df Z :=
  hZ.of_imp fun qy hqy => by rcases qy with _ | _ <;> simp at hqy ⊢

section QueryAndWOpSampBounds

variable {ℓ qep q : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
  (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

local notation "v1Bnd" =>
  v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT
    decT lam qep q
local notation "WOpLe" W:max I:max R:max =>
  CostedReduction.totalQueries (liftRed (withAtomicSmp I)
    (TEmbed.mid (sessPrimSpec ℓ Pt) W)
    (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
    (fig8ToSessOps K decT R))
      (wOpSamp (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I))
      (fun _ => 0) q ≤ ratchetCostBudgetN q (qep + 1)

theorem dynChallSimDF_totalQueries_game_le :
    (dynChallSimDF (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q).totalQueries
      (fun _ => 1) (fun _ => 0) q ≤ q := by
  rw [dynChallSimDF, dynFig8SingleRed_totalQueries_eq]; exact v1Bnd.2.2.2.2.2.2.2.1.2.2.1

theorem dynBCka2_totalQueries_game_le (t : ℕ) (ht : t ∈ Finset.Ico 2 (qep + 1 + 2)) :
    (dynBCka (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q (some (t - 2)) t).totalQueries
      (fun _ => 1) (fun _ => 0) q ≤ 2 + 2 * q := by
  rw [dynBCka, dynFig8SingleRed_totalQueries_eq]; exact (v1Bnd.2.2.2.2.2.2.2.2.1 t ht).1.2.2.1

theorem dynBCka3_totalQueries_game_le (t : ℕ) (ht : t ∈ Finset.Ico 3 (qep + 1 + 2)) :
    (dynBCka (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q (some (t - 3)) t).totalQueries
      (fun _ => 1) (fun _ => 0) q ≤ 2 + 2 * q := by
  rw [dynBCka, dynFig8SingleRed_totalQueries_eq]; exact (v1Bnd.2.2.2.2.2.2.2.2.2.1 t ht).1.2.2.1

theorem dynBCkaU_totalQueries_game_le (tL : Option ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 1 + 1)) (par : Bool) :
    (dynBCkaU (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL par).totalQueries
      (fun _ => 1) (fun _ => 0) q ≤ 2 + 2 * q := by
  rw [dynBCkaU, dynFig8SingleRed_totalQueries_eq]
  exact (v1Bnd.2.2.2.2.2.2.2.2.2.2.1 tL htL par).1.2.2.1

private theorem wOpSamp_of_pair {ι : Type} {W : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {R₀}
    (hp : DynSinglePair (W := W) (I := I) (G := Fig8DFG Pt ℓ) (Cd := fig8SmCodecDF ℓ Pt)
      defaultIdKey defaultIdKey R₀ R₀)
    (hc : R₀.totalCost q ≤ CryptoVerification.LibsignalSession.ratchetCostBudget q (qep + 1)) :
    WOpLe W I (dynFig8SingleRed R₀) :=
  hp.wOpSamp_le K decT hc (ratchetCostBudgetN_ge_linear q (qep + 1))

theorem dynChallSimDF_wOpSamp_le :
    WOpLe (Fig8DFG Pt ℓ) (fig8SmIfaceDF ℓ Pt)
      (dynChallSimDF (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q) :=
  wOpSamp_of_pair C K Dh encPt encT decT lam
    (dynSinglePair_challSimDF C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q)
    v1Bnd.2.2.2.2.2.2.2.1.1

theorem dynBCka2_wOpSamp_le (t : ℕ) (ht : t ∈ Finset.Ico 2 (qep + 1 + 2)) :
    WOpLe (CkaG Pt) (ckaTargetIface ℓ Pt)
      (dynBCka (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q (some (t - 2)) t) :=
  wOpSamp_of_pair C K Dh encPt encT decT lam
    (dynSinglePair_B_cka C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q (some (t - 2)) t)
    (v1Bnd.2.2.2.2.2.2.2.2.1 t ht).1.1

theorem dynBCka3_wOpSamp_le (t : ℕ) (ht : t ∈ Finset.Ico 3 (qep + 1 + 2)) :
    WOpLe (CkaG Pt) (ckaTargetIface ℓ Pt)
      (dynBCka (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q (some (t - 3)) t) :=
  wOpSamp_of_pair C K Dh encPt encT decT lam
    (dynSinglePair_B_cka C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q (some (t - 3)) t)
    (v1Bnd.2.2.2.2.2.2.2.2.2.1 t ht).1.1

theorem dynBPrng2_wOpSamp_le (t : ℕ) (ht : t ∈ Finset.Ico 2 (qep + 1 + 2)) :
    WOpLe (PrngG Pt) (prngTargetIface ℓ Pt)
      (dynBPrng (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q (some (t - 2)) t) :=
  wOpSamp_of_pair C K Dh encPt encT decT lam
    (dynSinglePair_B_prng C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q (some (t - 2)) t)
    (v1Bnd.2.2.2.2.2.2.2.2.1 t ht).2.1.1

theorem dynBPrng3_wOpSamp_le (t : ℕ) (ht : t ∈ Finset.Ico 3 (qep + 1 + 2)) :
    WOpLe (PrngG Pt) (prngTargetIface ℓ Pt)
      (dynBPrng (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q (some (t - 3)) t) :=
  wOpSamp_of_pair C K Dh encPt encT decT lam
    (dynSinglePair_B_prng C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q (some (t - 3)) t)
    (v1Bnd.2.2.2.2.2.2.2.2.2.1 t ht).2.1.1

theorem dynBCkaU_wOpSamp_le (tL : Option ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 1 + 1)) (par : Bool) :
    WOpLe (CkaG Pt) (ckaTargetIface ℓ Pt)
      (dynBCkaU (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL par) :=
  wOpSamp_of_pair C K Dh encPt encT decT lam
    (dynSinglePair_B_cka_u C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q tL par)
    (v1Bnd.2.2.2.2.2.2.2.2.2.2.1 tL htL par).1.1

theorem dynBPrngU_wOpSamp_le (tL : Option ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 1 + 1)) (par : Bool)
    (t : ℕ) (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 1 + 2)) :
    WOpLe (PrngG Pt) (prngTargetIface ℓ Pt)
      (dynBPrngU (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL par t) :=
  wOpSamp_of_pair C K Dh encPt encT decT lam
    (dynSinglePair_B_prng_u C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q tL par t)
    ((v1Bnd.2.2.2.2.2.2.2.2.2.2.1 tL htL par).2 t ht).1.1

end QueryAndWOpSampBounds

section PrngEvalQOut

variable {ℓ qep q : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
  (lam : Pt)

set_option quotPrecheck false in
local notation "PrngQOut" R:max X:max =>
  IsQueryBoundP (CostedReduction.eval R (fun _ => X) ((idA, idB), ()))
    (fun qy => qy.isRight = true) (min (2 + 2 * q) (q + 3))

private theorem prng_eval_qOut_of
    {R_dyn : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (prngTargetIface ℓ Pt)) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt)
      (dynInTy .unit) .unit .bool .bool}
    {R_cl : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (prngTargetIface ℓ Pt)) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt)
      .unit .unit .bool .bool} {X : Fig8AdvDF Pt ℓ}
    (hEv : R_dyn.eval (fun _ => X) ((idA, idB), ()) = R_cl.eval (fun _ => X) ())
    (hQb : IsQueryBoundP ((fig8ToSessOps K decT R_cl).eval (fun _ => X) ())
      (fun qy => qy.isRight = true) (min (2 + 2 * q) (q + 3))) : PrngQOut R_dyn X := by
  rw [hEv]; rwa [fig8ToSessOps_eval] at hQb

theorem dynBPrng2_eval_qOut (t : ℕ) (ht : t ∈ Finset.Ico 2 (qep + 1 + 2))
    (X : Fig8AdvDF Pt ℓ) (hX : IsQueryBoundP X (fun qy => qy.isRight = true) q) :
    PrngQOut (dynBPrng (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q (some (t - 2)) t) X :=
  prng_eval_qOut_of C K idA idB Dh encPt encT decT lam
    (dynBPrng_eval ℓ C K idA idB Dh encPt encT decT lam qep q (some (t - 2)) t (fun _ => X))
    ((outerDFQOutBounds_clamped (Pt := Pt) ℓ 0 C K idA idB Dh encPt encT decT lam qep q).B_prng2
      t ht X (df0_of_isQueryBoundP hX))

theorem dynBPrng3_eval_qOut (t : ℕ) (ht : t ∈ Finset.Ico 3 (qep + 1 + 2))
    (X : Fig8AdvDF Pt ℓ) (hX : IsQueryBoundP X (fun qy => qy.isRight = true) q) :
    PrngQOut (dynBPrng (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q (some (t - 3)) t) X :=
  prng_eval_qOut_of C K idA idB Dh encPt encT decT lam
    (dynBPrng_eval ℓ C K idA idB Dh encPt encT decT lam qep q (some (t - 3)) t (fun _ => X))
    ((outerDFQOutBounds_clamped (Pt := Pt) ℓ 0 C K idA idB Dh encPt encT decT lam qep q).B_prng3
      t ht X (df0_of_isQueryBoundP hX))

theorem dynBPrngU_eval_qOut (tL : Option ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 1 + 1)) (par : Bool)
    (t : ℕ) (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 1 + 2))
    (X : Fig8AdvDF Pt ℓ) (hX : IsQueryBoundP X (fun qy => qy.isRight = true) q) :
    PrngQOut (dynBPrngU (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL par t) X :=
  prng_eval_qOut_of C K idA idB Dh encPt encT decT lam
    (dynBPrngU_eval ℓ C K idA idB Dh encPt encT decT lam qep q tL par t (fun _ => X))
    ((outerDFQOutBounds_clamped (Pt := Pt) ℓ 0 C K idA idB Dh encPt encT decT lam qep q).B_prng_u
      tL htL par t ht X (df0_of_isQueryBoundP hX))

end PrngEvalQOut

/-! ## §3. Shared Abstract `NatCodecHolesRB`, `DynSinglePair` Init Transfer, & 6-Tuples -/

/-- `Fig8DFROutBound` and `Fig8ROutBound` coincide identically. -/
theorem fig8DFROutBound_iff_fig8ROutBound {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {w n q : ℕ} (r : (fig8SmCodecDF ℓ Pt).R.denote) :
    Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q r ↔
      Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q r := by
  rcases r with ct? | (rr? | st?) <;> exact Iff.rfl

section AbstractNatCodec

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}

local notation "sBase" => sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
local notation "sReFn" hw0:max => sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
local notation "J_re" hw0:max => reSampI sBase (sReFn hw0)
local notation "E_s" => sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
local notation "EC_re" hw0:max qc:max => reSampEC (sReFn hw0) (sessBaseExtCodeC w hw0 qc)
set_option quotPrecheck false in
local notation "qDF" => (fig8SmCodecDF ℓ Pt).qenc

/-- **Shared `NatCodecHolesRB` + 6-tuple assembly from an abstract `R_re`**, reused by
both `OuterDFDynSingleHoles` and `OuterDFDynFsHoles`. -/
theorem natCodecHolesRB_df_of_abstract_R_re [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)] (hWin : RAMWordWindow w)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hI : WireBij W I) {n q tD tS FB HB dst xI xS xF Δ qFuel : ℕ}
    {Ans : AnsPred (J_re (pos_of_ramWordWindow hWin))} (qc : QueryCode sBase)
    {Q_in : (Fig8DFG Pt ℓ).Domain → Prop} (idA idB : IdentityKey)
    (R_re : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (J_re (pos_of_ramWordWindow hWin)) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt)
      (dynInTy .unit) .unit .bool .bool)
    (Reach_dyn : ℕ → R_re.σ.denote → Prop)
    (hGen : let hw0 := pos_of_ramWordWindow hWin
      let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
      @RedGenOK1 _ _ _ _ (J_re hw0) _ _ _ _ _ _ _ BR.domCodec BR.pairCodec 35 w
        RAMMacros.none (aEnc ℓ Pt) Ans E_s (EC_re hw0 qc) R_re)
    (hQin : ∀ t, Q_in t → natFieldsFit w (fig8SmCodecDF ℓ Pt).Q qDF t ∧
      (BitCodec.encode t).length ≤ sessQueryMaxF8 ℓ n)
    (hQMaxFit : Fits w (sessQueryMaxF8 ℓ n)) (htD : dfStepTD ℓ w n ≤ tD)
    (htS_min : 142 ≤ tS) (htS : 0 < qFuel → dfStepTS ℓ w n q ≤ tS)
    (hLayI : LayoutOK FB HB dst (compReq E_s (EC_re (pos_of_ramWordWindow hWin) qc) R_re.init))
    (hLayS : LayoutOK FB HB dst (compReq E_s (EC_re (pos_of_ramWordWindow hWin) qc) R_re.handle))
    (hLayF : LayoutOK FB HB dst (compReq E_s (EC_re (pos_of_ramWordWindow hWin) qc) R_re.finish))
    (hHBq : sessQueryMaxF8 ℓ n + 4 ≤ HB)
    (hWidth : Fits w (Hmax HB Δ qFuel + tS))
    (hΔI : tD + (35 * R_re.init.cost + xI) ≤ Δ)
    (hΔS : tD + (35 * R_re.handle.cost + xS) ≤ Δ)
    (hΔF : tD + (35 * R_re.finish.cost + xF) ≤ Δ)
    (hXInit : ∃ XI, CompXB Ans E_s (EC_re (pos_of_ramWordWindow hWin) qc) R_re.init XI ∧
      XI (.cons ((idA, idB), ()) .nil) ≤ xI)
    (hXStep : ∃ XS, CompXB Ans E_s (EC_re (pos_of_ramWordWindow hWin) qc) R_re.handle XS ∧
      ∀ k tq s, k < qFuel → Q_in tq → Reach_dyn (k + 1) s →
        XS (.cons s (.cons (qDF tq) .nil)) ≤ xS)
    (hXFin : ∃ XF, CompXB Ans E_s (EC_re (pos_of_ramWordWindow hWin) qc) R_re.finish XF ∧
      ∀ k s b, k ≤ qFuel → Reach_dyn k s → XF (.cons s (.cons b .nil)) ≤ xF)
    (hFitsInit : compFitsW w (aEnc ℓ Pt) Ans R_re.init (.cons ((idA, idB), ()) .nil))
    (hFitsStepFree : ∀ k tq s, k < qFuel → Q_in tq → Reach_dyn (k + 1) s →
      compFitsW w (aEnc ℓ Pt) Ans R_re.handle (.cons s (.cons (qDF tq) .nil)))
    (hFitsFinFree : ∀ k s b, k ≤ qFuel → Reach_dyn k s →
      compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil)))
    (hOutDF : ∀ k tq s, k < qFuel → Q_in tq → Reach_dyn (k + 1) s →
      ∀ v ∈ gsupp _ Ans (wireEval R_re.handle (.cons s (.cons (qDF tq) .nil))),
        Fig8DFRMatch tq v.1 ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1)
    (hReachInit : ∀ v ∈ gsupp _ Ans
      (wireEval R_re.init (.cons ((idA, idB), ()) .nil)), Reach_dyn qFuel v.2)
    (hReachStep : ∀ k s, k < qFuel → Reach_dyn (k + 1) s → ∀ tq, Q_in tq →
      ∀ v ∈ gsupp _ Ans (wireEval R_re.handle (.cons s (.cons (qDF tq) .nil))),
        Reach_dyn k v.2) :
    let hw0 := pos_of_ramWordWindow hWin
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    let cc := dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS
    @NatCodecHolesRB _ _ _ _ (J_re hw0) _ _ _ _ _ _ _ BR.domCodec BR.pairCodec
      35 w RAMMacros.none (aEnc ℓ Pt) Ans Q_in E_s (EC_re hw0 qc) R_re cc FB HB dst xI xS xF Δ
      ((advWire ℓ Pt W (gameOf (Fig8DFG Pt ℓ))
        ((defaultIdKey, defaultIdKey), ()) ()).withBridge (wireBridgeT (J_re hw0)))
      Reach_dyn ((idA, idB), ()) qFuel := by
  intro hw0 BR cc; let _ := BR.domCodec; let _ := BR.pairCodec
  obtain ⟨XI, hXI, hbI⟩ := hXInit; obtain ⟨XS, hXS, hbS⟩ := hXStep
  obtain ⟨XF, hXF, hbF⟩ := hXFin
  have htD_ge : w + 2 ^ 19 ≤ tD := by dsimp only [dfStepTD, sessQueryMaxF8] at htD; omega
  have hHB20 : 2 ^ 20 ≤ HB := by dsimp only [sessQueryMaxF8] at hHBq; omega
  refine
    { hw0 := hw0, extOK := sessInlineExtCode_extOKOn_false (compMFTbl ℓ Pt w) (by decide),
      gen := fun _ _ => hGen, xInit := ⟨XI, hXI, hbI⟩,
      xStep := ⟨XS, hXS, fun k tq _ s hk htq _ hR => hbS k tq s hk htq hR⟩,
      xFin := ⟨XF, hXF, fun k _ s b hk _ hR => hbF k s b hk hR⟩,
      layInit := hLayI, layStep := hLayS, layFin := hLayF, width := hWidth,
      ΔInit := hΔI, ΔStep := hΔS, ΔFin := hΔF, fitsInit := hFitsInit,
      fitsStep := fun k tq _ s hk htq _ hR => hFitsStepFree k tq s hk htq hR,
      fitsFin := fun k _ s b hk _ hR => hFitsFinFree k s b hk hR,
      reachInit := hReachInit, reachStep := hReachStep,
      desInit := ?_, desStep := ?_, desFin := ?_, serInit := ?_, serStep := ?_, serFin := ?_ }
  · refine ⟨fun bs v => bs = BitCodec.encode v,
      phaseDesCode_dynInUnit_desOK (spec := wireSpec (J_re hw0)) hw0 hWin.1 hPt RAMMacros.none
        (compilePhase w E_s (EC_re hw0 qc)
          (nativeRC E_s (EC_re hw0 qc) R_re cc FB HB dst xI xS xF).init R_re.init)
        1 HB tD htD_ge (blockAt_initN_des w E_s (EC_re hw0 qc) R_re cc FB HB dst xI xS xF),
      rfl, ?_⟩
    have hlen : (BitCodec.encode ((idA, idB), ())).length = 512 := by
      rw [encode_prod_len, encode_prod_len, encode_idKey_length, encode_idKey_length, encode_unit_length]
    have hpk := packBits_length_le hw0 (BitCodec.encode ((idA, idB), ())); rw [hlen] at hpk
    have hdiv : 512 / w ≤ 8 := Nat.div_le_of_le_mul (by have := hWin.1; omega)
    exact ⟨by unfold Fits; simp only [advWire, nativeWire, TransducerWireSpec.withBridge, hlen]
              exact lt_of_lt_of_le (by decide : 512 < 2 ^ 64)
                (Nat.pow_le_pow_right (by decide) hWin.1),
           by simp only [advWire, nativeWire, TransducerWireSpec.withBridge]; omega⟩
  · refine ⟨fun bs vR => ∃ tq : (Fig8DFG Pt ℓ).Domain,
        Q_in tq ∧ bs = BitCodec.encode tq ∧ vR = qDF tq,
      fig8SmDFCodecCode_step_desOK_tight (spec := wireSpec (J_re hw0)) hw0 hPt RAMMacros.none
        (compilePhase w E_s (EC_re hw0 qc)
          (nativeRC E_s (EC_re hw0 qc) R_re cc FB HB dst xI xS xF).step R_re.handle)
        0 HB tD tS Q_in (fun tq htq => by
          obtain ⟨hnf, hlen⟩ := hQin tq htq; have hm := Nat.mul_le_mul_left 67 hlen
          dsimp only [dfStepTD] at htD; exact ⟨hnf, lt_of_le_of_lt hlen hQMaxFit, by omega⟩)
        (by omega) (blockAt_stepN_des w E_s (EC_re hw0 qc) R_re cc FB HB dst xI xS xF),
      fun tq htq => by
        obtain ⟨_, hlen⟩ := hQin tq htq
        have hpk := packBits_length_le hw0 (BitCodec.encode tq)
        refine ⟨⟨tq, htq, rfl, rfl⟩, ?_, ?_⟩
        · unfold Fits
          simp only [advWire, gameOf, nativeGameCodecR, nativeGameCodec,
            TransducerWireSpec.withBridge]
          exact lt_of_le_of_lt hlen hQMaxFit
        · simp only [advWire, gameOf, nativeGameCodecR, nativeGameCodec,
            TransducerWireSpec.withBridge]; omega⟩
  · refine ⟨fun bs v => bs = BitCodec.encode v,
      phaseDesCode_bool_desOK (spec := wireSpec (J_re hw0)) hw0 hPt RAMMacros.none
        (compilePhase w E_s (EC_re hw0 qc)
          (nativeRC E_s (EC_re hw0 qc) R_re cc FB HB dst xI xS xF).fin R_re.finish)
        0 HB tD (by omega) (blockAt_finN_des w E_s (EC_re hw0 qc) R_re cc FB HB dst xI xS xF),
      fun b => ⟨rfl, by
        have hpk := packBits_length_le hw0 (BitCodec.encode b); rw [encode_bool_length] at hpk
        have h2w : 2 ≤ 2 ^ w := Nat.le_trans (by decide : 2 ^ 1 ≤ 2 ^ 64)
          (Nat.pow_le_pow_right (by decide) hWin.1)
        exact ⟨by unfold Fits; simp only [advWire, nativeWire,
                    TransducerWireSpec.withBridge, encode_bool_length]; omega,
               by simp only [advWire, nativeWire, TransducerWireSpec.withBridge]; omega⟩⟩⟩
  · exact ⟨fun bs v => bs = BitCodec.encode v,
      fig8SmSer_unit_serNatOKP (spec := wireSpec (J_re hw0)) (tS := tS) hw0 (by omega)
        (blockAt_initN_ser w E_s (EC_re hw0 qc) R_re cc FB HB dst xI xS xF
          ((hGen.init hXI).1 [1] dst (1 + cc.desLen (dynInTy .unit) + 5))),
      fun _ r _ => by cases r; rfl⟩
  · intro k tq s hk htq hR
    exact ⟨fun r => Fig8DFRMatch tq r ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q r,
      fun bs r => bs = (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits r,
      fun v hv => hOutDF k tq s hk htq hR v hv,
      fig8SmRSerCode_serNatOKP_outBound (spec := wireSpec (J_re hw0)) hw0
        (fun _ h => h.2) (htS (by omega))
        (blockAt_stepN_ser w E_s (EC_re hw0 qc) R_re cc FB HB dst xI xS xF
          ((hGen.handle hXS).1 [0, 1] dst (cc.desLen (fig8SmCodecDF ℓ Pt).Q + 5))),
      fun _ v hv hbs => hbs ▸ fig8SmDFR_decR_eq_rdec hLawfulPt w tq v.1
        (hOutDF k tq s hk htq hR v hv).1⟩
  · intro _ _ _ _ _
    exact ⟨fun _ => True, fun bs v => bs = BitCodec.encode v, fun _ _ => trivial,
      fig8SmSer_bool_serNatOKP (spec := wireSpec (J_re hw0)) (tS := tS) hw0 htS_min
        (blockAt_finN_ser w E_s (EC_re hw0 qc) R_re cc FB HB dst xI xS xF
          ((hGen.finish hXF).1 [0, 1] dst (cc.desLen .bool + 5))),
      fun _ v _ hbs => hbs ▸ nativeWire_decodeOut_eq lawfulBitCodec_bool false v⟩

/-- **Zero-walk `DFSimPkg → NatCodecHolesRB + outMatch + InvN-free step/fin`
assembly for `dynFig8SingleRed R_def`**. -/
theorem dynDFSimPkg_to_natCodecHolesRB_with_outMatch [Inhabited Pt]
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] [OracleRangeCodec W]
    (hI : WireBij W I) {n q tD tS FB HB dst xI xS xF Δ qFuel : ℕ}
    {Ans : AnsPred (J_re (by omega))} {qc : QueryCode sBase}
    {Q_in : (Fig8DFG Pt ℓ).Domain → Prop} (idA idB : IdentityKey)
    (R_def R_id : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp I) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool)
    (hpPair : DynSinglePair idA idB R_def R_id)
    (pkg : DFSimPkg C K Dh encPt encT decT lam I w (by omega) n q Ans qc Q_in qFuel xI xS xF R_id)
    (_hxI3 : 3 ≤ xI)
    (hGen : let hw0 : 0 < w := by omega
      let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
      @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ (J_re hw0)
        _ _ _ _ _ _ _ BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt) Ans
        E_s (EC_re hw0 qc)
        (reSampR (sReFn hw0) (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
          (fig8ToSessOps K decT (dynFig8SingleRed R_def)))))
    (hQin : ∀ t, Q_in t → natFieldsFit w (fig8SmCodecDF ℓ Pt).Q qDF t ∧
      (BitCodec.encode t).length ≤ sessQueryMaxF8 ℓ n)
    (hQMaxFit : Fits w (sessQueryMaxF8 ℓ n)) (htD : dfStepTD ℓ w n ≤ tD)
    (htS_min : 142 ≤ tS) (htS : 0 < qFuel → dfStepTS ℓ w n q ≤ tS)
    (hLay : let hw0 : 0 < w := by omega
      let R_re := reSampR (sReFn hw0) (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT (dynFig8SingleRed R_def)))
      LayoutOK FB HB dst (compReq E_s (EC_re hw0 qc) R_re.init) ∧
      LayoutOK FB HB dst (compReq E_s (EC_re hw0 qc) R_re.handle) ∧
      LayoutOK FB HB dst (compReq E_s (EC_re hw0 qc) R_re.finish) ∧
      sessQueryMaxF8 ℓ n + 4 ≤ HB)
    (hWidth : Fits w (Hmax HB Δ qFuel + tS))
    (hΔ : let hw0 : 0 < w := by omega
      let R_re := reSampR (sReFn hw0) (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT (dynFig8SingleRed R_def)))
      tD + (35 * R_re.init.cost + xI) ≤ Δ ∧ tD + (35 * R_re.handle.cost + xS) ≤ Δ ∧
      tD + (35 * R_re.finish.cost + xF) ≤ Δ) :
    let hw0 : 0 < w := by omega
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    let R_re := reSampR (sReFn hw0) (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT (dynFig8SingleRed R_def)))
    let cc := dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS
    ∃ Reach_dyn : ℕ → (dynFig8SingleRed R_def).σ.denote → Prop,
      @NatCodecHolesRB _ _ _ _ (J_re hw0) _ _ _ _ _ _ _ BR.domCodec BR.pairCodec
        35 w RAMMacros.none (aEnc ℓ Pt) Ans Q_in E_s (EC_re hw0 qc) R_re cc FB HB dst xI xS xF Δ
        ((advWire ℓ Pt W (gameOf (Fig8DFG Pt ℓ))
          ((defaultIdKey, defaultIdKey), ()) ()).withBridge (wireBridgeT (J_re hw0)))
        Reach_dyn ((idA, idB), ()) qFuel ∧
      (∀ k t s, k < qFuel → Q_in t → Reach_dyn (k + 1) s →
        ∀ v ∈ gsupp (J_re hw0) Ans (wireEval R_re.handle (.cons s (.cons (qDF t) .nil))),
          Fig8DFRMatch t v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1) ∧
      (∃ XS, CompXB Ans E_s (EC_re hw0 qc) R_re.handle XS ∧
        ∀ k t s, k < qFuel → Q_in t → Reach_dyn (k + 1) s →
          XS (.cons s (.cons (qDF t) .nil)) ≤ xS) ∧
      (∃ XF, CompXB Ans E_s (EC_re hw0 qc) R_re.finish XF ∧
        ∀ k s b, k ≤ qFuel → Reach_dyn k s → XF (.cons s (.cons b .nil)) ≤ xF) ∧
      (∀ k t s, k < qFuel → Q_in t → Reach_dyn (k + 1) s →
        compFitsW w (aEnc ℓ Pt) Ans R_re.handle (.cons s (.cons (qDF t) .nil))) ∧
      (∀ k s b, k ≤ qFuel → Reach_dyn k s →
        compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil))) := by
  intro hw0 BR R_re cc
  obtain ⟨hσ, hHdl, hFin, hWireInit, hFitsInit, XI, hXI, hbI⟩ :=
    dynSinglePair_init_transfer hw0 hw64 (K := K) (decT := decT) (Ans := Ans)
      (qc := qc) hpPair pkg.fitsInit pkg.xInit
  rcases R_id with ⟨σ_id, init_id, hdl_id, fin_id⟩; dsimp only at hσ hHdl hFin
  let R_dyn := dynFig8SingleRed R_def; cases hσ; dsimp only at hHdl hFin hWireInit
  let R_id_re := reSampR (sReFn hw0) (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
    (fig8ToSessOps K decT ⟨R_dyn.σ, init_id, hdl_id, fin_id⟩))
  have hWireInit' : wireEval R_re.init (.cons ((idA, idB), ()) .nil) =
      wireEval R_id_re.init (.cons () .nil) := eq_of_heq hWireInit
  have hHdlRe : R_re.handle = R_id_re.handle := by
    dsimp only [R_re, R_id_re, reSampR, liftSessBaseRed, liftRed, fig8ToSessOps, inlOpsRed]; rw [hHdl]
  have hFinRe : R_re.finish = R_id_re.finish := by
    dsimp only [R_re, R_id_re, reSampR, liftSessBaseRed, liftRed, fig8ToSessOps, inlOpsRed]; rw [hFin]
  obtain ⟨XS, hXS0, hbS⟩ := pkg.xStep; obtain ⟨XF, hXF0, hbF⟩ := pkg.xFin
  have hXS' : ∃ XS, CompXB Ans E_s (EC_re hw0 qc) R_re.handle XS ∧
      ∀ k t s, k < qFuel → Q_in t → pkg.Reach (k + 1) s → XS (.cons s (.cons (qDF t) .nil)) ≤ xS :=
    ⟨XS, by rwa [hHdlRe], fun k t s hk ht hR =>
      hbS k t s hk ht hR (pkg.reachVal (k + 1) s (by omega) hR) (pkg.qinVal t ht)⟩
  have hXF' : ∃ XF, CompXB Ans E_s (EC_re hw0 qc) R_re.finish XF ∧
      ∀ k s b, k ≤ qFuel → pkg.Reach k s → XF (.cons s (.cons b .nil)) ≤ xF :=
    ⟨XF, by rwa [hFinRe], fun k s b hk hR => hbF k s b hk hR (pkg.reachVal k s hk hR)⟩
  have hFS : ∀ k t s, k < qFuel → Q_in t → pkg.Reach (k + 1) s →
      compFitsW w (aEnc ℓ Pt) Ans R_re.handle (.cons s (.cons (qDF t) .nil)) :=
    fun k t s hk ht hR => by
      rw [hHdlRe]
      exact pkg.fitsStep k t s hk ht hR (pkg.reachVal (k + 1) s (by omega) hR) (pkg.qinVal t ht)
  have hFF : ∀ k s b, k ≤ qFuel → pkg.Reach k s →
      compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil)) :=
    fun k s b hk hR => by rw [hFinRe]; exact pkg.fitsFin k s b hk hR (pkg.reachVal k s hk hR)
  have hOut : ∀ k t s, k < qFuel → Q_in t → pkg.Reach (k + 1) s →
      ∀ v ∈ gsupp _ Ans (wireEval R_re.handle (.cons s (.cons (qDF t) .nil))),
        Fig8DFRMatch t v.1 ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1 :=
    fun k t s hk ht hR v hv => by
      rw [hHdlRe] at hv
      have h0 := pkg.outMatch k t s hk ht hR (pkg.reachVal (k + 1) s (by omega) hR)
        (pkg.qinVal t ht) v hv
      exact ⟨h0.1, h0.2.1⟩
  exact ⟨pkg.Reach,
    natCodecHolesRB_df_of_abstract_R_re ⟨hw64, hw192⟩ hLawfulPt hPt hI qc idA idB
      R_re pkg.Reach hGen hQin hQMaxFit htD htS_min htS hLay.1 hLay.2.1 hLay.2.2.1 hLay.2.2.2
      hWidth hΔ.1 hΔ.2.1 hΔ.2.2 ⟨XI, hXI, hbI⟩ hXS' hXF' hFitsInit hFS hFF hOut
      (fun v hv => by rw [hWireInit'] at hv; exact pkg.reachInit v hv)
      (fun k s hk hR t ht v hv => by rw [hHdlRe] at hv; exact pkg.reachStep k s hk hR t ht v hv),
    fun k t s hk ht hR v hv => let ⟨h1, h2⟩ := hOut k t s hk ht hR v hv
      ⟨h1, (fig8DFROutBound_iff_fig8ROutBound v.1).mp h2⟩,
    hXS', hXF', hFS, hFF⟩

private theorem dynOuterHLay_of_srcNodes {n : ℕ} (hWin : RAMWordWindow w) (qc : QueryCode sBase)
    (hqc : QueryR 32 (reSampQC (sReFn (pos_of_ramWordWindow hWin)) qc))
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool)
    (hSrc : compNodes R₀.init ≤ fig8SrcNodes ∧ compNodes R₀.handle ≤ fig8SrcNodes ∧
      compNodes R₀.finish ≤ fig8SrcNodes) :
    let hw0 := pos_of_ramWordWindow hWin
    let R_re := reSampR (sReFn hw0) (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT (dynFig8SingleRed R₀)))
    LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E_s (EC_re hw0 qc) R_re.init) ∧
    LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E_s (EC_re hw0 qc) R_re.handle) ∧
    LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E_s (EC_re hw0 qc) R_re.finish) ∧
    sessQueryMaxF8 ℓ n + 4 ≤ outerHB ℓ n :=
  outerHLay_of_nodes (n := n) (C_R := 32) (N := 32 * (fig8SrcNodes + 9))
    hWin (by decide) (by simp only [fig8SrcNodes]; norm_num) qc hqc (dynFig8SingleRed R₀) (by
      obtain ⟨hI, hH, hF⟩ := fig8_lifted_compNodes_le (K := K) (decT := decT) (W := W)
        (pos_of_ramWordWindow hWin) (dynFig8SingleRed R₀)
      have hDI := (compNodes_dynPureAuxInit_le R₀.init).trans (Nat.add_le_add_right hSrc.1 9)
      exact ⟨hI.trans (Nat.mul_le_mul_left 32 hDI),
        hH.trans (Nat.mul_le_mul_left 32 (hSrc.2.1.trans (Nat.le_add_right _ 9))),
        hF.trans (Nat.mul_le_mul_left 32 (hSrc.2.2.trans (Nat.le_add_right _ 9)))⟩)

end AbstractNatCodec

private theorem outerDF_hDelta_of_caps {ℓ n q cI cS cF : ℕ}
    (hI0 : outerDFTD ℓ n + (35 * outerPhaseCostCap q + outerDFXI ℓ q) ≤
      outerDFDelta ℓ n q)
    (hS0 : outerDFTD ℓ n + (35 * outerPhaseCostCap q + outerDFXS ℓ n q) ≤
      outerDFDelta ℓ n q)
    (hF0 : outerDFTD ℓ n + (35 * outerPhaseCostCap q + outerDFXF) ≤
      outerDFDelta ℓ n q)
    (hI : cI ≤ outerPhaseCostCap q) (hS : cS ≤ outerPhaseCostCap q)
    (hF : cF ≤ outerPhaseCostCap q) :
    outerDFTD ℓ n + (35 * cI + outerDFXI ℓ q) ≤ outerDFDelta ℓ n q ∧
    outerDFTD ℓ n + (35 * cS + outerDFXS ℓ n q) ≤ outerDFDelta ℓ n q ∧
    outerDFTD ℓ n + (35 * cF + outerDFXF) ≤ outerDFDelta ℓ n q :=
  ⟨(Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left 35 hI) _) _).trans hI0,
   (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left 35 hS) _) _).trans hS0,
   (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left 35 hF) _) _).trans hF0⟩

section ChallSimAndNat6

variable {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
local notation "sEnc" => aEnc ℓ Pt

/-- Standalone `LayoutOK` bounds for `#53` `dynChallSimDF`. -/
theorem dynChallSimDF_hLay [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    let hw0 := pos_of_ramWordWindow hWin
    let R_dyn := dynChallSimDF (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q
    let qc := dfSessQueryCode_opCap (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0
      (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat
    let f := sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt) w hw0
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt
      encT decT lam (fig8SmIfaceDF ℓ Pt) (fig8ToSessOps K decT R_dyn))
    LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E_sess EC_re R_re.init) ∧
    LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E_sess EC_re R_re.handle) ∧
    LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E_sess EC_re R_re.finish) ∧
    sessQueryMaxF8 ℓ n + 4 ≤ outerHB ℓ n := by
  intro hw0 R_dyn qc f E_sess EC_re R_re
  have hQR : QueryR 32 (reSampQC f qc) :=
    mkSessQueryCodeOfChal_opCap_queryR hw0 (by decide) (fig8SmDFWireBij ℓ Pt) _
      fun g₀ => by
        have h0 := dfChalQC_at_rQ_le (ℓ := ℓ) (Pt := Pt) (capNat := fig8CapNat)
          hw0 (fig8DFAnsCap ℓ q n) g₀
        have heq : (dfChalQC_tight (ℓ := ℓ) (Pt := Pt) w hw0
              (fig8DFAnsCap ℓ q n) fig8CapNat).rQ g₀ =
            (dfChalQC_at (ℓ := ℓ) (Pt := Pt) w hw0
              (fig8DFAnsCap ℓ q n) fig8CapNat).rQ g₀ := by cases g₀ <;> rfl
        omega
  exact dynOuterHLay_of_srcNodes (K := K) (decT := decT) (n := n) hWin qc hQR _
    (compNodes_phases_le_fig8SrcNodes_of_le le_rfl hWin hW
      (v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey
        defaultIdKey Dh encPt encT decT lam qep q).2.2.2.2.2.2.2.1)

/-- Standalone `outerDFDelta ℓ n q` bounds for `#53` `dynChallSimDF`. -/
theorem dynChallSimDF_hDelta [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    let hw0 := pos_of_ramWordWindow hWin
    let R_dyn := dynChallSimDF (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q
    let f := sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt) w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt
      encT decT lam (fig8SmIfaceDF ℓ Pt) (fig8ToSessOps K decT R_dyn))
    outerDFTD ℓ n + (35 * R_re.init.cost + outerDFXI ℓ q) ≤ outerDFDelta ℓ n q ∧
    outerDFTD ℓ n + (35 * R_re.handle.cost + outerDFXS ℓ n q) ≤ outerDFDelta ℓ n q ∧
    outerDFTD ℓ n + (35 * R_re.finish.cost + outerDFXF) ≤ outerDFDelta ℓ n q := by
  intro hw0 R_dyn f R_re; let _ : Inhabited Pt := ⟨0⟩
  obtain ⟨_, _, _, _, hΔI0, hΔS0, hΔF0⟩ := outerDFBudgetOK_ruled hWin hℓ hW (q := q)
  obtain ⟨hC1, hC2, hC3⟩ := dynPureAuxInit_lifted_cost_le hw0 (K := K) (decT := decT)
    (dynSinglePair_challSimDF (Pt := Pt) (ℓ := ℓ) C K defaultIdKey defaultIdKey
      Dh encPt encT decT lam qep q) (by unfold outerPhaseCostCap; omega)
    (outerDFHCost_challSimDF hWin hW C K defaultIdKey defaultIdKey Dh encPt encT
      decT lam (q := q) (qep := qep))
  exact outerDF_hDelta_of_caps hΔI0 hΔS0 hΔF0 hC1 hC2 hC3

set_option quotPrecheck false in
local notation "DynSingleNat6Core" hWin:max W:max I:max hI:max qcE:max ansE:max
    C:max K:max idA:max idB:max Dh:max encPt:max encT:max decT:max lam:max R_dyn_e:max =>
  let hw0 := pos_of_ramWordWindow hWin
  let R_dyn := R_dyn_e
  let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
  let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
  let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
  let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
  let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qcE)
  let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
    (fig8ToSessOps K decT R_dyn))
  let cc := dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (outerDFTD ℓ n) (outerDFTS ℓ n q)
  ∃ Reach_dyn : ℕ → R_dyn.σ.denote → Prop,
    @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _ BR.domCodec BR.pairCodec
      35 w RAMMacros.none sEnc ansE (outerDFQinOf Pt ℓ w n)
      E_sess EC_re R_re cc (outerFB ℓ n) (outerHB ℓ n) outerDst
      (outerDFXI ℓ q) (outerDFXS ℓ n q) outerDFXF (outerDFDelta ℓ n q)
      ((advWire ℓ Pt W (gameOf (Fig8DFG Pt ℓ))
        ((defaultIdKey, defaultIdKey), ()) ()).withBridge (wireBridgeT J_re))
      Reach_dyn ((idA, idB), ()) q ∧
    (∀ k tq s, k < q → outerDFQinOf Pt ℓ w n tq → Reach_dyn (k + 1) s →
      ∀ v ∈ gsupp J_re ansE (wireEval R_re.handle
        (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil))),
        Fig8DFRMatch tq v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1) ∧
    (∃ XS, CompXB ansE E_sess EC_re R_re.handle XS ∧
      ∀ k tq s, k < q → outerDFQinOf Pt ℓ w n tq → Reach_dyn (k + 1) s →
        XS (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil)) ≤ outerDFXS ℓ n q) ∧
    (∃ XF, CompXB ansE E_sess EC_re R_re.finish XF ∧
      ∀ k s b, k ≤ q → Reach_dyn k s → XF (.cons s (.cons b .nil)) ≤ outerDFXF) ∧
    (∀ k tq s, k < q → outerDFQinOf Pt ℓ w n tq → Reach_dyn (k + 1) s →
      compFitsW w sEnc ansE R_re.handle
        (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil))) ∧
    (∀ k s b, k ≤ q → Reach_dyn k s →
      compFitsW w sEnc ansE R_re.finish (.cons s (.cons b .nil)))

set_option quotPrecheck false in
local notation "DynSingleNat6" hWin:max W:max I:max hI:max qcFn:max ansFn:max
    C:max K:max idA:max idB:max Dh:max encPt:max encT:max decT:max lam:max R_dyn_e:max =>
  let hw0 := pos_of_ramWordWindow hWin
  let qc := qcFn (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap
  let Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)) :=
    ansFn (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap
  DynSingleNat6Core hWin W I hI qc Ans C K idA idB Dh encPt encT decT lam R_dyn_e

section Nat6Vars
variable [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
  (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
  (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
  (hLaw : LawfulBitCodec Pt)
  (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
  (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
  (lam : Pt)

include hℓ hq32 hW hLaw hPtF

omit hq32 in
private theorem dynSingle_natCodecHolesRB_of_pkg {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    [OracleRangeCodec W] {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (R_def R_id : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp I) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool)
    (hPair : DynSinglePair idA idB R_def R_id)
    (hPairDef : DynSinglePair defaultIdKey defaultIdKey R_def R_def)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (hQR : QueryR 32 (reSampQC (sessReSampFn ℓ Pt W C K Dh encPt encT decT
      lam I w (pos_of_ramWordWindow hWin)) qc))
    (Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin))))
    (hPkg : DFSimPkg C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)
      n q Ans qc (outerDFQinOf Pt ℓ w n) q (outerDFXI ℓ q) (outerDFXS ℓ n q) outerDFXF R_id)
    (hGen : let hw0 := pos_of_ramWordWindow hWin
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
      let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
      @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re
        _ _ _ _ _ _ _ BR.domCodec BR.pairCodec 35 w RAMMacros.none sEnc Ans
        (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
        (reSampEC f (sessBaseExtCodeC w hw0 qc))
        (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
          (fig8ToSessOps K decT (dynFig8SingleRed R_def)))))
    {wT : (withAtomicSmp I).Tag → ℕ} {wS : (withAtomicSmp I).smp.Samp → ℕ} {qOut : ℕ}
    (hBnd : CryptoVerification.LibsignalSession.GRedBounded R_def wT wS q qOut
      (CryptoVerification.LibsignalSession.ratchetCostBudget q (qep + 1)))
    (hCost0 : OuterDFHCost hWin q W C K Dh encPt encT decT lam I R_def) :
    DynSingleNat6Core hWin W I hI qc Ans C K idA idB Dh encPt encT decT lam
      (dynFig8SingleRed R_def) := by
  intro hw0 R_dyn f J_re BR E_sess EC_re R_re cc
  obtain ⟨_, hPt⟩ := ptBitsOf_spec hPtF
  obtain ⟨htD, htS_min, htS, hWidth, hΔI0, hΔS0, hΔF0⟩ :=
    outerDFBudgetOK_ruled hWin hℓ hW (q := q)
  obtain ⟨hC1, hC2, hC3⟩ := dynPureAuxInit_lifted_cost_le hw0 (K := K) (decT := decT)
    hPairDef (by unfold outerPhaseCostCap; omega) hCost0
  exact dynDFSimPkg_to_natCodecHolesRB_with_outMatch (Δ := outerDFDelta ℓ n q)
    hWin.1 hWin.2 hLaw hPt hI idA idB _ _ hPair hPkg (by unfold outerDFXI; omega)
    hGen outerDFQinOf_hQin (fig8_hQMaxFit hWin hℓ hW) htD htS_min htS
    (dynOuterHLay_of_srcNodes (K := K) (decT := decT) (n := n) hWin qc hQR _
      (compNodes_phases_le_fig8SrcNodes_of_le le_rfl hWin hW hBnd))
    hWidth (outerDF_hDelta_of_caps hΔI0 hΔS0 hΔF0 hC1 hC2 hC3)

local notation "v1BndD" =>
  v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT
    decT lam qep q

set_option quotPrecheck false in
local notation "CkaNat6" R:max =>
  DynSingleNat6 hWin (CkaG Pt) (ckaTargetIface ℓ Pt) (ckaWireBij ℓ Pt)
    ckaSessQueryCode_opCap ckaChalAnsA_opCap C K idA idB Dh encPt encT decT lam R
set_option quotPrecheck false in
local notation "PrngNat6" R:max =>
  DynSingleNat6 hWin (PrngG Pt) (prngTargetIface ℓ Pt) (prngWireBij ℓ Pt)
    prngSessQueryCode_opCap prngChalAnsA_opCap C K idA idB Dh encPt encT decT lam R

theorem dynBCka2_natCodecHolesRB (t : ℕ) (ht : t ∈ Finset.Ico 2 (qep + 1 + 2)) :
    CkaNat6 (dynBCka (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q (some (t - 2)) t) :=
  dynSingle_natCodecHolesRB_of_pkg hWin hℓ hW hLaw hPtF C K idA idB Dh encPt encT decT lam
    (ckaWireBij ℓ Pt) _ _
    (dynSinglePair_B_cka C K idA idB Dh encPt encT decT lam qep q (some (t - 2)) t)
    (dynSinglePair_B_cka C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q (some (t - 2)) t)
    _ (ckaOpCap_queryR (pos_of_ramWordWindow hWin) (by decide : 3 ≤ 32)) _
    (dfPkg_B_cka2 hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT lam t ht)
    (dynBCka_gen_session hWin hLaw hPtF hℓ C K Dh encPt encT decT lam qep q (some (t - 2)) t)
    (v1BndD.2.2.2.2.2.2.2.2.1 t ht).1
    (outerDFHCost_B_cka2 hWin hW C K defaultIdKey defaultIdKey Dh encPt encT decT lam t ht)

theorem dynBCka3_natCodecHolesRB (t : ℕ) (ht : t ∈ Finset.Ico 3 (qep + 1 + 2)) :
    CkaNat6 (dynBCka (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q (some (t - 3)) t) :=
  dynSingle_natCodecHolesRB_of_pkg hWin hℓ hW hLaw hPtF C K idA idB Dh encPt encT decT lam
    (ckaWireBij ℓ Pt) _ _
    (dynSinglePair_B_cka C K idA idB Dh encPt encT decT lam qep q (some (t - 3)) t)
    (dynSinglePair_B_cka C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q (some (t - 3)) t)
    _ (ckaOpCap_queryR (pos_of_ramWordWindow hWin) (by decide : 3 ≤ 32)) _
    (dfPkg_B_cka3 hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT lam t ht)
    (dynBCka_gen_session hWin hLaw hPtF hℓ C K Dh encPt encT decT lam qep q (some (t - 3)) t)
    (v1BndD.2.2.2.2.2.2.2.2.2.1 t ht).1
    (outerDFHCost_B_cka3 hWin hW C K defaultIdKey defaultIdKey Dh encPt encT decT lam t ht)

theorem dynBPrng2_natCodecHolesRB (t : ℕ) (ht : t ∈ Finset.Ico 2 (qep + 1 + 2)) :
    PrngNat6 (dynBPrng (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q (some (t - 2)) t) :=
  dynSingle_natCodecHolesRB_of_pkg hWin hℓ hW hLaw hPtF C K idA idB Dh encPt encT decT lam
    (prngWireBij ℓ Pt) _ _
    (dynSinglePair_B_prng C K idA idB Dh encPt encT decT lam qep q (some (t - 2)) t)
    (dynSinglePair_B_prng C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q (some (t - 2)) t)
    _ (prngOpCap_queryR (pos_of_ramWordWindow hWin) (by decide : 3 ≤ 32)) _
    (dfPkg_B_prng2 hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT lam t ht)
    (dynBPrng_gen_session hWin hLaw hPtF hℓ C K Dh encPt encT decT lam qep q (some (t - 2)) t)
    (v1BndD.2.2.2.2.2.2.2.2.1 t ht).2.1
    (outerDFHCost_B_prng2 hWin hW C K defaultIdKey defaultIdKey Dh encPt encT decT lam t ht)

theorem dynBPrng3_natCodecHolesRB (t : ℕ) (ht : t ∈ Finset.Ico 3 (qep + 1 + 2)) :
    PrngNat6 (dynBPrng (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q (some (t - 3)) t) :=
  dynSingle_natCodecHolesRB_of_pkg hWin hℓ hW hLaw hPtF C K idA idB Dh encPt encT decT lam
    (prngWireBij ℓ Pt) _ _
    (dynSinglePair_B_prng C K idA idB Dh encPt encT decT lam qep q (some (t - 3)) t)
    (dynSinglePair_B_prng C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q (some (t - 3)) t)
    _ (prngOpCap_queryR (pos_of_ramWordWindow hWin) (by decide : 3 ≤ 32)) _
    (dfPkg_B_prng3 hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT lam t ht)
    (dynBPrng_gen_session hWin hLaw hPtF hℓ C K Dh encPt encT decT lam qep q (some (t - 3)) t)
    (v1BndD.2.2.2.2.2.2.2.2.2.1 t ht).2.1
    (outerDFHCost_B_prng3 hWin hW C K defaultIdKey defaultIdKey Dh encPt encT decT lam t ht)

theorem dynBCkaU_natCodecHolesRB (tL : Option ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 1 + 1)) (par : Bool) :
    CkaNat6 (dynBCkaU (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL par) := by
  obtain ⟨hPt512, hPt⟩ := ptBitsOf_spec hPtF
  exact dynSingle_natCodecHolesRB_of_pkg hWin hℓ hW hLaw hPtF C K idA idB Dh encPt encT decT lam
    (ckaWireBij ℓ Pt) _ _
    (dynSinglePair_B_cka_u C K idA idB Dh encPt encT decT lam qep q tL par)
    (dynSinglePair_B_cka_u C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q tL par)
    _ (ckaOpCap_queryR (pos_of_ramWordWindow hWin) (by decide : 3 ≤ 32)) _
    (B_cka_u_pkg_ruled hWin hℓ hq32 hW hLaw (fun p => (hPt p).le.trans hPt512)
      C K idA idB Dh encPt encT decT lam tL htL par)
    (dynBCkaU_gen_session hWin hLaw hPtF hℓ C K Dh encPt encT decT lam qep q tL par)
    (v1BndD.2.2.2.2.2.2.2.2.2.2.1 tL htL par).1
    (outerDFHCost_B_cka_u hWin hW C K defaultIdKey defaultIdKey Dh encPt encT decT lam tL htL par)

theorem dynBPrngU_natCodecHolesRB (tL : Option ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 1 + 1)) (par : Bool)
    (t : ℕ) (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 1 + 2)) :
    PrngNat6 (dynBPrngU (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL par t) :=
  dynSingle_natCodecHolesRB_of_pkg hWin hℓ hW hLaw hPtF C K idA idB Dh encPt encT decT lam
    (prngWireBij ℓ Pt) _ _
    (dynSinglePair_B_prng_u C K idA idB Dh encPt encT decT lam qep q tL par t)
    (dynSinglePair_B_prng_u C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q tL par t)
    _ (prngOpCap_queryR (pos_of_ramWordWindow hWin) (by decide : 3 ≤ 32)) _
    (dfPkg_B_prng_u hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT lam tL htL par t ht)
    (dynBPrngU_gen_session hWin hLaw hPtF hℓ C K Dh encPt encT decT lam qep q tL par t)
    ((v1BndD.2.2.2.2.2.2.2.2.2.2.1 tL htL par).2 t ht).1
    (outerDFHCost_B_prng_u hWin hW C K defaultIdKey defaultIdKey Dh encPt encT decT lam
      tL htL par t ht)

end Nat6Vars
end ChallSimAndNat6

/-! ## §4. Shared `AdvEqW` Congruence + Agreement Closer & Single-Red Discharge -/

section SimHolesAndMapsCongr

private theorem sessAnsPred_opCap_prim {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} [OracleRangeCodec W]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) (capOp : SessOp → ℕ)
    (A_chal : (g₀ : I.Tag) → (I.dom g₀).denote → (I.cod g₀).denote → Prop)
    (g' : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag) (x' : _) (y : _) (o : SessOp)
    (ho : sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (I := I) g' = some o)
    (hy : sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hI (capOp o) g' x' y) :
    sessAnsPred_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hI capOp A_chal g' x' y := by
  rcases g' with g₁ | (⟨s, h⟩ | _)
  · dsimp only [sessAnsPred_opCap]; rw [ho]; exact hy
  · rcases s with _ | _ | (_ | _ | _ | _) <;>
      first | (solve | cases h) | (injection ho with hEq; subst hEq; exact hy)
  · cases ho

/-- **Shared `NatCodecHolesRB → AdvEqW` congruence + agreement closer**, reused
by both `OuterDFDynSingleHoles` (`wfOut = True`) and `OuterDFDynFsHoles`
(`wfOut = sharedWF_fs`). -/
theorem dynOuterDF_congr_and_agree_of_nat {ℓ w n qep q qOut : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)] [OracleRangeCodec W]
    [∀ t : ιW, Inhabited (W t)] {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (wfOut : ∀ t : W.Domain, W.Range t → Prop) (hI : WireBij W I)
    (hFwd : ∀ u : ℕ, I.fwdU u =
      (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) _))
    (hWin : RAMWordWindow w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT 0 I))
    (rDyn : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT 0)
      (withAtomicSmp I) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) (dynInTy .unit) .unit .bool .bool)
    (R_cl : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT 0)
      (withAtomicSmp I) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool)
    {chalA : ∀ g : I.Tag, (I.dom g).denote → (I.cod g).denote → Prop}
    (hChalDef : ∀ (_ : ∀ pt : Pt, (BitCodec.encode pt).length ≤ 512) (g₀ : I.Tag)
      (x : (I.dom g₀).denote), sessAnsPred_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := 0) hI (sessOpAnsCap ℓ) chalA
        (.inr (.inr g₀)) x (hI.ansBack g₀ x default))
    (hChal : ∀ (_ : ∀ pt : Pt, (BitCodec.encode pt).length ≤ 512) (g₀ : I.Tag)
      (x : (I.dom g₀).denote) (y : W.Range (hI.toQ g₀ x)), wfOut (hI.toQ g₀ x) y →
      sessAnsPred_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := 0) hI (sessOpAnsCap ℓ) chalA (.inr (.inr g₀)) x (hI.ansBack g₀ x y))
    (hNatEx : let hw0 := pos_of_ramWordWindow hWin
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT 0 I w hw0
      let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT 0 I) f
      let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT 0 I w hw0 hI
      let Ans : AnsPred J_re := sessAnsPred_opCap hI (sessOpAnsCap ℓ) chalA
      ∃ Reach_dyn : ℕ → rDyn.σ.denote → Prop,
        @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _ BR.domCodec BR.pairCodec
          35 w RAMMacros.none (aEnc ℓ Pt) Ans (outerDFQinOf Pt ℓ w n)
          (sessPureExtCode ℓ Pt C K Dh encPt encT decT 0 w)
          (reSampEC f (sessBaseExtCodeC w hw0 qc))
          (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT 0 I (fig8ToSessOps K decT rDyn)))
          (dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (outerDFTD ℓ n) (outerDFTS ℓ n q))
          (outerFB ℓ n) (outerHB ℓ n) outerDst (outerDFXI ℓ q) (outerDFXS ℓ n q) outerDFXF
          (outerDFDelta ℓ n q)
          ((advWire ℓ Pt W (gameOf (Fig8DFG Pt ℓ))
            ((defaultIdKey, defaultIdKey), ()) ()).withBridge (wireBridgeT J_re))
          Reach_dyn ((idA, idB), ()) q)
    (hEval : ∀ Z : Fig8AdvDF Pt ℓ, rDyn.eval (fun _ => Z) ((idA, idB), ()) = R_cl.eval (fun _ => Z) ())
    (hEcho : ∀ Z : Fig8AdvDF Pt ℓ,
      ({ σ := rDyn.σ, init := rDyn.init, handle := rDyn.handle, finish := .ret (.var (.succ .zero)) } :
        CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT 0) (withAtomicSmp I)
          (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) (dynInTy .unit) .unit .bool .bool).eval
        (fun _ => Z) ((idA, idB), ()) =
      ({ σ := R_cl.σ, init := R_cl.init, handle := R_cl.handle, finish := .ret (.var (.succ .zero)) } :
        CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT 0) (withAtomicSmp I)
          (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool).eval (fun _ => Z) ())
    (hWOp : (liftRed (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT 0) (ptStbl ℓ Pt W I)
      (fig8ToSessOps K decT rDyn)).totalQueries
        (wOpSamp (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT 0) (ptStbl ℓ Pt W I))
        (fun _ => 0) q ≤ ratchetCostBudgetN q (qep + 1))
    (hQOut : ∀ Z : Fig8AdvDF Pt ℓ, IsQueryBoundP Z (fun qy => qy.isRight = true) q →
      IsQueryBoundP (R_cl.eval (fun _ => Z) ()) (fun qy => qy.isRight = true) qOut)
    (hFit : DslRedWFit wfOut (sharedWF_df Pt ℓ w n q) (dfQueryFit Pt ℓ n) q R_cl) :
    let hw0 := pos_of_ramWordWindow hWin
    let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
    let pRed := mkDynOuterDFRedParams C K Dh encPt encT decT 0 I w hw0 n q qc rDyn
    let Kc := sessionClassesAbs Pt ℓ w n q
    let wfDF := sharedWF_df Pt ℓ w n q
    let runM := fun A => runAdv P_args W (gameOf (Fig8DFG Pt ℓ))
      ((defaultIdKey, defaultIdKey), ()) () w q qOut (ratchetCostBudgetN q (qep + 1))
      (compileFig8Adv w pRed rDyn) (fun _ => A) ((idA, idB), ())
    (∀ {X X'}, Kc.df X' → AdvEqW wfDF X X' → AdvEqW wfOut (runM X) (runM X')) ∧
    (∀ X, Kc.df X → AdvEqW wfOut (runM X) (R_cl.eval (fun _ => X) ())) := by
  intro hw0 P_args pRed Kc wfDF runM
  let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT 0 I w hw0
  let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT 0 I w hw0 hI
  let _ := BR.domCodec; let _ := BR.pairCodec
  obtain ⟨hPt512, hPt⟩ := ptBitsOf_spec hPtF
  have hPtLe : ∀ pt : Pt, (BitCodec.encode pt).length ≤ 512 := fun pt => (hPt pt).le.trans hPt512
  obtain ⟨Reach_dyn, hNat⟩ := hNatEx
  have hRB := hNat.toRB (by decide) (by have := hWin.2; omega)
  have hprc : pRed.rc = nativeRC (sessPureExtCode ℓ Pt C K Dh encPt encT decT 0 w)
      (reSampEC f (sessBaseExtCodeC w hw0 qc))
      (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT 0 I (fig8ToSessOps K decT rDyn)))
      (dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (outerDFTD ℓ n) (outerDFTS ℓ n q))
      (outerFB ℓ n) (outerHB ℓ n) outerDst (outerDFXI ℓ q) (outerDFXS ℓ n q) outerDFXF :=
    (nativeRC_reSampR_eq _ _ _ _ _ _ _ _ _ _ _).symm
  have hSim : DynSessAdvSimHolesAt wfOut hI (gameOf (Fig8DFG Pt ℓ))
      ((defaultIdKey, defaultIdKey), ()) ((idA, idB), ()) w q Kc.df pRed
      (fig8ToSessOps K decT rDyn) :=
    dynSessAdvSimHolesAt_of_redHolesRB_opCap hI (gameOf (Fig8DFG Pt ℓ))
      ((defaultIdKey, defaultIdKey), ()) ((idA, idB), ()) hWin.1 hWin.2 Kc.df pRed rfl
      (fig8ToSessOps K decT rDyn) (sessAnsPred_opCap hI (sessOpAnsCap ℓ) chalA)
      (outerDFQinOf Pt ℓ w n)
      (fun k snap s => InvN w (aEnc ℓ Pt) (outerHB ℓ n) (outerDFDelta ℓ n q) q rDyn.σ k snap s)
      Reach_dyn (by dsimp only [pRed, mkDynOuterDFRedParams, mkSessRedParams] at hprc ⊢
                    rw [hprc]; exact hRB)
      (sessAnsPred_opCap_prim hI (sessOpAnsCap ℓ) _) hPtLe (hChalDef hPtLe) (hChal hPtLe)
      outerDFClass_hAdv
  exact ⟨fun {X X'} hX' hXX' =>
      compileDynFig8Adv_congrW_at (rIn := dynInTy .unit) hI hFwd (gameOf (Fig8DFG Pt ℓ))
        ((defaultIdKey, defaultIdKey), ()) ((idA, idB), ()) w q qOut
        (ratchetCostBudgetN q (qep + 1)) Kc.df pRed rDyn R_cl hEval hEcho hWOp hSim hQOut
        (dfQueryFit Pt ℓ n) (fun _ hZ => allGameQueries_dfQueryFit_of_sessionClassesAbs hZ)
        hFit hX' hXX',
    fun X hX =>
      compileDynFig8Adv_runAdv_wOpSamp (rIn := dynInTy .unit) hI hFwd (gameOf (Fig8DFG Pt ℓ))
        ((defaultIdKey, defaultIdKey), ()) ((idA, idB), ()) w q qOut
        (ratchetCostBudgetN q (qep + 1)) Kc.df pRed rDyn R_cl hEval hWOp hSim X hX
        (hQOut X (outerDFClass_hAdv X hX).1)⟩

set_option quotPrecheck false in
local notation "CA" Kc:max wf:max M:max M_cl:max f:max =>
  (∀ {X X'}, (Kc).df X' → AdvEqW (wf).df X X' → AdvEq (f M X) (f M X')) ∧
  (∀ X, (Kc).df X → AdvEq (f M X) (f M_cl X))

theorem dynSessionMapsAt_outerDF_single_congr_and_agree {ℓ w n qep q : ℕ}
    {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [Inhabited Pt] (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) :
    let wf := dynCanonicalWFits Pt ℓ w n C qep q
    let Kc := sessionClassesAbs Pt ℓ w n q
    let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
    let R_dyn := dynSessionRAMReds ℓ Pt C K Dh encPt encT decT 0 w
      (pos_of_ramWordWindow hWin) n qep q
    let M := dynSessionMapsAt P_args w q qep idA idB R_dyn
    let M_cl := dslMaps q (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB
      Dh encPt encT decT 0 qep q)
    (∀ t ∈ Finset.Ico 2 ((qep + 1) + 2), CA Kc wf M M_cl (fun m X => m.B_cka (some (t - 2)) t X)) ∧
    (∀ t ∈ Finset.Ico 2 ((qep + 1) + 2), CA Kc wf M M_cl (fun m X => m.B_prng (some (t - 2)) t X)) ∧
    (∀ t ∈ Finset.Ico 3 ((qep + 1) + 2), CA Kc wf M M_cl (fun m X => m.B_cka (some (t - 3)) t X)) ∧
    (∀ t ∈ Finset.Ico 3 ((qep + 1) + 2), CA Kc wf M M_cl (fun m X => m.B_prng (some (t - 3)) t X)) ∧
    (∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par,
      CA Kc wf M M_cl (fun m X => m.B_cka_u tL par X)) ∧
    (∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par,
      ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
        CA Kc wf M M_cl (fun m X => m.B_prng_u tL par t X)) := by
  have hQOut := outerDFQOutBounds_of_bounded 0 qep q
    (v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q)
  have toEq : ∀ {α β ι : Type} {W : OracleSpec ι} {P : α → Prop} {Q : α → α → Prop}
      {f g : α → OracleComp (unifSpec + W) β},
      ((∀ {X X'}, P X' → Q X X' → AdvEqW (fun _ _ => True) (f X) (f X')) ∧
        (∀ X, P X → AdvEqW (fun _ _ => True) (f X) (g X))) →
      (∀ {X X'}, P X' → Q X X' → AdvEq (f X) (f X')) ∧ (∀ X, P X → AdvEq (f X) (g X)) :=
    fun h => ⟨fun hX' hXX' => advEqW_true_iff.mp (h.1 hX' hXX'),
      fun X hX => advEqW_true_iff.mp (h.2 X hX)⟩
  let closeCka := fun rDyn R_cl hNat hEv hEc hWOp
      (hQ : ∀ Z : Fig8AdvDF Pt ℓ, (qbClasses Pt ℓ 0 q).df Z →
        IsQueryBoundP ((fig8ToSessOps K decT R_cl).eval (fun _ => Z) ())
          (fun qy => qy.isRight = true) (2 + 2 * q)) hFit =>
    toEq (dynOuterDF_congr_and_agree_of_nat (n := n) (qep := qep) (q := q) (qOut := 2 + 2 * q)
      (fun _ _ => True) (ckaWireBij ℓ Pt) (ckaTarget_fwdU ℓ Pt) hWin hPtF C K idA idB Dh
      encPt encT decT (ckaSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := 0) w (pos_of_ramWordWindow hWin)
        (sessOpAnsCap ℓ) ckaPrngAnsCap) rDyn R_cl
      (chalA := fun g₀ x y => sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := 0) (ckaWireBij ℓ Pt) ckaPrngAnsCap (.inr (.inr g₀)) x y)
      (fun hP g₀ x => cka_chalAns_opCap hP (sessOpAnsCap ℓ) g₀ x default)
      (fun hP g₀ x y _ => cka_chalAns_opCap hP (sessOpAnsCap ℓ) g₀ x y) hNat hEv hEc hWOp
      (fun Z hZ => by have h0 := hQ Z (df0_of_isQueryBoundP hZ); rwa [fig8ToSessOps_eval] at h0) hFit)
  let closePrng := fun rDyn R_cl hNat hEv hEc hWOp
      (hQ : ∀ Z : Fig8AdvDF Pt ℓ, (qbClasses Pt ℓ 0 q).df Z →
        IsQueryBoundP ((fig8ToSessOps K decT R_cl).eval (fun _ => Z) ())
          (fun qy => qy.isRight = true) (min (2 + 2 * q) (q + 3))) hFit =>
    toEq (dynOuterDF_congr_and_agree_of_nat (n := n) (qep := qep) (q := q)
      (qOut := min (2 + 2 * q) (q + 3)) (fun _ _ => True) (prngWireBij ℓ Pt) (prngTarget_fwdU ℓ Pt)
      hWin hPtF C K idA idB Dh encPt encT decT (prngSessQueryCode_opCap (C := C) (K := K)
        (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := 0) w
        (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) ckaPrngAnsCap) rDyn R_cl
      (chalA := fun g₀ x y => sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := 0) (prngWireBij ℓ Pt) ckaPrngAnsCap (.inr (.inr g₀)) x y)
      (fun _ g₀ x => prng_chalAns_opCap (sessOpAnsCap ℓ) g₀ x default)
      (fun _ g₀ x y _ => prng_chalAns_opCap (sessOpAnsCap ℓ) g₀ x y) hNat hEv hEc hWOp
      (fun Z hZ => by have h0 := hQ Z (df0_of_isQueryBoundP hZ); rwa [fig8ToSessOps_eval] at h0) hFit)
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_,
    fun tL htL par => ?_, fun tL htL par t ht => ?_⟩
  · obtain ⟨Rd, hNat, _⟩ := dynBCka2_natCodecHolesRB hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT 0 t ht
    exact closeCka _ _ ⟨Rd, hNat⟩
      (fun Z => dynBCka_eval ℓ C K idA idB Dh encPt encT decT 0 qep q (some (t - 2)) t (fun _ => Z))
      (dynSinglePair_B_cka C K idA idB Dh encPt encT decT 0 qep q (some (t - 2)) t).echoEval
      (dynBCka2_wOpSamp_le C K Dh encPt encT decT 0 t ht) (hQOut.B_cka2 t ht)
      (v1SessionRedsHaltedClamped_B_cka_dslRedWFit hWin hq32 hW hPtF C K idA idB Dh encPt encT decT 0 (some (t - 2)) t)
  · obtain ⟨Rd, hNat, _⟩ := dynBPrng2_natCodecHolesRB hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT 0 t ht
    exact closePrng _ _ ⟨Rd, hNat⟩
      (fun Z => dynBPrng_eval ℓ C K idA idB Dh encPt encT decT 0 qep q (some (t - 2)) t (fun _ => Z))
      (dynSinglePair_B_prng C K idA idB Dh encPt encT decT 0 qep q (some (t - 2)) t).echoEval
      (dynBPrng2_wOpSamp_le C K Dh encPt encT decT 0 t ht) (hQOut.B_prng2 t ht)
      (v1SessionRedsHaltedClamped_B_prng_dslRedWFit hWin hq32 hW hPtF C K idA idB Dh encPt encT decT 0 (some (t - 2)) t)
  · obtain ⟨Rd, hNat, _⟩ := dynBCka3_natCodecHolesRB hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT 0 t ht
    exact closeCka _ _ ⟨Rd, hNat⟩
      (fun Z => dynBCka_eval ℓ C K idA idB Dh encPt encT decT 0 qep q (some (t - 3)) t (fun _ => Z))
      (dynSinglePair_B_cka C K idA idB Dh encPt encT decT 0 qep q (some (t - 3)) t).echoEval
      (dynBCka3_wOpSamp_le C K Dh encPt encT decT 0 t ht) (hQOut.B_cka3 t ht)
      (v1SessionRedsHaltedClamped_B_cka_dslRedWFit hWin hq32 hW hPtF C K idA idB Dh encPt encT decT 0 (some (t - 3)) t)
  · obtain ⟨Rd, hNat, _⟩ := dynBPrng3_natCodecHolesRB hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT 0 t ht
    exact closePrng _ _ ⟨Rd, hNat⟩
      (fun Z => dynBPrng_eval ℓ C K idA idB Dh encPt encT decT 0 qep q (some (t - 3)) t (fun _ => Z))
      (dynSinglePair_B_prng C K idA idB Dh encPt encT decT 0 qep q (some (t - 3)) t).echoEval
      (dynBPrng3_wOpSamp_le C K Dh encPt encT decT 0 t ht) (hQOut.B_prng3 t ht)
      (v1SessionRedsHaltedClamped_B_prng_dslRedWFit hWin hq32 hW hPtF C K idA idB Dh encPt encT decT 0 (some (t - 3)) t)
  · obtain ⟨Rd, hNat, _⟩ := dynBCkaU_natCodecHolesRB hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT 0 tL htL par
    exact closeCka _ _ ⟨Rd, hNat⟩
      (fun Z => dynBCkaU_eval ℓ C K idA idB Dh encPt encT decT 0 qep q tL par (fun _ => Z))
      (dynSinglePair_B_cka_u C K idA idB Dh encPt encT decT 0 qep q tL par).echoEval
      (dynBCkaU_wOpSamp_le C K Dh encPt encT decT 0 tL htL par) (hQOut.B_cka_u tL htL par)
      (v1SessionRedsHaltedClamped_B_cka_u_dslRedWFit hWin hq32 hW hPtF C K idA idB Dh encPt encT decT 0 tL par)
  · obtain ⟨Rd, hNat, _⟩ := dynBPrngU_natCodecHolesRB hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT 0 tL htL par t ht
    exact closePrng _ _ ⟨Rd, hNat⟩
      (fun Z => dynBPrngU_eval ℓ C K idA idB Dh encPt encT decT 0 qep q tL par t (fun _ => Z))
      (dynSinglePair_B_prng_u C K idA idB Dh encPt encT decT 0 qep q tL par t).echoEval
      (dynBPrngU_wOpSamp_le C K Dh encPt encT decT 0 tL htL par t ht) (hQOut.B_prng_u tL htL par t ht)
      (v1SessionRedsHaltedClamped_B_prng_u_dslRedWFit hWin hq32 hW hPtF C K idA idB Dh encPt encT decT 0 tL par t)

end SimHolesAndMapsCongr

end Computational.Proofs.WordRAM.Session.OuterDFDynSingleHoles
