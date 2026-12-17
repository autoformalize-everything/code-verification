/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.BankedSessionSpecs -- proof-setup: allow-public-import SessAdv1Spec, sessAllPrimCap, and sess* budgets appear in exported signatures
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers -- proof-setup: allow-public-import dynFig8XS appears in exported signatures
public import Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight -- proof-setup: allow-public-import dynSessionRAMRedsTight, dynHop2CoinParamsTight, and dynHop2PtPrfParamsTight appear in exported signatures
public import Computational.Proofs.WordRAM.Session.LinkInst -- proof-setup: allow-public-import pos_of_ramWordWindow appears in exported signatures
public import Computational.Proofs.WordRAM.Session.SessionAllPrimCap -- proof-setup: allow-public-import sessAllPrimCap appears in exported signatures
public import Computational.Proofs.WordRAM.Session.SpkCompile -- proof-setup: allow-public-import SessBaseRedParams and SessCoinBaseRedParams appear in exported signatures
public import Computational.Specifications.LibsignalCli.CliBudgets
import Computational.Proofs.CryptoGames.SM.Theorem1
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgeBucketPRNGDefs
import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedReds
import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2
import Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNEReds
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.ReductionDsl.PureAuxMacroLift
import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperBucketFS
import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperCKA
import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperPRNG
import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperSim
import Computational.Proofs.SessionCostedFig8.Bundles
import Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase
import Computational.Proofs.SessionCostedFig8.DFProgBoundsPaper
import Computational.Proofs.SessionCostedFig8.DFProgBucketBounds
import Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CanonQueries
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.CompileCodec
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt
import Computational.Proofs.WordRAM.Compile.Transducer
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Native.BitsWr
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Session.AutoSessBankedCore
import Computational.Proofs.WordRAM.Session.AutoSessBankedStage34
import Computational.Proofs.WordRAM.Session.BankedSessionCanonQ
import Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ
import Computational.Proofs.WordRAM.Session.BankedSessionSpecsS4DFCore
import Computational.Proofs.WordRAM.Session.BankedSessionSpecsS4DFTightExtra
import Computational.Proofs.WordRAM.Session.BankedSessionSpecsS4DFTightExtraFs
import Computational.Proofs.WordRAM.Session.ChallSimDFInst
import Computational.Proofs.WordRAM.Session.ClassesInst
import Computational.Proofs.WordRAM.Session.DynIdBase
import Computational.Proofs.WordRAM.Session.DynIdsCompile
import Computational.Proofs.WordRAM.Session.DynIdsFsSim
import Computational.Proofs.WordRAM.Session.DynSessionSlices
import Computational.Proofs.WordRAM.Session.Fig8AstOps
import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs
import Computational.Proofs.WordRAM.Session.Fig8Compile
import Computational.Proofs.WordRAM.Session.Fig8DynFsAuthHoles
import Computational.Proofs.WordRAM.Session.Fig8DynNoChalLoops
import Computational.Proofs.WordRAM.Session.Fig8DynSessionBudgets
import Computational.Proofs.WordRAM.Session.Fig8DynSessionBudgetsCore
import Computational.Proofs.WordRAM.Session.Fig8DynSingleHoles
import Computational.Proofs.WordRAM.Session.Fig8DynTightOutAndQDom
import Computational.Proofs.WordRAM.Session.Fig8ExtCode
import Computational.Proofs.WordRAM.Session.Fig8LiftCosts
import Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped
import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs
import Computational.Proofs.WordRAM.Session.Fig8PhaseCost
import Computational.Proofs.WordRAM.Session.Fig8RedParamsInst
import Computational.Proofs.WordRAM.Session.Fig8RegimeSimFs
import Computational.Proofs.WordRAM.Session.Fig8SimAssembler
import Computational.Proofs.WordRAM.Session.Fig8SimBridge
import Computational.Proofs.WordRAM.Session.Fig8WireBij
import Computational.Proofs.WordRAM.Session.LiftCompile
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.NatFieldsFit
import Computational.Proofs.WordRAM.Session.OuterDFBankedCodeCaps
import Computational.Proofs.WordRAM.Session.OuterDFDynFsHoles
import Computational.Proofs.WordRAM.Session.OuterDFDynNoChalLoops
import Computational.Proofs.WordRAM.Session.OuterDFDynSingleHoles
import Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase
import Computational.Proofs.WordRAM.Session.OuterDFReachWFOps
import Computational.Proofs.WordRAM.Session.OuterDFSimResidualInst
import Computational.Proofs.WordRAM.Session.OuterDFSliceInst
import Computational.Proofs.WordRAM.Session.SessOpAnsCap
import Computational.Proofs.WordRAM.Session.SessionTouchedClose
import Computational.Proofs.WordRAM.Session.SessionTouchedSlices
import Computational.Proofs.WordRAM.Session.SessionTouchedSlices34
import Computational.Proofs.WordRAM.Session.SessionTouchedSlices34Fig8
import Computational.Proofs.WordRAM.Session.SessionTouchedSlices34OuterDF
import Computational.Proofs.WordRAM.Session.SessionTouchedSlices34QueryCodes
import Computational.Proofs.WordRAM.Session.SpkExtCode
import Computational.Proofs.WordRAM.Session.WireBijIso
import Computational.Proofs.WordRAM.Session.WireTransport

/-!
# Unified Slice `s3` (`#40–#49`) & `s4` Outer-DF (`#53–#59`) Engine & Closers (`BankedRegimeS4Close`)

**Not trusted.** Unified polymorphic 3-phase banked transducer engine and unconditional closers for
`SessionFig8PhaseSpecs` (`10 / 10` `s3` reductions) and `DynOuterDFPhaseSpecs` (`7 / 7` `s4`
outer-`DeliverForge` reductions) across all five target games (`CkaG`, `PrngG`, `FsG`, `Fig8G`,
`Fig8DFG`).
-/

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.PRFPRNG (FSHdrTag)
open CryptoGames.SM (admissibleLastLeakGuesses challSimDF'PaperProg_totalQueries)
open CryptoGames.SM.Construction (healEpoch implECDFShiftedPaper_hooksCKAShiftedC_queries
  implECDFShiftedPaper_hooksPRNGC_queries initCKAShiftedEStateC initFSMultiDFBucketPaperEStateC
  initPRNGEStateC_queries lookupMultiDFBucketFC redCKAAuthDFPaperBucketProg_totalQueries
  redCKAAuthDFPaperProg_totalQueries redCKAAuthDFShiftedDir2PaperProg
  redCKAAuthDFShiftedPaperGenProg redCKAAuthDFShiftedPaperProg redFSAuthDFPaperMultiBucketModeProg
  redFSAuthDFPaperMultiBucketModeProgGen redFSAuthDFPaperMultiProg_totalQueries_eq
  redPRNGAuthDFPaperBucketSplitProg redPRNGAuthDFPaperBucketSplitProgGen_totalQueries
  redPRNGAuthDFPaperProg_totalQueries redPRNGAuthDFShiftedDir2PaperProg
  redPRNGAuthDFShiftedPaperGenProg redPRNGAuthDFShiftedPaperProg rootFSMultiDFBucketPaperC)
open CryptoVerification.E2E (Bytes idsOf ratchetCostBudgetN v1SessionRedsHaltedClamped
  v1SessionRedsHaltedClamped_bounded v1SessionRedsHaltedClamped_eq v1SessionRedsHaltedRaw
  v1SessionRedsHaltedRaw_eq v1SessionRedsPaper)
open CryptoVerification.E2E.Abstract (ckaAnsBudget prngAnsBudget)
open CryptoVerification.E2E.RAM (CkaG Fig8DFG Fig8G Fig8RAMReds FsG PrngG PtPrfG SessPrimArgs
  advWire fsQ gameOf sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec OracleRAMTransducer OracleRangeCodec RAMMacros
  RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMWidthOK RAMWordWindow
  ShortAnsAt ansBudgetSum ramQueryIOK ramTime ramTime0 ramTimeK restrictAnsAt)
open MainSecurity.RAMBound (nativeWire)
open ReductionDsl (BV256 Comp CostedReduction Env Expr GameCodec Iface Ops Sig Ty
  Var atomicFig8Ops atomicSessionOps atomicSig ckaTargetIface extractPtPrfBaseIface fig8CtT
  fig8SmCodec fig8SmCodecDF fig8SmIface fig8SmIfaceDF fsaeadHeaderIface lpubT prngTargetIface)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.BankedRegimeS4Close

open Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2 (redFSAuthDFShiftedPaperMultiGenProg_totalQueries_eq)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bool_length lawfulBitCodec_bool)
open Computational.Proofs.ReductionDsl.MacroLift (dummyRed dummyRed_totalQueries guardRed)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed WireBij liftC_cost_le)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (compilePureAuxRed
  compilePureAuxRed_totalQueries_le)
open Computational.Proofs.SessionCostedFig8.Bundles (ckaDFToFig8Adapters ckaPureAuxBundle
  ckaSampMacro compileCkaDFAtomic compilePrngDFAtomic compileSmAtomic compileSmDFAtomic fig8RedsInst
  fsPureAuxBundle fsSampMacro prngPureAuxBundle prngSampMacro smDFPureAuxBundle smDFSampMacro
  smPureAuxBundle smSampMacro)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (compileFsMultiDFAtomic
  fsMultiPureAuxBundle fsMultiSampMacro fsaeadMultiAtomicIface initRouterStExpr routerQueryMacro
  substQueryRed_totalQueries_le)
open Computational.Proofs.SessionCostedFig8.DFProgBoundsPaper (challSimDF'PaperAtomicProg
  redCKAAuthDFCasePaperAtomicProg redPRNGAuthDFCasePaperAtomicProg)
open Computational.Proofs.SessionCostedFig8.DFProgBucketBounds (dummyFsDFShallowProg
  dummyFsStage2AtomicProg dummyPrngDFShallowProg
  redCKAAuthDFPaperBucketAtomicProg redPRNGAuthDFPaperBucketHybridAtomicProg)
open Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs (coinBranchRed_totalQueries_le
  redFSAuthDFCasePaperMultiAtomicProg redFSAuthDFPaperMultiAtomicProg
  redFSAuthDFPaperMultiBucketAtomicProg redFSAuthDFShiftedDir2PaperMultiAtomicProg
  redFSAuthDFShiftedPaperMultiAtomicProg)
open Computational.Proofs.SessionCostedHalt (clampDFFsRed clampDFRed clampFig8CostedReds
  clampSessionCostedReductionFamily clampSessionCostedReductions dummyFig8CostedReds
  dummyFig8SmDFRed dummyFig8SmRed)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_option_none_len)
open Computational.Proofs.WordRAM.Compile.CanonQueries (QueryCodeCanonOn WireQDom
  ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso wireQDom_mono)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (RedOps)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueryCodeOKOn)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode)
open Computational.Proofs.WordRAM.Compile.CompileRed (RedCode compilePhase phaseFuel)
open Computational.Proofs.WordRAM.Compile.CompileSim (DesSerOKG PhaseOKG RedGenOK1 compileRedB
  desSerOKG_of_desSerOK phaseOKG_of_genOKC phaseOverhead)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred Repr ValFitsW gsupp numRegs regHp
  wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.Phase (DesOK Hmax InOK InvN LayoutOK fits_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (cost_reSampC reSampC reSampI reSampR
  totalQueries_reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt (ExtOKCHaltOn)
open Computational.Proofs.WordRAM.Compile.Transducer (mkTransducer)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR
  atomicSampCodeR_ok35')
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_fig8DFG_domain
  lawful_fig8G_domain)
open Computational.Proofs.WordRAM.Link.BankedChainExec (bankSz)
open Computational.Proofs.WordRAM.Link.BankedChainStages (PhaseQSpec StagePhaseQBound
  stageQBufOKWhere)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt)
open Computational.Proofs.WordRAM.Link.TransducerCompose (simPrimAdv)
open Computational.Proofs.WordRAM.Native.BitsWr (fits_one)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf ptBitsOf_spec)
open Computational.Proofs.WordRAM.Session.AutoSessBankedCore (compQFit_true comp_queries_le_add
  comp_queries_zero_scale comp_renameM_queries_eq desSerOKG_clamped_rawHalts_wireIso
  ecEq_canonOn_exprOn ecEq_clampOKOn_exprOn ecEq_wCost_of_compXB_div
  ramPhaseHaltsStepAt_mono_post shortAnsNonemptyAt_optRange shortAnsNonemptyAt_sum
  stagePhaseQBound_of_desSerOKG_clamped_wireIso stagePhaseQBound_of_phaseOKG_wireIso
  wCost_mono_rem)
open Computational.Proofs.WordRAM.Session.AutoSessBankedStage34 (clamped_sess_hQOutSem_of_desSer
  desSerOKG_mono_gsupp dfAnsA₀_to_A_clamp fig8AnsA₀_to_A_clamp fig8SmRTSer_bits_arm0_eq
  fsAnsA₀_to_A_clamp mul_1024_wtStageExtra_le_opCap_XQ noChalInLoops_of_loopQueriesIn
  reSamp_liftFig8_phase_queries_wGame redLoopQueriesIn_isNonChalTag sessAllPrimCap_le_sessOpAnsCap
  sessChalQDomWhere sessOpOfBaseTag_ansB_le shortAnsAt_opCap_nonChal
  stageQBufOKWhere_of_sessChalQDomWhere transport_transducer_progs unclamped_sess_hQOutSem
  wFig8Game wFig8Prim wtStage_toQ_le)
open Computational.Proofs.WordRAM.Session.BankedSessionCanonQ (ckaSessQueryCode_opCap_canonOn
  dfAnsA₀_eq_on_nonChal dfClampFn dfClampFn_eq_on_nonChal dfSessQueryCode_opCap_canonClamp
  f8SessQueryCode_opCap_canonClamp fig8AnsA₀_eq_on_nonChal fig8ClampFn fig8ClampFn_eq_on_nonChal
  fsAnsA₀_eq_on_nonChal fsClampFn fsClampFn_eq_on_nonChal
  fsSessQueryCode_opCap_canonClamp isNonChalTag prngSessQueryCode_opCap_canonOn)
open Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ (QueryCodeClampOKOn)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecs (AllGameQueriesWhere SessAdv1Spec
  sessAdv1Spec_hQOutSem_of_qGame_le sessFig8AnsCap sessFig8AnsCap_pos sessFig8DFAnsCap
  sessFig8DFAnsCap_pos sessFig8DFQPred sessFig8QPred sessFsAnsCap sessFsAnsCap_pos sessFsQPred
  sessPhaseTimeK sessPhaseTimeStd sessQueryMaxCka sessQueryMaxFs sessQueryMaxPrng)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsS4DFCore (DynOuterDFTightExtra
  sessFig8DFQPred_to_outerDFQinOf)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsS4DFTightExtra (dynBCkaU_tightExtra
  dynBCka_tightExtra dynBPrngU_tightExtra dynBPrng_tightExtra dynChallSimDF_tightExtra)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsS4DFTightExtraFs (dynBFsU_tightExtra
  dynBFs_tightExtra)
open Computational.Proofs.WordRAM.Session.ChallSimDFInst (challSimDF_hxDI_outerDFXI challSimDF_pkg
  outerDFBudgetOK_ruled)
open Computational.Proofs.WordRAM.Session.ClassesInst (qbClasses)
open Computational.Proofs.WordRAM.Session.DynIdBase (defaultIdKey dynExtOps dynInTy
  elimDynComp_cost_le_two elimDynRed instDynComp_cost instDynRed pureOpLiftFig8)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynBCka dynBCkaU dynBPrng dynBPrngU
  dynChallSimDF dynFig8ChallSim dynFig8ChallSim_redOps dynFig8PrivRedB dynFig8PrivRedB_redOps
  dynFig8RedCKAAuth dynFig8RedCKAAuth_redOps dynFig8RedCKAPriv dynFig8RedCKAPrivU
  dynFig8RedCKAPrivU_redOps dynFig8RedCKAPriv_redOps dynFig8RedFSPriv dynFig8RedFSPrivCoin
  dynFig8RedFSPrivCoin_redOps dynFig8RedFSPriv_redOps dynFig8RedPRNGAuth dynFig8RedPRNGAuth_redOps
  dynFig8RedPRNGPriv dynFig8RedPRNGPriv_redOps dynFig8SingleRed dynFig8SingleRed_totalCost_le
  dynPureAuxBind dynPureAuxInit redOps_dynFig8SingleRed valFitsW_idsT)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (dynBFs dynBFsExt_inst dynBFsU
  dynBFsUExt_inst dynFig8RedFSAuth dynFig8RedFSAuthExt dynFig8RedFSAuthExt_inst
  redOps_elimDynRed_of_inst)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (compileDynFig8Red
  compileDynOuterDFRed dynChallSimDF_gen_session dynFig8CompiledReds dynFig8Dst dynFig8FB
  dynFig8HB dynFig8SmCodecCode dynFig8SmDFCodecCode dynFig8XF dynFig8XI dynFig8XS)
open Computational.Proofs.WordRAM.Session.DynSessionSlices (DynSinglePair dynSinglePair_challSim
  dynSinglePair_challSimDF dynSinglePair_privRedB)
open Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight (dynHop2CoinParamsTight
  dynHop2PtPrfParamsTight dynSessionRAMRedsTight)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (clamped_fig8_redFSAuth_redOps)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat fsCapNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (SessRedParams compileFig8Adv
  compileRedB_reSampR compileSessAdv dropSamplePtC dropSamplePtC_cost fig8ToSessOps inlOpsC
  inlOpsC_cost liftSessBaseRed liftSessBaseRed_totalQueries noSamplePt_liftC ptStbl reSampEC
  sessBaseIface sessReSampFn sessReSampWireBij withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8DynFsAuthHoles (dynRedFSAuth_natCodecHolesRB)
open Computational.Proofs.WordRAM.Session.Fig8DynNoChalLoops (RedLoopQueriesIn
  dynFig8ChallSim_re_loopQueriesIn dynFig8PrivRedB_re_loopQueriesIn
  dynFig8RedFSAuth_re_loopQueriesIn dynFig8RedFSPrivCoin_re_loopQueriesIn
  dynFig8RedFSPriv_re_loopQueriesIn)
open Computational.Proofs.WordRAM.Session.Fig8DynSessionBudgets (Fig8TransducerCodeCaps
  dynFig8ChallSim_codeCaps dynFig8PrivRedB_codeCaps dynFig8RedCKAAuth_codeCaps
  dynFig8RedCKAPrivU_codeCaps dynFig8RedCKAPriv_codeCaps dynFig8RedFSAuth_codeCaps
  dynFig8RedFSPrivCoin_codeCaps dynFig8RedFSPriv_codeCaps dynFig8RedPRNGAuth_codeCaps
  dynFig8RedPRNGPriv_codeCaps)
open Computational.Proofs.WordRAM.Session.Fig8DynSessionBudgetsCore (Fig8SyntacticQueryPkg
  dynFig8ChallSim_lifted_phaseLe dynFig8ChallSim_queryPkg dynFig8PrivRedB_lifted_phaseLe
  dynFig8PrivRedB_queryPkg dynFig8RedCKAAuth_lifted_phaseLe dynFig8RedCKAAuth_queryPkg
  dynFig8RedCKAPrivU_lifted_phaseLe dynFig8RedCKAPrivU_queryPkg dynFig8RedCKAPriv_lifted_phaseLe
  dynFig8RedCKAPriv_queryPkg dynFig8RedFSAuth_lifted_phaseLe dynFig8RedFSAuth_queryPkg
  dynFig8RedFSPrivCoin_lifted_phaseLe dynFig8RedFSPrivCoin_queryPkg
  dynFig8RedFSPriv_lifted_phaseLe dynFig8RedFSPriv_queryPkg dynFig8RedPRNGAuth_lifted_phaseLe
  dynFig8RedPRNGAuth_queryPkg dynFig8RedPRNGPriv_lifted_phaseLe dynFig8RedPRNGPriv_queryPkg
  dynFig8_semanticQOut_clamped fig8SrcCap_le_linear fig8XSTight fig8XSTight_le_dynFig8XS
  q_lt_two_pow_192_of_hq32)
open Computational.Proofs.WordRAM.Session.Fig8DynSingleHoles (dynChallSim_natCodecHolesRB_tight
  dynPrivRedB_natCodecHolesRB_tight dynRedCKAAuth_natCodecHolesRB dynRedCKAPrivU_natCodecHolesRB
  dynRedCKAPriv_natCodecHolesRB dynRedFSPrivCoin_natCodecHolesRB dynRedFSPriv_natCodecHolesRB
  dynRedPRNGAuth_natCodecHolesRB dynRedPRNGPriv_natCodecHolesRB)
open Computational.Proofs.WordRAM.Session.Fig8DynTightOutAndQDomCore (dynChallSim_tightExtra
  dynPrivRedB_tightExtra dynRedCKAAuth_tightExtra dynRedCKAPrivU_tightExtra
  dynRedCKAPriv_tightExtra dynRedPRNGAuth_tightExtra dynRedPRNGPriv_tightExtra)
open Computational.Proofs.WordRAM.Session.Fig8DynTightOutAndQDomDefs (DynFig8TightExtra)
open Computational.Proofs.WordRAM.Session.Fig8DynTightOutAndQDomFs (dynRedFSPrivCoin_tightExtra
  dynRedFSPriv_tightExtra)
open Computational.Proofs.WordRAM.Session.Fig8DynTightOutAndQDomFsAuth (dynRedFSAuth_tightExtra)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (ckaG_sigma_split
  compileExpr_sessPureExtCode_ok fig8DFG_sigma_split fig8G_sigma_split fig8UnliftedOpB
  fsG_sigma_split mkSessRedParams prngG_sigma_split reSampEC_sessBaseExtCodeC_eq reSampQC
  reSamp_liftFig8_queriesIn_flat reSamp_liftFig8_redOps sessBaseExtCodeC sessFlatTag
  sessPureExtCode sessPureOpB sessWireAnsA)
open Computational.Proofs.WordRAM.Session.Fig8LiftCosts (ratchetCostBudget_eq_native)
open Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped (atomicSessionOps_cost_pos
  postLe_sessTblL)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (Fig8DFRMatch Fig8RMatch
  fig8SmDFR_decR_eq_rdec fig8SmRTSer fig8SmRTSer_bits_arm1
  fig8SmRTSer_bits_arm2 fig8SmRTSer_bits_inl_none fig8SmR_decR_eq_rdec fig8SmSer fig8SmSerLen
  nativeWire_decodeOut_eq phaseDesCode phaseDesLen)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCost (PhaseLe fig8SrcCap)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (ckaQC fig8Delta fig8PhaseCostCap
  fig8QC fig8TS_ge_142 fig8XF fig8XI fig8XS fig8_hLayHB fig8_hQMaxFit fig8_hWidth)
open Computational.Proofs.WordRAM.Session.Fig8SimAssembler (fig8QinOf fig8QinOf_hQin)
open Computational.Proofs.WordRAM.Session.Fig8SimBridge (Fig8ROutBound fig8StepTD fig8StepTS)
open Computational.Proofs.WordRAM.Session.Fig8RegimeSimFs (fig8QinOf_valFitsW)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (ckaTarget_fwdU ckaWireBij fig8OfQ
  fig8SmDFWireBij fig8SmWireBij fsaeadHeaderWireBij fsaeadHeader_fwdU prngTarget_fwdU prngWireBij)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8AnsCap fig8DFAnsCap fsAnsCap
  sessQueryMaxF8)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (natFieldsFit)
open Computational.Proofs.WordRAM.Session.OuterDFBankedCodeCaps (DFBankIdx
  OuterDFTransducerCodeCaps dynBCkaU_codeCaps dynBCka_codeCaps dynBFsU_codeCaps dynBFs_codeCaps
  dynBPrngU_codeCaps dynBPrng_codeCaps dynChallSimDF_codeCaps)
open Computational.Proofs.WordRAM.Session.OuterDFDynFsHoles (dynBFs2_eval_isQueryBoundP_fsQ
  dynBFs2_natCodecHolesRB dynBFs2_totalQueries_le dynBFs2_wOpSamp_le
  dynBFs3_eval_isQueryBoundP_fsQ dynBFs3_natCodecHolesRB dynBFs3_totalQueries_le
  dynBFs3_wOpSamp_le dynBFsU_eval_isQueryBoundP_fsQ dynBFsU_natCodecHolesRB
  dynBFsU_totalQueries_eq dynBFsU_totalQueries_le dynBFsU_wOpSamp_le dynBFs_totalQueries_eq)
open Computational.Proofs.WordRAM.Session.OuterDFDynNoChalLoops (dynBFsU_re_loopQueriesIn
  dynBFs_re_loopQueriesIn dynChallSimDF_re_loopQueriesIn)
open Computational.Proofs.WordRAM.Session.OuterDFDynSingleHoles (dynBCka2_natCodecHolesRB
  dynBCka2_totalQueries_game_le dynBCka2_wOpSamp_le dynBCka3_natCodecHolesRB
  dynBCka3_totalQueries_game_le dynBCka3_wOpSamp_le dynBCkaU_natCodecHolesRB
  dynBCkaU_totalQueries_game_le dynBCkaU_wOpSamp_le dynBPrng2_eval_qOut dynBPrng2_natCodecHolesRB
  dynBPrng2_wOpSamp_le dynBPrng3_eval_qOut dynBPrng3_natCodecHolesRB dynBPrng3_wOpSamp_le
  dynBPrngU_eval_qOut dynBPrngU_natCodecHolesRB dynBPrngU_wOpSamp_le dynChallSimDF_hDelta
  dynChallSimDF_hLay dynChallSimDF_totalQueries_game_le dynChallSimDF_wOpSamp_le
  dynDFSimPkg_to_natCodecHolesRB_with_outMatch dynFig8SingleRed_totalQueries_eq)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase (nativeRC_reSampR)
open Computational.Proofs.WordRAM.Session.OuterDFReachWFOps (v1SessionRedsHaltedClamped_B_cka_redOps
  v1SessionRedsHaltedClamped_B_cka_u_redOps v1SessionRedsHaltedClamped_B_fs_redOps
  v1SessionRedsHaltedClamped_B_fs_u_redOps v1SessionRedsHaltedClamped_B_prng_redOps
  v1SessionRedsHaltedClamped_B_prng_u_redOps v1SessionRedsHaltedClamped_challSimDF_redOps)
open Computational.Proofs.WordRAM.Session.OuterDFSimResidualInst (dfStepTS_le_outerDFTS
  outerDFQinOf outerDFQinOf_hQin)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (fits_fig8AnsCap fits_fig8CapNat
  fits_fig8DFAnsCap fits_fsAnsCap fits_fsCapNat fits_outerPrimCap nativeRC_phaseOverhead_sum
  outerDFDelta outerDFTD outerDFTS outerDFXF outerDFXI outerDFXS outerDF_hWidth
  outerDF_phaseOverhead_le_ratchetCostBudgetN outerDst outerFB outerHB outerPhaseCostCap)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (ckaChalAnsA_opCap ckaPrngAnsCap
  ckaSessQueryCode_opCap cka_chalAns_opCap dfChalAnsA_opCap dfSessQueryCode_opCap
  dfSessQueryCode_opCap_okOn f8SessQueryCode_opCap_okOn fig8ChalAnsA_opCap fig8RedGenOK1_cka_opCap
  fig8RedGenOK1_df_opCap fig8RedGenOK1_f8_opCap fig8RedGenOK1_fs_opCap fig8RedGenOK1_prng_opCap
  fits_ckaPrngAnsCap fits_sessOpAnsCap fsChalAnsA_opCap fsSessQueryCode_opCap
  fsSessQueryCode_opCap_okOn mkSessQueryCodeOfChal_opCap prngChalAnsA_opCap
  prngSessQueryCode_opCap prng_chalAns_opCap sessAnsPred_opCap sessOpAnsCap sessOpOfBaseTag)
open Computational.Proofs.WordRAM.Session.SessionAllPrimCap (sessAllPrimCap_le_opCap)
open Computational.Proofs.WordRAM.Session.SessionTouchedClose (compileComp_sessPureExtCode_ok35HT
  nativeRC_finish_touched_lt nativeRC_init_touched_lt sessionRAMTimeMax_four_mul_lt_bankSize)
open Computational.Proofs.WordRAM.Session.SessionTouchedSlices (RAMPhaseRawHaltsAt
  nativeRC_phases_haltStep_of_raw_halts)
open Computational.Proofs.WordRAM.Session.SessionTouchedSlices34 (Fig8InitDesSpec
  desSerOKG_nativeRC_finish_34 desSerOKG_nativeRC_handle_34 desSerOK_nativeRC_init_34
  dynFig8SmCodecCode_ccEq fig8InitDesSpec_dynInUnit fig8SmCodecCode_step_desOKT65
  fig8SmRSerCode_serNatOKPT_outBound fig8SmSer_bool_serNatOKPT fig8SmSer_unit_serNatOKPT
  inOK_of_len_le_34 phaseDesCode_bool_desOKT ramPhaseRawHaltsAt_of_phaseOKG_wireIso
  shortAnsAt_le_sessWireAnsA)
open Computational.Proofs.WordRAM.Session.SessionTouchedSlices34Fig8 (compOps_mono_34
  fig8Slice_phases_haltStep_of_ext)
open Computational.Proofs.WordRAM.Session.SessionTouchedSlices34OuterDF (dynFig8SmDFCodecCode_ccEq
  fig8SmDFCodecCode_step_desOKT65 outerDFSlice_phases_haltStep_of_ext)
open Computational.Proofs.WordRAM.Session.SessionTouchedSlices34QueryCodes (ckaSessExtCodeC_extOKCHaltOn_closed
  dfSessExtCodeC_extOKCHaltOn_closed f8SessExtCodeC_extOKCHaltOn_closed
  fsSessExtCodeC_extOKCHaltOn_closed prngSessExtCodeC_extOKCHaltOn_closed)
open Computational.Proofs.WordRAM.Session.SpkCompile (SessBaseRedParams SessCoinBaseRedParams)
open Computational.Proofs.WordRAM.Session.SpkExtCode (NatCodecHolesRB SerNatOKP blockAt_finN_des
  blockAt_finN_ser blockAt_initN_des blockAt_initN_ser blockAt_stepN_des blockAt_stepN_ser
  nativeRC sessLiftOpPred)
open Computational.Proofs.WordRAM.Session.WireBijIso (WireIso.ofBij)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso)

/-! ## §0. Shared `SessPrimArgs` Abbreviations -/

section SharedAbbrevs

variable {ℓ w : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

private abbrev f8Ops (P : SessPrimArgs ℓ Pt) :=
  atomicSessionOps ℓ Pt P.C P.K P.Dh P.encPt P.encT P.decT P.lam

private abbrev f8BaseI (P : SessPrimArgs ℓ Pt) {ιW : Type} {W : OracleSpec ιW}
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) :=
  sessBaseIface ℓ Pt W P.C P.K P.Dh P.encPt P.encT P.decT P.lam I

private abbrev f8ReFn [BitCodec Pt] (P : SessPrimArgs ℓ Pt) {ιW : Type} {W : OracleSpec ιW}
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w) :=
  sessReSampFn ℓ Pt W P.C P.K P.Dh P.encPt P.encT P.decT P.lam I w hw0

private abbrev f8JRe [BitCodec Pt] (P : SessPrimArgs ℓ Pt) {ιW : Type} {W : OracleSpec ιW}
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w) :=
  reSampI (f8BaseI P I) (f8ReFn P I hw0)

private abbrev f8BR [BitCodec Pt] (P : SessPrimArgs ℓ Pt) {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hw0 : 0 < w) (wb : WireBij W I) :=
  sessReSampWireBij ℓ Pt W P.C P.K P.Dh P.encPt P.encT P.decT P.lam I w hw0 wb

private abbrev f8E [BitCodec Pt] (P : SessPrimArgs ℓ Pt) (w : ℕ) :=
  sessPureExtCode ℓ Pt P.C P.K P.Dh P.encPt P.encT P.decT P.lam w

private abbrev f8ECRe [BitCodec Pt] (P : SessPrimArgs ℓ Pt) {ιW : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hw0 : 0 < w) (qc : QueryCode (f8BaseI P I)) :=
  reSampEC (f8ReFn P I hw0) (sessBaseExtCodeC w hw0 qc)

private abbrev f8FlatTag (P : SessPrimArgs ℓ Pt) {ιW : Type} {W : OracleSpec ιW}
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) : (f8BaseI P I).Tag → Prop :=
  fun g => sessFlatTag (C := P.C) (K := P.K) (Dh := P.Dh) (encPt := P.encPt) (encT := P.encT)
    (decT := P.decT) (lam := P.lam) (I := I) g = true

private abbrev f8WireAnsA [BitCodec Pt] (P : SessPrimArgs ℓ Pt) {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] [OracleRangeCodec W]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (wb : WireBij W I) :=
  sessWireAnsA (C := P.C) (K := P.K) (Dh := P.Dh) (encPt := P.encPt) (encT := P.encT)
    (decT := P.decT) (lam := P.lam) wb

private abbrev f8AnsPred [BitCodec Pt] (P : SessPrimArgs ℓ Pt) {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] [OracleRangeCodec W]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (wb : WireBij W I) :=
  sessAnsPred_opCap (C := P.C) (K := P.K) (Dh := P.Dh) (encPt := P.encPt) (encT := P.encT)
    (decT := P.decT) (lam := P.lam) wb (sessOpAnsCap ℓ)

private abbrev f8Red (P : SessPrimArgs ℓ Pt) {ιIn : Type} {G_in : OracleSpec ιIn}
    (Cd_in : GameCodec (atomicSig ℓ Pt) G_in) {ιW : Type} {W : OracleSpec ιW}
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) :=
  CostedReduction (atomicFig8Ops ℓ Pt P.C P.Dh P.encPt P.encT P.lam) (withAtomicSmp I)
    G_in Cd_in (dynInTy .unit) .unit .bool .bool

private abbrev f8RRe [BitCodec Pt] (P : SessPrimArgs ℓ Pt) {ιIn : Type} {G_in : OracleSpec ιIn}
    {Cd_in : GameCodec (atomicSig ℓ Pt) G_in} {ιW : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hw0 : 0 < w) (R₀ : f8Red P Cd_in I) :=
  reSampR (f8ReFn P I hw0)
    (liftSessBaseRed ℓ Pt W P.C P.K P.Dh P.encPt P.encT P.decT P.lam I (fig8ToSessOps P.K P.decT R₀))

private abbrev f8QSpec [BitCodec Pt] (P : SessPrimArgs ℓ Pt) {ιW : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hw0 : 0 < w) {Γ t}
    (cm : Comp (f8Ops P) (f8JRe P I hw0) Γ t) (xE : ℕ) : PhaseQSpec :=
  { qPrim := Comp.queries (I := f8JRe P I hw0)
      (wFig8Prim W P.C P.K P.Dh P.encPt P.encT P.decT P.lam I) (fun _ => 0) cm
    qGame := Comp.queries (I := f8JRe P I hw0)
      (wFig8Game W P.C P.K P.Dh P.encPt P.encT P.decT P.lam I) (fun _ => 0) cm
    bPrimWords := 512, wPrimExtra := xE / 1024 }

private abbrev qcCka [BitCodec Pt] [Inhabited Pt] (P : SessPrimArgs ℓ Pt) (hw0 : 0 < w) :=
  ckaSessQueryCode_opCap (ℓ := ℓ) (C := P.C) (K := P.K) (Dh := P.Dh) (encPt := P.encPt)
    (encT := P.encT) (decT := P.decT) (lam := P.lam) w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap

private abbrev qcPrng [BitCodec Pt] (P : SessPrimArgs ℓ Pt) (hw0 : 0 < w) :=
  prngSessQueryCode_opCap (ℓ := ℓ) (C := P.C) (K := P.K) (Dh := P.Dh) (encPt := P.encPt)
    (encT := P.encT) (decT := P.decT) (lam := P.lam) w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap

private abbrev qcFs [BitCodec Pt] (P : SessPrimArgs ℓ Pt) (hw0 : 0 < w) (n q : ℕ) :=
  fsSessQueryCode_opCap (ℓ := ℓ) (C := P.C) (K := P.K) (Dh := P.Dh) (encPt := P.encPt)
    (encT := P.encT) (decT := P.decT) (lam := P.lam) w hw0 (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat

private abbrev qcF8 [BitCodec Pt] [Inhabited Pt] (P : SessPrimArgs ℓ Pt) (hw0 : 0 < w) (n q : ℕ) :=
  fig8QC (ℓ := ℓ) (Pt := Pt) P.C P.K P.Dh P.encPt P.encT P.decT P.lam w hw0 n q

private abbrev qcDF [BitCodec Pt] [Inhabited Pt] (P : SessPrimArgs ℓ Pt) (hw0 : 0 < w) (n q : ℕ) :=
  dfSessQueryCode_opCap (ℓ := ℓ) (C := P.C) (K := P.K) (Dh := P.Dh) (encPt := P.encPt)
    (encT := P.encT) (decT := P.decT) (lam := P.lam) w hw0 (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n)
    fig8CapNat

private abbrev ansCka [BitCodec Pt] (P : SessPrimArgs ℓ Pt) :=
  ckaChalAnsA_opCap (ℓ := ℓ) (C := P.C) (K := P.K) (Dh := P.Dh) (encPt := P.encPt) (encT := P.encT)
    (decT := P.decT) (lam := P.lam) (sessOpAnsCap ℓ) ckaPrngAnsCap

private abbrev ansPrng [BitCodec Pt] (P : SessPrimArgs ℓ Pt) :=
  prngChalAnsA_opCap (ℓ := ℓ) (C := P.C) (K := P.K) (Dh := P.Dh) (encPt := P.encPt) (encT := P.encT)
    (decT := P.decT) (lam := P.lam) (sessOpAnsCap ℓ) ckaPrngAnsCap

private abbrev ansFs [BitCodec Pt] (P : SessPrimArgs ℓ Pt) (w n q : ℕ) :=
  fsChalAnsA_opCap (ℓ := ℓ) (C := P.C) (K := P.K) (Dh := P.Dh) (encPt := P.encPt) (encT := P.encT)
    (decT := P.decT) (lam := P.lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat

private abbrev ansF8 [BitCodec Pt] [Inhabited Pt] (P : SessPrimArgs ℓ Pt) (w n q : ℕ) :=
  fig8ChalAnsA_opCap (ℓ := ℓ) (C := P.C) (K := P.K) (Dh := P.Dh) (encPt := P.encPt) (encT := P.encT)
    (decT := P.decT) (lam := P.lam) w (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat

private abbrev ansDF [BitCodec Pt] [Inhabited Pt] (P : SessPrimArgs ℓ Pt) (w n q : ℕ) :=
  dfChalAnsA_opCap (ℓ := ℓ) (C := P.C) (K := P.K) (Dh := P.Dh) (encPt := P.encPt) (encT := P.encT)
    (decT := P.decT) (lam := P.lam) w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat

end SharedAbbrevs

/-! ## §1. Arithmetic, Cost-Lift, Output Round-Trip, & Transducer Fuel Bridges -/

private theorem ratch_quad_le (q qep : ℕ) :
    102400000 * (q + 1) ^ 2 ≤ ratchetCostBudgetN q (qep + 1) := by
  unfold ratchetCostBudgetN maxForwardJumps; norm_num
  nlinarith [Nat.zero_le (Nat.log 2 (qep + 1))]

private theorem sessionRAMTimeMax_ge_quad (ℓ qep q n : ℕ) :
    65536 * (102400000 * (q + 3) ^ 2) + 1024 * (q + 3) * (n + 1) ≤
      sessionRAMTimeMax ℓ qep q n := by
  have hR := ratch_quad_le (q + 2) qep
  unfold sessionRAMTimeMax ramTime ramTimeK ramQueryIOK ramTime0; nlinarith

private theorem wPrimExtra_sum_le_ratch {qep q n xI xS xF : ℕ}
    (hI : xI / 1024 ≤ 1024000000 + 4194304 * (q + 2))
    (hS : xS / 1024 ≤ n + 1024000000 + 4294967296 * (q + 2))
    (hF : xF / 1024 ≤ 32768) :
    xI / 1024 + q * (xS / 1024) + xF / 1024 ≤
      64 * ratchetCostBudgetN q (qep + 1) + 4 * (q + 1) * (n + 1) := by
  have hR := ratch_quad_le q qep; have hqS := Nat.mul_le_mul_left q hS; nlinarith

private theorem expr_renameM_cost_eq {S : Sig} {O : Ops S} {Γ Δ : List (Ty S)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (e : Expr O Γ t) :
    (Expr.renameM ξ e).cost = e.cost := by
  induction e generalizing Δ <;> simp only [Expr.renameM, Expr.cost, *]

private theorem comp_renameM_cost_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    {t : Ty S} (c : Comp O I Γ t) : (Comp.renameM ξ c).cost = c.cost := by
  induction c generalizing Δ <;> simp only [Comp.renameM, Comp.cost, expr_renameM_cost_eq, *]

private theorem fig8BankCeiling_le_bankSz {ℓ w n qep q : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    Hmax (dynFig8HB ℓ n) (fig8Delta ℓ w n q) q + fig8StepTS ℓ w n q ≤ bankSz w := by
  have hBank := sessionRAMTimeMax_four_mul_lt_bankSize hWin.1 hW
  have hTimeGe := sessionRAMTimeMax_ge_quad ℓ qep q n; have ⟨_, hw192⟩ := hWin
  have hCeil : Hmax (dynFig8HB ℓ n) (fig8Delta ℓ w n q) q + fig8StepTS ℓ w n q ≤
      4 * (2 * sessionRAMTimeMax ℓ qep q n + n + 2) := by
    dsimp only [Hmax, dynFig8HB, Fig8RedParamsInst.fig8HB, Fig8RedParamsInst.fig8FB, fig8Delta,
      Fig8RedParamsInst.fig8TD, fig8StepTD, fig8PhaseCostCap, fig8XS, fig8StepTS, sessQueryMaxF8]
    have hℓQ := Nat.mul_le_mul_right (q + 2) hℓ.le
    have hwQ := Nat.mul_le_mul_right (q + 2) hw192; have hwℓ := Nat.mul_le_mul hw192 hℓ.le
    nlinarith [Nat.zero_le (q * q), Nat.zero_le (q * n), Nat.zero_le q, Nat.zero_le n,
      Nat.zero_le ℓ, Nat.zero_le (q * ℓ), Nat.zero_le (w * q)]
  exact hCeil.trans (Nat.le_of_lt hBank)

private theorem outerDFBankCeiling_le_bankSz {ℓ w n qep q : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    Hmax (outerHB ℓ n) (outerDFDelta ℓ n q) q + outerDFTS ℓ n q ≤ bankSz w := by
  have hBank := sessionRAMTimeMax_four_mul_lt_bankSize hWin.1 hW
  have hTimeGe := sessionRAMTimeMax_ge_quad ℓ qep q n
  have hTS : outerDFTS ℓ n q ≤ 200 * n + 8192 * ℓ + 2 ^ 40 * (q + 2) + 2048 := by
    rcases q with _ | m <;> dsimp only [outerDFTS] <;>
      simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false] <;> nlinarith
  have hCeil : Hmax (outerHB ℓ n) (outerDFDelta ℓ n q) q + outerDFTS ℓ n q ≤
      4 * (2 * sessionRAMTimeMax ℓ qep q n + n + 2) := by
    dsimp only [Hmax, outerHB, outerFB, outerDFDelta, outerDFTD, outerPhaseCostCap, outerDFXS,
      sessQueryMaxF8]
    have hℓQ := Nat.mul_le_mul_right (q + 2) hℓ.le
    nlinarith [Nat.zero_le (q * q), Nat.zero_le (q * n), Nat.zero_le q, Nat.zero_le n,
      Nat.zero_le ℓ]
  exact hCeil.trans (Nat.le_of_lt hBank)

private theorem outerDF_tight_phaseOverhead_le_700 {ℓ qep q n : ℕ} (hℓ : ℓ < 10 ^ 6) :
    (q + 2) * (outerDFTD ℓ n + outerDFTS ℓ n q) +
      outerDFXI ℓ q + q * (330 * n + 2 ^ 20 * ℓ + 2 ^ 42 * (q + 2)) + outerDFXF + (27 + 15 * q) ≤
      64836 * ratchetCostBudgetN q (qep + 1) + 700 * (q + 1) * (n + 1) := by
  have hR := Nat.mul_le_mul_left 64836 (ratch_quad_le q qep)
  have hℓQ := Nat.mul_le_mul_right (q + 2) hℓ.le
  rcases q with _ | m
  · dsimp only [outerDFTD, outerDFTS, outerDFXI, outerDFXF]; simp only [↓reduceIte]; nlinarith
  · dsimp only [outerDFTD, outerDFTS, outerDFXI, outerDFXF]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have hℓM := Nat.mul_le_mul_left (m + 1) hℓ.le
    nlinarith [Nat.zero_le (m * m), Nat.zero_le (m * n), Nat.zero_le m, Nat.zero_le n,
      Nat.zero_le ℓ]

private theorem domain_encode_inj {α : Type} [BitCodec α] (hLaw : LawfulBitCodec α)
    {a b : α} (heq : BitCodec.encode b = BitCodec.encode a) : a = b := by
  have h1 := hLaw a []; have h2 := hLaw b []
  rw [List.append_nil] at h1 h2; rw [heq, h1] at h2
  exact congrArg Prod.fst (Option.some.inj h2)

private theorem liftReC_cost_le_twenty {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w) (P : SessPrimArgs ℓ Pt)
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {rIn : Ty (atomicSig ℓ Pt)}
    (R_id : CostedReduction (atomicFig8Ops ℓ Pt P.C P.Dh P.encPt P.encT P.lam) (withAtomicSmp I)
      (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) rIn .unit .bool .bool) :
    let R_re := reSampR (f8ReFn P I hw0)
      (liftSessBaseRed ℓ Pt W P.C P.K P.Dh P.encPt P.encT P.decT P.lam I
        (fig8ToSessOps P.K P.decT R_id))
    ∀ q, R_re.totalCost q ≤ 20 * R_id.totalCost q := by
  intro R_re q
  have hP20 : ∀ {Γ t} (cm : Comp (atomicFig8Ops ℓ Pt P.C P.Dh P.encPt P.encT P.lam)
      (withAtomicSmp I) Γ t),
      (reSampC (f8ReFn P I hw0) (dropSamplePtC
        (Computational.Proofs.ReductionDsl.OpQuery.liftC (withAtomicSmp I)
          (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W P.C P.K P.Dh P.encPt P.encT P.decT P.lam)
          (ptStbl ℓ Pt W I) (inlOpsC (inlOpsC cm))) (noSamplePt_liftC W I _ _))).cost ≤
      20 * cm.cost := fun cm => by
    rw [cost_reSampC]
    have e2 := liftC_cost_le (I := withAtomicSmp I) (E := TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (stbl := ptStbl ℓ Pt W I)
      (atomicSessionOps_cost_pos (ℓ := ℓ) (Pt := Pt) (C := P.C) (K := P.K) (Dh := P.Dh)
        (encPt := P.encPt) (encT := P.encT) (decT := P.decT) (lam := P.lam))
      (postLe_sessTblL ℓ Pt W P.C P.K P.Dh P.encPt P.encT P.decT P.lam) (inlOpsC (inlOpsC cm))
    simp only [inlOpsC_cost] at e2; exact (dropSamplePtC_cost _ _).trans_le e2
  have hI : R_re.init.cost ≤ 20 * R_id.init.cost := hP20 R_id.init
  have hH : R_re.handle.cost ≤ 20 * R_id.handle.cost := hP20 R_id.handle
  have hF : R_re.finish.cost ≤ 20 * R_id.finish.cost := hP20 R_id.finish
  have hMax : max (f8JRe P I hw0).uCost (R_re.handle.cost + (fig8SmCodecDF ℓ Pt).codecCost) ≤
      20 * max (withAtomicSmp I).uCost (R_id.handle.cost + (fig8SmCodecDF ℓ Pt).codecCost) :=
    max_le (le_trans (Nat.le_mul_of_pos_left _ (by decide))
      (Nat.mul_le_mul_left 20 (le_max_left _ _)))
      (le_trans (by omega) (Nat.mul_le_mul_left 20 (le_max_right _ _)))
  rw [CostedReduction.totalCost, CostedReduction.totalCost]
  have hqM := Nat.mul_le_mul_left q hMax; nlinarith

private theorem compileRedB_nativeRC_xS_progs {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut out : Ty S} (B w : ℕ) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S)
    (FB HB dst xI xS₁ xS₂ xF : ℕ) :
    let T₁ := compileRedB B w E EC R (nativeRC E EC R cc FB HB dst xI xS₁ xF)
    let T₂ := compileRedB B w E EC R (nativeRC E EC R cc FB HB dst xI xS₂ xF)
    (∃ (initP handleP finishP : RAMProgram numRegs),
      T₁ = mkTransducer initP handleP finishP T₁.tInit T₁.tStep T₁.tFin ∧
      T₂ = mkTransducer initP handleP finishP T₂.tInit T₂.tStep T₂.tFin) ∧
    (xS₁ ≤ xS₂ → T₁.tInit ≤ T₂.tInit ∧ T₁.tStep ≤ T₂.tStep ∧ T₁.tFin ≤ T₂.tFin) :=
  ⟨⟨_, _, _, rfl, rfl⟩, fun hx => ⟨le_rfl, by
    dsimp only [compileRedB, mkTransducer, nativeRC,
      Computational.Proofs.WordRAM.Session.SpkExtCode.handlePCN, phaseFuel]; omega, le_rfl⟩⟩

private theorem fig8RMatch_pair_encode_and_len {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (hLaw : LawfulBitCodec Pt) (t : (Fig8G Pt ℓ).Domain) (r : (fig8SmCodec ℓ Pt).R.denote)
    (outBits : List Bool) (hout : outBits = (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits r)
    (hm : Fig8RMatch t r) (hbnd : Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q r) :
    BitCodec.encode (⟨t, (gameOf (Fig8G Pt ℓ)).decR t outBits⟩ : Σ q', (Fig8G Pt ℓ).Range q') =
      BitCodec.encode t ++ outBits ∧
    (gameOf (Fig8G Pt ℓ)).decR t outBits = (fig8SmCodec ℓ Pt).rdec t r := by
  subst hout; have hdec := fig8SmR_decR_eq_rdec hLaw w t r hm
  refine ⟨?_, hdec⟩; rw [fig8G_sigma_split t _, hdec]; congr 1
  rcases hm with rfl | rfl | rfl | hm'
  · rw [fig8SmRTSer_bits_inl_none]; rcases t with (((_ | _) | _) | _) | _ <;> rfl
  · change _ = [false]; rcases t with (((_ | _) | _) | _) | _ <;> rfl
  · change _ = [false]; rcases t with (((_ | _) | _) | _) | _ <;> rfl
  · rcases t with (((_ | _) | _) | _) | _ <;> rcases r with ct? | (rr? | st?) <;>
      first | exact hm'.elim | exact (fig8SmRTSer_bits_arm0_eq w ct?).symm
            | exact (fig8SmRTSer_bits_arm1 w rr?).symm | exact (fig8SmRTSer_bits_arm2 w st?).symm

private theorem outerDFRMatch_pair_encode_and_len {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] (hLaw : LawfulBitCodec Pt) (t : (Fig8DFG Pt ℓ).Domain)
    (r : (fig8SmCodecDF ℓ Pt).R.denote) (outBits : List Bool)
    (hout : outBits = (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits r)
    (hm : Fig8DFRMatch t r) (hbnd : Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q r) :
    BitCodec.encode (⟨t, (gameOf (Fig8DFG Pt ℓ)).decR t outBits⟩ :
        Σ q', (Fig8DFG Pt ℓ).Range q') = BitCodec.encode t ++ outBits ∧
    (gameOf (Fig8DFG Pt ℓ)).decR t outBits = (fig8SmCodecDF ℓ Pt).rdec t r := by
  subst hout; have hdec := fig8SmDFR_decR_eq_rdec hLaw w t r hm
  refine ⟨?_, hdec⟩; rw [fig8DFG_sigma_split t _, hdec]; congr 1
  rcases hm with rfl | rfl | rfl | hm'
  · rw [fig8SmRTSer_bits_inl_none]; rcases t with ((((_ | _) | _) | _) | _) | _ <;> rfl
  · change _ = [false]; rcases t with ((((_ | _) | _) | _) | _) | _ <;> rfl
  · change _ = [false]; rcases t with ((((_ | _) | _) | _) | _) | _ <;> rfl
  · rcases t with ((((_ | _) | _) | _) | _) | _ <;> rcases r with ct? | (rr? | st?) <;>
      first | exact hm'.elim | exact (fig8SmRTSer_bits_arm0_eq w ct?).symm
            | exact (fig8SmRTSer_bits_arm1 w rr?).symm | exact (fig8SmRTSer_bits_arm2 w st?).symm

private theorem compileFig8Adv_nativeRC_reSamp {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w) (P : SessPrimArgs ℓ Pt)
    {ιIn : Type} {G_in : OracleSpec ιIn} {Cd_in : GameCodec (atomicSig ℓ Pt) G_in}
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (qc : QueryCode (f8BaseI P I))
    (R₀ : f8Red P Cd_in I) (cc : CodecCode (atomicSig ℓ Pt)) (FB HB dst xI xS xF : ℕ) :
    let E := f8E P w; let EC := sessBaseExtCodeC w hw0 qc
    let RL := liftSessBaseRed ℓ Pt W P.C P.K P.Dh P.encPt P.encT P.decT P.lam I
      (fig8ToSessOps P.K P.decT R₀)
    let EC_re := f8ECRe P hw0 qc; let R_re := f8RRe P hw0 R₀
    compileFig8Adv w (mkSessRedParams w hw0 qc (nativeRC E EC RL cc FB HB dst xI xS xF)) R₀ =
      compileRedB 35 w E EC_re R_re (nativeRC E EC_re R_re cc FB HB dst xI xS xF) := by
  intro E EC RL EC_re R_re; let f := f8ReFn P I hw0
  exact (compileRedB_reSampR f 35 w E EC RL (nativeRC E EC RL cc FB HB dst xI xS xF)).symm.trans
    (congrArg (compileRedB 35 w E EC_re R_re)
      (nativeRC_reSampR f E EC RL cc FB HB dst xI xS xF).symm)

section ArithAndProgs

variable {ℓ w n n_red qep q xS : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
  [Zero Pt] [SampleableType Pt]

/-- Tight step extra-word budget for `challSimDF` (`#53`). -/
private def outerDFXSTight (ℓ n q : ℕ) : ℕ :=
  330 * n + 2 ^ 20 * ℓ + 2 ^ 42 * (q + 2)

private theorem outerDFXSTight_le_outerDFXS (ℓ n q : ℕ) :
    outerDFXSTight ℓ n q ≤ outerDFXS ℓ n q := by
  dsimp only [outerDFXSTight, outerDFXS]; omega

/-- Dynamic `OuterDF` transducer parameterized by step extra budget `xS`. -/
private noncomputable def compileDynOuterDFRedAtXS (P : SessPrimArgs ℓ Pt) {ιW : Type}
    {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w) (n q : ℕ)
    (qc : QueryCode (f8BaseI P I)) (xS : ℕ) (R₀ : f8Red P (fig8SmCodecDF ℓ Pt) I) :
    OracleRAMTransducer :=
  compileFig8Adv w
    (mkSessRedParams w hw0 qc
      (nativeRC (f8E P w) (sessBaseExtCodeC w hw0 qc)
        (liftSessBaseRed ℓ Pt W P.C P.K P.Dh P.encPt P.encT P.decT P.lam I
          (fig8ToSessOps P.K P.decT R₀))
        (dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (outerDFTD ℓ n) (outerDFTS ℓ n q))
        (outerFB ℓ n) (outerHB ℓ n) outerDst (outerDFXI ℓ q) xS outerDFXF)) R₀

private theorem compileSessAdv_mk {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {ιG : Type} {G : OracleSpec ιG}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn : Ty (atomicSig ℓ Pt)}
    [BitCodec rIn.denote] [BitCodec aIn.denote] (B : ℕ)
    (E : ExtCode (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))
    (EC : ExtCodeC (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (rc : RedCode)
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd rIn aIn .bool .bool) :
    compileSessAdv w
      ({ B := B, E := E, EC := EC, rc := rc } :
        SessRedParams ℓ Pt W C K Dh encPt encT decT lam I) R =
      compileRedB B w E EC (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R) rc :=
  rfl

private theorem compileFig8Adv_mkSessRedParams {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (P : SessPrimArgs ℓ Pt) {ιIn : Type} {G_in : OracleSpec ιIn}
    {Cd_in : GameCodec (atomicSig ℓ Pt) G_in} {ιW : Type} {W : OracleSpec ιW}
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w) (qc : QueryCode (f8BaseI P I))
    (rc : RedCode) (R₀ : f8Red P Cd_in I) :
    compileFig8Adv w (mkSessRedParams w hw0 qc rc) R₀ =
      compileRedB 35 w (f8E P w) (sessBaseExtCodeC w hw0 qc)
        (liftSessBaseRed ℓ Pt W P.C P.K P.Dh P.encPt P.encT P.decT P.lam I
          (fig8ToSessOps P.K P.decT R₀)) rc := by
  change compileSessAdv w
    ({ B := 35, E := f8E P w, EC := sessBaseExtCodeC w hw0 qc, rc := rc } :
      SessRedParams ℓ Pt W P.C P.K P.Dh P.encPt P.encT P.decT P.lam I)
    (fig8ToSessOps P.K P.decT R₀) = _
  exact compileSessAdv_mk 35 (f8E P w) (sessBaseExtCodeC w hw0 qc) rc (fig8ToSessOps P.K P.decT R₀)

private theorem compileDynFig8Red_eq_compileRedB (P : SessPrimArgs ℓ Pt) {ιW : Type}
    {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w) (qc : QueryCode (f8BaseI P I))
    (R₀ : f8Red P (fig8SmCodec ℓ Pt) I) (xS : ℕ) :
    compileDynFig8Red P.C P.K P.Dh P.encPt P.encT P.decT P.lam I w hw0 n q qc R₀ xS =
      compileRedB 35 w (f8E P w) (sessBaseExtCodeC w hw0 qc)
        (liftSessBaseRed ℓ Pt W P.C P.K P.Dh P.encPt P.encT P.decT P.lam I
          (fig8ToSessOps P.K P.decT R₀))
        (nativeRC (f8E P w) (sessBaseExtCodeC w hw0 qc)
          (liftSessBaseRed ℓ Pt W P.C P.K P.Dh P.encPt P.encT P.decT P.lam I
            (fig8ToSessOps P.K P.decT R₀))
          (dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (fig8StepTD ℓ w n) (fig8StepTS ℓ w n q))
          (dynFig8FB ℓ n) (dynFig8HB ℓ n) dynFig8Dst (dynFig8XI ℓ q) xS dynFig8XF) := by
  change compileFig8Adv w (mkSessRedParams w hw0 qc _) R₀ = _
  exact compileFig8Adv_mkSessRedParams P I hw0 qc _ R₀

omit [Inhabited Pt] in
private theorem compileDynOuterDFRedAtXS_eq_compileRedB (P : SessPrimArgs ℓ Pt) {ιW : Type}
    {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w) (qc : QueryCode (f8BaseI P I))
    (xS : ℕ) (R₀ : f8Red P (fig8SmCodecDF ℓ Pt) I) :
    compileDynOuterDFRedAtXS P I hw0 n q qc xS R₀ =
      compileRedB 35 w (f8E P w) (sessBaseExtCodeC w hw0 qc)
        (liftSessBaseRed ℓ Pt W P.C P.K P.Dh P.encPt P.encT P.decT P.lam I
          (fig8ToSessOps P.K P.decT R₀))
        (nativeRC (f8E P w) (sessBaseExtCodeC w hw0 qc)
          (liftSessBaseRed ℓ Pt W P.C P.K P.Dh P.encPt P.encT P.decT P.lam I
            (fig8ToSessOps P.K P.decT R₀))
          (dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (outerDFTD ℓ n) (outerDFTS ℓ n q))
          (outerFB ℓ n) (outerHB ℓ n) outerDst (outerDFXI ℓ q) xS outerDFXF) :=
  compileFig8Adv_mkSessRedParams P I hw0 qc _ R₀

private theorem compileDynOuterDFRed_eq_atXS (P : SessPrimArgs ℓ Pt) {ιW : Type}
    {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w) (qc : QueryCode (f8BaseI P I))
    (R₀ : f8Red P (fig8SmCodecDF ℓ Pt) I) :
    compileDynOuterDFRed P.C P.K P.Dh P.encPt P.encT P.decT P.lam I w hw0 n q qc R₀ =
      compileDynOuterDFRedAtXS P I hw0 n q qc (outerDFXS ℓ n q) R₀ :=
  rfl

private theorem compileDynFig8Red_progs_eq_xS (P : SessPrimArgs ℓ Pt) {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w) (qc : QueryCode (f8BaseI P I))
    (R₀ : f8Red P (fig8SmCodec ℓ Pt) I) (xS₁ xS₂ : ℕ) :
    let T₁ := compileDynFig8Red P.C P.K P.Dh P.encPt P.encT P.decT P.lam I w hw0 n q qc R₀ xS₁
    let T₂ := compileDynFig8Red P.C P.K P.Dh P.encPt P.encT P.decT P.lam I w hw0 n q qc R₀ xS₂
    (∃ (initP handleP finishP : RAMProgram numRegs),
      T₁ = mkTransducer initP handleP finishP T₁.tInit T₁.tStep T₁.tFin ∧
      T₂ = mkTransducer initP handleP finishP T₂.tInit T₂.tStep T₂.tFin) ∧
    (xS₁ ≤ xS₂ → T₁.tInit ≤ T₂.tInit ∧ T₁.tStep ≤ T₂.tStep ∧ T₁.tFin ≤ T₂.tFin) := by
  dsimp only
  rw [compileDynFig8Red_eq_compileRedB (n := n) (q := q) P I hw0 qc R₀ xS₁,
      compileDynFig8Red_eq_compileRedB (n := n) (q := q) P I hw0 qc R₀ xS₂]
  exact compileRedB_nativeRC_xS_progs 35 w (f8E P w) (sessBaseExtCodeC w hw0 qc)
    (liftSessBaseRed ℓ Pt W P.C P.K P.Dh P.encPt P.encT P.decT P.lam I
      (fig8ToSessOps P.K P.decT R₀))
    (dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (fig8StepTD ℓ w n) (fig8StepTS ℓ w n q))
    (dynFig8FB ℓ n) (dynFig8HB ℓ n) dynFig8Dst (dynFig8XI ℓ q) xS₁ xS₂ dynFig8XF

private theorem compileDynOuterDFRedAtXS_progs_eq (P : SessPrimArgs ℓ Pt) {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w) (qc : QueryCode (f8BaseI P I))
    (xS : ℕ) (R₀ : f8Red P (fig8SmCodecDF ℓ Pt) I) :
    let T₁ := compileDynOuterDFRedAtXS P I hw0 n q qc xS R₀
    let T₂ := compileDynOuterDFRed P.C P.K P.Dh P.encPt P.encT P.decT P.lam I w hw0 n q qc R₀
    (∃ (initP handleP finishP : RAMProgram numRegs),
      T₁ = mkTransducer initP handleP finishP T₁.tInit T₁.tStep T₁.tFin ∧
      T₂ = mkTransducer initP handleP finishP T₂.tInit T₂.tStep T₂.tFin) ∧
    (xS ≤ outerDFXS ℓ n q → T₁.tInit ≤ T₂.tInit ∧ T₁.tStep ≤ T₂.tStep ∧ T₁.tFin ≤ T₂.tFin) := by
  dsimp only
  rw [compileDynOuterDFRed_eq_atXS (n := n) (q := q) P I hw0 qc R₀,
      compileDynOuterDFRedAtXS_eq_compileRedB (n := n) (q := q) P I hw0 qc xS R₀,
      compileDynOuterDFRedAtXS_eq_compileRedB (n := n) (q := q) P I hw0 qc (outerDFXS ℓ n q) R₀]
  exact compileRedB_nativeRC_xS_progs 35 w (f8E P w) (sessBaseExtCodeC w hw0 qc)
    (liftSessBaseRed ℓ Pt W P.C P.K P.Dh P.encPt P.encT P.decT P.lam I
      (fig8ToSessOps P.K P.decT R₀))
    (dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (outerDFTD ℓ n) (outerDFTS ℓ n q))
    (outerFB ℓ n) (outerHB ℓ n) outerDst (outerDFXI ℓ q) xS (outerDFXS ℓ n q) outerDFXF

private theorem fig8_wPrimExtra_sum_le (hℓ : ℓ < 10 ^ 6) (hxS : xS ≤ dynFig8XS ℓ n_red q) :
    dynFig8XI ℓ q / 1024 + q * (xS / 1024) + dynFig8XF / 1024 ≤
      64 * ratchetCostBudgetN q (qep + 1) + 4 * (q + 1) * (n_red + 1) :=
  wPrimExtra_sum_le_ratch
    (by dsimp only [dynFig8XI, fig8XI]; norm_num; omega)
    (by dsimp only [dynFig8XS, fig8XS] at hxS; norm_num at hxS; omega)
    (by decide)

private theorem outerDF_wPrimExtra_sum_le (hℓ : ℓ < 10 ^ 6) (hxS : xS ≤ outerDFXS ℓ n_red q) :
    outerDFXI ℓ q / 1024 + q * (xS / 1024) + outerDFXF / 1024 ≤
      64 * ratchetCostBudgetN q (qep + 1) + 4 * (q + 1) * (n_red + 1) :=
  wPrimExtra_sum_le_ratch
    (by dsimp only [outerDFXI]; norm_num; omega)
    (by dsimp only [outerDFXS] at hxS; norm_num at hxS; omega)
    (by decide)

omit [Inhabited Pt] in
private theorem dynFig8SingleRed_re_totalCost_le (hw0 : 0 < w) (P : SessPrimArgs ℓ Pt)
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (R_def : CostedReduction (atomicFig8Ops ℓ Pt P.C P.Dh P.encPt P.encT P.lam) (withAtomicSmp I)
      (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool) :
    (f8RRe P hw0 (dynFig8SingleRed R_def)).totalCost q ≤ 20 * R_def.totalCost q + 4000 := by
  have h20 := liftReC_cost_le_twenty hw0 P (dynFig8SingleRed R_def) q
  have h12 := dynFig8SingleRed_totalCost_le R_def q; dsimp only [f8RRe] at *; omega

omit [Inhabited Pt] in
private theorem elimDynRed_re_totalCost_le (hw0 : 0 < w) (P : SessPrimArgs ℓ Pt)
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (idA idB : IdentityKey)
    (R_ext : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt P.C P.Dh P.encPt P.encT P.lam))
      (withAtomicSmp I) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool)
    (R_stat : CostedReduction (atomicFig8Ops ℓ Pt P.C P.Dh P.encPt P.encT P.lam)
      (withAtomicSmp I) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool)
    (hInst : instDynRed (pureOpLiftFig8 ℓ Pt P.C P.Dh P.encPt P.encT P.lam) idA idB R_ext = R_stat) :
    (f8RRe P hw0 (elimDynRed (pureOpLiftFig8 ℓ Pt P.C P.Dh P.encPt P.encT P.lam) R_ext)).totalCost q ≤
      40 * R_stat.totalCost q + 4000 * (q + 2) := by
  subst hInst; let LiftF := pureOpLiftFig8 ℓ Pt P.C P.Dh P.encPt P.encT P.lam
  have h20 := liftReC_cost_le_twenty hw0 P (elimDynRed LiftF R_ext) q
  have hIs : (elimDynRed LiftF R_ext).init.cost ≤
      2 * (instDynRed LiftF idA idB R_ext).init.cost + 50 := by
    have := elimDynComp_cost_le_two LiftF R_ext.init; have := instDynComp_cost LiftF idA idB R_ext.init
    unfold elimDynRed instDynRed
    simp only [Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2, comp_renameM_cost_eq]; omega
  have hHs : (elimDynRed LiftF R_ext).handle.cost ≤
      2 * (instDynRed LiftF idA idB R_ext).handle.cost + 50 := by
    have := elimDynComp_cost_le_two LiftF R_ext.handle; have := instDynComp_cost LiftF idA idB R_ext.handle
    unfold elimDynRed instDynRed
    simp only [Comp.cost, Expr.cost, Expr.v0, Expr.v2, Expr.v3, comp_renameM_cost_eq]; omega
  have hFs : (elimDynRed LiftF R_ext).finish.cost ≤
      2 * (instDynRed LiftF idA idB R_ext).finish.cost + 50 := by
    have := elimDynComp_cost_le_two LiftF R_ext.finish; have := instDynComp_cost LiftF idA idB R_ext.finish
    unfold elimDynRed instDynRed
    simp only [Comp.cost, Expr.cost, Expr.v0, Expr.v2, comp_renameM_cost_eq]; omega
  have hMax : max (withAtomicSmp I).uCost
      ((elimDynRed LiftF R_ext).handle.cost + (fig8SmCodecDF ℓ Pt).codecCost) ≤
      2 * max (withAtomicSmp I).uCost
        ((instDynRed LiftF idA idB R_ext).handle.cost + (fig8SmCodecDF ℓ Pt).codecCost) + 50 :=
    max_le
      (by have := le_max_left (withAtomicSmp I).uCost
            ((instDynRed LiftF idA idB R_ext).handle.cost + (fig8SmCodecDF ℓ Pt).codecCost); omega)
      (by have := le_max_right (withAtomicSmp I).uCost
            ((instDynRed LiftF idA idB R_ext).handle.cost + (fig8SmCodecDF ℓ Pt).codecCost); omega)
  have hSrc : (elimDynRed LiftF R_ext).totalCost q ≤
      2 * (instDynRed LiftF idA idB R_ext).totalCost q + 50 * (q + 2) := by
    rw [CostedReduction.totalCost, CostedReduction.totalCost]
    have hqM := Nat.mul_le_mul_left q hMax; nlinarith
  dsimp only [LiftF, f8RRe] at *; omega

end ArithAndProgs

private theorem compileDynOuterDFRedAtXS_eq_and_tSum {ℓ w n q xS : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    (P : SessPrimArgs ℓ Pt) {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (qc : QueryCode (f8BaseI P I))
    (R₀ : f8Red P (fig8SmCodecDF ℓ Pt) I) :
    let E := f8E P w; let EC_re := f8ECRe P hw0 qc; let R_re := f8RRe P hw0 R₀
    let cc := dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (outerDFTD ℓ n) (outerDFTS ℓ n q)
    let rc_re := nativeRC E EC_re R_re cc (outerFB ℓ n) (outerHB ℓ n) outerDst (outerDFXI ℓ q)
      xS outerDFXF
    let T := compileDynOuterDFRedAtXS P I hw0 n q qc xS R₀
    T = compileRedB 35 w E EC_re R_re rc_re ∧
    T.tInit + q * T.tStep + T.tFin ≤ 35 * R_re.totalCost q +
      (phaseOverhead rc_re.init + q * phaseOverhead rc_re.step + phaseOverhead rc_re.fin) := by
  intro E EC_re R_re cc rc_re T
  have hTeq : T = compileRedB 35 w E EC_re R_re rc_re :=
    compileFig8Adv_nativeRC_reSamp hw0 P I qc R₀ cc (outerFB ℓ n) (outerHB ℓ n) outerDst
      (outerDFXI ℓ q) xS outerDFXF
  refine ⟨hTeq, ?_⟩; rw [hTeq]
  have hEq : (compileRedB 35 w E EC_re R_re rc_re).tInit +
      q * (compileRedB 35 w E EC_re R_re rc_re).tStep +
      (compileRedB 35 w E EC_re R_re rc_re).tFin =
      35 * (R_re.init.cost + q * R_re.handle.cost + R_re.finish.cost) +
        (phaseOverhead rc_re.init + q * phaseOverhead rc_re.step + phaseOverhead rc_re.fin) := by
    dsimp only [compileRedB, mkTransducer, phaseFuel, phaseOverhead]; ring
  rw [hEq, CostedReduction.totalCost]
  have hH : R_re.handle.cost ≤
      max (f8JRe P I hw0).uCost (R_re.handle.cost + (fig8SmCodecDF ℓ Pt).codecCost) :=
    le_trans (Nat.le_add_right _ _) (le_max_right _ _)
  have hqH := Nat.mul_le_mul_left q hH; nlinarith

private theorem outerDF_time_sum_le_sessPhaseTimeStd {ℓ w n_red qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hw0 : 0 < w) (hℓ : ℓ < 10 ^ 6) (P : SessPrimArgs ℓ Pt)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (qc : QueryCode (f8BaseI P I))
    (R₀ : f8Red P (fig8SmCodecDF ℓ Pt) I)
    (hTotLe : (f8RRe P hw0 R₀).totalCost q ≤ 20 * ratchetCostBudgetN q (qep + 1) + 4000 * (q + 2) ∨
      35 * (f8RRe P hw0 R₀).totalCost q ≤ 8 * 2 ^ 40 * (q + 3) ^ 2) :
    let T := compileDynOuterDFRedAtXS P I hw0 n_red q qc (outerDFXS ℓ n_red q) R₀
    T.tInit + q * T.tStep + T.tFin ≤
      sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red := by
  have ⟨_, htSum⟩ := compileDynOuterDFRedAtXS_eq_and_tSum (n := n_red) (q := q)
    (xS := outerDFXS ℓ n_red q) hw0 P I qc R₀
  have hover := (nativeRC_phaseOverhead_sum (f8E P w) (f8ECRe P hw0 qc) (f8RRe P hw0 R₀)
    (dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (outerDFTD ℓ n_red) (outerDFTS ℓ n_red q))
    (outerFB ℓ n_red) (outerHB ℓ n_red) outerDst (outerDFXI ℓ q) (outerDFXS ℓ n_red q) outerDFXF
    q).trans_le (outerDF_phaseOverhead_le_ratchetCostBudgetN (qep := qep) hℓ)
  refine htSum.trans ?_; unfold sessPhaseTimeStd
  rcases hTotLe with h20 | hQuad
  · have : 140000 * (q + 2) ≤ 8 * 2 ^ 40 * (q + 3) ^ 2 := by nlinarith
    nlinarith
  · nlinarith

private theorem outerDF_tight_time_sum_le_sessPhaseTimeK_700 {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hw0 : 0 < w) (hℓ : ℓ < 10 ^ 6) (P : SessPrimArgs ℓ Pt)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (qc : QueryCode (f8BaseI P I))
    (R₀ : f8Red P (fig8SmCodecDF ℓ Pt) I)
    (h20 : (f8RRe P hw0 R₀).totalCost q ≤ 20 * ratchetCostBudgetN q (qep + 1) + 4000 * (q + 2)) :
    let T_t := compileDynOuterDFRedAtXS P I hw0 n_red q qc (outerDFXSTight ℓ n_red q) R₀
    T_t.tInit + q * T_t.tStep + T_t.tFin ≤
      sessPhaseTimeK 700 ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red := by
  have ⟨_, htSum_t⟩ := compileDynOuterDFRedAtXS_eq_and_tSum (n := n_red) (q := q)
    (xS := outerDFXSTight ℓ n_red q) hw0 P I qc R₀
  have hover := (nativeRC_phaseOverhead_sum (f8E P w) (f8ECRe P hw0 qc) (f8RRe P hw0 R₀)
    (dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (outerDFTD ℓ n_red) (outerDFTS ℓ n_red q))
    (outerFB ℓ n_red) (outerHB ℓ n_red) outerDst (outerDFXI ℓ q) (outerDFXSTight ℓ n_red q)
    outerDFXF q).trans_le (outerDF_tight_phaseOverhead_le_700 (qep := qep) hℓ)
  unfold sessPhaseTimeK
  have : 140000 * (q + 2) ≤ 8 * 2 ^ 40 * (q + 3) ^ 2 := by nlinarith
  nlinarith

/-! ## §2. Unified Polymorphic `Fig8G` / `Fig8DFG` 3-Phase Engine & `Fig8TargetPkg` -/

private abbrev Fig8LikeDesSer3Hyp {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ιIn : Type} {G_in : OracleSpec ιIn}
    [BitCodec G_in.Domain] (Cd_in : GameCodec (atomicSig ℓ Pt) G_in)
    (RMatch : G_in.Domain → Cd_in.R.denote → Prop) (serBits : Cd_in.R.denote → List Bool)
    (outBnd : Cd_in.R.denote → Prop) {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] (hWin : RAMWordWindow w)
    (P : SessPrimArgs ℓ Pt) {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (wb : WireBij W I)
    (qc : QueryCode (f8BaseI P I)) (Ans : AnsPred (f8JRe P I (pos_of_ramWordWindow hWin)))
    (R₀ : f8Red P Cd_in I) (cc : CodecCode (atomicSig ℓ Pt)) (tD FB HB dst xI xS xF Δ : ℕ) :
    Prop :=
  let hw0 := pos_of_ramWordWindow hWin; let J_re := f8JRe P I hw0
  let BR := f8BR P hw0 wb; letI := BR.domCodec; letI := BR.pairCodec
  let E := f8E P w; let EC_re := f8ECRe P hw0 qc; let R_re := f8RRe P hw0 R₀
  let rc_re := nativeRC E EC_re R_re cc FB HB dst xI xS xF
  ∀ (x : (dynInTy (ℓ := ℓ) (Pt := Pt) .unit).denote) (Q_in : G_in.Domain → Prop),
    (∀ t, Q_in t → natFieldsFit w Cd_in.Q Cd_in.qenc t ∧
      (BitCodec.encode t).length ≤ sessQueryMaxF8 ℓ n) →
    LayoutOK FB HB dst (compReq E EC_re R_re.init) →
    LayoutOK FB HB dst (compReq E EC_re R_re.handle) →
    LayoutOK FB HB dst (compReq E EC_re R_re.finish) →
    tD + (35 * R_re.init.cost + xI) ≤ Δ → tD + (35 * R_re.handle.cost + xS) ≤ Δ →
    tD + (35 * R_re.finish.cost + xF) ≤ Δ →
    ∀ (Reach : ℕ → R_re.σ.denote → Prop)
      (XI : Env [dynInTy .unit] → ℕ) (_ : CompXB Ans E EC_re R_re.init XI)
      (XS : Env [R_re.σ, Cd_in.Q] → ℕ) (_ : CompXB Ans E EC_re R_re.handle XS)
      (XF : Env [R_re.σ, .bool] → ℕ) (_ : CompXB Ans E EC_re R_re.finish XF),
    (∀ k t s, k < q → Q_in t → Reach (k + 1) s →
      ∀ v ∈ gsupp J_re Ans (wireEval R_re.handle (.cons s (.cons (Cd_in.qenc t) .nil))),
        RMatch t v.1 ∧ outBnd v.1) →
    DesSerOKG J_re w RAMMacros.none (aEnc ℓ Pt) Ans rc_re.init
      (compilePhase w E EC_re rc_re.init R_re.init) (compLen E EC_re R_re.init)
      (35 * R_re.init.cost + xI) (RAMSnapshot.empty numRegs) (BitCodec.encode x)
      R_re.init (.cons x .nil) id
      (fun p z => (() = z.1) ∧ InvN w (aEnc ℓ Pt) HB Δ q R_re.σ q p.2 z.2) ∧
    (∀ (k : ℕ) (_ : k < q) (snap : RAMSnapshot numRegs) (s : R_re.σ.denote),
      InvN w (aEnc ℓ Pt) HB Δ q R_re.σ (k + 1) snap s → Reach (k + 1) s →
      ∀ (t : G_in.Domain), Q_in t →
        DesSerOKG J_re w RAMMacros.none (aEnc ℓ Pt) Ans rc_re.step
          (compilePhase w E EC_re rc_re.step R_re.handle) (compLen E EC_re R_re.handle)
          (35 * R_re.handle.cost + xS) snap (BitCodec.encode t) R_re.handle
          (.cons s (.cons (Cd_in.qenc t) .nil)) id
          (fun p v => p.1 = serBits v.1 ∧ InvN w (aEnc ℓ Pt) HB Δ q R_re.σ k p.2 v.2)) ∧
    (∀ (k : ℕ) (_ : k ≤ q) (snap : RAMSnapshot numRegs) (s : R_re.σ.denote),
      InvN w (aEnc ℓ Pt) HB Δ q R_re.σ k snap s → ∀ (b : Bool),
        DesSerOKG J_re w RAMMacros.none (aEnc ℓ Pt) Ans rc_re.fin
          (compilePhase w E EC_re rc_re.fin R_re.finish) (compLen E EC_re R_re.finish)
          (35 * R_re.finish.cost + xF) snap (BitCodec.encode b) R_re.finish
          (.cons s (.cons b .nil)) id (fun p o => (nativeWire false).decodeOut p.1 = o))

private abbrev Fig8LikeHalts3Hyp {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ιIn : Type} {G_in : OracleSpec ιIn}
    [BitCodec G_in.Domain] (Cd_in : GameCodec (atomicSig ℓ Pt) G_in)
    (RMatch : G_in.Domain → Cd_in.R.denote → Prop) (outBnd : Cd_in.R.denote → Prop)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    (hWin : RAMWordWindow w) (P : SessPrimArgs ℓ Pt)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (wb : WireBij W I)
    (qc : QueryCode (f8BaseI P I)) (Ans : AnsPred (f8JRe P I (pos_of_ramWordWindow hWin)))
    (R₀ : f8Red P Cd_in I) (tD tS FB HB dst xI xS xF Δ : ℕ)
    (initP handleP finishP : RAMProgram numRegs) (tInit tStep tFin : ℕ)
    (ansW : (sessPrimSpec ℓ Pt + W).Domain → ℕ) : Prop :=
  let hw0 := pos_of_ramWordWindow hWin; let J_re := f8JRe P I hw0
  let BR := f8BR P hw0 wb; letI := BR.domCodec; letI := BR.pairCodec
  let E := f8E P w; let EC_re := f8ECRe P hw0 qc; let R_re := f8RRe P hw0 R₀
  let e := WireIso.ofBij BR; let B_ceil := Hmax HB Δ q + tS
  ∀ (x : (dynInTy (ℓ := ℓ) (Pt := Pt) .unit).denote) (Q_in : G_in.Domain → Prop),
    (∀ t, Q_in t → natFieldsFit w Cd_in.Q Cd_in.qenc t ∧
      (BitCodec.encode t).length ≤ sessQueryMaxF8 ℓ n) →
    ShortAnsNonemptyAt (sessPrimSpec ℓ Pt + W) ansW →
    ExtOKCHaltOn (ShortAnsAt (wireSpec J_re) (ansW ∘ e.toQ)) (f8FlatTag P I)
      w RAMMacros.none (aEnc ℓ Pt) Ans 35 E EC_re →
    LayoutOK FB HB dst (compReq E EC_re R_re.init) →
    LayoutOK FB HB dst (compReq E EC_re R_re.handle) →
    LayoutOK FB HB dst (compReq E EC_re R_re.finish) →
    tD + (35 * R_re.init.cost + xI) ≤ Δ → tD + (35 * R_re.handle.cost + xS) ≤ Δ →
    tD + (35 * R_re.finish.cost + xF) ≤ Δ →
    ∀ (Reach : ℕ → R_re.σ.denote → Prop)
      (XI : Env [dynInTy .unit] → ℕ) (_ : CompXB Ans E EC_re R_re.init XI)
      (_ : XI (.cons x .nil) ≤ xI)
      (XS : Env [R_re.σ, Cd_in.Q] → ℕ) (_ : CompXB Ans E EC_re R_re.handle XS)
      (_ : ∀ k t s, k < q → Q_in t → Reach (k + 1) s →
        XS (.cons s (.cons (Cd_in.qenc t) .nil)) ≤ xS)
      (XF : Env [R_re.σ, .bool] → ℕ) (_ : CompXB Ans E EC_re R_re.finish XF)
      (_ : ∀ k s b, k ≤ q → Reach k s → XF (.cons s (.cons b .nil)) ≤ xF),
    (∀ k t s, k < q → Q_in t → Reach (k + 1) s →
      ∀ v ∈ gsupp J_re Ans (wireEval R_re.handle (.cons s (.cons (Cd_in.qenc t) .nil))),
        RMatch t v.1 ∧ outBnd v.1) →
    compFitsW w (aEnc ℓ Pt) Ans R_re.init (.cons x .nil) →
    (∀ k t s, k < q → Q_in t → Reach (k + 1) s →
      compFitsW w (aEnc ℓ Pt) Ans R_re.handle (.cons s (.cons (Cd_in.qenc t) .nil))) →
    (∀ k s b, k ≤ q → Reach k s →
      compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil))) →
    ∀ {qI qS qF : ℕ} {PostStep : List Bool → List Bool → R_re.σ.denote → R_re.σ.denote → Prop},
    RAMPhaseRawHaltsAt (r := numRegs) (sessPrimSpec ℓ Pt + W) w RAMMacros.none initP tInit qI
      ansW (fun _ snap => ∃ s, True ∧ (InvN w (aEnc ℓ Pt) HB Δ q R_re.σ q snap s ∧ Reach q s))
      (RAMSnapshot.empty numRegs) (BitCodec.encode x) →
    (∀ {k : ℕ} (_ : k < q) {snap : RAMSnapshot numRegs} {s : R_re.σ.denote},
      InvN w (aEnc ℓ Pt) HB Δ q R_re.σ (k + 1) snap s ∧ Reach (k + 1) s →
      ∀ {bs : List Bool}, (∃ t : G_in.Domain, Q_in t ∧ bs = BitCodec.encode t) →
        RAMPhaseRawHaltsAt (r := numRegs) (sessPrimSpec ℓ Pt + W) w RAMMacros.none handleP tStep
          qS ansW (fun outBits snap' => ∃ s', PostStep bs outBits s s' ∧
            (InvN w (aEnc ℓ Pt) HB Δ q R_re.σ k snap' s' ∧ Reach k s')) snap bs) →
    (∀ {k : ℕ} (_ : k ≤ q) {snap : RAMSnapshot numRegs} {s : R_re.σ.denote},
      InvN w (aEnc ℓ Pt) HB Δ q R_re.σ k snap s ∧ Reach k s →
      ∀ {bs : List Bool}, (∃ b : Bool, bs = BitCodec.encode b) →
        RAMPhaseRawHaltsAt (r := numRegs) (sessPrimSpec ℓ Pt + W) w RAMMacros.none finishP tFin qF
          ansW (fun _ _ => True) snap bs) →
    let InvT := fun k snap s =>
      (InvN w (aEnc ℓ Pt) HB Δ q R_re.σ k snap s ∧ Reach k s) ∧ ∀ a ∈ snap.touched, a < B_ceil
    RAMPhaseHaltsStepAt (r := numRegs) (sessPrimSpec ℓ Pt + W) w initP tInit qI (bankSz w) ansW
      (fun s => ∀ a ∈ s, a < bankSz w) (fun _ snap => ∃ s, True ∧ InvT q snap s)
      (RAMSnapshot.empty numRegs) (BitCodec.encode x) ∧
    (∀ {k : ℕ} (_ : k < q) {snap : RAMSnapshot numRegs} {s : R_re.σ.denote}, InvT (k + 1) snap s →
      ∀ {bs : List Bool}, (∃ t : G_in.Domain, Q_in t ∧ bs = BitCodec.encode t) →
        RAMPhaseHaltsStepAt (r := numRegs) (sessPrimSpec ℓ Pt + W) w handleP tStep qS (bankSz w)
          ansW (fun s => ∀ a ∈ s, a < bankSz w)
          (fun outBits snap' => ∃ s', PostStep bs outBits s s' ∧ InvT k snap' s') snap bs) ∧
    (∀ {k : ℕ} (_ : k ≤ q) {snap : RAMSnapshot numRegs} {s : R_re.σ.denote}, InvT k snap s →
      ∀ {bs : List Bool}, (∃ b : Bool, bs = BitCodec.encode b) →
        RAMPhaseHaltsStepAt (r := numRegs) (sessPrimSpec ℓ Pt + W) w finishP tFin qF (bankSz w)
          ansW (fun s => ∀ a ∈ s, a < bankSz w) (fun _ _ => True) snap bs)

section PublicSpecs

variable {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
  [Zero Pt] [SampleableType Pt]

/-- Unified 6-tuple of `NatCodecHolesRB`, output-match/bound, extra-cost, and `compFitsW`
obligations shared across `Fig8G` (`s3`) and `Fig8DFG` (`s4`). -/
@[reducible] private def Fig8Nat6Prop {ιIn : Type} {G_in : OracleSpec ιIn} [BitCodec G_in.Domain]
    [BitCodec (Σ q' : G_in.Domain, G_in.Range q')] [OracleRangeCodec G_in]
    (Cd_in : GameCodec (atomicSig ℓ Pt) G_in) (RMatch : G_in.Domain → Cd_in.R.denote → Prop)
    (outBnd : Cd_in.R.denote → Prop) (Q_in : G_in.Domain → Prop)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    (hWin : RAMWordWindow w) (P : SessPrimArgs ℓ Pt)
    {I_chal : Iface (atomicSig ℓ Pt) (unifSpec + W)} (wb : WireBij W I_chal)
    (qc : QueryCode (f8BaseI P I_chal))
    (Ans : AnsPred (f8JRe P I_chal (pos_of_ramWordWindow hWin)))
    (cc : CodecCode (atomicSig ℓ Pt)) (FB HB dst xI xS xF Δ : ℕ)
    (R_dyn : f8Red P Cd_in I_chal) : Prop :=
  ∀ idA idB : IdentityKey,
    let hw0 := pos_of_ramWordWindow hWin
    let J_re := f8JRe P I_chal hw0; let BR := f8BR P hw0 wb
    let E := f8E P w; let EC_re := f8ECRe P hw0 qc; let R_re := f8RRe P hw0 R_dyn
    ∃ Reach_dyn : ℕ → R_re.σ.denote → Prop,
      @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _ BR.domCodec BR.pairCodec
        35 w RAMMacros.none (aEnc ℓ Pt) Ans Q_in E EC_re R_re cc FB HB dst xI xS xF Δ
        ((advWire ℓ Pt W (gameOf G_in) ((defaultIdKey, defaultIdKey), ()) ()).withBridge
          (wireBridgeT J_re)) Reach_dyn ((idA, idB), ()) q ∧
      (∀ k tq s, k < q → Q_in tq → Reach_dyn (k + 1) s →
        ∀ v ∈ gsupp J_re Ans (wireEval R_re.handle (.cons s (.cons (Cd_in.qenc tq) .nil))),
          RMatch tq v.1 ∧ outBnd v.1) ∧
      (∃ XS, CompXB Ans E EC_re R_re.handle XS ∧
        ∀ k tq s, k < q → Q_in tq → Reach_dyn (k + 1) s →
          XS (.cons s (.cons (Cd_in.qenc tq) .nil)) ≤ xS) ∧
      (∃ XF, CompXB Ans E EC_re R_re.finish XF ∧
        ∀ k s b, k ≤ q → Reach_dyn k s → XF (.cons s (.cons b .nil)) ≤ xF) ∧
      (∀ k tq s, k < q → Q_in tq → Reach_dyn (k + 1) s →
        compFitsW w (aEnc ℓ Pt) Ans R_re.handle (.cons s (.cons (Cd_in.qenc tq) .nil))) ∧
      (∀ k s b, k ≤ q → Reach_dyn k s →
        compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil)))

/-- Shared 3-phase halt, canonical-query, and stage-query-bound existential triple. -/
@[reducible] private def Fig8PhaseTriple {ιIn : Type} (G_in : OracleSpec ιIn)
    [BitCodec G_in.Domain] [BitCodec (Σ q' : G_in.Domain, G_in.Range q')] [OracleRangeCodec G_in]
    {ιW : Type} (W : OracleSpec ιW) [BitCodec W.Domain] [BitCodec (Σ q' : W.Domain, W.Range q')]
    (Q_in : G_in.Domain → Prop) (ansPredIn : (gq : G_in.Domain) → G_in.Range gq → Prop)
    (qBufOK : ℕ → List Bool → Prop) (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
    (ansG_in : G_in.Domain → ℕ) (ansG_out : W.Domain → ℕ) {r : ℕ}
    (initP handleP finishP : RAMProgram r) (tInit tStep tFin : ℕ) (QI QS QF : PhaseQSpec)
    (x : (IdentityKey × IdentityKey) × Unit) : Prop :=
  let ab := ansBudgetSum bPrim ansG_out
  ∃ Inv : ℕ → RAMSnapshot r → Prop,
    (RAMPhaseHaltsStepAt (r := r) (sessPrimSpec ℓ Pt + W) w initP tInit QI.qTotal (bankSz w) ab
      (fun s => ∀ a ∈ s, a < bankSz w)
      (fun aBits snap₀ => BitCodec.encode ((nativeWire ()).decodeOut aBits) = [] ∧ Inv q snap₀)
      (RAMSnapshot.empty r) (BitCodec.encode x) ∧
     RAMPhaseCanonQueriesWhere (r := r) (sessPrimSpec ℓ Pt + W) w qBufOK initP tInit ab
      (RAMSnapshot.empty r) (BitCodec.encode x) ∧
     StagePhaseQBound (r₀ := r) (sessPrimSpec ℓ Pt) W w bPrim ansG_out initP tInit QI
      (RAMSnapshot.empty r) (BitCodec.encode x)) ∧
    (∀ (fuel : ℕ) (snap : RAMSnapshot r), Inv (fuel + 1) snap →
      ∀ gq : G_in.Domain, Q_in gq →
        RAMPhaseHaltsStepAt (r := r) (sessPrimSpec ℓ Pt + W) w handleP tStep QS.qTotal (bankSz w) ab
          (fun s => ∀ a ∈ s, a < bankSz w)
          (fun outBits snap' => outBits.length ≤ ansG_in gq ∧
            BitCodec.encode (⟨gq, (gameOf G_in).decR gq outBits⟩ : Σ q', G_in.Range q') =
              BitCodec.encode gq ++ outBits ∧
            ansPredIn gq ((gameOf G_in).decR gq outBits) ∧ Inv fuel snap')
          snap (BitCodec.encode gq) ∧
        RAMPhaseCanonQueriesWhere (r := r) (sessPrimSpec ℓ Pt + W) w qBufOK handleP tStep ab
          snap (BitCodec.encode gq) ∧
        StagePhaseQBound (r₀ := r) (sessPrimSpec ℓ Pt) W w bPrim ansG_out handleP tStep QS
          snap (BitCodec.encode gq)) ∧
    (∀ (fuel : ℕ) (snap : RAMSnapshot r), Inv fuel snap → ∀ b : Bool,
      RAMPhaseHaltsStepAt (r := r) (sessPrimSpec ℓ Pt + W) w finishP tFin QF.qTotal (bankSz w) ab
        (fun s => ∀ a ∈ s, a < bankSz w) (fun _ _ => True) snap [b] ∧
      RAMPhaseCanonQueriesWhere (r := r) (sessPrimSpec ℓ Pt + W) w qBufOK finishP tFin ab snap [b] ∧
      StagePhaseQBound (r₀ := r) (sessPrimSpec ℓ Pt) W w bPrim ansG_out finishP tFin QF snap [b])

/-- Shared semantic outer query-bound conclusion for compiled `Fig8G` / `Fig8DFG` transducers. -/
@[reducible] private def Fig8QOutSem {n_red qOut : ℕ} {ιIn : Type} (G_in : OracleSpec ιIn)
    [BitCodec G_in.Domain] [BitCodec (Σ q' : G_in.Domain, G_in.Range q')] [OracleRangeCodec G_in]
    {ιW : Type} (W : OracleSpec ιW) [BitCodec W.Domain] [BitCodec (Σ q' : W.Domain, W.Range q')]
    [OracleRangeCodec W] (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ) (ansG_out : W.Domain → ℕ)
    (Q_pred : G_in.Domain → Prop) (T : OracleRAMTransducer) : Prop :=
  (∀ pq a, a ∈ support (primImpl pq) → ShortAnsAt (sessPrimSpec ℓ Pt) bPrim pq a) →
  ∀ (A : Unit → OracleComp (unifSpec + G_in) Bool),
    (∀ a, IsQueryBoundP (A a) (fun qy => qy.isRight = true) q) →
    (∀ a, AllGameQueriesWhere (sessQueryMaxF8 ℓ n_red) Q_pred (A a)) →
    ∀ (x dIn : (IdentityKey × IdentityKey) × Unit), (BitCodec.encode x).length ≤ 4096 →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := W) ansG_out)
        (simulateQ (simPrimAdv primImpl W) (T.evalKernel w RAMMacros.none
          (advWire ℓ Pt W (gameOf G_in) dIn ()) A x q)))
        (fun qy => qy.isRight = true) qOut

/-- Shared invariant-driven `hQOut` obligation consumed by `BankedRegimeS4Close`. -/
@[reducible] private def Fig8QOutProp {n_red qOut : ℕ} {ιIn : Type} (G_in : OracleSpec ιIn)
    [BitCodec G_in.Domain] [BitCodec (Σ q' : G_in.Domain, G_in.Range q')] [OracleRangeCodec G_in]
    {ιW : Type} (W : OracleSpec ιW) [BitCodec W.Domain] [BitCodec (Σ q' : W.Domain, W.Range q')]
    [OracleRangeCodec W] (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ) (ansIn : G_in.Domain → ℕ) (ansG_out : W.Domain → ℕ)
    (Q_pred : G_in.Domain → Prop) (T : OracleRAMTransducer) (tI tS tF : ℕ)
    (QI QS QF : PhaseQSpec) : Prop :=
  let ab := ansBudgetSum bPrim ansG_out
  ∀ Inv : ((IdentityKey × IdentityKey) × Unit) → ℕ → RAMSnapshot T.r → Prop,
    (∀ x,
      (RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + W) w T.initP tI QI.qTotal (bankSz w) ab
          (fun s => ∀ a ∈ s, a < bankSz w)
          (fun aBits snap₀ => BitCodec.encode ((nativeWire ()).decodeOut aBits) = [] ∧ Inv x q snap₀)
          (RAMSnapshot.empty T.r) (BitCodec.encode x) ∧
       StagePhaseQBound (sessPrimSpec ℓ Pt) W w bPrim ansG_out T.initP tI QI
          (RAMSnapshot.empty T.r) (BitCodec.encode x)) ∧
      (∀ fuel snap, Inv x (fuel + 1) snap → ∀ gq : G_in.Domain, Q_pred gq →
        RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + W) w T.handleP tS QS.qTotal (bankSz w) ab
          (fun s => ∀ a ∈ s, a < bankSz w)
          (fun outBits snap' => outBits.length ≤ ansIn gq ∧
            BitCodec.encode (⟨gq, (gameOf G_in).decR gq outBits⟩ : Σ q', G_in.Range q') =
              BitCodec.encode gq ++ outBits ∧ True ∧ Inv x fuel snap')
          snap (BitCodec.encode gq) ∧
        StagePhaseQBound (sessPrimSpec ℓ Pt) W w bPrim ansG_out T.handleP tS QS
          snap (BitCodec.encode gq)) ∧
      (∀ fuel snap, Inv x fuel snap → ∀ b : Bool,
        RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + W) w T.finishP tF QF.qTotal (bankSz w) ab
          (fun s => ∀ a ∈ s, a < bankSz w) (fun _ _ => True) snap [b] ∧
        StagePhaseQBound (sessPrimSpec ℓ Pt) W w bPrim ansG_out T.finishP tF QF snap [b])) →
    Fig8QOutSem (ℓ := ℓ) (w := w) (q := q) (n_red := n_red) (qOut := qOut) G_in W primImpl
      bPrim ansG_out Q_pred T

/-- Parameterized target-game bundle shared across `Fig8G` (`s3`) and `Fig8DFG` (`s4`) reductions
for any challenger `W` (`CkaG`, `PrngG`, `FsG`, `Fig8G`, `Fig8DFG`). -/
private structure Fig8TargetPkg {ιIn : Type} {G_in : OracleSpec ιIn}
    (Cd_in : GameCodec (atomicSig ℓ Pt) G_in) {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q' : W.Domain, W.Range q')] [OracleRangeCodec W]
    (hWin : RAMWordWindow w) (P : SessPrimArgs ℓ Pt)
    {I_chal : Iface (atomicSig ℓ Pt) (unifSpec + W)} (wb : WireBij W I_chal)
    (qc : QueryCode (f8BaseI P I_chal))
    (Ans : AnsPred (f8JRe P I_chal (pos_of_ramWordWindow hWin))) (R₀ : f8Red P Cd_in I_chal)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ) (ansG_out : W.Domain → ℕ) : Type where
  capChal : (g₀ : I_chal.Tag) → (I_chal.dom g₀).denote → (I_chal.cod g₀).denote → Prop
  hSplit : ∀ (gq : W.Domain) (a : W.Range gq),
    BitCodec.encode (⟨gq, a⟩ : Σ q', W.Range q') =
      BitCodec.encode gq ++ (OracleRangeCodec.codec (G := W) gq).encode a
  hDflt : ∀ gq : W.Domain, ∃ a : W.Range gq,
    ((OracleRangeCodec.codec (G := W) gq).encode a).length ≤ 1
  hqcXQ : ∃ chalQC, qc = mkSessQueryCodeOfChal_opCap (C := P.C) (K := P.K) (Dh := P.Dh)
    (encPt := P.encPt) (encT := P.encT) (decT := P.decT) (lam := P.lam) wb w
    (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) chalQC
  hChalPA :
    let BR := f8BR P (pos_of_ramWordWindow hWin) wb; letI := BR.domCodec; letI := BR.pairCodec
    ∀ g₀ x' y', ShortAnsAt (wireSpec (f8JRe P I_chal (pos_of_ramWordWindow hWin)))
      (ansBudgetSum bPrim ansG_out ∘ (WireIso.ofBij BR).toQ) ⟨.inr (.inr g₀), x'⟩ y' →
      capChal g₀ x' y'
  hMode :
    let hw0 := pos_of_ramWordWindow hWin; let J_re := f8JRe P I_chal hw0
    let BR := f8BR P hw0 wb; letI := BR.domCodec; letI := BR.pairCodec
    let A₀ : AnsPred J_re := f8AnsPred P wb capChal
    A₀ = Ans ⊕'
      (Σ' (clFn : (g : J_re.Tag) → (J_re.dom g).denote → (J_re.cod g).denote → (J_re.cod g).denote),
        (∀ g x' y', A₀ g x' y' → Ans g x' (clFn g x' y')) ∧
        (∀ g x' y', isNonChalTag g → (A₀ g x' y' ↔ Ans g x' y')) ∧
        (∀ g x' y', isNonChalTag g → clFn g x' y' = y') ∧
        QueryCodeOKOn (O := f8Ops P) w RAMMacros.none (aEnc ℓ Pt) Ans 35 (f8FlatTag P I_chal)
          (reSampQC (f8ReFn P I_chal hw0) qc) ∧
        QueryCodeClampOKOn (O := f8Ops P) A₀ clFn w (aEnc ℓ Pt) Ans 35 (f8FlatTag P I_chal)
          (reSampQC (f8ReFn P I_chal hw0) qc) ∧
        RedLoopQueriesIn isNonChalTag (f8RRe P hw0 R₀))
  hGen :
    let hw0 := pos_of_ramWordWindow hWin; let BR := f8BR P hw0 wb
    letI := BR.domCodec; letI := BR.pairCodec
    RedGenOK1 35 w RAMMacros.none (aEnc ℓ Pt) Ans (f8E P w) (f8ECRe P hw0 qc) (f8RRe P hw0 R₀)
  hqcCanFn :
    let hw0 := pos_of_ramWordWindow hWin; let J_re := f8JRe P I_chal hw0
    let BR := f8BR P hw0 wb; letI := BR.domCodec; letI := BR.pairCodec
    ∀ (P_can : ∀ q : (wireSpec J_re).Domain, (wireSpec J_re).Range q → Prop)
      (Q_dom' : ∀ g : J_re.Tag, (J_re.dom g).denote → Prop) (qBufOK' : ℕ → List Bool → Prop),
      (∀ (g : J_re.Tag) x', Q_dom' g x' →
        qBufOK' (BitCodec.encode (⟨g, x'⟩ : (wireSpec J_re).Domain)).length
          (BitCodec.encode (⟨g, x'⟩ : (wireSpec J_re).Domain))) →
      QueryCodeCanonOn (O := f8Ops P) P_can Q_dom' qBufOK' w (aEnc ℓ Pt) Ans 35
        (f8FlatTag P I_chal) (reSampQC (f8ReFn P I_chal hw0) qc)
  hEC_htFn :
    let hw0 := pos_of_ramWordWindow hWin; let J_re := f8JRe P I_chal hw0
    let BR := f8BR P hw0 wb; letI := BR.domCodec; letI := BR.pairCodec
    ∀ (P_ht : ∀ q : (wireSpec J_re).Domain, (wireSpec J_re).Range q → Prop),
      (∀ g x' y' o, sessOpOfBaseTag g = some o → P_ht ⟨g, x'⟩ y' →
        f8WireAnsA P wb (sessOpAnsCap ℓ o) g x' y') →
      (∀ g₀ x' y', P_ht ⟨.inr (.inr g₀), x'⟩ y' → capChal g₀ x' y') →
      ExtOKCHaltOn P_ht (f8FlatTag P I_chal) w RAMMacros.none (aEnc ℓ Pt) Ans 35 (f8E P w)
        (f8ECRe P hw0 qc)

end PublicSpecs

section EngineCore

attribute [local irreducible]
  Computational.Proofs.WordRAM.Native.SessLayPt.sLayPtDesCode
  Computational.Proofs.WordRAM.Session.Fig8ChallCodecs.sLayPtDesCodeCap
  Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs.fig8SmQDesCode
  Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs.fig8SmDFQDesCode
  Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs.fig8SmRSerCode
  Computational.Proofs.WordRAM.Session.FsPhaseCodec.phaseDesCode
  Computational.Proofs.WordRAM.Compile.QueryGN.codeQueryN
  Computational.Proofs.WordRAM.Session.Fig8ChallCodecs.codeQueryNPost

variable {ℓ w n qep q xS : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
  [Zero Pt] [SampleableType Pt]

private theorem fig8Like_desSerOKG_3phases {ιIn : Type} {G_in : OracleSpec ιIn}
    [BitCodec G_in.Domain] (Cd_in : GameCodec (atomicSig ℓ Pt) G_in)
    (RMatch : G_in.Domain → Cd_in.R.denote → Prop) (serBits : Cd_in.R.denote → List Bool)
    (outBnd : Cd_in.R.denote → Prop) (hREq : Cd_in.R = (fig8SmCodec ℓ Pt).R)
    (hSerBits : ∀ r, serBits r = (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (hREq ▸ r))
    (hOutBnd : ∀ r, outBnd r → Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (hREq ▸ r))
    (hWin : RAMWordWindow w) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (P : SessPrimArgs ℓ Pt) {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (wb : WireBij W I)
    (qc : QueryCode (f8BaseI P I)) (Ans : AnsPred (f8JRe P I (pos_of_ramWordWindow hWin)))
    (R₀ : f8Red P Cd_in I) (cc : CodecCode (atomicSig ℓ Pt)) (tD tS FB HB dst xI xS xF Δ : ℕ)
    (hcc : cc.tD = tD ∧ cc.tS = tS ∧
      cc.des .bool = phaseDesCode (ℓ := ℓ) (Pt := Pt) w (pos_of_ramWordWindow hWin) .bool trivial ∧
      cc.desLen .bool =
        phaseDesLen (ℓ := ℓ) (Pt := Pt) w (pos_of_ramWordWindow hWin) .bool trivial ∧
      cc.ser = fig8SmSer (ℓ := ℓ) (Pt := Pt) w ∧ cc.serLen = fig8SmSerLen (ℓ := ℓ) (Pt := Pt) w)
    (hrIn : Fig8InitDesSpec ℓ Pt w (pos_of_ramWordWindow hWin) cc (dynInTy .unit))
    (hWH : Fits w (Hmax HB Δ q + tS)) (htD_bool : w + 72 ≤ tD) (htS_min : 142 ≤ tS)
    (htS_ser : 0 < q → fig8StepTS ℓ w n q ≤ tS)
    (hHB512 : 513 ≤ HB) (hHBqMax : sessQueryMaxF8 ℓ n + 1 ≤ HB) :
    let hw0 := pos_of_ramWordWindow hWin; let J_re := f8JRe P I hw0
    let BR := f8BR P hw0 wb; letI := BR.domCodec; letI := BR.pairCodec
    let E := f8E P w; let EC_re := f8ECRe P hw0 qc; let R_re := f8RRe P hw0 R₀
    let rc_re := nativeRC E EC_re R_re cc FB HB dst xI xS xF
    RedGenOK1 35 w RAMMacros.none (aEnc ℓ Pt) Ans E EC_re R_re →
    (∀ (Q_in : G_in.Domain → Prop), (∀ t, Q_in t → natFieldsFit w Cd_in.Q Cd_in.qenc t ∧
        (BitCodec.encode t).length ≤ sessQueryMaxF8 ℓ n) →
      DesOK (spec := wireSpec J_re) w RAMMacros.none (aEnc ℓ Pt)
        (compilePhase w E EC_re rc_re.step R_re.handle) 0 (cc.desLen Cd_in.Q) HB cc.tD Cd_in.Q
        (fun bs v => ∃ t, Q_in t ∧ bs = BitCodec.encode t ∧ v = Cd_in.qenc t)) →
    Fig8LikeDesSer3Hyp (n := n) (q := q) Cd_in RMatch serBits outBnd hWin P wb qc Ans R₀ cc
      tD FB HB dst xI xS xF Δ := by
  cases Cd_in with | mk Q R qenc rdec cC =>
  dsimp only at hREq hSerBits hOutBnd ⊢; subst hREq
  intro hGen hDesSFn x Q_in hQin hLI hLS hLF hΔI hΔS hΔF
    Reach XI hXI XS hXS XF hXF hOutM2
  let hw0 := pos_of_ramWordWindow hWin; let J_re := f8JRe P I hw0
  let BR := f8BR P hw0 wb; let _ := BR.domCodec; let _ := BR.pairCodec
  let E := f8E P w; let EC_re := f8ECRe P hw0 qc; let R_re := f8RRe P hw0 R₀
  let rc_re := nativeRC E EC_re R_re cc FB HB dst xI xS xF
  obtain ⟨htDEq, htSEq, hdesB, hdesLenB, hserEq, hserLenEq⟩ := hcc
  have hPt := (ptBitsOf_spec hPtF).2; have hQMaxFit := fig8_hQMaxFit hWin hℓ hW
  have hWH' : Fits w (Hmax HB Δ q + cc.tS) := htSEq ▸ hWH
  have hFit512 : Fits w 512 :=
    lt_of_lt_of_le (by decide : 512 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hWin.1)
  have hlI := (hGen.init hXI).1 [1] dst (1 + cc.desLen (dynInTy .unit) + 5)
  have hDesI := (hrIn.desOKT (spec := wireSpec J_re) RAMMacros.none
    (compilePhase w E EC_re rc_re.init R_re.init) 1 HB
    (blockAt_initN_des w E EC_re R_re cc FB HB dst xI xS xF)).1
  have hSerI := hserLenEq ▸ (fig8SmSer_unit_serNatOKPT (ℓ := ℓ) (Pt := Pt) (spec := wireSpec J_re)
    hw0 (M := RAMMacros.none) (HB := HB) (Hmax := Hmax HB Δ q) (tS := cc.tS)
    (P := fun _ => True) (Extra := fun _ => True)
    (htSEq ▸ le_trans (by decide : 20 ≤ 142) htS_min)
    (hserEq ▸ blockAt_initN_ser w E EC_re R_re cc FB HB dst xI xS xF hlI)).toSerNatOKP
  refine ⟨desSerOKG_of_desSerOK (Ans := Ans) (cm := R_re.init)
    (desSerOK_nativeRC_init_34 w hw0 RAMMacros.none (aEnc ℓ Pt) E EC_re R_re cc FB HB
      dst xI xS xF Δ q (35 * R_re.init.cost + xI) hlI (fun bs v => bs = BitCodec.encode v)
      (fun _ => ()) (fun bs u => bs = BitCodec.encode u) hWH' hLI (htDEq ▸ hΔI)
      (htDEq ▸ hDesI) hSerI (fun _ _ _ => rfl) (BitCodec.encode x) x
      (inOK_of_len_le_34 hw0 (hrIn.enc_len_le x) hFit512 hHB512) rfl), ?_, ?_⟩
  · intro k hk snap s hinv hR t ht
    have hlS := (hGen.handle hXS).1 [0, 1] dst (cc.desLen Q + 5)
    have hSerEq : (fun bs' r => bs' = serBits r) =
        (fun bs' r => bs' = (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits r) :=
      funext fun _ => funext fun r => by rw [hSerBits r]
    have hSerS : SerNatOKP (spec := wireSpec J_re) w RAMMacros.none (aEnc ℓ Pt)
        (compilePhase w E EC_re rc_re.step R_re.handle)
        (cc.desLen Q + 5 + compLen E EC_re R_re.handle + 7 + 2)
        (cc.serLen (fig8SmCodec ℓ Pt).R) HB (Hmax HB Δ q) cc.tS (fig8SmCodec ℓ Pt).R
        (fun r => RMatch t r ∧ outBnd r)
        (fun c => Repr w (aEnc ℓ Pt) HB (c.data.regs regHp) c.data.mem Q (qenc t)
          (c.data.mem (FB + 1)))
        (fun bs' r => bs' = serBits r) := by
      rw [hserLenEq, hSerEq]
      exact (fig8SmRSerCode_serNatOKPT_outBound (ℓ := ℓ) (Pt := Pt)
        (spec := wireSpec J_re) (M := RAMMacros.none) (HB := HB) (Hmax := Hmax HB Δ q) (tS := cc.tS)
        (P := fun r => RMatch t r ∧ outBnd r)
        (Extra := fun c => Repr w (aEnc ℓ Pt) HB (c.data.regs regHp) c.data.mem Q (qenc t)
          (c.data.mem (FB + 1)))
        hw0 (fun r h => hOutBnd r h.2) (htSEq ▸ htS_ser (Nat.lt_of_le_of_lt (Nat.zero_le k) hk))
        (by have hb := blockAt_stepN_ser w E EC_re R_re cc FB HB dst xI xS xF hlS
            rw [hserEq] at hb; exact hb)).toSerNatOKP
    exact desSerOKG_nativeRC_handle_34 w RAMMacros.none (aEnc ℓ Pt) Ans E EC_re R_re cc
      FB HB dst xI xS xF Δ q (35 * R_re.handle.cost + xS) hlS _ serBits id
      (fun r => RMatch t r ∧ outBnd r) (fun bs' r => bs' = serBits r) hWH' hLS (htDEq ▸ hΔS)
      (hDesSFn Q_in hQin) k hk snap s hinv (BitCodec.encode t) (qenc t)
      (inOK_of_len_le_34 hw0 (hQin t ht).2 hQMaxFit hHBqMax) ⟨t, ht, rfl, rfl⟩
      (hOutM2 k t s hk ht hR) hSerS (fun _ _ _ hbs' => hbs')
  · intro k hk snap s hinv b
    have hlF := (hGen.finish hXF).1 [0, 1] dst (cc.desLen .bool + 5)
    have hDesF := hdesLenB.symm ▸ (phaseDesCode_bool_desOKT (ℓ := ℓ) (Pt := Pt)
      (spec := wireSpec J_re) hw0 hPt RAMMacros.none
      (compilePhase w E EC_re rc_re.fin R_re.finish) 0 HB cc.tD (htDEq ▸ htD_bool)
      (hdesB ▸ blockAt_finN_des w E EC_re R_re cc FB HB dst xI xS xF)).1
    have hSerF := hserLenEq ▸ (fig8SmSer_bool_serNatOKPT (ℓ := ℓ) (Pt := Pt)
      (spec := wireSpec J_re) hw0 (M := RAMMacros.none) (HB := HB) (Hmax := Hmax HB Δ q)
      (tS := cc.tS) (P := fun _ => True) (Extra := fun _ => True) (htSEq ▸ htS_min)
      (hserEq ▸ blockAt_finN_ser w E EC_re R_re cc FB HB dst xI xS xF hlF)).toSerNatOKP
    exact desSerOKG_nativeRC_finish_34 w RAMMacros.none (aEnc ℓ Pt) Ans E EC_re R_re cc
      FB HB dst xI xS xF Δ q (35 * R_re.finish.cost + xF) hlF
      (fun bs' b' => bs' = BitCodec.encode b') (nativeWire false).decodeOut (fun _ => True)
      (fun bs' v => bs' = BitCodec.encode v) hWH' hLF (htDEq ▸ hΔF) hDesF k hk snap s hinv
      (BitCodec.encode b) b (inOK_of_len_le_34 (n := 1) hw0 (by rw [encode_bool_length])
        (fits_one hw0) (by omega)) rfl (fun _ _ => trivial) hSerF
      (fun _ v _ hbs' => hbs' ▸ nativeWire_decodeOut_eq lawfulBitCodec_bool false v)

private theorem fig8_desSer3_of (hWin : RAMWordWindow w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (P : SessPrimArgs ℓ Pt) {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (wb : WireBij W I)
    (qc : QueryCode (f8BaseI P I)) (Ans : AnsPred (f8JRe P I (pos_of_ramWordWindow hWin)))
    (R₀ : f8Red P (fig8SmCodec ℓ Pt) I) :
    let hw0 := pos_of_ramWordWindow hWin; let BR := f8BR P hw0 wb
    letI := BR.domCodec; letI := BR.pairCodec
    RedGenOK1 35 w RAMMacros.none (aEnc ℓ Pt) Ans (f8E P w) (f8ECRe P hw0 qc) (f8RRe P hw0 R₀) →
    Fig8LikeDesSer3Hyp (n := n) (q := q) (fig8SmCodec ℓ Pt) Fig8RMatch
      (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q)
      hWin P wb qc Ans R₀
      (dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (fig8StepTD ℓ w n) (fig8StepTS ℓ w n q))
      (fig8StepTD ℓ w n) (dynFig8FB ℓ n) (dynFig8HB ℓ n) dynFig8Dst (dynFig8XI ℓ q) xS dynFig8XF
      (fig8Delta ℓ w n q) := by
  intro hw0 BR; let _ := BR.domCodec; let _ := BR.pairCodec; intro hGen
  have hPt := (ptBitsOf_spec hPtF).2; have hQMaxFit := fig8_hQMaxFit hWin hℓ hW
  let cc := dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (fig8StepTD ℓ w n) (fig8StepTS ℓ w n q)
  obtain ⟨h1, h2, h3, h4, _, _, h7, h8⟩ :=
    dynFig8SmCodecCode_ccEq (ℓ := ℓ) (Pt := Pt) (tD := fig8StepTD ℓ w n) (tS := fig8StepTS ℓ w n q) hw0
  exact fig8Like_desSerOKG_3phases (fig8SmCodec ℓ Pt) Fig8RMatch
    (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q) rfl
    (fun _ => rfl) (fun _ h => h) hWin hPtF hℓ hW P wb qc Ans R₀ cc _ _ (dynFig8FB ℓ n)
    (dynFig8HB ℓ n) dynFig8Dst (dynFig8XI ℓ q) xS dynFig8XF (fig8Delta ℓ w n q)
    ⟨h1, h2, h3, h4, h7, h8⟩
    (fig8InitDesSpec_dynInUnit hw0 hWin.1 hPt (by dsimp only [fig8StepTD, sessQueryMaxF8]; omega))
    (fig8_hWidth hWin hℓ hW) (by dsimp only [fig8StepTD]; omega) (fig8TS_ge_142 ℓ w n q)
    (fun _ => le_rfl) (by dsimp only [dynFig8HB, Fig8RedParamsInst.fig8HB]; omega)
    (by have := fig8_hLayHB ℓ n; dsimp only [dynFig8HB]; omega) hGen
    (fun Q_in hQin => (fig8SmCodecCode_step_desOKT65 (spec := wireSpec (f8JRe P I hw0)) hw0 hPt
      RAMMacros.none _ 0 (dynFig8HB ℓ n) cc.tD cc.tS Q_in
      (fun t' ht' => let ⟨hnf', hl'⟩ := hQin t' ht'; ⟨hnf', fits_mono hl' hQMaxFit, by
        dsimp only [cc, dynFig8SmCodecCode, fig8StepTD]; have := Nat.mul_le_mul_left 67 hl'; omega⟩)
      (by dsimp only [cc, dynFig8SmCodecCode, fig8StepTD]; omega)
      (blockAt_stepN_des w (f8E P w) (f8ECRe P hw0 qc) (f8RRe P hw0 R₀) cc _ _ _ _ xS _)).1)

private theorem outerDF_desSer3_of (hWin : RAMWordWindow w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (P : SessPrimArgs ℓ Pt) {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (wb : WireBij W I)
    (qc : QueryCode (f8BaseI P I)) (Ans : AnsPred (f8JRe P I (pos_of_ramWordWindow hWin)))
    (R₀ : f8Red P (fig8SmCodecDF ℓ Pt) I) :
    let hw0 := pos_of_ramWordWindow hWin; let BR := f8BR P hw0 wb
    letI := BR.domCodec; letI := BR.pairCodec
    RedGenOK1 35 w RAMMacros.none (aEnc ℓ Pt) Ans (f8E P w) (f8ECRe P hw0 qc) (f8RRe P hw0 R₀) →
    Fig8LikeDesSer3Hyp (n := n) (q := q) (fig8SmCodecDF ℓ Pt) Fig8DFRMatch
      (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q)
      hWin P wb qc Ans R₀
      (dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (outerDFTD ℓ n) (outerDFTS ℓ n q))
      (outerDFTD ℓ n) (outerFB ℓ n) (outerHB ℓ n) outerDst (outerDFXI ℓ q) xS outerDFXF
      (outerDFDelta ℓ n q) := by
  intro hw0 BR; let _ := BR.domCodec; let _ := BR.pairCodec; intro hGen
  have hPt := (ptBitsOf_spec hPtF).2; have hQMaxFit := fig8_hQMaxFit hWin hℓ hW
  have htD_ge : fig8StepTD ℓ w n ≤ outerDFTD ℓ n := by
    have := hWin.2; dsimp only [fig8StepTD, outerDFTD, sessQueryMaxF8]; omega
  let cc := dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (outerDFTD ℓ n) (outerDFTS ℓ n q)
  obtain ⟨h1, h2, h3, h4, _, _, h7, h8⟩ :=
    dynFig8SmDFCodecCode_ccEq (ℓ := ℓ) (Pt := Pt) (tD := outerDFTD ℓ n) (tS := outerDFTS ℓ n q) hw0
  have hr0 := fig8InitDesSpec_dynInUnit (ℓ := ℓ) (Pt := Pt) (tD := outerDFTD ℓ n)
    (tS := outerDFTS ℓ n q) hw0 hWin.1 hPt (by have := hWin.2; dsimp only [outerDFTD]; omega)
  exact fig8Like_desSerOKG_3phases (fig8SmCodecDF ℓ Pt) Fig8DFRMatch
    (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q) rfl
    (fun _ => rfl) (fun _ h => h) hWin hPtF hℓ hW P wb qc Ans R₀ cc _ _ (outerFB ℓ n)
    (outerHB ℓ n) outerDst (outerDFXI ℓ q) xS outerDFXF (outerDFDelta ℓ n q)
    ⟨h1, h2, h3, h4, h7, h8⟩ ⟨hr0.desOKT, hr0.enc_len_le⟩ (outerDF_hWidth hWin hℓ hW)
    (by dsimp only [fig8StepTD] at htD_ge; omega) (by dsimp only [outerDFTS]; split_ifs <;> omega)
    (fun hq => dfStepTS_le_outerDFTS (n := n) hWin.2 hℓ hq)
    (by dsimp only [outerHB, outerFB]; omega)
    (by dsimp only [outerHB, outerFB, sessQueryMaxF8]; omega) hGen
    (fun Q_in hQin => (fig8SmDFCodecCode_step_desOKT65 (spec := wireSpec (f8JRe P I hw0)) hw0 hPt
      RAMMacros.none _ 0 (outerHB ℓ n) cc.tD cc.tS Q_in
      (fun t' ht' => let ⟨hnf', hl'⟩ := hQin t' ht'; ⟨hnf', fits_mono hl' hQMaxFit, by
        change 67 * (BitCodec.encode t').length + w + 2124 ≤ outerDFTD ℓ n
        dsimp only [fig8StepTD, sessQueryMaxF8] at htD_ge hl'
        have := Nat.mul_le_mul_left 67 hl'; omega⟩)
      (by change 3 ≤ outerDFTD ℓ n; dsimp only [fig8StepTD] at htD_ge; omega)
      (blockAt_stepN_des w (f8E P w) (f8ECRe P hw0 qc) (f8RRe P hw0 R₀) cc _ _ _ _ xS _)).1)

private theorem outerDFSlice_haltStep_zero (hWin : RAMWordWindow w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hℓ : ℓ < 10 ^ 6) (hq0 : q = 0) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (P : SessPrimArgs ℓ Pt) {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q' : W.Domain, W.Range q')]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (wb : WireBij W I) (qc : QueryCode (f8BaseI P I))
    (Ans : AnsPred (f8JRe P I (pos_of_ramWordWindow hWin)))
    (R₀ : f8Red P (fig8SmCodecDF ℓ Pt) I) (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R₀)
    (ansW : (sessPrimSpec ℓ Pt + W).Domain → ℕ) :
    let hw0 := pos_of_ramWordWindow hWin
    let E := f8E P w; let EC_re := f8ECRe P hw0 qc; let R_re := f8RRe P hw0 R₀
    let cc := dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (outerDFTD ℓ n) (outerDFTS ℓ n q)
    let T_c := compileRedB 35 w E EC_re R_re
      (nativeRC E EC_re R_re cc (outerFB ℓ n) (outerHB ℓ n) outerDst (outerDFXI ℓ q) xS outerDFXF)
    Fig8LikeHalts3Hyp (n := n) (q := q) (fig8SmCodecDF ℓ Pt) Fig8DFRMatch
      (Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q) hWin P wb qc Ans R₀
      (outerDFTD ℓ n) (outerDFTS ℓ n q) (outerFB ℓ n) (outerHB ℓ n) outerDst
      (outerDFXI ℓ q) xS outerDFXF (outerDFDelta ℓ n q) T_c.initP T_c.handleP T_c.finishP
      T_c.tInit T_c.tStep T_c.tFin ansW := by
  subst hq0
  intro hw0 E EC_re R_re cc T_c x Q_in _ hNE hEC hLI _ hLF hΔI _ hΔF Reach XI hXI hXI_le _ _ _
    XF hXF hXF_le _ hFitsI _ hFitsF qI qS qF PostStep hInitH _ hFinH
  let J_re := f8JRe P I hw0; let BR := f8BR P hw0 wb
  let _ := BR.domCodec; let _ := BR.pairCodec
  let tD := outerDFTD ℓ n; let tS := outerDFTS ℓ n 0
  let rc_re := nativeRC E EC_re R_re cc (outerFB ℓ n) (outerHB ℓ n) outerDst (outerDFXI ℓ 0)
    xS outerDFXF
  let B := Hmax (outerHB ℓ n) (outerDFDelta ℓ n 0) 0 + tS
  have hROps0 := reSamp_liftFig8_redOps (f8ReFn P I hw0) hOps
  have hQFlat := reSamp_liftFig8_queriesIn_flat (f8ReFn P I hw0) R₀
  have hSubOp : ∀ o : (f8Ops P).Op, sessPureOpB o → sessLiftOpPred
      (fun p => Computational.Proofs.WordRAM.Compile.CompMFTable.compMFOpB p = true) o := by
    rintro ((((p | _) | _) | _) | _) ho; exact ho; all_goals exact ho.elim
  let P_wire := ShortAnsAt (wireSpec J_re) (ansW ∘ (WireIso.ofBij BR).toQ)
  have hGenI := compileComp_sessPureExtCode_ok35HT P_wire hWin EC_re hEC hXI
    (compOps_mono_34 hSubOp _ hROps0.1) hQFlat.init
  have hGenF := compileComp_sessPureExtCode_ok35HT P_wire hWin EC_re hEC hXF
    (compOps_mono_34 hSubOp _ hROps0.2.2) hQFlat.finish
  obtain ⟨htDEq, htSEq, hdesB, hdesLenB, _, _, hserEq, hserLenEq⟩ :=
    dynFig8SmDFCodecCode_ccEq (ℓ := ℓ) (Pt := Pt) (tD := tD) (tS := tS) hw0
  have htD_ge : w + 2200 ≤ tD := by have := hWin.2; dsimp only [tD, outerDFTD]; omega
  have htS_min : 142 ≤ tS := by dsimp only [tS, outerDFTS]; split_ifs <;> omega
  have hHB512 : 513 ≤ outerHB ℓ n := by dsimp only [outerHB, outerFB]; omega
  have hWH : Fits w (Hmax (outerHB ℓ n) (outerDFDelta ℓ n 0) 0 + cc.tS) :=
    htSEq ▸ outerDF_hWidth hWin hℓ hW
  have hB' : Hmax (outerHB ℓ n) (outerDFDelta ℓ n 0) 0 + cc.tS ≤ B := htSEq ▸ le_rfl
  have hdstB : outerFB ℓ n + outerDst < B := by unfold B Hmax; have := hLI.2.2; omega
  have hr0 := fig8InitDesSpec_dynInUnit (ℓ := ℓ) (Pt := Pt) (tD := tD) (tS := tS) hw0 hWin.1 hPt
    (by have := hWin.2; dsimp only [tD, outerDFTD]; omega)
  have hrIn : Fig8InitDesSpec ℓ Pt w hw0 cc (dynInTy .unit) := ⟨hr0.desOKT, hr0.enc_len_le⟩
  refine nativeRC_phases_haltStep_of_raw_halts (sessPrimSpec ℓ Pt + W) hw0 hNE
    (outerDFBankCeiling_le_bankSz hWin hℓ hW) hInitH ?_
    (fun {k} hk => (Nat.not_lt_zero k hk).elim) (fun {k} hk => (Nat.not_lt_zero k hk).elim) hFinH ?_
  · have hInI : InOK w (outerHB ℓ n) (BitCodec.encode x) := inOK_of_len_le_34 hw0 (hrIn.enc_len_le x)
      (lt_of_lt_of_le (by decide : 512 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hWin.1)) hHB512
    have hDesI := hrIn.desOKT (spec := wireSpec J_re) RAMMacros.none
      (compilePhase w E EC_re rc_re.init R_re.init) 1 (outerHB ℓ n)
      (blockAt_initN_des w E EC_re R_re cc (outerFB ℓ n) (outerHB ℓ n) outerDst (outerDFXI ℓ 0)
        xS outerDFXF)
    have hlI := hGenI.1 [1] outerDst (1 + cc.desLen (dynInTy .unit) + 5)
    have hSerI := fun hb => hserLenEq ▸ fig8SmSer_unit_serNatOKPT (ℓ := ℓ) (Pt := Pt)
      (spec := wireSpec J_re) (M := RAMMacros.none) (HB := hb)
      (Hmax := Hmax (outerHB ℓ n) (outerDFDelta ℓ n 0) 0) (tS := cc.tS) (P := fun _ => True)
      (Extra := fun _ => True) hw0 (by rw [htSEq]; omega)
      (hserEq ▸ blockAt_initN_ser w E EC_re R_re cc (outerFB ℓ n) (outerHB ℓ n) outerDst
        (outerDFXI ℓ 0) xS outerDFXF hlI)
    have hDSI := desSerOK_nativeRC_init_34 w hw0 RAMMacros.none (aEnc ℓ Pt) E EC_re R_re cc
      (outerFB ℓ n) (outerHB ℓ n) outerDst (outerDFXI ℓ 0) xS outerDFXF (outerDFDelta ℓ n 0) 0
      (35 * R_re.init.cost + outerDFXI ℓ 0) hlI (fun bs v => bs = BitCodec.encode v)
      (fun _ => ()) (fun bs u => bs = BitCodec.encode u) hWH hLI (htDEq ▸ hΔI) hDesI.1
      (hSerI (outerHB ℓ n)).toSerNatOKP (fun _ _ _ => rfl) (BitCodec.encode x) x hInI rfl
    exact fun _ _ => nativeRC_init_touched_lt (WireIso.ofBij BR) ansW E EC_re R_re cc (outerFB ℓ n)
      (outerHB ℓ n) outerDst (outerDFXI ℓ 0) xS outerDFXF (outerDFDelta ℓ n 0) 0 hB' hWH hLI
      (htDEq ▸ hΔI) hDSI hInI rfl hDesI (fun _ _ => trivial) (hSerI 0) hXI_le hGenI hFitsI
      T_c.tInit hdstB
  · rintro k hk snap s ⟨hinv, hR⟩ htch _ ⟨b, rfl⟩
    have hInF : InOK w (outerHB ℓ n) (BitCodec.encode b) := inOK_of_len_le_34 (n := 1) hw0
      (by rw [encode_bool_length]) (fits_one hw0) (by omega)
    have hDesF := hdesLenB.symm ▸ phaseDesCode_bool_desOKT (spec := wireSpec J_re) hw0 hPt
      RAMMacros.none (compilePhase w E EC_re rc_re.fin R_re.finish) 0 (outerHB ℓ n) cc.tD
      (by rw [htDEq]; omega)
      (hdesB ▸ blockAt_finN_des w E EC_re R_re cc (outerFB ℓ n) (outerHB ℓ n) outerDst
        (outerDFXI ℓ 0) xS outerDFXF)
    have hlF := hGenF.1 [0, 1] outerDst (cc.desLen .bool + 5)
    have hSerF := fun hb => hserLenEq ▸ fig8SmSer_bool_serNatOKPT (ℓ := ℓ) (Pt := Pt)
      (spec := wireSpec J_re) (M := RAMMacros.none) (HB := hb)
      (Hmax := Hmax (outerHB ℓ n) (outerDFDelta ℓ n 0) 0) (tS := cc.tS) (P := fun _ => True)
      (Extra := fun _ => True) hw0 (htSEq ▸ htS_min)
      (hserEq ▸ blockAt_finN_ser w E EC_re R_re cc (outerFB ℓ n) (outerHB ℓ n) outerDst
        (outerDFXI ℓ 0) xS outerDFXF hlF)
    have hDSF := desSerOKG_nativeRC_finish_34 w RAMMacros.none (aEnc ℓ Pt) Ans E EC_re R_re cc
      (outerFB ℓ n) (outerHB ℓ n) outerDst (outerDFXI ℓ 0) xS outerDFXF (outerDFDelta ℓ n 0) 0
      (35 * R_re.finish.cost + outerDFXF) hlF (fun bs' b' => bs' = BitCodec.encode b')
      (nativeWire false).decodeOut (fun _ => True) (fun bs' v => bs' = BitCodec.encode v) hWH hLF
      (htDEq ▸ hΔF) hDesF.1 k hk snap s hinv (BitCodec.encode b) b hInF rfl (fun _ _ => trivial)
      (hSerF (outerHB ℓ n)).toSerNatOKP
      (fun _ v _ hbs' => hbs' ▸ nativeWire_decodeOut_eq lawfulBitCodec_bool false v)
    exact fun _ _ => nativeRC_finish_touched_lt (WireIso.ofBij BR) ansW E EC_re R_re cc
      (outerFB ℓ n) (outerHB ℓ n) outerDst (outerDFXI ℓ 0) xS outerDFXF (outerDFDelta ℓ n 0) 0
      hB' hWH hLF (htDEq ▸ hΔF) hk ⟨hinv, htch⟩ hDSF hInF rfl hDesF (fun _ _ => trivial)
      (hSerF 0) (hXF_le k s b hk hR) hGenF (hFitsF k s b hk hR) T_c.tFin hdstB

private theorem transducer_fields_of_eq {T₁ T₂ : OracleRAMTransducer}
    (h1 : T₁.r = numRegs) (h2 : T₂.r = numRegs) (h : T₁ = T₂) :
    (h1 ▸ T₁.initP : RAMProgram numRegs) = h2 ▸ T₂.initP ∧
    (h1 ▸ T₁.handleP : RAMProgram numRegs) = h2 ▸ T₂.handleP ∧
    (h1 ▸ T₁.finishP : RAMProgram numRegs) = h2 ▸ T₂.finishP ∧
    T₁.tInit = T₂.tInit ∧ T₁.tStep = T₂.tStep ∧ T₁.tFin = T₂.tFin := by
  subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem fig8_halts3_of (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (P : SessPrimArgs ℓ Pt) {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] [OracleRangeCodec W]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (wb : WireBij W I) (qc : QueryCode (f8BaseI P I))
    (Ans : AnsPred (f8JRe P I (pos_of_ramWordWindow hWin))) (R₀ : f8Red P (fig8SmCodec ℓ Pt) I)
    (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R₀)
    (ansW : (sessPrimSpec ℓ Pt + W).Domain → ℕ) :
    let hw0 := pos_of_ramWordWindow hWin
    let E := f8E P w; let EC_re := f8ECRe P hw0 qc; let R_re := f8RRe P hw0 R₀
    let cc := dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (fig8StepTD ℓ w n) (fig8StepTS ℓ w n q)
    let T_c := compileRedB 35 w E EC_re R_re
      (nativeRC E EC_re R_re cc (dynFig8FB ℓ n) (dynFig8HB ℓ n) dynFig8Dst (dynFig8XI ℓ q) xS
        dynFig8XF)
    Fig8LikeHalts3Hyp (n := n) (q := q) (fig8SmCodec ℓ Pt) Fig8RMatch
      (Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q) hWin P wb qc Ans R₀
      (fig8StepTD ℓ w n) (fig8StepTS ℓ w n q) (dynFig8FB ℓ n) (dynFig8HB ℓ n) dynFig8Dst
      (dynFig8XI ℓ q) xS dynFig8XF (fig8Delta ℓ w n q) T_c.initP T_c.handleP T_c.finishP
      T_c.tInit T_c.tStep T_c.tFin ansW := by
  intro hw0 E EC_re R_re cc T_c x Q_in hQin hNE hEC hLI hLS hLF hΔI hΔS hΔF
    Reach XI hXI hXI_le XS hXS hXS_le XF hXF hXF_le hOutM2 hFitsI hFitsS hFitsF
    qI qS qF PostStep hRawI hRawS hRawF
  have hEq := compileFig8Adv_nativeRC_reSamp hw0 P I qc R₀ cc (dynFig8FB ℓ n) (dynFig8HB ℓ n)
    dynFig8Dst (dynFig8XI ℓ q) xS dynFig8XF
  obtain ⟨hi, hs, hf, hti, hts, htf⟩ := transducer_fields_of_eq rfl rfl hEq
  have hrIn := fig8InitDesSpec_dynInUnit (ℓ := ℓ) (Pt := Pt) (tD := fig8StepTD ℓ w n)
    (tS := fig8StepTS ℓ w n q) hw0 hWin.1 hPt (by dsimp only [fig8StepTD, sessQueryMaxF8]; omega)
  dsimp only [E, EC_re, R_re, T_c] at hi hs hf hti hts htf hRawI hRawS hRawF ⊢
  rw [← hi, ← hti] at hRawI ⊢; rw [← hs, ← hts] at hRawS ⊢; rw [← hf, ← htf] at hRawF ⊢
  exact fig8Slice_phases_haltStep_of_ext (ℓ := ℓ) (w := w) (n := n) (qep := q) (q := q)
    (tD := fig8StepTD ℓ w n) (tS := fig8StepTS ℓ w n q) (FB := dynFig8FB ℓ n) (HB := dynFig8HB ℓ n)
    (dst := dynFig8Dst) (xI := dynFig8XI ℓ q) (xS := xS) (xF := dynFig8XF) (Δ := fig8Delta ℓ w n q)
    (B := Hmax (dynFig8HB ℓ n) (fig8Delta ℓ w n q) q + fig8StepTS ℓ w n q) (bankSize := bankSz w)
    (qInit := qI) (qHandle := qS) (qFinish := qF)
    (PostInit := fun _ _ => True) (PostStep := PostStep) (PostFin := fun _ _ _ => True)
    hWin hLaw hPt wb cc (dynFig8SmCodecCode_ccEq hw0) hrIn qc R₀ hOps x Q_in hQin
    (fig8_hQMaxFit hWin hℓ hW) le_rfl (fig8TS_ge_142 ℓ w n q) le_rfl
    (by dsimp only [dynFig8HB, Fig8RedParamsInst.fig8HB]; omega)
    (fig8_hLayHB ℓ n) le_rfl (fig8BankCeiling_le_bankSz hWin hℓ hW) (fig8_hWidth hWin hℓ hW)
    Ans (WireIso.ofBij (f8BR P hw0 wb)) ansW hNE hEC hLI hLS hLF hΔI hΔS hΔF
    Reach XI hXI hXI_le XS hXS hXS_le XF hXF hXF_le hOutM2 hFitsI hFitsS hFitsF hRawI hRawS hRawF

private theorem outerDF_halts3_of (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (P : SessPrimArgs ℓ Pt) {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] [OracleRangeCodec W]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (wb : WireBij W I) (qc : QueryCode (f8BaseI P I))
    (Ans : AnsPred (f8JRe P I (pos_of_ramWordWindow hWin))) (R₀ : f8Red P (fig8SmCodecDF ℓ Pt) I)
    (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R₀)
    (ansW : (sessPrimSpec ℓ Pt + W).Domain → ℕ) :
    let hw0 := pos_of_ramWordWindow hWin
    let E := f8E P w; let EC_re := f8ECRe P hw0 qc; let R_re := f8RRe P hw0 R₀
    let cc := dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (outerDFTD ℓ n) (outerDFTS ℓ n q)
    let T_c := compileRedB 35 w E EC_re R_re
      (nativeRC E EC_re R_re cc (outerFB ℓ n) (outerHB ℓ n) outerDst (outerDFXI ℓ q) xS outerDFXF)
    Fig8LikeHalts3Hyp (n := n) (q := q) (fig8SmCodecDF ℓ Pt) Fig8DFRMatch
      (Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q) hWin P wb qc Ans R₀
      (outerDFTD ℓ n) (outerDFTS ℓ n q) (outerFB ℓ n) (outerHB ℓ n) outerDst
      (outerDFXI ℓ q) xS outerDFXF (outerDFDelta ℓ n q) T_c.initP T_c.handleP T_c.finishP
      T_c.tInit T_c.tStep T_c.tFin ansW := by
  by_cases hq0 : q = 0
  · exact outerDFSlice_haltStep_zero hWin hPt hℓ hq0 hW P wb qc Ans R₀ hOps ansW
  · intro hw0 E EC_re R_re cc T_c x Q_in hQin hNE hEC hLI hLS hLF hΔI hΔS hΔF
      Reach XI hXI hXI_le XS hXS hXS_le XF hXF hXF_le hOutM2 hFitsI hFitsS hFitsF
      qI qS qF PostStep hRawI hRawS hRawF
    have hEq := compileFig8Adv_nativeRC_reSamp hw0 P I qc R₀ cc (outerFB ℓ n) (outerHB ℓ n)
      outerDst (outerDFXI ℓ q) xS outerDFXF
    obtain ⟨hi, hs, hf, hti, hts, htf⟩ := transducer_fields_of_eq rfl rfl hEq
    have hr0 := fig8InitDesSpec_dynInUnit (ℓ := ℓ) (Pt := Pt) (tD := outerDFTD ℓ n)
      (tS := outerDFTS ℓ n q) hw0 hWin.1 hPt (by have := hWin.2; dsimp only [outerDFTD]; omega)
    have hrIn : Fig8InitDesSpec ℓ Pt w hw0 cc (dynInTy .unit) := ⟨hr0.desOKT, hr0.enc_len_le⟩
    dsimp only [E, EC_re, R_re, T_c] at hi hs hf hti hts htf hRawI hRawS hRawF ⊢
    rw [← hi, ← hti] at hRawI ⊢; rw [← hs, ← hts] at hRawS ⊢; rw [← hf, ← htf] at hRawF ⊢
    exact outerDFSlice_phases_haltStep_of_ext (ℓ := ℓ) (w := w) (n := n) (qep := q) (q := q)
      (tD := outerDFTD ℓ n) (tS := outerDFTS ℓ n q) (FB := outerFB ℓ n) (HB := outerHB ℓ n)
      (dst := outerDst) (xI := outerDFXI ℓ q) (xS := xS) (xF := outerDFXF) (Δ := outerDFDelta ℓ n q)
      (B := Hmax (outerHB ℓ n) (outerDFDelta ℓ n q) q + outerDFTS ℓ n q) (bankSize := bankSz w)
      hWin hLaw hPt wb cc (dynFig8SmDFCodecCode_ccEq hw0) hrIn qc R₀ hOps
      x Q_in hQin (fig8_hQMaxFit hWin hℓ hW)
      (by have := hWin.2; dsimp only [fig8StepTD, outerDFTD, sessQueryMaxF8]; omega)
      (by dsimp only [outerDFTS]; split_ifs; omega)
      (dfStepTS_le_outerDFTS hWin.2 hℓ (Nat.pos_of_ne_zero hq0))
      (by dsimp only [outerHB, outerFB]; omega)
      (by dsimp only [outerHB, outerFB, sessQueryMaxF8]; omega) le_rfl
      (outerDFBankCeiling_le_bankSz hWin hℓ hW) (outerDF_hWidth hWin hℓ hW) Ans
      (WireIso.ofBij (f8BR P hw0 wb)) ansW hNE hEC hLI hLS hLF hΔI hΔS hΔF
      Reach XI hXI hXI_le XS hXS hXS_le XF hXF hXF_le hOutM2 hFitsI hFitsS hFitsF hRawI hRawS hRawF

private theorem compileDynFig8Red_eq_reSamp {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] (hw0 : 0 < w)
    (P : SessPrimArgs ℓ Pt) (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (qc : QueryCode (f8BaseI P I)) (R₀ : f8Red P (fig8SmCodec ℓ Pt) I) :
    let E := f8E P w; let EC_re := f8ECRe P hw0 qc; let R_re := f8RRe P hw0 R₀
    let cc := dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (fig8StepTD ℓ w n) (fig8StepTS ℓ w n q)
    compileDynFig8Red P.C P.K P.Dh P.encPt P.encT P.decT P.lam I w hw0 n q qc R₀ xS =
      compileRedB 35 w E EC_re R_re (nativeRC E EC_re R_re cc (dynFig8FB ℓ n) (dynFig8HB ℓ n)
        dynFig8Dst (dynFig8XI ℓ q) xS dynFig8XF) :=
  compileFig8Adv_nativeRC_reSamp hw0 P I qc R₀ _ _ _ _ _ _ _

private theorem compileDynOuterDFRed_eq_reSamp {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] (hw0 : 0 < w)
    (P : SessPrimArgs ℓ Pt) (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (qc : QueryCode (f8BaseI P I)) (R₀ : f8Red P (fig8SmCodecDF ℓ Pt) I) :
    let E := f8E P w; let EC_re := f8ECRe P hw0 qc; let R_re := f8RRe P hw0 R₀
    let cc := dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (outerDFTD ℓ n) (outerDFTS ℓ n q)
    compileDynOuterDFRed P.C P.K P.Dh P.encPt P.encT P.decT P.lam I w hw0 n q qc R₀ =
      compileRedB 35 w E EC_re R_re (nativeRC E EC_re R_re cc (outerFB ℓ n) (outerHB ℓ n) outerDst
        (outerDFXI ℓ q) (outerDFXS ℓ n q) outerDFXF) :=
  (compileDynOuterDFRedAtXS_eq_and_tSum (n := n) (q := q) (xS := outerDFXS ℓ n q) hw0 P I qc R₀).1

/-! ## §3. Reusable `Fig8TargetPkg` Constructors (`CkaG`, `PrngG`, `FsG`, `Fig8G`, `Fig8DFG`) -/

omit [Inhabited Pt] in
private theorem mkChalPA_cap {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q' : W.Domain, W.Range q')] [OracleRangeCodec W]
    (hWin : RAMWordWindow w) (P : SessPrimArgs ℓ Pt)
    {I_chal : Iface (atomicSig ℓ Pt) (unifSpec + W)} (wb : WireBij W I_chal)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ) (ansG_out : W.Domain → ℕ) (capTag : I_chal.Tag → ℕ)
    (hSplit : ∀ (gq : W.Domain) (a : W.Range gq), BitCodec.encode (⟨gq, a⟩ : Σ q', W.Range q') =
      BitCodec.encode gq ++ (OracleRangeCodec.codec (G := W) gq).encode a)
    (hansG_hi : ∀ g₀ x', ansG_out (wb.toQ g₀ x') ≤ capTag g₀) :
    let hw0 := pos_of_ramWordWindow hWin; let BR := f8BR P hw0 wb
    letI := BR.domCodec; letI := BR.pairCodec
    ∀ g₀ x' y', ShortAnsAt (wireSpec (f8JRe P I_chal hw0))
      (ansBudgetSum bPrim ansG_out ∘ (WireIso.ofBij BR).toQ) ⟨.inr (.inr g₀), x'⟩ y' →
      f8WireAnsA P wb (capTag g₀) (.inr (.inr g₀)) x' y' :=
  fun g₀ x' y' hS => shortAnsAt_le_sessWireAnsA (pos_of_ramWordWindow hWin) hSplit wb
    (WireIso.ofBij (f8BR P (pos_of_ramWordWindow hWin) wb)) (ansBudgetSum bPrim ansG_out)
    (.inr (.inr g₀)) (capTag g₀) (hansG_hi g₀) x' y' hS

private noncomputable def ckaTargetPkg {ιIn : Type} {G_in : OracleSpec ιIn}
    (Cd_in : GameCodec (atomicSig ℓ Pt) G_in) (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) (hℓ : ℓ < 10 ^ 6)
    (P : SessPrimArgs ℓ Pt) (R₀ : f8Red P Cd_in (ckaTargetIface ℓ Pt))
    (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R₀)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ) (ansG_out : (CkaG Pt).Domain → ℕ)
    (instQC : Inhabited Pt := inferInstance) :
    Fig8TargetPkg Cd_in hWin P (ckaWireBij ℓ Pt)
      (@ckaSessQueryCode_opCap ℓ Pt _ instQC _ _ _ P.C P.K P.Dh P.encPt P.encT P.decT P.lam w
        (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) ckaPrngAnsCap)
      (ansCka P) R₀ bPrim ansG_out :=
  let hw0 := pos_of_ramWordWindow hWin; let hPt := (ptBitsOf_spec hPtF).2
  let hcapOp := fits_sessOpAnsCap (ℓ := ℓ) (fits_outerPrimCap hWin hℓ)
  let hcapChal := fits_ckaPrngAnsCap hWin.1
  { capChal := fun g₀ x y => f8WireAnsA P (ckaWireBij ℓ Pt) ckaPrngAnsCap (.inr (.inr g₀)) x y
    hSplit := ckaG_sigma_split, hqcXQ := ⟨_, rfl⟩, hMode := PSum.inl rfl
    hDflt := fun gq => by rcases gq with (((_ | _) | _) | _) | _ <;> exact ⟨none, by rw [encode_option_none_len]⟩
    hChalPA := fun g₀ x' y' _ => ((ckaWireBij ℓ Pt).back_fwd g₀ x' y') ▸
      cka_chalAns_opCap (fun p => (hPt p).le.trans (ptBitsOf_spec hPtF).1) (sessOpAnsCap ℓ) g₀ x'
        ((ckaWireBij ℓ Pt).ansFwd g₀ x' y')
    hGen := letI : Inhabited Pt := instQC
      fig8RedGenOK1_cka_opCap hWin.1 hWin.2 hcapOp hcapChal hLaw hPt R₀ hOps
    hqcCanFn := fun P_can Q_dom' qBufOK' hq => letI : Inhabited Pt := instQC
      ckaSessQueryCode_opCap_canonOn (B := 35) hw0 hcapOp hcapChal hLaw hPt P_can Q_dom' qBufOK' hq
    hEC_htFn := fun P_ht h1 h2 => letI : Inhabited Pt := instQC
      ckaSessExtCodeC_extOKCHaltOn_closed hWin hcapOp hcapChal hLaw hPt RAMMacros.none _ P_ht h1 h2 }

private noncomputable def prngTargetPkg {ιIn : Type} {G_in : OracleSpec ιIn}
    (Cd_in : GameCodec (atomicSig ℓ Pt) G_in) (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) (hℓ : ℓ < 10 ^ 6)
    (P : SessPrimArgs ℓ Pt) (R₀ : f8Red P Cd_in (prngTargetIface ℓ Pt))
    (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R₀)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ) (ansG_out : (PrngG Pt).Domain → ℕ) :
    Fig8TargetPkg Cd_in hWin P (prngWireBij ℓ Pt) (qcPrng P (pos_of_ramWordWindow hWin))
      (ansPrng P) R₀ bPrim ansG_out :=
  let hw0 := pos_of_ramWordWindow hWin; let hPt := (ptBitsOf_spec hPtF).2
  let hcapOp := fits_sessOpAnsCap (ℓ := ℓ) (fits_outerPrimCap hWin hℓ)
  let hcapChal := fits_ckaPrngAnsCap hWin.1
  { capChal := fun g₀ x y => f8WireAnsA P (prngWireBij ℓ Pt) ckaPrngAnsCap (.inr (.inr g₀)) x y
    hSplit := prngG_sigma_split, hqcXQ := ⟨_, rfl⟩, hMode := PSum.inl rfl
    hDflt := fun gq => by rcases gq with ((_ | _) | _) | _ <;> exact ⟨none, by rw [encode_option_none_len]⟩
    hChalPA := fun g₀ x' y' _ => ((prngWireBij ℓ Pt).back_fwd g₀ x' y') ▸
      prng_chalAns_opCap (sessOpAnsCap ℓ) g₀ x' ((prngWireBij ℓ Pt).ansFwd g₀ x' y')
    hGen := fig8RedGenOK1_prng_opCap hWin.1 hWin.2 hcapOp hcapChal hLaw hPt R₀ hOps
    hqcCanFn := fun P_can Q_dom' qBufOK' hq =>
      prngSessQueryCode_opCap_canonOn (B := 35) hw0 hcapOp hcapChal hLaw hPt P_can Q_dom' qBufOK' hq
    hEC_htFn := fun P_ht h1 h2 =>
      prngSessExtCodeC_extOKCHaltOn_closed hWin hcapOp hcapChal hLaw hPt RAMMacros.none _ P_ht h1 h2 }

private noncomputable def fsTargetPkg {ιIn : Type} {G_in : OracleSpec ιIn}
    (Cd_in : GameCodec (atomicSig ℓ Pt) G_in) (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (P : SessPrimArgs ℓ Pt) (R₀ : f8Red P Cd_in (fsaeadHeaderIface ℓ Pt))
    (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R₀)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ) (ansG_out : (FsG Pt ℓ).Domain → ℕ)
    (hansG_hi : ∀ g₀ x', ansG_out ((fsaeadHeaderWireBij ℓ Pt).toQ g₀ x') ≤ fsAnsCap ℓ q n g₀)
    (hNoChal : RedLoopQueriesIn isNonChalTag (f8RRe P (pos_of_ramWordWindow hWin) R₀)) :
    Fig8TargetPkg Cd_in hWin P (fsaeadHeaderWireBij ℓ Pt)
      (qcFs P (pos_of_ramWordWindow hWin) n q) (ansFs P w n q) R₀ bPrim ansG_out :=
  let hw0 := pos_of_ramWordWindow hWin; let hPt := (ptBitsOf_spec hPtF).2
  let hcapOp := fits_sessOpAnsCap (ℓ := ℓ) (fits_outerPrimCap hWin hℓ)
  let hcapTag := fits_fsAnsCap hWin hℓ hq32 hW; let hcapNat := fits_fsCapNat hWin
  let hqcCC := fsSessQueryCode_opCap_canonClamp (ℓ := ℓ) (B := 35) (C := P.C) (K := P.K)
    (Dh := P.Dh) (encPt := P.encPt) (encT := P.encT) (decT := P.decT) (lam := P.lam) hw0 hcapOp
    hcapTag hcapNat hLaw hPt
  { capChal := fun g₀ x y => f8WireAnsA P (fsaeadHeaderWireBij ℓ Pt) (fsAnsCap ℓ q n g₀) (.inr (.inr g₀)) x y
    hSplit := fsG_sigma_split, hqcXQ := ⟨_, rfl⟩, hqcCanFn := hqcCC.2
    hDflt := fun gq => by rcases gq with ((((_ | _) | _) | _) | _) | _ <;> exact ⟨none, by rw [encode_option_none_len]⟩
    hChalPA := mkChalPA_cap hWin P (fsaeadHeaderWireBij ℓ Pt) bPrim ansG_out (fsAnsCap ℓ q n) fsG_sigma_split hansG_hi
    hMode := PSum.inr ⟨fsClampFn hw0 fsCapNat, fsAnsA₀_to_A_clamp hw0 hcapTag hcapNat,
      fsAnsA₀_eq_on_nonChal (sessOpAnsCap ℓ) (fsAnsCap ℓ q n), fsClampFn_eq_on_nonChal hw0,
      fsSessQueryCode_opCap_okOn (B := 35) hw0 hcapOp hcapTag hcapNat hLaw hPt RAMMacros.none,
      hqcCC.1, hNoChal⟩
    hGen := fig8RedGenOK1_fs_opCap hWin.1 hWin.2 hcapOp hcapTag hcapNat hLaw hPt R₀ hOps
    hEC_htFn := fun P_ht h1 h2 =>
      fsSessExtCodeC_extOKCHaltOn_closed hWin hcapOp hcapTag hcapNat hLaw hPt RAMMacros.none _ P_ht h1 h2 }

private noncomputable def f8TargetPkg (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (P : SessPrimArgs ℓ Pt) (R₀ : f8Red P (fig8SmCodec ℓ Pt) (fig8SmIface ℓ Pt))
    (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R₀)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ) (ansG_out : (Fig8G Pt ℓ).Domain → ℕ)
    (hansG_hi : ∀ g₀ x', ansG_out ((fig8SmWireBij ℓ Pt).toQ g₀ x') ≤ fig8AnsCap ℓ q n g₀)
    (hNoChal : RedLoopQueriesIn isNonChalTag (f8RRe P (pos_of_ramWordWindow hWin) R₀)) :
    Fig8TargetPkg (fig8SmCodec ℓ Pt) hWin P (fig8SmWireBij ℓ Pt)
      (qcF8 P (pos_of_ramWordWindow hWin) n q) (ansF8 P w n q) R₀ bPrim ansG_out :=
  let hw0 := pos_of_ramWordWindow hWin; let hPt := (ptBitsOf_spec hPtF).2
  let hcapOp := fits_sessOpAnsCap (ℓ := ℓ) (fits_outerPrimCap hWin hℓ)
  let hcapTag := fits_fig8AnsCap hWin hℓ hq32 hW; let hcapNat := fits_fig8CapNat hWin
  let hqcCC := f8SessQueryCode_opCap_canonClamp (ℓ := ℓ) (B := 35) (C := P.C) (K := P.K)
    (Dh := P.Dh) (encPt := P.encPt) (encT := P.encT) (decT := P.decT) (lam := P.lam) hw0 hcapOp
    hcapTag hcapNat hLaw hPt
  { capChal := fun g₀ x y => f8WireAnsA P (fig8SmWireBij ℓ Pt) (fig8AnsCap ℓ q n g₀) (.inr (.inr g₀)) x y
    hSplit := fig8G_sigma_split, hqcXQ := ⟨_, rfl⟩, hqcCanFn := hqcCC.2
    hDflt := fun gq => by rcases gq with (((_ | _) | _) | _) | _ <;> exact ⟨none, by rw [encode_option_none_len]⟩
    hChalPA := mkChalPA_cap hWin P (fig8SmWireBij ℓ Pt) bPrim ansG_out (fig8AnsCap ℓ q n) fig8G_sigma_split hansG_hi
    hMode := PSum.inr ⟨fig8ClampFn hw0 fig8CapNat, fig8AnsA₀_to_A_clamp hw0 hcapTag hcapNat,
      fig8AnsA₀_eq_on_nonChal (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n), fig8ClampFn_eq_on_nonChal hw0,
      f8SessQueryCode_opCap_okOn (B := 35) hw0 hcapOp hcapTag hcapNat hLaw hPt RAMMacros.none,
      hqcCC.1, hNoChal⟩
    hGen := fig8RedGenOK1_f8_opCap hWin.1 hWin.2 hcapOp hcapTag hcapNat hLaw hPt R₀ hOps
    hEC_htFn := fun P_ht h1 h2 =>
      f8SessExtCodeC_extOKCHaltOn_closed hWin hcapOp hcapTag hcapNat hLaw hPt RAMMacros.none _ P_ht h1 h2 }

private noncomputable def dfTargetPkg (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (P : SessPrimArgs ℓ Pt) (R₀ : f8Red P (fig8SmCodecDF ℓ Pt) (fig8SmIfaceDF ℓ Pt))
    (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R₀)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ) (ansG_out : (Fig8DFG Pt ℓ).Domain → ℕ)
    (hansG_hi : ∀ g₀ x', ansG_out ((fig8SmDFWireBij ℓ Pt).toQ g₀ x') ≤ fig8DFAnsCap ℓ q n g₀)
    (hNoChal : RedLoopQueriesIn isNonChalTag (f8RRe P (pos_of_ramWordWindow hWin) R₀)) :
    Fig8TargetPkg (fig8SmCodecDF ℓ Pt) hWin P (fig8SmDFWireBij ℓ Pt)
      (qcDF P (pos_of_ramWordWindow hWin) n q) (ansDF P w n q) R₀ bPrim ansG_out :=
  let hw0 := pos_of_ramWordWindow hWin; let hPt := (ptBitsOf_spec hPtF).2
  let hcapOp := fits_sessOpAnsCap (ℓ := ℓ) (fits_outerPrimCap hWin hℓ)
  let hcapTag := fits_fig8DFAnsCap hWin hℓ hq32 hW; let hcapNat := fits_fig8CapNat hWin
  let hqcCC := dfSessQueryCode_opCap_canonClamp (ℓ := ℓ) (B := 35) (C := P.C) (K := P.K)
    (Dh := P.Dh) (encPt := P.encPt) (encT := P.encT) (decT := P.decT) (lam := P.lam) hw0 hcapOp
    hcapTag hcapNat hLaw hPt
  { capChal := fun g₀ x y => f8WireAnsA P (fig8SmDFWireBij ℓ Pt) (fig8DFAnsCap ℓ q n g₀) (.inr (.inr g₀)) x y
    hSplit := fig8DFG_sigma_split, hqcXQ := ⟨_, rfl⟩, hqcCanFn := hqcCC.2
    hDflt := fun gq => by rcases gq with ((((_ | _) | _) | _) | _) | _ <;> exact ⟨none, by rw [encode_option_none_len]⟩
    hChalPA := mkChalPA_cap hWin P (fig8SmDFWireBij ℓ Pt) bPrim ansG_out (fig8DFAnsCap ℓ q n) fig8DFG_sigma_split hansG_hi
    hMode := PSum.inr ⟨dfClampFn hw0 fig8CapNat, dfAnsA₀_to_A_clamp hw0 hcapTag hcapNat,
      dfAnsA₀_eq_on_nonChal (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n), dfClampFn_eq_on_nonChal hw0,
      dfSessQueryCode_opCap_okOn (B := 35) hw0 hcapOp hcapTag hcapNat hLaw hPt RAMMacros.none,
      hqcCC.1, hNoChal⟩
    hGen := fig8RedGenOK1_df_opCap hWin.1 hWin.2 hcapOp hcapTag hcapNat hLaw hPt R₀ hOps
    hEC_htFn := fun P_ht h1 h2 =>
      dfSessExtCodeC_extOKCHaltOn_closed hWin hcapOp hcapTag hcapNat hLaw hPt RAMMacros.none _ P_ht h1 h2 }

/-! ## §4. Unified Semantic `hQOutSem` Closers (Unclamped & Clamped `FsG`) -/

omit [Inhabited Pt] [DecidableEq Pt] [SampleableType Pt] in
private theorem sessFig8QPred_to_fig8QinOf (hWin : RAMWordWindow w)
    {t : (Fig8G Pt ℓ).Domain} (ht : sessFig8QPred ℓ n t) : fig8QinOf Pt ℓ w n t := by
  obtain ⟨hFit, _, hNat60⟩ := ht
  have hpow : 2 ^ 60 ≤ 2 ^ w :=
    Nat.pow_le_pow_right (by decide) (le_trans (by decide : 60 ≤ 64) hWin.1)
  have hLpub : ∀ pub, Computational.Proofs.WordRAM.Session.NatFieldsFit.Ty.NatLeavesFit w
      (lpubT (ℓ := ℓ) (Pt := Pt)) (ReductionDsl.lpubV pub) := by
    rintro ⟨_, _, _, _ | _⟩ <;> exact ⟨trivial, trivial, trivial, trivial⟩
  have hOptBV : ∀ r : Option (BitVec 256),
      Computational.Proofs.WordRAM.Session.NatFieldsFit.Ty.NatLeavesFit w
        (.opt (BV256 (ℓ := ℓ) (Pt := Pt))) r := by
    rintro (_ | _) <;> exact trivial
  have hCt : ∀ (c : CryptoGames.Ratchet.LibsignalSim.Fig8C Pt), c.1.1 < 2 ^ w → c.2.1 < 2 ^ w →
      Computational.Proofs.WordRAM.Session.NatFieldsFit.Ty.NatLeavesFit w
        (fig8CtT (ℓ := ℓ) (Pt := Pt)) (ReductionDsl.fig8CtV c) := by
    rintro ⟨⟨_, _ | _⟩, _, _⟩ h1 h2 <;> exact ⟨⟨h1, trivial⟩, h2, ⟨trivial, trivial⟩, trivial⟩
  refine ⟨?_, by rcases t with (((_ | _) | _) | _) | _ <;> exact hFit⟩
  rcases t with (((⟨_, ⟨pub, _⟩, r⟩ | ⟨_, ⟨pub0, _⟩, ⟨pub1, _⟩, r⟩) | ⟨_, c⟩) | ⟨_, c⟩) | _
  · exact ⟨trivial, ⟨hLpub pub, trivial⟩, hOptBV r⟩
  · exact ⟨trivial, ⟨hLpub pub0, trivial⟩, ⟨hLpub pub1, trivial⟩, hOptBV r⟩
  · exact ⟨trivial, hCt c (lt_of_lt_of_le hNat60.1 hpow) (lt_of_lt_of_le hNat60.2 hpow)⟩
  · exact ⟨trivial, hCt c (lt_of_lt_of_le hNat60.1 hpow) (lt_of_lt_of_le hNat60.2 hpow)⟩
  · exact trivial

private theorem clamped_fs_hQOutSem_core {n_red qOut : ℕ}
    {ιIn : Type} {G_in : OracleSpec ιIn}
    [BitCodec G_in.Domain] [BitCodec (Σ q' : G_in.Domain, G_in.Range q')] [OracleRangeCodec G_in]
    (Cd_in : GameCodec (atomicSig ℓ Pt) G_in) (RMatch : G_in.Domain → Cd_in.R.denote → Prop)
    (serBits : Cd_in.R.denote → List Bool) (outBnd : Cd_in.R.denote → Prop)
    (hDec : ∀ t r p, p = serBits r → RMatch t r → outBnd r →
      (gameOf G_in).decR t p = Cd_in.rdec t r)
    (hWin : RAMWordWindow w) (P : SessPrimArgs ℓ Pt)
    {primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp} (hPrim : primImpl = P.impl)
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ} (hbPrim_le : ∀ pq, bPrim pq ≤ sessOpAnsCap ℓ pq.1)
    {ansG_out : (FsG Pt ℓ).Domain → ℕ}
    (R_dyn : f8Red P Cd_in (fsaeadHeaderIface ℓ Pt))
    (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R_dyn)
    (pkg : Fig8TargetPkg Cd_in hWin P (fsaeadHeaderWireBij ℓ Pt)
      (qcFs P (pos_of_ramWordWindow hWin) n_red q) (ansFs P w n_red q) R_dyn bPrim ansG_out)
    (hClMode : match pkg.hMode with | .inl _ => False | .inr _ => True)
    (cc : CodecCode (atomicSig ℓ Pt)) (tD FB HB dst xI xS xF Δ : ℕ) (htDEq : cc.tD = tD)
    (Q_in Q_pred : G_in.Domain → Prop) (hQImp : ∀ t, Q_pred t → Q_in t)
    (hQin : ∀ t, Q_in t → natFieldsFit w Cd_in.Q Cd_in.qenc t ∧
      (BitCodec.encode t).length ≤ sessQueryMaxF8 ℓ n_red)
    (T : OracleRAMTransducer)
    (hTeq :
      let hw0 := pos_of_ramWordWindow hWin
      let EC_re := f8ECRe P hw0 (qcFs P hw0 n_red q); let R_re := f8RRe P hw0 R_dyn
      T = compileRedB 35 w (f8E P w) EC_re R_re (nativeRC (f8E P w) EC_re R_re cc FB HB dst xI xS xF))
    (hNat6 : Fig8Nat6Prop (q := q) Cd_in RMatch outBnd Q_in hWin P (fsaeadHeaderWireBij ℓ Pt)
      (qcFs P (pos_of_ramWordWindow hWin) n_red q) (ansFs P w n_red q)
      cc FB HB dst xI xS xF Δ R_dyn)
    (hDS3 :
      let hw0 := pos_of_ramWordWindow hWin
      let qc := qcFs P hw0 n_red q; let BR := f8BR P hw0 (fsaeadHeaderWireBij ℓ Pt)
      letI := BR.domCodec; letI := BR.pairCodec
      RedGenOK1 (I := f8JRe P (fsaeadHeaderIface ℓ Pt) hw0) 35 w RAMMacros.none (aEnc ℓ Pt)
        (ansFs P w n_red q) (f8E P w) (f8ECRe P hw0 qc) (f8RRe P hw0 R_dyn) →
      Fig8LikeDesSer3Hyp (n := n_red) (q := q) Cd_in RMatch serBits outBnd hWin P
        (fsaeadHeaderWireBij ℓ Pt) qc (ansFs P w n_red q) R_dyn cc tD FB HB dst xI xS xF Δ)
    (hEvalQOut : ∀ (idA idB : IdentityKey) (X : OracleComp (unifSpec + G_in) Bool),
      IsQueryBoundP X (fun qy => qy.isRight = true) q →
      IsQueryBoundP ((fig8ToSessOps P.K P.decT R_dyn).eval (fun _ => X) ((idA, idB), ()))
        (fun qy => qy.isRight = true) qOut) :
    Fig8QOutSem (ℓ := ℓ) (w := w) (q := q) (n_red := n_red) (qOut := qOut) G_in (FsG Pt ℓ)
      primImpl bPrim ansG_out Q_pred T := by
  let hw0 := pos_of_ramWordWindow hWin; let qc := qcFs P hw0 n_red q
  let f := f8ReFn P (fsaeadHeaderIface ℓ Pt) hw0
  refine clamped_sess_hQOutSem_of_desSer hWin P.C P.K P.Dh P.encPt P.encT P.decT P.lam
    (fsaeadHeaderWireBij ℓ Pt) (fsaeadHeader_fwdU ℓ Pt) qc hPrim R_dyn cc FB HB dst xI xS xF Δ
    Q_in (sessQueryMaxF8 ℓ n_red) Q_pred hQImp T hTeq ?_ hEvalQOut
  intro idA idB
  let J_re := f8JRe P (fsaeadHeaderIface ℓ Pt) hw0
  let BR := f8BR P hw0 (fsaeadHeaderWireBij ℓ Pt); let _ := BR.domCodec; let _ := BR.pairCodec
  let E := f8E P w; let EC_re := f8ECRe P hw0 qc
  let Ans : AnsPred J_re := ansFs P w n_red q
  let A₀ : AnsPred J_re := f8AnsPred P (fsaeadHeaderWireBij ℓ Pt) pkg.capChal
  rcases hM : pkg.hMode with _ | ⟨clFn, hClamp, hEqNC, hIdNC, hqcOK, hqcCl, hNoChal⟩
  · rw [hM] at hClMode; exact hClMode.elim
  obtain ⟨Reach_dyn, hNat, hOutM, ⟨XS, hXS, hXS_le⟩, ⟨XF, hXF, hXF_le⟩, hFitsS, hFitsF⟩ :=
    hNat6 idA idB
  have hRB := hNat.toRB (by decide) (by have := hWin.2; omega); obtain ⟨XI, hXI, hXI_le⟩ := hNat.xInit
  have hROps := reSamp_liftFig8_redOps f hOps; have hQFlat := reSamp_liftFig8_queriesIn_flat f R_dyn
  have hExpr := fun {Γ' t'} (e' : Expr (f8Ops P) Γ' t') he' =>
    compileExpr_sessPureExtCode_ok hWin.1 (B := 35) (by decide) (by have := hWin.2; omega)
      RAMMacros.none e' he'
  have hSampOK := atomicSampCodeR_ok35' (O := f8Ops P) (I := J_re) (qc := BR.domCodec)
    (ac := BR.pairCodec) (M := RAMMacros.none) Ans hWin.1 rfl
  have hEC_eq := reSampEC_sessBaseExtCodeC_eq (ℓ := ℓ) (Pt := Pt) w hw0 qc
  have hNonChal := shortAnsAt_opCap_nonChal (C := P.C) (K := P.K) (Dh := P.Dh) (encPt := P.encPt)
    (encT := P.encT) (decT := P.decT) (lam := P.lam) hw0 fsG_sigma_split (fsaeadHeaderWireBij ℓ Pt)
    hbPrim_le ansG_out
  obtain ⟨hDSGI, hStepB, hFinB⟩ := hDS3 pkg.hGen ((idA, idB), ()) Q_in hQin hNat.layInit hNat.layStep
    hNat.layFin (htDEq ▸ hNat.ΔInit) (htDEq ▸ hNat.ΔStep) (htDEq ▸ hNat.ΔFin)
    Reach_dyn XI hXI XS hXS XF hXF hOutM
  have mkCl := fun {Γ' : List (Ty (atomicSig ℓ Pt))} {t' : Ty (atomicSig ℓ Pt)}
      {c : Comp (f8Ops P) J_re Γ' t'} {X : Env Γ' → ℕ} (hX : CompXB Ans E EC_re c X) hOp hFl hNC =>
    ecEq_clampOKOn_exprOn hEqNC hIdNC E EC_re _ _ hEC_eq hExpr hSampOK hqcOK hqcCl le_rfl hX
      hOp hFl (noChalInLoops_of_loopQueriesIn hNC)
  refine ⟨Ans, A₀, clFn, Reach_dyn, XI, XS, XF, hIdNC, ?_, hClamp,
    mkCl hXI hROps.1 hQFlat.init hNoChal.1, mkCl hXS hROps.2.1 hQFlat.handle hNoChal.2.1,
    mkCl hXF hROps.2.2 hQFlat.finish hNoChal.2.2, hXI_le, hRB.fitsInit, hRB.reachInit, hDSGI,
    fun k t snap s hk ht hinv hR => ⟨hXS_le k t s hk ht hR, hFitsS k t s hk ht hR,
      hRB.reachStep k s hk hR t ht,
      desSerOKG_mono_gsupp (hStepB k hk snap s hinv hR t ht) fun p v hv h =>
        let ⟨hout, hinv'⟩ := h
        let ⟨hm, hbnd⟩ := hOutM k t s hk ht hR v hv; ⟨hDec t v.1 p.1 hout hm hbnd, hinv'⟩⟩,
    fun k snap s b hk hinv hR => ⟨hXF_le k s b hk hR, hFitsF k s b hk hR,
      hFinB k hk snap s hinv b⟩⟩
  rintro (g₁ | (g₂ | g₀)) x' y' hS
  · exact hNonChal.1 g₁ x' y' hS
  · exact hNonChal.2 g₂ x' y' hS
  · exact pkg.hChalPA g₀ x' y' hS

/-- Polymorphic unclamped `hQOutSem` closer shared across `Fig8G` (`s3`) and `Fig8DFG` (`s4`). -/
private theorem unclamped_hQOutSem {n_red qOut : ℕ} {ιIn : Type} {G_in : OracleSpec ιIn}
    [BitCodec G_in.Domain] [BitCodec (Σ q' : G_in.Domain, G_in.Range q')] [OracleRangeCodec G_in]
    (Cd_in : GameCodec (atomicSig ℓ Pt) G_in) (RMatch : G_in.Domain → Cd_in.R.denote → Prop)
    (outBnd : Cd_in.R.denote → Prop) {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ q' : W.Domain, W.Range q')] [OracleRangeCodec W]
    (hWin : RAMWordWindow w) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (P : SessPrimArgs ℓ Pt) {I_chal : Iface (atomicSig ℓ Pt) (unifSpec + W)} (wb : WireBij W I_chal)
    (hFwdU : ∀ u, I_chal.fwdU u =
      (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    (qc : QueryCode (f8BaseI P I_chal))
    (capChal : (g₀ : I_chal.Tag) → (I_chal.dom g₀).denote → (I_chal.cod g₀).denote → Prop)
    (hChalAns : ∀ g₀ x' (v : W.Range (wb.toQ g₀ x')),
      f8AnsPred P wb capChal (.inr (.inr g₀)) x' (wb.ansBack g₀ x' v))
    {primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp} (hPrim : primImpl = P.impl)
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ} {ansG_out : W.Domain → ℕ}
    (R_dyn : f8Red P Cd_in I_chal) (cc : CodecCode (atomicSig ℓ Pt)) (FB HB dst xI xS xF Δ : ℕ)
    (Q_in Q_pred : G_in.Domain → Prop) (hQImp : ∀ t, Q_pred t → Q_in t) (T : OracleRAMTransducer)
    (hTeq : let hw0 := pos_of_ramWordWindow hWin; let EC_re := f8ECRe P hw0 qc; let R_re := f8RRe P hw0 R_dyn
      T = compileRedB 35 w (f8E P w) EC_re R_re (nativeRC (f8E P w) EC_re R_re cc FB HB dst xI xS xF))
    (hNat6 : Fig8Nat6Prop (q := q) Cd_in RMatch outBnd Q_in hWin P wb qc (f8AnsPred P wb capChal)
      cc FB HB dst xI xS xF Δ R_dyn)
    (hEvalQOut : ∀ (idA idB : IdentityKey) (X : OracleComp (unifSpec + G_in) Bool),
      IsQueryBoundP X (fun qy => qy.isRight = true) q →
      IsQueryBoundP ((fig8ToSessOps P.K P.decT R_dyn).eval (fun _ => X) ((idA, idB), ()))
        (fun qy => qy.isRight = true) qOut) :
    Fig8QOutSem (ℓ := ℓ) (w := w) (q := q) (n_red := n_red) (qOut := qOut) G_in W primImpl bPrim
      ansG_out Q_pred T :=
  unclamped_sess_hQOutSem hWin hPtF P.C P.K P.Dh P.encPt P.encT P.decT P.lam wb hFwdU qc capChal
    hChalAns hPrim R_dyn cc FB HB dst xI xS xF Q_in (sessQueryMaxF8 ℓ n_red) Q_pred hQImp T hTeq
    (fun idA idB => by
      obtain ⟨Reach_dyn, hNat, _⟩ := hNat6 idA idB
      let BR := f8BR P (pos_of_ramWordWindow hWin) wb; let _ := BR.domCodec; let _ := BR.pairCodec
      exact ⟨_, Reach_dyn, hNat.toRB (by decide) (by have := hWin.2; omega)⟩) hEvalQOut

end EngineCore

/-! ## §5. Polymorphic `Fig8G` / `Fig8DFG` `SessAdv1Spec` Assembler -/

section CoreAssembler

variable {ℓ w n n_red qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
  [Zero Pt] [SampleableType Pt]

private theorem fig8Like_sessAdv1Spec_core {qOut tD tS xI xS_run xF FB HB dst Δ tBound : ℕ}
    {ιIn : Type} {G_in : OracleSpec ιIn} [BitCodec G_in.Domain]
    [BitCodec (Σ t : G_in.Domain, G_in.Range t)] [OracleRangeCodec G_in]
    (Cd_in : GameCodec (atomicSig ℓ Pt) G_in) (RMatch : G_in.Domain → Cd_in.R.denote → Prop)
    (serBits : Cd_in.R.denote → List Bool) (outBnd : Cd_in.R.denote → Prop)
    (hDomInj : ∀ {gq t : G_in.Domain}, BitCodec.encode t = BitCodec.encode gq → gq = t)
    (hPairEnc : ∀ (t : G_in.Domain) (r : Cd_in.R.denote) (outBits : List Bool),
      outBits = serBits r → RMatch t r → outBnd r →
      BitCodec.encode (⟨t, (gameOf G_in).decR t outBits⟩ : Σ q', G_in.Range q') =
        BitCodec.encode t ++ outBits ∧ (gameOf G_in).decR t outBits = Cd_in.rdec t r)
    (ansIn : G_in.Domain → ℕ) (Q_in Q_pred : G_in.Domain → Prop)
    (hQImp : ∀ t, Q_pred t → Q_in t)
    (hQin : ∀ t, Q_in t → Computational.Proofs.WordRAM.Session.NatFieldsFit.natFieldsFit w Cd_in.Q
      Cd_in.qenc t ∧ (BitCodec.encode t).length ≤ sessQueryMaxF8 ℓ n_red)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    [OracleRangeCodec W] (hWin : RAMWordWindow w) (P : SessPrimArgs ℓ Pt)
    {I_chal : Iface (atomicSig ℓ Pt) (unifSpec + W)} (wb : WireBij W I_chal)
    (qc : QueryCode (f8BaseI P I_chal))
    (Ans : AnsPred (f8JRe P I_chal (pos_of_ramWordWindow hWin)))
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ) (hbNE : ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) bPrim)
    (hbLe : ∀ pq, bPrim pq ≤ sessOpAnsCap ℓ pq.1) (ansG_out : W.Domain → ℕ)
    (hansG_lo : ∀ gq, 1 ≤ ansG_out gq) (n_out : ℕ) (qPredOut : W.Domain → Prop)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp) (cc : CodecCode (atomicSig ℓ Pt))
    (htDEq : cc.tD = tD) (T_run T : OracleRAMTransducer) (R_dyn : f8Red P Cd_in I_chal)
    (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R_dyn)
    (pkg : Fig8TargetPkg Cd_in hWin P wb qc Ans R_dyn bPrim ansG_out)
    (hTeq : let hw0 := pos_of_ramWordWindow hWin; let EC_re := f8ECRe P hw0 qc
      let R_re := f8RRe P hw0 R_dyn
      T_run = compileRedB 35 w (f8E P w) EC_re R_re
        (nativeRC (f8E P w) EC_re R_re cc FB HB dst xI xS_run xF))
    (hProgs : (∃ (initP handleP finishP : RAMProgram numRegs),
        T_run = mkTransducer initP handleP finishP T_run.tInit T_run.tStep T_run.tFin ∧
        T = mkTransducer initP handleP finishP T.tInit T.tStep T.tFin) ∧
      (T_run.tInit ≤ T.tInit ∧ T_run.tStep ≤ T.tStep ∧ T_run.tFin ≤ T.tFin))
    (hCaps : 6 ≤ T.r ∧ T.r ≤ 256 ∧ T.descBits ≤ 2 ^ 55 ∧
      T.initP.length + T.handleP.length + T.finishP.length ≤ 2 ^ 42)
    (hTimeSum : T_run.tInit + q * T_run.tStep + T_run.tFin ≤ tBound)
    (hWExSum : xI / 1024 + q * (xS_run / 1024) + xF / 1024 ≤
      64 * ratchetCostBudgetN q (qep + 1) + 4 * (q + 1) * (n_red + 1))
    (hQPrim : (f8RRe P (pos_of_ramWordWindow hWin) R_dyn).totalQueries
      (wFig8Prim W P.C P.K P.Dh P.encPt P.encT P.decT P.lam I_chal) (fun _ => 0) q ≤
        ratchetCostBudgetN q (qep + 1))
    (hQGame :
      let R_re := f8RRe P (pos_of_ramWordWindow hWin) R_dyn
      let wG := wFig8Game W P.C P.K P.Dh P.encPt P.encT P.decT P.lam I_chal
      Comp.queries (I := f8JRe P I_chal (pos_of_ramWordWindow hWin)) wG (fun _ => 0) R_re.init ≤ 4 ∧
      Comp.queries (I := f8JRe P I_chal (pos_of_ramWordWindow hWin)) wG (fun _ => 0) R_re.handle ≤ 2 ∧
      Comp.queries (I := f8JRe P I_chal (pos_of_ramWordWindow hWin)) wG (fun _ => 0) R_re.finish ≤ 4)
    (hNat6 : Fig8Nat6Prop (q := q) Cd_in RMatch outBnd Q_in
      hWin P wb qc Ans cc FB HB dst xI xS_run xF Δ R_dyn)
    (hExtra : ∀ idA idB : IdentityKey,
      let hw0 := pos_of_ramWordWindow hWin; let J_re := f8JRe P I_chal hw0
      let R_re := f8RRe P hw0 R_dyn
      let Q_dom := sessChalQDomWhere (C := P.C) (K := P.K) (Dh := P.Dh) (encPt := P.encPt)
        (encT := P.encT) (decT := P.decT) (lam := P.lam) wb n_out qPredOut
      ∃ ReachExtra : ℕ → R_re.σ.denote → Prop,
        (∀ v ∈ gsupp J_re Ans (wireEval R_re.init (.cons ((idA, idB), ()) .nil)),
          ReachExtra q v.2) ∧
        (∀ k t s, k < q → Q_pred t → ReachExtra (k + 1) s →
          ∀ v ∈ gsupp J_re Ans (wireEval R_re.handle (.cons s (.cons (Cd_in.qenc t) .nil))),
            RMatch t v.1 → outBnd v.1 → (serBits v.1).length ≤ ansIn t ∧ ReachExtra k v.2) ∧
        WireQDom J_re Ans Q_dom (wireEval R_re.init (.cons ((idA, idB), ()) .nil)) ∧
        (∀ k t s, k < q → Q_pred t → ReachExtra (k + 1) s →
          WireQDom J_re Ans Q_dom (wireEval R_re.handle (.cons s (.cons (Cd_in.qenc t) .nil)))) ∧
        (∀ k s b, k ≤ q → ReachExtra k s →
          WireQDom J_re Ans Q_dom (wireEval R_re.finish (.cons s (.cons b .nil)))))
    (hDS3Fn : Fig8LikeDesSer3Hyp (n := n_red) (q := q) Cd_in RMatch serBits outBnd hWin P wb qc Ans
      R_dyn cc tD FB HB dst xI xS_run xF Δ)
    (hHaltsFn :
      let hw0 := pos_of_ramWordWindow hWin; let EC_re := f8ECRe P hw0 qc
      let R_re := f8RRe P hw0 R_dyn
      let T_c := compileRedB 35 w (f8E P w) EC_re R_re
        (nativeRC (f8E P w) EC_re R_re cc FB HB dst xI xS_run xF)
      Fig8LikeHalts3Hyp (n := n_red) (q := q) Cd_in RMatch outBnd hWin P wb qc Ans R_dyn tD tS FB
        HB dst xI xS_run xF Δ T_c.initP T_c.handleP T_c.finishP T_c.tInit T_c.tStep T_c.tFin
        (ansBudgetSum bPrim ansG_out))
    (hQOut :
      let hw0 := pos_of_ramWordWindow hWin; let R_re := f8RRe P hw0 R_dyn
      Fig8QOutProp (ℓ := ℓ) (w := w) (q := q) (n_red := n_red) (qOut := qOut) G_in W primImpl
        bPrim ansIn ansG_out Q_pred T T_run.tInit T_run.tStep T_run.tFin
        (f8QSpec P hw0 R_re.init xI) (f8QSpec P hw0 R_re.handle xS_run)
        (f8QSpec P hw0 R_re.finish xF)) :
    SessAdv1Spec ℓ Pt G_in W ansIn (sessQueryMaxF8 ℓ n_red) ansG_out n_out
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn w n_red q qOut
      (ratchetCostBudgetN q (qep + 1)) tBound primImpl T Q_pred qPredOut (fun _ _ => True) bPrim := by
  let hw0 := pos_of_ramWordWindow hWin; let J_re := f8JRe P I_chal hw0
  let BR := f8BR P hw0 wb; let _ := BR.domCodec; let _ := BR.pairCodec
  let E := f8E P w; let EC_re := f8ECRe P hw0 qc; let R_re := f8RRe P hw0 R_dyn
  let rc_re := nativeRC E EC_re R_re cc FB HB dst xI xS_run xF
  let T_c := compileRedB 35 w E EC_re R_re rc_re
  let e := WireIso.ofBij BR; let ansW := ansBudgetSum bPrim ansG_out
  let f := f8ReFn P I_chal hw0; let A₀ : AnsPred J_re := f8AnsPred P wb pkg.capChal
  let Q_dom := sessChalQDomWhere (C := P.C) (K := P.K) (Dh := P.Dh) (encPt := P.encPt)
    (encT := P.encT) (decT := P.decT) (lam := P.lam) wb n_out qPredOut
  let qBufOK := stageQBufOKWhere (sessPrimSpec ℓ Pt) W n_out qPredOut
  obtain ⟨⟨_, _, _, hMk1, hMk2⟩, htI_le, htS_le, htF_le⟩ := hProgs
  let QI := f8QSpec P hw0 R_re.init xI; let QS := f8QSpec P hw0 R_re.handle xS_run
  let QF := f8QSpec P hw0 R_re.finish xF
  have hNE := shortAnsNonemptyAt_sum hbNE (shortAnsNonemptyAt_optRange pkg.hSplit pkg.hDflt hansG_lo)
  have hCapOp_ans := sessOpOfBaseTag_ansB_le (C := P.C) (K := P.K) (Dh := P.Dh) (encPt := P.encPt)
    (encT := P.encT) (decT := P.decT) (lam := P.lam) hw0 wb hbLe ansG_out
  have hNonChal := shortAnsAt_opCap_nonChal (C := P.C) (K := P.K) (Dh := P.Dh) (encPt := P.encPt)
    (encT := P.encT) (decT := P.decT) (lam := P.lam) hw0 pkg.hSplit wb hbLe ansG_out
  have hPA₀ : ∀ g x' y', ShortAnsAt (wireSpec J_re) (ansW ∘ e.toQ) ⟨g, x'⟩ y' → A₀ g x' y' := by
    rintro (g₁ | (g₂ | g₀)) x' y' hS
    · exact hNonChal.1 g₁ x' y' hS
    · exact hNonChal.2 g₂ x' y' hS
    · exact pkg.hChalPA g₀ x' y' hS
  have hROps := reSamp_liftFig8_redOps f hOps; have hQFlat := reSamp_liftFig8_queriesIn_flat f R_dyn
  have hExpr := fun {Γ' t'} (e' : Expr (f8Ops P) Γ' t') he' =>
    compileExpr_sessPureExtCode_ok hWin.1 (B := 35) (by decide) (by have := hWin.2; omega)
      RAMMacros.none e' he'
  have hSampOK := atomicSampCodeR_ok35' (O := f8Ops P) (I := J_re)
    (qc := BR.domCodec) (ac := BR.pairCodec) (M := RAMMacros.none) Ans hWin.1 rfl
  have hqcCan := pkg.hqcCanFn (ShortAnsAt (wireSpec J_re) (ansW ∘ e.toQ)) Q_dom qBufOK
    (stageQBufOKWhere_of_sessChalQDomWhere hw0 wb qPredOut)
  have hEC_eq : EC_re = concreteExtCodeC (atomicSampCodeR (I := J_re) w hw0 rfl) (reSampQC f qc) :=
    reSampEC_sessBaseExtCodeC_eq (ℓ := ℓ) (Pt := Pt) w hw0 qc
  have hXQ1024 := let ⟨chalQC, hq⟩ := pkg.hqcXQ
    hq ▸ mul_1024_wtStageExtra_le_opCap_XQ hWin.1 hw0 wb chalQC hbLe
  obtain ⟨hWtP, hWtG, hWtSum⟩ := wtStage_toQ_le (C := P.C) (K := P.K) (Dh := P.Dh) (encPt := P.encPt)
    (encT := P.encT) (decT := P.decT) (lam := P.lam) hw0 wb
  have hEC_ht := pkg.hEC_htFn (ShortAnsAt (wireSpec J_re) (ansW ∘ e.toQ))
    (fun g x' y' o ho hS => shortAnsAt_le_sessWireAnsA hw0 pkg.hSplit wb e ansW g (sessOpAnsCap ℓ o)
      (fun z => hCapOp_ans g z o ho) x' y' hS) pkg.hChalPA
  have mkBridge : ∀ {Γ t} (pc : Computational.Proofs.WordRAM.Compile.CompileRed.PhaseCode)
      (cm : Comp (f8Ops P) J_re Γ t) (X : Env Γ → ℕ) (hX : CompXB Ans E EC_re cm X)
      (hG : Computational.Proofs.WordRAM.Compile.CompCompile.GenOKC w RAMMacros.none (aEnc ℓ Pt)
        Ans 35 (Computational.Proofs.WordRAM.Compile.CompCompile.compileComp w E EC_re cm)
        (compLen E EC_re cm) (compReq E EC_re cm) X cm)
      (hOp : Computational.Proofs.WordRAM.Compile.CodeSizeDepth.CompOps sessPureOpB cm)
      (hFl : Computational.Proofs.WordRAM.Compile.CompCompileOn.QueriesIn (I := J_re)
        (f8FlatTag P I_chal) cm)
      (hNC : ∀ hL : RedLoopQueriesIn isNonChalTag R_re,
        Computational.Proofs.WordRAM.Session.Fig8DynNoChalLoops.LoopQueriesIn isNonChalTag cm)
      (tLim tPhase : ℕ) (hRoom : compReq E EC_re cm ≤ pc.room) (hxMax : tLim = pc.xMax)
      (htEq : tPhase = pc.tPre + (35 * cm.cost + tLim) + pc.tSuf + 1)
      (snap : RAMSnapshot numRegs) (inBits : List Bool) (ρ : Env Γ) (hXle : X ρ ≤ tLim)
      {α : Type} (fOut : t.denote → α) (Post : List Bool × RAMSnapshot numRegs → α → Prop)
      (hFits : compFitsW w (aEnc ℓ Pt) Ans cm ρ)
      (hDS : DesSerOKG J_re w RAMMacros.none (aEnc ℓ Pt) Ans pc (compilePhase w E EC_re pc cm)
        (compLen E EC_re cm) (35 * cm.cost + tLim) snap inBits cm ρ fOut Post),
      (∀ (P_ram : List Bool → RAMSnapshot numRegs → Prop),
        (∀ outBits snap' v, v ∈ gsupp J_re Ans (wireEval cm ρ) →
          Post (outBits, snap') (fOut v) → P_ram outBits snap') →
        RAMPhaseRawHaltsAt (r := numRegs) (sessPrimSpec ℓ Pt + W) w RAMMacros.none
          (compilePhase w E EC_re pc cm) tPhase (f8QSpec P hw0 cm tLim).qTotal ansW P_ram snap inBits) ∧
      StagePhaseQBound (r₀ := numRegs) (sessPrimSpec ℓ Pt) W w bPrim ansG_out
        (compilePhase w E EC_re pc cm) tPhase (f8QSpec P hw0 cm tLim) snap inBits := by
    intro Γ t pc cm X hX hG hOp hFl hNC tLim tPhase hRoom hxMax htEq snap inBits ρ hXle
      α fOut Post hFits hDS
    subst hxMax
    have hWC := wCost_mono_rem (ecEq_wCost_of_compXB_div E EC_re _ _ hEC_eq
      (wt := fun p => BankedSessionPhaseQ.wtStageExtra w bPrim 512 (BR.toQ p.1 p.2))
      (show (0 : ℕ) < 1024 by decide) hXQ1024 hX hFl ρ) (Nat.div_le_div_right hXle)
    rcases pkg.hMode with hEq | ⟨clFn, hA_clamp, hEqAns, hIdNonChal, hqcOK, hqcClamp, hNoChal⟩
    · have hPA : ∀ g x' y', ShortAnsAt (wireSpec J_re) (ansW ∘ e.toQ) ⟨g, x'⟩ y' → Ans g x' y' :=
        fun g x' y' hS => by rw [← hEq]; exact hPA₀ g x' y' hS
      have hPOK : PhaseOKG w RAMMacros.none (aEnc ℓ Pt) Ans (compilePhase w E EC_re pc cm) tPhase
          snap inBits cm ρ fOut Post :=
        htEq ▸ phaseOKG_of_genOKC hG pc hRoom snap inBits ρ hXle fOut Post hDS hFits
      exact ⟨fun P_ram hPost => ramPhaseRawHaltsAt_of_phaseOKG_wireIso e w RAMMacros.none
          (aEnc ℓ Pt) Ans _ tPhase (f8QSpec P hw0 cm pc.xMax).qTotal ansW snap inBits cm ρ fOut Post
          P_ram hPOK hPA (comp_queries_le_add hWtSum cm)
          (fun outBits snap' v _ hv hp => hPost outBits snap' v hv hp),
        stagePhaseQBound_of_phaseOKG_wireIso e bPrim ansG_out w (aEnc ℓ Pt) Ans (fun _ _ => True)
          _ tPhase snap inBits cm ρ fOut Post hPOK (fun g x' y' _ hS => hPA g x' y' hS)
          (compQFit_true Ans cm ρ) _ _ hWtP hWtG (pc.xMax / 1024) hWC⟩
    · have hCl := ecEq_clampOKOn_exprOn hEqAns hIdNonChal E EC_re _ _ hEC_eq hExpr hSampOK
        hqcOK hqcClamp le_rfl hX hOp hFl (noChalInLoops_of_loopQueriesIn (hNC hNoChal))
      exact ⟨fun P_ram hPost => desSerOKG_clamped_rawHalts_wireIso e w (aEnc ℓ Pt) Ans A₀ clFn
          (fun _ _ => True) pc cm hCl hRoom (35 * cm.cost + pc.xMax) tPhase
          (f8QSpec P hw0 cm pc.xMax).qTotal htEq.symm.le ansW snap inBits ρ
          (Nat.add_le_add_left hXle _) fOut Post P_ram hFits hDS
          (fun g x' a _ hS => hPA₀ g x' a hS) (fun g x' a _ ha => hA_clamp g x' a ha)
          (compQFit_true Ans cm ρ) (comp_queries_le_add hWtSum cm) hPost,
        stagePhaseQBound_of_desSerOKG_clamped_wireIso e bPrim ansG_out w (aEnc ℓ Pt) Ans A₀ clFn
          (fun _ _ => True) pc cm hCl hRoom (35 * cm.cost + pc.xMax) tPhase htEq.symm.le snap
          inBits ρ (Nat.add_le_add_left hXle _) fOut Post hFits hDS
          (fun g x' a _ hS => hPA₀ g x' a hS) (fun g x' a _ ha => hA_clamp g x' a ha)
          (compQFit_true Ans cm ρ) _ _ hWtP hWtG (pc.xMax / 1024) hWC⟩
  have hPhasesAll : ∀ x : (IdentityKey × IdentityKey) × Unit,
      Fig8PhaseTriple (ℓ := ℓ) (w := w) (q := q) G_in W Q_pred (fun _ _ => True) qBufOK bPrim
        ansIn ansG_out T.initP T.handleP T.finishP T_run.tInit T_run.tStep T_run.tFin QI QS QF x := by
    rintro ⟨⟨idA, idB⟩, ⟨⟩⟩
    let x : (dynInTy (ℓ := ℓ) (Pt := Pt) .unit).denote := ((idA, idB), ())
    obtain ⟨Reach_dyn, hNat, hOutM, ⟨XS, hXS, hXS_le⟩, ⟨XF, hXF, hXF_le⟩, hFitsS, hFitsF⟩ :=
      hNat6 idA idB
    obtain ⟨ReachExtra, hRE_I, hRE_S, hQD_I, hQD_S, hQD_F⟩ := hExtra idA idB
    have hRB := hNat.toRB (by decide) (by have := hWin.2; omega)
    obtain ⟨XI, hXI, hXI_le⟩ := hNat.xInit
    rw [congrArg OracleRAMTransducer.tInit hTeq, congrArg OracleRAMTransducer.tStep hTeq,
      congrArg OracleRAMTransducer.tFin hTeq]
    refine transport_transducer_progs
      (fun r initP handleP finishP => Fig8PhaseTriple (ℓ := ℓ) (w := w) (q := q) (r := r) G_in W
        Q_pred (fun _ _ => True) qBufOK bPrim ansIn ansG_out initP handleP finishP _ _ _ QI QS QF x)
      (hTeq.symm.trans hMk1) hMk2 ?_
    let Reach := fun k s => Reach_dyn k s ∧ ReachExtra k s
    have hCanI := ecEq_canonOn_exprOn E EC_re _ _ hEC_eq hExpr hSampOK hqcCan le_rfl hXI hROps.1 hQFlat.init
    have hCanS := ecEq_canonOn_exprOn E EC_re _ _ hEC_eq hExpr hSampOK hqcCan le_rfl hXS hROps.2.1 hQFlat.handle
    have hCanF := ecEq_canonOn_exprOn E EC_re _ _ hEC_eq hExpr hSampOK hqcCan le_rfl hXF hROps.2.2 hQFlat.finish
    have hOutM2 : ∀ k t s, k < q → Q_pred t → Reach (k + 1) s →
        ∀ v ∈ gsupp J_re Ans (wireEval R_re.handle (.cons s (.cons (Cd_in.qenc t) .nil))),
          RMatch t v.1 ∧ outBnd v.1 := fun k t s hk ht hR => hOutM k t s hk (hQImp t ht) hR.1
    obtain ⟨hDSGI, hStepBundle, hFinBundle⟩ := hDS3Fn x Q_pred (fun t ht => hQin t (hQImp t ht))
      hNat.layInit hNat.layStep hNat.layFin (htDEq ▸ hNat.ΔInit) (htDEq ▸ hNat.ΔStep)
      (htDEq ▸ hNat.ΔFin) Reach XI hXI XS hXS XF hXF hOutM2
    have hBrI := mkBridge rc_re.init R_re.init XI hXI (pkg.hGen.init hXI) hROps.1 hQFlat.init
      (fun h => h.1) xI T_c.tInit le_rfl rfl rfl (RAMSnapshot.empty numRegs) (BitCodec.encode x)
      (.cons x .nil) hXI_le id _ hRB.fitsInit hDSGI
    have hBrS := fun {k : ℕ} (hk : k < q) {snap : RAMSnapshot numRegs} {s : R_re.σ.denote}
        (hinv : InvN w (aEnc ℓ Pt) HB Δ q R_re.σ (k + 1) snap s) (hR : Reach (k + 1) s)
        (t : G_in.Domain) (ht : Q_pred t) =>
      mkBridge rc_re.step R_re.handle XS hXS (pkg.hGen.handle hXS) hROps.2.1 hQFlat.handle
        (fun h => h.2.1) xS_run T_c.tStep le_rfl rfl rfl snap (BitCodec.encode t)
        (.cons s (.cons (Cd_in.qenc t) .nil)) (hXS_le _ t s hk (hQImp t ht) hR.1) id _
        (hFitsS _ t s hk (hQImp t ht) hR.1) (hStepBundle _ hk snap s hinv hR t ht)
    have hBrF := fun {k : ℕ} (hk : k ≤ q) {snap : RAMSnapshot numRegs} {s : R_re.σ.denote}
        (hinv : InvN w (aEnc ℓ Pt) HB Δ q R_re.σ k snap s) (hR : Reach k s) (b : Bool) =>
      mkBridge rc_re.fin R_re.finish XF hXF (pkg.hGen.finish hXF) hROps.2.2 hQFlat.finish
        (fun h => h.2.2) xF T_c.tFin le_rfl rfl rfl snap (BitCodec.encode b)
        (.cons s (.cons b .nil)) (hXF_le _ s b hk hR.1) id _ (hFitsF _ s b hk hR.1)
        (hFinBundle _ hk snap s hinv b)
    have hRawI := hBrI.1 (fun _ snap => ∃ s, True ∧ (InvN w (aEnc ℓ Pt) HB Δ q R_re.σ q snap s ∧ Reach q s))
      (fun _ _ v hv ⟨_, hinv⟩ => ⟨v.2, trivial, hinv, hRB.reachInit v hv, hRE_I v hv⟩)
    have hRawS : ∀ {k : ℕ} (_ : k < q) {snap : RAMSnapshot numRegs} {s : R_re.σ.denote},
        InvN w (aEnc ℓ Pt) HB Δ q R_re.σ (k + 1) snap s ∧ Reach (k + 1) s →
        ∀ {bs : List Bool}, (∃ t : G_in.Domain, Q_pred t ∧ bs = BitCodec.encode t) →
          RAMPhaseRawHaltsAt (r := numRegs) (sessPrimSpec ℓ Pt + W) w RAMMacros.none T_c.handleP
            T_c.tStep QS.qTotal ansW
            (fun outBits snap' => ∃ s',
              (∀ gq, bs = BitCodec.encode gq → Q_pred gq →
                outBits.length ≤ ansIn gq ∧
                BitCodec.encode (⟨gq, (gameOf G_in).decR gq outBits⟩ : Σ q', G_in.Range q') =
                  BitCodec.encode gq ++ outBits ∧ True) ∧
              (InvN w (aEnc ℓ Pt) HB Δ q R_re.σ k snap' s' ∧ Reach k s')) snap bs := by
      rintro k hk snap s ⟨hinv, hR⟩ _ ⟨t, ht, rfl⟩
      refine (hBrS hk hinv hR t ht).1 _ fun outBits snap' v hv ⟨hout, hinv'⟩ => ?_
      have hqIn := hQImp t ht; obtain ⟨hm, hbnd⟩ := hOutM k t s hk hqIn hR.1 v hv
      obtain ⟨hbitsLe, hRE'⟩ := hRE_S k t s hk ht hR.2 v hv hm hbnd
      refine ⟨v.2, fun gq hgq _ => ?_, hinv', hRB.reachStep k s hk hR.1 t hqIn v hv, hRE'⟩
      have hqEq := hDomInj hgq; subst hqEq
      exact ⟨by dsimp only [id] at hout; rw [hout]; exact hbitsLe,
        (hPairEnc gq v.1 outBits hout hm hbnd).1, trivial⟩
    have hRawF : ∀ {k : ℕ} (_ : k ≤ q) {snap : RAMSnapshot numRegs} {s : R_re.σ.denote},
        InvN w (aEnc ℓ Pt) HB Δ q R_re.σ k snap s ∧ Reach k s →
        ∀ {bs : List Bool}, (∃ b : Bool, bs = BitCodec.encode b) →
          RAMPhaseRawHaltsAt (r := numRegs) (sessPrimSpec ℓ Pt + W) w RAMMacros.none T_c.finishP
            T_c.tFin QF.qTotal ansW (fun _ _ => True) snap bs := by
      rintro k hk snap s ⟨hinv, hR⟩ _ ⟨b, rfl⟩
      exact (hBrF hk hinv hR b).1 _ (fun _ _ _ _ _ => trivial)
    obtain ⟨hHaltI, hHaltS, hHaltF⟩ := hHaltsFn x Q_pred (fun t ht => hQin t (hQImp t ht))
      hNE hEC_ht hNat.layInit hNat.layStep hNat.layFin (htDEq ▸ hNat.ΔInit) (htDEq ▸ hNat.ΔStep)
      (htDEq ▸ hNat.ΔFin) Reach XI hXI hXI_le XS hXS (fun k t s hk ht hR => hXS_le k t s hk (hQImp t ht) hR.1)
      XF hXF (fun k s b hk hR => hXF_le k s b hk hR.1) hOutM2 hRB.fitsInit
      (fun k t s hk ht hR => hFitsS k t s hk (hQImp t ht) hR.1)
      (fun k s b hk hR => hFitsF k s b hk hR.1) hRawI hRawS hRawF
    let InvT := fun k snap s =>
      (InvN w (aEnc ℓ Pt) HB Δ q R_re.σ k snap s ∧ Reach k s) ∧ ∀ a ∈ snap.touched, a < Hmax HB Δ q + tS
    refine ⟨fun k snap => k ≤ q ∧ ∃ s, InvT k snap s, ⟨?_, ?_, hBrI.2⟩, ?_, ?_⟩
    · exact ramPhaseHaltsStepAt_mono_post (fun _ _ ⟨s, _, hI⟩ => ⟨rfl, le_rfl, s, hI⟩) hHaltI
    · exact ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso e ansW w (aEnc ℓ Pt) Ans Q_dom
        qBufOK rc_re.init R_re.init hCanI le_rfl (35 * R_re.init.cost + xI) T_c.tInit
        (RAMSnapshot.empty numRegs) (BitCodec.encode x) (.cons x .nil)
        (Nat.add_le_add_left hXI_le _) id _ hRB.fitsInit hQD_I hDSGI
    · rintro fuel snap ⟨hfuel, s, hInvT⟩ gq hq_in
      have hk : fuel < q := by omega
      refine ⟨ramPhaseHaltsStepAt_mono_post
          (fun _ _ ⟨s', hp, hI'⟩ =>
            let ⟨h1, h2, h3⟩ := hp gq rfl hq_in; ⟨h1, h2, h3, Nat.le_of_lt hk, s', hI'⟩)
          (hHaltS hk hInvT ⟨gq, hq_in, rfl⟩),
        ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso e ansW w (aEnc ℓ Pt) Ans Q_dom
          qBufOK rc_re.step R_re.handle hCanS le_rfl (35 * R_re.handle.cost + xS_run) T_c.tStep snap
          (BitCodec.encode gq) (.cons s (.cons (Cd_in.qenc gq) .nil))
          (Nat.add_le_add_left (hXS_le fuel gq s hk (hQImp gq hq_in) hInvT.1.2.1) _) id _
          (hFitsS fuel gq s hk (hQImp gq hq_in) hInvT.1.2.1)
          (hQD_S fuel gq s hk hq_in hInvT.1.2.2) (hStepBundle fuel hk snap s hInvT.1.1 hInvT.1.2 gq hq_in),
        (hBrS hk hInvT.1.1 hInvT.1.2 gq hq_in).2⟩
    · rintro fuel snap ⟨hfuel, s, hInvT⟩ b
      exact ⟨hHaltF hfuel hInvT ⟨b, rfl⟩,
        ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso e ansW w (aEnc ℓ Pt) Ans Q_dom
          qBufOK rc_re.fin R_re.finish hCanF le_rfl (35 * R_re.finish.cost + xF) T_c.tFin snap
          (BitCodec.encode b) (.cons s (.cons b .nil))
          (Nat.add_le_add_left (hXF_le fuel s b hfuel hInvT.1.2.1) _) id _
          (hFitsF fuel s b hfuel hInvT.1.2.1) (hQD_F fuel s b hfuel hInvT.1.2.2)
          (hFinBundle fuel hfuel snap s hInvT.1.1 b),
        (hBrF hfuel hInvT.1.1 hInvT.1.2 b).2⟩
  choose Inv hInvSpec using hPhasesAll
  have htSK : T.tStepK = [] := by rw [hMk2]; rfl
  exact ⟨hCaps.1, hCaps.2.1, hCaps.2.2.1, hCaps.2.2.2,
    hQOut Inv fun x => ⟨⟨(hInvSpec x).1.1, (hInvSpec x).1.2.2⟩,
      fun f s hI gq hq => ⟨((hInvSpec x).2.1 f s hI gq hq).1, ((hInvSpec x).2.1 f s hI gq hq).2.2⟩,
      fun f s hI b => ⟨((hInvSpec x).2.2 f s hI b).1, ((hInvSpec x).2.2 f s hI b).2.2⟩⟩,
    ⟨T_run.tInit, T_run.tStep, T_run.tFin, QI, QS, QF, Inv, htI_le,
      fun _ _ _ => by dsimp only [MainSecurity.stepFuel]; rw [htSK]; exact htS_le, htF_le,
      hTimeSum, hQPrim, hQGame.1, hQGame.2.1, hQGame.2.2, le_rfl, le_rfl, le_rfl, hWExSum,
      fun x _ => ⟨(hInvSpec x).1, fun f s hI gq hq _ => (hInvSpec x).2.1 f s hI gq hq,
        (hInvSpec x).2.2⟩⟩⟩

omit [BitCodec Pt] [Inhabited Pt] [SampleableType Pt] in
private theorem elimDynRed_redOps_of_inst {ιIn : Type} {G_in : OracleSpec ιIn}
    {Cd_in : GameCodec (atomicSig ℓ Pt) G_in} {ιT : Type} {T : OracleSpec ιT}
    {I : Iface (atomicSig ℓ Pt) T} (P : SessPrimArgs ℓ Pt)
    {R_ext : CostedReduction (dynExtOps
      (atomicFig8Ops ℓ Pt P.C P.Dh P.encPt P.encT P.lam)) I G_in Cd_in
      .unit .unit .bool .bool}
    {R_stat : CostedReduction (atomicFig8Ops ℓ Pt P.C P.Dh P.encPt P.encT P.lam) I
      G_in Cd_in .unit .unit .bool .bool}
    (hInst : instDynRed
      (pureOpLiftFig8 ℓ Pt P.C P.Dh P.encPt P.encT P.lam) defaultIdKey defaultIdKey R_ext = R_stat)
    (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R_stat) :
    RedOps (fun o => fig8UnliftedOpB o = true)
      (elimDynRed (pureOpLiftFig8 ℓ Pt P.C P.Dh P.encPt P.encT P.lam) R_ext) :=
  redOps_elimDynRed_of_inst (pureOpLiftFig8 ℓ Pt P.C P.Dh P.encPt P.encT P.lam)
    (by rintro p (rfl | rfl) <;> exact ⟨rfl, trivial⟩) (fun _ _ h => h.2) defaultIdKey defaultIdKey
    (R := R_ext) (hInst.symm ▸ hOps)

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem mkQOut_of_qGame {qOut : ℕ} {ιIn : Type} {G_in : OracleSpec ιIn}
    [BitCodec G_in.Domain] [BitCodec (Σ t : G_in.Domain, G_in.Range t)] [OracleRangeCodec G_in]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    [OracleRangeCodec W] {primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp}
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ} {ansIn : G_in.Domain → ℕ} {ansG_out : W.Domain → ℕ}
    {Q_pred : G_in.Domain → Prop} {T_run T : OracleRAMTransducer} {QI QS QF : PhaseQSpec}
    (hProgs : (∃ (initP handleP finishP : RAMProgram numRegs),
        T_run = mkTransducer initP handleP finishP T_run.tInit T_run.tStep T_run.tFin ∧
        T = mkTransducer initP handleP finishP T.tInit T.tStep T.tFin) ∧
      (T_run.tInit ≤ T.tInit ∧ T_run.tStep ≤ T.tStep ∧ T_run.tFin ≤ T.tFin))
    (hQG : QI.qGame + q * QS.qGame + QF.qGame ≤ qOut) :
    Fig8QOutProp (ℓ := ℓ) (w := w) (q := q) (n_red := n_red) (qOut := qOut) G_in W primImpl
      bPrim ansIn ansG_out Q_pred T T_run.tInit T_run.tStep T_run.tFin QI QS QF :=
  fun Inv hInv => by
    obtain ⟨⟨_, _, _, _, hMk2⟩, htI, htS, htF⟩ := hProgs
    have htSK : T.tStepK = [] := by rw [hMk2]; rfl
    exact sessAdv1Spec_hQOutSem_of_qGame_le (ansG_in := ansIn) (ansPredIn := fun _ _ => True)
      (Inv := Inv) htI (fun _ _ _ => by dsimp only [MainSecurity.stepFuel]; rw [htSK]; exact htS) htF
      hQG fun x _ => ⟨⟨ramPhaseHaltsStepAt_mono_post (fun _ _ h => h.2) (hInv x).1.1, (hInv x).1.2⟩,
        fun f s hI gq hq _ => (hInv x).2.1 f s hI gq hq, (hInv x).2.2⟩

/-! ## §2. Slice `s3` (`Fig8G`) Helpers & `SessionFig8PhaseSpecs` Closer -/

private theorem compileDynFig8Red_time_le_sessPhaseTimeK {kSlope xS cMul cAdd : ℕ}
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (P : SessPrimArgs ℓ Pt) (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (qc : QueryCode (f8BaseI P I)) (R₀ : f8Red P (fig8SmCodec ℓ Pt) I)
    (hMul : cMul ≤ 480) (hAdd : cAdd ≤ 1000)
    (hxS : xS ≤ (kSlope - 330) * n_red + 2 ^ 20 * ℓ + 2 ^ 42 * (q + 2)) (hkLo : 700 ≤ kSlope)
    (hPhase : PhaseLe (f8RRe P (pos_of_ramWordWindow hWin) R₀) (cMul * fig8SrcCap q + cAdd)) :
    let T := compileDynFig8Red P.C P.K P.Dh P.encPt P.encT P.decT P.lam I w
      (pos_of_ramWordWindow hWin) n_red q qc R₀ xS
    T.tInit + q * T.tStep + T.tFin ≤ sessPhaseTimeK kSlope ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red := by
  intro T; obtain ⟨hcI, hcS, hcF⟩ := hPhase; have hw192 : w ≤ 192 := hWin.2
  have hcap := fig8SrcCap_le_linear (q_lt_two_pow_192_of_hq32 hq32)
  have htd : fig8StepTD ℓ w n_red ≤ 134 * n_red + 2 ^ 32 := by
    dsimp only [fig8StepTD, Computational.Proofs.WordRAM.Session.LinkSlices.sessQueryMaxF8]; omega
  have hts : fig8StepTS ℓ w n_red q ≤ 192 * n_red + 3776 * 2 ^ 28 * (q + 2) + 2 ^ 38 := by
    unfold fig8StepTS
    have hm := Nat.mul_le_mul (show 2 * (9 * w + 160) ≤ 3776 by omega)
      (Nat.add_le_add_right (Nat.mul_le_mul_left 48 hℓ.le) (2 ^ 28 * (q + 2)))
    have h1 : 3776 * (48 * 10 ^ 6 + 2 ^ 28 * (q + 2)) =
        3776 * 48 * 10 ^ 6 + 3776 * 2 ^ 28 * (q + 2) := by ring
    have h2 : 96 * (48 * ℓ + 2 ^ 26) + 2048 ≤ 96 * (48 * 10 ^ 6 + 2 ^ 26) + 2048 := by linarith
    have h3 : 3776 * 48 * 10 ^ 6 + (96 * (48 * 10 ^ 6 + 2 ^ 26) + 2048) ≤ 2 ^ 38 := by norm_num
    linarith
  let f := f8ReFn P I (pos_of_ramWordWindow hWin)
  let RL := liftSessBaseRed ℓ Pt W P.C P.K P.Dh P.encPt P.encT P.decT P.lam I (fig8ToSessOps P.K P.decT R₀)
  dsimp only [f8RRe, reSampR] at hcI hcS hcF
  rw [cost_reSampC f RL.init] at hcI; rw [cost_reSampC f RL.handle] at hcS
  rw [cost_reSampC f RL.finish] at hcF
  have hC : cMul * fig8SrcCap q + cAdd ≤ 480 * (29000000 * (q + 2)) + 1000 :=
    Nat.add_le_add (Nat.mul_le_mul hMul hcap) hAdd
  have hstep_le : T.tStep ≤
      kSlope * n_red + (16800 * 29000000 + 2 ^ 42 + 3776 * 2 ^ 28) * (q + 2) + 2 ^ 41 := by
    change (fig8StepTD ℓ w n_red + 5) + (35 * RL.handle.cost + xS) +
      (7 + (2 + fig8StepTS ℓ w n_red q)) + 1 ≤ _
    have hkn : (kSlope - 330) * n_red + 330 * n_red = kSlope * n_red := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    omega
  have hqm : q * T.tStep ≤ kSlope * (q * n_red) +
      (16800 * 29000000 + 2 ^ 42 + 3776 * 2 ^ 28) * (q * q + 2 * q) + 2 ^ 41 * q :=
    (Nat.mul_le_mul_left q hstep_le).trans (by ring_nf; exact le_rfl)
  have hinit_le : T.tInit ≤
      326 * n_red + (16800 * 29000000 + 2 ^ 32 + 3776 * 2 ^ 28) * (q + 2) + 2 ^ 41 := by
    change (1 + (fig8StepTD ℓ w n_red + 5)) + (35 * RL.init.cost + dynFig8XI ℓ q) +
      (7 + (2 + fig8StepTS ℓ w n_red q)) + 1 ≤ _
    dsimp only [dynFig8XI, fig8XI]; omega
  have hfin_le : T.tFin ≤
      326 * n_red + (16800 * 29000000 + 3776 * 2 ^ 28) * (q + 2) + 2 ^ 39 := by
    change (fig8StepTD ℓ w n_red + 5) + (35 * RL.finish.cost + dynFig8XF) +
      (3 + (2 + fig8StepTS ℓ w n_red q)) + 1 ≤ _
    dsimp only [dynFig8XF, fig8XF]; omega
  dsimp only [sessPhaseTimeK]
  have hsq : (q + 3) ^ 2 = q * q + 6 * q + 9 := by ring
  have hnr : kSlope * (q + 1) * (n_red + 1) =
      kSlope * (q * n_red) + kSlope * n_red + kSlope * q + kSlope := by ring
  have h652 : 652 * n_red ≤ kSlope * n_red := Nat.mul_le_mul_right n_red (by omega)
  rw [hsq, hnr]; omega

private theorem sessPhaseTimeK_930_le_std (ℓ q qF c_map n_red : ℕ) :
    sessPhaseTimeK 930 ℓ q qF c_map n_red ≤ sessPhaseTimeStd ℓ q qF c_map n_red := by
  unfold sessPhaseTimeK sessPhaseTimeStd
  exact Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.mul_le_mul_right (n_red + 1) (Nat.mul_le_mul_right (qF + 1) (by decide : 930 ≤ 1024))) _)
    1024

omit [BitCodec Pt] [Inhabited Pt] in
private theorem dynSinglePair_queries_eq_local {ιW : Type} {W : OracleSpec ιW}
    {P : SessPrimArgs ℓ Pt} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {idA idB : IdentityKey}
    {R_def R_id : CostedReduction (atomicFig8Ops ℓ Pt P.C P.Dh P.encPt P.encT P.lam)
      (withAtomicSmp I) (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) .unit .unit .bool .bool}
    (hp : DynSinglePair idA idB R_def R_id) :
    (dynFig8SingleRed R_def).init.queries (fun _ => 1) (fun _ => 0) = R_id.init.queries (fun _ => 1) (fun _ => 0) ∧
    (dynFig8SingleRed R_def).handle.queries (fun _ => 1) (fun _ => 0) = R_id.handle.queries (fun _ => 1) (fun _ => 0) ∧
    (dynFig8SingleRed R_def).finish.queries (fun _ => 1) (fun _ => 0) = R_id.finish.queries (fun _ => 1) (fun _ => 0) := by
  cases hp with
  | splitTail _ tail _ _ =>
      refine ⟨?_, rfl, rfl⟩
      dsimp only [dynFig8SingleRed, dynPureAuxInit, dynPureAuxBind]; simp only [Comp.queries, zero_add]
      exact comp_renameM_queries_eq _ _ tail _
  | dummyRet _ _ _ _ =>
      refine ⟨?_, rfl, rfl⟩
      change (Comp.bind (.ret (.snd .v0)) (.ret (.pair .unit .unit)) :
        Comp (atomicFig8Ops ℓ Pt P.C P.Dh P.encPt P.encT P.lam) (withAtomicSmp I)
          [dynInTy .unit] (.prod .unit .unit)).queries (fun _ => 1) (fun _ => 0) = 0
      simp [Comp.queries]

omit [BitCodec Pt] [Inhabited Pt] in
private theorem compileSmAtomic_totalQueries_le (P : SessPrimArgs ℓ Pt) (idOf : Party → IdentityKey)
    (R) {qRun b : ℕ} (hR : R.totalQueries (fun _ => 1) (fun _ => 0) qRun ≤ b) :
    (compileSmAtomic ℓ Pt P.C P.Dh P.encPt P.encT idOf P.lam R).totalQueries (fun _ => 1) (fun _ => 0) qRun ≤ b := by
  unfold compileSmAtomic guardRed; split_ifs
  · refine (compilePureAuxRed_totalQueries_le _ _ R _ _ _ _ ?_ ?_ qRun).trans hR
    · intro s; cases s <;> simp [smPureAuxBundle, smSampMacro, Comp.queries]
    · intro g; cases g <;> simp [Comp.queries]
  · simp [dummyRed, CostedReduction.totalQueries, Comp.queries]

omit [Inhabited Pt] in
private theorem dynSinglePair_qGame_total_le_q (hw0 : 0 < w) (P : SessPrimArgs ℓ Pt) (q : ℕ)
    {R_def R_id : CostedReduction (atomicFig8Ops ℓ Pt P.C P.Dh P.encPt P.encT P.lam)
      (withAtomicSmp (fig8SmIface ℓ Pt)) (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) .unit .unit .bool .bool}
    (hp : DynSinglePair defaultIdKey defaultIdKey R_def R_id)
    (hq : R_id.totalQueries (fun _ => 1) (fun _ => 0) q ≤ q) :
    let R_re := f8RRe P hw0 (dynFig8SingleRed R_def)
    let wG := wFig8Game (Fig8G Pt ℓ) P.C P.K P.Dh P.encPt P.encT P.decT P.lam (fig8SmIface ℓ Pt)
    Comp.queries (I := f8JRe P (fig8SmIface ℓ Pt) hw0) wG (fun _ => 0) R_re.init +
      q * Comp.queries (I := f8JRe P (fig8SmIface ℓ Pt) hw0) wG (fun _ => 0) R_re.handle +
      Comp.queries (I := f8JRe P (fig8SmIface ℓ Pt) hw0) wG (fun _ => 0) R_re.finish ≤ q := by
  intro R_re wG
  have hre := reSamp_liftFig8_phase_queries_wGame (W := Fig8G Pt ℓ) (I := fig8SmIface ℓ Pt)
    (K := P.K) (decT := P.decT) hw0 (dynFig8SingleRed R_def)
  have hdyn := dynSinglePair_queries_eq_local (P := P) hp
  dsimp only [CostedReduction.totalQueries] at hq
  exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) (hre.1.trans hdyn.1)
    (congrArg (q * ·) (hre.2.1.trans hdyn.2.1))) (hre.2.2.trans hdyn.2.2)).trans_le hq

omit [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem isQueryBoundP_to_f8Class {X : OracleComp (unifSpec + Fig8G Pt ℓ) Bool}
    (hX : IsQueryBoundP X (fun qy => qy.isRight = true) q) :
    (qbClasses Pt ℓ n q).f8 X := hX.of_imp (by rintro (_ | _) h <;> [cases h; rfl])

private theorem dynFig8_fields_eq (P : SessPrimArgs ℓ Pt) (hw0 : 0 < w) (n qep q : ℕ)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt P.C P.K P.Dh P.encPt P.encT P.decT P.lam)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) P.C P.K P.Dh P.encPt P.encT P.decT P.lam
      (extractPtPrfBaseIface ℓ Pt)) (xS : ℕ) :
    let F := (dynSessionRAMRedsTight ℓ Pt P.C P.K P.Dh P.encPt P.encT P.decT P.lam w hw0 n qep q
      hop2PrgParams hop2PrfParams xS).fig8
    let c := fun {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
        [BitCodec (Σ t : W.Domain, W.Range t)] (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) qc R =>
      compileDynFig8Red P.C P.K P.Dh P.encPt P.encT P.decT P.lam I w hw0 n q qc R xS
    F.challSim = c (fig8SmIface ℓ Pt) (qcF8 P hw0 n q) (dynFig8ChallSim (Pt := Pt) ℓ P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q) ∧
    (∀ i, F.privRedB i = c (fig8SmIface ℓ Pt) (qcF8 P hw0 n q) (dynFig8PrivRedB (Pt := Pt) ℓ P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q i)) ∧
    (∀ tL, F.redCKAAuth tL = c (ckaTargetIface ℓ Pt) (ckaQC P.C P.K P.Dh P.encPt P.encT P.decT P.lam w hw0) (dynFig8RedCKAAuth (Pt := Pt) ℓ P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q tL)) ∧
    (∀ tL t, F.redPRNGAuth tL t = c (prngTargetIface ℓ Pt) (qcPrng P hw0) (dynFig8RedPRNGAuth (Pt := Pt) ℓ P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q tL t)) ∧
    (∀ stage la j tL t, F.redFSAuth stage la j tL t = c (fsaeadHeaderIface ℓ Pt) (qcFs P hw0 n q) (dynFig8RedFSAuth (Pt := Pt) ℓ P.C P.Dh P.encPt P.encT P.lam qep q stage la j tL t)) ∧
    (∀ tL i, F.redCKAPriv tL i = c (ckaTargetIface ℓ Pt) (ckaQC P.C P.K P.Dh P.encPt P.encT P.decT P.lam w hw0) (dynFig8RedCKAPriv (Pt := Pt) ℓ P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q tL i)) ∧
    (∀ tL i, F.redCKAPrivU tL i = c (ckaTargetIface ℓ Pt) (ckaQC P.C P.K P.Dh P.encPt P.encT P.decT P.lam w hw0) (dynFig8RedCKAPrivU (Pt := Pt) ℓ P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q tL i)) ∧
    (∀ tL i, F.redPRNGPriv tL i = c (prngTargetIface ℓ Pt) (qcPrng P hw0) (dynFig8RedPRNGPriv (Pt := Pt) ℓ P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q tL i)) ∧
    (∀ i, F.redFSPriv i = c (fsaeadHeaderIface ℓ Pt) (qcFs P hw0 n q) (dynFig8RedFSPriv (Pt := Pt) ℓ P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q i)) ∧
    (∀ i, F.redFSPrivCoin i = c (fsaeadHeaderIface ℓ Pt) (qcFs P hw0 n q) (dynFig8RedFSPrivCoin (Pt := Pt) ℓ P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q i)) :=
  ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-! ## §3. Slice `s4` Outer-`DeliverForge` Helpers -/

private theorem guardRed_totalQueries_le_of_pos {P : Prop} [Decidable P] {S : Sig} {O : Ops S}
    {ι κ : Type} {T : OracleSpec ι} {I : Iface S T} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut out : Ty S} (realR : CostedReduction O I G Cd rIn aIn aOut out)
    (dfltAIn : Expr O [] aIn) (dfltR : Expr O [] Cd.R) (dfltOut : Expr O [] out)
    (wTag : I.Tag → ℕ) (wSamp : I.smp.Samp → ℕ) (qRun qOut : ℕ)
    (hPos : P → realR.totalQueries wTag wSamp qRun ≤ qOut) :
    (guardRed P realR dfltAIn dfltR dfltOut).totalQueries wTag wSamp qRun ≤ qOut := by
  unfold guardRed; split_ifs with hP
  · exact hPos hP
  · rw [dummyRed_totalQueries]; exact Nat.zero_le qOut

private theorem phaseQ_of_tot2 {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι}
    {I : Iface S T} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    {R : CostedReduction O I G Cd rIn aIn aOut out}
    (hTot : ∀ qRun, R.totalQueries (fun _ => 1) (fun _ => 0) qRun ≤ 2 + 2 * qRun) :
    R.init.queries (fun _ => 1) (fun _ => 0) ≤ 2 ∧
    R.handle.queries (fun _ => 1) (fun _ => 0) ≤ 2 ∧
    R.finish.queries (fun _ => 1) (fun _ => 0) ≤ 2 := by
  have h0 := hTot 0; have h1 := hTot 1; have h3 := hTot 3
  dsimp only [CostedReduction.totalQueries] at h0 h1 h3; exact ⟨by omega, by omega, by omega⟩

omit [BitCodec Pt] [Inhabited Pt] [SampleableType Pt] in
private theorem dummyDF_totalQueries_zero (P : SessPrimArgs ℓ Pt) {ιT : Type} {T : OracleSpec ιT}
    (I : Iface (atomicSig ℓ Pt) T) (wTag : I.Tag → ℕ) (wSamp : I.smp.Samp → ℕ) (qRun : ℕ) :
    (dummyFig8SmDFRed ℓ P.C P.Dh P.encPt P.encT P.lam I).totalQueries wTag wSamp qRun = 0 := by
  simp [dummyFig8SmDFRed, CostedReduction.totalQueries, Comp.queries]

private theorem dfBankIdx_of_lt {tL : Option ℕ} {t : ℕ} (ht : t < qep + 3)
    (hshift : (2 ≤ t ∧ tL = some (t - 2)) ∨ (3 ≤ t ∧ tL = some (t - 3))) : DFBankIdx qep tL t := by
  rcases hshift with ⟨h2, hEq⟩ | ⟨h3, hEq⟩
  · exact Or.inl ⟨Finset.mem_Ico.2 ⟨h2, by omega⟩, hEq⟩
  · exact Or.inr ⟨Finset.mem_Ico.2 ⟨h3, by omega⟩, hEq⟩

omit [BitCodec Pt] [Inhabited Pt] [SampleableType Pt] in
private theorem dfAux_tot_le {P_g : Prop} [Decidable P_g] {ιW : Type} {W : OracleSpec ιW}
    {I_out : Iface (atomicSig ℓ Pt) (unifSpec + W)} {S₀ : Sig} {O₀ : Ops S₀}
    {I₀ : Iface S₀ (unifSpec + W)} {Cd₀ : GameCodec S₀ (Fig8DFG Pt ℓ)}
    {auxT : Ty (atomicSig ℓ Pt)} (P : SessPrimArgs ℓ Pt)
    {B : Computational.Proofs.ReductionDsl.PureAuxMacroLift.PureAuxBundle S₀ (atomicSig ℓ Pt) O₀
      (atomicFig8Ops ℓ Pt P.C P.Dh P.encPt P.encT P.lam) I₀ I_out auxT}
    {A : Computational.Proofs.ReductionDsl.PureAuxMacroLift.PureAuxAdapters B.fSort
      (atomicFig8Ops ℓ Pt P.C P.Dh P.encPt P.encT P.lam) Cd₀ (fig8SmCodecDF ℓ Pt) auxT
      .unit .unit .bool .bool .unit .unit .bool .bool}
    {R : CostedReduction O₀ I₀ (Fig8DFG Pt ℓ) Cd₀ .unit .unit .bool .bool}
    {dA dR dO} {qRun b : ℕ}
    (hS : ∀ s, (B.sampMacro s).queries (fun _ => 1) (fun _ => 0) = 0)
    (hG : ∀ g, (B.queryMacro g).queries (fun _ => 1) (fun _ => 0) ≤ 1)
    (hR : R.totalQueries (fun _ => 1) (fun _ => 0) qRun ≤ b) :
    (guardRed P_g (compilePureAuxRed B A R) dA dR dO).totalQueries (fun _ => 1) (fun _ => 0) qRun ≤ b :=
  guardRed_totalQueries_le_of_pos _ _ _ _ _ _ qRun b fun _ =>
    (compilePureAuxRed_totalQueries_le B A R (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 0)
      (fun s => (hS s).le) hG qRun).trans hR

omit [BitCodec Pt] [Inhabited Pt] in
private theorem dynChallSimDF_phase_qGame_zero_one (P : SessPrimArgs ℓ Pt) :
    let R_dyn := dynChallSimDF (Pt := Pt) ℓ P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q
    R_dyn.init.queries (fun _ => 1) (fun _ => 0) = 0 ∧
    R_dyn.handle.queries (fun _ => 1) (fun _ => 0) ≤ 1 ∧
    R_dyn.finish.queries (fun _ => 1) (fun _ => 0) = 0 := by
  intro R_dyn
  have hPaper : ∀ qep0 qRun, (challSimDF'PaperAtomicProg P.Dh P.encPt P.C ℓ P.encT
      (idsOf defaultIdKey defaultIdKey) P.lam qep0 q).totalQueries (fun _ => 1) (fun _ => 0) qRun ≤
      qRun := fun qep0 qRun => by
    unfold challSimDF'PaperAtomicProg compileSmDFAtomic; dsimp only
    exact dfAux_tot_le P
      (fun s => by cases s <;> simp [smDFPureAuxBundle, smDFSampMacro, Comp.queries])
      (fun g => by cases g <;> simp [Comp.queries]) (challSimDF'PaperProg_totalQueries q 3 qep0 qRun).le
  have hAll : ∀ qRun, R_dyn.totalQueries (fun _ => 1) (fun _ => 0) qRun ≤ qRun := fun qRun => by
    dsimp only [R_dyn, dynChallSimDF]; rw [dynFig8SingleRed_totalQueries_eq, v1SessionRedsHaltedClamped_eq]
    dsimp only [clampSessionCostedReductionFamily]; split_ifs
    · rw [v1SessionRedsHaltedRaw_eq]; exact hPaper (qep + 1) qRun
    · dsimp only [clampSessionCostedReductions]; rw [v1SessionRedsHaltedRaw_eq]
      exact hPaper (q + 4 + 1) qRun
  have h0 := hAll 0; have h1 := hAll 1
  dsimp only [R_dyn, CostedReduction.totalQueries] at h0 h1 ⊢; exact ⟨by omega, by omega, by omega⟩

omit [BitCodec Pt] [Inhabited Pt] in
private theorem dfCkaAux_tot_le (P : SessPrimArgs ℓ Pt) {idOf : Party → IdentityKey} {qR : ℕ}
    {R : CostedReduction _ _ (Fig8DFG Pt ℓ) _ .unit .unit .bool .bool} {qRun b : ℕ}
    (hR : R.totalQueries (fun _ => 1) (fun _ => 0) qRun ≤ b) :
    (compileCkaDFAtomic ℓ Pt P.C P.Dh P.encPt P.encT idOf P.lam qR R).totalQueries
      (fun _ => 1) (fun _ => 0) qRun ≤ b := by
  unfold compileCkaDFAtomic
  exact dfAux_tot_le P (fun s => by cases s <;> simp [ckaPureAuxBundle, ckaSampMacro, Comp.queries])
    (fun g => by cases g <;> simp [Comp.queries]) hR

omit [BitCodec Pt] [Inhabited Pt] in
private theorem dfPrngAux_tot_le (P : SessPrimArgs ℓ Pt) {idOf : Party → IdentityKey} {qR : ℕ}
    {R : CostedReduction _ _ (Fig8DFG Pt ℓ) _ .unit .unit .bool .bool} {qRun b : ℕ}
    (hR : R.totalQueries (fun _ => 1) (fun _ => 0) qRun ≤ b) :
    (compilePrngDFAtomic ℓ Pt P.C P.Dh P.encPt P.encT idOf P.lam qR R).totalQueries
      (fun _ => 1) (fun _ => 0) qRun ≤ b := by
  unfold compilePrngDFAtomic
  exact dfAux_tot_le P (fun s => by cases s <;> simp [prngPureAuxBundle, prngSampMacro, Comp.queries])
    (fun g => by cases g <;> simp [Comp.queries]) hR

omit [BitCodec Pt] [Inhabited Pt] in
private theorem dynBCka_phase_qGame_le (P : SessPrimArgs ℓ Pt) (tL : Option ℕ) (t : ℕ) :
    let R_dyn := dynBCka (Pt := Pt) ℓ P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q tL t
    R_dyn.init.queries (fun _ => 1) (fun _ => 0) ≤ 2 ∧
    R_dyn.handle.queries (fun _ => 1) (fun _ => 0) ≤ 2 ∧
    R_dyn.finish.queries (fun _ => 1) (fun _ => 0) ≤ 2 := by
  have hPaper : ∀ qep0 qRun, (redCKAAuthDFCasePaperAtomicProg P.Dh P.encPt P.C ℓ P.encT
      (idsOf defaultIdKey defaultIdKey) P.lam qep0 q tL t).totalQueries (fun _ => 1) (fun _ => 0)
      qRun ≤ 2 + 2 * qRun := fun qep0 qRun => dfCkaAux_tot_le P (by
    split_ifs
    · dsimp only [CostedReduction.totalQueries, redCKAAuthDFShiftedDir2PaperProg,
        redCKAAuthDFShiftedPaperGenProg, Comp.queries]
      rw [implECDFShiftedPaper_hooksCKAShiftedC_queries]; simp only [initCKAShiftedEStateC, Comp.queries]; omega
    · dsimp only [CostedReduction.totalQueries, redCKAAuthDFShiftedPaperProg,
        redCKAAuthDFShiftedPaperGenProg, Comp.queries]
      rw [implECDFShiftedPaper_hooksCKAShiftedC_queries]; simp only [initCKAShiftedEStateC, Comp.queries]; omega
    · rw [redCKAAuthDFPaperProg_totalQueries]; omega)
  refine phaseQ_of_tot2 fun qRun => ?_
  dsimp only [dynBCka]; rw [dynFig8SingleRed_totalQueries_eq, v1SessionRedsHaltedClamped_eq]
  dsimp only [clampSessionCostedReductionFamily]; split_ifs
  · rw [v1SessionRedsHaltedRaw_eq]; exact hPaper (qep + 1) qRun
  · dsimp only [clampSessionCostedReductions, clampDFRed]; split_ifs
    · rw [v1SessionRedsHaltedRaw_eq]; exact hPaper (q + 4 + 1) qRun
    · rw [dummyDF_totalQueries_zero P]; omega

omit [BitCodec Pt] [Inhabited Pt] in
private theorem dynBPrng_phase_qGame_le (P : SessPrimArgs ℓ Pt) (tL : Option ℕ) (t : ℕ) :
    let R_dyn := dynBPrng (Pt := Pt) ℓ P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q tL t
    R_dyn.init.queries (fun _ => 1) (fun _ => 0) ≤ 2 ∧
    R_dyn.handle.queries (fun _ => 1) (fun _ => 0) ≤ 2 ∧
    R_dyn.finish.queries (fun _ => 1) (fun _ => 0) ≤ 2 := by
  have hPaper : ∀ qep0 qRun, (redPRNGAuthDFCasePaperAtomicProg P.Dh P.encPt P.C ℓ P.encT
      (idsOf defaultIdKey defaultIdKey) P.lam qep0 q tL t).totalQueries (fun _ => 1) (fun _ => 0)
      qRun ≤ 2 + 2 * qRun := fun qep0 qRun => dfPrngAux_tot_le P (by
    split_ifs
    · dsimp only [CostedReduction.totalQueries, redPRNGAuthDFShiftedDir2PaperProg,
        redPRNGAuthDFShiftedPaperGenProg, Comp.queries]
      rw [initPRNGEStateC_queries, implECDFShiftedPaper_hooksPRNGC_queries]; omega
    · dsimp only [CostedReduction.totalQueries, redPRNGAuthDFShiftedPaperProg,
        redPRNGAuthDFShiftedPaperGenProg, Comp.queries]
      rw [initPRNGEStateC_queries, implECDFShiftedPaper_hooksPRNGC_queries]; omega
    · rw [redPRNGAuthDFPaperProg_totalQueries]; omega)
  refine phaseQ_of_tot2 fun qRun => ?_
  dsimp only [dynBPrng]; rw [dynFig8SingleRed_totalQueries_eq, v1SessionRedsHaltedClamped_eq]
  dsimp only [clampSessionCostedReductionFamily]; split_ifs
  · rw [v1SessionRedsHaltedRaw_eq]; exact hPaper (qep + 1) qRun
  · dsimp only [clampSessionCostedReductions, clampDFRed]; split_ifs
    · rw [v1SessionRedsHaltedRaw_eq]; exact hPaper (q + 4 + 1) qRun
    · rw [dummyDF_totalQueries_zero P]; omega

omit [BitCodec Pt] [Inhabited Pt] in
private theorem dynBCkaU_phase_qGame_le (P : SessPrimArgs ℓ Pt) (tL : Option ℕ) (par : Bool) :
    let R_dyn := dynBCkaU (Pt := Pt) ℓ P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q tL par
    R_dyn.init.queries (fun _ => 1) (fun _ => 0) ≤ 2 ∧
    R_dyn.handle.queries (fun _ => 1) (fun _ => 0) ≤ 2 ∧
    R_dyn.finish.queries (fun _ => 1) (fun _ => 0) ≤ 2 := by
  have hPaper : ∀ qep0 qRun, (redCKAAuthDFPaperBucketAtomicProg P.Dh P.encPt P.C ℓ P.encT
      (idsOf defaultIdKey defaultIdKey) P.lam qep0 q tL par).totalQueries (fun _ => 1) (fun _ => 0)
      qRun ≤ 2 + 2 * qRun := fun qep0 qRun =>
    dfCkaAux_tot_le P (by rw [redCKAAuthDFPaperBucketProg_totalQueries]; omega)
  refine phaseQ_of_tot2 fun qRun => ?_
  dsimp only [dynBCkaU]; rw [dynFig8SingleRed_totalQueries_eq, v1SessionRedsHaltedClamped_eq]
  dsimp only [clampSessionCostedReductionFamily]; split_ifs
  · rw [v1SessionRedsHaltedRaw_eq]; exact hPaper (qep + 1) qRun
  · dsimp only [clampSessionCostedReductions]; split_ifs
    · rw [v1SessionRedsHaltedRaw_eq]; exact hPaper (q + 4 + 1) qRun
    · rw [dummyDF_totalQueries_zero P]; omega

omit [BitCodec Pt] [Inhabited Pt] in
private theorem dynBPrngU_phase_qGame_le (P : SessPrimArgs ℓ Pt) (tL : Option ℕ) (par : Bool)
    (t : ℕ) :
    let R_dyn := dynBPrngU (Pt := Pt) ℓ P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q tL par t
    R_dyn.init.queries (fun _ => 1) (fun _ => 0) ≤ 2 ∧
    R_dyn.handle.queries (fun _ => 1) (fun _ => 0) ≤ 2 ∧
    R_dyn.finish.queries (fun _ => 1) (fun _ => 0) ≤ 2 := by
  have hHybrid : ∀ qep0 qRun, (redPRNGAuthDFPaperBucketHybridAtomicProg P.Dh P.encPt P.C ℓ P.encT
      (idsOf defaultIdKey defaultIdKey) P.lam qep0 q tL par t).totalQueries (fun _ => 1)
      (fun _ => 0) qRun ≤ 2 + 2 * qRun := fun qep0 qRun => by
    unfold redPRNGAuthDFPaperBucketHybridAtomicProg; dsimp only; split_ifs <;> first
      | exact dfPrngAux_tot_le P (by dsimp only [redPRNGAuthDFPaperBucketSplitProg]; rw [redPRNGAuthDFPaperBucketSplitProgGen_totalQueries]; omega)
      | exact dfPrngAux_tot_le P (by simp [dummyPrngDFShallowProg, CostedReduction.totalQueries, Comp.queries])
  refine phaseQ_of_tot2 fun qRun => ?_
  dsimp only [dynBPrngU]; rw [dynFig8SingleRed_totalQueries_eq, v1SessionRedsHaltedClamped_eq]
  dsimp only [clampSessionCostedReductionFamily]; split_ifs
  · rw [v1SessionRedsHaltedRaw_eq]; exact hHybrid (qep + 1) qRun
  · dsimp only [clampSessionCostedReductions]; split_ifs
    · rw [v1SessionRedsHaltedRaw_eq]; exact hHybrid (q + 4 + 1) qRun
    · rw [dummyDF_totalQueries_zero P]; omega

omit [BitCodec Pt] [Inhabited Pt] in
private theorem compileFsMultiDFAtomic_tot0 (P : SessPrimArgs ℓ Pt) (idOf : Party → IdentityKey)
    (stage la : Bool) (j qepC qR B0 : ℕ)
    (R_inner : CostedReduction _ _ _ _ .unit .unit .bool .bool)
    (hInner0 : R_inner.totalQueries (fun _ => 1) (fun _ => 0) 0 = 0) :
    (compileFsMultiDFAtomic ℓ Pt P.C P.Dh P.encPt P.encT idOf P.lam stage la j qepC qR B0
      R_inner).totalQueries (fun _ => 1) (fun _ => 0) 0 = 0 := by
  dsimp only [compileFsMultiDFAtomic]; split_ifs
  · let rtrM := routerQueryMacro ℓ Pt P.C P.Dh P.encPt P.encT (idOf := idOf) (lam := P.lam)
      stage la j qR
    let K_rtr : ℕ := (rtrM .tr).queries (fun _ => 1) (fun _ => 0) +
      (rtrM .ch).queries (fun _ => 1) (fun _ => 0) + (rtrM .cs).queries (fun _ => 1) (fun _ => 0) +
      (rtrM .cr).queries (fun _ => 1) (fun _ => 0) + (rtrM .dl).queries (fun _ => 1) (fun _ => 0) +
      (rtrM .ij).queries (fun _ => 1) (fun _ => 0)
    have hRtrLe : ∀ g : FSHdrTag, (rtrM g).queries (fun _ => 1) (fun _ => 0) ≤ K_rtr :=
      fun g => by cases g <;> dsimp only [K_rtr] <;> omega
    let P_aux := compilePureAuxRed (fsMultiPureAuxBundle ℓ Pt P.C P.Dh P.encPt P.encT idOf P.lam
      qepC qR B0 ($ᵗ (BitVec 256))) (ckaDFToFig8Adapters ℓ Pt P.C P.Dh P.encPt P.encT idOf P.lam)
      R_inner
    have hAux0 : P_aux.totalQueries (fun _ => 1) (fun _ => 0) 0 = 0 :=
      Nat.eq_zero_of_le_zero ((compilePureAuxRed_totalQueries_le _ _ _ (fun _ => 1) (fun _ => 0)
        (fun _ => 1) (fun _ => 0)
        (fun s => by cases s <;> dsimp only [fsMultiPureAuxBundle, fsMultiSampMacro] <;> simp [Comp.queries])
        (fun g => by cases g <;> dsimp only [fsMultiPureAuxBundle] <;> simp [Comp.queries]) 0).trans
        hInner0.le)
    have hAuxI0 := comp_queries_zero_scale (fun _ => 1) (fun _ => K_rtr) P_aux.init
      (fun _ h => absurd h Nat.one_ne_zero) (by dsimp only [CostedReduction.totalQueries] at hAux0; omega)
    have hAuxF0 := comp_queries_zero_scale (fun _ => 1) (fun _ => K_rtr) P_aux.finish
      (fun _ h => absurd h Nat.one_ne_zero) (by dsimp only [CostedReduction.totalQueries] at hAux0; omega)
    refine Nat.eq_zero_of_le_zero ((substQueryRed_totalQueries_le
      (I₁ := fsaeadMultiAtomicIface ℓ Pt qepC qR B0) (I₂ := fsaeadHeaderIface ℓ Pt)
      (initRouterStExpr ℓ Pt P.C P.Dh P.encPt P.encT P.lam)
      (fun s {_} e => Comp.sample (O := atomicFig8Ops ℓ Pt P.C P.Dh P.encPt P.encT P.lam)
        (I := fsaeadHeaderIface ℓ Pt) s e)
      rtrM (fun _ => K_rtr) (fun _ => 1) (fun _ {_} _ => rfl) hRtrLe P_aux 0).trans ?_)
    dsimp only [CostedReduction.totalQueries]; rw [hAuxI0, hAuxF0]; omega
  · simp [CostedReduction.totalQueries, Comp.queries]

omit [BitCodec Pt] [Inhabited Pt] in
private theorem dummyFsStage2_tot0 (P : SessPrimArgs ℓ Pt) :
    (dummyFsStage2AtomicProg P.Dh P.encPt P.C ℓ P.encT (idsOf defaultIdKey defaultIdKey)
      P.lam).totalQueries (fun _ => 1) (fun _ => 0) 0 = 0 :=
  Nat.eq_zero_of_le_zero (guardRed_totalQueries_le_of_pos _ _ _ _ _ _ 0 0 fun _ =>
    (compilePureAuxRed_totalQueries_le _ _ _ (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 0)
      (fun s => by cases s <;> simp [fsPureAuxBundle, fsSampMacro, Comp.queries])
      (fun g => by cases g <;> simp [Comp.queries]) 0).trans
      (by simp [dummyFsDFShallowProg, CostedReduction.totalQueries, Comp.queries]))

omit [BitCodec Pt] [Inhabited Pt] in
private theorem dynBFs_phase_qGame_le (P : SessPrimArgs ℓ Pt) (stage la : Bool) (j : ℕ)
    (hj : j < q) (tL : Option ℕ) (t : ℕ) (hidx : DFBankIdx qep tL t) :
    let R_dyn := dynBFs (Pt := Pt) ℓ P.C P.Dh P.encPt P.encT P.lam qep q stage la j tL t
    R_dyn.init.queries (fun _ => 1) (fun _ => 0) ≤ 4 ∧
    R_dyn.handle.queries (fun _ => 1) (fun _ => 0) ≤ 2 ∧
    R_dyn.finish.queries (fun _ => 1) (fun _ => 0) ≤ 4 := by
  intro R_dyn
  have hStep : R_dyn.handle.queries (fun _ => 1) (fun _ => 0) ≤ 2 := by
    rcases hidx with ⟨ht, rfl⟩ | ⟨ht, rfl⟩
    · exact (dynBFs2_totalQueries_le P.C P.Dh P.encPt P.encT P.lam t ht j hj stage la).2
    · exact (dynBFs3_totalQueries_le P.C P.Dh P.encPt P.encT P.lam t ht j hj stage la).2
  have hD0 := dummyFsStage2_tot0 (ℓ := ℓ) P
  have hCase0 : ∀ qep0, (redFSAuthDFCasePaperMultiAtomicProg ℓ Pt P.C P.Dh P.encPt P.encT
      (idsOf defaultIdKey defaultIdKey) P.lam stage la j (min (2 * q) (q + 2)) q qep0 tL
      t).totalQueries (fun _ => 1) (fun _ => 0) 0 = 0 := fun qep0 => by
    unfold redFSAuthDFCasePaperMultiAtomicProg; split_ifs
    · unfold redFSAuthDFShiftedDir2PaperMultiAtomicProg; dsimp only; split_ifs <;> first
        | exact compileFsMultiDFAtomic_tot0 P _ stage la j qep0 _ _ _ (by
            dsimp only [redFSAuthDFShiftedDir2PaperMultiAtomicProg]
            rw [redFSAuthDFShiftedPaperMultiGenProg_totalQueries_eq, Nat.zero_mul])
        | exact hD0
    · unfold redFSAuthDFShiftedPaperMultiAtomicProg; dsimp only; split_ifs <;> first
        | exact compileFsMultiDFAtomic_tot0 P _ stage la j qep0 _ _ _ (by
            dsimp only [redFSAuthDFShiftedPaperMultiAtomicProg]
            rw [redFSAuthDFShiftedPaperMultiGenProg_totalQueries_eq, Nat.zero_mul])
        | exact hD0
    · unfold redFSAuthDFPaperMultiAtomicProg; dsimp only; split_ifs <;> first
        | exact compileFsMultiDFAtomic_tot0 P _ stage la j qep0 _ _ _ (by
            rw [redFSAuthDFPaperMultiProg_totalQueries_eq, Nat.zero_mul])
        | exact hD0
  have hZero : R_dyn.totalQueries (fun _ => 1) (fun _ => 0) 0 = 0 := by
    dsimp only [R_dyn]
    rw [dynBFs_totalQueries_eq P.C P.K defaultIdKey defaultIdKey P.Dh P.encPt P.encT
      (fun _ => none) P.lam stage la j tL t (fun _ => 1) (fun _ => 0) 0, v1SessionRedsHaltedClamped_eq]
    dsimp only [clampSessionCostedReductionFamily]; split_ifs
    · rw [v1SessionRedsHaltedRaw_eq]; exact hCase0 (qep + 1)
    · dsimp only [clampSessionCostedReductions, clampDFFsRed]; split_ifs
      · rw [v1SessionRedsHaltedRaw_eq]; exact hCase0 (q + 4 + 1)
      · exact dummyDF_totalQueries_zero P _ _ _ 0
  dsimp only [R_dyn, CostedReduction.totalQueries] at hZero ⊢; exact ⟨by omega, hStep, by omega⟩

omit [BitCodec Pt] [Inhabited Pt] in
private theorem dynBFsU_phase_qGame_le (P : SessPrimArgs ℓ Pt) (tL : Option ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 1 + 1)) (par : Bool) (t : ℕ)
    (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 1 + 2)) (j : ℕ) (hj : j < q) (stage la : Bool) :
    let R_dyn := dynBFsU (Pt := Pt) ℓ P.C P.Dh P.encPt P.encT P.lam qep q stage la j tL par t
    R_dyn.init.queries (fun _ => 1) (fun _ => 0) ≤ 4 ∧
    R_dyn.handle.queries (fun _ => 1) (fun _ => 0) ≤ 2 ∧
    R_dyn.finish.queries (fun _ => 1) (fun _ => 0) ≤ 4 := by
  intro R_dyn
  have hStep := (dynBFsU_totalQueries_le (ℓ := ℓ) P.C P.Dh P.encPt P.encT P.lam tL htL par t ht j
    hj stage la).2
  have hD0 := dummyFsStage2_tot0 (ℓ := ℓ) P
  have hMulti0 : ∀ kIdx qep0, (redFSAuthDFPaperMultiBucketAtomicProg ℓ Pt P.C P.Dh P.encPt P.encT
      (idsOf defaultIdKey defaultIdKey) P.lam stage la kIdx (min (2 * q) (q + 2)) q qep0 tL
      par).totalQueries (fun _ => 1) (fun _ => 0) 0 = 0 := fun kIdx qep0 => by
    unfold redFSAuthDFPaperMultiBucketAtomicProg; dsimp only; split_ifs
    · refine compileFsMultiDFAtomic_tot0 P _ stage la kIdx _ _ _ _ (Nat.eq_zero_of_le_zero
        (coinBranchRed_totalQueries_le (fun _ => 1) (fun _ => 0) _ _ _ 0 0 rfl ?_ ?_ ?_ ?_ ?_ ?_))
      all_goals dsimp only [CostedReduction.totalQueries, redFSAuthDFPaperMultiBucketModeProg,
        redFSAuthDFPaperMultiBucketModeProgGen]
      all_goals simp [initFSMultiDFBucketPaperEStateC, rootFSMultiDFBucketPaperC,
        lookupMultiDFBucketFC, Comp.queries]
    · exact hD0
  have hZero : R_dyn.totalQueries (fun _ => 1) (fun _ => 0) 0 = 0 := by
    dsimp only [R_dyn]
    rw [dynBFsU_totalQueries_eq P.C P.K defaultIdKey defaultIdKey P.Dh P.encPt P.encT P.decT P.lam
      stage la j tL par t (fun _ => 1) (fun _ => 0) 0, v1SessionRedsHaltedClamped_eq]
    dsimp only [clampSessionCostedReductionFamily]; split_ifs
    · rw [v1SessionRedsHaltedRaw_eq]; dsimp only [v1SessionRedsPaper]; split_ifs <;> first | exact hMulti0 _ _ | exact hD0
    · dsimp only [clampSessionCostedReductions]; split_ifs
      · rw [v1SessionRedsHaltedRaw_eq]; dsimp only [v1SessionRedsPaper]; split_ifs <;> first | exact hMulti0 _ _ | exact hD0
      · exact dummyDF_totalQueries_zero P _ _ _ 0
  dsimp only [R_dyn, CostedReduction.totalQueries] at hZero ⊢; exact ⟨by omega, hStep, by omega⟩

private theorem quad_totalCost_arith {a b : ℕ} (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hReLe : a ≤ 40 * b + 4000 * (q + 2)) (hClLe : b ≤ ratchetCostBudgetN q (q + 5)) :
    35 * a ≤ 8 * 2 ^ 40 * (q + 3) ^ 2 := by
  have hLog32 : Nat.log 2 (q + 5) ≤ 32 :=
    Nat.le_of_lt (Nat.log_lt_of_lt_pow (by positivity) (by omega))
  have hBudLe : ratchetCostBudgetN q (q + 5) ≤ 4096 * 25033 * (q + 1) ^ 2 := by
    unfold ratchetCostBudgetN; rw [show maxForwardJumps = 25000 from rfl]
    nlinarith [Nat.mul_le_mul_left (4096 * (q + 1) ^ 2)
      (by omega : 25000 + (Nat.log 2 (q + 5) + 1) ≤ 25033)]
  nlinarith [show (q + 1) ^ 2 ≤ (q + 3) ^ 2 by nlinarith, show q + 2 ≤ (q + 3) ^ 2 by nlinarith]

omit [BitCodec Pt] [Inhabited Pt] [SampleableType Pt] in
private theorem dummy_totalCost_le_ratchet (P : SessPrimArgs ℓ Pt) {ιW : Type} {W : OracleSpec ιW}
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hu : I.uCost = 1) :
    (dummyFig8SmDFRed ℓ P.C P.Dh P.encPt P.encT P.lam I).totalCost q ≤ ratchetCostBudgetN q (q + 5) := by
  dsimp only [dummyFig8SmDFRed, CostedReduction.totalCost, Comp.cost, Expr.cost, ratchetCostBudgetN]
  rw [hu, show (2 : ℕ) ^ 12 = 4096 from rfl, show max 1 (1 + 1 + 1 + 1 + 1 + 32) = 37 from rfl]
  nlinarith [Nat.mul_le_mul_left (4096 * (q + 1) ^ 2)
    (by omega : 1 ≤ maxForwardJumps + (Nat.log 2 (q + 5) + 1))]

private theorem ratchetCostBudgetN_mono_qep (hqep : qep ≤ q + 4) :
    ratchetCostBudgetN q (qep + 1) ≤ ratchetCostBudgetN q (q + 5) := by
  have := Nat.log_mono_right (b := 2) (show qep + 1 ≤ q + 5 by omega)
  unfold ratchetCostBudgetN; exact Nat.mul_le_mul_left _ (by omega)

omit [BitCodec Pt] [Inhabited Pt] in
private theorem raw_eq_clamped_at_q4 (P : SessPrimArgs ℓ Pt) :
    v1SessionRedsHaltedRaw (Pt := Pt) ℓ P.C P.K defaultIdKey defaultIdKey P.Dh P.encPt P.encT
      P.decT P.lam (q + 4) q =
    v1SessionRedsHaltedClamped (Pt := Pt) ℓ P.C P.K defaultIdKey defaultIdKey P.Dh P.encPt P.encT
      P.decT P.lam (q + 4) q := by
  rw [v1SessionRedsHaltedClamped_eq]; dsimp only [clampSessionCostedReductionFamily]
  simp only [le_rfl, ↓reduceIte]

omit [Inhabited Pt] in
private theorem quad_of_clamped_fs_cost (hw0 : 0 < w) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (P : SessPrimArgs ℓ Pt)
    (R_ext : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt P.C P.Dh P.encPt P.encT P.lam))
      (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool)
    (R_stat : CostedReduction (atomicFig8Ops ℓ Pt P.C P.Dh P.encPt P.encT P.lam)
      (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool)
    (hInst : instDynRed (pureOpLiftFig8 ℓ Pt P.C P.Dh P.encPt P.encT P.lam) defaultIdKey defaultIdKey R_ext = R_stat)
    (hClLe : R_stat.totalCost q ≤ ratchetCostBudgetN q (q + 5)) :
    35 * (f8RRe (I := fsaeadHeaderIface ℓ Pt) P hw0 (elimDynRed (pureOpLiftFig8 ℓ Pt P.C P.Dh P.encPt P.encT P.lam) R_ext)).totalCost q ≤
      8 * 2 ^ 40 * (q + 3) ^ 2 :=
  quad_totalCost_arith hq32 (elimDynRed_re_totalCost_le (W := FsG Pt ℓ)
    (I := fsaeadHeaderIface ℓ Pt) (q := q) hw0 P defaultIdKey defaultIdKey R_ext R_stat hInst) hClLe

omit [Inhabited Pt] in
private theorem dynBFs_re_totalCost_quad_le (hw0 : 0 < w) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (P : SessPrimArgs ℓ Pt) (stage la : Bool) (j : ℕ) (hj : j < q) (tL : Option ℕ) (t : ℕ)
    (hidx : DFBankIdx qep tL t) :
    35 * (f8RRe (I := fsaeadHeaderIface ℓ Pt) P hw0 (dynBFs (Pt := Pt) ℓ P.C P.Dh P.encPt P.encT
      P.lam qep q stage la j tL t)).totalCost q ≤ 8 * 2 ^ 40 * (q + 3) ^ 2 := by
  have hBnd : ∀ qep0, (t ∈ Finset.Ico 2 (qep0 + 3) ∧ tL = some (t - 2)) ∨
      (t ∈ Finset.Ico 3 (qep0 + 3) ∧ tL = some (t - 3)) →
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ P.C P.K defaultIdKey defaultIdKey P.Dh P.encPt
        P.encT P.decT P.lam qep0 q).B_fs stage la j tL t).totalCost q ≤
        ratchetCostBudgetN q (qep0 + 1) := fun qep0 h => by
    have hB := v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ P.C P.K defaultIdKey defaultIdKey
      P.Dh P.encPt P.encT P.decT P.lam qep0 q
    rw [← ratchetCostBudget_eq_native]; rcases h with ⟨ht, rfl⟩ | ⟨ht, rfl⟩
    · exact ((hB.2.2.2.2.2.2.2.2.1 t ht).2.2 j hj stage la).1
    · exact ((hB.2.2.2.2.2.2.2.2.2.1 t ht).2.2 j hj stage la).1
  refine quad_of_clamped_fs_cost hw0 hq32 P _ _ (dynBFsExt_inst (Pt := Pt) ℓ P.C P.Dh P.encPt P.encT
    P.lam P.K defaultIdKey defaultIdKey P.decT qep q stage la j tL t) ?_
  by_cases hqep : qep ≤ q + 4
  · exact (hBnd qep hidx).trans (ratchetCostBudgetN_mono_qep hqep)
  · rw [v1SessionRedsHaltedClamped_eq]; dsimp only [clampSessionCostedReductionFamily]
    simp only [hqep, ↓reduceIte]; dsimp only [clampSessionCostedReductions, clampDFFsRed]
    split_ifs with hcl
    · rw [raw_eq_clamped_at_q4 P]; exact hBnd (q + 4) (by
        rcases hidx with ⟨ht, rfl⟩ | ⟨ht, rfl⟩
        · exact Or.inl ⟨Finset.mem_Ico.2 ⟨(Finset.mem_Ico.1 ht).1, hcl⟩, rfl⟩
        · exact Or.inr ⟨Finset.mem_Ico.2 ⟨(Finset.mem_Ico.1 ht).1, hcl⟩, rfl⟩)
    · exact dummy_totalCost_le_ratchet P _ rfl

omit [Inhabited Pt] in
private theorem dynBFsU_re_totalCost_quad_le (hw0 : 0 < w) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (P : SessPrimArgs ℓ Pt) (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 1 + 1))
    (par : Bool) (t : ℕ) (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 1 + 2)) (j : ℕ) (hj : j < q)
    (stage la : Bool) :
    35 * (f8RRe (I := fsaeadHeaderIface ℓ Pt) P hw0 (dynBFsU (Pt := Pt) ℓ P.C P.Dh P.encPt P.encT
      P.lam qep q stage la j tL par t)).totalCost q ≤ 8 * 2 ^ 40 * (q + 3) ^ 2 := by
  have hBnd : ∀ qep0, tL ∈ admissibleLastLeakGuesses 4 (qep0 + 1 + 1) →
      t ∈ Finset.Ico (healEpoch tL) (qep0 + 1 + 2) →
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ P.C P.K defaultIdKey defaultIdKey P.Dh P.encPt
        P.encT P.decT P.lam qep0 q).B_fs_u stage la j tL par t).totalCost q ≤
        ratchetCostBudgetN q (qep0 + 1) := fun qep0 h1 h2 => by
    rw [← ratchetCostBudget_eq_native]
    exact ((((v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ P.C P.K defaultIdKey defaultIdKey
      P.Dh P.encPt P.encT P.decT P.lam qep0 q).2.2.2.2.2.2.2.2.2.2.1 tL h1 par).2 t h2).2 j hj stage la).1
  refine quad_of_clamped_fs_cost hw0 hq32 P _ _ (dynBFsUExt_inst (Pt := Pt) ℓ P.C P.Dh P.encPt P.encT
    P.lam P.K defaultIdKey defaultIdKey P.decT qep q stage la j tL par t) ?_
  by_cases hqep : qep ≤ q + 4
  · exact (hBnd qep htL ht).trans (ratchetCostBudgetN_mono_qep hqep)
  · rw [v1SessionRedsHaltedClamped_eq]; dsimp only [clampSessionCostedReductionFamily]
    simp only [hqep, ↓reduceIte]; dsimp only [clampSessionCostedReductions]; split_ifs with hcl
    · rw [raw_eq_clamped_at_q4 P]; exact hBnd (q + 4) hcl.1 hcl.2
    · exact dummy_totalCost_le_ratchet P _ rfl

omit [Inhabited Pt] in
private theorem singleRed_re_totalCost_le_20 (hw0 : 0 < w) (P : SessPrimArgs ℓ Pt)
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (R_def : CostedReduction (atomicFig8Ops ℓ Pt P.C P.Dh P.encPt P.encT P.lam) (withAtomicSmp I)
      (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool)
    (hB : R_def.totalCost q ≤ CryptoVerification.LibsignalSession.ratchetCostBudget q (qep + 1)) :
    (f8RRe P hw0 (dynFig8SingleRed R_def)).totalCost q ≤
      20 * ratchetCostBudgetN q (qep + 1) + 4000 * (q + 2) := by
  have hRe20 := dynFig8SingleRed_re_totalCost_le (q := q) hw0 P R_def
  have hCl : R_def.totalCost q ≤ ratchetCostBudgetN q (qep + 1) := hB; nlinarith

private theorem dynChallSimDF_natCodecHolesRB_tight (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (P : SessPrimArgs ℓ Pt) :
    Fig8Nat6Prop (q := q) (fig8SmCodecDF ℓ Pt) Fig8DFRMatch
      (Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n_red q) (outerDFQinOf Pt ℓ w n_red)
      hWin P (fig8SmDFWireBij ℓ Pt) (qcDF P (pos_of_ramWordWindow hWin) n_red q)
      (ansDF P w n_red q)
      (dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w (pos_of_ramWordWindow hWin)
        (outerDFTD ℓ n_red) (outerDFTS ℓ n_red q))
      (outerFB ℓ n_red) (outerHB ℓ n_red) outerDst (outerDFXI ℓ q) (outerDFXSTight ℓ n_red q)
      outerDFXF (outerDFDelta ℓ n_red q)
      (dynChallSimDF (Pt := Pt) ℓ P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q) := by
  intro idA idB; obtain ⟨_, hPt⟩ := ptBitsOf_spec hPtF
  obtain ⟨htD, htS_min, htS, hWidth, _, _, _⟩ := outerDFBudgetOK_ruled hWin hℓ hW (q := q)
  have hPkg := challSimDF_pkg (xDF := outerDFXF) hWin hℓ hq32 hW hLaw hPtF P.C P.K idA idB P.Dh
    P.encPt P.encT P.decT P.lam (challSimDF_hxDI_outerDFXI ℓ q) le_rfl
  obtain ⟨hΔI, hΔS0, hΔF⟩ := dynChallSimDF_hDelta (n := n_red) hWin hℓ hW P.C P.K P.Dh P.encPt
    P.encT P.decT P.lam
  exact dynDFSimPkg_to_natCodecHolesRB_with_outMatch (Δ := outerDFDelta ℓ n_red q) hWin.1 hWin.2
    hLaw hPt (fig8SmDFWireBij ℓ Pt) idA idB _ _
    (dynSinglePair_challSimDF (Pt := Pt) (ℓ := ℓ) P.C P.K idA idB P.Dh P.encPt P.encT P.decT P.lam
      qep q) hPkg (by unfold outerDFXI; omega)
    (dynChallSimDF_gen_session hWin hLaw hPtF hℓ hq32 hW P.C P.K P.Dh P.encPt P.encT P.decT P.lam)
    outerDFQinOf_hQin (fig8_hQMaxFit hWin hℓ hW) htD htS_min htS
    (dynChallSimDF_hLay hWin hW P.C P.K P.Dh P.encPt P.encT P.decT P.lam) hWidth
    ⟨hΔI, (Nat.add_le_add_left (Nat.add_le_add_left (outerDFXSTight_le_outerDFXS ℓ n_red q) _)
      _).trans hΔS0, hΔF⟩

private theorem dynOuterDF_fields_eq (P : SessPrimArgs ℓ Pt) (hw0 : 0 < w) (n qep q : ℕ)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt P.C P.K P.Dh P.encPt P.encT P.decT P.lam)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) P.C P.K P.Dh P.encPt P.encT P.decT P.lam
      (extractPtPrfBaseIface ℓ Pt)) (xSFig8 : ℕ) :
    let D := dynSessionRAMRedsTight ℓ Pt P.C P.K P.Dh P.encPt P.encT P.decT P.lam w hw0 n qep q
      hop2PrgParams hop2PrfParams xSFig8
    let c := fun {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
        [BitCodec (Σ t : W.Domain, W.Range t)] (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) qc R =>
      compileDynOuterDFRed P.C P.K P.Dh P.encPt P.encT P.decT P.lam I w hw0 n q qc R
    D.challSimDF = c (fig8SmIfaceDF ℓ Pt) (qcDF P hw0 n q) (dynChallSimDF (Pt := Pt) ℓ P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q) ∧
    (∀ tL t, D.B_cka tL t = c (ckaTargetIface ℓ Pt) (qcCka P hw0) (dynBCka (Pt := Pt) ℓ P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q tL t)) ∧
    (∀ tL t, D.B_prng tL t = c (prngTargetIface ℓ Pt) (qcPrng P hw0) (dynBPrng (Pt := Pt) ℓ P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q tL t)) ∧
    (∀ stage la j tL t, D.B_fs stage la j tL t = c (fsaeadHeaderIface ℓ Pt) (qcFs P hw0 n q) (dynBFs (Pt := Pt) ℓ P.C P.Dh P.encPt P.encT P.lam qep q stage la j tL t)) ∧
    (∀ tL par, D.B_cka_u tL par = c (ckaTargetIface ℓ Pt) (qcCka P hw0) (dynBCkaU (Pt := Pt) ℓ P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q tL par)) ∧
    (∀ tL par t, D.B_prng_u tL par t = c (prngTargetIface ℓ Pt) (qcPrng P hw0) (dynBPrngU (Pt := Pt) ℓ P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q tL par t)) ∧
    (∀ stage la j tL par t, D.B_fs_u stage la j tL par t = c (fsaeadHeaderIface ℓ Pt) (qcFs P hw0 n q) (dynBFsU (Pt := Pt) ℓ P.C P.Dh P.encPt P.encT P.lam qep q stage la j tL par t)) :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ _ _ _ => rfl⟩

end CoreAssembler

/-! ## §4. Exported `SessionFig8PhaseSpecs` (`10 / 10`) & `DynOuterDFPhaseSpecs` (`7 / 7`) -/

public section

/-- Compact shared abbreviation for `Fig8G` (`s3`) hop `SessAdv1Spec` obligations. -/
abbrev F8S3Spec (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt] {ιW : Type} (W : OracleSpec ιW)
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
    (ansOut : W.Domain → ℕ) (nOut w n_red qep q qOut tBound : ℕ)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp) (T : OracleRAMTransducer)
    (qPredOut : W.Domain → Prop) (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ) : Prop :=
  SessAdv1Spec ℓ Pt (Fig8G Pt ℓ) W (sessFig8AnsCap ℓ q n_red) (BankedSessionSpecs.sessQueryMaxF8 ℓ n_red) ansOut nOut
    ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn w n_red q qOut
    (ratchetCostBudgetN q (qep + 1)) tBound primImpl T (sessFig8QPred ℓ n_red) qPredOut
    (fun _ _ => True) bPrim

/-- Compact shared abbreviation for `Fig8DFG` (`s4`) hop `SessAdv1Spec` obligations. -/
abbrev F8S4Spec (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt] {ιW : Type} (W : OracleSpec ιW)
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
    (ansOut : W.Domain → ℕ) (nOut w n_red qep q qOut tBound : ℕ)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp) (T : OracleRAMTransducer)
    (qPredOut : W.Domain → Prop) : Prop :=
  SessAdv1Spec ℓ Pt (Fig8DFG Pt ℓ) W (sessFig8DFAnsCap ℓ q n_red)
    (BankedSessionSpecs.sessQueryMaxF8 ℓ n_red) ansOut
    nOut ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn w n_red q qOut
    (ratchetCostBudgetN q (qep + 1)) tBound primImpl T (sessFig8DFQPred ℓ n_red) qPredOut
    (fun _ _ => True) (fun pq => SessionAllPrimCap.sessAllPrimCap ℓ pq.1)

/-- Complete `10 / 10` Slice `s3` (`Fig8RAMReds`, `#40–#49`) phase-specification record matching
`BankedSessionSpecs.SessionRedsPhaseSpecs` verbatim. -/
structure SessionFig8PhaseSpecs (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (w n_red qep q : ℕ) (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp) (F : Fig8RAMReds)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ := fun pq => BankedSessionSpecs.sessAllPrimCap ℓ pq.1) :
    Prop where
  challSim : F8S3Spec ℓ Pt (Fig8G Pt ℓ) (sessFig8AnsCap ℓ q n_red)
    (BankedSessionSpecs.sessQueryMaxF8 ℓ n_red) w n_red
    qep q q (sessPhaseTimeK 700 ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red) primImpl F.challSim
    (sessFig8QPred ℓ n_red) bPrim
  privRedB : ∀ i < qep + 2, F8S3Spec ℓ Pt (Fig8G Pt ℓ) (sessFig8AnsCap ℓ q n_red)
    (BankedSessionSpecs.sessQueryMaxF8 ℓ n_red) w n_red qep q q
    (sessPhaseTimeK 700 ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red) primImpl (F.privRedB i)
    (sessFig8QPred ℓ n_red) bPrim
  redCKAAuth : ∀ tL ∈ admissibleLastLeakGuesses 3 (qep + 2),
    F8S3Spec ℓ Pt (CkaG Pt) ckaAnsBudget sessQueryMaxCka w n_red qep q (min (2 * q) (q + 2))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red) primImpl (F.redCKAAuth tL)
      (fun _ => True) bPrim
  redPRNGAuth : ∀ (tL : Option ℕ) (t : ℕ),
      tL ∈ admissibleLastLeakGuesses 3 (qep + 2) → t ∈ Finset.Ico (healEpoch tL) (qep + 3) →
    F8S3Spec ℓ Pt (PrngG Pt) prngAnsBudget sessQueryMaxPrng w n_red qep q (min (2 + 2 * q) (q + 3))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red) primImpl (F.redPRNGAuth tL t)
      (fun _ => True) bPrim
  redFSAuth : ∀ (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ),
      tL ∈ admissibleLastLeakGuesses 3 (qep + 2) → t ∈ Finset.Ico (healEpoch tL) (qep + 3) → j ≤ q →
    F8S3Spec ℓ Pt (FsG Pt ℓ) (sessFsAnsCap ℓ q n_red) (sessQueryMaxFs ℓ n_red) w n_red qep q (fsQ q)
      (sessPhaseTimeK 930 ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red) primImpl
      (F.redFSAuth stage la j tL t) (sessFsQPred ℓ n_red) bPrim
  redCKAPriv : ∀ (tL : Option ℕ) (i : ℕ), i < qep + 2 → tL ∈ admissibleLastLeakGuesses 3 i →
    F8S3Spec ℓ Pt (CkaG Pt) ckaAnsBudget sessQueryMaxCka w n_red qep q (min (2 * q) (q + 2))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red) primImpl (F.redCKAPriv tL i)
      (fun _ => True) bPrim
  redCKAPrivU : ∀ (tL : Option ℕ) (i : ℕ), i < qep + 2 → tL ∈ admissibleLastLeakGuesses 3 i →
    F8S3Spec ℓ Pt (CkaG Pt) ckaAnsBudget sessQueryMaxCka w n_red qep q (min (2 * q) (q + 2))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red) primImpl (F.redCKAPrivU tL i)
      (fun _ => True) bPrim
  redPRNGPriv : ∀ (tL : Option ℕ) (i : ℕ), i < qep + 2 → tL ∈ admissibleLastLeakGuesses 3 i →
    F8S3Spec ℓ Pt (PrngG Pt) prngAnsBudget sessQueryMaxPrng w n_red qep q
      (min (2 + 2 * q) (min (q + 3) (2 * (qep + 1) + 2)))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red) primImpl (F.redPRNGPriv tL i)
      (fun _ => True) bPrim
  redFSPriv : ∀ i < qep + 2, F8S3Spec ℓ Pt (FsG Pt ℓ) (sessFsAnsCap ℓ q n_red)
    (sessQueryMaxFs ℓ n_red) w n_red qep q (fsQ q)
    (sessPhaseTimeK 930 ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red) primImpl (F.redFSPriv i)
    (sessFsQPred ℓ n_red) bPrim
  redFSPrivCoin : ∀ i < qep + 2, F8S3Spec ℓ Pt (FsG Pt ℓ) (sessFsAnsCap ℓ q n_red)
    (sessQueryMaxFs ℓ n_red) w n_red qep q (fsQ q)
    (sessPhaseTimeK 930 ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red) primImpl (F.redFSPrivCoin i)
    (sessFsQPred ℓ n_red) bPrim

/-- Exact 7-field bundle of `SessAdv1Spec` obligations for the outer-`DeliverForge` hops `#53–#59`
(`challSimDF`, `B_cka`, `B_prng`, `B_fs`, `B_cka_u`, `B_prng_u`, `B_fs_u`) of
`dynSessionRAMRedsTight`. -/
structure DynOuterDFPhaseSpecs (ℓ w n_red qep q : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam :=
      dynHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n_red qep q)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) :=
      dynHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n_red qep q)
    (xSFig8 : ℕ := dynFig8XS ℓ n_red q) : Prop where
  challSimDF :
    let D := dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
      n_red qep q hop2PrgParams hop2PrfParams xSFig8
    F8S4Spec ℓ Pt (Fig8DFG Pt ℓ) (sessFig8DFAnsCap ℓ q n_red)
      (BankedSessionSpecs.sessQueryMaxF8 ℓ n_red) w n_red qep
      q q (sessPhaseTimeK 700 ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red) primImpl D.challSimDF
      (sessFig8DFQPred ℓ n_red)
  B_cka : ∀ (tL : Option ℕ) (t : ℕ),
      t < qep + 3 → ((2 ≤ t ∧ tL = some (t - 2)) ∨ (3 ≤ t ∧ tL = some (t - 3))) →
    let D := dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
      n_red qep q hop2PrgParams hop2PrfParams xSFig8
    F8S4Spec ℓ Pt (CkaG Pt) ckaAnsBudget sessQueryMaxCka w n_red qep q (2 + 2 * q)
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red) primImpl (D.B_cka tL t)
      (fun _ => True)
  B_prng : ∀ (tL : Option ℕ) (t : ℕ),
      t < qep + 3 → ((2 ≤ t ∧ tL = some (t - 2)) ∨ (3 ≤ t ∧ tL = some (t - 3))) →
    let D := dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
      n_red qep q hop2PrgParams hop2PrfParams xSFig8
    F8S4Spec ℓ Pt (PrngG Pt) prngAnsBudget sessQueryMaxPrng w n_red qep q (min (2 + 2 * q) (q + 3))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red) primImpl (D.B_prng tL t)
      (fun _ => True)
  B_fs : ∀ (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ),
      j < q → t < qep + 3 → ((2 ≤ t ∧ tL = some (t - 2)) ∨ (3 ≤ t ∧ tL = some (t - 3))) →
    let D := dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
      n_red qep q hop2PrgParams hop2PrfParams xSFig8
    F8S4Spec ℓ Pt (FsG Pt ℓ) (sessFsAnsCap ℓ q n_red) (sessQueryMaxFs ℓ n_red) w n_red qep q (fsQ q)
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red) primImpl
      (D.B_fs stage la j tL t) (sessFsQPred ℓ n_red)
  B_cka_u : ∀ (tL : Option ℕ) (par : Bool), tL ∈ admissibleLastLeakGuesses 4 (qep + 2) →
    let D := dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
      n_red qep q hop2PrgParams hop2PrfParams xSFig8
    F8S4Spec ℓ Pt (CkaG Pt) ckaAnsBudget sessQueryMaxCka w n_red qep q (2 + 2 * q)
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red) primImpl (D.B_cka_u tL par)
      (fun _ => True)
  B_prng_u : ∀ (tL : Option ℕ) (par : Bool) (t : ℕ),
      tL ∈ admissibleLastLeakGuesses 4 (qep + 2) → t ∈ Finset.Ico (healEpoch tL) (qep + 3) →
    let D := dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
      n_red qep q hop2PrgParams hop2PrfParams xSFig8
    F8S4Spec ℓ Pt (PrngG Pt) prngAnsBudget sessQueryMaxPrng w n_red qep q (min (2 + 2 * q) (q + 3))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red) primImpl (D.B_prng_u tL par t)
      (fun _ => True)
  B_fs_u : ∀ (stage la : Bool) (j : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ),
      tL ∈ admissibleLastLeakGuesses 4 (qep + 2) → t ∈ Finset.Ico (healEpoch tL) (qep + 3) →
      j < q →
    let D := dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
      n_red qep q hop2PrgParams hop2PrfParams xSFig8
    F8S4Spec ℓ Pt (FsG Pt ℓ) (sessFsAnsCap ℓ q n_red) (sessQueryMaxFs ℓ n_red) w n_red qep q (fsQ q)
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red) primImpl
      (D.B_fs_u stage la j tL par t) (sessFsQPred ℓ n_red)

end

private theorem dynFig8SmCodecCode_tD {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (tD tS : ℕ) :
    (dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS).tD = tD := rfl

private theorem dynFig8SmDFCodecCode_tD {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (tD tS : ℕ) :
    (dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS).tD = tD := rfl

attribute [local irreducible]
  dynSessionRAMRedsTight dynFig8CompiledReds
  Computational.Proofs.WordRAM.Session.DynIdsTransducers.dynOuterDFCompiled
  dynHop2CoinParamsTight dynHop2PtPrfParamsTight compileDynFig8Red compileDynOuterDFRed
  compileDynOuterDFRedAtXS dynFig8ChallSim dynFig8PrivRedB dynFig8RedCKAAuth dynFig8RedCKAPriv
  dynFig8RedCKAPrivU dynFig8RedPRNGAuth dynFig8RedPRNGPriv dynFig8RedFSAuthExt
  Computational.Proofs.WordRAM.Session.DynIdsFsSim.dynBFsExt
  Computational.Proofs.WordRAM.Session.DynIdsFsSim.dynBFsUExt
  Computational.Proofs.WordRAM.Session.DynIdBase.elimDynComp
  wireEval gsupp compFitsW
  sessPureExtCode dynFig8SmCodecCode dynFig8SmDFCodecCode
  dynFig8RedFSPriv dynFig8RedFSPrivCoin
  dynChallSimDF dynBCka dynBPrng dynBCkaU dynBPrngU
  dfSessQueryCode_opCap ckaSessQueryCode_opCap prngSessQueryCode_opCap fsSessQueryCode_opCap
  Computational.Proofs.WordRAM.Session.SessOpAnsCap.f8SessQueryCode_opCap

private theorem fig8_of_dynTightExtra {ℓ w n_red qep q qOut xS_run tBound : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    [OracleRangeCodec W] (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (P : SessPrimArgs ℓ Pt) {I_chal : Iface (atomicSig ℓ Pt) (unifSpec + W)} (wb : WireBij W I_chal)
    (qc : QueryCode (f8BaseI P I_chal))
    (Ans : AnsPred (f8JRe P I_chal (pos_of_ramWordWindow hWin)))
    (ansG_out : W.Domain → ℕ) (n_out : ℕ) (qPredOut qPredOutD : W.Domain → Prop)
    (hPredImp : ∀ wq, qPredOutD wq → qPredOut wq) (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (hxS_hi : xS_run ≤ dynFig8XS ℓ n_red q) (R_dyn : f8Red P (fig8SmCodec ℓ Pt) I_chal)
    (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R_dyn)
    (hansG_lo : ∀ gq, 1 ≤ ansG_out gq)
    (pkg : Fig8TargetPkg (fig8SmCodec ℓ Pt) hWin P wb qc Ans R_dyn
      (fun pq => BankedSessionSpecs.sessAllPrimCap ℓ pq.1) ansG_out)
    (hCaps : Fig8TransducerCodeCaps (compileDynFig8Red P.C P.K P.Dh P.encPt P.encT P.decT P.lam
      I_chal w (pos_of_ramWordWindow hWin) n_red q qc R_dyn (dynFig8XS ℓ n_red q)))
    (hTimeSum :
      let T_run := compileDynFig8Red P.C P.K P.Dh P.encPt P.encT P.decT P.lam I_chal w
        (pos_of_ramWordWindow hWin) n_red q qc R_dyn xS_run
      T_run.tInit + q * T_run.tStep + T_run.tFin ≤ tBound)
    (hQPkg : Fig8SyntacticQueryPkg (pos_of_ramWordWindow hWin) W P.C P.K P.Dh P.encPt P.encT P.decT
      P.lam I_chal qep q R_dyn)
    (hNat6 : Fig8Nat6Prop (q := q) (fig8SmCodec ℓ Pt) Fig8RMatch
      (Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n_red q) (fig8QinOf Pt ℓ w n_red) hWin P wb qc Ans
      (dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w (pos_of_ramWordWindow hWin)
        (fig8StepTD ℓ w n_red) (fig8StepTS ℓ w n_red q))
      (dynFig8FB ℓ n_red) (dynFig8HB ℓ n_red) dynFig8Dst (dynFig8XI ℓ q) xS_run dynFig8XF
      (fig8Delta ℓ w n_red q) R_dyn)
    (hTight : ∀ idA idB : IdentityKey,
      DynFig8TightExtra (ℓ := ℓ) (w := w) (n := n_red) (q := q) hWin P.C P.K idA idB P.Dh P.encPt
        P.encT P.decT P.lam wb Ans (Fig8DynTightOutAndQDomDefs.sessFig8QPred ℓ n_red) n_out
        qPredOutD R_dyn)
    (hQOut :
      let hw0 := pos_of_ramWordWindow hWin; let R_re := f8RRe P hw0 R_dyn
      let T_run := compileDynFig8Red P.C P.K P.Dh P.encPt P.encT P.decT P.lam I_chal w hw0 n_red q
        qc R_dyn xS_run
      let T := compileDynFig8Red P.C P.K P.Dh P.encPt P.encT P.decT P.lam I_chal w hw0 n_red q
        qc R_dyn (dynFig8XS ℓ n_red q)
      Fig8QOutProp (ℓ := ℓ) (w := w) (q := q) (n_red := n_red) (qOut := qOut) (Fig8G Pt ℓ) W
        primImpl (fun pq => BankedSessionSpecs.sessAllPrimCap ℓ pq.1) (sessFig8AnsCap ℓ q n_red)
        ansG_out (sessFig8QPred ℓ n_red) T T_run.tInit T_run.tStep T_run.tFin
        (f8QSpec P hw0 R_re.init (dynFig8XI ℓ q)) (f8QSpec P hw0 R_re.handle xS_run)
        (f8QSpec P hw0 R_re.finish dynFig8XF)) :
    let T := compileDynFig8Red P.C P.K P.Dh P.encPt P.encT P.decT P.lam I_chal w
      (pos_of_ramWordWindow hWin) n_red q qc R_dyn (dynFig8XS ℓ n_red q)
    F8S3Spec ℓ Pt W ansG_out n_out w n_red qep q qOut tBound primImpl T qPredOut
      (fun pq => BankedSessionSpecs.sessAllPrimCap ℓ pq.1) := by
  let hw0 := pos_of_ramWordWindow hWin; let R_re := f8RRe P hw0 R_dyn
  obtain ⟨hPt512, hPt⟩ := ptBitsOf_spec hPtF
  have hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := fun p => (hPt p).le.trans hPt512
  let tD := fig8StepTD ℓ w n_red; let tS := fig8StepTS ℓ w n_red q
  let cc := dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS
  let T_run := compileDynFig8Red P.C P.K P.Dh P.encPt P.encT P.decT P.lam I_chal w hw0 n_red q qc
    R_dyn xS_run
  let T := compileDynFig8Red P.C P.K P.Dh P.encPt P.encT P.decT P.lam I_chal w hw0 n_red q qc
    R_dyn (dynFig8XS ℓ n_red q)
  let BR := f8BR P hw0 wb; let _ := BR.domCodec; let _ := BR.pairCodec
  have hTeq := compileDynFig8Red_eq_reSamp (n := n_red) (q := q) (xS := xS_run) hw0 P I_chal qc R_dyn
  obtain ⟨hProgs, hFuels⟩ := compileDynFig8Red_progs_eq_xS (n := n_red) (q := q) P I_chal hw0 qc
    R_dyn xS_run (dynFig8XS ℓ n_red q)
  refine fig8Like_sessAdv1Spec_core (tD := tD) (tS := tS) (fig8SmCodec ℓ Pt) Fig8RMatch
    (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n_red q)
    (domain_encode_inj (lawful_fig8G_domain Pt ℓ hLaw)) (fig8RMatch_pair_encode_and_len hLaw)
    (sessFig8AnsCap ℓ q n_red) (fig8QinOf Pt ℓ w n_red) (sessFig8QPred ℓ n_red)
    (fun _ ht => sessFig8QPred_to_fig8QinOf hWin ht) fig8QinOf_hQin hWin P wb qc Ans
    (fun pq => BankedSessionSpecs.sessAllPrimCap ℓ pq.1)
    (BankedSessionSpecs.shortAnsNonemptyAt_sessAllPrimCap (ℓ := ℓ) hPtLe)
    (fun pq => sessAllPrimCap_le_sessOpAnsCap ℓ pq.1) ansG_out hansG_lo
    n_out qPredOut primImpl cc (dynFig8SmCodecCode_tD (ℓ := ℓ) (Pt := Pt) hw0 tD tS) T_run T R_dyn hOps pkg hTeq ⟨hProgs, hFuels hxS_hi⟩
    ⟨hCaps.r_bounds.1, hCaps.r_bounds.2, hCaps.descBits_le, hCaps.progLen_le⟩
    hTimeSum (fig8_wPrimExtra_sum_le hℓ hxS_hi) hQPkg.qPrim_le
    ⟨hQPkg.qGame_init_le.trans (by decide), hQPkg.qGame_step_le,
      (show Comp.queries (I := f8JRe P I_chal hw0)
          (wFig8Game W P.C P.K P.Dh P.encPt P.encT P.decT P.lam I_chal) (fun _ => 0) R_re.finish = 0
        from hQPkg.qGame_fin_eq).le.trans (Nat.zero_le 4)⟩
    hNat6 (fun idA idB => by
      obtain ⟨Reach_dyn, hNat, _, _, _, hFitsS, _⟩ := hNat6 idA idB
      obtain ⟨ReachExtra, hQD_I, hRE_I, hExtraS, hQD_F⟩ := (hTight idA idB).exists_extra
      have hRB := hNat.toRB (by decide) (by have := hWin.2; omega)
      have hQD_mono : ∀ {α : Type} {c : OracleComp (unifSpec + wireSpec (f8JRe P I_chal hw0)) α},
          WireQDom (f8JRe P I_chal hw0) Ans (Fig8DynTightOutAndQDomDefs.sessChalQDomWhere (C := P.C)
            (K := P.K) (Dh := P.Dh) (encPt := P.encPt) (encT := P.encT) (decT := P.decT)
            (lam := P.lam) wb n_out qPredOutD) c →
          WireQDom (f8JRe P I_chal hw0) Ans (sessChalQDomWhere (C := P.C) (K := P.K) (Dh := P.Dh)
            (encPt := P.encPt) (encT := P.encT) (decT := P.decT) (lam := P.lam) wb n_out qPredOut) c :=
        fun h => wireQDom_mono (f8JRe P I_chal hw0) (fun g x' hq => by
          rcases g with _ | (_ | g₀) <;> [trivial; trivial; exact ⟨hq.1, hPredImp _ hq.2⟩]) h
      refine ⟨fun k s => Reach_dyn k s ∧ ValFitsW w (aEnc ℓ Pt) R_re.σ s ∧ ReachExtra k s,
        fun v hv => ⟨hRB.reachInit v hv,
          (Computational.Proofs.WordRAM.Compile.CompFitsVal.compFitsW_val w (aEnc ℓ Pt) Ans R_re.init
            (.cons ((idA, idB), ()) .nil) ⟨⟨valFitsW_idsT (by have := hWin.1; omega) idA idB, trivial⟩,
            trivial⟩ hRB.fitsInit v hv).2, hRE_I v hv⟩,
        fun k t s hk ht hR v hv hm hbnd => by
          have hqIn := sessFig8QPred_to_fig8QinOf hWin ht
          have hvFit := Computational.Proofs.WordRAM.Compile.CompFitsVal.compFitsW_val w (aEnc ℓ Pt)
            Ans R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))
            ⟨hR.2.1, fig8QinOf_valFitsW hWin hℓ hW t hqIn, trivial⟩ (hFitsS k t s hk hqIn hR.1) v hv
          have htD : Fig8DynTightOutAndQDomDefs.sessFig8QPred ℓ n_red t := by
            rcases t with (((_ | _) | _) | _) | _ <;> exact ht
          obtain ⟨hRE', hbits⟩ := (hExtraS k hk t hqIn htD s hR.2.1 hR.2.2).2 v hv hvFit hm hbnd
          have hCap : fig8AnsCap ℓ q n_red (fig8OfQ ℓ Pt t).1 ≤ sessFig8AnsCap ℓ q n_red t := by
            rcases t with (((_ | _) | _) | _) | _ <;> exact le_rfl
          exact ⟨hbits.trans hCap, hRB.reachStep k s hk hR.1 t hqIn v hv, hvFit.2, hRE'⟩,
        hQD_mono hQD_I,
        fun k t s hk ht hR => by
          have htD : Fig8DynTightOutAndQDomDefs.sessFig8QPred ℓ n_red t := by
            rcases t with (((_ | _) | _) | _) | _ <;> exact ht
          exact hQD_mono (hExtraS k hk t (sessFig8QPred_to_fig8QinOf hWin ht) htD s hR.2.1 hR.2.2).1,
        fun k s b hk hR => hQD_mono (hQD_F k hk s hR.2.1 hR.2.2 b)⟩)
    (fig8_desSer3_of hWin hPtF hℓ hW P wb qc Ans R_dyn pkg.hGen)
    (fig8_halts3_of hWin hLaw hPt hℓ hW P wb qc Ans R_dyn hOps (ansBudgetSum _ ansG_out))
    hQOut

private theorem outerDF_of_dynTightExtra {ℓ w n_red qep q qOut xS_run tBound : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    [OracleRangeCodec W] (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red) (P : SessPrimArgs ℓ Pt)
    {I_chal : Iface (atomicSig ℓ Pt) (unifSpec + W)} (wb : WireBij W I_chal)
    (qc : QueryCode (f8BaseI P I_chal))
    (Ans : AnsPred (f8JRe P I_chal (pos_of_ramWordWindow hWin)))
    (ansG_out : W.Domain → ℕ) (n_out : ℕ) (qPredOut : W.Domain → Prop)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp) (hxS_hi : xS_run ≤ outerDFXS ℓ n_red q)
    (R_dyn : f8Red P (fig8SmCodecDF ℓ Pt) I_chal)
    (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R_dyn)
    (hansG_lo : ∀ gq, 1 ≤ ansG_out gq)
    (pkg : Fig8TargetPkg (fig8SmCodecDF ℓ Pt) hWin P wb qc Ans R_dyn
      (fun pq => SessionAllPrimCap.sessAllPrimCap ℓ pq.1) ansG_out)
    (hCaps : OuterDFTransducerCodeCaps (compileDynOuterDFRed P.C P.K P.Dh P.encPt P.encT P.decT
      P.lam I_chal w (pos_of_ramWordWindow hWin) n_red q qc R_dyn))
    (hTimeSum :
      let T_run := compileDynOuterDFRedAtXS P I_chal (pos_of_ramWordWindow hWin) n_red q qc xS_run R_dyn
      T_run.tInit + q * T_run.tStep + T_run.tFin ≤ tBound)
    (hQPrim : (liftSessBaseRed ℓ Pt W P.C P.K P.Dh P.encPt P.encT P.decT P.lam I_chal
      (fig8ToSessOps P.K P.decT R_dyn)).totalQueries
      (wFig8Prim W P.C P.K P.Dh P.encPt P.encT P.decT P.lam I_chal) (fun _ => 0) q ≤
        ratchetCostBudgetN q (qep + 1))
    (hQGame : R_dyn.init.queries (fun _ => 1) (fun _ => 0) ≤ 4 ∧
      R_dyn.handle.queries (fun _ => 1) (fun _ => 0) ≤ 2 ∧
      R_dyn.finish.queries (fun _ => 1) (fun _ => 0) ≤ 4)
    (hNat6 : Fig8Nat6Prop (q := q) (fig8SmCodecDF ℓ Pt) Fig8DFRMatch
      (Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n_red q) (outerDFQinOf Pt ℓ w n_red) hWin P wb qc Ans
      (dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w (pos_of_ramWordWindow hWin)
        (outerDFTD ℓ n_red) (outerDFTS ℓ n_red q))
      (outerFB ℓ n_red) (outerHB ℓ n_red) outerDst (outerDFXI ℓ q) xS_run outerDFXF
      (outerDFDelta ℓ n_red q) R_dyn)
    (hTight : DynOuterDFTightExtra (ℓ := ℓ) (w := w) (n := n_red) (q := q) hWin P.C P.K P.Dh
      P.encPt P.encT P.decT P.lam wb Ans n_out qPredOut R_dyn)
    (hQOut :
      let hw0 := pos_of_ramWordWindow hWin; let R_re := f8RRe P hw0 R_dyn
      let T_run := compileDynOuterDFRedAtXS P I_chal hw0 n_red q qc xS_run R_dyn
      let T := compileDynOuterDFRed P.C P.K P.Dh P.encPt P.encT P.decT P.lam I_chal w hw0 n_red q
        qc R_dyn
      Fig8QOutProp (ℓ := ℓ) (w := w) (q := q) (n_red := n_red) (qOut := qOut) (Fig8DFG Pt ℓ) W
        primImpl (fun pq => SessionAllPrimCap.sessAllPrimCap ℓ pq.1) (sessFig8DFAnsCap ℓ q n_red)
        ansG_out (sessFig8DFQPred ℓ n_red) T T_run.tInit T_run.tStep T_run.tFin
        (f8QSpec P hw0 R_re.init (outerDFXI ℓ q)) (f8QSpec P hw0 R_re.handle xS_run)
        (f8QSpec P hw0 R_re.finish outerDFXF)) :
    let T := compileDynOuterDFRed P.C P.K P.Dh P.encPt P.encT P.decT P.lam I_chal w
      (pos_of_ramWordWindow hWin) n_red q qc R_dyn
    F8S4Spec ℓ Pt W ansG_out n_out w n_red qep q qOut tBound primImpl T qPredOut := by
  let hw0 := pos_of_ramWordWindow hWin; let R_re := f8RRe P hw0 R_dyn
  obtain ⟨hPt512, hPt⟩ := ptBitsOf_spec hPtF
  have hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := fun p => (hPt p).le.trans hPt512
  let tD := outerDFTD ℓ n_red; let tS := outerDFTS ℓ n_red q
  let cc := dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS
  let T_run := compileDynOuterDFRedAtXS P I_chal hw0 n_red q qc xS_run R_dyn
  let T := compileDynOuterDFRed P.C P.K P.Dh P.encPt P.encT P.decT P.lam I_chal w hw0 n_red q qc
    R_dyn
  let BR := f8BR P hw0 wb; let _ := BR.domCodec; let _ := BR.pairCodec
  have ⟨hTeq, _⟩ := compileDynOuterDFRedAtXS_eq_and_tSum (n := n_red) (q := q) (xS := xS_run) hw0 P
    I_chal qc R_dyn
  obtain ⟨hProgs, hFuels⟩ := compileDynOuterDFRedAtXS_progs_eq (n := n_red) (q := q) P I_chal hw0
    qc xS_run R_dyn
  obtain ⟨hGI, hGS, hGF⟩ := reSamp_liftFig8_phase_queries_wGame (W := W) (C := P.C) (K := P.K)
    (Dh := P.Dh) (encPt := P.encPt) (encT := P.encT) (decT := P.decT) (lam := P.lam) (I := I_chal)
    hw0 R_dyn
  refine fig8Like_sessAdv1Spec_core (tD := tD) (tS := tS) (fig8SmCodecDF ℓ Pt) Fig8DFRMatch
    (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n_red q)
    (domain_encode_inj (lawful_fig8DFG_domain Pt ℓ hLaw)) (outerDFRMatch_pair_encode_and_len hLaw)
    (sessFig8DFAnsCap ℓ q n_red) (outerDFQinOf Pt ℓ w n_red) (sessFig8DFQPred ℓ n_red)
    (fun _ ht => sessFig8DFQPred_to_outerDFQinOf hWin ht) outerDFQinOf_hQin hWin P wb qc Ans
    (fun pq => SessionAllPrimCap.sessAllPrimCap ℓ pq.1)
    (SessionAllPrimCap.shortAnsNonemptyAt_sessAllPrimCap (ℓ := ℓ) hPtLe _ (fun _ => le_rfl))
    (fun pq => sessAllPrimCap_le_opCap ℓ pq.1) ansG_out hansG_lo
    n_out qPredOut primImpl cc (dynFig8SmDFCodecCode_tD (ℓ := ℓ) (Pt := Pt) hw0 tD tS) T_run T R_dyn hOps pkg hTeq ⟨hProgs, hFuels hxS_hi⟩
    ⟨hCaps.r_bounds.1, hCaps.r_bounds.2, hCaps.descBits_le, hCaps.progLen_le⟩ hTimeSum
    (outerDF_wPrimExtra_sum_le hℓ hxS_hi)
    ((totalQueries_reSampR (f := f8ReFn P I_chal hw0) _ _ (fun _ => 0) q).le.trans hQPrim)
    ⟨hGI.le.trans hQGame.1, hGS.le.trans hQGame.2.1, hGF.le.trans hQGame.2.2⟩ hNat6
    (fun idA idB => let ⟨RE, hI, hS, hQI, hQS, hQF⟩ := hTight.extra idA idB
      ⟨RE, hI, fun k t s hk ht hR v hv _ _ => hS k t s hk ht hR v hv, hQI, hQS, hQF⟩)
    (outerDF_desSer3_of hWin hPtF hℓ hW P wb qc Ans R_dyn pkg.hGen)
    (outerDF_halts3_of hWin hLaw hPt hℓ hW P wb qc Ans R_dyn hOps (ansBudgetSum _ ansG_out))
    hQOut

section FinalHelpers

variable {ℓ w n_red qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
  [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
  (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red) (hLaw : LawfulBitCodec Pt)
  (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) (P : SessPrimArgs ℓ Pt)
  {primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp}

private noncomputable abbrev s3T {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)] (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (qc : QueryCode (f8BaseI P I)) (R₀ : f8Red P (fig8SmCodec ℓ Pt) I) :=
  compileDynFig8Red P.C P.K P.Dh P.encPt P.encT P.decT P.lam I w (pos_of_ramWordWindow hWin)
    n_red q qc R₀ (dynFig8XS ℓ n_red q)

private noncomputable abbrev s4T {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)] (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (qc : QueryCode (f8BaseI P I)) (R₀ : f8Red P (fig8SmCodecDF ℓ Pt) I) :=
  compileDynOuterDFRed P.C P.K P.Dh P.encPt P.encT P.decT P.lam I w (pos_of_ramWordWindow hWin)
    n_red q qc R₀

include hℓ hW hLaw hPtF

private theorem s3_cka_prng (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hPrim : primImpl = P.impl) :
    let hw0 := pos_of_ramWordWindow hWin
    let bP := fun pq => BankedSessionSpecs.sessAllPrimCap ℓ pq.1
    (∀ tL ∈ admissibleLastLeakGuesses 3 (qep + 2), F8S3Spec ℓ Pt (CkaG Pt) ckaAnsBudget
      sessQueryMaxCka w n_red qep q (min (2 * q) (q + 2))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red) primImpl
      (s3T (n_red := n_red) (q := q) hWin P _
        (ckaQC P.C P.K P.Dh P.encPt P.encT P.decT P.lam w hw0)
        (dynFig8RedCKAAuth (Pt := Pt) ℓ P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q tL))
      (fun _ => True) bP) ∧
    (∀ tL t, tL ∈ admissibleLastLeakGuesses 3 (qep + 2) → t ∈ Finset.Ico (healEpoch tL) (qep + 3) →
      F8S3Spec ℓ Pt (PrngG Pt) prngAnsBudget sessQueryMaxPrng w n_red qep q (min (2 + 2 * q) (q + 3))
        (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red) primImpl
        (s3T (n_red := n_red) (q := q) hWin P _ (qcPrng P hw0)
          (dynFig8RedPRNGAuth (Pt := Pt) ℓ P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q tL t))
        (fun _ => True) bP) ∧
    (∀ tL i, i < qep + 2 → tL ∈ admissibleLastLeakGuesses 3 i →
      F8S3Spec ℓ Pt (CkaG Pt) ckaAnsBudget sessQueryMaxCka w n_red qep q (min (2 * q) (q + 2))
        (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red) primImpl
        (s3T (n_red := n_red) (q := q) hWin P _
          (ckaQC P.C P.K P.Dh P.encPt P.encT P.decT P.lam w hw0)
          (dynFig8RedCKAPriv (Pt := Pt) ℓ P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q tL i))
        (fun _ => True) bP) ∧
    (∀ tL i, i < qep + 2 → tL ∈ admissibleLastLeakGuesses 3 i →
      F8S3Spec ℓ Pt (CkaG Pt) ckaAnsBudget sessQueryMaxCka w n_red qep q (min (2 * q) (q + 2))
        (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red) primImpl
        (s3T (n_red := n_red) (q := q) hWin P _
          (ckaQC P.C P.K P.Dh P.encPt P.encT P.decT P.lam w hw0)
          (dynFig8RedCKAPrivU (Pt := Pt) ℓ P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q tL i))
        (fun _ => True) bP) ∧
    (∀ tL i, i < qep + 2 → tL ∈ admissibleLastLeakGuesses 3 i →
      F8S3Spec ℓ Pt (PrngG Pt) prngAnsBudget sessQueryMaxPrng w n_red qep q
        (min (2 + 2 * q) (min (q + 3) (2 * (qep + 1) + 2)))
        (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red) primImpl
        (s3T (n_red := n_red) (q := q) hWin P _ (qcPrng P hw0)
          (dynFig8RedPRNGPriv (Pt := Pt) ℓ P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q tL i))
        (fun _ => True) bP) := by
  have hw0 := pos_of_ramWordWindow hWin; obtain ⟨hPt512, hPt⟩ := ptBitsOf_spec hPtF
  have hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := fun p => (hPt p).le.trans hPt512
  have hSem := fun idA idB => dynFig8_semanticQOut_clamped (ℓ := ℓ) (C := P.C) (K := P.K) (Dh := P.Dh)
    (encPt := P.encPt) (encT := P.encT) (decT := P.decT) (lam := P.lam) (qep := qep) (q := q) n_red idA idB
  have mkUnc := fun {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
      [BitCodec (Σ t : W.Domain, W.Range t)] [OracleRangeCodec W]
      {I_chal : Iface (atomicSig ℓ Pt) (unifSpec + W)} (wb : WireBij W I_chal) hFwdU qc capChal
      hChalAns ansOut nOut qOut hans_lo (R₀ : f8Red P (fig8SmCodec ℓ Pt) I_chal) hOps pkg hCaps
      hPL hQP hNat hEval hT =>
    fig8_of_dynTightExtra (qep := qep) (qOut := qOut) hWin hLaw hPtF hℓ hW P wb qc
      (f8AnsPred P wb capChal) ansOut nOut (fun _ => True) (fun _ => True) (fun _ h => h) primImpl
      le_rfl R₀ hOps hans_lo pkg hCaps
      ((compileDynFig8Red_time_le_sessPhaseTimeK (kSlope := 930) (cMul := 20) (cAdd := 260) hWin hℓ
        hq32 P I_chal qc R₀ (by decide) (by decide) (by dsimp only [dynFig8XS, fig8XS]; omega)
        (by decide) hPL).trans
        (sessPhaseTimeK_930_le_std ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red))
      hQP hNat hT
      (fun _ _ => unclamped_hQOutSem (fig8SmCodec ℓ Pt) Fig8RMatch
        (Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n_red q) hWin hPtF P wb hFwdU qc capChal hChalAns hPrim
        R₀ _ _ _ _ _ _ _ _ (fig8QinOf Pt ℓ w n_red) (sessFig8QPred ℓ n_red)
        (fun _ ht => sessFig8QPred_to_fig8QinOf hWin ht) _
        (compileDynFig8Red_eq_reSamp hw0 P I_chal qc R₀) hNat hEval)
  have mkCka := fun R₀ hCaps hPL hQP hNat hEval hT hOps =>
    mkUnc (ckaWireBij ℓ Pt) (ckaTarget_fwdU ℓ Pt)
      (ckaQC P.C P.K P.Dh P.encPt P.encT P.decT P.lam w hw0) _
      (fun g₀ x' v => cka_chalAns_opCap hPtLe (sessOpAnsCap ℓ) g₀ x' v)
      ckaAnsBudget sessQueryMaxCka (min (2 * q) (q + 2)) (fun _ => by dsimp only [ckaAnsBudget]; decide)
      R₀ hOps (ckaTargetPkg (fig8SmCodec ℓ Pt) hWin hLaw hPtF hℓ P R₀ hOps _ _ ⟨0⟩)
      hCaps hPL hQP hNat hEval hT
  have mkPrng := fun {qOut : ℕ} R₀ hCaps hPL hQP hNat hEval hT hOps =>
    mkUnc (prngWireBij ℓ Pt) (prngTarget_fwdU ℓ Pt) (qcPrng P hw0) _
      (fun g₀ x' v => prng_chalAns_opCap (sessOpAnsCap ℓ) g₀ x' v)
      prngAnsBudget sessQueryMaxPrng qOut (fun _ => by dsimp only [prngAnsBudget]; decide)
      R₀ hOps (prngTargetPkg (fig8SmCodec ℓ Pt) hWin hLaw hPtF hℓ P R₀ hOps _ _)
      hCaps hPL hQP hNat hEval hT
  refine ⟨fun tL htL => ?_, fun tL t htL ht => ?_, fun tL i hi htL => ?_, fun tL i hi htL => ?_, fun tL i hi htL => ?_⟩
  · exact mkCka _
      (dynFig8RedCKAAuth_codeCaps hWin hℓ hW hPt512 P.C P.K P.Dh P.encPt P.encT P.decT P.lam tL htL _)
      (dynFig8RedCKAAuth_lifted_phaseLe hw0 P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q tL htL)
      (dynFig8RedCKAAuth_queryPkg hw0 P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q tL htL)
      (fun idA idB => dynRedCKAAuth_natCodecHolesRB hWin hℓ hW hLaw hPtF P.C P.K idA idB P.Dh P.encPt P.encT P.decT P.lam tL htL)
      (fun idA idB X hX => (hSem idA idB).redCKAAuth tL htL X (isQueryBoundP_to_f8Class hX))
      (fun idA idB => dynRedCKAAuth_tightExtra hWin hℓ hW hLaw hPtF P.C P.K idA idB P.Dh P.encPt P.encT P.decT P.lam tL htL)
      (dynFig8RedCKAAuth_redOps ℓ P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q tL)
  · exact mkPrng _
      (dynFig8RedPRNGAuth_codeCaps hWin hℓ hW hPt512 P.C P.K P.Dh P.encPt P.encT P.decT P.lam tL htL t ht _)
      (dynFig8RedPRNGAuth_lifted_phaseLe hw0 P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q tL htL t (Finset.mem_Ico.1 ht).2)
      (dynFig8RedPRNGAuth_queryPkg hw0 P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q tL htL t ht)
      (fun idA idB => dynRedPRNGAuth_natCodecHolesRB hWin hℓ hW hLaw hPtF P.C P.K idA idB P.Dh P.encPt P.encT P.decT P.lam tL htL t ht)
      (fun idA idB X hX => (hSem idA idB).redPRNGAuth tL htL t ht X (isQueryBoundP_to_f8Class hX))
      (fun idA idB => dynRedPRNGAuth_tightExtra hWin hℓ hW hLaw hPtF P.C P.K idA idB P.Dh P.encPt P.encT P.decT P.lam tL htL t ht)
      (dynFig8RedPRNGAuth_redOps ℓ P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q tL t)
  · exact mkCka _
      (dynFig8RedCKAPriv_codeCaps hWin hℓ hW hPt512 P.C P.K P.Dh P.encPt P.encT P.decT P.lam i hi tL htL _)
      (dynFig8RedCKAPriv_lifted_phaseLe hw0 P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q tL i (Nat.lt_succ_of_lt hi) htL)
      (dynFig8RedCKAPriv_queryPkg hw0 P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q tL i hi htL)
      (fun idA idB => dynRedCKAPriv_natCodecHolesRB hWin hℓ hW hLaw hPtF P.C P.K idA idB P.Dh P.encPt P.encT P.decT P.lam i hi tL htL)
      (fun idA idB X hX => (hSem idA idB).redCKAPriv i hi tL htL X (isQueryBoundP_to_f8Class hX))
      (fun idA idB => dynRedCKAPriv_tightExtra hWin hℓ hW hLaw hPtF P.C P.K idA idB P.Dh P.encPt P.encT P.decT P.lam i hi tL htL)
      (dynFig8RedCKAPriv_redOps ℓ P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q tL i)
  · exact mkCka _
      (dynFig8RedCKAPrivU_codeCaps hWin hℓ hW hPt512 P.C P.K P.Dh P.encPt P.encT P.decT P.lam i hi tL htL _)
      (dynFig8RedCKAPrivU_lifted_phaseLe hw0 P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q tL i (Nat.lt_succ_of_lt hi) htL)
      (dynFig8RedCKAPrivU_queryPkg hw0 P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q tL i hi htL)
      (fun idA idB => dynRedCKAPrivU_natCodecHolesRB hWin hℓ hW hLaw hPtF P.C P.K idA idB P.Dh P.encPt P.encT P.decT P.lam i hi tL htL)
      (fun idA idB X hX => (hSem idA idB).redCKAPrivU i hi tL htL X (isQueryBoundP_to_f8Class hX))
      (fun idA idB => dynRedCKAPrivU_tightExtra hWin hℓ hW hLaw hPtF P.C P.K idA idB P.Dh P.encPt P.encT P.decT P.lam i hi tL htL)
      (dynFig8RedCKAPrivU_redOps ℓ P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q tL i)
  · exact mkPrng _
      (dynFig8RedPRNGPriv_codeCaps hWin hℓ hW hPt512 P.C P.K P.Dh P.encPt P.encT P.decT P.lam i hi tL htL _)
      (dynFig8RedPRNGPriv_lifted_phaseLe hw0 P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q tL i (Nat.lt_succ_of_lt hi) htL)
      (dynFig8RedPRNGPriv_queryPkg hw0 P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q tL i hi htL)
      (fun idA idB => dynRedPRNGPriv_natCodecHolesRB hWin hℓ hW hLaw hPtF P.C P.K idA idB P.Dh P.encPt P.encT P.decT P.lam i hi tL htL)
      (fun idA idB X hX => (hSem idA idB).redPRNGPriv i hi tL htL X (isQueryBoundP_to_f8Class hX))
      (fun idA idB => dynRedPRNGPriv_tightExtra hWin hℓ hW hLaw hPtF P.C P.K idA idB P.Dh P.encPt P.encT P.decT P.lam i hi tL htL)
      (dynFig8RedPRNGPriv_redOps ℓ P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q tL i)

private theorem s4_cka_prng (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hPrim : primImpl = P.impl) :
    let hw0 := pos_of_ramWordWindow hWin
    (∀ tL t, t < qep + 3 → ((2 ≤ t ∧ tL = some (t - 2)) ∨ (3 ≤ t ∧ tL = some (t - 3))) →
      F8S4Spec ℓ Pt (CkaG Pt) ckaAnsBudget sessQueryMaxCka w n_red qep q (2 + 2 * q)
        (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red) primImpl
        (s4T (n_red := n_red) (q := q) hWin P _ (qcCka P hw0)
          (dynBCka (Pt := Pt) ℓ P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q tL t))
        (fun _ => True)) ∧
    (∀ tL t, t < qep + 3 → ((2 ≤ t ∧ tL = some (t - 2)) ∨ (3 ≤ t ∧ tL = some (t - 3))) →
      F8S4Spec ℓ Pt (PrngG Pt) prngAnsBudget sessQueryMaxPrng w n_red qep q (min (2 + 2 * q) (q + 3))
        (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red) primImpl
        (s4T (n_red := n_red) (q := q) hWin P _ (qcPrng P hw0)
          (dynBPrng (Pt := Pt) ℓ P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q tL t))
        (fun _ => True)) ∧
    (∀ tL par, tL ∈ admissibleLastLeakGuesses 4 (qep + 2) →
      F8S4Spec ℓ Pt (CkaG Pt) ckaAnsBudget sessQueryMaxCka w n_red qep q (2 + 2 * q)
        (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red) primImpl
        (s4T (n_red := n_red) (q := q) hWin P _ (qcCka P hw0)
          (dynBCkaU (Pt := Pt) ℓ P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q tL par))
        (fun _ => True)) ∧
    (∀ tL par t, tL ∈ admissibleLastLeakGuesses 4 (qep + 2) →
      t ∈ Finset.Ico (healEpoch tL) (qep + 3) →
      F8S4Spec ℓ Pt (PrngG Pt) prngAnsBudget sessQueryMaxPrng w n_red qep q (min (2 + 2 * q) (q + 3))
        (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red) primImpl
        (s4T (n_red := n_red) (q := q) hWin P _ (qcPrng P hw0)
          (dynBPrngU (Pt := Pt) ℓ P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q tL par t))
        (fun _ => True)) := by
  have hw0 := pos_of_ramWordWindow hWin; obtain ⟨hPt512, _⟩ := ptBitsOf_spec hPtF
  have hBnd := v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ P.C P.K defaultIdKey defaultIdKey
    P.Dh P.encPt P.encT P.decT P.lam qep q
  have mkCka := fun (R₀ : f8Red P (fig8SmCodecDF ℓ Pt) (ckaTargetIface ℓ Pt)) hCaps hOps hC20 hQP
      (hQG : R₀.init.queries (fun _ => 1) (fun _ => 0) ≤ 2 ∧
        R₀.handle.queries (fun _ => 1) (fun _ => 0) ≤ 2 ∧ R₀.finish.queries (fun _ => 1) (fun _ => 0) ≤ 2)
      hQGS hNat hT =>
    let hPF := compileDynOuterDFRedAtXS_progs_eq (n := n_red) (q := q) P (ckaTargetIface ℓ Pt) hw0
      (qcCka P hw0) (outerDFXS ℓ n_red q) R₀
    let ⟨hGI, hGS, hGF⟩ := reSamp_liftFig8_phase_queries_wGame (W := CkaG Pt) (C := P.C)
      (K := P.K) (Dh := P.Dh) (encPt := P.encPt) (encT := P.encT) (decT := P.decT) (lam := P.lam)
      (I := ckaTargetIface ℓ Pt) hw0 R₀
    outerDF_of_dynTightExtra (qep := qep) (qOut := 2 + 2 * q) hWin hLaw hPtF hℓ hW P
      (ckaWireBij ℓ Pt) _ _ ckaAnsBudget sessQueryMaxCka (fun _ => True) primImpl le_rfl R₀ hOps
      (fun _ => by dsimp only [ckaAnsBudget]; decide)
      (ckaTargetPkg (fig8SmCodecDF ℓ Pt) hWin hLaw hPtF hℓ P R₀ hOps _ _) hCaps
      (outerDF_time_sum_le_sessPhaseTimeStd (n_red := n_red) (qep := qep) (q := q) hw0 hℓ P
        (ckaTargetIface ℓ Pt) _ R₀ (Or.inl hC20))
      hQP ⟨hQG.1.trans (by decide), hQG.2.1, hQG.2.2.trans (by decide)⟩ hNat hT
      (mkQOut_of_qGame ⟨hPF.1, hPF.2 le_rfl⟩ (by dsimp only [f8QSpec]; rw [hGI, hGS, hGF]; exact hQGS))
  have mkPrng := fun (R₀ : f8Red P (fig8SmCodecDF ℓ Pt) (prngTargetIface ℓ Pt)) hCaps hOps hC20 hQP
      (hQG : R₀.init.queries (fun _ => 1) (fun _ => 0) ≤ 2 ∧
        R₀.handle.queries (fun _ => 1) (fun _ => 0) ≤ 2 ∧ R₀.finish.queries (fun _ => 1) (fun _ => 0) ≤ 2)
      hNat (hEval : ∀ idA idB (X : OracleComp (unifSpec + Fig8DFG Pt ℓ) Bool),
        IsQueryBoundP X (fun qy => qy.isRight = true) q →
        IsQueryBoundP (R₀.eval (fun _ => X) ((idA, idB), ())) (fun qy => qy.isRight = true)
          (min (2 + 2 * q) (q + 3))) hT =>
    outerDF_of_dynTightExtra (qep := qep) (qOut := min (2 + 2 * q) (q + 3)) hWin hLaw hPtF hℓ
      hW P (prngWireBij ℓ Pt) _ _ prngAnsBudget sessQueryMaxPrng (fun _ => True) primImpl le_rfl R₀
      hOps (fun _ => by dsimp only [prngAnsBudget]; decide)
      (prngTargetPkg (fig8SmCodecDF ℓ Pt) hWin hLaw hPtF hℓ P R₀ hOps _ _) hCaps
      (outerDF_time_sum_le_sessPhaseTimeStd (n_red := n_red) (qep := qep) (q := q) hw0 hℓ P
        (prngTargetIface ℓ Pt) _ R₀ (Or.inl hC20))
      hQP ⟨hQG.1.trans (by decide), hQG.2.1, hQG.2.2.trans (by decide)⟩ hNat hT
      (fun _ _ => unclamped_hQOutSem (fig8SmCodecDF ℓ Pt) Fig8DFRMatch
        (Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n_red q) hWin hPtF P (prngWireBij ℓ Pt)
        (prngTarget_fwdU ℓ Pt) _ _ (fun g₀ x' v => prng_chalAns_opCap (sessOpAnsCap ℓ) g₀ x' v)
        hPrim R₀ _ _ _ _ _ _ _ _ (outerDFQinOf Pt ℓ w n_red) (sessFig8DFQPred ℓ n_red)
        (fun _ ht => sessFig8DFQPred_to_outerDFQinOf hWin ht) _
        (compileDynOuterDFRed_eq_reSamp hw0 P (prngTargetIface ℓ Pt) _ R₀) hNat
        (fun idA idB X hX => by rw [Fig8Compile.fig8ToSessOps_eval]; exact hEval idA idB X hX))
  refine ⟨fun tL t ht hsh => ?_, fun tL t ht hsh => ?_, fun tL par htL => ?_, fun tL par t htL ht => ?_⟩
  · have hidx := dfBankIdx_of_lt ht hsh
    exact mkCka _ (dynBCka_codeCaps hWin hℓ hW hPt512 P.C P.K P.Dh P.encPt P.encT P.decT P.lam tL t hidx)
      (by unfold dynBCka; exact redOps_dynFig8SingleRed (v1SessionRedsHaltedClamped_B_cka_redOps
        P.C P.K defaultIdKey defaultIdKey P.Dh P.encPt P.encT P.decT P.lam qep q tL t))
      (by unfold dynBCka; exact singleRed_re_totalCost_le_20 hw0 P _ (by
        rcases hidx with ⟨htI, rfl⟩ | ⟨htI, rfl⟩
        · exact (hBnd.2.2.2.2.2.2.2.2.1 t htI).1.1
        · exact (hBnd.2.2.2.2.2.2.2.2.2.1 t htI).1.1))
      ((liftSessBaseRed_totalQueries _ _ q).le.trans (by
        rcases hidx with ⟨htI, rfl⟩ | ⟨htI, rfl⟩
        · exact dynBCka2_wOpSamp_le P.C P.K P.Dh P.encPt P.encT P.decT P.lam t htI
        · exact dynBCka3_wOpSamp_le P.C P.K P.Dh P.encPt P.encT P.decT P.lam t htI))
      (dynBCka_phase_qGame_le (qep := qep) (q := q) P tL t)
      (by rcases hidx with ⟨htI, rfl⟩ | ⟨htI, rfl⟩
          · exact dynBCka2_totalQueries_game_le P.C P.K P.Dh P.encPt P.encT P.decT P.lam t htI
          · exact dynBCka3_totalQueries_game_le P.C P.K P.Dh P.encPt P.encT P.decT P.lam t htI)
      (fun idA idB => by
        rcases hidx with ⟨htI, rfl⟩ | ⟨htI, rfl⟩
        · exact dynBCka2_natCodecHolesRB hWin hℓ hq32 hW hLaw hPtF P.C P.K idA idB P.Dh P.encPt P.encT P.decT P.lam t htI
        · exact dynBCka3_natCodecHolesRB hWin hℓ hq32 hW hLaw hPtF P.C P.K idA idB P.Dh P.encPt P.encT P.decT P.lam t htI)
      (dynBCka_tightExtra hWin hℓ hq32 hW hLaw hPtF P.C P.K P.Dh P.encPt P.encT P.decT P.lam tL t ht hsh)
  · have hidx := dfBankIdx_of_lt ht hsh
    exact mkPrng _ (dynBPrng_codeCaps hWin hℓ hW hPt512 P.C P.K P.Dh P.encPt P.encT P.decT P.lam tL t hidx)
      (by unfold dynBPrng; exact redOps_dynFig8SingleRed (v1SessionRedsHaltedClamped_B_prng_redOps
        P.C P.K defaultIdKey defaultIdKey P.Dh P.encPt P.encT P.decT P.lam qep q tL t))
      (by unfold dynBPrng; exact singleRed_re_totalCost_le_20 hw0 P _ (by
        rcases hidx with ⟨htI, rfl⟩ | ⟨htI, rfl⟩
        · exact (hBnd.2.2.2.2.2.2.2.2.1 t htI).2.1.1
        · exact (hBnd.2.2.2.2.2.2.2.2.2.1 t htI).2.1.1))
      ((liftSessBaseRed_totalQueries _ _ q).le.trans (by
        rcases hidx with ⟨htI, rfl⟩ | ⟨htI, rfl⟩
        · exact dynBPrng2_wOpSamp_le P.C P.K P.Dh P.encPt P.encT P.decT P.lam t htI
        · exact dynBPrng3_wOpSamp_le P.C P.K P.Dh P.encPt P.encT P.decT P.lam t htI))
      (dynBPrng_phase_qGame_le (qep := qep) (q := q) P tL t)
      (fun idA idB => by
        rcases hidx with ⟨htI, rfl⟩ | ⟨htI, rfl⟩
        · exact dynBPrng2_natCodecHolesRB hWin hℓ hq32 hW hLaw hPtF P.C P.K idA idB P.Dh P.encPt P.encT P.decT P.lam t htI
        · exact dynBPrng3_natCodecHolesRB hWin hℓ hq32 hW hLaw hPtF P.C P.K idA idB P.Dh P.encPt P.encT P.decT P.lam t htI)
      (fun idA idB X hX => by
        rcases hidx with ⟨htI, rfl⟩ | ⟨htI, rfl⟩
        · exact dynBPrng2_eval_qOut P.C P.K idA idB P.Dh P.encPt P.encT P.decT P.lam t htI X hX
        · exact dynBPrng3_eval_qOut P.C P.K idA idB P.Dh P.encPt P.encT P.decT P.lam t htI X hX)
      (dynBPrng_tightExtra hWin hℓ hq32 hW hLaw hPtF P.C P.K P.Dh P.encPt P.encT P.decT P.lam tL t ht hsh)
  · exact mkCka _ (dynBCkaU_codeCaps hWin hℓ hW hPt512 P.C P.K P.Dh P.encPt P.encT P.decT P.lam tL htL par)
      (by unfold dynBCkaU; exact redOps_dynFig8SingleRed (v1SessionRedsHaltedClamped_B_cka_u_redOps
        P.C P.K defaultIdKey defaultIdKey P.Dh P.encPt P.encT P.decT P.lam qep q tL par))
      (by unfold dynBCkaU; exact singleRed_re_totalCost_le_20 hw0 P _ (hBnd.2.2.2.2.2.2.2.2.2.2.1 tL htL par).1.1)
      ((liftSessBaseRed_totalQueries _ _ q).le.trans
        (dynBCkaU_wOpSamp_le P.C P.K P.Dh P.encPt P.encT P.decT P.lam tL htL par))
      (dynBCkaU_phase_qGame_le (qep := qep) (q := q) P tL par)
      (dynBCkaU_totalQueries_game_le P.C P.K P.Dh P.encPt P.encT P.decT P.lam tL htL par)
      (fun idA idB => dynBCkaU_natCodecHolesRB hWin hℓ hq32 hW hLaw hPtF P.C P.K idA idB P.Dh P.encPt P.encT P.decT P.lam tL htL par)
      (dynBCkaU_tightExtra hWin hℓ hq32 hW hLaw hPtF P.C P.K P.Dh P.encPt P.encT P.decT P.lam tL par htL)
  · exact mkPrng _ (dynBPrngU_codeCaps hWin hℓ hW hPt512 P.C P.K P.Dh P.encPt P.encT P.decT P.lam tL htL par t ht)
      (by unfold dynBPrngU; exact redOps_dynFig8SingleRed (v1SessionRedsHaltedClamped_B_prng_u_redOps
        P.C P.K defaultIdKey defaultIdKey P.Dh P.encPt P.encT P.decT P.lam qep q tL par t))
      (by unfold dynBPrngU; exact singleRed_re_totalCost_le_20 hw0 P _ ((hBnd.2.2.2.2.2.2.2.2.2.2.1 tL htL par).2 t ht).1.1)
      ((liftSessBaseRed_totalQueries _ _ q).le.trans
        (dynBPrngU_wOpSamp_le P.C P.K P.Dh P.encPt P.encT P.decT P.lam tL htL par t ht))
      (dynBPrngU_phase_qGame_le (qep := qep) (q := q) P tL par t)
      (fun idA idB => dynBPrngU_natCodecHolesRB hWin hℓ hq32 hW hLaw hPtF P.C P.K idA idB P.Dh P.encPt P.encT P.decT P.lam tL htL par t ht)
      (fun idA idB X hX => dynBPrngU_eval_qOut P.C P.K idA idB P.Dh P.encPt P.encT P.decT P.lam tL htL par t ht X hX)
      (dynBPrngU_tightExtra hWin hℓ hq32 hW hLaw hPtF P.C P.K P.Dh P.encPt P.encT P.decT P.lam tL par t htL ht)

private theorem s3_fs (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hPrim : primImpl = P.impl) :
    let hw0 := pos_of_ramWordWindow hWin
    let bP := fun pq => BankedSessionSpecs.sessAllPrimCap ℓ pq.1
    (∀ (stage la : Bool) j tL t, tL ∈ admissibleLastLeakGuesses 3 (qep + 2) →
      t ∈ Finset.Ico (healEpoch tL) (qep + 3) → j ≤ q →
      F8S3Spec ℓ Pt (FsG Pt ℓ) (sessFsAnsCap ℓ q n_red) (sessQueryMaxFs ℓ n_red) w n_red qep q (fsQ q)
        (sessPhaseTimeK 930 ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red) primImpl
        (s3T (n_red := n_red) (q := q) hWin P _ (qcFs P hw0 n_red q)
          (dynFig8RedFSAuth (Pt := Pt) ℓ P.C P.Dh P.encPt P.encT P.lam qep q stage la j tL t))
        (sessFsQPred ℓ n_red) bP) ∧
    (∀ i < qep + 2, F8S3Spec ℓ Pt (FsG Pt ℓ) (sessFsAnsCap ℓ q n_red) (sessQueryMaxFs ℓ n_red)
      w n_red qep q (fsQ q) (sessPhaseTimeK 930 ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red) primImpl
      (s3T (n_red := n_red) (q := q) hWin P _ (qcFs P hw0 n_red q)
        (dynFig8RedFSPriv (Pt := Pt) ℓ P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q i))
      (sessFsQPred ℓ n_red) bP) ∧
    (∀ i < qep + 2, F8S3Spec ℓ Pt (FsG Pt ℓ) (sessFsAnsCap ℓ q n_red) (sessQueryMaxFs ℓ n_red)
      w n_red qep q (fsQ q) (sessPhaseTimeK 930 ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red) primImpl
      (s3T (n_red := n_red) (q := q) hWin P _ (qcFs P hw0 n_red q)
        (dynFig8RedFSPrivCoin (Pt := Pt) ℓ P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q i))
      (sessFsQPred ℓ n_red) bP) := by
  have hw0 := pos_of_ramWordWindow hWin; obtain ⟨hPt512, hPt⟩ := ptBitsOf_spec hPtF
  have hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := fun p => (hPt p).le.trans hPt512
  have hSem := fun idA idB => dynFig8_semanticQOut_clamped (ℓ := ℓ) (C := P.C) (K := P.K) (Dh := P.Dh)
    (encPt := P.encPt) (encT := P.encT) (decT := P.decT) (lam := P.lam) (qep := qep) (q := q) n_red idA idB
  have mkFs := fun (R₀ : f8Red P (fig8SmCodec ℓ Pt) (fsaeadHeaderIface ℓ Pt)) hCaps hOps hNC hPL hQP hNat hEval hT =>
    let pkg := fsTargetPkg (fig8SmCodec ℓ Pt) hWin hLaw hPtF hℓ hq32 hW P R₀ hOps
      (fun pq => BankedSessionSpecs.sessAllPrimCap ℓ pq.1) (sessFsAnsCap ℓ q n_red)
      (fun g₀ _ => by cases g₀ <;> exact le_rfl) hNC
    fig8_of_dynTightExtra (qep := qep) (qOut := fsQ q)
      (tBound := sessPhaseTimeK 930 ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red) hWin hLaw hPtF hℓ
      hW P (fsaeadHeaderWireBij ℓ Pt) _ _ (sessFsAnsCap ℓ q n_red) (sessQueryMaxFs ℓ n_red)
      (sessFsQPred ℓ n_red) (Fig8DynTightOutAndQDomDefs.sessFsQPred ℓ n_red)
      (fun t h => by rcases t with ((((_ | _) | _) | _) | _) | _ <;> exact h) primImpl le_rfl R₀
      hOps (sessFsAnsCap_pos ℓ q n_red) pkg hCaps
      (compileDynFig8Red_time_le_sessPhaseTimeK (kSlope := 930) (cMul := 480) (cAdd := 1000) hWin hℓ
        hq32 P (fsaeadHeaderIface ℓ Pt) _ R₀ (by decide) (by decide)
        (by dsimp only [dynFig8XS, fig8XS]; omega) (by decide) hPL)
      hQP hNat hT
      (fun _ _ => clamped_fs_hQOutSem_core (fig8SmCodec ℓ Pt) Fig8RMatch
        (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n_red q)
        (fun t r p hp hm hbnd => (fig8RMatch_pair_encode_and_len hLaw t r p hp hm hbnd).2)
        hWin P hPrim (fun pq => sessAllPrimCap_le_sessOpAnsCap ℓ pq.1) R₀ hOps pkg trivial _
        (fig8StepTD ℓ w n_red) (dynFig8FB ℓ n_red) (dynFig8HB ℓ n_red) dynFig8Dst (dynFig8XI ℓ q)
        (dynFig8XS ℓ n_red q) dynFig8XF (fig8Delta ℓ w n_red q) (dynFig8SmCodecCode_tD hw0 _ _) (fig8QinOf Pt ℓ w n_red)
        (sessFig8QPred ℓ n_red) (fun _ ht => sessFig8QPred_to_fig8QinOf hWin ht)
        (fig8QinOf_hQin (Pt := Pt) (ℓ := ℓ) (w := w) (n := n_red)) _
        (compileDynFig8Red_eq_reSamp hw0 P (fsaeadHeaderIface ℓ Pt) _ R₀) hNat
        (fig8_desSer3_of (n := n_red) (qep := qep) (q := q) (xS := dynFig8XS ℓ n_red q)
          hWin hPtF hℓ hW P (fsaeadHeaderWireBij ℓ Pt) _ _ R₀) hEval)
  refine ⟨fun stage la j tL t htL ht hj_le => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · have hj : j < q + 1 := Nat.lt_succ_of_le hj_le
    exact mkFs _ (dynFig8RedFSAuth_codeCaps hWin hℓ hW hPt512 P.C P.K P.Dh P.encPt P.encT P.decT P.lam stage la j hj tL htL t ht _)
      (elimDynRed_redOps_of_inst P
        (dynFig8RedFSAuthExt_inst (Pt := Pt) ℓ P.C P.Dh P.encPt P.encT P.lam P.K defaultIdKey defaultIdKey P.decT qep q stage la j tL t)
        (clamped_fig8_redFSAuth_redOps ℓ P.C P.K defaultIdKey defaultIdKey P.Dh P.encPt P.encT P.decT P.lam qep q stage la j tL t))
      (redLoopQueriesIn_isNonChalTag
        (fun g hg => by rcases g with _ | (_ | _) <;> [exact trivial; exact trivial; exact hg rfl])
        (dynFig8RedFSAuth_re_loopQueriesIn (ℓ := ℓ) P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q stage la j tL t (f8ReFn P _ hw0)))
      (dynFig8RedFSAuth_lifted_phaseLe hw0 P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q stage la j tL t htL)
      (dynFig8RedFSAuth_queryPkg hw0 P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q stage la j hj tL htL t ht)
      (fun idA idB => dynRedFSAuth_natCodecHolesRB hWin hℓ hq32 hW hLaw hPtF P.C P.K idA idB P.Dh P.encPt P.encT P.decT P.lam tL htL t ht j hj stage la)
      (fun idA idB X hX => (hSem idA idB).redFSAuth tL htL t ht j hj stage la X (isQueryBoundP_to_f8Class hX))
      (fun idA idB => dynRedFSAuth_tightExtra hWin hℓ hq32 hW hLaw hPtLe P.C P.K idA idB P.Dh P.encPt P.encT P.decT P.lam stage la j tL t htL ht hj)
  · exact mkFs _ (dynFig8RedFSPriv_codeCaps hWin hℓ hW hPt512 P.C P.K P.Dh P.encPt P.encT P.decT P.lam i hi _)
      (dynFig8RedFSPriv_redOps ℓ P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q i)
      (redLoopQueriesIn_isNonChalTag
        (fun g hg => by rcases g with _ | (_ | _) <;> [exact trivial; exact trivial; exact hg rfl])
        (dynFig8RedFSPriv_re_loopQueriesIn (ℓ := ℓ) P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q i (f8ReFn P _ hw0)))
      ((dynFig8RedFSPriv_lifted_phaseLe hw0 P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q i (Nat.lt_succ_of_lt hi)).mono (by omega))
      (dynFig8RedFSPriv_queryPkg hw0 P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q i hi)
      (fun idA idB => dynRedFSPriv_natCodecHolesRB hWin hℓ hq32 hW hLaw hPtF P.C P.K idA idB P.Dh P.encPt P.encT P.decT P.lam i hi)
      (fun idA idB X hX => (hSem idA idB).redFSPriv i hi X (isQueryBoundP_to_f8Class hX))
      (fun idA idB => by unfold dynFig8RedFSPriv; exact dynRedFSPriv_tightExtra hWin hℓ hq32 hW hLaw hPtLe P.C P.K idA idB P.Dh P.encPt P.encT P.decT P.lam i hi)
  · exact mkFs _ (dynFig8RedFSPrivCoin_codeCaps hWin hℓ hW hPt512 P.C P.K P.Dh P.encPt P.encT P.decT P.lam i hi _)
      (dynFig8RedFSPrivCoin_redOps ℓ P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q i)
      (redLoopQueriesIn_isNonChalTag
        (fun g hg => by rcases g with _ | (_ | _) <;> [exact trivial; exact trivial; exact hg rfl])
        (dynFig8RedFSPrivCoin_re_loopQueriesIn (ℓ := ℓ) P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q i (f8ReFn P _ hw0)))
      ((dynFig8RedFSPrivCoin_lifted_phaseLe hw0 P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q i (Nat.lt_succ_of_lt hi)).mono (by omega))
      (dynFig8RedFSPrivCoin_queryPkg hw0 P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q i hi)
      (fun idA idB => dynRedFSPrivCoin_natCodecHolesRB hWin hℓ hq32 hW hLaw hPtF P.C P.K idA idB P.Dh P.encPt P.encT P.decT P.lam i hi)
      (fun idA idB X hX => (hSem idA idB).redFSPrivCoin i hi X (isQueryBoundP_to_f8Class hX))
      (fun idA idB => by unfold dynFig8RedFSPrivCoin; exact dynRedFSPrivCoin_tightExtra hWin hℓ hq32 hW hLaw hPtLe P.C P.K idA idB P.Dh P.encPt P.encT P.decT P.lam i hi)

end FinalHelpers

public section

/-- **All `10 / 10` Slice `s3` (`#40–#49`) unconditional `SessionFig8PhaseSpecs`** on
`(dynSessionRAMRedsTight …).fig8`. -/
theorem dynSessionRAMRedsTight_fig8_phaseSpecs {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp}
    (hPrim : primImpl = (SessPrimArgs.mk C K Dh encPt encT decT lam).impl := by rfl)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam :=
      dynHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n_red qep q)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) :=
      dynHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n_red qep q) :
    let D := dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
      n_red qep q hop2PrgParams hop2PrfParams (dynFig8XS ℓ n_red q)
    SessionFig8PhaseSpecs ℓ Pt w n_red qep q primImpl D.fig8
      (fun pq => BankedSessionSpecs.sessAllPrimCap ℓ pq.1) := by
  intro D; let P : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, lam⟩
  have hw0 := pos_of_ramWordWindow hWin; obtain ⟨hPt512, _⟩ := ptBitsOf_spec hPtF
  have hFlds := dynFig8_fields_eq P hw0 n_red qep q hop2PrgParams hop2PrfParams (dynFig8XS ℓ n_red q)
  obtain ⟨hCA, hPA, hCP, hCPU, hPP⟩ := s3_cka_prng (n_red := n_red) (qep := qep) (q := q)
    hWin hℓ hW hLaw hPtF P hq32 hPrim
  obtain ⟨hFA, hFP, hFPC⟩ := s3_fs (n_red := n_red) (qep := qep) (q := q)
    hWin hℓ hW hLaw hPtF P hq32 hPrim
  have mkF8 := fun (R₀ : f8Red P (fig8SmCodec ℓ Pt) (fig8SmIface ℓ Pt)) hCaps hOps hNC hPL hQP hQGL hNat hT =>
    let hPF := compileDynFig8Red_progs_eq_xS (n := n_red) (q := q) P (fig8SmIface ℓ Pt) hw0
      (qcF8 P hw0 n_red q) R₀ (fig8XSTight ℓ n_red q) (dynFig8XS ℓ n_red q)
    fig8_of_dynTightExtra (qep := qep) (qOut := q)
      (tBound := sessPhaseTimeK 700 ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red) hWin hLaw hPtF hℓ
      hW P (fig8SmWireBij ℓ Pt) _ _ (sessFig8AnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      (sessFig8QPred ℓ n_red) (Fig8DynTightOutAndQDomDefs.sessFig8QPred ℓ n_red)
      (fun t h => by rcases t with (((_ | _) | _) | _) | _ <;> exact h) primImpl
      (fig8XSTight_le_dynFig8XS ℓ n_red q) R₀ hOps (sessFig8AnsCap_pos ℓ q n_red)
      (f8TargetPkg hWin hLaw hPtF hℓ hq32 hW P R₀ hOps _ _
        (fun g₀ _ => by cases g₀ <;> exact le_rfl) hNC) hCaps
      (compileDynFig8Red_time_le_sessPhaseTimeK (kSlope := 700) (cMul := 20) (cAdd := 260) hWin hℓ
        hq32 P (fig8SmIface ℓ Pt) _ R₀ (by decide) (by decide) (by dsimp only [fig8XSTight]; omega)
        le_rfl hPL)
      hQP hNat hT (mkQOut_of_qGame ⟨hPF.1, hPF.2 (fig8XSTight_le_dynFig8XS ℓ n_red q)⟩ hQGL)
  refine
    { challSim := by
        rw [hFlds.1]
        exact mkF8 _ (dynFig8ChallSim_codeCaps hWin hℓ hW hPt512 C K Dh encPt encT decT lam _)
          (dynFig8ChallSim_redOps ℓ C K Dh encPt encT decT lam qep q)
          (redLoopQueriesIn_isNonChalTag
            (fun g hg => by rcases g with _ | (_ | _) <;> [exact trivial; exact trivial; exact hg rfl])
            (dynFig8ChallSim_re_loopQueriesIn (ℓ := ℓ) P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q (f8ReFn P _ hw0)))
          (dynFig8ChallSim_lifted_phaseLe hw0 C K Dh encPt encT decT lam qep q)
          (dynFig8ChallSim_queryPkg hw0 C K Dh encPt encT decT lam qep q)
          (by unfold dynFig8ChallSim
              exact dynSinglePair_qGame_total_le_q hw0 P q
                (dynSinglePair_challSim (ℓ := ℓ) C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q)
                (by rw [v1SessionRedsHaltedClamped_eq]; unfold clampSessionCostedReductionFamily
                    split_ifs <;> rw [v1SessionRedsHaltedRaw_eq] <;>
                      dsimp only [clampSessionCostedReductions, clampFig8CostedReds, fig8RedsInst] <;>
                      exact compileSmAtomic_totalQueries_le P _ _ (by rw [CryptoGames.SM.challSimProg_totalQueries])))
          (fun idA idB => dynChallSim_natCodecHolesRB_tight hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT lam)
          (fun idA idB => dynChallSim_tightExtra hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT lam)
      privRedB := fun i hi => by
        rw [hFlds.2.1 i]
        exact mkF8 _ (dynFig8PrivRedB_codeCaps hWin hℓ hW hPt512 C K Dh encPt encT decT lam i hi _)
          (dynFig8PrivRedB_redOps ℓ C K Dh encPt encT decT lam qep q i)
          (redLoopQueriesIn_isNonChalTag
            (fun g hg => by rcases g with _ | (_ | _) <;> [exact trivial; exact trivial; exact hg rfl])
            (dynFig8PrivRedB_re_loopQueriesIn (ℓ := ℓ) P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q i (f8ReFn P _ hw0)))
          (dynFig8PrivRedB_lifted_phaseLe hw0 C K Dh encPt encT decT lam qep q i (Nat.lt_succ_of_lt hi))
          (dynFig8PrivRedB_queryPkg hw0 C K Dh encPt encT decT lam qep q i hi)
          (by unfold dynFig8PrivRedB
              exact dynSinglePair_qGame_total_le_q hw0 P q
                (dynSinglePair_privRedB (ℓ := ℓ) C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q i)
                (by rw [v1SessionRedsHaltedClamped_eq]; unfold clampSessionCostedReductionFamily; split_ifs
                    · rw [v1SessionRedsHaltedRaw_eq]
                      exact compileSmAtomic_totalQueries_le P _ _ (by rw [CryptoGames.SM.privRedBProg_totalQueries])
                    · rw [v1SessionRedsHaltedRaw_eq]
                      dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]; split_ifs
                      · exact compileSmAtomic_totalQueries_le P _ _ (by rw [CryptoGames.SM.privRedBProg_totalQueries])
                      · simp [dummyFig8SmRed, CostedReduction.totalQueries, Comp.queries]))
          (fun idA idB => dynPrivRedB_natCodecHolesRB_tight hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT lam i hi)
          (fun idA idB => dynPrivRedB_tightExtra hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT lam i hi)
      redCKAAuth := fun tL htL => by rw [hFlds.2.2.1 tL]; exact hCA tL htL
      redPRNGAuth := fun tL t htL ht => by rw [hFlds.2.2.2.1 tL t]; exact hPA tL t htL ht
      redFSAuth := fun stage la j tL t htL ht hj => by
        rw [hFlds.2.2.2.2.1 stage la j tL t]; exact hFA stage la j tL t htL ht hj
      redCKAPriv := fun tL i hi htL => by rw [hFlds.2.2.2.2.2.1 tL i]; exact hCP tL i hi htL
      redCKAPrivU := fun tL i hi htL => by rw [hFlds.2.2.2.2.2.2.1 tL i]; exact hCPU tL i hi htL
      redPRNGPriv := fun tL i hi htL => by rw [hFlds.2.2.2.2.2.2.2.1 tL i]; exact hPP tL i hi htL
      redFSPriv := fun i hi => by rw [hFlds.2.2.2.2.2.2.2.2.1 i]; exact hFP i hi
      redFSPrivCoin := fun i hi => by rw [hFlds.2.2.2.2.2.2.2.2.2 i]; exact hFPC i hi }

/-- Unconditional `0`-`hTight` `#53–#59` outer-`DeliverForge` `SessAdv1Spec` closer. -/
theorem dynOuterDF_phaseSpecs_closed {ℓ w n_red qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp}
    (hPrim : primImpl = (SessPrimArgs.mk C K Dh encPt encT decT lam).impl)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam :=
      dynHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n_red qep q)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) :=
      dynHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n_red qep q)
    (xSFig8 : ℕ := dynFig8XS ℓ n_red q) :
    DynOuterDFPhaseSpecs ℓ w n_red qep q Pt hWin C K Dh encPt encT decT lam primImpl
      hop2PrgParams hop2PrfParams xSFig8 := by
  let P : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, lam⟩
  have hw0 := pos_of_ramWordWindow hWin; obtain ⟨hPt512, _⟩ := ptBitsOf_spec hPtF
  have hBnd := v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh
    encPt encT decT lam qep q
  have hFlds := dynOuterDF_fields_eq P hw0 n_red qep q hop2PrgParams hop2PrfParams xSFig8
  obtain ⟨hBC, hBP, hBCU, hBPU⟩ := s4_cka_prng (n_red := n_red) (qep := qep) (q := q)
    hWin hℓ hW hLaw hPtF P hq32 hPrim
  have mkFs := fun (R₀ : f8Red P (fig8SmCodecDF ℓ Pt) (fsaeadHeaderIface ℓ Pt)) hCaps hOps hNC hCQ hQP hQG hNat
      (hEval : ∀ idA idB (X : OracleComp (unifSpec + Fig8DFG Pt ℓ) Bool),
        IsQueryBoundP X (fun qy => qy.isRight = true) q →
        IsQueryBoundP ((fig8ToSessOps P.K P.decT R₀).eval (fun _ => X) ((idA, idB), ()))
          (fun qy => qy.isRight = true) (fsQ q)) hT =>
    let pkg := fsTargetPkg (fig8SmCodecDF ℓ Pt) hWin hLaw hPtF hℓ hq32 hW P R₀ hOps
      (fun pq => SessionAllPrimCap.sessAllPrimCap ℓ pq.1) (sessFsAnsCap ℓ q n_red)
      (fun g₀ _ => by cases g₀ <;> exact le_rfl) hNC
    outerDF_of_dynTightExtra (qep := qep) (qOut := fsQ q) hWin hLaw hPtF hℓ hW P
      (fsaeadHeaderWireBij ℓ Pt) _ _ (sessFsAnsCap ℓ q n_red) (sessQueryMaxFs ℓ n_red)
      (sessFsQPred ℓ n_red) primImpl le_rfl R₀ hOps (sessFsAnsCap_pos ℓ q n_red) pkg hCaps
      (outerDF_time_sum_le_sessPhaseTimeStd (n_red := n_red) (qep := qep) (q := q) hw0 hℓ P
        (fsaeadHeaderIface ℓ Pt) _ R₀ (Or.inr hCQ))
      hQP hQG hNat hT
      (fun _ _ => clamped_fs_hQOutSem_core (fig8SmCodecDF ℓ Pt) Fig8DFRMatch
        (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n_red q)
        (fun t r p hp hm hbnd => (outerDFRMatch_pair_encode_and_len hLaw t r p hp hm hbnd).2)
        hWin P hPrim (fun pq => sessAllPrimCap_le_opCap ℓ pq.1) R₀ hOps pkg trivial _
        (outerDFTD ℓ n_red) (outerFB ℓ n_red) (outerHB ℓ n_red) outerDst (outerDFXI ℓ q)
        (outerDFXS ℓ n_red q) outerDFXF (outerDFDelta ℓ n_red q) (dynFig8SmDFCodecCode_tD hw0 _ _) (outerDFQinOf Pt ℓ w n_red)
        (sessFig8DFQPred ℓ n_red) (fun _ ht => sessFig8DFQPred_to_outerDFQinOf hWin ht)
        (outerDFQinOf_hQin (Pt := Pt) (ℓ := ℓ) (w := w) (n := n_red)) _
        (compileDynOuterDFRed_eq_reSamp hw0 P (fsaeadHeaderIface ℓ Pt) _ R₀) hNat
        (outerDF_desSer3_of (n := n_red) (qep := qep) (q := q) (xS := outerDFXS ℓ n_red q)
          hWin hPtF hℓ hW P (fsaeadHeaderWireBij ℓ Pt) _ _ R₀)
        hEval)
  refine
    { challSimDF := by
        intro D; rw [hFlds.1]
        have hPF := compileDynOuterDFRedAtXS_progs_eq (n := n_red) (q := q) P (fig8SmIfaceDF ℓ Pt)
          hw0 (qcDF P hw0 n_red q) (outerDFXSTight ℓ n_red q)
          (dynChallSimDF (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q)
        obtain ⟨hGI, hGS, hGF⟩ := reSamp_liftFig8_phase_queries_wGame (W := Fig8DFG Pt ℓ) (C := C)
          (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
          (I := fig8SmIfaceDF ℓ Pt) hw0 (dynChallSimDF (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q)
        have hOps : RedOps (fun o => fig8UnliftedOpB o = true)
            (dynChallSimDF (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q) := by
          unfold dynChallSimDF; exact redOps_dynFig8SingleRed (v1SessionRedsHaltedClamped_challSimDF_redOps
            C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q)
        have hNC := redLoopQueriesIn_isNonChalTag
          (fun g hg => by rcases g with _ | (_ | _) <;> [exact trivial; exact trivial; exact hg rfl])
          (dynChallSimDF_re_loopQueriesIn C K Dh encPt encT decT lam qep q (f8ReFn P _ hw0))
        have hQG := dynChallSimDF_phase_qGame_zero_one (qep := qep) (q := q) P
        exact outerDF_of_dynTightExtra (qep := qep) (qOut := q) hWin hLaw hPtF hℓ hW P
          (fig8SmDFWireBij ℓ Pt) _ _ (sessFig8DFAnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
          (sessFig8DFQPred ℓ n_red) primImpl (outerDFXSTight_le_outerDFXS ℓ n_red q) _ hOps
          (sessFig8DFAnsCap_pos ℓ q n_red)
          (dfTargetPkg hWin hLaw hPtF hℓ hq32 hW P _ hOps _ _
            (fun g₀ _ => by cases g₀ <;> exact le_rfl) hNC)
          (dynChallSimDF_codeCaps hWin hℓ hW hPt512 C K Dh encPt encT decT lam)
          (outerDF_tight_time_sum_le_sessPhaseTimeK_700 hw0 hℓ P (fig8SmIfaceDF ℓ Pt) _ _
            (by unfold dynChallSimDF; exact singleRed_re_totalCost_le_20 hw0 P _ hBnd.2.2.2.2.2.2.2.1.1))
          ((liftSessBaseRed_totalQueries _ _ q).le.trans
            (dynChallSimDF_wOpSamp_le C K Dh encPt encT decT lam))
          ⟨by rw [hQG.1]; decide, hQG.2.1.trans (by decide), by rw [hQG.2.2]; decide⟩
          (dynChallSimDF_natCodecHolesRB_tight hWin hℓ hq32 hW hLaw hPtF P)
          (dynChallSimDF_tightExtra hWin C K Dh encPt encT decT lam)
          (mkQOut_of_qGame ⟨hPF.1, hPF.2 (outerDFXSTight_le_outerDFXS ℓ n_red q)⟩
            (by dsimp only [f8QSpec]; rw [hGI, hGS, hGF]
                exact dynChallSimDF_totalQueries_game_le C K Dh encPt encT decT lam))
      B_cka := fun tL t ht hsh => by intro D; rw [hFlds.2.1 tL t]; exact hBC tL t ht hsh
      B_prng := fun tL t ht hsh => by intro D; rw [hFlds.2.2.1 tL t]; exact hBP tL t ht hsh
      B_fs := fun stage la j tL t hj ht hsh => by
        intro D; rw [hFlds.2.2.2.1 stage la j tL t]; have hidx := dfBankIdx_of_lt ht hsh
        exact mkFs _ (dynBFs_codeCaps hWin hℓ hW hPt512 C K Dh encPt encT decT lam stage la j hj tL t hidx)
          (elimDynRed_redOps_of_inst P
            (dynBFsExt_inst (Pt := Pt) ℓ C Dh encPt encT lam K defaultIdKey defaultIdKey decT qep q stage la j tL t)
            (v1SessionRedsHaltedClamped_B_fs_redOps C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q stage la j tL t))
          (redLoopQueriesIn_isNonChalTag
            (fun g hg => by rcases g with _ | (_ | _) <;> [exact trivial; exact trivial; exact hg rfl])
            (dynBFs_re_loopQueriesIn (ℓ := ℓ) C K Dh encPt encT decT lam qep q stage la j tL t (f8ReFn P _ hw0)))
          (dynBFs_re_totalCost_quad_le hw0 hq32 P stage la j hj tL t hidx)
          ((liftSessBaseRed_totalQueries _ _ q).le.trans (by
            rcases hidx with ⟨htI, rfl⟩ | ⟨htI, rfl⟩
            · exact dynBFs2_wOpSamp_le C K defaultIdKey defaultIdKey Dh encPt encT decT lam t htI j hj stage la
            · exact dynBFs3_wOpSamp_le C K defaultIdKey defaultIdKey Dh encPt encT decT lam t htI j hj stage la))
          (dynBFs_phase_qGame_le (qep := qep) (q := q) P stage la j hj tL t hidx)
          (fun idA idB => by
            rcases hidx with ⟨htI, rfl⟩ | ⟨htI, rfl⟩
            · exact dynBFs2_natCodecHolesRB hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT lam t htI j hj stage la
            · exact dynBFs3_natCodecHolesRB hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT lam t htI j hj stage la)
          (fun idA idB X hX => by
            rcases hidx with ⟨htI, rfl⟩ | ⟨htI, rfl⟩
            · exact (dynBFs2_eval_isQueryBoundP_fsQ C K idA idB Dh encPt encT decT lam t htI j hj stage la X hX).2
            · exact (dynBFs3_eval_isQueryBoundP_fsQ C K idA idB Dh encPt encT decT lam t htI j hj stage la X hX).2)
          (dynBFs_tightExtra hWin hℓ hq32 hW hLaw hPtF C K Dh encPt encT decT lam stage la j tL t hj ht hsh)
      B_cka_u := fun tL par htL => by intro D; rw [hFlds.2.2.2.2.1 tL par]; exact hBCU tL par htL
      B_prng_u := fun tL par t htL ht => by intro D; rw [hFlds.2.2.2.2.2.1 tL par t]; exact hBPU tL par t htL ht
      B_fs_u := fun stage la j tL par t htL ht hj => by
        intro D; rw [hFlds.2.2.2.2.2.2 stage la j tL par t]
        exact mkFs _ (dynBFsU_codeCaps hWin hℓ hW hPt512 C K Dh encPt encT decT lam stage la j hj tL htL par t ht)
          (elimDynRed_redOps_of_inst P
            (dynBFsUExt_inst (Pt := Pt) ℓ C Dh encPt encT lam K defaultIdKey defaultIdKey decT qep q stage la j tL par t)
            (v1SessionRedsHaltedClamped_B_fs_u_redOps C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q stage la j tL par t))
          (redLoopQueriesIn_isNonChalTag
            (fun g hg => by rcases g with _ | (_ | _) <;> [exact trivial; exact trivial; exact hg rfl])
            (dynBFsU_re_loopQueriesIn (ℓ := ℓ) C K Dh encPt encT decT lam qep q stage la j tL par t (f8ReFn P _ hw0)))
          (dynBFsU_re_totalCost_quad_le hw0 hq32 P tL htL par t ht j hj stage la)
          ((liftSessBaseRed_totalQueries _ _ q).le.trans
            (dynBFsU_wOpSamp_le C K defaultIdKey defaultIdKey Dh encPt encT decT lam tL htL par t ht j hj stage la))
          (dynBFsU_phase_qGame_le (qep := qep) (q := q) P tL htL par t ht j hj stage la)
          (fun idA idB => dynBFsU_natCodecHolesRB hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT lam tL htL par t ht j hj stage la)
          (fun idA idB X hX => (dynBFsU_eval_isQueryBoundP_fsQ C K idA idB Dh encPt encT decT lam tL htL par t ht j hj stage la X hX).2)
          (dynBFsU_tightExtra hWin hℓ hq32 hW hLaw hPtF C K Dh encPt encT decT lam stage la j tL par t htL ht hj) }

end

end Computational.Proofs.WordRAM.Session.BankedRegimeS4Close
