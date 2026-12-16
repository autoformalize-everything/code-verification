/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.BankedSessionSpecs -- proof-setup: allow-public-import SessAdv1Spec and sessAllPrimCap appear in exported signatures
public import Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight -- proof-setup: allow-public-import dynSessionRAMRedsTight appears in exported signatures
public import Computational.Proofs.WordRAM.Session.LinkInst -- proof-setup: allow-public-import pos_of_ramWordWindow appears in exported signatures
public import Computational.Proofs.WordRAM.Session.RefuseCorrB0Compile -- proof-setup: allow-public-import SessHonestAns appears in exported signatures
public import Computational.Proofs.WordRAM.Session.SpkCompile -- proof-setup: allow-public-import SessBaseRedParams and SessCoinBaseRedParams appear in exported signatures
public import Computational.Specifications.LibsignalCli.CliBudgets
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.Game.PromotedCostedReds.KemFailBadHalted
import Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedCost
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwd
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorr
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorrCost
import Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto
import Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted
import Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost
import Computational.Proofs.Game.PromotedCostedReds.SimFig8State
import Computational.Proofs.Game.PromotedCostedReds.SimFig8StepCorr
import Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNew
import Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNewCost
import Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSame
import Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSameCost
import Computational.Proofs.Game.PromotedCostedReds.SimFig8StepSend
import Computational.Proofs.Game.PromotedCostedReds.SimFig8WireSnap
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CanonQueries
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.Codec
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.CompGen
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.Touched.MacroWord
import Computational.Proofs.WordRAM.Compile.Touched.Native
import Computational.Proofs.WordRAM.Compile.Touched.NativePhase
import Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Form1.LiftModelCaps
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Native.BitsWr
import Computational.Proofs.WordRAM.Native.Des
import Computational.Proofs.WordRAM.Native.DesCost
import Computational.Proofs.WordRAM.Native.DesFOKN
import Computational.Proofs.WordRAM.Native.DesSlope
import Computational.Proofs.WordRAM.Native.DesTag
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.LeafSpec
import Computational.Proofs.WordRAM.Native.PqAnsBridge
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.RamLib.Spec
import Computational.Proofs.WordRAM.Session.AutoSessBankedCore
import Computational.Proofs.WordRAM.Session.AutoSessBankedStage34
import Computational.Proofs.WordRAM.Session.BankedRegimeS1Core
import Computational.Proofs.WordRAM.Session.BankedSessionCanonQ
import Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ
import Computational.Proofs.WordRAM.Session.DFChalNatInvStep
import Computational.Proofs.WordRAM.Session.DynIdBase
import Computational.Proofs.WordRAM.Session.DynIdsFsSim
import Computational.Proofs.WordRAM.Session.DynIdsTransducers
import Computational.Proofs.WordRAM.Session.DynOuterDFRuntimeSim
import Computational.Proofs.WordRAM.Session.ElimDynTransferBase
import Computational.Proofs.WordRAM.Session.F8ChalNatInvDef
import Computational.Proofs.WordRAM.Session.F8ChalNatInvPres
import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs
import Computational.Proofs.WordRAM.Session.Fig8Compile
import Computational.Proofs.WordRAM.Session.Fig8DynNoChalLoops
import Computational.Proofs.WordRAM.Session.Fig8ExtCode
import Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped
import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs
import Computational.Proofs.WordRAM.Session.Fig8TightCodecs
import Computational.Proofs.WordRAM.Session.Fig8WireBij
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase
import Computational.Proofs.WordRAM.Session.OuterDFNativeKitSpqr
import Computational.Proofs.WordRAM.Session.OuterDFReachWFCodec
import Computational.Proofs.WordRAM.Session.OuterDFReachWFOps
import Computational.Proofs.WordRAM.Session.OuterDFSimBridge
import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOK
import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit
import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift
import Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKBase
import Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerLe
import Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerLePresDF
import Computational.Proofs.WordRAM.Session.OuterDFSimQFitAssemble
import Computational.Proofs.WordRAM.Session.OuterDFSimQPredDF
import Computational.Proofs.WordRAM.Session.OuterDFSimRedOps
import Computational.Proofs.WordRAM.Session.OuterDFSliceInst
import Computational.Proofs.WordRAM.Session.PrependConstIds
import Computational.Proofs.WordRAM.Session.SessOpAnsCap
import Computational.Proofs.WordRAM.Session.SessStaticOKGeneric
import Computational.Proofs.WordRAM.Session.SessionTouchedClose
import Computational.Proofs.WordRAM.Session.SessionTouchedSlices
import Computational.Proofs.WordRAM.Session.SessionTouchedSlices34
import Computational.Proofs.WordRAM.Session.SessionTouchedSlices34Clamp
import Computational.Proofs.WordRAM.Session.SessionTouchedSlices34Fig8
import Computational.Proofs.WordRAM.Session.SessionTouchedSlices34OuterDF
import Computational.Proofs.WordRAM.Session.SessionTouchedSlices34QueryCodes
import Computational.Proofs.WordRAM.Session.SimDelivForgeQPred52
import Computational.Proofs.WordRAM.Session.SimFig8QPred51
import Computational.Proofs.WordRAM.Session.SimFig8QPredSend51
import Computational.Proofs.WordRAM.Session.SimStaticSums
import Computational.Proofs.WordRAM.Session.SpkExtCode
import Computational.Proofs.WordRAM.Session.SpkSessQuery
import Computational.Proofs.WordRAM.Session.WireBijIso

/-!
# Unified Outer-`SessG ℓ` Simulator Slack Closers (`#51` `simFig8` & `#52` `simDeliverForge`)

**Not trusted.** Parameterized banked 3-phase and slack-budget `SessAdv1Spec` engine unifying both
outer `SessG ℓ` simulators (`#51` `simFig8` over `Fig8G Pt ℓ` and `#52` `simDeliverForge` over
`Fig8DFG Pt ℓ`) via `SessPrimArgs`, `OuterSessTargetPkg`, and `outerSess_sim_closed_budget_core`.
-/

set_option autoImplicit false

open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoVerification.E2E (Bytes ratchetCostBudgetN v1SessionRedsHaltedClamped)
open CryptoVerification.E2E.Abstract (sessGameAnsBudget sessionAnsSlack sessionGameAnsBound
  sessionWireMin)
open CryptoVerification.E2E.RAM (Fig8DFG Fig8G PtPrfG SessG SessPrimArgs gameOf sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec OracleRangeCodec RAMMacros
  RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMWidthOK RAMWordWindow
  ShortAnsAt ansBudgetSum ramQueryIOK ramTime ramTime0 ramTimeK stepFuel)
open MainSecurity.RAMBound (nativeWire)
open ReductionDsl (B BV256 BV512 Comp CostedReduction Env Expr GhostStT Iface Ops PK PlainT PtT
  Sig Ty U32 Var atomicSessionOps atomicSig coinOnlyIface e2eSessionCodec extractPtPrfBaseIface
  fig8CtT fig8SmIface fig8SmIfaceDF smQT smQenc smRT)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.BankedRegimeStage34Sess

open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (atomicDraw256 emptyE2EIface
  liftCompEmpty renComp spqrRecvAtomicC spqrSendAtomicC wk1Comp)
open Computational.Proofs.Game.PromotedCostedReds.KemFailBadHalted (honestExchangeFailsPolyC
  honestExchangeFailsPolyC_queries_zero issue1275FixEsPolyC swapChunk64StepC)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit (kemTrackT)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase (dfDrawRcOptC dfDrawRqC
  dfHaltedT dfRecvArgTH dfSendArgTH dfSendStepHaltedC dfStepHaltedC nextKemCandPolyC
  simDeliverForgeFinishHaltedC simDeliverForgeInitHaltedC stepKemFailSendPolyC wkTop1CompH)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedCost
  (simDeliverForgeFinishHaltedC_queries_zero simDeliverForgeInitHaltedC_queries_zero)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwd (dfRecvHookC
  dfRecvHookC_queries)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost (dfStepT
  fwdAnswerC fwdEvalCKSC fwdEvictC fwdHookC fwdOnAcceptC fwdProbeC fwdRecvDispatchC fwdRecvNewC
  fwdRecvSameC fwdResyncC)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorr
  (simDeliverForgeSendCorrSpec)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorrCost (dfCorrStepC
  dfSendCorrStateT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto (candFinishIterC chainSeedIterC
  knownSeedBAtomicFastC knownSeedDecryptAtomicFastC parseRecvAtomicC parseRecvRawAtomicC)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted (callSub2C liftCoinToFig8C
  simFig8HaltedFinishC simFig8HaltedInitC simFig8HaltedRawStepC simFig8HaltedSendHookC
  simFig8HaltedStepSendC simFig8RedProgHalted simFig8RedProgHaltedReal simHaltedStepDispatchC
  simHaltedT stepKemFailSendFig8C)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost (ghostChainT simBaseT simFullT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State (eraseFirstNatC ghostAcceptC
  modifyChainAcceptC)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepCorr (simFig8StepCorrC_queries)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNew (simFig8RecvNewSpec_of_fwd)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNewCost (callSub1C
  recvHookOfBranchesC_queries wkTop1Comp)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSame (simFig8FwdHookSpec
  simFig8RecvSameSpec)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSameCost (onAcceptPureAtomicC
  onAnswerPureAtomicC)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepSend (simSendQueryC
  simSendQueryC_queries)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bool_length encode_unit_length
  lawfulBitCodec_bool)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed WireBij guardQ liftC liftE qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_option_none_len encode_plain_len)
open Computational.Proofs.WordRAM.Compile.CanonQueries (QueryCodeCanonOn WireQDom
  compQFit_of_queriesIn ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso wireQDom_of_compQFit)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps RedOps)
open Computational.Proofs.WordRAM.Compile.Codec (desPrologue)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn QueryCodeOKOn)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (compFitsW_val)
open Computational.Proofs.WordRAM.Compile.CompGen (eq_of_mem_gsupp_ret)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode compilePhase)
open Computational.Proofs.WordRAM.Compile.CompileSim (DesSerOKG compQFit compileRedB
  desSerOKG_of_desSerOK)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (atomicSpqrStateSplitTbl
  atomicSpqrStateSplitTbl_OK atomicSpqrStateSplitTbl_covers_spqrStateSplit)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred Repr ValFitsW gsupp numRegs regHp
  wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (rR)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax InOK InvN LayoutOK fits_mono
  pairLoadCode_exec regC regSt regT regX serPreCode_exec)
open Computational.Proofs.WordRAM.Compile.QueryG (regQ)
open Computational.Proofs.WordRAM.Compile.ReSamp (cost_reSampC queries_reSampC reSampI reSampR
  totalQueries_reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Touched.MacroWord (DesOKT)
open Computational.Proofs.WordRAM.Compile.Touched.Native (DesFOKNT)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (SerNatOKPT)
open Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt (ExtOKCHaltOn)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR atomicSampCodeR_ok35')
open Computational.Proofs.WordRAM.Form1.LiftModelCaps (liftC_queries_wOrig wOrig)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_sessG_domain)
open Computational.Proofs.WordRAM.Link.BankedChainExec (bankSz)
open Computational.Proofs.WordRAM.Link.BankedChainStages (PhaseQSpec StagePhaseQBound primCallWords
  stageQBufOKWhere)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt)
open Computational.Proofs.WordRAM.Native.BitsWr (fits_one)
open Computational.Proofs.WordRAM.Native.Des (ntag)
open Computational.Proofs.WordRAM.Native.DesCost (layK ndesTD)
open Computational.Proofs.WordRAM.Native.DesFOKN (nwP)
open Computational.Proofs.WordRAM.Native.DesTag (TagLay.depth)
open Computational.Proofs.WordRAM.Native.Layout (TagLay tagPay)
open Computational.Proofs.WordRAM.Native.LeafSpec (Frame.size)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (nwRegs_regC_regQ regX_ne_regHp)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl grpCod_adm spqrCod_adm symCod_adm)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf ptBitsOf_spec sLayPt sLayPt_layEnc)
open Computational.Proofs.WordRAM.Native.SessQuerySer (curveOpDomSer_bits grpOpDomSer_bits
  ptDecDomSer_bits ptEncDomSer_bits regQ_ge13 samplePtDomSer_bits spqrFlatOpDomSer_bits
  spqrOpFlat symOpDomSer_bits)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open AutoSessBankedCore (compQFit_true comp_queries_le_add desSerOKG_clamped_rawHalts_wireIso
  ecEq_canonOn_exprOn ecEq_clampOKOn_exprOn ecEq_wCost_of_compXB_div queriesIn_true
  ramPhaseHaltsStepAt_mono_post sessCod_cap_16_le_ndesTD shortAnsNonemptyAt_optRange
  shortAnsNonemptyAt_sum stagePhaseQBound_of_desSerOKG_clamped_wireIso wCost_mono_rem
  wtStageExtra_1024_le_ser_des)
open AutoSessBankedStage34 (compileDynOuterSessRed_r_tStepK dfAnsA₀_to_A_clamp fig8AnsA₀_to_A_clamp
  noChalInLoops_of_loopQueriesIn sessAdv1Spec_congr_R sessAdv1Spec_mono_ansG_in
  sessAllPrimCap_le_sessOpAnsCap sessChalQDomWhere sessOpOfBaseTag_ansB_le shortAnsAt_opCap_nonChal
  stageQBufOKWhere_of_sessChalQDomWhere wFig8Game wFig8Prim wtStage_toQ_le)
open BankedRegimeS1Core (sessGameAnsBudget_le_sessionGameAnsBound spqrChainAddEpochDomSer_bits_32_le)
open BankedSessionCanonQ (dfAnsA₀_eq_on_nonChal dfClampFn dfClampFn_eq_on_nonChal
  dfSessQueryCodeAll_opCap_canonClamp f8SessQueryCodeAll_opCap_canonClamp fig8AnsA₀_eq_on_nonChal
  fig8ClampFn fig8ClampFn_eq_on_nonChal isNonChalTag sessChalQDom)
open BankedSessionPhaseQ (NoChalInLoops QueryCodeClampOKOn primCallWords_le_div wtStageExtra)
open BankedSessionSpecs (SessAdv1Spec sessAllPrimCap sessAdv1Spec_hQOutSem_of_qGame_le
  sessFig8AnsCap sessFig8DFAnsCap sessFig8DFAnsCap_pos sessFig8DFQPred sessFig8QPred
  sessPhaseTimeStd sessRefuseCtCap shortAnsNonemptyAt_sessAllPrimCap)
open DFChalNatInvStep (dfExtra dfExtra_chalNat_init)
open DynIdBase (IdsT PureOpLift appendEnv defaultIdKey dynExtOps dynInTy elimDynComp
  elimDynComp_queries elimDynRed instDynComp instDynComp_liftStaticC instDynComp_queries instDynRed
  liftStaticC noLIdsC pureOpLiftSession queriesIn_elimDynComp ren2 ren3)
open DynIdsFsSim (dfStepHaltedCExt dynSimDeliverForge dynSimDeliverForge_inst
  dynSimDeliverForge_redOps dynSimFig8 dynSimFig8Ext dynSimFig8_inst dynSimFig8_redOps
  evalCKSAtomicCExt knownSeedDecryptAtomicFastCExt recvHookOfBranchesCExt recvNewOfFwdCExt
  recvSameBranchAtomicCExt semFwdAnswerAtomicCExt semFwdHookAtomicCExt semResyncAtomicCExt
  simFig8HaltedRawStepCExt simFig8HaltedSendHookCExt simFig8HaltedStepSendCExt simFig8StepCorrCExt)
open DynIdsTransducers (compileDynOuterSessRed dynSessPhaseCodecCode)
open DynOuterDFRuntimeSim (compQFit_liftSessReC_elimDynComp_iff dynSimDeliverForgeExt_eq_real
  dynSimDeliverForgeRealExt dynSimDeliverForge_outerSessPremises_extra dynSimDeliverForge_sessHonestAns
  dynSimDeliverForge_wOpSamp_le dynSimFig8Ext_eq_real dynSimFig8RealExt
  dynSimFig8_outerSessPremises_extra dynSimFig8_sessHonestAns dynSimFig8_wOpSamp_le
  elimDynRed_phases_size_cost_le_of_noLIds instDynRed_dynSimDeliverForgeRealExt_handle
  instDynRed_dynSimFig8RealExt_handle liftSessReC_renameM noLIds_dynSimDeliverForgeExt
  noLIds_dynSimFig8Ext)
open DynSpkOuterCoinTight (dynSessionRAMRedsTight)
open ElimDynTransferBase (compQFit_renameM_iff)
open F8ChalNatInvDef (DFChalNatInv F8ChalNatInv)
open F8ChalNatInvPres (f8Extra51_hExtraInit f8Extra51_hExtraStep)
open Fig8ChallCodecs (fig8CapNat)
open Fig8Compile (compileRedB_reSampR dropSamplePtC dropSamplePtC_queries isSamplePt
  liftSessBaseRed liftSessBaseRed_totalQueries noSamp noSamplePt_liftC ptStbl reSampEC
  sessBaseIface sessBaseWireBij sessPtIface sessReSampFn sessReSampWireBij withAtomicSmp)
open Fig8DynNoChalLoops (LoopQueriesIn loopQueriesIn_reSampR_liftSessBaseRed_sess
  loopQueriesIn_renameM_iff queriesIn_reSampR_liftSessBaseRed_sess_initFin)
open Fig8ExtCode (fig8DFG_sigma_split fig8G_sigma_split reSampEC_sessBaseExtCodeC_eq reSampQC
  sessBaseExtCodeC sessWireAnsA)
open Fig8LiftCostsClamped (wOpSamp)
open Fig8PhaseCodecs (nativeWire_decodeOut_eq valFitsW_of_natLeavesFit_and_len)
open Fig8TightCodecs (mkSessQueryCodeAll_cap ntag_cost_65)
open Fig8WireBij (fig8SmDFWireBij fig8SmWireBij)
open LinkInst (pos_of_ramWordWindow)
open LinkSlices (fig8AnsCap fig8DFAnsCap sessQueryMaxF8)
open OuterDFNativeKitPhase (leftTagPhaseDesLen nativeRC_reSampR ndesLeftTagCode
  ndesLeftTagCode_length ndesLeftTagLen ndesLeftTag_ok qfree_ndesLeftTagCode rdLeftTagTime
  rdLeftTagTime_le smQTagLay smQTagLay_depth smQTagLay_tagOK smQTagLay_tagW smQTPhaseDesCode
  smQTPhaseDesLen smQT_natLeavesFit smQ_bits_eq smQenc_layEnc_len_le smRTFitsTS smRT_decR
  valFitsW_of_natLeavesFit)
open OuterDFNativeKitSpqr (spqrChainAddEpochDomSer spqrChainAddEpochDomSer_bits)
open OuterDFReachWFCodec (encode_nat_length_le)
open OuterDFReachWFOps (v1SessionRedsHaltedClamped_simFig8_eq)
open OuterDFSimBridge (Q_sess leftTagTD65 liftSessReC liftSessReC_cost_le outerSessTD_covers
  smQTagLay_noList)
open OuterDFSimDFSOK (ramWidthOK_mono_qep)
open OuterDFSimDFSOKInit (DFReach dfReach_valFitsW simDeliverForgeClamped_cost_le)
open OuterDFSimF8SOKBase (F8Reach f8Reach_valFitsW simFig8Clamped_cost_le)
open OuterDFSimHonestSerLe (HonestSerLeF8)
open OuterDFSimHonestSerLePresDF (dfStepHaltedC_honestSerLe)
open OuterDFSimQFitAssemble (simFig8HaltedRawStepC_compQFit)
open OuterDFSimQPredDF (dfStepHaltedC_compQFit_minQep)
open OuterDFSimRedOps (compileExpr_sessSpqrExtCode_ok reSamp_liftSessBaseRed_redOps_spqrSplit
  sessOkOpB sessSpqrExtCode)
open OuterDFSliceInst (fits_fig8AnsCap fits_fig8CapNat fits_fig8DFAnsCap fits_outerPrimCap
  outerDst outerFB outerHB outerSessTD outerSessTS outerSessXF outerSessXI outerSessXS)
open PrependConstIds (dynIdsBitLen encode_idKeyPair_length encode_pair_length)
open RefuseCorrB0Compile (SessHonestAns)
open SessOpAnsCap (dfChalQC_tight dfSessQueryCodeAll_opCap dfSessQueryCodeAll_opCap_ok
  f8ChalQC_tight35 f8SessQueryCodeAll_opCap f8SessQueryCodeAll_opCap_ok fits_sessOpAnsCap
  mkSessQueryCodeAll_opCap sessAnsPred_opCap sessOpAnsCap sessOpOfBaseTag)
open SessStaticOKGeneric (SessStaticOK)
open SessionTouchedClose (compileComp_sessSpqrExtCode_ok35HT nativeRC_finish_touched_lt
  nativeRC_handle_touched_lt nativeRC_init_touched_lt sessionRAMTimeMax_four_mul_lt_bankSize)
open SessionTouchedSlices (RAMPhaseRawHaltsAt desFOKT_of_constZero_desFOKNT desOKT_of_desFOKT
  nativeRC_phases_haltStep_of_raw_halts)
open SessionTouchedSlices34 (phaseDesCode_desOKT)
open SessionTouchedSlices34Clamp (nw_desFOKNT_bs)
open SessionTouchedSlices34Fig8 (Fig8InitDesSpec desSerOKG_nativeRC_finish_34
  desSerOKG_nativeRC_handle_34 desSerOK_nativeRC_init_34 fig8SmSer_bool_serNatOKPT
  fig8SmSer_unit_serNatOKPT inOK_of_len_le_34 shortAnsAt_le_sessWireAnsA)
open SessionTouchedSlices34OuterDF (boolPhaseDesOKT ndesLeftTag_blockTouched smRT_serNatOKPT
  smRT_serNatOKPT_zero)
open SessionTouchedSlices34QueryCodes (dfSessAllExtCodeC_extOKCHaltOn_closed
  f8SessAllExtCodeC_extOKCHaltOn_closed)
open SimDelivForgeQPred52 (dfExtra_chalNat_step dfStepHaltedC_qpred)
open SimFig8QPred51 (simFig8HaltedRawStepC_sessChalQPred)
open SimStaticSums (dynSessionRAMRedsTight_simDeliverForge_static_closed
  dynSessionRAMRedsTight_simFig8_static_closed)
open SpkCompile (SessBaseRedParams SessCoinBaseRedParams)
open SpkExtCode (blockAt_finN_des blockAt_finN_ser blockAt_initN_des blockAt_initN_ser
  blockAt_stepN_des blockAt_stepN_ser keep_regSt nativeRC)
open SpkSessQuery (mkCapTagEntry)
open WireBijIso (WireIso.ofBij)

/-! ## §0. Shared `SessPrimArgs` Abbreviations & Tight `SessG ℓ` Codecs -/

section SharedAbbrevs

variable {ℓ w : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

private abbrev oOps (P : SessPrimArgs ℓ Pt) :=
  atomicSessionOps ℓ Pt P.C P.K P.Dh P.encPt P.encT P.decT P.lam

private abbrev oSL (P : SessPrimArgs ℓ Pt) :=
  pureOpLiftSession ℓ Pt P.C P.K P.Dh P.encPt P.encT P.decT P.lam

private abbrev oBaseI (P : SessPrimArgs ℓ Pt) {ιW : Type} {W : OracleSpec ιW}
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) :=
  sessBaseIface ℓ Pt W P.C P.K P.Dh P.encPt P.encT P.decT P.lam I

private abbrev oReFn [BitCodec Pt] (P : SessPrimArgs ℓ Pt) {ιW : Type} {W : OracleSpec ιW}
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w) :=
  sessReSampFn ℓ Pt W P.C P.K P.Dh P.encPt P.encT P.decT P.lam I w hw0

private abbrev oJRe [BitCodec Pt] (P : SessPrimArgs ℓ Pt) {ιW : Type} {W : OracleSpec ιW}
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w) :=
  reSampI (oBaseI P I) (oReFn P I hw0)

private abbrev oBR [BitCodec Pt] (P : SessPrimArgs ℓ Pt) {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hw0 : 0 < w) (hI : WireBij W I) :=
  sessReSampWireBij ℓ Pt W P.C P.K P.Dh P.encPt P.encT P.decT P.lam I w hw0 hI

private abbrev oE [BitCodec Pt] (P : SessPrimArgs ℓ Pt) (w : ℕ) :=
  sessSpqrExtCode P.C P.K P.Dh P.encPt P.encT P.decT P.lam w (atomicSpqrStateSplitTbl ℓ Pt w)

private abbrev oEC [BitCodec Pt] (P : SessPrimArgs ℓ Pt) {ιW : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hw0 : 0 < w) (qc : QueryCode (oBaseI P I)) :=
  reSampEC (oReFn P I hw0) (sessBaseExtCodeC w hw0 qc)

private abbrev oLiftC [BitCodec Pt] (P : SessPrimArgs ℓ Pt) {ιW : Type} {W : OracleSpec ιW}
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w) {Γ t}
    (c : Comp (oOps P) (withAtomicSmp I) Γ t) :=
  liftSessReC P.C P.K P.Dh P.encPt P.encT P.decT P.lam I hw0 c

private abbrev oRed (P : SessPrimArgs ℓ Pt) {ιW : Type} {W : OracleSpec ιW}
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) :=
  CostedReduction (oOps P) (withAtomicSmp I) (SessG ℓ) (e2eSessionCodec ℓ Pt)
    (dynInTy .unit) .unit .bool .bool

private abbrev oExtRed (P : SessPrimArgs ℓ Pt) {ιW : Type} {W : OracleSpec ιW}
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) :=
  CostedReduction (dynExtOps (oOps P)) (withAtomicSmp I) (SessG ℓ) (e2eSessionCodec ℓ Pt)
    .unit .unit .bool .bool

private noncomputable abbrev oCompile [BitCodec Pt] [Inhabited Pt] (P : SessPrimArgs ℓ Pt)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w) (n q : ℕ)
    (qc : QueryCode (oBaseI P I)) (R : oRed P I) :=
  compileDynOuterSessRed P.C P.K P.Dh P.encPt P.encT P.decT P.lam I w hw0 n q
    (atomicSpqrStateSplitTbl ℓ Pt w) qc R

private abbrev oQC [BitCodec Pt] (P : SessPrimArgs ℓ Pt) {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (hw0 : 0 < w) (chalQC : QueryCode I) :=
  mkSessQueryCodeAll_opCap (C := P.C) (K := P.K) (Dh := P.Dh) (encPt := P.encPt)
    (encT := P.encT) (decT := P.decT) (lam := P.lam) hI w hw0 (sessOpAnsCap ℓ) chalQC

private abbrev oA0 [BitCodec Pt] (P : SessPrimArgs ℓ Pt) {ιW : Type} {W : OracleSpec ιW}
    [OracleRangeCodec W] {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (ansCap : I.Tag → ℕ) : AnsPred (oBaseI P I) :=
  sessAnsPred_opCap (C := P.C) (K := P.K) (Dh := P.Dh) (encPt := P.encPt) (encT := P.encT)
    (decT := P.decT) (lam := P.lam) hI (sessOpAnsCap ℓ)
    (fun g₀ x y => sessWireAnsA (C := P.C) (K := P.K) (Dh := P.Dh) (encPt := P.encPt)
      (encT := P.encT) (decT := P.decT) (lam := P.lam) hI (ansCap g₀) (.inr (.inr g₀)) x y)

private abbrev oChalQPred (P : SessPrimArgs ℓ Pt) {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (hI : WireBij W I) (qPredOut : W.Domain → Prop) :=
  SimFig8QPredSend51.sessChalQPred (C := P.C) (K := P.K) (Dh := P.Dh) (encPt := P.encPt)
    (encT := P.encT) (decT := P.decT) (lam := P.lam) hI qPredOut

end SharedAbbrevs

/-! ## §1. Tight `66`-Slope `SessG ℓ` `DesOKT` & Output Round-Trip -/

private theorem idKey_valFitsW_s4 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (hw64 : 64 ≤ w) (k : IdentityKey) : Fits w (aEnc ℓ Pt .idKey k).length := by
  have hp := encode_idKeyPair_length (k, k); rw [encode_pair_length] at hp; unfold dynIdsBitLen at hp
  have hk256 : (aEnc ℓ Pt .idKey k).length = 256 := by change (BitCodec.encode k).length = 256; omega
  rw [hk256]; exact lt_of_lt_of_le (by decide : 256 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw64)

private theorem dynSessInitDesSpec_dynInUnit {ℓ w FB tD tS : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (hw64 : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (htD : w + 2 ^ 19 ≤ tD) :
    Fig8InitDesSpec ℓ Pt w hw0 (dynSessPhaseCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 FB tD tS)
      (dynInTy .unit) where
  desOKT M p o hb hc :=
    phaseDesCode_desOKT hw0 hPt (dynInTy .unit) rfl M p o hb tD _
      (fun bs ⟨(idA, idB), u⟩ hbs => by
        cases u; subst hbs
        have hlen : (BitCodec.encode ((idA, idB), ())).length = 512 := by
          rw [encode_pair_length, encode_idKeyPair_length, encode_unit_length]; rfl
        refine ⟨(sLayPt_layEnc (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩ ((idA, idB), ())).symm,
          ⟨⟨idKey_valFitsW_s4 hw64 idA, idKey_valFitsW_s4 hw64 idB⟩, trivial⟩, ?_⟩
        rw [hlen]
        have hk : layK (sLayPt ℓ Pt (dynInTy .unit) (adm_noTbl _ rfl)) ≤ 400 := by
          simp [dynInTy, sLayPt, Computational.Proofs.WordRAM.Native.SessLayPt.aFramePt,
            Option.getD, layK, Frame.size]
        dsimp only [ndesTD]; nlinarith)
      (by omega) hc
  enc_len_le := by
    rintro ⟨⟨idA, idB⟩, ⟨⟩⟩
    rw [encode_pair_length, encode_idKeyPair_length, encode_unit_length]; decide

private theorem smQT_phaseDesOKT_tight {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw3 : 3 ≤ w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o HB tD : ℕ) (In : List Bool → (smQT (ℓ := ℓ) (Pt := Pt)).denote → Prop)
    (hIn : ∀ bs v, In bs v →
      ∃ q : (SessG ℓ).Domain, bs = BitCodec.encode q ∧ v = smQenc (ℓ := ℓ) (Pt := Pt) q ∧
        Fits w (bs.length + 4) ∧ 4 + leftTagTD65 (smQTagLay ℓ Pt) w bs.length ≤ tD)
    (hT3 : 3 ≤ tD) (hc : BlockAt p o (smQTPhaseDesCode ℓ Pt w (by omega) o)) :
    DesOKT (spec := spec) w M (aEnc ℓ Pt) p o (smQTPhaseDesLen ℓ Pt w (by omega)) HB tD
      (smQT (ℓ := ℓ) (Pt := Pt)) In := by
  have hw : 0 < w := by omega
  let T := smQTagLay ℓ Pt; let hT := smQTagLay_tagW ℓ Pt w
  have hdep : TagLay.depth T < 2 ^ w := by
    rw [smQTagLay_depth]
    exact lt_of_lt_of_le (by decide : 4 < 2 ^ 3) (Nat.pow_le_pow_right (by decide) hw3)
  have hrest : BlockAt p (o + 3) ([.const regQ 0] ++
      (nwP w regC regQ ++ (ndesLeftTagCode (aEnc ℓ Pt) hw T hT (o + 4 + 8) ++ [.load regX rR]))) := by
    simpa [desPrologue] using hc.right
  have hFOKNT : DesFOKNT (spec := spec) w M (aEnc ℓ Pt) p (o + 4)
      (8 + ndesLeftTagLen (aEnc ℓ Pt) hw T hT + 1) HB regC regQ regT regX (· = regSt)
      (smQT (ℓ := ℓ) (Pt := Pt)) (leftTagTD65 T w) In := by
    refine nw_desFOKNT_bs (ndesLeftTagCode (aEnc ℓ Pt) hw T hT) (ndesLeftTagLen (aEnc ℓ Pt) hw T hT)
      (ndesLeftTagCode_length (aEnc ℓ Pt) hw T hT) (qfree_ndesLeftTagCode (aEnc ℓ Pt) hw T hT)
      (ntag w (aEnc ℓ Pt) hw T hT).alloc
      (fun v => rdLeftTagTime (TagLay.depth T) (T.idx v) + (ntag w (aEnc ℓ Pt) hw T hT).time v)
      hw M p (o + 4) HB regC regQ regT regX (· = regSt) (leftTagTD65 T w) In
      nwRegs_regC_regQ regX_ne_regHp keep_regSt (fun bs v hin hbD => ?_)
      (by simpa [Nat.add_assoc] using hrest.right)
    obtain ⟨q, rfl, rfl, hf, _⟩ := hIn bs v hin
    have hbs := (smQ_bits_eq (Pt := Pt) q).symm
    have hl := smQTagLay_tagOK hPt (smQenc (ℓ := ℓ) (Pt := Pt) q)
    have hv := valFitsW_of_natLeavesFit_and_len _ (adm_noTbl _ rfl) _
      (smQT_natLeavesFit (ℓ := ℓ) (w := w) (Pt := Pt) _)
      (fits_mono (smQenc_layEnc_len_le q) hf)
    refine ⟨_, ?_, hbs ▸ ndesLeftTag_ok hw (aEnc ℓ Pt) M p T hT hdep (o + 4 + 8) _ hl hv hbD,
      hbs ▸ ndesLeftTag_blockTouched hw (aEnc ℓ Pt) M p T hT hdep (o + 4 + 8) _ hl hv hbD⟩
    have hcost := ntag_cost_65 (enc := aEnc ℓ Pt) hw T hT (smQTagLay_noList ℓ Pt)
      (smQenc (ℓ := ℓ) (Pt := Pt) q)
    have hrt := rdLeftTagTime_le (TagLay.depth T) (T.idx (smQenc (ℓ := ℓ) (Pt := Pt) q))
    have hmul : 65 * (tagPay (aEnc ℓ Pt) T (smQenc (ℓ := ℓ) (Pt := Pt) q)).length ≤
        65 * (BitCodec.encode q).length :=
      Nat.mul_le_mul_left 65 (by dsimp only [T]; rw [hbs, List.length_append]; omega)
    unfold leftTagTD65; omega
  simpa only [smQTPhaseDesLen, leftTagPhaseDesLen] using desOKT_of_desFOKT (spec := spec) (T := tD)
    hc.left (desFOKT_of_constZero_desFOKNT (spec := spec) hw hrest.left hFOKNT (by decide)) rfl hT3
    (fun bs v hin => by obtain ⟨_, _, _, _, htD⟩ := hIn bs v hin; dsimp only [T]; omega)

private theorem sessG_sigma_split {ℓ : ℕ} (gq : (SessG ℓ).Domain) (a : (SessG ℓ).Range gq) :
    BitCodec.encode (⟨gq, a⟩ : Σ q', (SessG ℓ).Range q') =
      BitCodec.encode gq ++ (OracleRangeCodec.codec (G := SessG ℓ) gq).encode a := by
  rcases gq with ((((_ | _) | _) | _) | _) <;> rfl

private theorem smRT_outBits_pair_and_len {ℓ qep n : ℕ} {Pt : Type} [BitCodec Pt] (hℓ : ℓ < 10 ^ 6)
    (gq : (SessG ℓ).Domain) (v : (smRT (ℓ := ℓ) (Pt := Pt) GhostStT).denote) (outBits : List Bool)
    (hout : outBits =
      (OracleRangeCodec.codec (G := SessG ℓ) gq).encode ((e2eSessionCodec ℓ Pt).rdec gq v))
    (hvT : smRTFitsTS ℓ Pt (outerSessTS ℓ) gq v) :
    outBits.length ≤ sessionGameAnsBound ℓ qep n ∧
    BitCodec.encode (⟨gq, (gameOf (SessG ℓ)).decR gq outBits⟩ : Σ q', (SessG ℓ).Range q') =
      BitCodec.encode gq ++ outBits ∧
    (gameOf (SessG ℓ)).decR gq outBits = (e2eSessionCodec ℓ Pt).rdec gq v := by
  have hdec : (gameOf (SessG ℓ)).decR gq outBits = (e2eSessionCodec ℓ Pt).rdec gq v :=
    hout ▸ smRT_decR gq v
  refine ⟨?_, by rw [hdec, sessG_sigma_split, ← hout], hdec⟩
  unfold smRTFitsTS outerSessTS at hvT; rw [← hout] at hvT
  have : 2 ^ 32 = 4294967296 := by decide
  have h28 : outBits.length ≤ 2 ^ 28 := by norm_num at *; omega
  unfold sessionGameAnsBound sessionAnsSlack; omega

private theorem smRTFitsTS_encode_rdec_le_budget {ℓ qep w : ℕ} {Pt : Type} [BitCodec Pt]
    (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6) (gq : (SessG ℓ).Domain)
    (v : (smRT (ℓ := ℓ) (Pt := Pt) GhostStT).denote)
    (hFit : ValFitsW w (aEnc ℓ Pt) (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) v)
    (hvT : smRTFitsTS ℓ Pt (outerSessTS ℓ) gq v) :
    ((OracleRangeCodec.codec (G := SessG ℓ) gq).encode
      ((e2eSessionCodec ℓ Pt).rdec gq v)).length ≤ sessGameAnsBudget ℓ qep gq := by
  have h2pow : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
  have hts_len : ((OracleRangeCodec.codec (G := SessG ℓ) gq).encode
      ((e2eSessionCodec ℓ Pt).rdec gq v)).length ≤ 128 * ℓ + 2 ^ 27 := by
    unfold smRTFitsTS outerSessTS at hvT
    have : 2 ^ 32 = 4294967296 := by decide
    have : 2 ^ 27 = 134217728 := by decide
    omega
  rcases v with ⟨v1, v21, v22⟩
  rcases gq with (((_ | _) | _) | _) | _ <;>
    first | exact hts_len | exact hts_len.trans (by dsimp only [sessGameAnsBudget]; omega) |
    (dsimp only [sessGameAnsBudget]; rcases v21 with _ | (⟨⟩ | ⟨ep, idx, m?⟩)
     · change 1 ≤ _; omega
     · change 2 ≤ _; omega
     · obtain ⟨hep, hidx, _⟩ := hFit.2.1
       have lep := encode_nat_length_le (lt_of_lt_of_le hep h2pow)
       have lidx := encode_nat_length_le (lt_of_lt_of_le hidx h2pow)
       dsimp only at lep lidx
       rcases m? with _ | m
       · change (true :: true :: (BitCodec.encode ep ++ (BitCodec.encode idx ++ [false]))).length ≤ _
         simp only [List.length_cons, List.length_append, List.length_nil]; omega
       · change (true :: true :: (BitCodec.encode ep ++
           (BitCodec.encode idx ++ (true :: BitCodec.encode m)))).length ≤ _
         simp only [List.length_cons, List.length_append, encode_plain_len ℓ m]; omega)

private theorem smQenc_valFitsW_of_ramWidthOK_s4 {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Zero Pt] (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {t : (SessG ℓ).Domain} (ht : (BitCodec.encode t).length ≤ n) :
    ValFitsW w (aEnc ℓ Pt) (e2eSessionCodec ℓ Pt).Q ((e2eSessionCodec ℓ Pt).qenc t) := by
  have hPow : (2 * sessionRAMTimeMax ℓ qep q n + n + 1) * (w + 1) < 2 ^ w :=
    lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide) _) (Nat.pow_le_pow_right (by decide) hW)
  have hMul : (n + 1) * 65 ≤ (2 * sessionRAMTimeMax ℓ qep q n + n + 1) * (w + 1) :=
    Nat.mul_le_mul (by omega) (by have := hWin.1; omega)
  exact valFitsW_of_natLeavesFit _ (adm_noTbl _ rfl) _
    (smQT_natLeavesFit (ℓ := ℓ) (w := w) (Pt := Pt) _)
    (fits_mono (smQenc_layEnc_len_le t) (fits_mono (Nat.add_le_add_right ht 4) (by unfold Fits; omega)))

/-! ## §2. `NoChalInLoops`, Query-Count, & `WireQDom` Combinators -/

section LoopHelpers

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

private def noQueriesB : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Bool
  | _, _, .ret _ | _, _, .sample _ _ => true
  | _, _, .query _ _ => false
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      noQueriesB c && noQueriesB k
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => noQueriesB b

private theorem noQueriesB_sound :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      noQueriesB c = true → QueriesIn (fun _ : I.Tag => False) c
  | _, _, .ret _, _ | _, _, .sample _ _, _ => trivial
  | _, _, .query _ _, h => Bool.noConfusion h
  | _, _, .bind c k, h | _, _, .ite _ c k, h
  | _, _, .caseOpt _ c k, h | _, _, .caseSum _ c k, h =>
      ⟨noQueriesB_sound c (Bool.and_eq_true_iff.1 h).1,
       noQueriesB_sound k (Bool.and_eq_true_iff.1 h).2⟩
  | _, _, .iter _ _ b, h | _, _, .findM _ _ b, h | _, _, .anyM _ _ b, h | _, _, .mapM _ _ b, h
  | _, _, .consumeFirstM _ _ b _, h | _, _, .foldM _ _ _ b, h => noQueriesB_sound b h

private def noChalLoopsB : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Bool
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => true
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      noChalLoopsB c && noChalLoopsB k
  | _, _, cm => noQueriesB cm

private theorem noChalLoopsB_sound :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      noChalLoopsB c = true → LoopQueriesIn (fun _ : I.Tag => False) c
  | _, _, .ret _, _ | _, _, .sample _ _, _ | _, _, .query _ _, _ => trivial
  | _, _, .bind c k, h | _, _, .ite _ c k, h
  | _, _, .caseOpt _ c k, h | _, _, .caseSum _ c k, h =>
      ⟨noChalLoopsB_sound c (Bool.and_eq_true_iff.1 h).1,
       noChalLoopsB_sound k (Bool.and_eq_true_iff.1 h).2⟩
  | _, _, .iter _ _ b, h | _, _, .findM _ _ b, h | _, _, .anyM _ _ b, h | _, _, .mapM _ _ b, h
  | _, _, .consumeFirstM _ _ b _, h | _, _, .foldM _ _ _ b, h => noQueriesB_sound b h

private theorem noQueriesB_renameM :
    ∀ {Γ₁ Γ₂ : List (Ty S)} {t : Ty S} (f : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u) (c : Comp O I Γ₁ t),
      noQueriesB (c.renameM f) = noQueriesB c := by
  intro _ Γ₂ _ f c; induction c generalizing Γ₂ <;> simp [Comp.renameM, noQueriesB, *]

private theorem noChalLoopsB_renameM :
    ∀ {Γ₁ Γ₂ : List (Ty S)} {t : Ty S} (f : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u) (c : Comp O I Γ₁ t),
      noChalLoopsB (c.renameM f) = noChalLoopsB c := by
  intro _ Γ₂ _ f c
  induction c generalizing Γ₂ <;> simp [Comp.renameM, noChalLoopsB, noQueriesB, noQueriesB_renameM, *]

private theorem noQueriesB_renComp :
    ∀ {Γ₁ Γ₂ : List (Ty S)} {t : Ty S} (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (c : Comp O I Γ₁ t),
      noQueriesB (renComp f c) = noQueriesB c := by
  intro _ Γ₂ _ f c; induction c generalizing Γ₂ <;> simp [renComp, noQueriesB, *]

private theorem noChalLoopsB_renComp :
    ∀ {Γ₁ Γ₂ : List (Ty S)} {t : Ty S} (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (c : Comp O I Γ₁ t),
      noChalLoopsB (renComp f c) = noChalLoopsB c := by
  intro _ Γ₂ _ f c
  induction c generalizing Γ₂ <;> simp [renComp, noChalLoopsB, noQueriesB, noQueriesB_renComp, *]

private theorem noChalLoopsB_of_noQueriesB :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      noQueriesB c = true → noChalLoopsB c = true
  | _, _, .ret _, _ | _, _, .sample _ _, _ | _, _, .query _ _, _ => rfl
  | _, _, .bind c k, h | _, _, .ite _ c k, h
  | _, _, .caseOpt _ c k, h | _, _, .caseSum _ c k, h => by
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      simp [noChalLoopsB, noChalLoopsB_of_noQueriesB c h1, noChalLoopsB_of_noQueriesB k h2]
  | _, _, .iter _ _ _, h | _, _, .findM _ _ _, h | _, _, .anyM _ _ _, h | _, _, .mapM _ _ _, h
  | _, _, .consumeFirstM _ _ _ _, h | _, _, .foldM _ _ _ _, h => h

private theorem compQFit_and_of (A : AnsPred I) {Q₁ Q₂ Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    (hQ : ∀ g x, Q₁ g x → Q₂ g x → Q g x) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ),
      compQFit A Q₁ c ρ → compQFit A Q₂ c ρ → compQFit A Q c ρ := by
  intro _ _ c; induction c with
  | ret _ | sample _ _ => exact fun _ _ _ => trivial
  | query _ _ => exact fun _ h₁ h₂ => hQ _ _ h₁ h₂
  | bind _ _ ihc ihk => exact fun ρ h₁ h₂ => ⟨ihc ρ h₁.1 h₂.1, fun x hx => ihk _ (h₁.2 x hx) (h₂.2 x hx)⟩
  | ite _ _ _ ihc ihd =>
      intro ρ h₁ h₂; simp only [compQFit] at h₁ h₂ ⊢
      split <;> [exact ihc ρ (by simp_all) (by simp_all); exact ihd ρ (by simp_all) (by simp_all)]
  | caseOpt e _ _ ihn ihs =>
      intro ρ h₁ h₂; simp only [compQFit] at h₁ h₂ ⊢
      rcases hx : e.eval ρ with _ | x <;> rw [hx] at h₁ h₂ <;> [exact ihn ρ h₁ h₂; exact ihs _ h₁ h₂]
  | caseSum e _ _ ihl ihr =>
      intro ρ h₁ h₂; simp only [compQFit] at h₁ h₂ ⊢
      rcases hx : e.eval ρ with x | x <;> rw [hx] at h₁ h₂ <;> [exact ihl _ h₁ h₂; exact ihr _ h₁ h₂]
  | iter _ _ _ ihb => exact fun ρ h₁ h₂ j hj a ha => ihb _ (h₁ j hj a ha) (h₂ j hj a ha)
  | findM _ _ _ ihp | anyM _ _ _ ihp | mapM _ _ _ ihp | consumeFirstM _ _ _ _ ihp =>
      exact fun ρ h₁ h₂ x hx => ihp _ (h₁ x hx) (h₂ x hx)
  | foldM _ _ _ _ ihf =>
      exact fun ρ h₁ h₂ j hj x hx acc hacc => ihf _ (h₁ j hj x hx acc hacc) (h₂ j hj x hx acc hacc)

end LoopHelpers

section AtomicHelpers

variable {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
  {I : Iface (atomicSig ℓ Pt) T}

private theorem loopQueriesIn_elimDynComp (SL : PureOpLift ℓ Pt O) (U : I.Tag → Prop) :
    ∀ {Γ t} (c : Comp (dynExtOps O) I Γ t), LoopQueriesIn U c → LoopQueriesIn U (elimDynComp SL c) := by
  intro _ _ c; induction c with
  | ret _ | sample _ _ | query _ _ => exact fun _ => trivial
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      exact fun h => ⟨ih1 h.1, ih2 h.2⟩
  | _ => exact fun hb => (queriesIn_elimDynComp SL _).2 hb

private theorem noQueriesB_liftStaticC :
    ∀ {Γ t} (c : Comp O I Γ t), noQueriesB (liftStaticC c) = noQueriesB c := by
  intro _ _ c; induction c <;> simp [liftStaticC, noQueriesB, *]

private theorem noChalLoopsB_liftStaticC :
    ∀ {Γ t} (c : Comp O I Γ t), noChalLoopsB (liftStaticC c) = noChalLoopsB c := by
  intro _ _ c; induction c <;> simp [liftStaticC, noChalLoopsB, noQueriesB, noQueriesB_liftStaticC, *]

private theorem noQueriesB_instDynComp (SL : PureOpLift ℓ Pt O) (idA idB : IdentityKey) :
    ∀ {Γ t} (c : Comp (dynExtOps O) I Γ t), noQueriesB (instDynComp SL idA idB c) = noQueriesB c := by
  intro _ _ c; induction c <;> simp [instDynComp, noQueriesB, *]

private theorem noChalLoopsB_instDynComp (SL : PureOpLift ℓ Pt O) (idA idB : IdentityKey) :
    ∀ {Γ t} (c : Comp (dynExtOps O) I Γ t), noChalLoopsB (instDynComp SL idA idB c) = noChalLoopsB c := by
  intro _ _ c; induction c <;> simp [instDynComp, noChalLoopsB, noQueriesB, noQueriesB_instDynComp, *]

private theorem noQueriesB_liftCompEmpty [DecidableEq Pt] [Zero Pt] (P : SessPrimArgs ℓ Pt) :
    ∀ {Γ t} (c : Comp _ (emptyE2EIface I) Γ t),
      noQueriesB (liftCompEmpty (C := P.C) (K := P.K) (Dh := P.Dh) (encPt := P.encPt)
        (encT := P.encT) (decT := P.decT) (lam := P.lam) (I' := I) c) = true := by
  intro _ _ c; induction c with
  | ret _ => rfl
  | sample s _ => exact s.elim
  | query g _ => exact g.elim
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp [liftCompEmpty, noQueriesB, ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => simp [liftCompEmpty, noQueriesB, ih]

private theorem noChalLoopsB_liftCoinToFig8C [DecidableEq Pt] [Zero Pt] [SampleableType Pt] :
    ∀ {Γ τ} (c : Comp O (coinOnlyIface ℓ Pt) Γ τ),
      noChalLoopsB (liftCoinToFig8C (ℓ := ℓ) (Pt := Pt) c) = true := by
  have hQ : ∀ {Γ τ} (c : Comp O (coinOnlyIface ℓ Pt) Γ τ),
      noQueriesB (liftCoinToFig8C (ℓ := ℓ) (Pt := Pt) c) = true := by
    intro _ _ c; induction c with
    | ret _ | sample _ _ => rfl
    | query g _ => exact nomatch g
    | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
        simp only [liftCoinToFig8C, noQueriesB, ih1, ih2, Bool.and_self]
    | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
    | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih
  intro _ _ c; exact noChalLoopsB_of_noQueriesB _ (hQ c)

end AtomicHelpers

section SessLiftHelpers

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW} (P : SessPrimArgs ℓ Pt)
  (I : Iface (atomicSig ℓ Pt) (unifSpec + W))

private theorem liftSessReC_queries_wSessGame (hw0 : 0 < w) {Γ t}
    (c : Comp (oOps P) (withAtomicSmp I) Γ t) :
    (oLiftC P I hw0 c).queries (I := oJRe P I hw0)
        (wFig8Game W P.C P.K P.Dh P.encPt P.encT P.decT P.lam I) (fun _ => 0) =
      c.queries (I := withAtomicSmp I) (fun _ => 1) (fun _ => 0) := by
  dsimp only [oLiftC, liftSessReC]
  refine (queries_reSampC (I := oBaseI P I) (f := oReFn P I hw0)
    (wFig8Game W P.C P.K P.Dh P.encPt P.encT P.decT P.lam I) (fun _ => 0) _).trans
    ((dropSamplePtC_queries (J := sessPtIface ℓ Pt W P.C P.K P.Dh P.encPt P.encT P.decT P.lam I)
      (wFig8Game W P.C P.K P.Dh P.encPt P.encT P.decT P.lam I) _ _).trans ?_)
  have hwEq : wFig8Game W P.C P.K P.Dh P.encPt P.encT P.decT P.lam I =
      wOrig (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W P.C P.K P.Dh P.encPt P.encT P.decT P.lam) (ptStbl ℓ Pt W I) (fun _ => 1) := by
    funext g; rcases g with _ | (_ | _) <;> rfl
  exact (congrArg (fun w' => Comp.queries (I := withOpQ (withAtomicSmp I)
      (TEmbed.mid (sessPrimSpec ℓ Pt) W) (sessTblL ℓ Pt W P.C P.K P.Dh P.encPt P.encT P.decT P.lam)
      (ptStbl ℓ Pt W I)) w' (fun _ => 0) _) hwEq).trans
    (liftC_queries_wOrig (I := withAtomicSmp I) (Emb := TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (tbl := sessTblL ℓ Pt W P.C P.K P.Dh P.encPt P.encT P.decT P.lam) (stbl := ptStbl ℓ Pt W I) (fun _ => 1) c)

private theorem liftSessReC_ret_qFree (hw0 : 0 < w) {Γ t} (e : Expr (oOps P) Γ t)
    (hq : qFree (sessTblL ℓ Pt W P.C P.K P.Dh P.encPt P.encT P.decT P.lam) e = true) :
    oLiftC P I hw0 (.ret e) = .ret e := by
  dsimp only [oLiftC, liftSessReC]
  have h1 : liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W P.C P.K P.Dh P.encPt P.encT P.decT P.lam) (ptStbl ℓ Pt W I) (.ret e) = .ret e := by
    cases e with
    | op _ _ => simp only [qFree, Bool.and_eq_true, Bool.not_eq_true'] at hq; simp [liftC, liftE, guardQ, qFree, hq.1, hq.2]
    | _ => simp [liftC, liftE, guardQ, hq]
  have hDrop : ∀ {c₁ c₂ : Comp (oOps P) (sessPtIface ℓ Pt W P.C P.K P.Dh P.encPt P.encT P.decT P.lam I) Γ t}
      (_ : c₁ = c₂) (h₁ : noSamp isSamplePt c₁ = true) (h₂ : noSamp isSamplePt c₂ = true),
      dropSamplePtC (J := sessPtIface ℓ Pt W P.C P.K P.Dh P.encPt P.encT P.decT P.lam I) c₁ h₁ =
        dropSamplePtC (J := sessPtIface ℓ Pt W P.C P.K P.Dh P.encPt P.encT P.decT P.lam I) c₂ h₂ := by
    rintro _ _ rfl _ _; rfl
  rw [hDrop h1 _ rfl]; rfl

private theorem elimDynRed_liftSessReC_wireQDomWhere [BitCodec W.Domain] {n_out : ℕ}
    (hI : WireBij W I) (hw0 : 0 < w) (qPredOut : W.Domain → Prop) (Ans : AnsPred (oJRe P I hw0))
    (idA idB : IdentityKey) (R_ext : oExtRed P I) (StepPrem : R_ext.σ.denote → (SessG ℓ).Domain → Prop)
    (hNoChalInit : QueriesIn (I := withAtomicSmp I) (fun _ : I.Tag => False)
      (instDynRed (oSL P) idA idB R_ext).init)
    (hNoChalFin : QueriesIn (I := withAtomicSmp I) (fun _ : I.Tag => False)
      (instDynRed (oSL P) idA idB R_ext).finish)
    (hStepQFit : ∀ s t, StepPrem s t → compQFit (I := oJRe P I hw0) Ans
      (sessChalQDom (C := P.C) (K := P.K) (Dh := P.Dh) (encPt := P.encPt) (encT := P.encT)
        (decT := P.decT) (lam := P.lam) hI n_out)
      (oLiftC P I hw0 (instDynRed (oSL P) idA idB R_ext).handle)
      (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)))
    (hStepQPred : ∀ s t, StepPrem s t → compQFit (I := oJRe P I hw0) Ans (oChalQPred P hI qPredOut)
      (oLiftC P I hw0 (instDynRed (oSL P) idA idB R_ext).handle)
      (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))) :
    let R_dyn := elimDynRed (oSL P) R_ext
    let R_dyn_re := reSampR (oReFn P I hw0) (liftSessBaseRed ℓ Pt W P.C P.K P.Dh P.encPt P.encT P.decT P.lam I R_dyn)
    let Q : ∀ g : (oJRe P I hw0).Tag, ((oJRe P I hw0).dom g).denote → Prop :=
      sessChalQDomWhere (C := P.C) (K := P.K) (Dh := P.Dh) (encPt := P.encPt) (encT := P.encT)
        (decT := P.decT) (lam := P.lam) hI n_out qPredOut
    WireQDom (I := oJRe P I hw0) Ans Q (wireEval R_dyn_re.init (.cons ((idA, idB), ()) .nil)) ∧
    (∀ (s : R_ext.σ.denote × (IdentityKey × IdentityKey)) (t : (SessG ℓ).Domain),
      s.2 = (idA, idB) → StepPrem s.1 t →
      WireQDom (I := oJRe P I hw0) Ans Q
        (wireEval R_dyn_re.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)))) ∧
    (∀ (s : R_ext.σ.denote × (IdentityKey × IdentityKey)) (b : Bool), s.2 = (idA, idB) →
      WireQDom (I := oJRe P I hw0) Ans Q (wireEval R_dyn_re.finish (.cons s (.cons b .nil)))) := by
  intro R_dyn R_dyn_re Q
  obtain ⟨hQInit, hQFin⟩ := queriesIn_reSampR_liftSessBaseRed_sess_initFin W I (oReFn P I hw0)
    (U := isNonChalTag) (fun _ => trivial) (fun _ => trivial) (instDynRed (oSL P) idA idB R_ext)
    hNoChalInit hNoChalFin
  have hQOfNC : ∀ {Γ t} (c : Comp (oOps P) (oJRe P I hw0) Γ t) (ρ : Env Γ),
      QueriesIn (I := oJRe P I hw0) isNonChalTag c → compQFit (I := oJRe P I hw0) Ans Q c ρ :=
    fun c ρ hc => compQFit_and_of (I := oJRe P I hw0) Ans
      (fun g _ h₁ _ => by rcases g with _ | (_ | _) <;> [exact trivial; exact trivial; exact h₁.elim])
      c ρ (compQFit_of_queriesIn (I := oJRe P I hw0) c ρ hc) (compQFit_true Ans c ρ)
  have hBindRet : ∀ {Γ t₁ t₂} (e : Expr (oOps P) Γ t₁) (k : Comp (oOps P) (oJRe P I hw0) (t₁ :: Γ) t₂) (ρ : Env Γ),
      compQFit (I := oJRe P I hw0) Ans Q k (.cons (e.eval ρ) ρ) →
      compQFit (I := oJRe P I hw0) Ans Q (.bind (.ret e) k) ρ := fun _ _ _ hk =>
    ⟨trivial, fun _ hv => (eq_of_mem_gsupp_ret hv) ▸ hk⟩
  have hRetQF := fun {Γ t} (e : Expr (oOps P) Γ t) hq => liftSessReC_ret_qFree P I hw0 e hq
  have hLiftBody : ∀ {Γ₁ Γ₂ t} (ren : ∀ ⦃u⦄, Var (Γ₁ ++ [IdsT ℓ Pt]) u → Var Γ₂ u)
      (c : Comp (dynExtOps (oOps P)) (withAtomicSmp I) Γ₁ t) (ρ₁ : Env Γ₁) (ρ₂ : Env Γ₂),
      (∀ u (v : Var (Γ₁ ++ [IdsT ℓ Pt]) u), (appendEnv ρ₁ (.cons (idA, idB) .nil)).get v = ρ₂.get (ren v)) →
      compQFit (I := oJRe P I hw0) Ans Q (oLiftC P I hw0 (instDynComp (oSL P) idA idB c)) ρ₁ →
      compQFit (I := oJRe P I hw0) Ans Q ((oLiftC P I hw0 (elimDynComp (oSL P) c)).renameM ren) ρ₂ :=
    fun ren c ρ₁ ρ₂ hRen hSt =>
      (compQFit_renameM_iff Ans Q ren _ (fun _ v => (hRen _ v).symm)).2
        ((compQFit_liftSessReC_elimDynComp_iff P.C P.K P.Dh P.encPt P.encT P.decT P.lam I hw0 Ans Q
          idA idB c ρ₁).2 hSt)
  refine ⟨?_, ?_, ?_⟩
  · refine wireQDom_of_compQFit (I := oJRe P I hw0) R_dyn_re.init (.cons ((idA, idB), ()) .nil) ?_
    dsimp only [R_dyn_re, R_dyn, reSampR, liftSessBaseRed, elimDynRed]
    change compQFit (I := oJRe P I hw0) Ans Q (.bind (oLiftC P I hw0 (.ret _))
      (.bind (oLiftC P I hw0 (.ret _)) (.bind (oLiftC P I hw0 ((elimDynComp (oSL P) R_ext.init).renameM ren2))
        (oLiftC P I hw0 (.ret _))))) _
    rw [hRetQF _ rfl, hRetQF _ rfl, hRetQF _ rfl]; dsimp only [oLiftC]; rw [liftSessReC_renameM]
    refine hBindRet _ _ _ (hBindRet _ _ _ ⟨hLiftBody ren2 R_ext.init (.cons () .nil) _
      (fun _ v => by rcases v with _ | ⟨_ | v'⟩; exact rfl; exact rfl; exact nomatch v')
      (hQOfNC _ _ hQInit), fun _ _ => trivial⟩)
  · rintro ⟨s, _⟩ t rfl hPrem
    refine wireQDom_of_compQFit (I := oJRe P I hw0) R_dyn_re.handle
      (.cons (s, (idA, idB)) (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)) ?_
    dsimp only [R_dyn_re, R_dyn, reSampR, liftSessBaseRed, elimDynRed]
    change compQFit (I := oJRe P I hw0) Ans Q (.bind (oLiftC P I hw0 (.ret _))
      (.bind (oLiftC P I hw0 (.ret _)) (.bind (oLiftC P I hw0 (.ret _))
        (.bind (oLiftC P I hw0 ((elimDynComp (oSL P) R_ext.handle).renameM ren3))
          (oLiftC P I hw0 (.ret _)))))) _
    rw [hRetQF _ rfl, hRetQF _ rfl, hRetQF _ rfl, hRetQF _ rfl]; dsimp only [oLiftC]; rw [liftSessReC_renameM]
    refine hBindRet _ _ _ (hBindRet _ _ _ (hBindRet _ _ _ ⟨hLiftBody ren3 R_ext.handle
      (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)) _
      (fun _ v => by rcases v with _ | ⟨_ | ⟨_ | v'⟩⟩; exact rfl; exact rfl; exact rfl; exact nomatch v')
      (compQFit_and_of (I := oJRe P I hw0) Ans
        (fun g _ h₁ h₂ => by rcases g with _ | (_ | _) <;> [exact trivial; exact trivial; exact ⟨h₁, h₂⟩])
        _ _ (hStepQFit s t hPrem) (hStepQPred s t hPrem)), fun _ _ => trivial⟩))
  · rintro ⟨s, _⟩ b rfl
    refine wireQDom_of_compQFit (I := oJRe P I hw0) R_dyn_re.finish (.cons (s, (idA, idB)) (.cons b .nil)) ?_
    dsimp only [R_dyn_re, R_dyn, reSampR, liftSessBaseRed, elimDynRed]
    change compQFit (I := oJRe P I hw0) Ans Q (.bind (oLiftC P I hw0 (.ret _))
      (.bind (oLiftC P I hw0 (.ret _)) (.bind (oLiftC P I hw0 (.ret _))
        (oLiftC P I hw0 ((elimDynComp (oSL P) R_ext.finish).renameM ren3))))) _
    rw [hRetQF _ rfl, hRetQF _ rfl, hRetQF _ rfl]; dsimp only [oLiftC]; rw [liftSessReC_renameM]
    exact hBindRet _ _ _ (hBindRet _ _ _ (hBindRet _ _ _ (hLiftBody ren3 R_ext.finish (.cons s (.cons b .nil)) _
      (fun _ v => by rcases v with _ | ⟨_ | ⟨_ | v'⟩⟩; exact rfl; exact rfl; exact rfl; exact nomatch v')
      (hQOfNC _ _ hQFin))))

private theorem liftSessReC_eq_dfsokLift (hw0 : 0 < w) {Γ t} (c : Comp (oOps P) (withAtomicSmp I) Γ t) :
    OuterDFSimDFSOKLift.liftSessReC P.C P.K P.Dh P.encPt P.encT P.decT P.lam I hw0 c =
      liftSessReC P.C P.K P.Dh P.encPt P.encT P.decT P.lam I hw0 c := rfl

end SessLiftHelpers

/-! ## §3. `outerSess` Arithmetic, `OuterSessTargetPkg`, & Parameterized Closer -/

private theorem mul_1024_wtStageExtra_le_all_opCap_XQ {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw0 : 0 < w)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    [OracleRangeCodec W] (P : SessPrimArgs ℓ Pt) {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (hI : WireBij W I) (chalQC : QueryCode I) {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (hbPrim : ∀ pq, bPrim pq ≤ sessOpAnsCap ℓ pq.1) :
    let qc := reSampQC (oReFn P I hw0) (mkSessQueryCodeAll_opCap hI w hw0 (sessOpAnsCap ℓ) chalQC)
    ∀ (g : (oJRe P I hw0).Tag) (x : ((oJRe P I hw0).dom g).denote),
      1024 * wtStageExtra (G := W) w bPrim 512 ((oBR P hw0 hI).toQ g x) ≤ qc.XQ g x := by
  intro qc g x
  rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, h⟩ | (⟨s, h⟩ | g₀)
  · exact nomatch h
  · exact wtStageExtra_1024_le_ser_des (W := W) hw64 .ptEnc rfl x ⟨.ptEnc, x⟩ (hbPrim _)
      (ptEncDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] x) PK trivial (fun h' => nomatch h')
  · exact wtStageExtra_1024_le_ser_des (W := W) hw64 (.sym o) rfl x
      ⟨.sym o, Computational.Proofs.ReductionDsl.OpQuerySess.symIn ℓ Pt o x⟩ (hbPrim _)
      (symOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o x) _ (adm_noTbl _ (symCod_adm o))
      (fun h' => by cases o <;> cases h')
  · exact wtStageExtra_1024_le_ser_des (W := W) hw64 (.grp o) rfl x
      ⟨.grp o, Computational.Proofs.ReductionDsl.OpQuerySess.grpIn ℓ Pt o x⟩ (hbPrim _)
      (grpOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o x) _ (adm_noTbl _ (grpCod_adm o))
      (fun h' => by cases o <;> cases h')
  · exact wtStageExtra_1024_le_ser_des (W := W) hw64 .ptDec rfl x ⟨.ptDec, x⟩ (hbPrim _)
      (ptDecDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] x) (.opt PtT) trivial (fun h' => nomatch h')
  · cases o with
    | decEncCheck =>
        exact wtStageExtra_1024_le_ser_des (W := W) hw64 (.curve .decEncCheck) rfl x
          ⟨.curve .decEncCheck, x⟩ (hbPrim _) (curveOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false]
          .decEncCheck x) .bool trivial (fun h' => nomatch h')
    | checkRatchetKeyOnCurve =>
        exact wtStageExtra_1024_le_ser_des (W := W) hw64 (.curve .checkRatchetKeyOnCurve)
          rfl x ⟨.curve .checkRatchetKeyOnCurve, x⟩ (hbPrim _) (curveOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w
          regQ_ge13 [false] .checkRatchetKeyOnCurve x) .bool trivial (fun h' => nomatch h')
  · by_cases ho : spqrOpFlat o = true
    · dsimp only [qc, reSampQC, mkSessQueryCodeAll_opCap, mkSessQueryCodeAll_cap,
        OuterDFNativeKitSpqr.mkSessQueryCodeAll, sessOpOfBaseTag]; simp only [ho, ↓reduceDIte]
      exact wtStageExtra_1024_le_ser_des (W := W) hw64 (.spqr o) ho x
        ⟨.spqr o, Computational.Proofs.ReductionDsl.OpQuerySess.spqrIn ℓ Pt o x⟩ (hbPrim _)
        (spqrFlatOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho x) _
        (adm_noTbl _ (spqrCod_adm o)) (fun h' => by cases o <;> cases h')
    · have ho' : o = .spqrChainAddEpoch := by cases o <;> first | rfl | exact absurd rfl ho
      subst ho'
      let pq : (sessPrimSpec ℓ Pt).Domain :=
        ⟨.spqr .spqrChainAddEpoch, Computational.Proofs.ReductionDsl.OpQuerySess.spqrIn ℓ Pt .spqrChainAddEpoch x⟩
      have hXEq : qc.XQ (.inl ⟨.inr .spqrChainAddEpoch, h⟩) x =
          2 * (5 + (spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false]).time x + 5) +
            ((BitCodec.encode (.inl pq : (sessPrimSpec ℓ Pt + W).Domain)).length +
              sessOpAnsCap ℓ (.spqr .spqrChainAddEpoch)) + 4 +
            ndesTD (sLayPt ℓ Pt _ (adm_noTbl _ (spqrCod_adm .spqrChainAddEpoch))) w
              (sessOpAnsCap ℓ (.spqr .spqrChainAddEpoch)) + 12 := by
        dsimp only [qc, reSampQC, mkSessQueryCodeAll_opCap, mkSessQueryCodeAll_cap,
          OuterDFNativeKitSpqr.mkSessQueryCodeAll, sessOpOfBaseTag, mkCapTagEntry]
        simp only [show spqrOpFlat .spqrChainAddEpoch = false from rfl, Bool.false_eq_true, ↓reduceDIte]; rfl
      rw [hXEq]; change 1024 * wtStageExtra (G := W) w bPrim 512 (.inl pq) ≤ _; dsimp only [wtStageExtra]
      by_cases hle : primCallWords w bPrim pq ≤ 512
      · rw [show primCallWords w bPrim pq - 512 = 0 by omega]; omega
      · have hdiv := primCallWords_le_div hw64 bPrim pq
        have hser := spqrChainAddEpochDomSer_bits_32_le (ℓ := ℓ) (Pt := Pt) (w := w) regQ_ge13 [false] x
        have hbits : (spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false]).bits x =
            BitCodec.encode (.inl pq : (sessPrimSpec ℓ Pt + W).Domain) :=
          spqrChainAddEpochDomSer_bits w regQ_ge13 [false] x
        rw [hbits] at hser
        have hlenInl : (BitCodec.encode (.inl pq : (sessPrimSpec ℓ Pt + W).Domain)).length =
            (BitCodec.encode pq).length + 1 := rfl
        have hdes := sessCod_cap_16_le_ndesTD (ℓ := ℓ) (Pt := Pt) (w := w) _
          (adm_noTbl _ (spqrCod_adm .spqrChainAddEpoch)) (sessOpAnsCap ℓ (.spqr .spqrChainAddEpoch))
          (fun h' => nomatch h')
        have hb : bPrim pq ≤ sessOpAnsCap ℓ (.spqr .spqrChainAddEpoch) := hbPrim pq
        have hq32 := Nat.mul_div_le (BitCodec.encode pq).length 32
        have hb64 := Nat.mul_div_le (bPrim pq) 64; omega
  · rcases s with _ | _ | (_ | _ | _ | _)
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · cases x
      exact wtStageExtra_1024_le_ser_des (W := W) hw64 .samplePt rfl () ⟨.samplePt, ()⟩
        (hbPrim _) (samplePtDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] ()) PtT trivial
        (fun h' => nomatch h')
  · dsimp only [oBR, sessReSampWireBij, Fig8Compile.sessPtWireBij, sessBaseWireBij, wtStageExtra]
    exact Nat.zero_le _

private theorem outerSess_arith_bounds {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    (outerSessXI ℓ / 1024 + q * (outerSessXS ℓ n q / 1024) + outerSessXF / 1024 ≤
      64 * ratchetCostBudgetN q (qep + 1) + 4 * (q + 1) * (n + 1)) ∧
    Hmax (outerHB ℓ n) (outerSessTD n + 2 ^ 40 * (q + 2) + outerSessXS ℓ n q) q + outerSessTS ℓ <
      bankSz w ∧
    Fits w (Hmax (outerHB ℓ n) (outerSessTD n + 2 ^ 40 * (q + 2) + outerSessXS ℓ n q) q + outerSessTS ℓ) ∧
    Fits w (n + 4) := by
  have hℓ' : ℓ ≤ 1000000 := by norm_num at hℓ; omega
  have hRatch : ∀ q', 102400000 * (q' + 1) ^ 2 ≤ ratchetCostBudgetN q' (qep + 1) := fun q' => by
    unfold ratchetCostBudgetN; rw [show maxForwardJumps = 25000 from rfl]; norm_num
    nlinarith [Nat.zero_le (Nat.log 2 (qep + 1))]
  have hWEx : outerSessXI ℓ / 1024 + q * (outerSessXS ℓ n q / 1024) + outerSessXF / 1024 ≤
      64 * ratchetCostBudgetN q (qep + 1) + 4 * (q + 1) * (n + 1) := by
    have hXI : outerSessXI ℓ / 1024 ≤ 1024000000 + 67108864 := by dsimp only [outerSessXI]; norm_num; omega
    have hXS : outerSessXS ℓ n q / 1024 ≤ n + 1024000000 + 4294967296 * (q + 2) := by
      dsimp only [outerSessXS]; norm_num; omega
    have hXF : outerSessXF / 1024 = 32768 := by decide
    nlinarith [hRatch q, Nat.mul_le_mul_left q hXS]
  have hBankLt : Hmax (outerHB ℓ n) (outerSessTD n + 2 ^ 40 * (q + 2) + outerSessXS ℓ n q) q +
      outerSessTS ℓ < bankSz w := by
    have hBank := sessionRAMTimeMax_four_mul_lt_bankSize hWin.1 hW; change _ < bankSz w at hBank
    have hTimeGe : 65536 * (102400000 * (q + 3) ^ 2) + 1024 * (q + 3) * (n + 1) ≤
        sessionRAMTimeMax ℓ qep q n := by
      have := hRatch (q + 2); unfold sessionRAMTimeMax ramTime ramTimeK ramQueryIOK ramTime0; nlinarith
    have hCeil : Hmax (outerHB ℓ n) (outerSessTD n + 2 ^ 40 * (q + 2) + outerSessXS ℓ n q) q +
        outerSessTS ℓ ≤ 4 * (2 * sessionRAMTimeMax ℓ qep q n + n + 2) := by
      dsimp only [Hmax, outerHB, outerFB, outerSessTD, outerSessXS, outerSessTS, sessQueryMaxF8]
      have hqℓ : ℓ * (q + 2) ≤ 1000000 * (q + 2) := Nat.mul_le_mul_right _ hℓ'
      norm_num at *; nlinarith [Nat.zero_le (q * q), Nat.zero_le (q * n), Nat.zero_le (q * ℓ)]
    exact lt_of_le_of_lt hCeil hBank
  have hWidth : Fits w (Hmax (outerHB ℓ n) (outerSessTD n + 2 ^ 40 * (q + 2) + outerSessXS ℓ n q) q +
      outerSessTS ℓ) := lt_of_lt_of_le hBankLt (Nat.pow_le_pow_right (by decide) (by omega))
  exact ⟨hWEx, hBankLt, hWidth, fits_mono (by dsimp only [Hmax, outerHB, outerFB, sessQueryMaxF8]; omega) hWidth⟩

section OuterSessEngine

attribute [local irreducible]
  Computational.Proofs.WordRAM.Native.SessLayPt.sLayPtDesCode
  Computational.Proofs.WordRAM.Session.Fig8ChallCodecs.sLayPtDesCodeCap
  Computational.Proofs.WordRAM.Compile.QueryGN.codeQueryN
  Computational.Proofs.WordRAM.Session.Fig8ChallCodecs.codeQueryNPost
  mkSessQueryCodeAll_opCap dfChalQC_tight f8ChalQC_tight35 sessSpqrExtCode atomicSpqrStateSplitTbl

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
  [BitCodec (Σ t : W.Domain, W.Range t)] [OracleRangeCodec W] (P : SessPrimArgs ℓ Pt)

omit [OracleRangeCodec W] in
private theorem outerSess_totalTime_le_std {n qep q : ℕ}
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)
    (qc : QueryCode (oBaseI P I)) (R : oRed P I)
    (hcI : (liftSessBaseRed ℓ Pt W P.C P.K P.Dh P.encPt P.encT P.decT P.lam I R).init.cost ≤ 2 ^ 34 * (q + 2))
    (hcS : (liftSessBaseRed ℓ Pt W P.C P.K P.Dh P.encPt P.encT P.decT P.lam I R).handle.cost ≤ 2 ^ 34 * (q + 2))
    (hcF : (liftSessBaseRed ℓ Pt W P.C P.K P.Dh P.encPt P.encT P.decT P.lam I R).finish.cost ≤ 2 ^ 34 * (q + 2)) :
    let T := oCompile P I hw0 n q qc R
    T.tInit + q * T.tStep + T.tFin ≤
      65536 * ratchetCostBudgetN q (qep + 1) + 8 * 2 ^ 40 * (q + 3) ^ 2 +
        2 ^ 24 * (q + 2) * (ℓ + 1) + 1024 * (q + 1) * (n + 1) + 1024 := by
  intro T
  have h35I : 35 * (liftSessBaseRed ℓ Pt W P.C P.K P.Dh P.encPt P.encT P.decT P.lam I R).init.cost ≤
      2 ^ 40 * (q + 2) := by have := Nat.mul_le_mul_left 35 hcI; norm_num at this ⊢; omega
  have h35S : 35 * (liftSessBaseRed ℓ Pt W P.C P.K P.Dh P.encPt P.encT P.decT P.lam I R).handle.cost ≤
      2 ^ 40 * (q + 2) := by have := Nat.mul_le_mul_left 35 hcS; norm_num at this ⊢; omega
  have h35F : 35 * (liftSessBaseRed ℓ Pt W P.C P.K P.Dh P.encPt P.encT P.decT P.lam I R).finish.cost ≤
      2 ^ 40 * (q + 2) := by have := Nat.mul_le_mul_left 35 hcF; norm_num at this ⊢; omega
  change ((1 + (outerSessTD n + 5)) +
      (35 * (liftSessBaseRed ℓ Pt W P.C P.K P.Dh P.encPt P.encT P.decT P.lam I R).init.cost + outerSessXI ℓ) +
      (7 + (2 + outerSessTS ℓ)) + 1) +
    q * ((outerSessTD n + 5) +
      (35 * (liftSessBaseRed ℓ Pt W P.C P.K P.Dh P.encPt P.encT P.decT P.lam I R).handle.cost +
        outerSessXS ℓ n q) + (7 + (2 + outerSessTS ℓ)) + 1) +
    ((outerSessTD n + 5) +
      (35 * (liftSessBaseRed ℓ Pt W P.C P.K P.Dh P.encPt P.encT P.decT P.lam I R).finish.cost + outerSessXF) +
      (3 + (2 + outerSessTS ℓ)) + 1) ≤ _
  dsimp only [outerSessTD, outerSessTS, outerSessXI, outerSessXS, outerSessXF]; norm_num
  nlinarith [Nat.zero_le (ratchetCostBudgetN q (qep + 1)), Nat.zero_le (q * n), Nat.zero_le (q * ℓ),
    Nat.zero_le (q * q), Nat.zero_le q, Nat.zero_le n, Nat.zero_le ℓ, Nat.mul_le_mul_left q h35S]

/-- Clamped challenger bundle shared across `#51` (`Fig8G`) and `#52` (`Fig8DFG`). -/
private structure OuterSessTargetPkg (hWin : RAMWordWindow w)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (chalQC : QueryCode I) (Ans : AnsPred (oJRe P I (pos_of_ramWordWindow hWin)))
    (ansG_out : W.Domain → ℕ) (ansCap : I.Tag → ℕ) : Type where
  hSplit : ∀ (gq : W.Domain) (a : W.Range gq),
    BitCodec.encode (⟨gq, a⟩ : Σ q', W.Range q') =
      BitCodec.encode gq ++ (OracleRangeCodec.codec (G := W) gq).encode a
  hansG_hi : ∀ g₀ x', ansG_out (hI.toQ g₀ x') ≤ ansCap g₀
  hNE_W : ShortAnsNonemptyAt W ansG_out
  clFn : (g : (oJRe P I (pos_of_ramWordWindow hWin)).Tag) →
    ((oJRe P I (pos_of_ramWordWindow hWin)).dom g).denote →
    ((oJRe P I (pos_of_ramWordWindow hWin)).cod g).denote →
    ((oJRe P I (pos_of_ramWordWindow hWin)).cod g).denote
  hA_clamp : ∀ g x' y', oA0 P hI ansCap g x' y' → Ans g x' (clFn g x' y')
  hAnsEq : ∀ g x' y', isNonChalTag g → (oA0 P hI ansCap g x' y' ↔ Ans g x' y')
  hClEq : ∀ g x' y', isNonChalTag g → clFn g x' y' = y'
  hqcOK : let hw0 := pos_of_ramWordWindow hWin; let BR := oBR P hw0 hI
    letI := BR.domCodec; letI := BR.pairCodec
    QueryCodeOKOn (O := oOps P) w RAMMacros.none (aEnc ℓ Pt) Ans 35 (fun _ => True)
      (reSampQC (oReFn P I hw0) (oQC P hI hw0 chalQC))
  hqcClamp : let hw0 := pos_of_ramWordWindow hWin; let BR := oBR P hw0 hI
    letI := BR.domCodec; letI := BR.pairCodec
    QueryCodeClampOKOn (I := oJRe P I hw0) (O := oOps P) (oA0 P hI ansCap) clFn w (aEnc ℓ Pt)
      Ans 35 (fun _ => True) (reSampQC (oReFn P I hw0) (oQC P hI hw0 chalQC))
  hEC_fn : let hw0 := pos_of_ramWordWindow hWin; let BR := oBR P hw0 hI
    letI := BR.domCodec; letI := BR.pairCodec
    let P_wire := ShortAnsAt (wireSpec (oJRe P I hw0))
      (ansBudgetSum (fun pq => sessAllPrimCap ℓ pq.1) ansG_out ∘ (WireIso.ofBij BR).toQ)
    (∀ g x' y' o, sessOpOfBaseTag (C := P.C) (K := P.K) (Dh := P.Dh) (encPt := P.encPt)
        (encT := P.encT) (decT := P.decT) (lam := P.lam) (I := I) g = some o →
      P_wire ⟨g, x'⟩ y' → sessWireAnsA (C := P.C) (K := P.K) (Dh := P.Dh) (encPt := P.encPt)
        (encT := P.encT) (decT := P.decT) (lam := P.lam) hI (sessOpAnsCap ℓ o) g x' y') →
    (∀ g₀ x' y', P_wire ⟨.inr (.inr g₀), x'⟩ y' →
      sessWireAnsA (C := P.C) (K := P.K) (Dh := P.Dh) (encPt := P.encPt) (encT := P.encT)
        (decT := P.decT) (lam := P.lam) hI (ansCap g₀) (.inr (.inr g₀)) x' y') →
    ExtOKCHaltOn P_wire (fun _ => True) w RAMMacros.none (aEnc ℓ Pt) Ans 35 (oE P w)
      (oEC P hw0 (oQC P hI hw0 chalQC))
  hqcCanFn : let hw0 := pos_of_ramWordWindow hWin; let BR := oBR P hw0 hI
    letI := BR.domCodec; letI := BR.pairCodec
    ∀ (Q_dom : ∀ g : (oJRe P I hw0).Tag, ((oJRe P I hw0).dom g).denote → Prop)
      (qBufOK : ℕ → List Bool → Prop),
      (∀ (g : (oJRe P I hw0).Tag) x', Q_dom g x' →
        qBufOK (BitCodec.encode (⟨g, x'⟩ : (wireSpec (oJRe P I hw0)).Domain)).length
          (BitCodec.encode (⟨g, x'⟩ : (wireSpec (oJRe P I hw0)).Domain))) →
      QueryCodeCanonOn (O := oOps P) (ShortAnsAt (wireSpec (oJRe P I hw0))
        (ansBudgetSum (fun pq => sessAllPrimCap ℓ pq.1) ansG_out ∘ (WireIso.ofBij BR).toQ))
        Q_dom qBufOK w (aEnc ℓ Pt) Ans 35 (fun _ => True)
        (reSampQC (oReFn P I hw0) (oQC P hI hw0 chalQC))

attribute [local irreducible] WireQDom compileDynOuterSessRed gsupp wireEval

private theorem outerSess_sim_closed_budget_core {n_red qep q : ℕ}
    (hWin : RAMWordWindow w) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (ansSess : (SessG ℓ).Domain → ℕ) (hAns : ∀ gq, sessGameAnsBudget ℓ qep gq ≤ ansSess gq)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (chalQC : QueryCode I) (Ans : AnsPred (oJRe P I (pos_of_ramWordWindow hWin)))
    (ansG_out : W.Domain → ℕ) (ansCap : I.Tag → ℕ) (qPredOut : W.Domain → Prop)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (pkg : OuterSessTargetPkg P hWin hI chalQC Ans ansG_out ansCap)
    (R_ext : oExtRed P I)
    (hStat : SessStaticOK (oCompile P I (pos_of_ramWordWindow hWin) n_red q
      (oQC P hI (pos_of_ramWordWindow hWin) chalQC) (elimDynRed (oSL P) R_ext)))
    (hOps : RedOps (fun o => sessOkOpB o = true) (elimDynRed (oSL P) R_ext))
    (hNoChalB : noChalLoopsB R_ext.init = true ∧ noChalLoopsB R_ext.handle = true ∧
      noChalLoopsB R_ext.finish = true)
    (hWOp : (liftSessBaseRed ℓ Pt W P.C P.K P.Dh P.encPt P.encT P.decT P.lam I (elimDynRed (oSL P) R_ext)).totalQueries
        (wOpSamp (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W P.C P.K P.Dh P.encPt P.encT P.decT P.lam) (ptStbl ℓ Pt W I))
        (fun _ => 0) q ≤ ratchetCostBudgetN q (qep + 1))
    (hGameQ : let R_st := instDynRed (oSL P) defaultIdKey defaultIdKey R_ext
      R_st.init.queries (fun _ => 1) (fun _ => 0) = 0 ∧
      R_st.handle.queries (fun _ => 1) (fun _ => 0) ≤ 1 ∧
      R_st.finish.queries (fun _ => 1) (fun _ => 0) = 0)
    (hno : noLIdsC R_ext.init = true ∧ noLIdsC R_ext.handle = true ∧ noLIdsC R_ext.finish = true)
    (hStatCost : let R_st := instDynRed (oSL P) defaultIdKey defaultIdKey R_ext
      R_st.init.cost ≤ 2 ^ 28 * (q + 2) ∧ R_st.handle.cost ≤ 2 ^ 28 * (q + 2) ∧
      R_st.finish.cost ≤ 2 ^ 28 * (q + 2))
    (RInv : ℕ → R_ext.σ.denote → Prop) (Extra : R_ext.σ.denote → Prop)
    (hRFit : ∀ {k s}, k ≤ q → RInv k s → ValFitsW w (aEnc ℓ Pt) R_ext.σ s)
    (hPrem : ∀ idA idB : IdentityKey,
      let hw0 := pos_of_ramWordWindow hWin; let J_re := oJRe P I hw0; let E := oE P w
      let qc := oQC P hI hw0 chalQC
      let EC_re := oEC P hw0 qc
      let R_re := reSampR (oReFn P I hw0)
        (liftSessBaseRed ℓ Pt W P.C P.K P.Dh P.encPt P.encT P.decT P.lam I (elimDynRed (oSL P) R_ext))
      LayoutOK (outerFB ℓ n_red) (outerHB ℓ n_red) outerDst (compReq E EC_re R_re.init) ∧
      LayoutOK (outerFB ℓ n_red) (outerHB ℓ n_red) outerDst (compReq E EC_re R_re.handle) ∧
      LayoutOK (outerFB ℓ n_red) (outerHB ℓ n_red) outerDst (compReq E EC_re R_re.finish) ∧
      35 * R_re.init.cost + outerSessXI ℓ ≤ 2 ^ 40 * (q + 2) + outerSessXS ℓ n_red q ∧
      35 * R_re.handle.cost ≤ 2 ^ 40 * (q + 2) ∧
      35 * R_re.finish.cost + outerSessXF ≤ 2 ^ 40 * (q + 2) + outerSessXS ℓ n_red q ∧
      (∃ XI, CompXB Ans E EC_re R_re.init XI ∧ XI (.cons ((idA, idB), ()) .nil) ≤ outerSessXI ℓ) ∧
      (∃ XS, CompXB Ans E EC_re R_re.handle XS ∧
        ∀ k t s, k < q → Q_sess ℓ n_red t → (s.2 = (idA, idB) ∧ RInv (k + 1) s.1 ∧ Extra s.1) →
          XS (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)) ≤ outerSessXS ℓ n_red q) ∧
      (∃ XF, CompXB Ans E EC_re R_re.finish XF ∧
        ∀ k s b, k ≤ q → (s.2 = (idA, idB) ∧ RInv k s.1 ∧ Extra s.1) → XF (.cons s (.cons b .nil)) ≤ outerSessXF) ∧
      (∀ v ∈ gsupp J_re Ans (wireEval R_re.init (.cons ((idA, idB), ()) .nil)),
        v.2.2 = (idA, idB) ∧ RInv q v.2.1 ∧ Extra v.2.1) ∧
      (∀ k t s, k < q → Q_sess ℓ n_red t → (s.2 = (idA, idB) ∧ RInv (k + 1) s.1 ∧ Extra s.1) →
        ∀ v ∈ gsupp J_re Ans (wireEval R_re.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))),
          smRTFitsTS ℓ Pt (outerSessTS ℓ) t v.1 ∧ (v.2.2 = (idA, idB) ∧ RInv k v.2.1 ∧ Extra v.2.1)) ∧
      compFitsW w (aEnc ℓ Pt) Ans R_re.init (.cons ((idA, idB), ()) .nil) ∧
      (∀ k t s, k < q → Q_sess ℓ n_red t → (s.2 = (idA, idB) ∧ RInv (k + 1) s.1 ∧ Extra s.1) →
        compFitsW w (aEnc ℓ Pt) Ans R_re.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))) ∧
      (∀ k s b, k ≤ q → (s.2 = (idA, idB) ∧ RInv k s.1 ∧ Extra s.1) →
        compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil))))
    (hHon : ∀ idA idB k s t, k < q → s.2 = (idA, idB) → RInv (k + 1) s.1 → Q_sess ℓ n_red t →
      let hw0 := pos_of_ramWordWindow hWin; let J_re := oJRe P I hw0
      let R_re := reSampR (oReFn P I hw0)
        (liftSessBaseRed ℓ Pt W P.C P.K P.Dh P.encPt P.encT P.decT P.lam I (elimDynRed (oSL P) R_ext))
      ∀ v ∈ gsupp J_re Ans (wireEval R_re.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))),
        SessHonestAns (sessRefuseCtCap ℓ) w t ((e2eSessionCodec ℓ Pt).rdec t v.1))
    (hNoChalInit : ∀ idA idB, QueriesIn (I := withAtomicSmp I) (fun _ : I.Tag => False)
      (instDynRed (oSL P) idA idB R_ext).init)
    (hNoChalFin : ∀ idA idB, QueriesIn (I := withAtomicSmp I) (fun _ : I.Tag => False)
      (instDynRed (oSL P) idA idB R_ext).finish)
    (hStepQFit : ∀ idA idB k s t, k < q → RInv (k + 1) s → Extra s → Q_sess ℓ n_red t →
      RAMWidthOK w (2 * sessionRAMTimeMax ℓ (min qep (q + 4)) q n_red) n_red →
      Fits w (min qep (q + 4) + 1) →
      compQFit (I := oJRe P I (pos_of_ramWordWindow hWin)) Ans
        (sessChalQDom (C := P.C) (K := P.K) (Dh := P.Dh) (encPt := P.encPt) (encT := P.encT)
          (decT := P.decT) (lam := P.lam) hI (sessQueryMaxF8 ℓ n_red))
        (oLiftC P I (pos_of_ramWordWindow hWin) (instDynRed (oSL P) idA idB R_ext).handle)
        (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)))
    (hStepQPred : ∀ idA idB k s t, k < q → RInv (k + 1) s → Extra s → Q_sess ℓ n_red t →
      RAMWidthOK w (2 * sessionRAMTimeMax ℓ (min qep (q + 4)) q n_red) n_red →
      Fits w (min qep (q + 4) + 1) →
      compQFit (I := oJRe P I (pos_of_ramWordWindow hWin)) Ans (oChalQPred P hI qPredOut)
        (oLiftC P I (pos_of_ramWordWindow hWin) (instDynRed (oSL P) idA idB R_ext).handle)
        (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)))
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) :
    SessAdv1Spec ℓ Pt (SessG ℓ) W ansSess n_red ansG_out (sessQueryMaxF8 ℓ n_red)
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn w n_red q q
      (ratchetCostBudgetN q (qep + 1)) (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      primImpl (oCompile P I (pos_of_ramWordWindow hWin) n_red q
        (oQC P hI (pos_of_ramWordWindow hWin) chalQC) (elimDynRed (oSL P) R_ext))
      (fun _ => True) qPredOut (SessHonestAns (sessRefuseCtCap ℓ) w)
      (fun pq => sessAllPrimCap ℓ pq.1) := by
  refine sessAdv1Spec_mono_ansG_in hAns ?_
  let hw0 := pos_of_ramWordWindow hWin; let R_dyn := elimDynRed (oSL P) R_ext
  let f := oReFn P I hw0; let J_re := oJRe P I hw0; let BR := oBR P hw0 hI
  let _ := BR.domCodec; let _ := BR.pairCodec
  let qc := oQC P hI hw0 chalQC
  let E := oE P w; let EC_re := oEC P hw0 qc
  let RL := liftSessBaseRed ℓ Pt W P.C P.K P.Dh P.encPt P.encT P.decT P.lam I R_dyn
  let R_re := reSampR f RL; let T := oCompile P I hw0 n_red q qc R_dyn
  let bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ := fun pq => sessAllPrimCap ℓ pq.1
  let e := WireIso.ofBij BR; let ansW := ansBudgetSum bPrim ansG_out
  let P_wire := ShortAnsAt (wireSpec J_re) (ansW ∘ e.toQ)
  let A₀ : AnsPred J_re := oA0 P hI ansCap
  let mkQ : ∀ {Γ t}, Comp (oOps P) J_re Γ t → ℕ → PhaseQSpec := fun cm xE =>
    { qPrim := Comp.queries (I := J_re) (wFig8Prim W P.C P.K P.Dh P.encPt P.encT P.decT P.lam I) (fun _ => 0) cm
      qGame := Comp.queries (I := J_re) (wFig8Game W P.C P.K P.Dh P.encPt P.encT P.decT P.lam I) (fun _ => 0) cm
      bPrimWords := 512, wPrimExtra := xE / 1024 }
  let Q_init := mkQ R_re.init (outerSessXI ℓ); let Q_step := mkQ R_re.handle (outerSessXS ℓ n_red q)
  let Q_fin := mkQ R_re.finish outerSessXF
  let Q_dom := sessChalQDomWhere (C := P.C) (K := P.K) (Dh := P.Dh) (encPt := P.encPt) (encT := P.encT)
    (decT := P.decT) (lam := P.lam) hI (sessQueryMaxF8 ℓ n_red) qPredOut
  let qBufOK := stageQBufOKWhere (sessPrimSpec ℓ Pt) W (sessQueryMaxF8 ℓ n_red) qPredOut
  have hbPrim_le : ∀ pq, bPrim pq ≤ sessOpAnsCap ℓ pq.1 := fun pq => sessAllPrimCap_le_sessOpAnsCap ℓ pq.1
  have hCapOp := sessOpOfBaseTag_ansB_le (C := P.C) (K := P.K) (Dh := P.Dh) (encPt := P.encPt)
    (encT := P.encT) (decT := P.decT) (lam := P.lam) hw0 hI hbPrim_le ansG_out
  have hNonChal := shortAnsAt_opCap_nonChal (C := P.C) (K := P.K) (Dh := P.Dh) (encPt := P.encPt)
    (encT := P.encT) (decT := P.decT) (lam := P.lam) hw0 pkg.hSplit hI hbPrim_le ansG_out
  have hPA₀ : ∀ g x' y', P_wire ⟨g, x'⟩ y' → A₀ g x' y' := by
    rintro (g₁ | g₂ | g₀) x' y' hS
    · exact hNonChal.1 g₁ x' y' hS
    · exact hNonChal.2 g₂ x' y' hS
    · exact shortAnsAt_le_sessWireAnsA hw0 pkg.hSplit hI e ansW (.inr (.inr g₀)) (ansCap g₀) (pkg.hansG_hi g₀) x' y' hS
  have hEC_ht := pkg.hEC_fn
    (fun g x' y' o ho hS => shortAnsAt_le_sessWireAnsA hw0 pkg.hSplit hI e ansW g (sessOpAnsCap ℓ o)
      (fun z => hCapOp g z o ho) x' y' hS)
    (fun g₀ x' y' hS => shortAnsAt_le_sessWireAnsA hw0 pkg.hSplit hI e ansW (.inr (.inr g₀))
      (ansCap g₀) (pkg.hansG_hi g₀) x' y' hS)
  have hNE : ShortAnsNonemptyAt (sessPrimSpec ℓ Pt + W) ansW :=
    shortAnsNonemptyAt_sum (shortAnsNonemptyAt_sessAllPrimCap
      (fun p => ((ptBitsOf_spec hPtF).2 p).le.trans (ptBitsOf_spec hPtF).1)) pkg.hNE_W
  have hXQ1024 := mul_1024_wtStageExtra_le_all_opCap_XQ hWin.1 hw0 P hI chalQC hbPrim_le
  have hLoopRe := loopQueriesIn_reSampR_liftSessBaseRed_sess W I f (U := isNonChalTag)
    (fun _ => trivial) (fun _ => trivial) R_dyn
    ⟨⟨trivial, trivial, (loopQueriesIn_renameM_iff ren2 _).2
        (loopQueriesIn_elimDynComp (oSL P) _ R_ext.init (noChalLoopsB_sound _ hNoChalB.1)), trivial⟩,
     ⟨trivial, trivial, trivial, (loopQueriesIn_renameM_iff ren3 _).2
        (loopQueriesIn_elimDynComp (oSL P) _ R_ext.handle (noChalLoopsB_sound _ hNoChalB.2.1)), trivial⟩,
     ⟨trivial, trivial, trivial, (loopQueriesIn_renameM_iff ren3 _).2
        (loopQueriesIn_elimDynComp (oSL P) _ R_ext.finish (noChalLoopsB_sound _ hNoChalB.2.2))⟩⟩
  have hNoI : NoChalInLoops isNonChalTag R_re.init := noChalInLoops_of_loopQueriesIn hLoopRe.1
  have hNoS : NoChalInLoops isNonChalTag R_re.handle := noChalInLoops_of_loopQueriesIn hLoopRe.2.1
  have hNoF : NoChalInLoops isNonChalTag R_re.finish := noChalInLoops_of_loopQueriesIn hLoopRe.2.2
  have hqPrimSum : Q_init.qPrim + q * Q_step.qPrim + Q_fin.qPrim ≤ ratchetCostBudgetN q (qep + 1) := by
    change R_re.totalQueries (I := J_re) _ (fun _ => 0) q ≤ _
    rw [show R_re.totalQueries (I := J_re) _ (fun _ => 0) q =
      RL.totalQueries (wFig8Prim W P.C P.K P.Dh P.encPt P.encT P.decT P.lam I) (fun _ => 0) q from
      totalQueries_reSampR (I := oBaseI P I) (f := f) _ _ (fun _ => 0) q]
    have hwP : wFig8Prim W P.C P.K P.Dh P.encPt P.encT P.decT P.lam I =
        wOpSamp (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W P.C P.K P.Dh P.encPt P.encT P.decT P.lam) (ptStbl ℓ Pt W I) := by
      funext g; rcases g with _ | (_ | _) <;> rfl
    rw [hwP]; exact hWOp
  have hqG : Q_init.qGame = 0 ∧ Q_step.qGame ≤ 1 ∧ Q_fin.qGame = 0 := by
    have hqI : Q_init.qGame = (instDynRed (oSL P) defaultIdKey defaultIdKey R_ext).init.queries (fun _ => 1) (fun _ => 0) := by
      change (oLiftC P I hw0 R_dyn.init).queries _ _ = _; rw [liftSessReC_queries_wSessGame]; dsimp only [R_dyn, elimDynRed]
      simp only [Comp.queries, Comp.renameM_queries, elimDynComp_queries, ← instDynComp_queries (oSL P) defaultIdKey defaultIdKey, Nat.zero_add, Nat.add_zero]
    have hqS : Q_step.qGame = (instDynRed (oSL P) defaultIdKey defaultIdKey R_ext).handle.queries (fun _ => 1) (fun _ => 0) := by
      change (oLiftC P I hw0 R_dyn.handle).queries _ _ = _; rw [liftSessReC_queries_wSessGame]; dsimp only [R_dyn, elimDynRed]
      simp only [Comp.queries, Comp.renameM_queries, elimDynComp_queries, ← instDynComp_queries (oSL P) defaultIdKey defaultIdKey, Nat.zero_add, Nat.add_zero]
    have hqF : Q_fin.qGame = (instDynRed (oSL P) defaultIdKey defaultIdKey R_ext).finish.queries (fun _ => 1) (fun _ => 0) := by
      change (oLiftC P I hw0 R_dyn.finish).queries _ _ = _; rw [liftSessReC_queries_wSessGame]; dsimp only [R_dyn, elimDynRed]
      simp only [Comp.queries, Comp.renameM_queries, elimDynComp_queries, ← instDynComp_queries (oSL P) defaultIdKey defaultIdKey, Nat.zero_add]
    rw [hqI, hqS, hqF]; exact hGameQ
  have hCostLift : RL.init.cost ≤ 2 ^ 34 * (q + 2) ∧ RL.handle.cost ≤ 2 ^ 34 * (q + 2) ∧
      RL.finish.cost ≤ 2 ^ 34 * (q + 2) := by
    obtain ⟨_, _, _, hcI, hcS, hcF⟩ := elimDynRed_phases_size_cost_le_of_noLIds defaultIdKey defaultIdKey R_ext hno
    have mkC : ∀ {Γ t} (c : Comp (oOps P) (withAtomicSmp I) Γ t) {c0 : ℕ},
        c.cost ≤ c0 + 25 → c0 ≤ 2 ^ 28 * (q + 2) →
        (dropSamplePtC (J := sessPtIface ℓ Pt W P.C P.K P.Dh P.encPt P.encT P.decT P.lam I) _
          (noSamplePt_liftC W I (sessTblL ℓ Pt W P.C P.K P.Dh P.encPt P.encT P.decT P.lam) c)).cost ≤
          2 ^ 34 * (q + 2) := fun c hc1 hc2 => by
      have hle : (dropSamplePtC (J := sessPtIface ℓ Pt W P.C P.K P.Dh P.encPt P.encT P.decT P.lam I) _
          (noSamplePt_liftC W I (sessTblL ℓ Pt W P.C P.K P.Dh P.encPt P.encT P.decT P.lam) c)).cost ≤ 20 * c.cost := by
        rw [← cost_reSampC f]; exact liftSessReC_cost_le P.C P.K P.Dh P.encPt P.encT P.decT P.lam I hw0 c
      have : (2 : ℕ) ^ 28 = 268435456 := by decide
      have : (2 : ℕ) ^ 34 = 17179869184 := by decide
      omega
    exact ⟨mkC R_dyn.init hcI hStatCost.1, mkC R_dyn.handle hcS hStatCost.2.1, mkC R_dyn.finish hcF hStatCost.2.2⟩
  let FB := outerFB ℓ n_red; let HB := outerHB ℓ n_red; let dst := outerDst
  let xI := outerSessXI ℓ; let xS := outerSessXS ℓ n_red q; let xF := outerSessXF
  let tD := outerSessTD n_red; let tS := outerSessTS ℓ
  have hPt := (ptBitsOf_spec hPtF).2; have hw3 : 3 ≤ w := le_trans (by decide : 3 ≤ 64) hWin.1
  let cc := dynSessPhaseCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 FB tD tS
  let rc_re := nativeRC E EC_re R_re cc FB HB dst xI xS xF
  let T_re := compileRedB 35 w E EC_re R_re rc_re
  have hTeq : T = T_re := by
    dsimp only [T, oCompile]; unfold compileDynOuterSessRed
    exact (compileRedB_reSampR f 35 w E _ _ _).symm.trans (congrArg _ (nativeRC_reSampR f E _ _ cc _ _ _ _ _ _).symm)
  have hrIn := dynSessInitDesSpec_dynInUnit (ℓ := ℓ) (Pt := Pt) (FB := FB) (tD := tD) (tS := tS)
    hw0 hWin.1 hPt (by have := hWin.2; dsimp only [tD, outerSessTD]; omega)
  have hExpr := fun {Γ' t'} (e' : Expr (oOps P) Γ' t') he' =>
    compileExpr_sessSpqrExtCode_ok (M := RAMMacros.none) hWin.1 (B := 35) (by decide)
      (by have := hWin.2; omega) (atomicSpqrStateSplitTbl ℓ Pt w)
      (atomicSpqrStateSplitTbl_OK ℓ Pt w 35 hWin.1)
      (atomicSpqrStateSplitTbl_covers_spqrStateSplit ℓ Pt w) e' he'
  obtain ⟨hWEx, hBankLt, hWH, hQMaxFit⟩ := outerSess_arith_bounds hWin hℓ hW
  have hBank := Nat.le_of_lt hBankLt
  obtain ⟨htD_bool, htD_tag⟩ := outerSessTD_covers (ℓ := ℓ) (Pt := Pt) (n := n_red) hWin.2
  have htS_min : 142 ≤ tS := by dsimp only [tS, outerSessTS]; omega
  have hFB1 : FB + 1 < HB := by dsimp only [FB, HB, outerHB]; omega
  have hHB512 : 513 ≤ HB := by dsimp only [HB, outerHB, outerFB]; omega
  have hHBq : n_red + 1 ≤ HB := by dsimp only [HB, outerHB, outerFB, sessQueryMaxF8]; omega
  let Δ := tD + 2 ^ 40 * (q + 2) + xS; let B_ceil := Hmax HB Δ q + cc.tS
  have hROps := reSamp_liftSessBaseRed_redOps_spqrSplit f hOps
  have hDesI := hrIn.desOKT (spec := wireSpec J_re) RAMMacros.none (compilePhase w E EC_re rc_re.init R_re.init)
    1 HB (blockAt_initN_des w E EC_re R_re cc FB HB dst xI xS xF)
  have hDesS : DesOKT (spec := wireSpec J_re) w RAMMacros.none (aEnc ℓ Pt)
      (compilePhase w E EC_re rc_re.step R_re.handle) 0 (cc.desLen (e2eSessionCodec ℓ Pt).Q)
      HB cc.tD (e2eSessionCodec ℓ Pt).Q
      (fun bs' vR => ∃ t' : (SessG ℓ).Domain, Q_sess ℓ n_red t' ∧ bs' = BitCodec.encode t' ∧
        vR = (e2eSessionCodec ℓ Pt).qenc t') :=
    smQT_phaseDesOKT_tight (spec := wireSpec J_re) hw3 hPt RAMMacros.none
      (compilePhase w E EC_re rc_re.step R_re.handle) 0 HB cc.tD _
      (fun bs' vR ⟨t', ht', hbs', hvR⟩ => by
        unfold Q_sess at ht'
        exact ⟨t', hbs', hvR, fits_mono (by rw [hbs']; omega) hQMaxFit, by
          rw [hbs']; have : leftTagTD65 (smQTagLay ℓ Pt) w (BitCodec.encode t').length ≤
            leftTagTD65 (smQTagLay ℓ Pt) w n_red := by unfold leftTagTD65; omega
          change 4 + leftTagTD65 (smQTagLay ℓ Pt) w (BitCodec.encode t').length ≤ outerSessTD n_red; omega⟩)
      (by dsimp only [cc, dynSessPhaseCodecCode, tD, outerSessTD]; omega)
      (blockAt_stepN_des w E EC_re R_re cc FB HB dst xI xS xF)
  have hInS_of : ∀ t, Q_sess ℓ n_red t → InOK w HB (BitCodec.encode t) := fun t ht =>
    inOK_of_len_le_34 hw0 ht (fits_mono (by unfold Q_sess at ht; omega) hQMaxFit) hHBq
  have hInF_of : ∀ b : Bool, InOK w HB (BitCodec.encode b) := fun b =>
    inOK_of_len_le_34 (n := 1) hw0 (by rw [encode_bool_length]) (fits_one hw0) (by omega)
  have hDesF0 := boolPhaseDesOKT (spec := wireSpec J_re) hw0 hPt RAMMacros.none
    (compilePhase w E EC_re rc_re.fin R_re.finish) 0 HB cc.tD htD_bool
    (blockAt_finN_des w E EC_re R_re cc FB HB dst xI xS xF)
  have hDesF : DesOKT (spec := wireSpec J_re) w RAMMacros.none (aEnc ℓ Pt)
      (compilePhase w E EC_re rc_re.fin R_re.finish) 0 (cc.desLen .bool) HB cc.tD .bool
      (fun bs' b' => bs' = BitCodec.encode b') :=
    ⟨fun bs' b' hbs' => hDesF0.1 bs' b' (by cases b' <;> exact hbs'),
     fun bs' b' hbs' => hDesF0.2 bs' b' (by cases b' <;> exact hbs')⟩
  have hSampOK := atomicSampCodeR_ok35' (O := oOps P) (I := J_re) (qc := BR.domCodec)
    (ac := BR.pairCodec) (M := RAMMacros.none) Ans hWin.1 rfl
  have hEC_eq : EC_re = concreteExtCodeC (atomicSampCodeR (I := J_re) w hw0 rfl) (reSampQC f qc) :=
    reSampEC_sessBaseExtCodeC_eq (ℓ := ℓ) (Pt := Pt) w hw0 qc
  have hqcCan := pkg.hqcCanFn Q_dom qBufOK (stageQBufOKWhere_of_sessChalQDomWhere hw0 hI qPredOut)
  obtain ⟨hWtP, hWtG, hWtSum⟩ := wtStage_toQ_le (C := P.C) (K := P.K) (Dh := P.Dh) (encPt := P.encPt)
    (encT := P.encT) (decT := P.decT) (lam := P.lam) hw0 hI
  have mkBridge : ∀ {Γ t} (pc : PhaseCode) (cm : Comp (oOps P) J_re Γ t) (X : Env Γ → ℕ)
      (_ : CompXB Ans E EC_re cm X)
      (_ : CompOps (Computational.Proofs.WordRAM.Session.SpkExtCode.sessLiftOpPred
        fun o => Computational.Proofs.WordRAM.Session.OuterDFSimRedOps.pureOkOpB o = true) cm)
      (_ : NoChalInLoops isNonChalTag cm) (tLim tPhase : ℕ) (_ : compReq E EC_re cm ≤ pc.room)
      (_ : tLim = pc.xMax) (_ : pc.tPre + (35 * cm.cost + tLim) + pc.tSuf + 1 ≤ tPhase)
      (snap : RAMSnapshot numRegs) (inBits : List Bool) (ρ : Env Γ) (_ : X ρ ≤ tLim)
      {α : Type} (fOut : t.denote → α) (Post : List Bool × RAMSnapshot numRegs → α → Prop)
      (_ : compFitsW w (aEnc ℓ Pt) Ans cm ρ) (_ : WireQDom J_re Ans Q_dom (wireEval cm ρ))
      (_ : DesSerOKG J_re w RAMMacros.none (aEnc ℓ Pt) Ans pc (compilePhase w E EC_re pc cm)
        (compLen E EC_re cm) (35 * cm.cost + tLim) snap inBits cm ρ fOut Post),
      (∀ (P_ram : List Bool → RAMSnapshot numRegs → Prop),
        (∀ outBits snap' v, v ∈ gsupp J_re Ans (wireEval cm ρ) →
          Post (outBits, snap') (fOut v) → P_ram outBits snap') →
        RAMPhaseRawHaltsAt (sessPrimSpec ℓ Pt + W) w RAMMacros.none
          (compilePhase w E EC_re pc cm) tPhase (mkQ cm tLim).qTotal ansW P_ram snap inBits) ∧
      RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + W) w qBufOK (compilePhase w E EC_re pc cm)
        tPhase ansW snap inBits ∧
      StagePhaseQBound (sessPrimSpec ℓ Pt) W w bPrim ansG_out (compilePhase w E EC_re pc cm)
        tPhase (mkQ cm tLim) snap inBits := by
    intro Γ t pc cm X hX hOp hNC tLim tPhase hRoom hxMax htLe snap inBits ρ hXle α fOut Post hFits hQf hDS
    subst hxMax
    have hCl := ecEq_clampOKOn_exprOn (I := J_re) (A := Ans) (A₀ := A₀) (clampTag := pkg.clFn)
      pkg.hAnsEq pkg.hClEq E EC_re _ _ hEC_eq hExpr hSampOK pkg.hqcOK pkg.hqcClamp le_rfl hX hOp
      (queriesIn_true cm) hNC
    have hCan := ecEq_canonOn_exprOn E EC_re _ _ hEC_eq hExpr hSampOK hqcCan le_rfl hX hOp (queriesIn_true cm)
    have hWC := wCost_mono_rem (ecEq_wCost_of_compXB_div (wt := fun q =>
        wtStageExtra (G := W) w bPrim 512 (e.toQ q)) E EC_re _ _ hEC_eq
      (show (0 : ℕ) < 1024 by decide) (fun g _ x' => hXQ1024 g x') hX (queriesIn_true cm) ρ)
      (Nat.div_le_div_right hXle)
    exact ⟨fun P_ram hPost => desSerOKG_clamped_rawHalts_wireIso e w (aEnc ℓ Pt) Ans A₀ pkg.clFn
        (fun _ _ => True) pc cm hCl hRoom (35 * cm.cost + pc.xMax) tPhase (mkQ cm pc.xMax).qTotal
        htLe ansW snap inBits ρ (Nat.add_le_add_left hXle _) fOut Post P_ram hFits hDS
        (fun _ _ _ _ => hPA₀ _ _ _) (fun _ _ _ _ => pkg.hA_clamp _ _ _)
        (compQFit_true Ans cm ρ) (comp_queries_le_add hWtSum cm) hPost,
      ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso e ansW w (aEnc ℓ Pt) Ans Q_dom qBufOK pc cm
        hCan hRoom (35 * cm.cost + pc.xMax) tPhase snap inBits ρ (Nat.add_le_add_left hXle _)
        fOut Post hFits hQf hDS,
      stagePhaseQBound_of_desSerOKG_clamped_wireIso e bPrim ansG_out w (aEnc ℓ Pt) Ans A₀
        pkg.clFn (fun _ _ => True) pc cm hCl hRoom (35 * cm.cost + pc.xMax) tPhase htLe snap inBits
        ρ (Nat.add_le_add_left hXle _) fOut Post hFits hDS (fun _ _ _ _ => hPA₀ _ _ _)
        (fun _ _ _ _ => pkg.hA_clamp _ _ _) (compQFit_true Ans cm ρ) _ _ hWtP hWtG (pc.xMax / 1024) hWC⟩
  have hW_min := ramWidthOK_mono_qep (Nat.min_le_left qep (q + 4)) hW
  have hqep_min : Fits w (min qep (q + 4) + 1) :=
    lt_of_lt_of_le (by have := Nat.min_le_right qep (q + 4); omega : min qep (q + 4) + 1 < 2 ^ 64)
      (Nat.pow_le_pow_right (by decide) hWin.1)
  have hAllX : ∀ x : (IdentityKey × IdentityKey) × Unit,
      ∃ Inv : ℕ → RAMSnapshot T.r → Prop,
        (RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + W) w T.initP T.tInit Q_init.qTotal (bankSz w) ansW
          (fun s => ∀ a ∈ s, a < bankSz w)
          (fun aBits snap₀ => BitCodec.encode ((nativeWire ()).decodeOut aBits) = [] ∧ Inv q snap₀)
          (RAMSnapshot.empty T.r) (BitCodec.encode x) ∧
         RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + W) w qBufOK T.initP T.tInit ansW
          (RAMSnapshot.empty T.r) (BitCodec.encode x) ∧
         StagePhaseQBound (sessPrimSpec ℓ Pt) W w bPrim ansG_out T.initP T.tInit Q_init
          (RAMSnapshot.empty T.r) (BitCodec.encode x)) ∧
        (∀ (fuel : ℕ) (snap : RAMSnapshot T.r), Inv (fuel + 1) snap →
          ∀ gq : (SessG ℓ).Domain, Q_sess ℓ n_red gq →
            RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + W) w T.handleP T.tStep Q_step.qTotal (bankSz w) ansW
              (fun s => ∀ a ∈ s, a < bankSz w)
              (fun outBits snap' => outBits.length ≤ sessGameAnsBudget ℓ qep gq ∧
                BitCodec.encode (⟨gq, (gameOf (SessG ℓ)).decR gq outBits⟩ : Σ q', (SessG ℓ).Range q') =
                  BitCodec.encode gq ++ outBits ∧
                SessHonestAns (sessRefuseCtCap ℓ) w gq ((gameOf (SessG ℓ)).decR gq outBits) ∧ Inv fuel snap')
              snap (BitCodec.encode gq) ∧
            RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + W) w qBufOK T.handleP T.tStep ansW
              snap (BitCodec.encode gq) ∧
            StagePhaseQBound (sessPrimSpec ℓ Pt) W w bPrim ansG_out T.handleP T.tStep Q_step
              snap (BitCodec.encode gq)) ∧
        (∀ (fuel : ℕ) (snap : RAMSnapshot T.r), Inv fuel snap →
          ∀ b : Bool,
            RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + W) w T.finishP T.tFin Q_fin.qTotal (bankSz w) ansW
              (fun s => ∀ a ∈ s, a < bankSz w) (fun _ _ => True) snap [b] ∧
            RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + W) w qBufOK T.finishP T.tFin ansW snap [b] ∧
            StagePhaseQBound (sessPrimSpec ℓ Pt) W w bPrim ansG_out T.finishP T.tFin Q_fin snap [b]) := by
    rintro ⟨⟨idA, idB⟩, ⟨⟩⟩
    rw [hTeq]
    let x : (dynInTy (ℓ := ℓ) (Pt := Pt) .unit).denote := ((idA, idB), ())
    let Reach : ℕ → R_re.σ.denote → Prop := fun k s => s.2 = (idA, idB) ∧ RInv k s.1 ∧ Extra s.1
    obtain ⟨hLI, hLS, hLF, hcI, hcS, hcF, ⟨XI, hXI, hXI_le⟩, ⟨XS, hXS, hXS_le⟩, ⟨XF, hXF, hXF_le⟩,
      hReachI, hOutM, hFitsI, hFitsS, hFitsF⟩ := hPrem idA idB
    have hΔI : tD + (35 * R_re.init.cost + xI) ≤ Δ := by dsimp only [Δ, xI, xS, R_re, RL, f, R_dyn]; omega
    have hΔS : tD + (35 * R_re.handle.cost + xS) ≤ Δ := by dsimp only [Δ, xS, R_re, RL, f, R_dyn]; omega
    have hΔF : tD + (35 * R_re.finish.cost + xF) ≤ Δ := by dsimp only [Δ, xF, xS, R_re, RL, f, R_dyn]; omega
    have hdstB : FB + dst < B_ceil := by
      have : HB < B_ceil := by dsimp only [B_ceil, Hmax, cc, dynSessPhaseCodecCode, tS, outerSessTS]; omega
      have := hLI.2.2; dsimp only [FB, HB, dst] at *; omega
    obtain ⟨hWQ_I, hWQ_S, hWQ_F⟩ := elimDynRed_liftSessReC_wireQDomWhere (n_out := sessQueryMaxF8 ℓ n_red)
      P I hI hw0 qPredOut Ans idA idB R_ext
      (fun s t => ∃ k, k < q ∧ RInv (k + 1) s ∧ Extra s ∧ Q_sess ℓ n_red t)
      (hNoChalInit idA idB) (hNoChalFin idA idB)
      (fun s t ⟨k, hk, hR, hEx, ht⟩ => hStepQFit idA idB k s t hk hR hEx ht hW_min hqep_min)
      (fun s t ⟨k, hk, hR, hEx, ht⟩ => hStepQPred idA idB k s t hk hR hEx ht hW_min hqep_min)
    have hGenI := compileComp_sessSpqrExtCode_ok35HT P_wire hWin EC_re hEC_ht hXI hROps.1 (queriesIn_true R_re.init)
    have hGenS := compileComp_sessSpqrExtCode_ok35HT P_wire hWin EC_re hEC_ht hXS hROps.2.1 (queriesIn_true R_re.handle)
    have hGenF := compileComp_sessSpqrExtCode_ok35HT P_wire hWin EC_re hEC_ht hXF hROps.2.2 (queriesIn_true R_re.finish)
    have hInI : InOK w HB (BitCodec.encode x) := inOK_of_len_le_34 hw0 (hrIn.enc_len_le x)
      (lt_of_lt_of_le (by decide : 512 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hWin.1)) hHB512
    have hlI := hGenI.1 [1] dst (1 + cc.desLen (dynInTy .unit) + 5)
    have hSerI : ∀ lo, SerNatOKPT (spec := wireSpec J_re) w RAMMacros.none (aEnc ℓ Pt)
        (compilePhase w E EC_re rc_re.init R_re.init)
        (1 + cc.desLen (dynInTy .unit) + 5 + compLen E EC_re R_re.init + 7 + 2)
        (cc.serLen .unit) lo (Hmax HB Δ q) cc.tS .unit (fun _ => True) (fun _ => True)
        (fun bs u => bs = BitCodec.encode u) :=
      fun _ => fig8SmSer_unit_serNatOKPT hw0 (by dsimp only [cc, dynSessPhaseCodecCode, tS, outerSessTS]; omega)
        (blockAt_initN_ser w E EC_re R_re cc FB HB dst xI xS xF hlI)
    have hDSI := desSerOK_nativeRC_init_34 w hw0 RAMMacros.none (aEnc ℓ Pt) E EC_re R_re cc FB HB dst
      xI xS xF Δ q (35 * R_re.init.cost + xI) hlI (fun bs v => bs = BitCodec.encode v) (fun _ => ())
      (fun bs u => bs = BitCodec.encode u) hWH hLI hΔI hDesI.1 (hSerI HB).toSerNatOKP
      (fun _ _ _ => rfl) (BitCodec.encode x) x hInI rfl
    have hlS := hGenS.1 [0, 1] dst (cc.desLen (e2eSessionCodec ℓ Pt).Q + 5)
    have hblkSS := blockAt_stepN_ser w E EC_re R_re cc FB HB dst xI xS xF hlS
    have hSerSHB : ∀ t, SerNatOKPT (spec := wireSpec J_re) w RAMMacros.none (aEnc ℓ Pt)
        (compilePhase w E EC_re rc_re.step R_re.handle)
        (cc.desLen (e2eSessionCodec ℓ Pt).Q + 5 + compLen E EC_re R_re.handle + 7 + 2)
        (cc.serLen (e2eSessionCodec ℓ Pt).R) HB (Hmax HB Δ q) cc.tS (e2eSessionCodec ℓ Pt).R
        (smRTFitsTS ℓ Pt cc.tS t)
        (fun c => Repr w (aEnc ℓ Pt) HB (c.data.regs regHp) c.data.mem
          (e2eSessionCodec ℓ Pt).Q ((e2eSessionCodec ℓ Pt).qenc t) (c.data.mem (FB + 1)))
        (fun bs' r => bs' = (OracleRangeCodec.codec (G := SessG ℓ) t).encode ((e2eSessionCodec ℓ Pt).rdec t r)) :=
      fun t => smRT_serNatOKPT hw3 FB _ HB (Hmax HB Δ q) cc.tS hFB1 t hblkSS
    have hStepBundle := fun k (hk : k < q) snap s (hinv : InvN w (aEnc ℓ Pt) HB Δ q R_re.σ (k + 1) snap s)
        (hR : Reach (k + 1) s) t (ht : Q_sess ℓ n_red t) =>
      desSerOKG_nativeRC_handle_34 w RAMMacros.none (aEnc ℓ Pt) Ans E EC_re R_re cc FB HB dst xI xS xF Δ q
        (35 * R_re.handle.cost + xS) hlS _
        (fun r => (OracleRangeCodec.codec (G := SessG ℓ) t).encode ((e2eSessionCodec ℓ Pt).rdec t r))
        id (smRTFitsTS ℓ Pt cc.tS t)
        (fun bs' r => bs' = (OracleRangeCodec.codec (G := SessG ℓ) t).encode ((e2eSessionCodec ℓ Pt).rdec t r))
        hWH hLS hΔS hDesS.1 k hk snap s hinv (BitCodec.encode t) ((e2eSessionCodec ℓ Pt).qenc t)
        (hInS_of t ht) ⟨t, ht, rfl, rfl⟩ (fun v hv => (hOutM k t s hk ht hR v hv).1)
        (hSerSHB t).toSerNatOKP (fun _ _ _ hbs' => hbs')
    have hlF := hGenF.1 [0, 1] dst (cc.desLen .bool + 5)
    have hSerF : ∀ lo, SerNatOKPT (spec := wireSpec J_re) w RAMMacros.none (aEnc ℓ Pt)
        (compilePhase w E EC_re rc_re.fin R_re.finish)
        (cc.desLen .bool + 5 + compLen E EC_re R_re.finish + 3 + 2)
        (cc.serLen .bool) lo (Hmax HB Δ q) cc.tS .bool (fun _ => True) (fun _ => True)
        (fun bs' v => bs' = BitCodec.encode v) :=
      fun _ => fig8SmSer_bool_serNatOKPT hw0 htS_min (blockAt_finN_ser w E EC_re R_re cc FB HB dst xI xS xF hlF)
    have hFinBundle := fun k (hk : k ≤ q) snap s (hinv : InvN w (aEnc ℓ Pt) HB Δ q R_re.σ k snap s) (b : Bool) =>
      desSerOKG_nativeRC_finish_34 w RAMMacros.none (aEnc ℓ Pt) Ans E EC_re R_re cc FB HB dst xI xS xF Δ q
        (35 * R_re.finish.cost + xF) hlF (fun bs' b' => bs' = BitCodec.encode b')
        (nativeWire false).decodeOut (fun _ => True) (fun bs' v => bs' = BitCodec.encode v)
        hWH hLF hΔF hDesF.1 k hk snap s hinv (BitCodec.encode b) b (hInF_of b) rfl (fun _ _ => trivial)
        (hSerF HB).toSerNatOKP (fun _ v _ hbs' => hbs' ▸ nativeWire_decodeOut_eq lawfulBitCodec_bool false v)
    have hBrI := mkBridge rc_re.init R_re.init XI hXI hROps.1 hNoI xI T_re.tInit le_rfl rfl le_rfl
      (RAMSnapshot.empty numRegs) (BitCodec.encode x) (.cons x .nil) hXI_le id _ hFitsI hWQ_I
      (desSerOKG_of_desSerOK (Ans := Ans) (cm := R_re.init) hDSI)
    have hBrS := fun {k : ℕ} (hk : k < q) {snap : RAMSnapshot numRegs} {s : R_re.σ.denote}
        (hinv : InvN w (aEnc ℓ Pt) HB Δ q R_re.σ (k + 1) snap s) (hR : Reach (k + 1) s)
        (t : (SessG ℓ).Domain) (ht : Q_sess ℓ n_red t) =>
      mkBridge rc_re.step R_re.handle XS hXS hROps.2.1 hNoS xS T_re.tStep le_rfl rfl le_rfl snap
        (BitCodec.encode t) (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))
        (hXS_le k t s hk ht hR) id _ (hFitsS k t s hk ht hR)
        (hWQ_S s t hR.1 ⟨k, hk, hR.2.1, hR.2.2, ht⟩) (hStepBundle k hk snap s hinv hR t ht)
    have hBrF := fun {k : ℕ} (hk : k ≤ q) {snap : RAMSnapshot numRegs} {s : R_re.σ.denote}
        (hinv : InvN w (aEnc ℓ Pt) HB Δ q R_re.σ k snap s) (hR : Reach k s) (b : Bool) =>
      mkBridge rc_re.fin R_re.finish XF hXF hROps.2.2 hNoF xF T_re.tFin le_rfl rfl le_rfl snap
        (BitCodec.encode b) (.cons s (.cons b .nil)) (hXF_le k s b hk hR) id _
        (hFitsF k s b hk hR) (hWQ_F s b hR.1) (hFinBundle k hk snap s hinv b)
    have hRawI : RAMPhaseRawHaltsAt (sessPrimSpec ℓ Pt + W) w RAMMacros.none T_re.initP T_re.tInit
        (mkQ R_re.init xI).qTotal ansW
        (fun _ snap => ∃ s, True ∧ (InvN w (aEnc ℓ Pt) HB Δ q R_re.σ q snap s ∧ Reach q s))
        (RAMSnapshot.empty numRegs) (BitCodec.encode x) :=
      hBrI.1 _ (fun _ _ v hv ⟨_, hinv⟩ => ⟨v.2, trivial, hinv, hReachI v hv⟩)
    have hRawS : ∀ {k : ℕ} (_ : k < q) {snap : RAMSnapshot numRegs} {s : R_re.σ.denote},
        InvN w (aEnc ℓ Pt) HB Δ q R_re.σ (k + 1) snap s ∧ Reach (k + 1) s →
        ∀ {bs : List Bool}, (∃ t : (SessG ℓ).Domain, Q_sess ℓ n_red t ∧ bs = BitCodec.encode t) →
          RAMPhaseRawHaltsAt (sessPrimSpec ℓ Pt + W) w RAMMacros.none T_re.handleP T_re.tStep
            (mkQ R_re.handle xS).qTotal ansW
            (fun outBits snap' => ∃ s',
              (∀ gq, bs = BitCodec.encode gq → Q_sess ℓ n_red gq →
                outBits.length ≤ sessGameAnsBudget ℓ qep gq ∧
                BitCodec.encode (⟨gq, (gameOf (SessG ℓ)).decR gq outBits⟩ : Σ q', (SessG ℓ).Range q') =
                  BitCodec.encode gq ++ outBits ∧
                SessHonestAns (sessRefuseCtCap ℓ) w gq ((gameOf (SessG ℓ)).decR gq outBits)) ∧
              (InvN w (aEnc ℓ Pt) HB Δ q R_re.σ k snap' s' ∧ Reach k s')) snap bs := by
      rintro k hk snap s ⟨hinv, hR⟩ _ ⟨t, ht, rfl⟩
      refine (hBrS hk hinv hR t ht).1 _ fun outBits _ v hv ⟨hout, hinv'⟩ => ?_
      obtain ⟨hvT, hR'⟩ := hOutM k t s hk ht hR v hv
      have hvFit := (compFitsW_val w (aEnc ℓ Pt) _ R_re.handle
        (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))
        ⟨⟨hRFit (by omega) hR.2.1, idKey_valFitsW_s4 hWin.1 s.2.1, idKey_valFitsW_s4 hWin.1 s.2.2⟩,
          smQenc_valFitsW_of_ramWidthOK_s4 hWin hW ht, trivial⟩ (hFitsS k t s hk ht hR) v hv).1
      refine ⟨v.2, fun gq hgq _ => ?_, hinv', hR'⟩
      have ht_eq : gq = t := by
        have h1 := lawful_sessG_domain ℓ gq []; have h2 := lawful_sessG_domain ℓ t []
        rw [List.append_nil] at h1 h2; rw [hgq, h1] at h2; exact congrArg Prod.fst (Option.some.inj h2)
      subst ht_eq
      obtain ⟨_, hpair, hdec⟩ := smRT_outBits_pair_and_len (qep := qep) (n := n_red) hℓ gq v.1 outBits hout hvT
      have hlen : outBits.length ≤ sessGameAnsBudget ℓ qep gq := by
        dsimp only [id] at hout; rw [hout]
        exact smRTFitsTS_encode_rdec_le_budget hWin.2 hℓ gq v.1 hvFit hvT
      exact ⟨hlen, hpair, hdec ▸ hHon idA idB k s gq hk hR.1 hR.2.1 ht v hv⟩
    have hRawF : ∀ {k : ℕ} (_ : k ≤ q) {snap : RAMSnapshot numRegs} {s : R_re.σ.denote},
        InvN w (aEnc ℓ Pt) HB Δ q R_re.σ k snap s ∧ Reach k s →
        ∀ {bs : List Bool}, (∃ b : Bool, bs = BitCodec.encode b) →
          RAMPhaseRawHaltsAt (sessPrimSpec ℓ Pt + W) w RAMMacros.none T_re.finishP T_re.tFin
            (mkQ R_re.finish xF).qTotal ansW (fun _ _ => True) snap bs := by
      rintro k hk snap s ⟨hinv, hR⟩ _ ⟨b, rfl⟩; exact (hBrF hk hinv hR b).1 _ (fun _ _ _ _ _ => trivial)
    obtain ⟨hHaltI, hHaltS, hHaltF⟩ := nativeRC_phases_haltStep_of_raw_halts (sessPrimSpec ℓ Pt + W)
      hw0 hNE hBank hRawI
      (by intro _ _
          exact nativeRC_init_touched_lt e ansW E EC_re R_re cc FB HB dst xI xS xF Δ q le_rfl hWH
            hLI hΔI hDSI hInI rfl hDesI (fun _ _ => trivial) (hSerI 0) hXI_le hGenI hFitsI T_re.tInit hdstB)
      hRawS (by
        rintro k hk snap s ⟨hinv, hR⟩ htch _ ⟨t, ht, rfl⟩
        have hSerS0 := smRT_serNatOKPT_zero (spec := wireSpec J_re) (M := RAMMacros.none) hw3 FB _ HB
          (Hmax HB Δ q) cc.tS hFB1 t hblkSS
        have hDSS := desSerOKG_nativeRC_handle_34 w RAMMacros.none (aEnc ℓ Pt) Ans E EC_re R_re cc FB HB
          dst xI xS xF Δ q (35 * R_re.handle.cost + xS) hlS _ ((e2eSessionCodec ℓ Pt).rdec t)
          ((gameOf (SessG ℓ)).decR t) (smRTFitsTS ℓ Pt cc.tS t)
          (fun bs' r => bs' = (OracleRangeCodec.codec (G := SessG ℓ) t).encode ((e2eSessionCodec ℓ Pt).rdec t r))
          hWH hLS hΔS hDesS.1 k hk snap s hinv (BitCodec.encode t) ((e2eSessionCodec ℓ Pt).qenc t)
          (hInS_of t ht) ⟨t, ht, rfl, rfl⟩ (fun v hv => (hOutM k t s hk ht hR v hv).1)
          (hSerSHB t).toSerNatOKP (fun _ v _ hbs' => hbs' ▸ smRT_decR t v.1)
        intro _ _
        exact nativeRC_handle_touched_lt e ansW E EC_re R_re cc FB HB dst xI xS xF Δ q le_rfl hWH hLS
          hΔS hk ⟨hinv, htch⟩ hDSS (hInS_of t ht) ⟨t, ht, rfl, rfl⟩ hDesS
          (fun c ⟨hHBc, hRc⟩ => let ⟨_, _, eHp, _, _, _, eMem⟩ := serPreCode_exec c; ⟨eHp ▸ hHBc, eHp ▸ eMem ▸ hRc⟩)
          (fun c hRc hHBc => let ⟨_, _, eHp, _, eMem⟩ := pairLoadCode_exec dst c; ⟨eHp ▸ hHBc, eHp ▸ eMem ▸ hRc⟩)
          (fun v hv => (hOutM k t s hk ht hR v hv).1) hSerS0 (hXS_le k t s hk ht hR) hGenS
          (hFitsS k t s hk ht hR) T_re.tStep hdstB)
      hRawF (by
        rintro k hk snap s ⟨hinv, hR⟩ htch _ ⟨b, rfl⟩
        intro _ _
        exact nativeRC_finish_touched_lt e ansW E EC_re R_re cc FB HB dst xI xS xF Δ q le_rfl hWH hLF
          hΔF hk ⟨hinv, htch⟩ (hFinBundle k hk snap s hinv b) (hInF_of b) rfl hDesF (fun _ _ => trivial)
          (hSerF 0) (hXF_le k s b hk hR) hGenF (hFitsF k s b hk hR) T_re.tFin hdstB)
    exact ⟨fun k snap => k ≤ q ∧ ∃ s, (InvN w (aEnc ℓ Pt) HB Δ q R_re.σ k snap s ∧ Reach k s) ∧
        ∀ a ∈ snap.touched, a < B_ceil,
      ⟨ramPhaseHaltsStepAt_mono_post (fun _ _ ⟨s, _, hI⟩ => ⟨rfl, le_rfl, s, hI⟩) hHaltI, hBrI.2.1, hBrI.2.2⟩,
      fun fuel snap ⟨hfuel, s, hInvT⟩ gq hgq => by
        have hk : fuel < q := by omega
        exact ⟨ramPhaseHaltsStepAt_mono_post (fun _ _ ⟨s', hp, hI'⟩ =>
            let ⟨h1, h2, h3⟩ := hp gq rfl hgq; ⟨h1, h2, h3, Nat.le_of_lt hk, s', hI'⟩)
          (hHaltS hk hInvT ⟨gq, hgq, rfl⟩),
          (hBrS hk hInvT.1.1 hInvT.1.2 gq hgq).2.1, (hBrS hk hInvT.1.1 hInvT.1.2 gq hgq).2.2⟩,
      fun fuel snap ⟨hfuel, s, hInvT⟩ b =>
        ⟨hHaltF hfuel hInvT ⟨b, rfl⟩, (hBrF hfuel hInvT.1.1 hInvT.1.2 b).2.1,
         (hBrF hfuel hInvT.1.1 hInvT.1.2 b).2.2⟩⟩
  let Inv := fun x => Classical.choose (hAllX x); have hInvSpec := fun x => Classical.choose_spec (hAllX x)
  obtain ⟨hTr, htStepK⟩ := compileDynOuterSessRed_r_tStepK P.C P.K P.Dh P.encPt P.encT P.decT P.lam I w
    hw0 n_red q (atomicSpqrStateSplitTbl ℓ Pt w) qc R_dyn
  have htS : ∀ gq : (SessG ℓ).Domain, True → (BitCodec.encode gq).length ≤ n_red →
      T.tStep ≤ stepFuel w T.tStep T.tStepK (gameOf (SessG ℓ)) gq := fun gq _ _ => by
    change T.tStep ≤ stepFuel w T.tStep (oCompile P I hw0 n_red q qc R_dyn).tStepK (gameOf (SessG ℓ)) gq
    rw [htStepK]; simp [stepFuel]
  have hQG_sum : Q_init.qGame + q * Q_step.qGame + Q_fin.qGame ≤ q := by
    rw [hqG.1, hqG.2.2, Nat.zero_add, Nat.add_zero]; exact (Nat.mul_le_mul_left q hqG.2.1).trans (Nat.mul_one q).le
  refine
    { hr_lo := by rw [show T.r = 16 from hTr]; decide
      hr_hi := by rw [show T.r = 16 from hTr]; decide
      hProgBits := hStat.1, hProgLen := hStat.2
      hQOutSem := sessAdv1Spec_hQOutSem_of_qGame_le (Inv := Inv) le_rfl htS le_rfl hQG_sum
        (fun x _ => let ⟨hI, hS, hF⟩ := hInvSpec x
          ⟨⟨ramPhaseHaltsStepAt_mono_post (fun _ _ h => h.2) hI.1, hI.2.2⟩,
           fun fuel snap hInv gq _ hgq => let h := hS fuel snap hInv gq hgq; ⟨h.1, h.2.2⟩,
           fun fuel snap hInv b => let h := hF fuel snap hInv b; ⟨h.1, h.2.2⟩⟩)
      hPhases := ⟨T.tInit, T.tStep, T.tFin, Q_init, Q_step, Q_fin, Inv, le_rfl, htS, le_rfl,
        outerSess_totalTime_le_std (qep := qep) P I hw0 qc R_dyn hCostLift.1 hCostLift.2.1 hCostLift.2.2,
        hqPrimSum, by rw [hqG.1]; decide, hqG.2.1.trans (by decide), by rw [hqG.2.2]; decide,
        le_rfl, le_rfl, le_rfl, hWEx,
        fun x _ => let ⟨hI, hS, hF⟩ := hInvSpec x
          ⟨hI, fun fuel snap hInv gq _ hgq => hS fuel snap hInv gq hgq, hF⟩⟩ }

end OuterSessEngine

/-! ## §4. `#52` (`simDeliverForge`) & `#51` (`simFig8`) Local Query/Loop Lemmas -/

section SimHelpers

variable {ℓ qep q : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (P : SessPrimArgs ℓ Pt)

private theorem dfStepHaltedC_queries_le_one (idA idB : IdentityKey) :
    (dfStepHaltedC ℓ P.C P.K idA idB P.Dh P.encPt P.encT P.decT P.lam qep q).queries (fun _ => 1) (fun _ => 0) ≤ 1 := by
  let Γs : List (Ty (atomicSig ℓ Pt)) := [dfSendArgTH ℓ Pt, dfHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
  let Γc : List (Ty (atomicSig ℓ Pt)) := [.bool, .sum (dfRecvArgTH ℓ Pt) .bool, dfHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
  have hs : (dfSendStepHaltedC (C := P.C) (K := P.K) (Dh := P.Dh) (encPt := P.encPt) (encT := P.encT)
      (decT := P.decT) (lam := P.lam) idA idB qep q (Γ := Γs) (.var (.succ .zero)) (.fst (.var .zero))
      (.fst (.snd (.var .zero))) (.fst (.snd (.snd (.var .zero)))) (.snd (.snd (.snd (.var .zero))))).queries
      (fun _ => 1) (fun _ => 0) ≤ 1 := by
    simp only [dfSendStepHaltedC, dfDrawRqC, dfDrawRcOptC, stepKemFailSendPolyC, nextKemCandPolyC,
      Comp.queries, honestExchangeFailsPolyC_queries_zero,
      Computational.Proofs.Game.PromotedCostedReds.SimFig8WireSnap.mkPubAtomicC_queries]; omega
  have hr : Comp.queries (O := oOps P) (I := fig8SmIfaceDF ℓ Pt) (fun _ => 1) (fun _ => 0)
      (dfRecvHookC (Pt := Pt) (ℓ := ℓ) P.C P.K idA idB P.Dh P.encPt P.encT P.decT P.lam qep q) ≤ 1 :=
    dfRecvHookC_queries (Pt := Pt) (ℓ := ℓ) P.C P.K idA idB P.Dh P.encPt P.encT P.decT P.lam qep q
  have hc := (simDeliverForgeSendCorrSpec ℓ P.C P.K idA idB P.Dh P.encPt P.encT P.decT P.lam qep q).hcorr_q
    (Γ := Γc) (.fst (.var (.succ (.succ .zero)))) (.var .zero)
  simp only [dfStepHaltedC, wkTop1CompH, Comp.queries, Comp.renameM_queries] at hs hr hc ⊢; omega

private theorem noChalLoopsB_dfStepHaltedC (idA idB : IdentityKey) :
    noChalLoopsB (dfStepHaltedC ℓ P.C P.K idA idB P.Dh P.encPt P.encT P.decT P.lam qep q) = true := by
  have hHonEx : ∀ {Γ} (sE : Expr (oOps P) Γ BV512) (rE : Expr (oOps P) Γ BV256),
      noQueriesB (honestExchangeFailsPolyC (I := fig8SmIfaceDF ℓ Pt) (C := P.C) (K := P.K) (Dh := P.Dh)
        (encPt := P.encPt) (encT := P.encT) (decT := P.decT) (lam := P.lam) sE rE) = true :=
    fun _ _ => by simp [honestExchangeFailsPolyC, issue1275FixEsPolyC, swapChunk64StepC, noQueriesB]
  have hStepKem : ∀ {Γ} (trE : Expr (oOps P) Γ (kemTrackT ℓ Pt)) (qBE : Expr (oOps P) Γ .bool) (rqE : Expr (oOps P) Γ BV512),
      noChalLoopsB (stepKemFailSendPolyC q (I := fig8SmIfaceDF ℓ Pt) (C := P.C) (K := P.K) (Dh := P.Dh)
        (encPt := P.encPt) (encT := P.encT) (decT := P.decT) (lam := P.lam) trE qBE rqE) = true :=
    fun _ _ _ => noChalLoopsB_of_noQueriesB _ (by simp [stepKemFailSendPolyC, nextKemCandPolyC, noQueriesB, hHonEx])
  have hMkPub : ∀ {Γ} (inpE : Expr (oOps P) Γ (.prod (B 32) (.prod BV512 (.prod U32 (.opt (B 32)))))),
      noChalLoopsB (Computational.Proofs.Game.PromotedCostedReds.SimFig8WireSnap.mkPubAtomicC
        (C := P.C) (K := P.K) (Dh := P.Dh) (encPt := P.encPt) (encT := P.encT) (decT := P.decT) (lam := P.lam)
        (fig8SmIfaceDF ℓ Pt) inpE) = true :=
    fun _ => noChalLoopsB_of_noQueriesB _
      (by simp [Computational.Proofs.Game.PromotedCostedReds.SimFig8WireSnap.mkPubAtomicC,
        spqrSendAtomicC, wk1Comp, noQueriesB, noQueriesB_renComp, noQueriesB_liftCompEmpty P])
  have hSend : ∀ {Γ} (stE : Expr (oOps P) Γ (dfHaltedT ℓ Pt)) (qE : Expr (oOps P) Γ .bool)
      (m0E : Expr (oOps P) Γ PlainT) (chalE : Expr (oOps P) Γ (.opt PlainT)) (rE : Expr (oOps P) Γ (.opt BV512)),
      noChalLoopsB (dfSendStepHaltedC (C := P.C) (K := P.K) (Dh := P.Dh) (encPt := P.encPt) (encT := P.encT)
        (decT := P.decT) (lam := P.lam) idA idB qep q stE qE m0E chalE rE) = true :=
    fun _ _ _ _ _ => by simp [dfSendStepHaltedC, dfDrawRqC, dfDrawRcOptC, noChalLoopsB, hStepKem, hMkPub]
  have hGhost : ∀ {Γ} (gE : Expr (oOps P) Γ (ghostChainT ℓ Pt)) (iE : Expr (oOps P) Γ .nat),
      noChalLoopsB (ghostAcceptC (fig8SmIfaceDF ℓ Pt) gE iE) = true :=
    fun _ _ => noChalLoopsB_of_noQueriesB _ (by simp [ghostAcceptC, eraseFirstNatC, noQueriesB])
  have hOnAcc : ∀ (Lq : ℕ) {Γ} (sE : Expr (oOps P) Γ (simBaseT ℓ Pt)) (ci?E : Expr (oOps P) Γ (.opt .nat))
      (pkE : Expr (oOps P) Γ ReductionDsl.PK) (qBE : Expr (oOps P) Γ .bool) (wE : Expr (oOps P) Γ (B 32))
      (isDelE : Expr (oOps P) Γ .bool) (tE iE : Expr (oOps P) Γ .nat) (mE : Expr (oOps P) Γ PlainT)
      (pq'E : Expr (oOps P) Γ (B 32)),
      noChalLoopsB (fwdOnAcceptC P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep Lq sE ci?E pkE qBE wE isDelE tE iE
        mE pq'E) = true :=
    fun _ _ _ _ _ _ _ _ _ _ _ => by simp [fwdOnAcceptC, modifyChainAcceptC, noChalLoopsB, hGhost]
  have hEvalCKS : ∀ (Lq T Kc B_cap : ℕ) {Γ} (sCE : Expr (oOps P) Γ (simFullT ℓ Pt))
      (qBE : Expr (oOps P) Γ .bool) (wE : Expr (oOps P) Γ (B 32))
      (cE c'E : Expr (oOps P) Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))),
      noChalLoopsB (fwdEvalCKSC P.C P.K idA idB P.Dh P.encPt P.encT P.decT P.lam Lq T Kc B_cap sCE qBE wE cE c'E) = true :=
    fun _ _ _ _ _ _ _ _ _ _ => noChalLoopsB_of_noQueriesB _
      (by simp [fwdEvalCKSC, knownSeedDecryptAtomicFastC, knownSeedBAtomicFastC, candFinishIterC, chainSeedIterC, noQueriesB])
  have hParse : ∀ (Bc : ℕ) {Γ} (qBE : Expr (oOps P) Γ .bool) (pqE wE : Expr (oOps P) Γ (B 32)),
      noChalLoopsB (parseRecvAtomicC (C := P.C) (K := P.K) (Dh := P.Dh) (encPt := P.encPt) (encT := P.encT)
        (decT := P.decT) (lam := P.lam) (fig8SmIfaceDF ℓ Pt) idA idB Bc qBE pqE wE) = true :=
    fun _ _ _ _ _ => noChalLoopsB_of_noQueriesB _
      (by simp [parseRecvAtomicC, parseRecvRawAtomicC, spqrRecvAtomicC, wk1Comp, noQueriesB,
        noQueriesB_renComp, noQueriesB_liftCompEmpty P])
  have hHook : ∀ {Γ} (stE : Expr (oOps P) Γ (dfStepT ℓ Pt)) (qBE : Expr (oOps P) Γ .bool)
      (wE : Expr (oOps P) Γ (B 32)) (isDelE : Expr (oOps P) Γ .bool) (ci?E : Expr (oOps P) Γ (.opt .nat))
      (pkE : Expr (oOps P) Γ ReductionDsl.PK) (pq'E : Expr (oOps P) Γ (B 32))
      (honestCE : Expr (oOps P) Γ (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt))))
      (c'E : Expr (oOps P) Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))),
      noChalLoopsB (fwdHookC P.C P.K idA idB P.Dh P.encPt P.encT P.decT P.lam qep q stE qBE wE isDelE ci?E pkE
        pq'E honestCE c'E) = true :=
    fun _ _ _ _ _ _ _ _ _ => by simp [fwdHookC, fwdAnswerC, fwdResyncC, fwdProbeC, noChalLoopsB, hOnAcc, hEvalCKS]
  have hNew : noChalLoopsB (fwdRecvNewC (Pt := Pt) (ℓ := ℓ) P.C P.K idA idB P.Dh P.encPt P.encT P.decT P.lam qep q) = true := by
    simp [fwdRecvNewC, fwdEvictC, fwdAnswerC, fwdProbeC, noChalLoopsB, hOnAcc, hHook]
  have hSame : noChalLoopsB (fwdRecvSameC (Pt := Pt) (ℓ := ℓ) P.C P.K idA idB P.Dh P.encPt P.encT P.decT P.lam qep q) = true := by
    simp [fwdRecvSameC, noChalLoopsB, hHook]
  have hRecv : noChalLoopsB (dfRecvHookC (Pt := Pt) (ℓ := ℓ) P.C P.K idA idB P.Dh P.encPt P.encT P.decT P.lam qep q) = true := by
    simp [dfRecvHookC, fwdRecvDispatchC, noChalLoopsB, noChalLoopsB_renComp, hParse, hNew, hSame]
  have hCorr : ∀ {Γ} (stE : Expr (oOps P) Γ (dfSendCorrStateT ℓ Pt)) (qE : Expr (oOps P) Γ .bool),
      noChalLoopsB (dfCorrStepC (C := P.C) (K := P.K) (Dh := P.Dh) (encPt := P.encPt) (encT := P.encT)
        (decT := P.decT) (lam := P.lam) idA idB q stE qE) = true :=
    fun _ _ => by simp [dfCorrStepC, noChalLoopsB]
  simp [dfStepHaltedC, simDeliverForgeSendCorrSpec, wkTop1CompH, noChalLoopsB, noChalLoopsB_renameM,
    hSend, hRecv, hCorr]

private theorem noChalLoopsB_simFig8HaltedRawStepCExt :
    noChalLoopsB (simFig8HaltedRawStepCExt (ℓ := ℓ) (Pt := Pt) P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q) = true := by
  have hStepKem : ∀ {Γ} trE qBE rqE, noChalLoopsB (stepKemFailSendFig8C (ℓ := ℓ) (Pt := Pt) (C := P.C) (K := P.K)
      (Dh := P.Dh) (encPt := P.encPt) (encT := P.encT) (decT := P.decT) (lam := P.lam) q trE qBE rqE (Γ := Γ)) = true :=
    fun _ _ _ => noChalLoopsB_liftCoinToFig8C _
  have hMkPub : ∀ {Γ} idA idB sBaseE qBE rqE pnE, noChalLoopsB
      (Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto.mkPubAtomicC (ℓ := ℓ) (Pt := Pt)
        (C := P.C) (K := P.K) (Dh := P.Dh) (encPt := P.encPt) (encT := P.encT) (decT := P.decT) (lam := P.lam)
        (fig8SmIface ℓ Pt) idA idB sBaseE qBE rqE pnE (Γ := Γ)) = true := fun _ _ _ _ _ _ => rfl
  have hSendQ : ∀ {Γ} qBE m0E chalE pubE rkE, noChalLoopsB (simSendQueryC (ℓ := ℓ) (Pt := Pt) (C := P.C) (K := P.K)
      (Dh := P.Dh) (encPt := P.encPt) (encT := P.encT) (decT := P.decT) (lam := P.lam) qBE m0E chalE pubE rkE (Γ := Γ)) = true :=
    fun _ _ _ _ _ => rfl
  have hKnown : ∀ {Γ} L Kc sE qBE iE ctE, noChalLoopsB (knownSeedBAtomicFastC (ℓ := ℓ) (Pt := Pt) (C := P.C) (K := P.K)
      (Dh := P.Dh) (encPt := P.encPt) (encT := P.encT) (decT := P.decT) (lam := P.lam) (fig8SmIface ℓ Pt)
      L Kc sE qBE iE ctE (Γ := Γ)) = true := fun _ _ _ _ _ _ => rfl
  have hOnAcc : ∀ {Γ} L qep0 inpE, noChalLoopsB (onAcceptPureAtomicC (ℓ := ℓ) (Pt := Pt) (C := P.C) (K := P.K)
      (Dh := P.Dh) (encPt := P.encPt) (encT := P.encT) (decT := P.decT) (lam := P.lam) L qep0 inpE (Γ := Γ)) = true :=
    fun _ _ _ => rfl
  have hOnAns : ∀ {Γ} L qep0 inpE, noChalLoopsB (onAnswerPureAtomicC (ℓ := ℓ) (Pt := Pt) (C := P.C) (K := P.K)
      (Dh := P.Dh) (encPt := P.encPt) (encT := P.encT) (decT := P.decT) (lam := P.lam) L qep0 inpE (Γ := Γ)) = true :=
    fun _ _ _ => rfl
  have hParse : ∀ {Γ} idA idB Bc qBE pqE wE, noChalLoopsB (parseRecvAtomicC (ℓ := ℓ) (Pt := Pt) (C := P.C) (K := P.K)
      (Dh := P.Dh) (encPt := P.encPt) (encT := P.encT) (decT := P.decT) (lam := P.lam) (fig8SmIface ℓ Pt)
      idA idB Bc qBE pqE wE (Γ := Γ)) = true := fun _ _ _ _ _ _ => rfl
  simp only [simFig8HaltedRawStepCExt, simFig8HaltedStepSendCExt, simFig8HaltedSendHookCExt,
    simFig8StepCorrCExt, semFwdHookAtomicCExt, recvSameBranchAtomicCExt, recvNewOfFwdCExt,
    recvHookOfBranchesCExt, evalCKSAtomicCExt, knownSeedDecryptAtomicFastCExt, semResyncAtomicCExt,
    semFwdAnswerAtomicCExt, callSub1C, callSub2C, ReductionDsl.AtomicUnifBase.sort, noChalLoopsB,
    noChalLoopsB_liftStaticC, noChalLoopsB_renameM, hStepKem, hMkPub, hSendQ, hKnown, hOnAcc,
    hOnAns, hParse, Bool.and_self]

private theorem simFig8HaltedRawStepC_queries_le_one (qep' : ℕ) :
    (simFig8HaltedRawStepC (Pt := Pt) ℓ P.C P.K defaultIdKey defaultIdKey P.Dh P.encPt P.encT P.decT P.lam
      qep' q).queries (fun _ => 1) (fun _ => 0) ≤ 1 := by
  unfold simFig8HaltedRawStepC
  let fwdSpec := simFig8FwdHookSpec (Pt := Pt) ℓ P.C P.K defaultIdKey defaultIdKey P.Dh P.encPt P.encT P.decT P.lam qep' q
  let sameSpec := simFig8RecvSameSpec (Pt := Pt) ℓ P.C P.K defaultIdKey defaultIdKey P.Dh P.encPt P.encT P.decT P.lam qep' q
  let newSpec := simFig8RecvNewSpec_of_fwd P.C P.K P.Dh P.encPt P.encT P.decT P.lam defaultIdKey defaultIdKey
    qep' q fwdSpec.comp fwdSpec.hq fwdSpec.hcost fwdSpec.hdesc fwdSpec.heval
  have hSendQ : (simFig8HaltedStepSendC (ℓ := ℓ) (Pt := Pt) (C := P.C) (K := P.K) (Dh := P.Dh)
      (encPt := P.encPt) (encT := P.encT) (decT := P.decT) (lam := P.lam) defaultIdKey defaultIdKey
      qep' q).queries (fun _ => 1) (fun _ => 0) ≤ 1 := by
    have hStepKemQ : ∀ {Γ} trE qBE rqE,
        (stepKemFailSendFig8C (ℓ := ℓ) (Pt := Pt) (C := P.C) (K := P.K) (Dh := P.Dh) (encPt := P.encPt)
          (encT := P.encT) (decT := P.decT) (lam := P.lam) q trE qBE rqE (Γ := Γ)).queries
          (fun _ => 1) (fun _ => 0) = 0 := by
      intro _ _ _ _; unfold stepKemFailSendFig8C
      have hLift0 : ∀ {Γ₀ τ₀} (c : Comp (oOps P) (coinOnlyIface ℓ Pt) Γ₀ τ₀),
          (liftCoinToFig8C (ℓ := ℓ) (Pt := Pt) c).queries (fun _ => 1) (fun _ => 0) = 0 := by
        intro _ _ c; induction c with | query g _ => exact nomatch g | _ => simp [liftCoinToFig8C, Comp.queries, *]
      exact hLift0 _
    let Γu := Ty.prod .bool (.prod PlainT (.prod (.opt PlainT) (.opt BV512))) :: [simHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
    have hh : (simFig8HaltedSendHookC (ℓ := ℓ) (Pt := Pt) (C := P.C) (K := P.K) (Dh := P.Dh)
        (encPt := P.encPt) (encT := P.encT) (decT := P.decT) (lam := P.lam) defaultIdKey defaultIdKey
        qep' q (Γ := Γu) .v1 (.fst .v0) (.fst (.snd .v0)) (.fst (.snd (.snd .v0))) (.snd (.snd (.snd .v0)))).queries
        (fun _ => 1) (fun _ => 0) ≤ 1 := by
      dsimp only [simFig8HaltedSendHookC, ReductionDsl.AtomicUnifBase.sort]
      simp only [Comp.queries, hStepKemQ,
        Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto.mkPubAtomicC_queries, simSendQueryC_queries]; omega
    dsimp only [simFig8HaltedStepSendC]
    generalize simFig8HaltedSendHookC (C := P.C) (K := P.K) (Dh := P.Dh) (encPt := P.encPt) (encT := P.encT)
      (decT := P.decT) (lam := P.lam) defaultIdKey defaultIdKey qep' q (Γ := Γu) _ _ _ _ _ = ch at hh ⊢
    dsimp only [Comp.queries] at hh ⊢; omega
  have hCorrQ := simFig8StepCorrC_queries (ℓ := ℓ) (Pt := Pt) (C := P.C) (K := P.K) (Dh := P.Dh)
    (encPt := P.encPt) (encT := P.encT) (decT := P.decT) (lam := P.lam) defaultIdKey defaultIdKey q
  have hRecvQ := recvHookOfBranchesC_queries P.C P.K P.Dh P.encPt P.encT P.decT P.lam defaultIdKey defaultIdKey q
    sameSpec.comp newSpec.comp (fun _ => 1) (fun _ => 0)
  have hDispLe : ∀ cSend cCorr cRecv,
      (simHaltedStepDispatchC (ℓ := ℓ) (Pt := Pt) (I' := fig8SmIface ℓ Pt) (C := P.C) (K := P.K)
        (Dh := P.Dh) (encPt := P.encPt) (encT := P.encT) (decT := P.decT) (lam := P.lam) q
        cSend cCorr cRecv).queries (fun _ => 1) (fun _ => 0) ≤
      max (max (cSend.queries (fun _ => 1) (fun _ => 0)) (cCorr.queries (fun _ => 1) (fun _ => 0)))
        (cRecv.queries (fun _ => 1) (fun _ => 0)) := fun _ _ _ => by
    simp only [simHaltedStepDispatchC, callSub1C, wkTop1Comp, callSub2C, Comp.wkTop2, Comp.queries,
      Comp.renameM_queries]; omega
  exact (hDispLe _ _ _).trans
    (Nat.max_le.2 ⟨Nat.max_le.2 ⟨hSendQ, hCorrQ⟩, hRecvQ.le.trans (Nat.max_le.2 ⟨newSpec.hq, sameSpec.hq⟩)⟩)

private theorem noChal_dfInitFin :
    noChalLoopsB (simDeliverForgeInitHaltedC (ℓ := ℓ) (Pt := Pt) P.C P.K P.Dh P.encPt P.encT P.decT P.lam) = true ∧
    noChalLoopsB (simDeliverForgeFinishHaltedC (ℓ := ℓ) (Pt := Pt) P.C P.K P.Dh P.encPt P.encT P.decT P.lam) = true ∧
    QueriesIn (I := withAtomicSmp (fig8SmIfaceDF ℓ Pt)) (fun _ => False)
      (simDeliverForgeInitHaltedC (ℓ := ℓ) (Pt := Pt) P.C P.K P.Dh P.encPt P.encT P.decT P.lam) ∧
    QueriesIn (I := withAtomicSmp (fig8SmIfaceDF ℓ Pt)) (fun _ => False)
      (simDeliverForgeFinishHaltedC (ℓ := ℓ) (Pt := Pt) P.C P.K P.Dh P.encPt P.encT P.decT P.lam) :=
  ⟨by simp [simDeliverForgeInitHaltedC, atomicDraw256, noChalLoopsB], rfl, ⟨trivial, trivial⟩, trivial⟩

private theorem noChal_f8InitFin :
    noChalLoopsB (simFig8HaltedInitC (ℓ := ℓ) (Pt := Pt) P.C P.K P.Dh P.encPt P.encT P.decT P.lam) = true ∧
    noChalLoopsB (simFig8HaltedFinishC (ℓ := ℓ) (Pt := Pt) P.C P.K P.Dh P.encPt P.encT P.decT P.lam) = true ∧
    QueriesIn (I := withAtomicSmp (fig8SmIface ℓ Pt)) (fun _ => False)
      (simFig8HaltedInitC (ℓ := ℓ) (Pt := Pt) P.C P.K P.Dh P.encPt P.encT P.decT P.lam) ∧
    QueriesIn (I := withAtomicSmp (fig8SmIface ℓ Pt)) (fun _ => False)
      (simFig8HaltedFinishC (ℓ := ℓ) (Pt := Pt) P.C P.K P.Dh P.encPt P.encT P.decT P.lam) ∧
    (simFig8HaltedInitC (ℓ := ℓ) (Pt := Pt) P.C P.K P.Dh P.encPt P.encT P.decT P.lam).queries (fun _ => 1) (fun _ => 0) = 0 ∧
    (simFig8HaltedFinishC (ℓ := ℓ) (Pt := Pt) P.C P.K P.Dh P.encPt P.encT P.decT P.lam).queries (fun _ => 1) (fun _ => 0) = 0 :=
  ⟨rfl, rfl, ⟨trivial, trivial⟩, trivial, rfl, rfl⟩

end SimHelpers

/-! ## §5. Exported `#52` (`simDeliverForge`) & `#51` (`simFig8`) Slack Closers -/

section ExportedClosers

attribute [local irreducible]
  WireQDom compileDynOuterSessRed gsupp wireEval DFChalNatInv F8ChalNatInv liftSessReC
  Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift.liftSessReC
  dfStepHaltedCExt simDeliverForgeInitHaltedC dfStepHaltedC
  simDeliverForgeFinishHaltedC simFig8HaltedRawStepCExt
  simFig8HaltedInitC simFig8HaltedRawStepC simFig8HaltedFinishC

private theorem dynSimDeliverForge_sessAdv1Spec_closed_budget_at {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hnMin : sessionWireMin ≤ n_red) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (ansSess : (SessG ℓ).Domain → ℕ) (hAns : ∀ gq, sessGameAnsBudget ℓ qep gq ≤ ansSess gq)
    (P : SessPrimArgs ℓ Pt) (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt P.C P.K P.Dh P.encPt P.encT P.decT P.lam)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) P.C P.K P.Dh P.encPt P.encT P.decT P.lam
      (extractPtPrfBaseIface ℓ Pt)) (xSFig8 : ℕ) :
    SessAdv1Spec ℓ Pt (SessG ℓ) (Fig8DFG Pt ℓ) ansSess n_red (sessFig8DFAnsCap ℓ q n_red)
      (sessQueryMaxF8 ℓ n_red) ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn w n_red q q
      (ratchetCostBudgetN q (qep + 1)) (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      primImpl (dynSessionRAMRedsTight ℓ Pt P.C P.K P.Dh P.encPt P.encT P.decT P.lam w
        (pos_of_ramWordWindow hWin) n_red qep q hop2PrgParams hop2PrfParams xSFig8).simDeliverForge
      (fun _ => True) (sessFig8DFQPred ℓ n_red) (SessHonestAns (sessRefuseCtCap ℓ) w)
      (fun pq => sessAllPrimCap ℓ pq.1) := by
  let hw0 := pos_of_ramWordWindow hWin
  let R_ext := dynSimDeliverForgeRealExt (ℓ := ℓ) (Pt := Pt) P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q
  let R_dyn := elimDynRed (oSL P) R_ext
  let qc := dfSessQueryCodeAll_opCap (ℓ := ℓ) (Pt := Pt) (C := P.C) (K := P.K) (Dh := P.Dh)
    (encPt := P.encPt) (encT := P.encT) (decT := P.decT) (lam := P.lam) w hw0 (sessOpAnsCap ℓ)
    (fig8DFAnsCap ℓ q n_red) fig8CapNat
  have hRdyn_eq : dynSimDeliverForge (Pt := Pt) (ℓ := ℓ) P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q = R_dyn := by
    dsimp only [dynSimDeliverForge, R_dyn, R_ext]; rw [dynSimDeliverForgeExt_eq_real hℓ]
  have hT_eq : (dynSessionRAMRedsTight ℓ Pt P.C P.K P.Dh P.encPt P.encT P.decT P.lam w hw0 n_red qep q
      hop2PrgParams hop2PrfParams xSFig8).simDeliverForge = oCompile P (fig8SmIfaceDF ℓ Pt) hw0 n_red q qc R_dyn :=
    congrArg (oCompile P (fig8SmIfaceDF ℓ Pt) hw0 n_red q qc) hRdyn_eq
  refine sessAdv1Spec_congr_R hT_eq ?_
  have hPt := (ptBitsOf_spec hPtF).2
  have hcapOp := fits_sessOpAnsCap (ℓ := ℓ) (fits_outerPrimCap hWin hℓ)
  have hcapTag := fits_fig8DFAnsCap hWin hℓ hq32 hW; have hcapNat := fits_fig8CapNat hWin
  have hqcCC := dfSessQueryCodeAll_opCap_canonClamp (ℓ := ℓ) (B := 35) (C := P.C) (K := P.K) (Dh := P.Dh)
    (encPt := P.encPt) (encT := P.encT) (decT := P.decT) (lam := P.lam) hw0 hcapOp hcapTag hcapNat hLaw hPt
  have hPkg : OuterSessTargetPkg P hWin (fig8SmDFWireBij ℓ Pt)
      (dfChalQC_tight w hw0 (fig8DFAnsCap ℓ q n_red) fig8CapNat) _
      (sessFig8DFAnsCap ℓ q n_red) (fig8DFAnsCap ℓ q n_red) :=
    { hSplit := fig8DFG_sigma_split
      hansG_hi := fun g₀ _ => by cases g₀ <;> exact le_rfl
      hNE_W := shortAnsNonemptyAt_optRange fig8DFG_sigma_split (fun gq => by
        rcases gq with ((((_ | _) | _) | _) | _) | _ <;> exact ⟨none, by rw [encode_option_none_len]⟩)
        (sessFig8DFAnsCap_pos ℓ q n_red)
      clFn := dfClampFn hw0 fig8CapNat
      hA_clamp := dfAnsA₀_to_A_clamp hw0 hcapTag hcapNat
      hAnsEq := dfAnsA₀_eq_on_nonChal (sessOpAnsCap ℓ) _
      hClEq := dfClampFn_eq_on_nonChal hw0
      hqcOK := dfSessQueryCodeAll_opCap_ok (B := 35) hw0 hcapOp hcapTag hcapNat hLaw hPt RAMMacros.none
      hqcClamp := hqcCC.1
      hEC_fn := dfSessAllExtCodeC_extOKCHaltOn_closed hWin hcapOp hcapTag hcapNat hLaw hPt RAMMacros.none _ _
      hqcCanFn := fun Q_dom qBufOK hqBuf => hqcCC.2 _ Q_dom qBufOK hqBuf }
  have hDFIF := noChal_dfInitFin (ℓ := ℓ) (Pt := Pt) P
  have hInvEq : min (min qep (q + 4)) (q + 4) = min qep (q + 4) := by omega
  let Extra := dfExtra (ℓ := ℓ) (Pt := Pt) (DFChalNatInv (min qep (q + 4)))
  have hExI := dfExtra_chalNat_init (ℓ := ℓ) (n := n_red) (q := q) hWin P.C P.K P.Dh P.encPt P.encT P.decT P.lam (min qep (q + 4))
  have hExS := dfExtra_chalNat_step (ℓ := ℓ) (n := n_red) (qep := qep) (q := q) hWin P.C P.K P.Dh P.encPt
    P.encT P.decT P.lam (fun idA idB s qv hHon => by
      rw [← liftSessReC_eq_dfsokLift P (fig8SmIfaceDF ℓ Pt) hw0]
      exact dfStepHaltedC_honestSerLe hw0 P.C P.K idA idB P.Dh P.encPt P.encT P.decT P.lam (min qep (q + 4)) q _
        (.cons s (.cons qv .nil)) hHon)
  exact outerSess_sim_closed_budget_core P hWin hPtF hℓ hW ansSess hAns (fig8SmDFWireBij ℓ Pt)
    (dfChalQC_tight w hw0 (fig8DFAnsCap ℓ q n_red) fig8CapNat) _
    (sessFig8DFAnsCap ℓ q n_red) (fig8DFAnsCap ℓ q n_red) (sessFig8DFQPred ℓ n_red) primImpl hPkg R_ext
    (hT_eq ▸ dynSessionRAMRedsTight_simDeliverForge_static_closed hWin hℓ hW (ptBitsOf_spec hPtF).1
      P.C P.K P.Dh P.encPt P.encT P.decT P.lam hw0 hop2PrgParams hop2PrfParams xSFig8)
    (by change RedOps _ R_dyn; rw [← hRdyn_eq]; exact dynSimDeliverForge_redOps P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q)
    ⟨by rw [← noChalLoopsB_instDynComp (oSL P) defaultIdKey defaultIdKey]
        dsimp only [R_ext, dynSimDeliverForgeRealExt]; rw [instDynComp_liftStaticC]; exact hDFIF.1,
     by rw [← noChalLoopsB_instDynComp (oSL P) defaultIdKey defaultIdKey]
        change noChalLoopsB (instDynRed (oSL P) defaultIdKey defaultIdKey R_ext).handle = true
        rw [instDynRed_dynSimDeliverForgeRealExt_handle hℓ]
        exact noChalLoopsB_dfStepHaltedC P defaultIdKey defaultIdKey,
     by rw [← noChalLoopsB_instDynComp (oSL P) defaultIdKey defaultIdKey]
        dsimp only [R_ext, dynSimDeliverForgeRealExt]; rw [instDynComp_liftStaticC]; exact hDFIF.2.1⟩
    (by change (liftSessBaseRed ℓ Pt (Fig8DFG Pt ℓ) P.C P.K P.Dh P.encPt P.encT P.decT P.lam (fig8SmIfaceDF ℓ Pt)
          R_dyn).totalQueries _ _ _ ≤ _
        rw [liftSessBaseRed_totalQueries, ← hRdyn_eq]
        exact dynSimDeliverForge_wOpSamp_le P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q)
    ⟨by dsimp only [instDynRed, R_ext, dynSimDeliverForgeRealExt]; rw [instDynComp_liftStaticC]
        exact simDeliverForgeInitHaltedC_queries_zero P.C P.K P.Dh P.encPt P.encT P.decT P.lam (fun _ => 1),
     by rw [instDynRed_dynSimDeliverForgeRealExt_handle hℓ]
        exact dfStepHaltedC_queries_le_one P defaultIdKey defaultIdKey,
     by dsimp only [instDynRed, R_ext, dynSimDeliverForgeRealExt]; rw [instDynComp_liftStaticC]
        exact simDeliverForgeFinishHaltedC_queries_zero P.C P.K P.Dh P.encPt P.encT P.decT P.lam (fun _ => 1)⟩
    (by have h0 := noLIds_dynSimDeliverForgeExt (ℓ := ℓ) (Pt := Pt) P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q
        dsimp only at h0; rwa [dynSimDeliverForgeExt_eq_real hℓ] at h0)
    (by have hStatEq : instDynRed (oSL P) defaultIdKey defaultIdKey R_ext =
          (v1SessionRedsHaltedClamped (Pt := Pt) ℓ P.C P.K defaultIdKey defaultIdKey P.Dh P.encPt P.encT P.decT P.lam qep q).simDeliverForge := by
          dsimp only [oSL, R_ext]; rw [← dynSimDeliverForgeExt_eq_real hℓ, dynSimDeliverForge_inst]
        rw [hStatEq]; exact simDeliverForgeClamped_cost_le (ℓ := ℓ) (Pt := Pt) (qep := qep) hq32 P.C P.K defaultIdKey
          defaultIdKey P.Dh P.encPt P.encT P.decT P.lam)
    (DFReach ℓ q) Extra (fun hk hR => dfReach_valFitsW hWin.1 hℓ hq32 hk hR)
    (fun idA idB => dynSimDeliverForge_outerSessPremises_extra hWin hLaw hPtF hℓ hq32 hW P.C P.K idA idB
      P.Dh P.encPt P.encT P.decT P.lam Extra hExI (hExS idA idB))
    (fun idA idB => dynSimDeliverForge_sessHonestAns hWin hLaw hPtF hℓ hq32 hW P.C P.K idA idB P.Dh P.encPt P.encT P.decT P.lam)
    (fun idA idB => by dsimp only [instDynRed, R_ext, dynSimDeliverForgeRealExt]; rw [instDynComp_liftStaticC]; exact hDFIF.2.2.1)
    (fun idA idB => by dsimp only [instDynRed, R_ext, dynSimDeliverForgeRealExt]; rw [instDynComp_liftStaticC]; exact hDFIF.2.2.2)
    (fun idA idB k s t hk hR hEx ht hW_min hqep_min => by
      rw [instDynRed_dynSimDeliverForgeRealExt_handle hℓ]
      have h0 := dfStepHaltedC_compQFit_minQep (qep := min qep (q + 4)) hWin hLaw hPtF hnMin hℓ hq32 hk
        hW_min hqep_min P.C P.K idA idB P.Dh P.encPt P.encT P.decT P.lam t ht s hR hEx.1
      dsimp only at h0; rw [liftSessReC_eq_dfsokLift P (fig8SmIfaceDF ℓ Pt) hw0] at h0; rwa [hInvEq] at h0)
    (fun idA idB k s t hk hR hEx ht hW_min hqep_min => by
      rw [instDynRed_dynSimDeliverForgeRealExt_handle hℓ]
      have h0 := dfStepHaltedC_qpred (qep := min qep (q + 4)) hWin hLaw hPtF hnMin hℓ hq32 hk
        hW_min hqep_min P.C P.K idA idB P.Dh P.encPt P.encT P.decT P.lam t ht s hR hEx.1 (hInvEq.symm ▸ hEx.2)
      dsimp only at h0; rwa [hInvEq] at h0) hq32

private theorem dynSimFig8_sessAdv1Spec_closed_budget_at {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hnMin : sessionWireMin ≤ n_red) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (ansSess : (SessG ℓ).Domain → ℕ) (hAns : ∀ gq, sessGameAnsBudget ℓ qep gq ≤ ansSess gq)
    (P : SessPrimArgs ℓ Pt) (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt P.C P.K P.Dh P.encPt P.encT P.decT P.lam)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) P.C P.K P.Dh P.encPt P.encT P.decT P.lam
      (extractPtPrfBaseIface ℓ Pt)) (xSFig8 : ℕ) :
    SessAdv1Spec ℓ Pt (SessG ℓ) (Fig8G Pt ℓ) ansSess n_red (sessFig8AnsCap ℓ q n_red)
      (sessQueryMaxF8 ℓ n_red) ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn w n_red q q
      (ratchetCostBudgetN q (qep + 1)) (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      primImpl (dynSessionRAMRedsTight ℓ Pt P.C P.K P.Dh P.encPt P.encT P.decT P.lam w
        (pos_of_ramWordWindow hWin) n_red qep q hop2PrgParams hop2PrfParams xSFig8).simFig8
      (fun _ => True) (sessFig8QPred ℓ n_red) (SessHonestAns (sessRefuseCtCap ℓ) w)
      (fun pq => sessAllPrimCap ℓ pq.1) := by
  let hw0 := pos_of_ramWordWindow hWin
  let R_ext := dynSimFig8RealExt (ℓ := ℓ) (Pt := Pt) P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q
  let R_dyn := elimDynRed (oSL P) R_ext
  let qc := f8SessQueryCodeAll_opCap (ℓ := ℓ) (Pt := Pt) (C := P.C) (K := P.K) (Dh := P.Dh)
    (encPt := P.encPt) (encT := P.encT) (decT := P.decT) (lam := P.lam) w hw0 (sessOpAnsCap ℓ)
    (fig8AnsCap ℓ q n_red) fig8CapNat
  have hExt : dynSimFig8Ext (Pt := Pt) (ℓ := ℓ) P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q = R_ext := by
    dsimp only [dynSimFig8Ext, R_ext, dynSimFig8RealExt]; simp only [hℓ, ↓reduceIte]
  have hRdyn_eq : dynSimFig8 (Pt := Pt) (ℓ := ℓ) P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q = R_dyn := by
    dsimp only [dynSimFig8, R_dyn, R_ext]; rw [dynSimFig8Ext_eq_real hℓ]
  have hT_eq : (dynSessionRAMRedsTight ℓ Pt P.C P.K P.Dh P.encPt P.encT P.decT P.lam w hw0 n_red qep q
      hop2PrgParams hop2PrfParams xSFig8).simFig8 = oCompile P (fig8SmIface ℓ Pt) hw0 n_red q qc R_dyn :=
    congrArg (oCompile P (fig8SmIface ℓ Pt) hw0 n_red q qc) hRdyn_eq
  refine sessAdv1Spec_congr_R hT_eq ?_
  have hPt := (ptBitsOf_spec hPtF).2
  have hcapOp := fits_sessOpAnsCap (ℓ := ℓ) (fits_outerPrimCap hWin hℓ)
  have hcapTag := fits_fig8AnsCap hWin hℓ hq32 hW; have hcapNat := fits_fig8CapNat hWin
  have hqcCC := f8SessQueryCodeAll_opCap_canonClamp (ℓ := ℓ) (B := 35) (C := P.C) (K := P.K) (Dh := P.Dh)
    (encPt := P.encPt) (encT := P.encT) (decT := P.decT) (lam := P.lam) hw0 hcapOp hcapTag hcapNat hLaw hPt
  have hPkg : OuterSessTargetPkg P hWin (fig8SmWireBij ℓ Pt)
      (f8ChalQC_tight35 w hw0 (fig8AnsCap ℓ q n_red) fig8CapNat) _
      (sessFig8AnsCap ℓ q n_red) (fig8AnsCap ℓ q n_red) :=
    { hSplit := fig8G_sigma_split
      hansG_hi := by rintro (_ | _ | _ | _ | _) _ <;> exact le_rfl
      hNE_W := shortAnsNonemptyAt_optRange fig8G_sigma_split (fun gq => by
        rcases gq with (((_ | _) | _) | _) | _ <;> exact ⟨none, by rw [encode_option_none_len]⟩)
        (fun gq => by rcases gq with ((((_ | _) | _) | _) | _) <;> dsimp only [sessFig8AnsCap] <;> omega)
      clFn := fig8ClampFn hw0 fig8CapNat
      hA_clamp := fig8AnsA₀_to_A_clamp hw0 hcapTag hcapNat
      hAnsEq := fig8AnsA₀_eq_on_nonChal (sessOpAnsCap ℓ) _
      hClEq := fig8ClampFn_eq_on_nonChal hw0
      hqcOK := f8SessQueryCodeAll_opCap_ok (B := 35) hw0 hcapOp hcapTag hcapNat hLaw hPt RAMMacros.none
      hqcClamp := hqcCC.1
      hEC_fn := f8SessAllExtCodeC_extOKCHaltOn_closed hWin hcapOp hcapTag hcapNat hLaw hPt RAMMacros.none _ _
      hqcCanFn := fun Q_dom qBufOK hqBuf => hqcCC.2 _ Q_dom qBufOK hqBuf }
  have hF8IF := noChal_f8InitFin (ℓ := ℓ) (Pt := Pt) P
  have hInst := dynSimFig8_inst (Pt := Pt) (ℓ := ℓ) P.C P.K P.Dh P.encPt P.encT P.decT P.lam
    defaultIdKey defaultIdKey qep q
  rw [v1SessionRedsHaltedClamped_simFig8_eq, show simFig8RedProgHalted (Pt := Pt) ℓ P.C P.K defaultIdKey
      defaultIdKey P.Dh P.encPt P.encT P.decT P.lam (min qep (q + 4)) q =
      simFig8RedProgHaltedReal (Pt := Pt) ℓ P.C P.K defaultIdKey defaultIdKey P.Dh P.encPt P.encT P.decT P.lam
        (min qep (q + 4)) q by dsimp only [simFig8RedProgHalted]; simp only [hℓ, ↓reduceIte]] at hInst
  have hMinIdem : min (min qep (q + 4)) (q + 4) = min qep (q + 4) := Nat.min_eq_left (Nat.min_le_right _ _)
  let Extra : (simHaltedT ℓ Pt).denote → Prop :=
    fun s => HonestSerLeF8 s ∧ F8ChalNatInv (ℓ := ℓ) (Pt := Pt) (min qep (q + 4)) s
  exact outerSess_sim_closed_budget_core P hWin hPtF hℓ hW ansSess hAns (fig8SmWireBij ℓ Pt)
    (f8ChalQC_tight35 w hw0 (fig8AnsCap ℓ q n_red) fig8CapNat) _
    (sessFig8AnsCap ℓ q n_red) (fig8AnsCap ℓ q n_red) (sessFig8QPred ℓ n_red) primImpl hPkg R_ext
    (hT_eq ▸ dynSessionRAMRedsTight_simFig8_static_closed hWin hℓ hW (ptBitsOf_spec hPtF).1
      P.C P.K P.Dh P.encPt P.encT P.decT P.lam hw0 hop2PrgParams hop2PrfParams xSFig8)
    (by change RedOps _ R_dyn; rw [← hRdyn_eq]; exact dynSimFig8_redOps P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q)
    ⟨by dsimp only [R_ext, dynSimFig8RealExt]; rw [noChalLoopsB_liftStaticC]; exact hF8IF.1,
     noChalLoopsB_simFig8HaltedRawStepCExt P,
     by dsimp only [R_ext, dynSimFig8RealExt]; rw [noChalLoopsB_liftStaticC]; exact hF8IF.2.1⟩
    (by change (liftSessBaseRed ℓ Pt (Fig8G Pt ℓ) P.C P.K P.Dh P.encPt P.encT P.decT P.lam (fig8SmIface ℓ Pt)
          R_dyn).totalQueries _ _ _ ≤ _
        rw [liftSessBaseRed_totalQueries, ← hRdyn_eq]
        exact dynSimFig8_wOpSamp_le P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q)
    ⟨(congrArg (fun Rd => Rd.init.queries (fun _ => 1) (fun _ => 0)) (hExt ▸ hInst)).trans hF8IF.2.2.2.2.1,
     (congrArg (fun Rd => Rd.handle.queries (fun _ => 1) (fun _ => 0)) (hExt ▸ hInst)).le.trans
      (simFig8HaltedRawStepC_queries_le_one P (min qep (q + 4))),
     (congrArg (fun Rd => Rd.finish.queries (fun _ => 1) (fun _ => 0)) (hExt ▸ hInst)).trans hF8IF.2.2.2.2.2⟩
    (by have h0 := noLIds_dynSimFig8Ext (ℓ := ℓ) (Pt := Pt) P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q
        dsimp only at h0; rwa [hExt] at h0)
    (by have hStatEq : instDynRed (oSL P) defaultIdKey defaultIdKey R_ext =
          (v1SessionRedsHaltedClamped (Pt := Pt) ℓ P.C P.K defaultIdKey defaultIdKey P.Dh P.encPt P.encT P.decT P.lam qep q).simFig8 := by
          rw [← hExt]; exact dynSimFig8_inst P.C P.K P.Dh P.encPt P.encT P.decT P.lam defaultIdKey defaultIdKey qep q
        rw [hStatEq]; exact simFig8Clamped_cost_le (ℓ := ℓ) (Pt := Pt) (qep := qep) hq32 P.C P.K defaultIdKey
          defaultIdKey P.Dh P.encPt P.encT P.decT P.lam)
    (F8Reach ℓ q) Extra (fun hk hR => f8Reach_valFitsW hWin.1 hℓ hq32 hk hR)
    (fun idA idB => dynSimFig8_outerSessPremises_extra hWin hLaw hPtF hℓ hq32 hW P.C P.K idA idB P.Dh
      P.encPt P.encT P.decT P.lam Extra (fun v hv => f8Extra51_hExtraInit hWin P.C P.K P.Dh P.encPt P.encT P.decT P.lam v hv)
      (fun k s hk hR hEx t ht v hv => f8Extra51_hExtraStep hWin P.C P.K P.Dh P.encPt P.encT P.decT P.lam idA idB k s hk hR hEx t ht v hv))
    (fun idA idB => dynSimFig8_sessHonestAns hWin hLaw hPtF hℓ hq32 hW P.C P.K idA idB P.Dh P.encPt P.encT P.decT P.lam)
    (fun idA idB => by dsimp only [instDynRed, R_ext, dynSimFig8RealExt]; rw [instDynComp_liftStaticC]; exact hF8IF.2.2.1)
    (fun idA idB => by dsimp only [instDynRed, R_ext, dynSimFig8RealExt]; rw [instDynComp_liftStaticC]; exact hF8IF.2.2.2.1)
    (fun idA idB k s t hk hR hEx ht hW_min hqep_min => by
      rw [instDynRed_dynSimFig8RealExt_handle hℓ]
      have h0 := simFig8HaltedRawStepC_compQFit hWin hLaw hPtF hnMin hℓ hq32 hk hW_min hqep_min P.C P.K
        idA idB P.Dh P.encPt P.encT P.decT P.lam t ht s hR hEx.1
      dsimp only at h0; rwa [liftSessReC_eq_dfsokLift P (fig8SmIface ℓ Pt) hw0] at h0)
    (fun idA idB k s t hk hR hEx ht hW_min hqep_min => by
      rw [instDynRed_dynSimFig8RealExt_handle hℓ]
      have h := simFig8HaltedRawStepC_sessChalQPred (qep := min qep (q + 4)) hWin hLaw hPtF hnMin hℓ hq32
        hW_min hqep_min P.C P.K P.Dh P.encPt P.encT P.decT P.lam idA idB k s t hk hR
        ⟨hEx.1, hMinIdem.symm ▸ hEx.2⟩ ht
      dsimp only at h; rw [liftSessReC_eq_dfsokLift P (fig8SmIface ℓ Pt) hw0] at h; rwa [hMinIdem] at h) hq32

public section

/-- Default-parameter per-query-budget `#52` (`simDeliverForge`) `SessAdv1Spec` closer. -/
theorem dynSimDeliverForge_sessAdv1Spec_closed_budget {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hnMin : sessionWireMin ≤ n_red) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (ansSess : (SessG ℓ).Domain → ℕ) (hAns : ∀ gq, sessGameAnsBudget ℓ qep gq ≤ ansSess gq)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp) :
    SessAdv1Spec ℓ Pt (SessG ℓ) (Fig8DFG Pt ℓ) ansSess n_red (sessFig8DFAnsCap ℓ q n_red)
      (sessQueryMaxF8 ℓ n_red) ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn w n_red q q
      (ratchetCostBudgetN q (qep + 1)) (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      primImpl (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
        n_red qep q).simDeliverForge (fun _ => True) (sessFig8DFQPred ℓ n_red)
      (SessHonestAns (sessRefuseCtCap ℓ) w) (fun pq => sessAllPrimCap ℓ pq.1) :=
  dynSimDeliverForge_sessAdv1Spec_closed_budget_at hWin hLaw hPtF hnMin hℓ hq32 hW ansSess hAns
    ⟨C, K, Dh, encPt, encT, decT, lam⟩ primImpl _ _ _

/-- Slack-parameterized `#52` (`simDeliverForge`) `SessAdv1Spec` closer. -/
theorem dynSimDeliverForge_sessAdv1Spec_closed_of_slack_at {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hnMin : sessionWireMin ≤ n_red) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (nAns_sess : ℕ) (hnAns : sessionGameAnsBound ℓ qep 0 ≤ nAns_sess)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt)) (xSFig8 : ℕ) :
    SessAdv1Spec ℓ Pt (SessG ℓ) (Fig8DFG Pt ℓ) (fun _ => nAns_sess) n_red
      (sessFig8DFAnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red) ((IdentityKey × IdentityKey) × Unit)
      Unit () .unitAIn w n_red q q (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red) primImpl
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
        n_red qep q hop2PrgParams hop2PrfParams xSFig8).simDeliverForge
      (fun _ => True) (sessFig8DFQPred ℓ n_red) (SessHonestAns (sessRefuseCtCap ℓ) w)
      (fun pq => sessAllPrimCap ℓ pq.1) :=
  dynSimDeliverForge_sessAdv1Spec_closed_budget_at hWin hLaw hPtF hnMin hℓ hq32 hW
    (fun _ => nAns_sess) (fun gq => (sessGameAnsBudget_le_sessionGameAnsBound hℓ gq).trans hnAns)
    ⟨C, K, Dh, encPt, encT, decT, lam⟩ primImpl hop2PrgParams hop2PrfParams xSFig8

/-- Default-parameter per-query-budget `#51` (`simFig8`) `SessAdv1Spec` closer. -/
theorem dynSimFig8_sessAdv1Spec_closed_budget {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hnMin : sessionWireMin ≤ n_red) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (ansSess : (SessG ℓ).Domain → ℕ) (hAns : ∀ gq, sessGameAnsBudget ℓ qep gq ≤ ansSess gq)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp) :
    SessAdv1Spec ℓ Pt (SessG ℓ) (Fig8G Pt ℓ) ansSess n_red (sessFig8AnsCap ℓ q n_red)
      (sessQueryMaxF8 ℓ n_red) ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn w n_red q q
      (ratchetCostBudgetN q (qep + 1)) (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      primImpl (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
        n_red qep q).simFig8 (fun _ => True) (sessFig8QPred ℓ n_red)
      (SessHonestAns (sessRefuseCtCap ℓ) w) (fun pq => sessAllPrimCap ℓ pq.1) :=
  dynSimFig8_sessAdv1Spec_closed_budget_at hWin hLaw hPtF hnMin hℓ hq32 hW ansSess hAns
    ⟨C, K, Dh, encPt, encT, decT, lam⟩ primImpl _ _ _

/-- Slack-parameterized `#51` (`simFig8`) `SessAdv1Spec` closer. -/
theorem dynSimFig8_sessAdv1Spec_closed_of_slack_at {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hnMin : sessionWireMin ≤ n_red) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (nAns_sess : ℕ) (hnAns : sessionGameAnsBound ℓ qep 0 ≤ nAns_sess)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt)) (xSFig8 : ℕ) :
    SessAdv1Spec ℓ Pt (SessG ℓ) (Fig8G Pt ℓ) (fun _ => nAns_sess) n_red
      (sessFig8AnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red) ((IdentityKey × IdentityKey) × Unit)
      Unit () .unitAIn w n_red q q (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red) primImpl
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
        n_red qep q hop2PrgParams hop2PrfParams xSFig8).simFig8
      (fun _ => True) (sessFig8QPred ℓ n_red) (SessHonestAns (sessRefuseCtCap ℓ) w)
      (fun pq => sessAllPrimCap ℓ pq.1) :=
  dynSimFig8_sessAdv1Spec_closed_budget_at hWin hLaw hPtF hnMin hℓ hq32 hW
    (fun _ => nAns_sess) (fun gq => (sessGameAnsBudget_le_sessionGameAnsBound hℓ gq).trans hnAns)
    ⟨C, K, Dh, encPt, encT, decT, lam⟩ primImpl hop2PrgParams hop2PrfParams xSFig8

end

end ExportedClosers

end Computational.Proofs.WordRAM.Session.BankedRegimeStage34Sess
