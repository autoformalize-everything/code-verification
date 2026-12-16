/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.BankedSessionSpecs -- proof-setup: allow-public-import SessCoin2Spec, SessAdv2Spec, sessAllPrimCap, sessPhaseTimePrg2, sessPhaseTimeMulti, sessPubAnsCap, sessPubQPred, sessQueryMaxPub, sessSlotAnsCap, sessSlotQPred, sessQueryMaxSlot appear in exported theorem signatures
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers -- proof-setup: allow-public-import dynFsCompiledReds appears in exported theorem signatures
public import Computational.Proofs.WordRAM.Session.LinkInst -- proof-setup: allow-public-import pos_of_ramWordWindow appears in exported theorem signatures
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.FSAEAD.HybridCosted
import Computational.Proofs.ReductionDsl.FsAtomicBounds
import Computational.Proofs.ReductionDsl.FsAtomicBoundsBase
import Computational.Proofs.ReductionDsl.FsAtomicBoundsStage
import Computational.Proofs.ReductionDsl.FsAtomicBundles
import Computational.Proofs.ReductionDsl.FsAtomicMacros
import Computational.Proofs.ReductionDsl.FsAtomicOps
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryPad
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CanonQueries
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CodeSizeFuel
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.CompileSim2
import Computational.Proofs.WordRAM.Compile.CompileSim2On
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFiniteA
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.InlineBlobEq
import Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.LenGuard
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.PqQueryCodes
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.QueryGN
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.SpecG
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainLinkers
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SerI
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.RamLib.Spec
import Computational.Proofs.WordRAM.Session.AutoSessBankedS2Core
import Computational.Proofs.WordRAM.Session.AutoSessBankedS2TwoStage
import Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1Canon
import Computational.Proofs.WordRAM.Session.BankedSessionCanonQ
import Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ
import Computational.Proofs.WordRAM.Session.DynFsCompiledRedsStatic
import Computational.Proofs.WordRAM.Session.DynIdBase
import Computational.Proofs.WordRAM.Session.DynIdsFsSim
import Computational.Proofs.WordRAM.Session.ElimDynTransfer
import Computational.Proofs.WordRAM.Session.ElimDynTransferBase
import Computational.Proofs.WordRAM.Session.ElimDynTransferEval
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.FsAssembly
import Computational.Proofs.WordRAM.Session.FsCodeDefs
import Computational.Proofs.WordRAM.Session.FsExtCode
import Computational.Proofs.WordRAM.Session.FsIterSum
import Computational.Proofs.WordRAM.Session.FsLiftCost
import Computational.Proofs.WordRAM.Session.FsPhaseCodec
import Computational.Proofs.WordRAM.Session.FsReSamp
import Computational.Proofs.WordRAM.Session.FsSim2Base
import Computational.Proofs.WordRAM.Session.FsSim2Inst
import Computational.Proofs.WordRAM.Session.FsSim2Ops
import Computational.Proofs.WordRAM.Session.FsSimBase
import Computational.Proofs.WordRAM.Session.FsSliceInst
import Computational.Proofs.WordRAM.Session.FsWireSurj
import Computational.Proofs.WordRAM.Session.LiftCompileJ
import Computational.Proofs.WordRAM.Session.SessionTouchedClose
import Computational.Proofs.WordRAM.Session.SessionTouchedLWire
import Computational.Proofs.WordRAM.Session.SessionTouchedLWireBase
import Computational.Proofs.WordRAM.Session.SessionTouchedSliceFs
import Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsPhase
import Computational.Proofs.WordRAM.Session.WireBijIso
import Computational.Proofs.WordRAM.Session.WireSurjIso
import Computational.Proofs.WordRAM.Session.WireTransport

/-!
# Unified `#22` Slice `s2` Two-Stage `Fs` Closers (`BankedRegimeS2TwoStage`)

**Not trusted.** Unified closure for all four two-stage `D.fs` Word-RAM
reductions (`prgRedZero m`, `prgRedAuth m`, `multiRed la`, `multiRedAuth la`)
via a single interface-parametric 6-phase execution engine (`ts2_exec_6phases`),
a unified 6-arm `hybHandlePreC` exact-extra theorem, and shared structural,
cost, budget, and canonical-query machinery.
-/

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.FSAEAD.Costed (FSort fsStateSampleSort ratchetCodec ratchetQ ratchetR)
open CryptoGames.FSAEAD.Thm5 (isLookaheadHop)
open CryptoGames.FSAEAD.Thm5.Costed (aeadDecE aeadEncE anyInTransitBody anyInTransitE
  beqBoolE callC callE challengeBody chainFromBody chainFromC
  corruptReceiverDBody corruptReceiverResumeBody corruptSenderBody decIdxBody deliverBody
  encIdxBody eqME findInTransitBody findInTransitE genStepKcBody genUpToBody genUpToC
  hsB hsCorrAt hsEnded hsInTransit hsKeysT hsLf hsRecvIdx hsSkipped hsWin hsTy
  hybChDoneC hybFinishAuthC hybFinishC hybHandlePostC hybHandlePreC hybResumeC initHSE
  injectBody isCompromisedBody isCompromisedE mkHS multiRedAuthProg multiRedProg orE
  otSpecialDecC otSpecialEncC prependNewSkippedBody prgRedZeroProg recAd
  recCt recMatchesE recMsg receiveBody removeFromTransitE revealBody senderKeyBody
  stTy transmitBody)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.OTCCA.Costed (idealSamplers otccaIface)
open CryptoGames.PRG.Costed (prgIface)
open CryptoGames.Ratchet.LibsignalInst (lAeadR lChainPRG lIdeal)
open CryptoVerification.E2E (fsRatchetCostBudgetN idsOf ratchetCostBudgetN)
open CryptoVerification.E2E.RAM (FsPubG SlotG fsQ gameOf sessionRAMTimeMax)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros
  RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMWidthOK
  RAMWordWindow ShortAnsAt TwoStageRAMTransducer ansBudgetSum packBits stepFuel)
open ReductionDsl (BV256 Comp Env Expr Iface OTCCATag Ops Sig TwoStageCostedReduction
  Ty UniformSamplerTag Var atomicFsOps atomicSig bits coinOnlyBaseIface fig8PubAdOfV
  fig8PubAdT fig8PubAdV fsaeadRatchetCodec lctV liftRen slotAdOfV slotOtccaTargetIface
  unifSamplers wireSaltCtT wireSaltCtV)
open SessionPrim (SessOp instBitCodecSessCod sessPrimSpec)
open Computational.Proofs.ReductionDsl.FsAtomicBounds (HSig' HybOps' MultiRedIface'
  PrgRedZeroIface' compCostBoundUB exprCostBoundUB hybHandlePreC_cost_le hybOpCU
  hybOpMacro_cost_le hybResumeC_cost_le multiQC multiSC multiQueryMacro_cost_le
  multiSampMacro_cost_le prgSC prgSampMacro_cost_le)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (fsMultiRedAtomic
  fsMultiRedAuthAtomic fsPrgRedAuthAtomic fsPrgRedZeroAtomic hybBaseTy hybOpMacro
  hybToDen multiMacroBundle prgZeroMacroBundle)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (PureMacroBundle castHandle
  castHandlePre castResume compCostBound compWkTop1 compilePureComp compilePureExpr
  compilePureTwoStageRed exprCostBound mapPureCtx mapPureVar)
open Computational.Proofs.ReductionDsl.FsAtomicOps (clampedProtoSignalCodec
  eqPlainExpr exprWkTop1 idKeyLitExpr lHeaderExpr opPtEncPk opPure opSym pkLitExpr
  saltOfSlotAdExpr sampleIdealComp sampleU64Comp signalEncodeSerOnlyExpr)
open Computational.Proofs.ReductionDsl.MacroLift (dummyTwoStageRed guardTwoStageRed
  mapTy)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Iface.addRest OpQTbl RestQ
  TEmbed guardQ liftC liftC_cost_le_add liftE ovC ovG qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryPad (coinEmb fsCov padRestL primEmbR)
open Computational.Proofs.ReductionDsl.OpQuerySess (OpQTbl.none' OpQTbl.sum fsTbl
  noStbl)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_option_none_len
  shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Compile.CanonQueries (GenCanonC PrimCanonC
  QueryCodeCanonOn WireQDom compQFit_of_queriesIn wireQDom_bind_iff
  wireQDom_of_compQFit)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps)
open Computational.Proofs.WordRAM.Compile.CodeSizeFuel (Red2Ops)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ExtR)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn queriesIn_true)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (compFitsW_val)
open Computational.Proofs.WordRAM.Compile.CompMFTable (encode_plain_length)
open Computational.Proofs.WordRAM.Compile.CompileSim (PhaseOKG)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (compileRed2B)
open Computational.Proofs.WordRAM.Compile.CompileSim2On (RedQueriesIn2)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprExtra)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode SampCode SampCodeOK
  asmExtCodeC concreteCompMapCfmCode)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse (atomicSignalMsgParseTbl
  atomicSignalMsgParseTbl_OK atomicSignalMsgParseTbl_covers_signalMsgParse)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW
  exprFitsW gsupp numRegs regFp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.LenGuard (lenGuardOK)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax InOK InvN LayoutOK regC regT regX)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (pqLenGuardBlk
  pqLenGuardBlk_length)
open Computational.Proofs.WordRAM.Compile.QueryG (regQ)
open Computational.Proofs.WordRAM.Compile.QueryGN (codeQueryN)
open Computational.Proofs.WordRAM.Compile.ReSamp (queries_reSampC reSampC reSampR2)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.SpecG (AGuardOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt (WCost
  wCost_mono)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_sessPrimDomain)
open Computational.Proofs.WordRAM.Link.BankedChainExec (bankSz)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (CoinPhaseQBound
  CoinPhaseQSpec)
open Computational.Proofs.WordRAM.Link.BankedChainStages (PhaseQSpec StagePhaseQBound
  primCallWords stageQBufOKWhere)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SerI (NSerI SerKeepN nwSerCode nwSerCode_length
  nwSer_serFOK serKeepN_regFp_regQ)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl sessCodIn
  sessCodLay_layEnc sessCodTy)
open Computational.Proofs.WordRAM.Native.SessLay (adm sLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf ptBitsOf_spec sLayPt
  sLayPtDesCode sLayPtDesCode_length sLayPtDesLen sLayPt_layEnc_eq_sLay)
open Computational.Proofs.WordRAM.Native.SessQuerySer (layNoNatTag
  lawful_wireBij_domCodec ptEncDomSer regQ_ge13 sEnc_eq_aEnc sessDomIn
  sessDomSer_bits_coin symOpDomSer tyFlat valFitsW_of_layNoNatTag)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Session.AutoSessBankedS2Core (compXBSum_exactXSum
  comp_queries_le_add_tags comp_queries_mono_tags comp_queries_one_le_cost exactXSum
  exactXSum_inlR_eq exactXSum_le_of_compXBSum exactXSum_renameM_eq
  hybOpMacro_eDepth_le_local hybOpMacro_lift_le_local inlR_renameM_comm
  noLIdsC_compilePureComp noLIdsC_liftStaticC noLIdsC_multiQueryMacroExt
  noLIdsC_multiSampMacroExt noLIdsE_hybOpMacroExt queries_inlR_zero_samp
  queries_renameM_eq wCost_of_compXBSum_div wCost_wireEval_queries_tag
  wCost_zero_of_one_zero wTagGame wTagPrim wTag_one_le_add)
open Computational.Proofs.WordRAM.Session.AutoSessBankedS2TwoStage
  (compileRed2B_nativeRC2_eq_mk exprFitsW_isCompromisedE_local
  fs2Kit_cost_elimDyn_le fs2Kit_elimDynRed2_phase_eqs fs2Kit_elimDynRed2_wrappers
  fs2Kit_elimDyn_transfer fs2Kit_hyb_callPair_exactXSum_le
  fs2Kit_hyb_caseStep_exactXSum_eq fs2Kit_hyb_cr_hybCompOK fs2Kit_hyb_hOK_le
  fs2Kit_layoutOK_of_elimDyn2 fs2Kit_lift_twoStage_phases fs2Kit_queries_elimDyn_eq
  fsRatchetRTSer_bits_len_le_sessPubAnsCap_local fsRatchetRTSer_encode_sigma_eq_local
  hybHandlePreC_cDepth_cBranches_le hybResumeC_cDepth_cBranches_le ite_neg_local
  ite_pos_local mul_1024_wtExtra_le_fsCoinQC_XQ mul_1024_wtExtra_le_slotOtccaQC_XQ
  nat_encode_len_le_130 nativeRC2_compilePhase_and_fuel ovE_sampleIdeal_ret_le_2500
  sessPubQPred_to_pubQIn ts2_hQok ts2_phase_cd ts2_phase_fin ts2_phase_init
  ts2_phase_post ts2_phase_pre ts2_phase_res twoStageRed_mk_eq_phases wrap2_chDone
  wrap2_finish wrap2_handlePost wrap2_handlePre wrap2_init wrap2_resume)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1Canon
  (asmCompileComp_canonSum_on shortAnsAt_to_fsSlotPadA slotOtccaQC_canonOn
  stageQBufOKWhereLocal stageQBufOKWhere_of_fsPad)
open Computational.Proofs.WordRAM.Session.BankedSessionCanonQ (primCanonC_mono_time
  qfree_pqLenGuardBlk queryPrimCanonClamp_cap)
open Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ
  (phaseOKG_wCost_ramRunPhase_q primQWithin_restrictAnsAt_iff_wCost2
  splitQWithin_restrictAnsAt_iff_wCost3 wCost_evalRAMPhase_wireIso wtStageExtra
  wtStageGame wtStagePrim)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecs (GameAnsOK SessAdv2Spec
  SessCoin2Spec TwoStagePrePost sessAdv2Spec_hQOutSem_of_qGame_le sessAllPrimCap
  sessAllPrimCap_ge_1024 sessPhaseTimeMulti sessPhaseTimePrg2 sessPubAnsCap sessPubQPred
  sessQueryMaxFs sessQueryMaxPub sessQueryMaxSlot sessSendMaxPub sessSendMaxSlot
  sessSlotAnsCap sessSlotQPred sessSlotQPred_encode_le
  shortAnsNonemptyAt_sessPrim_of_ge_1024)
open Computational.Proofs.WordRAM.Session.DynFsCompiledRedsStatic
  (dynFsCompiledReds_static)
open Computational.Proofs.WordRAM.Session.DynIdBase (IdsT appendEnv defaultIdKey
  dynExtOps dynInTy elimDynComp elimDynExpr elimDynRed2 instDynComp instDynRed2 noLIdsC
  pureOpLiftFs ren2 ren3 ren4)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (dynFsMultiRed dynFsMultiRedAuth
  dynFsMultiRedAuthExt dynFsMultiRedAuthExt_inst_fs dynFsMultiRedAuthR_ops
  dynFsMultiRedExt dynFsMultiRedExt_inst_fs dynFsMultiRedR_ops dynFsPrgRedAuthExt
  dynFsPrgRedAuthExt_inst_fs dynFsPrgRedAuthR_ops dynFsPrgRedZeroExt
  dynFsPrgRedZeroExt_inst_fs dynFsPrgRedZeroR_ops fsMultiRedAtomicExt
  fsMultiRedAuthAtomicExt fsPrgRedAuthAtomicExt fsPrgRedZeroAtomicExt
  multiMacroBundleExt prgZeroMacroBundleExt)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynFsCompileCodeInst
  dynFsCompiledReds)
open Computational.Proofs.WordRAM.Session.ElimDynTransferBase (cost_inlR env_get_zero
  env_get_succ gsupp_inlR_eq nat_sSup_le reSampC_elimDynComp reSampC_instDynComp
  reSampC_renameM unpadEC wireEval_renameM_eq)
open Computational.Proofs.WordRAM.Session.ElimDynTransferEval (liftE_of_qFree
  pureOpEmbFs wireEval_liftC_elimDynComp_eq)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envHd_cons envTl_cons)
open Computational.Proofs.WordRAM.Session.FsAssembly (fsLiftRest2 fsPadIface fsPadSurj
  fsTblAdv fsTblCoin)
open Computational.Proofs.WordRAM.Session.FsCodeDefs (fsCoinQC fsCovPrimCode fsDst fsFB
  fsHB fsOtherTD fsOtherTS fsOtherXMax fsPrimAnsCap fsSlotAnsCap nativeRC2 slotOtccaQC)
open Computational.Proofs.WordRAM.Session.FsExtCode (compileExpr_sumInl_okOn
  fsAdvSampCode fsAdvSampCode_ok35 fsCoinSampCode fsCoinSampCode_ok35 fsEMF fsEMF0_extR
  fsEMF0_opTableOKSize fsOpB fsPreOpB fsPureMFTbl_extOKOn fsPureOpB)
open Computational.Proofs.WordRAM.Session.FsIterSum (CompXBSum fsEMF_eq_fsEMF0)
open Computational.Proofs.WordRAM.Session.FsLiftCost (cleanC
  liftC_compilePureComp_cost_le5 noOpE)
open Computational.Proofs.WordRAM.Session.FsReSamp (fsCoinBijR fsCoinPadIfaceR
  fsLiftCoin2R fsSampFn liftC_reSampC_cost slotOtccaTargetIfaceR slotOtccaWireSurjR)
open Computational.Proofs.WordRAM.Session.FsSim2Base (PubQIn RatchetSizeOK
  RatchetTagMatch cBranches cDepth cDepth_compilePureComp_le_branches
  compReq_asm_le_cDepth eBranches eDepth fits_of_lt_2pow64 fsEMF_sigParse_eq_fsEMF0
  fsOpB_imp_covers fsQ_lt_pow31 fsRatchetDelta fsRatchetPreBitTSer_tS_ok
  fsRatchetRTSer_tS_ok inOK_fsHB_of_le qFree_of_noOpE)
open Computational.Proofs.WordRAM.Session.FsSim2Inst (HOps0 HSig0 HybHsOK HybPrePost
  HybReach1 HybReach2 HybReachP HybRecOK HybSlotOK HybStT anyInTransitE_ok
  challengeBody_compXBSum coinSampleIdeal_ok coinSampleIdeal_sum
  corruptReceiverResumeBody_ok corruptSenderBody_ok deliverBody_ok exprExtra_of_noOpE
  findInTransitE_ok genUpToC_ok hybCompOK hybCompXBSum hybExprOK hybHandlePreC_ok
  hybResumeC_ok hyb_reachOK2QYT injectBody_ok liftC_bind_hyb_ok liftC_callC_noOpE_ok
  liftC_caseOpt_hyb_ok liftC_ite_hyb_ok liftC_ret_hyb_ok liftC_ret_noOpE_hyb_ok
  liftC_sampleBool_hyb_ok liftE_caseOpt_hyb_ok liftE_compileOp_ok liftE_ite_hyb_ok
  liftE_noOpE_hyb_ok mkHybMacroBundle multiInit_ok noOpE_compilePureExpr op_aeadDec_ok
  otSpecialDecC_ok otSpecialEncC_ok otSpecialEncC_sum prependNewSkippedBody_ok prgQueryM
  prgQueryOps prgSampL prgSampOps slotQueryM slotQueryOps slotSampL slotSampOps
  slotSampleIdeal_ok slotSampleIdeal_sum transmitBody_compXBSum valFitsW_qenc_of_pubQIn)
open Computational.Proofs.WordRAM.Session.FsSim2Ops (Fig8PubAdBound Fs2LiftKit
  SlotAdBound WireSaltCtBound coinLiftKit encode_wireSaltCtOfV_len fig8PubAdBound_mono
  fig8PubAdBound_of_enc_len fsSiteOpX liftC_noStbl_renameM plainEq_op_ok
  pubQIn_challenge pubQIn_deliver pubQIn_inject pubQIn_transmit qFree_renameM
  slotLiftKit slotLiftKit_queryDec_ok valFitsW_bv256 wireSaltCtBound_mono)
open Computational.Proofs.WordRAM.Session.FsSimBase (coinDomCodecR coinPairCodecR
  coinWireAnsA flatDesConst fsCoinPadA fsSlotPadA padDomCodec padPairCodec
  redQueriesIn2_liftRestRed2_isLeft sLayPt_desFOKN_flat slotG_sigma_split)
open Computational.Proofs.WordRAM.Session.FsSliceInst (fits_fsPrimAnsCap
  fits_fsSlotAnsCap)
open Computational.Proofs.WordRAM.Session.FsWireSurj (fig8PubAdOfV_fig8PubAdV
  slotOtccaWireBij wireSaltCtOfV_wireSaltCtV)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (liftRestRed2)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.SessionTouchedClose
  (ramPhaseHaltsStepAt_mono_post_sess)
open Computational.Proofs.WordRAM.Session.SessionTouchedLWire (dynPrgRedAuth_genHTSum
  dynPrgRedZero_genHTSum)
open Computational.Proofs.WordRAM.Session.SessionTouchedLWireBase (RedGenOK2HTSum
  dynMultiRedAuth_genHTSum dynMultiRed_genHTSum)
open Computational.Proofs.WordRAM.Session.SessionTouchedSliceFs (keep_fp_st_ok)
open Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsPhase (fsRatchetCCC
  fsRatchetCCF fsRatchetCCI fsRatchetCCO fsRatchetCCP fsRatchetCCR)
open Computational.Proofs.WordRAM.Session.WireBijIso (WireIso.ofBij)
open Computational.Proofs.WordRAM.Session.WireSurjIso (WireIso.ofSurj)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso)

namespace Computational.Proofs.WordRAM.Session.BankedRegimeS2TwoStage

/-! ## §0. Shared Abbreviations, Coin Canon, and Small Bridges -/

private abbrev PtFixed (Pt : Type) [BitCodec Pt] : Prop :=
  ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k

private abbrev HybSL {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {C : Crypto} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec.{0, 0} ι} (I₀ : Iface (atomicSig ℓ Pt) T) (I₀_hyb : Iface (HSig0 Pt ℓ) T) :=
  (s : I₀_hyb.smp.Samp) → Comp (atomicFsOps ℓ Pt C encT) I₀
    [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.smp.sDom s)]
    (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.smp.sTy s))

private abbrev HybQM {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {C : Crypto} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec.{0, 0} ι} (I₀ : Iface (atomicSig ℓ Pt) T) (I₀_hyb : Iface (HSig0 Pt ℓ) T) :=
  (g : I₀_hyb.Tag) → Comp (atomicFsOps ℓ Pt C encT) I₀
    [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.dom g)]
    (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.cod g))

private abbrev T2E (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (C : Crypto)
    (encT : Pt → PublicKey) :=
  fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)

private abbrev C2I0 (ℓ : ℕ) (Pt : Type) (C : Crypto) (encT : Pt → PublicKey) :=
  Iface.withSamp (prgIface (HSig0 Pt ℓ))
    (idealSamplers (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .ct)
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1)

private abbrev C2I (ℓ : ℕ) (Pt : Type) (C : Crypto) (encT : Pt → PublicKey) :=
  (C2I0 ℓ Pt C encT).withSamp
    (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))

private abbrev C2ExtRed (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) :=
  TwoStageCostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) (coinOnlyBaseIface ℓ Pt)
    (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) (.prod BV256 BV256) .unit .bool .unit .unit .bool

private abbrev C2RIn (ℓ : ℕ) (Pt : Type) :=
  dynInTy (ℓ := ℓ) (Pt := Pt) (.prod BV256 BV256)

private abbrev C2EC (ℓ w n : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) :=
  asmExtCodeC (O := atomicFsOps ℓ Pt C encT) (fsCoinSampCode ℓ Pt C encT w hw0)
    (fsCoinQC ℓ Pt C encT w hw0 n) concreteCompMapCfmCode

private abbrev C2RL {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (R : C2ExtRed ℓ Pt C encT) :=
  fsLiftCoin2R ℓ Pt C encT w hw0
    (reSampR2 (fsSampFn ℓ Pt w hw0) (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R))

private abbrev A2I0 (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] (w : ℕ) (hw0 : 0 < w) :=
  slotOtccaTargetIfaceR ℓ Pt w hw0

private abbrev A2I (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) (hw0 : 0 < w) :=
  fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (A2I0 ℓ Pt w hw0)

private abbrev A2IOt0 (ℓ : ℕ) (Pt : Type) (C : Crypto) (encT : Pt → PublicKey) :=
  otccaIface (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
    (lIdeal C clampedProtoSignalCodec ℓ encT) 1

private abbrev A2IOt (ℓ : ℕ) (Pt : Type) (C : Crypto) (encT : Pt → PublicKey) :=
  (A2IOt0 ℓ Pt C encT).withSamp
    (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))

private abbrev A2ExtRed (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) :=
  TwoStageCostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt)
    (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) .unit .unit .bool .unit .unit .bool

private abbrev A2RIn (ℓ : ℕ) (Pt : Type) := dynInTy (ℓ := ℓ) (Pt := Pt) .unit

private abbrev A2EC (ℓ w n : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) :=
  asmExtCodeC (O := atomicFsOps ℓ Pt C encT)
    (fsAdvSampCode ℓ Pt C encT (SlotG Pt ℓ) (J := A2I0 ℓ Pt w hw0) w hw0)
    (slotOtccaQC ℓ Pt C encT w hw0 n) concreteCompMapCfmCode

private abbrev A2RL {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (R : A2ExtRed ℓ Pt C encT) :=
  fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (A2I0 ℓ Pt w hw0)
    (reSampR2 (fsSampFn ℓ Pt w hw0) (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R))

private abbrev PhaseNoLIds {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} {rIn : Ty (atomicSig ℓ Pt)}
    (R : TwoStageCostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) I
      (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool) : Prop :=
  noLIdsC R.init = true ∧ noLIdsC R.handlePre = true ∧ noLIdsC R.chDone = true ∧
  noLIdsC R.resume = true ∧ noLIdsC R.handlePost = true ∧ noLIdsC R.finish = true

private abbrev PhaseCost6 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} {rIn : Ty (atomicSig ℓ Pt)} (qF off : ℕ)
    (R : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I
      (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool) : Prop :=
  R.init.cost ≤ 5 * (500 + qF) + off ∧ R.handlePre.cost ≤ 5 * (60000000 + 2000 * qF) + off ∧
  R.chDone.cost ≤ 50 + off ∧ R.resume.cost ≤ 5 * (20000 + 12000000 * qF) + off ∧
  R.handlePost.cost ≤ 100 + off ∧ R.finish.cost ≤ 500 + off

private abbrev PhaseQ0 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} {rIn : Ty (atomicSig ℓ Pt)}
    (R : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I
      (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool) : Prop :=
  R.init.queries (fun _ => 1) (fun _ => 0) = 0 ∧ R.chDone.queries (fun _ => 1) (fun _ => 0) = 0 ∧
  R.handlePost.queries (fun _ => 1) (fun _ => 0) = 0 ∧ R.finish.queries (fun _ => 1) (fun _ => 0) = 0

private abbrev PhaseQG {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} {rIn : Ty (atomicSig ℓ Pt)} (wG : I.Tag → ℕ)
    (R : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I
      (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool) : Prop :=
  R.init.queries wG (fun _ => 0) = 0 ∧ R.handlePre.queries wG (fun _ => 0) ≤ 1 ∧
  R.chDone.queries wG (fun _ => 0) = 0 ∧ R.resume.queries wG (fun _ => 0) = 0 ∧
  R.handlePost.queries wG (fun _ => 0) = 0 ∧ R.finish.queries wG (fun _ => 0) = 0

private abbrev PhaseLay6 {ℓ n_red : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} {rIn : Ty (atomicSig ℓ Pt)}
    (E : ExtCode (atomicFsOps ℓ Pt C encT)) (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) I)
    (R : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I
      (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool) : Prop :=
  LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC R.init) ∧
  LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC R.handlePre) ∧
  LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC R.chDone) ∧
  LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC R.resume) ∧
  LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC R.handlePost) ∧
  LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC R.finish)

private abbrev PhaseDelta6 {ℓ w n_red q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} (hw0 : 0 < w)
    {rIn : Ty (atomicSig ℓ Pt)} (hInAdm : adm ℓ Pt rIn = true) (xI xP xR : ℕ)
    (R : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I
      (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool) : Prop :=
  let Δ := fsRatchetDelta ℓ n_red q
  (fsRatchetCCI ℓ Pt rIn (adm_noTbl _ hInAdm) w hw0).tD + (35 * R.init.cost + xI) ≤ Δ ∧
  (fsRatchetCCP ℓ Pt w hw0 n_red q).tD + (35 * R.handlePre.cost + xP) + 2 ≤ Δ ∧
  (fsRatchetCCC ℓ Pt w hw0).tD + (35 * R.chDone.cost + 0) ≤ Δ ∧
  (fsRatchetCCR ℓ Pt w hw0 q).tD + (35 * R.resume.cost + xR) ≤ Δ ∧
  (fsRatchetCCO ℓ Pt w hw0 n_red q).tD + (35 * R.handlePost.cost + 0) ≤ Δ ∧
  (fsRatchetCCF ℓ Pt w hw0).tD + (35 * R.finish.cost + 0) ≤ Δ

private abbrev HybI {ℓ : ℕ} {Pt : Type} {ι : Type} {T : OracleSpec.{0, 0} ι}
    (I₀_hyb : Iface (HSig0 Pt ℓ) T) :=
  I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))

private abbrev PhaseGen6 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q' : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q')]
    {rIn : Ty (atomicSig ℓ Pt)}
    (P : (q' : Σ g : I.Tag, (I.dom g).denote) → (wireSpec I).Range q' → Prop)
    (A : AnsPred I) (E : ExtCode (atomicFsOps ℓ Pt C encT))
    (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) I)
    (R : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I
      (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool) : Prop :=
  Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt.GenOKCHT P w RAMMacros.none (aEnc ℓ Pt) A 35
    (compileComp w E EC R.init) (compLen E EC R.init) (compReq E EC R.init) (exactXSum A E EC R.init) R.init ∧
  Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt.GenOKCHT P w RAMMacros.none (aEnc ℓ Pt) A 35
    (compileComp w E EC R.handlePre) (compLen E EC R.handlePre) (compReq E EC R.handlePre) (exactXSum A E EC R.handlePre) R.handlePre ∧
  Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt.GenOKCHT P w RAMMacros.none (aEnc ℓ Pt) A 35
    (compileComp w E EC R.chDone) (compLen E EC R.chDone) (compReq E EC R.chDone) (exactXSum A E EC R.chDone) R.chDone ∧
  Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt.GenOKCHT P w RAMMacros.none (aEnc ℓ Pt) A 35
    (compileComp w E EC R.resume) (compLen E EC R.resume) (compReq E EC R.resume) (exactXSum A E EC R.resume) R.resume ∧
  Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt.GenOKCHT P w RAMMacros.none (aEnc ℓ Pt) A 35
    (compileComp w E EC R.handlePost) (compLen E EC R.handlePost) (compReq E EC R.handlePost) (exactXSum A E EC R.handlePost) R.handlePost ∧
  Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt.GenOKCHT P w RAMMacros.none (aEnc ℓ Pt) A 35
    (compileComp w E EC R.finish) (compLen E EC R.finish) (compReq E EC R.finish) (exactXSum A E EC R.finish) R.finish

private abbrev PhaseCan6 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q' : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q')]
    {rIn : Ty (atomicSig ℓ Pt)}
    (P : (q' : Σ g : I.Tag, (I.dom g).denote) → (wireSpec I).Range q' → Prop)
    (Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop) (qBufOK : ℕ → List Bool → Prop)
    (A : AnsPred I) (E : ExtCode (atomicFsOps ℓ Pt C encT))
    (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) I)
    (R : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I
      (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool) : Prop :=
  GenCanonC P Q_dom qBufOK w (aEnc ℓ Pt) A 35 (compileComp w E EC R.init) (compLen E EC R.init) (compReq E EC R.init) (exactXSum A E EC R.init) R.init ∧
  GenCanonC P Q_dom qBufOK w (aEnc ℓ Pt) A 35 (compileComp w E EC R.handlePre) (compLen E EC R.handlePre) (compReq E EC R.handlePre) (exactXSum A E EC R.handlePre) R.handlePre ∧
  GenCanonC P Q_dom qBufOK w (aEnc ℓ Pt) A 35 (compileComp w E EC R.chDone) (compLen E EC R.chDone) (compReq E EC R.chDone) (exactXSum A E EC R.chDone) R.chDone ∧
  GenCanonC P Q_dom qBufOK w (aEnc ℓ Pt) A 35 (compileComp w E EC R.resume) (compLen E EC R.resume) (compReq E EC R.resume) (exactXSum A E EC R.resume) R.resume ∧
  GenCanonC P Q_dom qBufOK w (aEnc ℓ Pt) A 35 (compileComp w E EC R.handlePost) (compLen E EC R.handlePost) (compReq E EC R.handlePost) (exactXSum A E EC R.handlePost) R.handlePost ∧
  GenCanonC P Q_dom qBufOK w (aEnc ℓ Pt) A 35 (compileComp w E EC R.finish) (compLen E EC R.finish) (compReq E EC R.finish) (exactXSum A E EC R.finish) R.finish

private abbrev Ts2CompiledAt {ℓ w n_red q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} (hw0 : 0 < w)
    {rIn : Ty (atomicSig ℓ Pt)} (hInAdm : adm ℓ Pt rIn = true)
    (E : ExtCode (atomicFsOps ℓ Pt C encT)) (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) I)
    (RL : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I
      (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool)
    (xI xP xC xR xO xF : ℕ) : TwoStageRAMTransducer :=
  compileRed2B 35 w E EC RL
    (nativeRC2 E EC RL (fsRatchetCCI ℓ Pt rIn (adm_noTbl _ hInAdm) w hw0)
      (fsRatchetCCP ℓ Pt w hw0 n_red q) (fsRatchetCCC ℓ Pt w hw0)
      (fsRatchetCCR ℓ Pt w hw0 q) (fsRatchetCCO ℓ Pt w hw0 n_red q)
      (fsRatchetCCF ℓ Pt w hw0) (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst xI xP xC xR xO xF)

private abbrev HTrQ {ℓ : ℕ} {Pt : Type} : Ty (HSig0 Pt ℓ) :=
  .prod (.base FSort.ad) (.base FSort.msg)
private abbrev HChQ {ℓ : ℕ} {Pt : Type} : Ty (HSig0 Pt ℓ) :=
  .prod (.base FSort.ad) (.prod (.base FSort.msg) (.base FSort.msg))
private abbrev HDlQ {ℓ : ℕ} {Pt : Type} : Ty (HSig0 Pt ℓ) :=
  .prod (.base FSort.ad) (.prod .nat (.base FSort.ct))
private abbrev HR4 {ℓ : ℕ} {Pt : Type} : Ty (HSig0 Pt ℓ) := .sum HDlQ HDlQ
private abbrev HR3 {ℓ : ℕ} {Pt : Type} : Ty (HSig0 Pt ℓ) := .sum .unit HR4
private abbrev HR2 {ℓ : ℕ} {Pt : Type} : Ty (HSig0 Pt ℓ) := .sum .unit HR3
private abbrev HR1 {ℓ : ℕ} {Pt : Type} : Ty (HSig0 Pt ℓ) := .sum HChQ HR2

private abbrev dlEnv {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (a : CryptoGames.SM.Construction.Header Pt × CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart)
    (c : ℕ × CryptoVerification.LibsignalSession.LCt) (s : (HybStT ℓ Pt).denote) :
    Env (mapPureCtx (S₁ := HSig0 Pt ℓ) (hybBaseTy (Pt := Pt) (ℓ := ℓ))
      [HDlQ, HR4, HR3, HR2, HR1, stTy, ratchetQ]) :=
  let v := (@fig8PubAdV ℓ Pt a, @lctV ℓ Pt c)
  .cons v (.cons (.inl v) (.cons (.inr (.inl v)) (.cons (.inr (.inr (.inl v)))
    (.cons (.inr (.inr (.inr (.inl v))))
      (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc (.inl (.inr (a, c)))) .nil))))))

private abbrev ijEnv {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (a : CryptoGames.SM.Construction.Header Pt × CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart)
    (c : ℕ × CryptoVerification.LibsignalSession.LCt) (s : (HybStT ℓ Pt).denote) :
    Env (mapPureCtx (S₁ := HSig0 Pt ℓ) (hybBaseTy (Pt := Pt) (ℓ := ℓ))
      [HDlQ, HR4, HR3, HR2, HR1, stTy, ratchetQ]) :=
  let v := (@fig8PubAdV ℓ Pt a, @lctV ℓ Pt c)
  .cons v (.cons (.inr v) (.cons (.inr (.inr v)) (.cons (.inr (.inr (.inr v)))
    (.cons (.inr (.inr (.inr (.inr v))))
      (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc (.inr (a, c))) .nil))))))

private def coinQBufOK (ℓ : ℕ) (Pt : Type) [BitCodec Pt] : ℕ → List Bool → Prop :=
  fun rawLen qbs =>
    ∃ pq : (sessPrimSpec ℓ Pt).Domain, qbs = BitCodec.encode pq ∧ rawLen = qbs.length

private def slotQDom2 (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) (hw0 : 0 < w) (n_out : ℕ)
    (qPredOut : (SlotG Pt ℓ).Domain → Prop) :
    ∀ g : (A2I ℓ Pt C encT w hw0).Tag, ((A2I ℓ Pt C encT w hw0).dom g).denote → Prop
  | .inl (.inr (.inr g₀)), x =>
      let gq := (slotOtccaWireBij ℓ Pt).toQ g₀ x
      qPredOut gq ∧ (BitCodec.encode gq).length ≤ n_out
  | _, _ => True

private def advCapPair (ℓ n_red : ℕ) : ℕ := sessQueryMaxFs ℓ n_red + 2 ^ 15
private def coinXP_tight (ℓ n_red q : ℕ) : ℕ :=
  fsQ q * 2 ^ 30 + 360 * sessQueryMaxPub ℓ n_red + 1220000 * ℓ + (2 ^ 36 + 2 ^ 35)
private def advXP_tight (ℓ n_red q : ℕ) : ℕ :=
  fsQ q * 2 ^ 30 + 360 * advCapPair ℓ n_red + 1220000 * ℓ + (2 ^ 36 + 2 ^ 35)
private def advXR_tight (q : ℕ) : ℕ := 33000000000 * fsQ q + 2 ^ 20

private theorem sessAllPrimCap_le_fsPrimAnsCap (ℓ n_red : ℕ) (o : SessOp)
    (ho : fsCov o = true) : sessAllPrimCap ℓ o ≤ fsPrimAnsCap ℓ n_red o := by
  rcases o with symOp | _ | _ | _ | _ | _ | _
  · cases symOp <;> dsimp only [sessAllPrimCap, fsPrimAnsCap] <;> omega
  · exact Bool.noConfusion ho
  · exact Bool.noConfusion ho
  · dsimp only [sessAllPrimCap, fsPrimAnsCap]; omega
  · exact Bool.noConfusion ho
  · exact Bool.noConfusion ho
  · exact Bool.noConfusion ho

private theorem queries_congr_wQ {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {w₁ w₂ : I.Tag → ℕ} (h : ∀ g, w₁ g = w₂ g)
    (wS : I.smp.Samp → ℕ) {Γ t} (c : Comp O I Γ t) :
    c.queries w₁ wS = c.queries w₂ wS := by rw [funext h]

private theorem guardQ_queries_le {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} {I : Iface S T}
    (tbl : OpQTbl O T') {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O Γ t) (c : Comp O I Γ t) (wt : I.Tag → ℕ) :
    (guardQ tbl e c).queries wt (fun _ => 0) ≤ c.queries wt (fun _ => 0) := by
  unfold guardQ; split <;> [exact Nat.zero_le _; exact le_rfl]

private def wGameWithOpQ {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') :
    (withOpQ I Emb tbl (noStbl I)).Tag → ℕ
  | .inr (.inr _) => 1
  | _ => 0

private theorem liftE_queries_game_zero {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S T)
    (Emb : TEmbed T T') (tbl : OpQTbl O T') {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O Γ t) :
    (liftE I Emb tbl (noStbl I) e).queries (wGameWithOpQ I Emb tbl) (fun _ => 0) = 0 := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a iha =>
      dsimp only [liftE]; split; simp only [Comp.queries, iha, wGameWithOpQ]
      exact Nat.eq_zero_of_le_zero
        ((guardQ_queries_le tbl _ _ _).trans (by simp [Comp.queries, iha]))
  | _ =>
      exact Nat.eq_zero_of_le_zero
        ((guardQ_queries_le tbl _ _ _).trans
          (by simp [Comp.queries, Comp.wk1, Comp.wk2, *]))

private theorem liftC_queries_game_eq {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S T)
    (Emb : TEmbed T T') (tbl : OpQTbl O T') {Γ : List (Ty S)} {t : Ty S}
    (c : Comp O I Γ t) :
    (liftC I Emb tbl (noStbl I) c).queries (wGameWithOpQ I Emb tbl) (fun _ => 0) =
      c.queries (fun _ => 1) (fun _ => 0) := by
  induction c with
  | ret e => exact liftE_queries_game_zero I Emb tbl e
  | sample s e =>
    have hnone : (noStbl (T' := T') I s).isSome = false := rfl
    dsimp only [liftC]; simp only [hnone, Bool.false_eq_true, ↓reduceDIte]
    by_cases hq : qFree tbl e = true <;>
      simp [hq, Comp.queries, liftE_queries_game_zero I Emb tbl]
  | query _ e =>
    dsimp only [liftC]
    by_cases hq : qFree tbl e = true <;>
      simp [hq, Comp.queries, wGameWithOpQ, liftE_queries_game_zero I Emb tbl]
  | bind _ _ ih1 ih2 => simp only [liftC, Comp.queries, ih1, ih2]
  | _ =>
    dsimp only [liftC]
    split_ifs <;> simp [Comp.queries, Comp.wk1, liftE_queries_game_zero I Emb tbl, *]

private theorem shortAnsNonemptyAt_slotSum {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (hNEPrim : ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) bPrim) :
    ShortAnsNonemptyAt (sessPrimSpec ℓ Pt + SlotG Pt ℓ)
      (ansBudgetSum bPrim (sessSlotAnsCap ℓ)) := by
  rintro (pq | (am | ac))
  · obtain ⟨a, ha⟩ := hNEPrim pq
    exact ⟨a, (shortAnsAt_sum_inl_iff _ _ _ _ pq a).2 ha⟩
  · refine ⟨(none : Option CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32),
      (shortAnsAt_sum_inr_iff (sessPrimSpec ℓ Pt) (SlotG Pt ℓ) bPrim (sessSlotAnsCap ℓ)
        (.inl am) none).2 ?_⟩
    dsimp only [ShortAnsAt, sessSlotAnsCap]
    rw [slotG_sigma_split (.inl am) none, List.length_append, encode_option_none_len]
    omega
  · refine ⟨(none : Option (Plain ℓ)),
      (shortAnsAt_sum_inr_iff (sessPrimSpec ℓ Pt) (SlotG Pt ℓ) bPrim (sessSlotAnsCap ℓ)
        (.inr ac) none).2 ?_⟩
    dsimp only [ShortAnsAt, sessSlotAnsCap]
    rw [slotG_sigma_split (.inr ac) none, List.length_append, encode_option_none_len]
    omega

private theorem stageQBufOKWhereLocal_eq {ιP ιG : Type} (Prim : OracleSpec ιP)
    (G_out : OracleSpec ιG) [BitCodec Prim.Domain] [BitCodec G_out.Domain]
    (n_out : ℕ) (qPredOut : G_out.Domain → Prop) (rawLen : ℕ) (bs : List Bool)
    (h : stageQBufOKWhereLocal Prim G_out n_out qPredOut rawLen bs) :
    stageQBufOKWhere Prim G_out n_out qPredOut rawLen bs := by
  rcases bs with _ | ⟨_ | _, _⟩ <;> simp only [stageQBufOKWhere, stageQBufOKWhereLocal] at h ⊢ <;> exact h

private theorem ptBitsOf_le_of_fixed {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) : ptBitsOf Pt ≤ 512 := by
  obtain ⟨k, hk, hlen⟩ := hPtF
  change (BitCodec.encode (0 : Pt)).length ≤ 512; rw [hlen]; exact hk

private theorem pqLenGuardBlk_coin_ok {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {C : Crypto} {encT : Pt → PublicKey} (hw : 0 < w) (hcap : Fits w cap)
    (p : RAMProgram numRegs) (o : ℕ) (hblk : BlockAt p o (pqLenGuardBlk cap o)) :
    @AGuardOK _ _ _ (fsCoinPadIfaceR ℓ Pt C encT w hw) w RAMMacros.none
      (coinWireAnsA hw cap) (fsCoinBijR ℓ Pt C encT w hw).domCodec
      (fsCoinBijR ℓ Pt C encT w hw).pairCodec p o 5 regQ regC regT (fun _ => 4) := by
  let B := fsCoinBijR ℓ Pt C encT w hw; let _ := B.domCodec; let _ := B.pairCodec
  dsimp only [pqLenGuardBlk] at hblk
  exact lenGuardOK
    (fun g x y => ((instBitCodecSessCod ℓ Pt (B.toQ g x).1).encode (B.ansFwd g x y)).length)
    (fun _ _ _ => Iff.rfl)
    (fun g x y => by
      change (BitCodec.encode (⟨B.toQ g x, B.ansFwd g x y⟩ :
        Σ q : (sessPrimSpec ℓ Pt).Domain, (sessPrimSpec ℓ Pt).Range q)).length =
        (BitCodec.encode (B.toQ g x)).length + _
      have hsp : BitCodec.encode (⟨B.toQ g x, B.ansFwd g x y⟩ :
          Σ q : (sessPrimSpec ℓ Pt).Domain, (sessPrimSpec ℓ Pt).Range q) =
        BitCodec.encode (B.toQ g x) ++
          (instBitCodecSessCod ℓ Pt (B.toQ g x).1).encode (B.ansFwd g x y) := rfl
      rw [hsp, List.length_append])
    hcap hblk (by decide) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩

private theorem fsCoinQC_canonOn {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (hw192 : w ≤ 192)
    (hPtL : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp)) :
    let _ := coinDomCodecR ℓ Pt C encT w hw0; let _ := coinPairCodecR ℓ Pt C encT w hw0
    let I_coin := fsCoinPadIfaceR ℓ Pt C encT w hw0
    ∀ (P : ∀ q : (wireSpec I_coin).Domain, (wireSpec I_coin).Range q → Prop),
      QueryCodeCanonOn (O := atomicFsOps ℓ Pt C encT) P (fun _ _ => True)
        (coinQBufOK ℓ Pt) w (aEnc ℓ Pt) (fsCoinPadA ℓ Pt C encT w hw0 n) 35
        (fun g => g.isLeft = true) (fsCoinQC ℓ Pt C encT w hw0 n) := by
  intro _ _ I_coin P
  let B := fsCoinBijR ℓ Pt C encT w hw0
  have hDomL := lawful_sessPrimDomain ℓ Pt hPtL
  have hArm : ∀ (o : { o : (atomicFsOps ℓ Pt C encT).Op //
        (fsTbl ℓ Pt (primEmbR (sessPrimSpec ℓ Pt)) C encT o).isSome = true })
      (sOp : SessOp) (ser : NSerI w (aEnc ℓ Pt) regQ (I_coin.dom (.inl (.inl o))) [])
      (hadm : adm ℓ Pt (I_coin.cod (.inl (.inl o))) = true)
      (hfl : tyFlat (I_coin.cod (.inl (.inl o))) = true)
      (hno : layNoNatTag (sLayPt ℓ Pt (I_coin.cod (.inl (.inl o))) (adm_noTbl _ hadm)) = true)
      (hfc : flatDesConst (I_coin.cod (.inl (.inl o))) ≤ 1024)
      (hbits : ∀ x, ser.bits x = BitCodec.encode (B.toQ (.inl (.inl o)) x))
      (hAg : ∀ x y, fsCoinPadA ℓ Pt C encT w hw0 n (.inl (.inl o)) x y ↔
        coinWireAnsA hw0 (fsPrimAnsCap ℓ n sOp) (.inl (.inl o)) x y)
      (hLay : ∀ x (y : (I_coin.cod (.inl (.inl o))).denote),
        layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (I_coin.cod (.inl (.inl o))) (adm_noTbl _ hadm)) y =
        (instBitCodecSessCod ℓ Pt (B.toQ (.inl (.inl o)) x).1).encode (B.ansFwd (.inl (.inl o)) x y))
      (hSp : ∀ x (y : (I_coin.cod (.inl (.inl o))).denote),
        BitCodec.encode (⟨⟨.inl (.inl o), x⟩, y⟩ :
          Σ q : (Σ g : I_coin.Tag, (I_coin.dom g).denote), (wireSpec I_coin).Range q) =
        BitCodec.encode (B.toQ (.inl (.inl o)) x) ++
          (instBitCodecSessCod ℓ Pt (B.toQ (.inl (.inl o)) x).1).encode (B.ansFwd (.inl (.inl o)) x y))
      (hCode : (fsCovPrimCode ℓ Pt w hw0 n [] o).1 =
        codeQueryN (nwSerCode ser regX) (pqLenGuardBlk (fsPrimAnsCap ℓ n sOp))
          (sLayPtDesCode w hw0 (I_coin.cod (.inl (.inl o))) (adm_noTbl _ hadm)) (5 + ser.len + 5) 5)
      (hLen : (fsCovPrimCode ℓ Pt w hw0 n [] o).2.1 =
        (5 + ser.len + 5) + 5 + sLayPtDesLen w hw0 (I_coin.cod (.inl (.inl o))) (adm_noTbl _ hadm) + 12)
      (hTime : ∀ x, 2 * (5 + ser.time x + 5) + ((ser.bits x).length + fsPrimAnsCap ℓ n sOp) + 4 +
          (66 * fsPrimAnsCap ℓ n sOp + 2 ^ 16) + 12 ≤
        35 * I_coin.qCost (.inl (.inl o)) + (fsCovPrimCode ℓ Pt w hw0 n [] o).2.2.2 x),
      PrimCanonC (O := atomicFsOps ℓ Pt C encT) P (fun _ _ => True)
        (coinQBufOK ℓ Pt) w (aEnc ℓ Pt) (fsCoinPadA ℓ Pt C encT w hw0 n)
        (fsCovPrimCode ℓ Pt w hw0 n [] o).1 (fsCovPrimCode ℓ Pt w hw0 n [] o).2.1 1
        (fun _ => Comp.query (I := I_coin) (.inl (.inl o)) (.var .zero))
        (fun x => 35 * I_coin.qCost (.inl (.inl o)) +
          (fsCovPrimCode ℓ Pt w hw0 n [] o).2.2.2 x) := by
    intro o sOp ser hadm hfl hno hfc hbits hAg hLay hSp hCode hLen hTime
    let gTag : I_coin.Tag := .inl (.inl o); let cap := fsPrimAnsCap ℓ n sOp
    let tCod := I_coin.cod gTag; let hnt := adm_noTbl tCod hadm
    have hdec : ∀ x, BitCodec.decode (α := Σ g : I_coin.Tag, (I_coin.dom g).denote)
        (BitCodec.encode (⟨gTag, x⟩ : Σ g : I_coin.Tag, (I_coin.dom g).denote)) =
        some (⟨gTag, x⟩, []) := fun x => by
      simpa using lawful_wireBij_domCodec B hDomL ⟨gTag, x⟩ []
    have hraw := (queryPrimCanonClamp_cap (O := atomicFsOps ℓ Pt C encT) (I := I_coin)
      (enc := aEnc ℓ Pt) (A := fsCoinPadA ℓ Pt C encT w hw0 n)
      (A₀ := coinWireAnsA hw0 cap) (A_g := coinWireAnsA hw0 cap) (clampTag := fun _ _ a => a)
      (KeepS := SerKeepN regQ) (KeepD := (· = regFp))
      (OutS := fun n0 ws x => ws = packBits w (ser.bits x) ∧ n0 = (ser.bits x).length)
      (In := fun bs v => bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) v ∧ bs.length ≤ cap)
      (tD := fun _ => 66 * cap + 2 ^ 16) (capAns := fun _ => cap)
      (L := fun x => (ser.bits x).length + cap)
      hw0 gTag (fun _ a => a) (fun _ _ => rfl) (fun _ _ => Iff.rfl)
      (fun x a ha => ⟨(hAg x a).mp ha, rfl⟩) (fun x a ha => (hAg x a).mpr ha)
      (nwSerCode_length ser regX) (pqLenGuardBlk_length cap)
      (sLayPtDesCode_length w hw0 tCod hnt)
      (fun o1 => qfree_pqLenGuardBlk cap o1) (by decide) serKeepN_regFp_regQ rfl
      (fun p o1 hb hblk => nwSer_serFOK hw0 regQ_ge13 ser RAMMacros.none p o1 hb regX hblk)
      (fun _ _ x hp => ⟨hp.1.trans (congrArg (packBits w) (hbits x)),
        hp.2.trans (congrArg List.length (hbits x))⟩)
      hdec (fun p o1 hblk => pqLenGuardBlk_coin_ok hw0 (hcapP sOp) p o1 hblk)
      (fun p o1 hb hblk =>
        sLayPt_desFOKN_flat hw0 hPt tCod hadm hfl RAMMacros.none p o1 hb (· = regFp)
          (fun i hi => keep_fp_st_ok i (Or.inl hi)) (fun _ => 66 * cap + 2 ^ 16)
          (fun bs v => bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) v ∧ bs.length ≤ cap)
          (fun bs v ⟨hbs, hle⟩ => ⟨hbs, valFitsW_of_layNoNatTag _ hno v
            (fits_mono (hcapP sOp) (hbs ▸ hle)), by dsimp only [tCod, gTag] at *; omega⟩) hblk)
      (fun x y hy => ⟨_, ⟨(hLay x y).symm, hy⟩, hy, hSp x y⟩)
      (fun x y hy => by
        rw [hSp x y, List.length_append, ← hbits x]; exact Nat.add_le_add_left hy _)
      (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)).2 P (fun _ _ => True)
        (coinQBufOK ℓ Pt) (fun x _ => ⟨B.toQ gTag x, rfl, rfl⟩)
    rw [hCode, hLen]; exact primCanonC_mono_time hraw (fun x => by
      have := hTime x; dsimp only [cap] at *; omega)
  rintro ((⟨_ | (ptOp | symOp), ho⟩ | ⟨_, hs⟩ | g₀) | r) hU
  · exact nomatch ho
  · cases ptOp
    exact hArm ⟨.inr (.inl .ptEncPk), ho⟩ .ptEnc (ptEncDomSer w regQ_ge13 []) rfl rfl rfl
      (Nat.le_of_ble_eq_true rfl) (fun x => sessDomSer_bits_coin w regQ_ge13 .ptEnc rfl x)
      (fun _ _ => Iff.rfl)
      (fun _ y => (sLayPt_layEnc_eq_sLay _ (adm_noTbl _ rfl) y).trans (sessCodLay_layEnc .ptEnc y))
      (fun _ _ => rfl) rfl rfl
      (fun x => by dsimp only [fsCovPrimCode, ptEncDomSer]; omega)
  · exact hArm ⟨.inr (.inr symOp), ho⟩ (.sym symOp) (symOpDomSer w regQ_ge13 [] symOp)
      (by cases symOp <;> rfl) (by cases symOp <;> rfl) (by cases symOp <;> rfl)
      (by cases symOp <;> exact Nat.le_of_ble_eq_true rfl)
      (fun x => sessDomSer_bits_coin w regQ_ge13 (.sym symOp) rfl x)
      (fun _ _ => by cases symOp <;> exact Iff.rfl)
      (fun _ y => by
        have h := (sLayPt_layEnc_eq_sLay (sessCodTy ℓ Pt (.sym symOp))
          (adm_noTbl _ (by cases symOp <;> rfl)) y).trans (sessCodLay_layEnc (.sym symOp) y)
        cases symOp <;> exact h)
      (fun _ _ => by cases symOp <;> rfl)
      (by cases symOp <;> rfl) (by cases symOp <;> rfl)
      (fun x => by dsimp only [fsCovPrimCode, symOpDomSer]; omega)
  · exact nomatch hs
  · exact nomatch g₀
  · exact Bool.noConfusion hU

private theorem coinShortAns_to_fsCoinPadA {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (hbCap : ∀ o x, fsCov o = true → bPrim ⟨o, x⟩ ≤ fsPrimAnsCap ℓ n_red o) :
    let _ := coinDomCodecR ℓ Pt C encT w hw0; let _ := coinPairCodecR ℓ Pt C encT w hw0
    let I_coin := fsCoinPadIfaceR ℓ Pt C encT w hw0
    let e := WireIso.ofBij (fsCoinBijR ℓ Pt C encT w hw0)
    ∀ g x y, g.isLeft = true →
      ShortAnsAt (wireSpec I_coin) (bPrim ∘ e.toQ) ⟨g, x⟩ y →
      fsCoinPadA ℓ Pt C encT w hw0 n_red g x y := by
  intro _ _ I_coin e g x y hU hS
  let B := fsCoinBijR ℓ Pt C encT w hw0
  rcases g with (⟨_ | (ptOp | symOp), ho⟩ | ⟨_, hs⟩ | g₀) | r
  · exact nomatch ho
  · cases ptOp; unfold ShortAnsAt at hS
    have hsp : BitCodec.encode (⟨⟨.inl (.inl ⟨.inr (.inl .ptEncPk), ho⟩), x⟩, y⟩ :
        Σ q : (wireSpec I_coin).Domain, (wireSpec I_coin).Range q) =
      BitCodec.encode (B.toQ (.inl (.inl ⟨.inr (.inl .ptEncPk), ho⟩)) x) ++
        (instBitCodecSessCod ℓ Pt .ptEnc).encode (sessCodIn ℓ Pt .ptEnc y) := rfl
    have hdom : BitCodec.encode (⟨.inl (.inl ⟨.inr (.inl .ptEncPk), ho⟩), x⟩ :
        (wireSpec I_coin).Domain) = BitCodec.encode (B.toQ _ x) := rfl
    rw [hsp, hdom, List.length_append] at hS
    change _ ≤ (BitCodec.encode (B.toQ _ x)).length + bPrim ⟨.ptEnc, sessDomIn ℓ Pt .ptEnc x⟩ at hS
    exact (show ((instBitCodecSessCod ℓ Pt .ptEnc).encode (sessCodIn ℓ Pt .ptEnc y)).length ≤
      bPrim ⟨.ptEnc, sessDomIn ℓ Pt .ptEnc x⟩ by omega).trans (hbCap .ptEnc _ rfl)
  · unfold ShortAnsAt at hS
    have hsp : BitCodec.encode (⟨⟨.inl (.inl ⟨.inr (.inr symOp), ho⟩), x⟩, y⟩ :
        Σ q : (wireSpec I_coin).Domain, (wireSpec I_coin).Range q) =
      BitCodec.encode (B.toQ (.inl (.inl ⟨.inr (.inr symOp), ho⟩)) x) ++
        (instBitCodecSessCod ℓ Pt (.sym symOp)).encode (sessCodIn ℓ Pt (.sym symOp) y) := by
      cases symOp <;> rfl
    have hdom : BitCodec.encode (⟨.inl (.inl ⟨.inr (.inr symOp), ho⟩), x⟩ :
        (wireSpec I_coin).Domain) = BitCodec.encode (B.toQ _ x) := rfl
    have hto : B.toQ (.inl (.inl ⟨.inr (.inr symOp), ho⟩)) x =
        ⟨.sym symOp, sessDomIn ℓ Pt (.sym symOp) x⟩ := by cases symOp <;> rfl
    rw [hsp, hdom, List.length_append] at hS
    change _ ≤ (BitCodec.encode (B.toQ _ x)).length + bPrim (B.toQ _ x) at hS
    rw [hto] at hS
    exact (show ((instBitCodecSessCod ℓ Pt (.sym symOp)).encode
      (sessCodIn ℓ Pt (.sym symOp) y)).length ≤
      bPrim ⟨.sym symOp, sessDomIn ℓ Pt (.sym symOp) x⟩ by omega).trans
      (hbCap (.sym symOp) _ rfl)
  · exact nomatch hs
  · exact nomatch g₀
  · exact Bool.noConfusion hU

private theorem compileComp_fsEMF_canonSum {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {qBufOK : ℕ → List Bool → Prop}
    {A : AnsPred I} {Uq : I.Tag → Prop} (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (sc : SampCode I) (qc : QueryCode I)
    (hsc : SampCodeOK (O := atomicFsOps ℓ Pt C encT) w RAMMacros.none (aEnc ℓ Pt) A 35 sc)
    (hqc : QueryCodeCanonOn (O := atomicFsOps ℓ Pt C encT) P Q qBufOK w (aEnc ℓ Pt) A 35 Uq qc)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {cm : Comp (atomicFsOps ℓ Pt C encT) I Γ t} {X : Env Γ → ℕ}
    (hX : CompXBSum A (T2E ℓ w Pt C encT) (asmExtCodeC sc qc concreteCompMapCfmCode) cm X)
    (hOc : CompOps (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) cm)
    (hUc : QueriesIn Uq cm) :
    let E := T2E ℓ w Pt C encT; let EC := asmExtCodeC sc qc concreteCompMapCfmCode
    GenCanonC P Q qBufOK w (aEnc ℓ Pt) A 35 (compileComp w E EC cm) (compLen E EC cm)
      (compReq E EC cm) X cm :=
  asmCompileComp_canonSum_on (T2E ℓ w Pt C encT) sc qc
    (fun e he => compileExpr_sumInl_okOn (M := RAMMacros.none) (enc := aEnc ℓ Pt) _
      (by
        rw [← sEnc_eq_aEnc]
        exact fsPureMFTbl_extOKOn ℓ Pt w 35 hw (by omega)
          RAMMacros.none (atomicSignalMsgParseTbl ℓ Pt w)
          (atomicSignalMsgParseTbl_OK ℓ Pt w 35 hw)
          (atomicSignalMsgParseTbl_covers_signalMsgParse ℓ Pt w))
      (by omega) (by omega) e he)
    hsc hqc le_rfl hX hOc hUc

/-! ## §1. Structural Depth, `LayoutOK`, Static/Dynamic Costs, Queries, & Budgets -/

section Sec1
variable {ℓ w n_red qep q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]

private def ExtTs2Structural
    {C : Crypto} {encT : Pt → PublicKey} {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface (atomicSig ℓ Pt) T} {rIn : Ty (atomicSig ℓ Pt)}
    (R_ext : TwoStageCostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) I₀
      (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool) : Prop :=
  let R0 := instDynRed2 (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext
  PhaseNoLIds R_ext ∧
  (cDepth R0.init ≤ 450 ∧ cDepth R0.handlePre ≤ 450 ∧ cDepth R0.chDone ≤ 450 ∧
   cDepth R0.resume ≤ 450 ∧ cDepth R0.handlePost ≤ 450 ∧ cDepth R0.finish ≤ 450)

private theorem layoutOK_of_extTs2Structural
    {C : Crypto} {encT : Pt → PublicKey} {hw0 : 0 < w}
    (hw64 : 64 ≤ w) (K : Fs2LiftKit ℓ Pt C encT w hw0 n_red)
    (sc : SampCode K.padI) (qc : QueryCode K.padI)
    (hEC : K.EC = asmExtCodeC sc qc concreteCompMapCfmCode)
    (hscR : ∀ s, sc.rS s ≤ 5) (hqcR : ∀ g, qc.rQ g ≤ 5)
    {rIn : Ty (atomicSig ℓ Pt)}
    (R_ext : TwoStageCostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) K.I₀
      (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool)
    (hStr : ExtTs2Structural R_ext) :
    PhaseLay6 (n_red := n_red) (T2E ℓ w Pt C encT) K.EC
      (liftRestRed2 K.I₀R K.Emb K.tbl (noStbl K.I₀R) K.Rt
        (reSampR2 (fsSampFn ℓ Pt w hw0) (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext))) := by
  have hExtR : ExtR 7 (T2E ℓ w Pt C encT) := by
    dsimp only [T2E]; rw [fsEMF_eq_fsEMF0 C encT]; exact fsEMF0_extR ℓ Pt C encT w hw64
  exact fs2Kit_layoutOK_of_elimDyn2 K (T2E ℓ w Pt C encT)
    (fun {Γ t} cm => hEC ▸ compReq_asm_le_cDepth _ hExtR sc qc hscR hqcR cm)
    R_ext hStr.1 hStr.2

omit [BitCodec Pt] [Zero Pt] in
private theorem static_hybRed_cDepth_le [DecidableEq Pt]
    {C : Crypto} {encT : Pt → PublicKey} {idOf : Party → IdentityKey}
    {ι : Type} {T : OracleSpec.{0, 0} ι}
    {I₀' : Iface (HSig' Pt ℓ) T} {I₂ : Iface (atomicSig ℓ Pt) T}
    {rInH : Ty (HSig' Pt ℓ)} {rIn₂ : Ty (atomicSig ℓ Pt)}
    (M : PureMacroBundle (HybOps' C ℓ encT idOf) (atomicFsOps ℓ Pt C encT)
      (I₀'.withSamp (unifSamplers fsStateSampleSort (fun _ => 1))) I₂)
    (hM : ∀ {Γ t} (c : Comp _ _ Γ t), cDepth (compilePureComp M c) ≤ 2 * cDepth c + 35 * cBranches c)
    (qR : ℕ) (la : Bool)
    (cI : Comp (HybOps' C ℓ encT idOf) (I₀'.withSamp (unifSamplers fsStateSampleSort (fun _ => 1)))
      [rInH] (.prod .unit stTy))
    (cP : Comp (HybOps' C ℓ encT idOf) (I₀'.withSamp (unifSamplers fsStateSampleSort (fun _ => 1)))
      [stTy, ratchetQ] (.sum (.prod ratchetR stTy) (.prod .unit (.prod .unit stTy))))
    (hI : cDepth cI ≤ 15 ∧ cBranches cI ≤ 1)
    (hP : 2 * cDepth cP + 35 * cBranches cP ≤ 450)
    (Rz Ra : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I₂
      (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) rIn₂ .unit .bool .unit .unit .bool)
    (hEq : cDepth Rz.init = cDepth (compilePureComp M cI) ∧
      cDepth Rz.handlePre = cDepth (compilePureComp M cP) ∧
      cDepth Rz.chDone = cDepth (compilePureComp M (hybChDoneC (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1)) ∧
      cDepth Rz.resume = cDepth (compilePureComp M (hybResumeC (I₀ := I₀') (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 maxForwardJumps qR la)) ∧
      cDepth Rz.handlePost = cDepth (compilePureComp M (hybHandlePostC (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1)) ∧
      cDepth Rz.finish = cDepth (compilePureComp M (hybFinishC (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 la)) ∧
      cDepth Ra.finish = cDepth (compilePureComp M (hybFinishAuthC (ae := lAeadR C clampedProtoSignalCodec ℓ encT idOf) (G := lChainPRG C.F) (kPRG := 1) (kAEAD := 1)))) :
    cDepth Rz.init ≤ 450 ∧ cDepth Rz.handlePre ≤ 450 ∧ cDepth Rz.chDone ≤ 450 ∧
    cDepth Rz.resume ≤ 450 ∧ cDepth Rz.handlePost ≤ 450 ∧ cDepth Rz.finish ≤ 450 ∧
    cDepth Ra.finish ≤ 450 := by
  have hRes := hybResumeC_cDepth_cBranches_le (I₀ := I₀')
    (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 maxForwardJumps qR la
  have hD : ∀ {Γ t} (c : Comp _ _ Γ t), cDepth c ≤ 15 → cBranches c ≤ 1 →
      cDepth (compilePureComp M c) ≤ 450 := fun c hd hb => (hM c).trans (by omega)
  have hFin : cDepth (hybFinishC (I := I₀'.withSamp (unifSamplers fsStateSampleSort (fun _ => 1)))
        (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 la) ≤ 15 ∧
      cBranches (hybFinishC (I := I₀'.withSamp (unifSamplers fsStateSampleSort (fun _ => 1)))
        (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 la) ≤ 1 := by
    cases la <;> exact ⟨by dsimp only [hybFinishC, hsLf, hsB, hsWin, orE, beqBoolE,
        Expr.v0, Expr.v1, cDepth, eDepth]; omega,
      by dsimp only [hybFinishC, hsLf, hsB, hsWin, orE, beqBoolE,
        Expr.v0, Expr.v1, cBranches, eBranches]; omega⟩
  rw [hEq.1, hEq.2.1, hEq.2.2.1, hEq.2.2.2.1, hEq.2.2.2.2.1, hEq.2.2.2.2.2.1, hEq.2.2.2.2.2.2]
  exact ⟨hD cI hI.1 hI.2, (hM cP).trans hP,
    hD _ (by dsimp only [hybChDoneC, cDepth, eDepth]; omega) (by dsimp only [hybChDoneC, cBranches, eBranches]; omega),
    (hM _).trans (by omega),
    hD _ (by dsimp only [hybHandlePostC, Expr.v0, cDepth, eDepth]; omega)
      (by dsimp only [hybHandlePostC, Expr.v0, cBranches, eBranches]; omega),
    hD _ hFin.1 hFin.2,
    hD _ (by dsimp only [hybFinishAuthC, cDepth, eDepth]; omega) (by dsimp only [hybFinishAuthC, cBranches, eBranches]; omega)⟩

omit [BitCodec Pt] [Zero Pt] in
private theorem static_prgRed_cDepth_le [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (qR m : ℕ) :
    let Rz := fsPrgRedZeroAtomic (Pt := Pt) C ℓ encT idOf qR m
    let Ra := fsPrgRedAuthAtomic (Pt := Pt) C ℓ encT idOf qR m
    cDepth Rz.init ≤ 450 ∧ cDepth Rz.handlePre ≤ 450 ∧ cDepth Rz.chDone ≤ 450 ∧
    cDepth Rz.resume ≤ 450 ∧ cDepth Rz.handlePost ≤ 450 ∧ cDepth Rz.finish ≤ 450 ∧
    cDepth Ra.finish ≤ 450 := by
  let M := prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf
  have hS : ∀ s, cDepth (M.sampMacro s) ≤ 35 := by
    rintro ((e | ⟨⟨⟩⟩) | (_ | _ | b))
    · exact nomatch e
    · dsimp only [M, prgZeroMacroBundle, sampleIdealComp, sampleU64Comp,
        signalEncodeSerOnlyExpr, exprWkTop1, Expr.renameM, lHeaderExpr, saltOfSlotAdExpr,
        pkLitExpr, idKeyLitExpr, opPure, opPtEncPk, opSym, cDepth, eDepth]; decide
    · dsimp only [M, prgZeroMacroBundle, cDepth, eDepth]; decide
    · dsimp only [M, prgZeroMacroBundle, cDepth, eDepth]; decide
    · cases b <;> (dsimp only [M, prgZeroMacroBundle, cDepth, eDepth]; decide)
  let I₀' := Iface.withSamp (prgIface (HSig' Pt ℓ))
    (idealSamplers (.prod .nat (.base .ad)) (.base .ct) (lIdeal C clampedProtoSignalCodec ℓ encT) 1)
  let ae := lAeadR C clampedProtoSignalCodec ℓ encT idOf; let G := lChainPRG C.F
  let sampId := fun {Δ} (ia : Expr (HybOps' C ℓ encT idOf) Δ (.prod .nat (.base .ad))) =>
    Comp.sample (O := HybOps' C ℓ encT idOf) (I := PrgRedZeroIface' C ℓ encT)
      (Sum.inl (Sum.inr ()) : (Empty ⊕ Unit) ⊕ UniformSamplerTag Bool) ia
  have hPre := hybHandlePreC_cDepth_cBranches_le (I₀ := I₀') ae G 1 1 maxForwardJumps qR
    (m / 2) 0 (isLookaheadHop m) sampId none none (dE := 25) (bE := 1) (dD := 25) (bD := 1)
    le_rfl le_rfl
    (fun {Δ} => by
      change cDepth (encIdxBody (I := _) ae G 1 1 0 sampId none (Γ := Δ)) ≤ 25 ∧
        cBranches (encIdxBody (I := _) ae G 1 1 0 sampId none (Γ := Δ)) ≤ 1
      dsimp only [encIdxBody, sampId, hsKeysT, isCompromisedE, isCompromisedBody, hsCorrAt,
        aeadEncE, callE, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, cDepth, eDepth,
        cBranches, eBranches]; exact ⟨by omega, by omega⟩)
    (fun {Δ} => by
      dsimp only [decIdxBody, hsKeysT, isCompromisedE, isCompromisedBody, hsCorrAt, aeadDecE,
        callE, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, cDepth, eDepth, cBranches,
        eBranches]; exact ⟨by omega, by omega⟩)
  let Pz := prgRedZeroProg ae G 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1 qR maxForwardJumps m
  exact static_hybRed_cDepth_le (I₀' := I₀') M
    (cDepth_compilePureComp_le_branches M (hybOpMacro_eDepth_le_local C encT idOf) hS (fun g => nomatch g))
    qR (isLookaheadHop m) Pz.init Pz.handlePre
    ⟨by dsimp only [Pz, prgRedZeroProg, initHSE, mkHS, Expr.v0, Expr.v1, cDepth, eDepth]; omega,
     by dsimp only [Pz, prgRedZeroProg, initHSE, mkHS, Expr.v0, Expr.v1, cBranches, eBranches]; omega⟩
    ((Nat.add_le_add (Nat.mul_le_mul_left 2 hPre.1) (Nat.mul_le_mul_left 35 hPre.2)).trans (by decide))
    _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

omit [BitCodec Pt] [Zero Pt] in
private theorem static_multiRed_cDepth_le [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (qR : ℕ) (la : Bool) :
    let Rz := fsMultiRedAtomic (Pt := Pt) C ℓ encT idOf qR la
    let Ra := fsMultiRedAuthAtomic (Pt := Pt) C ℓ encT idOf qR la
    cDepth Rz.init ≤ 450 ∧ cDepth Rz.handlePre ≤ 450 ∧ cDepth Rz.chDone ≤ 450 ∧
    cDepth Rz.resume ≤ 450 ∧ cDepth Rz.handlePost ≤ 450 ∧ cDepth Rz.finish ≤ 450 ∧
    cDepth Ra.finish ≤ 450 := by
  let M := multiMacroBundle (Pt := Pt) C ℓ encT idOf
  have hS : ∀ s, cDepth (M.sampMacro s) ≤ 35 := by
    rintro (⟨⟨⟩⟩ | (_ | _ | b))
    · dsimp only [M, multiMacroBundle, sampleIdealComp, sampleU64Comp,
        signalEncodeSerOnlyExpr, exprWkTop1, Expr.renameM, lHeaderExpr, saltOfSlotAdExpr,
        pkLitExpr, idKeyLitExpr, opPure, opPtEncPk, opSym, cDepth, eDepth]; decide
    · dsimp only [M, multiMacroBundle, cDepth, eDepth]; decide
    · dsimp only [M, multiMacroBundle, cDepth, eDepth]; decide
    · cases b <;> (dsimp only [M, multiMacroBundle, cDepth, eDepth]; decide)
  have hQ : ∀ g, cDepth (M.queryMacro g) ≤ 35 := fun g => by
    cases g <;> (dsimp only [M, multiMacroBundle, cDepth, eDepth]; decide)
  let I₀' := otccaIface (S := HSig' Pt ℓ) (.prod .nat (.base .ad)) (.base .msg)
    (.base .ct) (lIdeal C clampedProtoSignalCodec ℓ encT) 1
  let ae := lAeadR C clampedProtoSignalCodec ℓ encT idOf; let G := lChainPRG C.F
  let N := if la then qR + (maxForwardJumps + 1) else qR
  let sampId := fun {Δ} (ia : Expr (HybOps' C ℓ encT idOf) Δ (.prod .nat (.base .ad))) =>
    Comp.sample (O := HybOps' C ℓ encT idOf) (I := MultiRedIface' C ℓ encT)
      (Sum.inl () : Unit ⊕ UniformSamplerTag Bool) ia
  let sEncOpt := some (fun {Δ} => otSpecialEncC (Γ := Δ) ae G 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1)
  let sDecOpt := some (fun {Δ} => otSpecialDecC (Γ := Δ) ae G 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1)
  have hPre := hybHandlePreC_cDepth_cBranches_le (I₀ := I₀') ae G 1 1 maxForwardJumps qR N N la
    sampId sEncOpt sDecOpt (dE := 40) (bE := 3) (dD := 40) (bD := 3) (by decide) (by decide)
    (fun {Δ} => by
      change cDepth (encIdxBody (I := _) ae G 1 1 N sampId sEncOpt (Γ := Δ)) ≤ 40 ∧
        cBranches (encIdxBody (I := _) ae G 1 1 N sampId sEncOpt (Γ := Δ)) ≤ 3
      dsimp only [encIdxBody, sampId, sEncOpt, otSpecialEncC, hsKeysT, isCompromisedE,
        isCompromisedBody, hsCorrAt, aeadEncE, callE, callC, Expr.v0, Expr.v1, Expr.v2,
        Expr.v3, Expr.v4, Expr.v5, cDepth, eDepth, cBranches, eBranches]; exact ⟨by omega, by omega⟩)
    (fun {Δ} => by
      change cDepth (decIdxBody (I := _) ae G 1 1 N sDecOpt (Γ := Δ)) ≤ 40 ∧
        cBranches (decIdxBody (I := _) ae G 1 1 N sDecOpt (Γ := Δ)) ≤ 3
      dsimp only [decIdxBody, sDecOpt, otSpecialDecC, hsKeysT, isCompromisedE,
        isCompromisedBody, hsCorrAt, aeadDecE, callE, callC, Expr.v0, Expr.v1, Expr.v2,
        Expr.v3, Expr.v4, Expr.v5, cDepth, eDepth, cBranches, eBranches]; exact ⟨by omega, by omega⟩)
  let Pz := multiRedProg ae G 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1 qR maxForwardJumps N la
  exact static_hybRed_cDepth_le (I₀' := I₀') M
    (cDepth_compilePureComp_le_branches M (hybOpMacro_eDepth_le_local C encT idOf) hS hQ)
    qR la Pz.init Pz.handlePre ⟨by change 10 ≤ 15; omega, by change 1 ≤ 1; omega⟩
    ((Nat.add_le_add (Nat.mul_le_mul_left 2 hPre.1) (Nat.mul_le_mul_left 35 hPre.2)).trans (by decide))
    _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem extTs2Structural_of_guarded
    {C : Crypto} {encT : Pt → PublicKey} {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface (atomicSig ℓ Pt) T} {rIn : Ty (atomicSig ℓ Pt)}
    {P : Prop} [Decidable P]
    {R_act : TwoStageCostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) I₀
      (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool}
    {R_stAct : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I₀
      (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool}
    (hInst : instDynRed2 (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey
        (guardTwoStageRed P R_act .unit (.inl .none) .unit (.bool false)) =
      guardTwoStageRed P R_stAct .unit (.inl .none) .unit (.bool false))
    (hNoAct : PhaseNoLIds R_act)
    (hDepAct : cDepth R_stAct.init ≤ 450 ∧ cDepth R_stAct.handlePre ≤ 450 ∧
      cDepth R_stAct.chDone ≤ 450 ∧ cDepth R_stAct.resume ≤ 450 ∧
      cDepth R_stAct.handlePost ≤ 450 ∧ cDepth R_stAct.finish ≤ 450) :
    ExtTs2Structural (guardTwoStageRed P R_act .unit (.inl .none) .unit (.bool false)) := by
  dsimp (config := { proj := false }) only [ExtTs2Structural]; rw [hInst]
  by_cases hG : P
  · rw [guardTwoStageRed, ite_pos_local hG, guardTwoStageRed, ite_pos_local hG]
    exact ⟨hNoAct, hDepAct⟩
  · rw [guardTwoStageRed, ite_neg_local hG, guardTwoStageRed, ite_neg_local hG]
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
      by dsimp only [dummyTwoStageRed, Expr.wkClosed, Expr.renameM, cDepth, eDepth]; decide⟩

private theorem extCoin2Structural_prgRed [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (qR m : ℕ) (isAuth : Bool) :
    ExtTs2Structural (if isAuth then dynFsPrgRedAuthExt (Pt := Pt) ℓ C encT qR m
      else dynFsPrgRedZeroExt (Pt := Pt) ℓ C encT qR m) := by
  have hNo : ∀ {Γ t} (c : Comp _ _ Γ t),
      noLIdsC (compilePureComp (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT) c) = true :=
    noLIdsC_compilePureComp (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT)
      (noLIdsE_hybOpMacroExt C encT) (fun _ => noLIdsC_liftStaticC _) (fun g => nomatch g)
  have hSt := static_prgRed_cDepth_le (Pt := Pt) (ℓ := ℓ) C encT
    (idsOf defaultIdKey defaultIdKey) qR m
  cases isAuth
  · exact extTs2Structural_of_guarded (dynFsPrgRedZeroExt_inst_fs ℓ C encT defaultIdKey defaultIdKey qR m)
      (by dsimp only [fsPrgRedZeroAtomicExt, compilePureTwoStageRed, castHandlePre, castResume, castHandle]
          exact ⟨hNo _, hNo _, hNo _, hNo _, hNo _, hNo _⟩)
      ⟨hSt.1, hSt.2.1, hSt.2.2.1, hSt.2.2.2.1, hSt.2.2.2.2.1, hSt.2.2.2.2.2.1⟩
  · exact extTs2Structural_of_guarded (dynFsPrgRedAuthExt_inst_fs ℓ C encT defaultIdKey defaultIdKey qR m)
      (by dsimp only [fsPrgRedAuthAtomicExt, compilePureTwoStageRed, castHandlePre, castResume, castHandle]
          exact ⟨hNo _, hNo _, hNo _, hNo _, hNo _, hNo _⟩)
      ⟨hSt.1, hSt.2.1, hSt.2.2.1, hSt.2.2.2.1, hSt.2.2.2.2.1, hSt.2.2.2.2.2.2⟩

private theorem extAdv2Structural_multiRed [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (qR : ℕ) (la isAuth : Bool) :
    ExtTs2Structural (if isAuth
      then (dynFsMultiRedAuthExt (Pt := Pt) ℓ C encT qR la : A2ExtRed ℓ Pt C encT)
      else dynFsMultiRedExt (Pt := Pt) ℓ C encT qR la) := by
  have hNo : ∀ {Γ t} (c : Comp _ _ Γ t),
      noLIdsC (compilePureComp (multiMacroBundleExt (Pt := Pt) ℓ C encT) c) = true :=
    noLIdsC_compilePureComp (multiMacroBundleExt (Pt := Pt) ℓ C encT)
      (noLIdsE_hybOpMacroExt C encT) (noLIdsC_multiSampMacroExt C encT)
      (noLIdsC_multiQueryMacroExt C encT)
  have hSt := static_multiRed_cDepth_le (Pt := Pt) (ℓ := ℓ) C encT
    (idsOf defaultIdKey defaultIdKey) qR la
  cases isAuth
  · exact extTs2Structural_of_guarded (dynFsMultiRedExt_inst_fs ℓ C encT defaultIdKey defaultIdKey qR la)
      (by dsimp only [fsMultiRedAtomicExt, compilePureTwoStageRed]
          exact ⟨hNo _, hNo _, hNo _, hNo _, hNo _, hNo _⟩)
      ⟨hSt.1, hSt.2.1, hSt.2.2.1, hSt.2.2.2.1, hSt.2.2.2.2.1, hSt.2.2.2.2.2.1⟩
  · exact extTs2Structural_of_guarded (dynFsMultiRedAuthExt_inst_fs ℓ C encT defaultIdKey defaultIdKey qR la)
      (by dsimp only [fsMultiRedAuthAtomicExt, compilePureTwoStageRed]
          exact ⟨hNo _, hNo _, hNo _, hNo _, hNo _, hNo _⟩)
      ⟨hSt.1, hSt.2.1, hSt.2.2.1, hSt.2.2.2.1, hSt.2.2.2.2.1, hSt.2.2.2.2.2.2⟩

omit [BitCodec Pt] [Zero Pt] in
private theorem prgSampMacro_lift_le_local [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (hℓ : ℓ < 10 ^ 6) :
    ∀ s, (liftC (coinOnlyBaseIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
      (fsTblCoin ℓ Pt C encT) (noStbl (coinOnlyBaseIface ℓ Pt))
      ((prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s)).cost + 2 ≤ 5 * prgSC s := by
  intro s
  have hc := prgSampMacro_cost_le (Pt := Pt) C ℓ encT idOf hℓ s
  have hl := liftC_cost_le_add (I := coinOnlyBaseIface ℓ Pt) (E := coinEmb (sessPrimSpec ℓ Pt))
    (tbl := fsTblCoin ℓ Pt C encT) (stbl := noStbl _) ((prgZeroMacroBundle C ℓ encT idOf).sampMacro s)
  rcases s with (e | ⟨⟩) | (_ | _ | (_ | _))
  · exact nomatch e
  · have hov : ovC (fsTblCoin ℓ Pt C encT) ((prgZeroMacroBundle C ℓ encT idOf).sampMacro (.inl (.inr ()))) ≤ 2500 := by
      dsimp only [prgZeroMacroBundle, fsTblCoin, sampleIdealComp, sampleU64Comp]
      simp only [ovC, ovG, qFree, opPure, fsTbl, OpQTbl.sum, OpQTbl.none', ↓reduceIte, Nat.zero_add]
      exact ovE_sampleIdeal_ret_le_2500 C encT (primEmbR (sessPrimSpec ℓ Pt))
    have := hl.trans (Nat.add_le_add_left hov _); dsimp only [prgSC] at hc ⊢; omega
  all_goals (change _ ≤ _ + 0 at hl; omega)

omit [BitCodec Pt] [Zero Pt] in
private theorem multiSampMacro_lift_le_local [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (hℓ : ℓ < 10 ^ 6) :
    ∀ s, (liftC (slotOtccaTargetIface ℓ Pt) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
      (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl _)
      ((multiMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s)).cost + 2 ≤ 5 * multiSC s := by
  intro s
  have hc := multiSampMacro_cost_le (Pt := Pt) C ℓ encT idOf hℓ s
  have hl := liftC_cost_le_add (I := slotOtccaTargetIface ℓ Pt)
    (E := TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
    (tbl := fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (stbl := noStbl _)
    ((multiMacroBundle C ℓ encT idOf).sampMacro s)
  rcases s with u | (_ | _ | (_ | _))
  · cases u
    have hov : ovC (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) ((multiMacroBundle C ℓ encT idOf).sampMacro (.inl ())) ≤ 2500 := by
      dsimp only [multiMacroBundle, fsTblAdv, sampleIdealComp, sampleU64Comp]
      simp only [ovC, ovG, qFree, opPure, fsTbl, OpQTbl.sum, OpQTbl.none', ↓reduceIte, Nat.zero_add]
      exact ovE_sampleIdeal_ret_le_2500 C encT (TEmbed.primL (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
    have := hl.trans (Nat.add_le_add_left hov _); dsimp only [multiSC] at hc ⊢; omega
  all_goals (change _ ≤ _ + 0 at hl; dsimp only [multiSC] at hc ⊢; omega)

omit [BitCodec Pt] [Zero Pt] in
private theorem multiQueryMacro_lift_le_local [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (hℓ : ℓ < 10 ^ 6) :
    ∀ g, (liftC (slotOtccaTargetIface ℓ Pt) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
      (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl _)
      ((multiMacroBundle (Pt := Pt) C ℓ encT idOf).queryMacro g)).cost + 2 ≤ 5 * multiQC g := fun g => by
  have hc := multiQueryMacro_cost_le (Pt := Pt) C ℓ encT idOf hℓ g
  have hl := liftC_cost_le_add (I := slotOtccaTargetIface ℓ Pt)
    (E := TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
    (tbl := fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (stbl := noStbl _)
    ((multiMacroBundle C ℓ encT idOf).queryMacro g)
  cases g <;> (change _ ≤ _ + 0 at hl; dsimp only [multiQC] at hc ⊢; omega)

private theorem fs2Kit_liftC_cost_eq
    {C : Crypto} {encT : Pt → PublicKey} {hw0 : 0 < w}
    (K : Fs2LiftKit ℓ Pt C encT w hw0 n_red) {Γ t}
    (c : Comp (atomicFsOps ℓ Pt C encT) K.I₀ Γ t) :
    (K.liftC c).cost = (liftC K.I₀ K.Emb K.tbl (noStbl K.I₀) c).cost :=
  (cost_inlR _ _ _).trans (liftC_reSampC_cost (I := K.I₀) (fsSampFn ℓ Pt w hw0) K.Emb K.tbl c)

private theorem ts2_static_tail_costs [DecidableEq Pt]
    {C : Crypto} {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {hw0 : 0 < w}
    (K : Fs2LiftKit ℓ Pt C encT w hw0 n_red)
    {I₀' : Iface (HSig' Pt ℓ) K.T}
    (M : PureMacroBundle (HybOps' C ℓ encT idOf) (atomicFsOps ℓ Pt C encT)
      (I₀'.withSamp (unifSamplers fsStateSampleSort (fun _ => 1))) K.I₀)
    {sC : (I₀'.withSamp (unifSamplers fsStateSampleSort (fun _ => 1))).smp.Samp → ℕ}
    {qC : (I₀'.withSamp (unifSamplers fsStateSampleSort (fun _ => 1))).Tag → ℕ}
    (hS : sC (.inr (.base true)) ≤ 260)
    (hL5 : ∀ {Γ t} (c : Comp _ _ Γ t), cleanC c = true →
      (K.liftC (compilePureComp M c)).cost ≤ 5 * compCostBound hybOpCU sC qC c)
    (la : Bool) :
    let ae := lAeadR C clampedProtoSignalCodec ℓ encT idOf; let G := lChainPRG C.F
    let I' := I₀'.withSamp (unifSamplers fsStateSampleSort (fun _ => 1))
    (K.liftC (compilePureComp M (hybChDoneC (I := I') ae G 1 1))).cost ≤ 50 ∧
    (K.liftC (compilePureComp M (hybResumeC (I₀ := I₀') ae G 1 1 maxForwardJumps (fsQ q) la))).cost ≤
      5 * (20000 + 12000000 * fsQ q) ∧
    (K.liftC (compilePureComp M (hybHandlePostC (I := I') ae G 1 1))).cost ≤ 100 ∧
    (K.liftC (compilePureComp M (hybFinishC (I := I') ae G 1 1 la))).cost ≤ 500 ∧
    (K.liftC (compilePureComp M (hybFinishAuthC (I := I') (ae := ae) (G := G) (kPRG := 1) (kAEAD := 1)))).cost ≤ 500 :=
  ⟨(hL5 _ rfl).trans (by dsimp only [hybChDoneC, compCostBound, exprCostBound]; omega),
   (hL5 _ rfl).trans (Nat.mul_le_mul_left 5
     (hybResumeC_cost_le (Pt := Pt) C ℓ encT idOf (I₀ := I₀') (sC := sC) (qC := qC) hS (fsQ q) la)),
   (hL5 _ rfl).trans (by dsimp only [hybHandlePostC, Expr.v0, compCostBound, exprCostBound]; omega),
   (hL5 _ rfl).trans (by
     dsimp only [hybFinishC, hsLf, hsB, hsWin, orE, beqBoolE,
       Expr.v0, Expr.v1, compCostBound, exprCostBound]; omega),
   (hL5 _ rfl).trans (by dsimp only [hybFinishAuthC, compCostBound, exprCostBound]; omega)⟩

private theorem coin2_static_phase_costs [DecidableEq Pt] {m : ℕ}
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (hw0 : 0 < w) (hℓ : ℓ < 10 ^ 6) (hm : m ≤ 2 * (fsQ q + maxForwardJumps + 1)) :
    let K := coinLiftKit ℓ Pt C encT w hw0 n_red
    let RLz := liftRestRed2 K.I₀R K.Emb K.tbl (noStbl K.I₀R) K.Rt (reSampR2 (fsSampFn ℓ Pt w hw0)
      (fsPrgRedZeroAtomic (Pt := Pt) C ℓ encT idOf (fsQ q) m))
    let RLa := liftRestRed2 K.I₀R K.Emb K.tbl (noStbl K.I₀R) K.Rt (reSampR2 (fsSampFn ℓ Pt w hw0)
      (fsPrgRedAuthAtomic (Pt := Pt) C ℓ encT idOf (fsQ q) m))
    PhaseCost6 (fsQ q) 0 RLz ∧ PhaseCost6 (fsQ q) 0 RLa := by
  intro K RLz RLa
  have hm2 : m / 2 ≤ fsQ q + 25002 := by have : maxForwardJumps = 25000 := rfl; omega
  have hpowJ : ∀ k : ℕ, k + 25002 < 2 ^ (k + 15) := fun k => by
    induction k with
    | zero => decide
    | succ k ih => rw [show k + 1 + 15 = (k + 15) + 1 by omega, Nat.pow_succ]; omega
  have hbJ : bits (m / 2) ≤ fsQ q + 15 := by
    rcases Nat.eq_zero_or_pos (m / 2) with h0 | hpos
    · rw [h0]; change 1 ≤ _; omega
    · have := Nat.log_lt_of_lt_pow (by omega) (lt_of_le_of_lt hm2 (hpowJ (fsQ q)))
      change Nat.log 2 (m / 2) + 1 ≤ _; omega
  let I₀' := Iface.withSamp (prgIface (HSig' Pt ℓ))
    (idealSamplers (.prod .nat (.base .ad)) (.base .ct) (lIdeal C clampedProtoSignalCodec ℓ encT) 1)
  have hh := hybHandlePreC_cost_le (Pt := Pt) C ℓ encT idOf (I₀ := I₀') (sC := prgSC)
    (qC := Empty.elim) (by dsimp [prgSC]; omega) (by dsimp [prgSC]; omega) (mSlot := 0)
    hm2 (Nat.zero_le _) (isLookaheadHop m)
    (fun {Δ} ia => Comp.sample (O := HybOps' C ℓ encT idOf) (I := PrgRedZeroIface' C ℓ encT)
      (Sum.inl (Sum.inr ()) : (Empty ⊕ Unit) ⊕ UniformSamplerTag Bool) ia) none none
    (fun ia => by change exprCostBoundUB hybOpCU ia + 2190000 ≤ exprCostBoundUB hybOpCU ia + 2500000; omega)
    trivial trivial
  have hL5 : ∀ {Γ t} (c : Comp _ _ Γ t), cleanC c = true →
      (K.liftC (compilePureComp (prgZeroMacroBundle C ℓ encT idOf) c)).cost ≤
        5 * compCostBound hybOpCU prgSC Empty.elim c := fun c hc => by
    rw [fs2Kit_liftC_cost_eq K]
    exact liftC_compilePureComp_cost_le5 _ _ _ _ _ _ (hybOpMacro_cost_le C ℓ encT idOf hℓ)
      (hybOpMacro_lift_le_local C encT idOf _ (primEmbR (sessPrimSpec ℓ Pt)) hℓ)
      (prgSampMacro_lift_le_local C encT idOf hℓ) (fun e => nomatch e) hc
  have hb0 : bits 0 = 1 := rfl
  have hcI : RLz.init.cost ≤ 5 * (500 + fsQ q) :=
    (hL5 _ rfl).trans (Nat.mul_le_mul_left 5 (by
      dsimp only [prgRedZeroProg, initHSE, mkHS, Expr.v0, Expr.v1, compCostBound, exprCostBound, prgSC]
      rw [hb0]; omega))
  have hcP : RLz.handlePre.cost ≤ 5 * (60000000 + 2000 * fsQ q) := (hL5 _ rfl).trans (Nat.mul_le_mul_left 5 hh)
  obtain ⟨hcC, hcR, hcO, hcFz, hcFa⟩ := ts2_static_tail_costs (q := q) K
    (prgZeroMacroBundle C ℓ encT idOf) (sC := prgSC) (qC := Empty.elim) (by dsimp [prgSC]; omega) hL5 (isLookaheadHop m)
  exact ⟨⟨hcI, hcP, hcC, hcR, hcO, hcFz⟩, ⟨hcI, hcP, hcC, hcR, hcO, hcFa⟩⟩

omit [BitCodec Pt] [Zero Pt] in
private theorem adv2_hybHandlePreC_cost_le [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (la : Bool) :
    let mSlot := if la then fsQ q + (maxForwardJumps + 1) else fsQ q
    let I₀' := otccaIface (S := HSig' Pt ℓ) (.prod .nat (.base .ad)) (.base .msg)
      (.base .ct) (lIdeal C clampedProtoSignalCodec ℓ encT) 1
    compCostBound hybOpCU multiSC multiQC
      (hybHandlePreC (I₀ := I₀') (ReductionDsl.FsAtomicBounds.lAE C ℓ encT idOf)
        (ReductionDsl.FsAtomicBounds.lG C) 1 1 maxForwardJumps (fsQ q) mSlot mSlot la
        (fun ia => Comp.sample (O := HybOps' C ℓ encT idOf) (I := MultiRedIface' C ℓ encT)
          (Sum.inl () : Unit ⊕ UniformSamplerTag Bool) ia)
        (some (otSpecialEncC (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
          (lIdeal C clampedProtoSignalCodec ℓ encT) 1))
        (some (otSpecialDecC (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
          (lIdeal C clampedProtoSignalCodec ℓ encT) 1))) ≤
      60000000 + 2000 * fsQ q := by
  intro mSlot I₀'
  have hmfj : maxForwardJumps = 25000 := rfl
  have hN : mSlot ≤ fsQ q + 25002 := by dsimp only [mSlot]; split_ifs <;> omega
  exact hybHandlePreC_cost_le (Pt := Pt) C ℓ encT idOf (I₀ := I₀')
    (sC := multiSC) (qC := multiQC) (by dsimp [multiSC]; omega) (by dsimp [multiSC]; omega)
    hN hN la
    (fun ia => Comp.sample (O := HybOps' C ℓ encT idOf) (I := MultiRedIface' C ℓ encT)
      (Sum.inl () : Unit ⊕ UniformSamplerTag Bool) ia)
    (some (otSpecialEncC (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1))
    (some (otSpecialDecC (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1))
    (fun ia => by change exprCostBoundUB hybOpCU ia + 2190000 ≤ exprCostBoundUB hybOpCU ia + 2500000; omega)
    (fun x => by
      dsimp only [I₀', otSpecialEncC, callC, HybOps', MultiRedIface', Ops.sum,
        CryptoGames.PRG.Costed.prgOps, CryptoGames.OTCCA.Costed.otccaOps, otccaIface,
        Iface.withSamp, Expr.v0, Expr.v1, compCostBoundUB, exprCostBoundUB, multiSC, multiQC]
      omega)
    (fun x => by change exprCostBoundUB hybOpCU x + 63000 ≤ exprCostBoundUB hybOpCU x + 70000; omega)

private theorem adv2_static_handlePre_cost [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (hw0 : 0 < w) (hℓ : ℓ < 10 ^ 6) (la : Bool) :
    let K := slotLiftKit ℓ Pt C encT w hw0 n_red
    let RLm := liftRestRed2 K.I₀R K.Emb K.tbl (noStbl K.I₀R) K.Rt
      (reSampR2 (fsSampFn ℓ Pt w hw0) (fsMultiRedAtomic (Pt := Pt) C ℓ encT idOf (fsQ q) la))
    RLm.handlePre.cost ≤ 5 * (60000000 + 2000 * fsQ q) := by
  intro K RLm
  have hh := adv2_hybHandlePreC_cost_le (ℓ := ℓ) (q := q) C encT idOf la
  have hRs := (cost_inlR (withOpQ K.I₀R K.Emb K.tbl (noStbl K.I₀R)) K.Rt _).trans
    (liftC_reSampC_cost (I := K.I₀) (fsSampFn ℓ Pt w hw0) K.Emb K.tbl
      (fsMultiRedAtomic (Pt := Pt) C ℓ encT idOf (fsQ q) la).handlePre)
  change (Comp.inlR _ K.Rt (liftC K.I₀R K.Emb K.tbl (noStbl K.I₀R)
    (reSampC (fsSampFn ℓ Pt w hw0) (fsMultiRedAtomic (Pt := Pt) C ℓ encT idOf (fsQ q) la).handlePre))).cost ≤ _
  rw [hRs]
  exact (liftC_compilePureComp_cost_le5 _ _ _ _ _ _ (hybOpMacro_cost_le C ℓ encT idOf hℓ)
    (hybOpMacro_lift_le_local C encT idOf _ (TEmbed.primL (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)) hℓ)
    (multiSampMacro_lift_le_local C encT idOf hℓ)
    (multiQueryMacro_lift_le_local C encT idOf hℓ) rfl).trans (Nat.mul_le_mul_left 5 hh)

private theorem adv2_static_phase_costs [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (hw0 : 0 < w) (hℓ : ℓ < 10 ^ 6) (la : Bool) :
    let K := slotLiftKit ℓ Pt C encT w hw0 n_red
    let RLm := liftRestRed2 K.I₀R K.Emb K.tbl (noStbl K.I₀R) K.Rt
      (reSampR2 (fsSampFn ℓ Pt w hw0) (fsMultiRedAtomic (Pt := Pt) C ℓ encT idOf (fsQ q) la))
    let RLa := liftRestRed2 K.I₀R K.Emb K.tbl (noStbl K.I₀R) K.Rt
      (reSampR2 (fsSampFn ℓ Pt w hw0) (fsMultiRedAuthAtomic (Pt := Pt) C ℓ encT idOf (fsQ q) la))
    PhaseCost6 (fsQ q) 0 RLm ∧ PhaseCost6 (fsQ q) 0 RLa := by
  intro K RLm RLa
  have hb0 : bits 0 = 1 := rfl
  have hcP := adv2_static_handlePre_cost (n_red := n_red) (q := q) C encT idOf hw0 hℓ la
  have hL5 : ∀ {Γ t} (c : Comp _ _ Γ t), cleanC c = true →
      (K.liftC (compilePureComp (multiMacroBundle C ℓ encT idOf) c)).cost ≤
        5 * compCostBound hybOpCU multiSC multiQC c := fun c hc => by
    rw [fs2Kit_liftC_cost_eq K]
    exact liftC_compilePureComp_cost_le5 _ _ _ _ _ _ (hybOpMacro_cost_le C ℓ encT idOf hℓ)
      (hybOpMacro_lift_le_local C encT idOf _ (TEmbed.primL (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)) hℓ)
      (multiSampMacro_lift_le_local C encT idOf hℓ) (multiQueryMacro_lift_le_local C encT idOf hℓ) hc
  have hcI : RLm.init.cost ≤ 5 * (500 + fsQ q) :=
    (hL5 _ rfl).trans (Nat.mul_le_mul_left 5 (by
      dsimp only [multiRedProg, initHSE, mkHS, Expr.v0, compCostBound, exprCostBound, multiSC]
      rw [hb0]; omega))
  obtain ⟨hcC, hcR, hcO, hcFm, hcFa⟩ := ts2_static_tail_costs (q := q) K
    (multiMacroBundle C ℓ encT idOf) (sC := multiSC) (qC := multiQC) (by dsimp [multiSC]; omega) hL5 la
  exact ⟨⟨hcI, hcP, hcC, hcR, hcO, hcFm⟩, ⟨hcI, hcP, hcC, hcR, hcO, hcFa⟩⟩

private theorem ts2_dyn_wrap_comb [DecidableEq Pt] {qF : ℕ}
    {C : Crypto} {encT : Pt → PublicKey}
    {hw0 : 0 < w} (K : Fs2LiftKit ℓ Pt C encT w hw0 n_red) {rIn : Ty (atomicSig ℓ Pt)}
    (R_ext : TwoStageCostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) K.I₀
      (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool)
    (R_st : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) K.I₀
      (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool)
    (hInst : instDynRed2 (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext = R_st)
    (hNo : PhaseNoLIds R_ext)
    (hC : PhaseCost6 qF 0 (liftRestRed2 K.I₀R K.Emb K.tbl (noStbl K.I₀R) K.Rt (reSampR2 (fsSampFn ℓ Pt w hw0) R_st)))
    (hZ : PhaseQ0 (liftRestRed2 K.I₀R K.Emb K.tbl (noStbl K.I₀R) K.Rt (reSampR2 (fsSampFn ℓ Pt w hw0) R_st))) :
    let RL := liftRestRed2 K.I₀R K.Emb K.tbl (noStbl K.I₀R) K.Rt
      (reSampR2 (fsSampFn ℓ Pt w hw0) (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext))
    PhaseCost6 qF 50 RL ∧ PhaseQ0 RL ∧
    (∀ wG, PhaseQG wG (liftRestRed2 K.I₀R K.Emb K.tbl (noStbl K.I₀R) K.Rt (reSampR2 (fsSampFn ℓ Pt w hw0) R_st)) →
      PhaseQG wG RL) := by
  subst hInst
  have hW := fs2Kit_elimDynRed2_wrappers K R_ext
  have hCe := fun {Γ Δ t} (ren : ∀ ⦃v⦄, Var (Γ ++ [IdsT ℓ Pt]) v → Var Δ v)
      (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) K.I₀ Γ t) hc =>
    fs2Kit_cost_elimDyn_le K defaultIdKey defaultIdKey ren c hc
  have hQe := fun wTag {Γ Δ t} (ren : ∀ ⦃v⦄, Var (Γ ++ [IdsT ℓ Pt]) v → Var Δ v)
      (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) K.I₀ Γ t) =>
    fs2Kit_queries_elimDyn_eq K defaultIdKey defaultIdKey wTag ren c
  have hW1 := hW.2 (fun _ => 1)
  exact ⟨⟨hW.1.1.trans (Nat.add_le_add_right ((hCe _ _ hNo.1).trans hC.1) 50),
      hW.1.2.1.trans (Nat.add_le_add_right ((hCe _ _ hNo.2.1).trans hC.2.1) 50),
      hW.1.2.2.1.trans (Nat.add_le_add_right ((hCe _ _ hNo.2.2.1).trans hC.2.2.1) 50),
      hW.1.2.2.2.1.trans (Nat.add_le_add_right ((hCe _ _ hNo.2.2.2.1).trans hC.2.2.2.1) 50),
      hW.1.2.2.2.2.1.trans (Nat.add_le_add_right ((hCe _ _ hNo.2.2.2.2.1).trans hC.2.2.2.2.1) 50),
      hW.1.2.2.2.2.2.trans (Nat.add_le_add_right ((hCe _ _ hNo.2.2.2.2.2).trans hC.2.2.2.2.2) 50)⟩,
    ⟨(hW1.1.trans (hQe _ _ R_ext.init)).trans hZ.1,
     (hW1.2.2.1.trans (hQe _ _ R_ext.chDone)).trans hZ.2.1,
     (hW1.2.2.2.2.1.trans (hQe _ _ R_ext.handlePost)).trans hZ.2.2.1,
     (hW1.2.2.2.2.2.trans (hQe _ _ R_ext.finish)).trans hZ.2.2.2⟩,
    fun wG hG => let hWg := hW.2 wG
      ⟨(hWg.1.trans (hQe wG _ R_ext.init)).trans hG.1,
       (hWg.2.1.trans (hQe wG _ R_ext.handlePre)).trans_le hG.2.1,
       (hWg.2.2.1.trans (hQe wG _ R_ext.chDone)).trans hG.2.2.1,
       (hWg.2.2.2.1.trans (hQe wG _ R_ext.resume)).trans hG.2.2.2.1,
       (hWg.2.2.2.2.1.trans (hQe wG _ R_ext.handlePost)).trans hG.2.2.2.2.1,
       (hWg.2.2.2.2.2.trans (hQe wG _ R_ext.finish)).trans hG.2.2.2.2.2⟩⟩

private theorem ts2_q_and_delta_budgets {cI cP cC cR cO cF qP qR xI xP xR : ℕ}
    (hw0 : 0 < w) (hℓ : ℓ < 10 ^ 6)
    (rIn : Ty (atomicSig ℓ Pt)) (hrIn : rIn.NoTbl)
    (hc : cI ≤ 5 * (500 + fsQ q) + 50 ∧ cP ≤ 5 * (60000000 + 2000 * fsQ q) + 50 ∧
      cC ≤ 100 ∧ cR ≤ 5 * (20000 + 12000000 * fsQ q) + 50 ∧ cO ≤ 150 ∧ cF ≤ 550)
    (hqP : qP ≤ 5 * (60000000 + 2000 * fsQ q) + 50)
    (hqR : qR ≤ 5 * (20000 + 12000000 * fsQ q) + 50)
    (hxI : xI ≤ fsOtherXMax ℓ 0 q) (hxP : xP ≤ coinXP_tight ℓ n_red q)
    (hxR : xR ≤ fsOtherXMax ℓ 0 q) :
    let qF := fsQ q; let c_map := fsRatchetCostBudgetN qF (qep + 1)
    let Δ := fsRatchetDelta ℓ n_red q
    (qF * qP + (if qF = 0 then 0 else qR) ≤ c_map) ∧
    (qF * (xP / 1024) + (if qF = 0 then 0 else xR / 1024) ≤
      64 * c_map + 4 * (qF + 1) * (n_red + 1)) ∧
    ((fsRatchetCCI ℓ Pt rIn hrIn w hw0).tD + (35 * cI + xI) ≤ Δ ∧
     (fsRatchetCCP ℓ Pt w hw0 n_red q).tD + (35 * cP + xP) + 2 ≤ Δ ∧
     (fsRatchetCCC ℓ Pt w hw0).tD + (35 * cC + 0) ≤ Δ ∧
     (fsRatchetCCR ℓ Pt w hw0 q).tD + (35 * cR + xR) ≤ Δ ∧
     (fsRatchetCCO ℓ Pt w hw0 n_red q).tD + (35 * cO + 0) ≤ Δ ∧
     (fsRatchetCCF ℓ Pt w hw0).tD + (35 * cF + 0) ≤ Δ) := by
  intro qF c_map Δ
  obtain ⟨hcI, hcP, hcC, hcR, hcO, hcF⟩ := hc
  have hmfj : maxForwardJumps = 25000 := rfl; have hlog : 1 ≤ Nat.log 2 (qep + 1) + 1 := by omega
  have hx0M : fsOtherXMax ℓ 0 q ≤ fsOtherXMax ℓ n_red q := by dsimp only [fsOtherXMax]; omega
  have hxPM : coinXP_tight ℓ n_red q ≤ fsOtherXMax ℓ n_red q := by
    dsimp only [coinXP_tight, fsOtherXMax, sessQueryMaxPub]; omega
  have hΔ : ∀ {td c x k : ℕ}, td ≤ fsOtherTD ℓ n_red → c ≤ 2 ^ 29 * (qF + 1) →
      x ≤ fsOtherXMax ℓ n_red q → k ≤ 2 → td + (35 * c + x) + k ≤ Δ := fun {td c x k} htd hc hx hk => by
    dsimp only [Δ, fsRatchetDelta]
    have h3 : 35 * c ≤ 35 * (2 ^ 29 * (qF + 1)) := Nat.mul_le_mul_left 35 hc
    generalize fsOtherTD ℓ n_red = td0 at htd ⊢; generalize 35 * c = u at h3 ⊢
    generalize 35 * (2 ^ 29 * (qF + 1)) = v at h3 ⊢
    generalize fsOtherXMax ℓ n_red q = xm at hx ⊢; clear * - htd h3 hx hk; omega
  have h20 : 2 ^ 20 ≤ fsOtherTD ℓ n_red := by dsimp only [fsOtherTD]; omega
  refine ⟨?_, ?_,
    ⟨hΔ h20 (hcI.trans (by omega)) (hxI.trans hx0M) (Nat.zero_le _),
     hΔ le_rfl (hcP.trans (by omega)) (hxP.trans hxPM) le_rfl,
     hΔ h20 (hcC.trans (by omega)) (Nat.zero_le _) (Nat.zero_le _),
     hΔ h20 (hcR.trans (by omega)) (hxR.trans hx0M) (Nat.zero_le _),
     hΔ le_rfl (hcO.trans (by omega)) (Nat.zero_le _) (Nat.zero_le _),
     hΔ h20 (hcF.trans (by omega)) (Nat.zero_le _) (Nat.zero_le _)⟩⟩
  · rcases Nat.eq_zero_or_pos qF with h0 | hPos
    · simp [h0]
    · simp only [Nat.ne_of_gt hPos, ↓reduceIte]; dsimp only [c_map, fsRatchetCostBudgetN, ratchetCostBudgetN, qF] at *
      rw [hmfj]; clear * - hqP hqR hlog hPos; generalize fsQ q = qF0 at *; generalize Nat.log 2 (qep + 1) + 1 = lg at *
      refine le_min ?_ ?_
      · have := Nat.mul_le_mul_left (2 ^ 12 * (qF0 + 1) ^ 2) (by omega : 25001 ≤ 25000 + lg); nlinarith
      · have := Nat.mul_le_mul_left (2 ^ 15 * (qF0 + 1)) (by omega : 25001 ≤ 25000 + lg); nlinarith
  · rcases Nat.eq_zero_or_pos qF with h0 | hPos
    · simp [h0]
    · simp only [Nat.ne_of_gt hPos, ↓reduceIte]
      have hxPd : xP / 1024 ≤ qF * 2 ^ 20 + 2 * n_red + 1350000000 :=
        (Nat.div_le_div_right hxP).trans (by dsimp only [coinXP_tight, sessQueryMaxPub, qF]; omega)
      have hxRd : xR / 1024 ≤ 2 ^ 27 * (qF + 1) + 2100000000 :=
        (Nat.div_le_div_right hxR).trans (by dsimp only [fsOtherXMax, qF]; omega)
      have hmulP := Nat.mul_le_mul_left qF hxPd
      have h64 : 2 ^ 20 * (qF + 1) ^ 2 + 2000000000 * (qF + 1) ≤ 64 * c_map := by
        dsimp only [c_map, fsRatchetCostBudgetN, ratchetCostBudgetN, qF]; rw [hmfj]; clear * - hlog
        generalize fsQ q = qF0; generalize Nat.log 2 (qep + 1) + 1 = lg at hlog ⊢
        have hsq : qF0 + 1 ≤ (qF0 + 1) ^ 2 := by nlinarith
        rcases le_total (2 ^ 12 * (qF0 + 1) ^ 2 * (25000 + lg))
            (2 ^ 14 * (qF0 + 1) ^ 2 + 2 ^ 15 * (qF0 + 1) * (25000 + lg)) with hm | hm
        · rw [min_eq_left hm]; have := Nat.mul_le_mul_left (2 ^ 12 * (qF0 + 1) ^ 2) (by omega : 25001 ≤ 25000 + lg); nlinarith
        · rw [min_eq_right hm]; have := Nat.mul_le_mul_left (2 ^ 15 * (qF0 + 1)) (by omega : 25001 ≤ 25000 + lg); nlinarith
      generalize xP / 1024 = uP at hxPd hmulP ⊢; generalize xR / 1024 = uR at hxRd ⊢
      generalize c_map = cm at h64 ⊢; generalize qF = qF0 at *; clear * - hPos hxPd hxRd hmulP h64; nlinarith

private theorem ts2_fuel_tot_prg2 {tI tP tC tR tO tF cI cP cC cR cO cF xI xP xR : ℕ}
    (ht : tI ≤ 2 ^ 20 + 35 * cI + xI + 2 ^ 16 + 64 ∧
      tP ≤ fsOtherTD ℓ n_red + 35 * cP + xP + fsOtherTS ℓ q + 64 ∧
      tC ≤ 2 ^ 20 + 35 * cC + 0 + 2 ^ 16 + 64 ∧
      tR ≤ 2 ^ 20 + 35 * cR + xR + fsOtherTS ℓ q + 64 ∧
      tO ≤ fsOtherTD ℓ n_red + 35 * cO + 0 + fsOtherTS ℓ q + 64 ∧
      tF ≤ 2 ^ 20 + 35 * cF + 0 + 2 ^ 16 + 64)
    (hc : cI ≤ 5 * (500 + fsQ q) + 50 ∧ cP ≤ 5 * (60000000 + 2000 * fsQ q) + 50 ∧
      cC ≤ 100 ∧ cR ≤ 5 * (20000 + 12000000 * fsQ q) + 50 ∧ cO ≤ 150 ∧ cF ≤ 550)
    (hxI : xI ≤ fsOtherXMax ℓ 0 q) (hxP : xP ≤ coinXP_tight ℓ n_red q) (hxR : xR ≤ fsOtherXMax ℓ 0 q) :
    tI + fsQ q * tP + tR + fsQ q * tO + tC + tF ≤
      sessPhaseTimePrg2 ℓ q (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1)) n_red := by
  obtain ⟨htI, htP, htC, htR, htO, htF⟩ := ht; obtain ⟨hcI, hcP, hcC, hcR, hcO, hcF⟩ := hc
  have hfsQ : fsQ q ≤ q + 2 := Nat.min_le_right _ _
  have hI : tI ≤ 2 ^ 20 + 35 * (5 * (500 + fsQ q) + 50) + fsOtherXMax ℓ 0 q + 2 ^ 16 + 64 := by omega
  have hP : tP ≤ fsOtherTD ℓ n_red + 35 * (5 * (60000000 + 2000 * fsQ q) + 50) + coinXP_tight ℓ n_red q + fsOtherTS ℓ q + 64 := by omega
  have hR : tR ≤ 2 ^ 20 + 35 * (5 * (20000 + 12000000 * fsQ q) + 50) + fsOtherXMax ℓ 0 q + fsOtherTS ℓ q + 64 := by omega
  have hO : tO ≤ fsOtherTD ℓ n_red + 35 * 150 + fsOtherTS ℓ q + 64 := by omega
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add hI (Nat.mul_le_mul_left (fsQ q) hP)) hR)
    (Nat.mul_le_mul_left (fsQ q) hO)) (by omega : tC ≤ 2 ^ 20 + 35 * 100 + 2 ^ 16 + 64))
    (by omega : tF ≤ 2 ^ 20 + 35 * 550 + 2 ^ 16 + 64)).trans ?_
  dsimp only [coinXP_tight, fsOtherTD, fsOtherTS, fsOtherXMax, sessQueryMaxPub, sessPhaseTimePrg2]
  generalize fsRatchetCostBudgetN (fsQ q) (qep + 1) = cm; generalize fsQ q = qF0 at hfsQ ⊢
  have hq2 : qF0 ^ 2 ≤ (q + 3) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hq1 : qF0 + 1 ≤ (q + 3) ^ 2 := by clear * - hfsQ; nlinarith
  have hql : qF0 * ℓ ≤ (q + 2) * ℓ := Nat.mul_le_mul_right ℓ hfsQ
  have h2l : 2 * ℓ ≤ (q + 2) * ℓ := Nat.mul_le_mul_right ℓ (by omega)
  clear * - hfsQ hq2 hq1 hql h2l; nlinarith

private theorem ts2_fuel_tot_multi {tI tP tC tR tO tF cI cP cC cR cO cF : ℕ}
    (ht : tI ≤ 2 ^ 20 + 35 * cI + 2 ^ 20 + 2 ^ 16 + 64 ∧
      tP ≤ fsOtherTD ℓ n_red + 35 * cP + advXP_tight ℓ n_red q + fsOtherTS ℓ q + 64 ∧
      tC ≤ 2 ^ 20 + 35 * cC + 0 + 2 ^ 16 + 64 ∧
      tR ≤ 2 ^ 20 + 35 * cR + advXR_tight q + fsOtherTS ℓ q + 64 ∧
      tO ≤ fsOtherTD ℓ n_red + 35 * cO + 0 + fsOtherTS ℓ q + 64 ∧
      tF ≤ 2 ^ 20 + 35 * cF + 0 + 2 ^ 16 + 64)
    (hc : cI ≤ 5 * (500 + fsQ q) + 50 ∧ cP ≤ 5 * (60000000 + 2000 * fsQ q) + 50 ∧
      cC ≤ 100 ∧ cR ≤ 5 * (20000 + 12000000 * fsQ q) + 50 ∧ cO ≤ 150 ∧ cF ≤ 550) :
    tI + fsQ q * max tP tO + tR + tC + tF ≤
      sessPhaseTimeMulti ℓ q (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1)) n_red := by
  obtain ⟨htI, htP, htC, htR, htO, htF⟩ := ht; obtain ⟨hcI, hcP, hcC, hcR, hcO, hcF⟩ := hc
  have hfsQ : fsQ q ≤ q + 2 := Nat.min_le_right _ _
  have hI : tI ≤ 2 ^ 20 + 35 * (5 * (500 + fsQ q) + 50) + 2 ^ 20 + 2 ^ 16 + 64 := by omega
  have hPO : max tP tO ≤ fsOtherTD ℓ n_red + 35 * (5 * (60000000 + 2000 * fsQ q) + 50) +
      advXP_tight ℓ n_red q + fsOtherTS ℓ q + 64 :=
    max_le (by omega) (by dsimp only [advXP_tight, advCapPair, sessQueryMaxFs]; omega)
  have hR : tR ≤ 2 ^ 20 + 35 * (5 * (20000 + 12000000 * fsQ q) + 50) + advXR_tight q + fsOtherTS ℓ q + 64 := by omega
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hI
    (Nat.mul_le_mul_left (fsQ q) hPO)) hR)
    (by omega : tC ≤ 2 ^ 20 + 35 * 100 + 2 ^ 16 + 64))
    (by omega : tF ≤ 2 ^ 20 + 35 * 550 + 2 ^ 16 + 64)).trans ?_
  dsimp only [advXR_tight, advXP_tight, advCapPair, sessQueryMaxFs, fsOtherTD, fsOtherTS,
    sessPhaseTimeMulti] at hfsQ ⊢
  generalize fsRatchetCostBudgetN (fsQ q) (qep + 1) = cm; clear * - hfsQ
  generalize fsQ q = qF0 at hfsQ ⊢; nlinarith

private theorem ts2_val_rIn
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (rIn0 : Ty (atomicSig ℓ Pt)) [BitCodec rIn0.denote] (hr0 : adm ℓ Pt (dynInTy rIn0) = true)
    (hfc : flatDesConst (dynInTy rIn0) ≤ 1024)
    (idA idB : IdentityKey) (v0 : rIn0.denote) (hv0 : ValFitsW w (aEnc ℓ Pt) rIn0 v0)
    (hLen : (BitCodec.encode ((idA, idB), v0)).length ≤ 4096)
    (hSplit : (BitCodec.encode idA).length + (BitCodec.encode idB).length ≤
      (BitCodec.encode ((idA, idB), v0)).length)
    (hEncEq : BitCodec.encode ((idA, idB), v0) =
      @BitCodec.encode (dynInTy rIn0).denote ((dynInTy rIn0).bitCodec (adm_noTbl _ hr0)) ((idA, idB), v0)) :
    let rIn := dynInTy rIn0
    ValFitsW w (aEnc ℓ Pt) (IdsT ℓ Pt) (idA, idB) ∧
    ValFitsW w (aEnc ℓ Pt) rIn ((idA, idB), v0) ∧
    BitCodec.encode ((idA, idB), v0) = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt rIn (adm_noTbl rIn hr0)) ((idA, idB), v0) ∧
    66 * (BitCodec.encode ((idA, idB), v0)).length + flatDesConst rIn + w + 16 ≤ 2 ^ 20 - 4 ∧
    InOK w (fsHB ℓ n_red) (BitCodec.encode ((idA, idB), v0)) := by
  intro rIn; have hw192 := hWin.2
  have hlay := (sLayPt_layEnc_eq_sLay rIn (adm_noTbl rIn hr0) ((idA, idB), v0)).trans
    (sLay_layEnc rIn (adm_noTbl rIn hr0) ((idA, idB), v0))
  have hin := inOK_fsHB_of_le hWin hℓ hW (hLen.trans (show 4096 ≤ sessQueryMaxPub ℓ n_red by
    dsimp only [sessQueryMaxPub]; omega))
  have hvIds : ValFitsW w (aEnc ℓ Pt) (IdsT ℓ Pt) (idA, idB) :=
    ⟨fits_of_lt_2pow64 hWin (by change (BitCodec.encode idA).length < 2 ^ 64; omega),
     fits_of_lt_2pow64 hWin (by change (BitCodec.encode idB).length < 2 ^ 64; omega)⟩
  exact ⟨hvIds, ⟨hvIds, hv0⟩, hEncEq.trans hlay.symm, by dsimp only [rIn] at *; omega, hin⟩

end Sec1

/-! ## §2. Tight `cap`-Parameterized `hybCompOK` & Unified 6-Arm `handlePre` `exactXSum` -/

private theorem ite_true_left {c : Bool} {P : Prop} (h : c = false → P) :
    (if c = true then True else P) := by cases c <;> [exact h rfl; exact trivial]

private theorem qFree_of_noOpE_pure {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι ι' : Type} {T : OracleSpec.{0, 0} ι} {T' : OracleSpec.{0, 0} ι'}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} (M : PureMacroBundle O₁ O₂ I₁ I₂) (tbl : OpQTbl O₂ T')
    {Γ t} {e : Expr O₁ Γ t} (h : noOpE e = true) : qFree tbl (compilePureExpr M e) = true :=
  qFree_of_noOpE tbl (noOpE_compilePureExpr M h)

private abbrev A2SDecTy {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {ι : Type} {T : OracleSpec.{0, 0} ι} (I₀_hyb : Iface (HSig0 Pt ℓ) T) :=
  Option (∀ {Δ : List (Ty (HSig0 Pt ℓ))},
    Expr (HOps0 C ℓ encT idOf) Δ (.prod (.prod .nat (.base .ad)) (.base .ct)) →
    Comp (HOps0 C ℓ encT idOf) (HybI I₀_hyb) Δ (.opt (.base .msg)))

private abbrev A2SDecOK {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} (idOf : Party → IdentityKey) {hw : 0 < w}
    (K : Fs2LiftKit ℓ Pt C encT w hw n_red) {I₀_hyb : Iface (HSig0 Pt ℓ) K.T}
    (sampL : HybSL (C := C) (encT := encT) K.I₀ I₀_hyb)
    (queryM : HybQM (C := C) (encT := encT) K.I₀ I₀_hyb)
    (cap : ℕ) (sDec : A2SDecTy C encT idOf I₀_hyb) : Prop :=
  ∀ f, sDec = some f → ∀ {Δ}
    (iae : Expr (HOps0 C ℓ encT idOf) Δ (.prod (.prod .nat (.base .ad)) (.base .ct))),
    noOpE iae = true →
    ∀ {P : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ) → Prop},
      (∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
        let eC := compilePureExpr (mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM) iae
        exprFitsW w (aEnc ℓ Pt) eC ρ ∧ (eC.eval ρ).1.1 < 2 ^ 60 ∧
        (BitCodec.encode (fig8PubAdOfV (eC.eval ρ).1.2)).length ≤ cap ∧
        WireSaltCtBound cap (eC.eval ρ).2) →
      hybCompOK idOf K sampL queryM P (f iae) (fun _ _ => True) (200 * cap + 1000 * ℓ + 2 ^ 24)

private def ReceiveInP0 {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (cap maxSkip qR u : ℕ) {Γ : List (Ty (HSig0 Pt ℓ))} :
    Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ))
      (.prod (.prod (.opt (Ty.base FSort.msg))
        (.prod (Ty.base FSort.ad) (.prod .nat (Ty.base FSort.ct)))) stTy :: Γ)) → Prop :=
  fun ρ => (envHd ρ).1.2.2.1 < 2 ^ 60 ∧
    (BitCodec.encode (fig8PubAdOfV (envHd ρ).1.2.1)).length ≤ cap ∧
    WireSaltCtBound cap (envHd ρ).1.2.2.2 ∧
    HybHsOK ℓ maxSkip qR u (envHd ρ).2.1 ∧ HybSlotOK (envHd ρ).2.2

private theorem otSpecialDecC_cap_ok {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] {C : Crypto} {encT : Pt → PublicKey}
    (idOf : Party → IdentityKey) (hw : 0 < w) (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red) (cap : ℕ)
    {Δ : List (Ty (HSig0 Pt ℓ))}
    (iae : Expr (HOps0 C ℓ encT idOf) Δ (.prod (.prod .nat (.base .ad)) (.base .ct)))
    (hno : noOpE iae = true) {P : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ) → Prop}
    (hiae : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let eC := compilePureExpr (mkHybMacroBundle C encT idOf (slotLiftKit ℓ Pt C encT w hw n_red) _
        (slotSampL (Pt := Pt) hw) (slotQueryM (Pt := Pt) hw)) iae
      exprFitsW w (aEnc ℓ Pt) eC ρ ∧ (eC.eval ρ).1.1 < 2 ^ 60 ∧
      (BitCodec.encode (fig8PubAdOfV (eC.eval ρ).1.2)).length ≤ cap ∧
      WireSaltCtBound cap (eC.eval ρ).2) :
    hybCompOK idOf (slotLiftKit ℓ Pt C encT w hw n_red)
      (slotSampL (Pt := Pt) hw) (slotQueryM (Pt := Pt) hw) P
      (otSpecialDecC (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
        (lIdeal C clampedProtoSignalCodec ℓ encT) 1 iae)
      (fun _ _ => True) (200 * cap + 1000 * ℓ + 2 ^ 24) := by
  let K := slotLiftKit ℓ Pt C encT w hw n_red
  let sampL := slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw
  let queryM := slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw
  let MB := mkHybMacroBundle C encT idOf K _ sampL queryM
  dsimp only [otSpecialDecC, hybCompOK, compilePureComp, mkHybMacroBundle, slotQueryM]
  change K.ok P (.bind (K.liftE (compilePureExpr MB iae))
    (K.liftC (compWkTop1 (Comp.query (I := slotOtccaTargetIface ℓ Pt) OTCCATag.dec (.var .zero))))) _ _
  rw [K.liftC_compWkTop1]
  have heArg : K.ok P (K.liftE (compilePureExpr MB iae))
      (fun _ x => x.1.1 < 2 ^ 64 ∧ (BitCodec.encode (fig8PubAdOfV x.1.2)).length ≤ cap ∧
        x.2.1.1.length ≤ cap / 9) 0 :=
    liftE_noOpE_hyb_ok idOf K sampL queryM hno (fun ρ hp hρ => (hiae ρ hp hρ).1) (fun ρ hp hρ => by
      obtain ⟨_, hi0, had, hct0⟩ := hiae ρ hp hρ
      rcases h : (compilePureExpr MB iae).eval ρ with ⟨⟨idx, ad⟩, ct⟩; rw [h] at hi0 had hct0
      have hi : (idx : ℕ) < 2 ^ 60 := hi0; have hct : 9 * ct.1.1.length + 1 ≤ cap := hct0
      dsimp only
      exact ⟨lt_trans hi (by omega : (2 : ℕ) ^ 60 < 2 ^ 64), had,
        (Nat.le_div_iff_mul_le (by omega : 0 < 9)).mpr (by omega)⟩)
  exact (slotLiftKit_queryDec_ok (n := n_red) (Lad := cap) (Lser := cap / 9) hWin hℓ hW C encT hw
    heArg).conseq (fun _ h => h) (fun _ _ _ _ => trivial)
    (by have := Nat.mul_div_le cap 9; generalize cap / 9 = D at this ⊢; omega)

section CapOKShared
variable {ℓ w n_red qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {encT : Pt → PublicKey} (idOf : Party → IdentityKey) {hw : 0 < w}
  (K : Fs2LiftKit ℓ Pt C encT w hw n_red) {I₀_hyb : Iface (HSig0 Pt ℓ) K.T}
  (sampL : HybSL (C := C) (encT := encT) K.I₀ I₀_hyb)
  (queryM : HybQM (C := C) (encT := encT) K.I₀ I₀_hyb)

private theorem decIdxBody_cap_ok
    (hWin : RAMWordWindow w) (hPtF : PtFixed Pt)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (cap : ℕ) (hcap : cap ≤ sessQueryMaxSlot ℓ n_red) (mSlot : ℕ) (hmSlot : mSlot < 2 ^ 60)
    (specialDec : A2SDecTy C encT idOf I₀_hyb)
    (hsDec : A2SDecOK idOf K sampL queryM cap specialDec) {Γ : List (Ty (HSig0 Pt ℓ))} :
    hybCompOK idOf K sampL queryM
      (fun ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ))
          (.prod (.prod (.opt (Ty.base FSort.msg))
            (.prod .nat (.prod (Ty.base FSort.ad) (Ty.base FSort.ct)))) hsTy :: Γ)) =>
        (envHd ρ).1.2.1 < 2 ^ 60 ∧
        (BitCodec.encode (fig8PubAdOfV (envHd ρ).1.2.2.1)).length ≤ cap ∧
        WireSaltCtBound cap (envHd ρ).1.2.2.2)
      (decIdxBody (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
        (I := I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1)))
        (Γ := Γ) mSlot specialDec)
      (fun _ _ => True) (360 * cap + 4000 * ℓ + 2 ^ 28) := by
  have hFit0 : Fits w 0 := fits_of_lt_2pow64 hWin (by decide)
  have hFit1 : Fits w 1 := fits_of_lt_2pow64 hWin (by decide)
  have hFitM : Fits w mSlot := fits_of_lt_2pow64 hWin (by omega)
  have hFitM1 : Fits w (mSlot + 1) := fits_of_lt_2pow64 hWin (by omega)
  let realArm : Comp (HOps0 C ℓ encT idOf)
      (I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1)))
      (.prod (.prod (.opt (Ty.base FSort.msg))
        (.prod .nat (.prod (Ty.base FSort.ad) (Ty.base FSort.ct)))) hsTy :: Γ) (.opt (.base .msg)) :=
    .ret (.caseOpt (.tget (hsKeysT (.snd (.var .zero))) (.sub (.fst (.snd (.fst (.var .zero)))) (.nat 1))) .none
      (.op (O := HOps0 C ℓ encT idOf) (.inr .dec)
        (.pair (.var .zero) (.pair (.pair (.fst (.snd (.fst (.var (.succ .zero)))))
          (.fst (.snd (.snd (.fst (.var (.succ .zero))))))) (.snd (.snd (.snd (.fst (.var (.succ .zero))))))))))
  have hReal : ∀ {P' : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ))
        (.prod (.prod (.opt (Ty.base FSort.msg))
          (.prod .nat (.prod (Ty.base FSort.ad) (Ty.base FSort.ct)))) hsTy :: Γ)) → Prop},
      (∀ ρ, P' ρ → (envHd ρ).1.2.1 < 2 ^ 60 ∧
        (BitCodec.encode (fig8PubAdOfV (envHd ρ).1.2.2.1)).length ≤ cap ∧
        WireSaltCtBound cap (envHd ρ).1.2.2.2) →
      hybCompOK idOf K sampL queryM P' realArm (fun _ _ => True) (350 * cap + 2000 * ℓ + 2 ^ 27) := fun hP' =>
    hybCompOK.weaken_B (liftC_ret_hyb_ok idOf K sampL queryM
      (liftE_caseOpt_hyb_ok idOf K sampL queryM (Pn := fun _ => True) (Ps := fun _ _ => True)
        (by dsimp only [HOps0, Ops.sum, CryptoGames.PRG.Costed.prgOps, CryptoGames.OTCCA.Costed.otccaOps,
              Sum.elim, hsKeysT, compilePureExpr, mkHybMacroBundle, hybOpMacro, qFree, Expr.wkTop1, mapPureVar]
            rw [qFree_renameM]; rfl)
        (liftE_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => ⟨trivial, trivial, hFit1⟩)
          (fun _ _ _ => ⟨fun _ => trivial, fun _ _ => trivial⟩))
        (liftE_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial))
        (liftE_compileOp_ok (Pa := fun x => SlotAdBound cap x.2.1 ∧ WireSaltCtBound cap x.2.2) idOf K sampL queryM
          (.inr .dec) _
          (liftE_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => ⟨trivial, ⟨trivial, trivial⟩, trivial⟩)
            (fun ρ1 hp1 _ => by
              cases ρ1 with | cons _ ρ0 =>
                have hp0 := hP' ρ0 hp1.1; cases ρ0 with | cons x _ =>
                  dsimp only [envHd, compilePureExpr, mkHybMacroBundle, Expr.eval, mapPureVar] at hp0 ⊢
                  simp only [env_get_zero, env_get_succ]; exact ⟨fig8PubAdBound_of_enc_len _ hp0.2.1, hp0.2.2⟩))
          (op_aeadDec_ok idOf K hWin hPtF hℓ hW cap hcap)))) (by omega)
  dsimp only [decIdxBody]
  exact hybCompOK.weaken_B (liftC_caseOpt_hyb_ok idOf K sampL queryM (Pn := fun _ => True) (Ps := fun _ _ => True)
    (liftE_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => trivial) (fun _ _ _ => ⟨fun _ => trivial, fun _ _ => trivial⟩))
    (liftC_ite_hyb_ok idOf K sampL queryM (Pt_t := fun _ => True) (Pt_f := fun _ => True)
      (liftE_noOpE_hyb_ok idOf K sampL queryM rfl
        (fun _ _ _ => ⟨⟨trivial, hFit0⟩, exprFitsW_isCompromisedE_local idOf K sampL queryM trivial trivial⟩)
        (fun _ _ _ => ⟨fun _ => trivial, fun _ => trivial⟩))
      (liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial))
      (match hSpec : specialDec with
       | none => hReal (fun _ h => h.1.1)
       | some sDec => hybCompOK.weaken_B (liftC_ite_hyb_ok idOf K sampL queryM (Pt_t := fun _ => True) (Pt_f := fun _ => True)
           (liftE_noOpE_hyb_ok idOf K sampL queryM rfl
             (fun _ _ _ => ⟨⟨trivial, hFitM, hFit1, hFitM1⟩, exprFitsW_isCompromisedE_local idOf K sampL queryM trivial trivial⟩)
             (fun _ _ _ => ⟨fun _ => trivial, fun _ => trivial⟩))
           (hsDec sDec hSpec _ rfl (fun ρ hp _ => by
             have hp0 := hp.1.1.1; cases ρ with | cons x _ =>
               dsimp only [envHd, compilePureExpr, Expr.eval, mapPureVar, Env.get] at hp0 ⊢
               exact ⟨⟨⟨trivial, trivial⟩, trivial⟩, hp0.1, hp0.2.1, hp0.2.2⟩))
           (hReal (fun _ h => h.1.1.1))) (by omega)))
    (liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial))) (by omega)

section IrredHybCapOK
attribute [local irreducible] hybCompOK

private theorem receiveBody_cap_ok
    (hWin : RAMWordWindow w) (hPtF : PtFixed Pt)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (cap : ℕ) (hcap : cap ≤ sessQueryMaxSlot ℓ n_red)
    (maxSkip qR u jPos mSlot : ℕ) (la : Bool)
    (hSkip : maxSkip ≤ 25000) (hu : u < qR) (hqR : qR < 2 ^ 32)
    (hjPos : jPos < 2 ^ 60) (hmSlot : mSlot < 2 ^ 60)
    (specialDec : A2SDecTy C encT idOf I₀_hyb)
    (hsDec : A2SDecOK idOf K sampL queryM cap specialDec) {Γ : List (Ty (HSig0 Pt ℓ))} :
    hybCompOK idOf K sampL queryM (ReceiveInP0 cap maxSkip qR u (Γ := Γ))
      (receiveBody (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
        (I₀ := I₀_hyb) (Γ := Γ) maxSkip jPos mSlot la specialDec)
      (fun _ _ => True) (360 * cap + 4000 * ℓ + (2 ^ 35 + 2 ^ 28)) := by
  have hFit1 : Fits w 1 := fits_of_lt_2pow64 hWin (by decide)
  have hFitSkip : Fits w maxSkip := fits_of_lt_2pow64 hWin (lt_of_le_of_lt hSkip (by decide))
  have hBu : (maxSkip + 1) * u < 2 ^ 60 := by nlinarith
  have hNu : (maxSkip + 1) * u + (maxSkip + 1) < 2 ^ 60 := by nlinarith
  dsimp only [receiveBody]
  refine hybCompOK.weaken_B
    (liftC_ite_hyb_ok idOf K sampL queryM (Pt_t := fun _ => True) (Pt_f := fun _ => True)
      (liftE_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => ⟨trivial, trivial⟩)
        (fun _ _ _ => ⟨fun _ => trivial, fun _ => trivial⟩))
      (hybCompOK.weaken_B (B := (0 + (360 * cap + 4000 * ℓ + 2 ^ 28)) + (0 + max 0 0))
        (B' := 360 * cap + 4000 * ℓ + 2 ^ 29)
        (liftC_bind_hyb_ok idOf K sampL queryM (Qa := fun _ _ => True)
          (liftC_callC_noOpE_ok idOf K sampL queryM rfl
            (Qa := fun _ (arg : (Option (Plain ℓ) × ℕ × fig8PubAdT.denote × wireSaltCtT.denote) × _) =>
              arg.1.2.1 < 2 ^ 60 ∧ (BitCodec.encode (fig8PubAdOfV arg.1.2.2.1)).length ≤ cap ∧
                WireSaltCtBound cap arg.1.2.2.2)
            (fun ρ hp _ => by
              cases ρ with | cons x _ =>
                dsimp only [ReceiveInP0, envHd] at hp
                exact ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩, trivial⟩, hp.1.1, hp.1.2.1, hp.1.2.2.1⟩)
            ((decIdxBody_cap_ok idOf K sampL queryM hWin hPtF hℓ hW cap hcap mSlot hmSlot specialDec hsDec).conseq
              (fun _ h => h.2) (fun _ _ _ _ => trivial) le_rfl))
          (liftC_caseOpt_hyb_ok idOf K sampL queryM (Pn := fun _ => True) (Ps := fun _ _ => True)
            (liftE_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => trivial)
              (fun _ _ _ => ⟨fun _ => trivial, fun _ _ => trivial⟩))
            (liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial))
            (liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl
              (fun _ _ _ => ⟨⟨trivial, trivial⟩, ⟨⟨⟨trivial, trivial⟩,
                ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩⟩⟩⟩, trivial⟩⟩)
              (fun _ _ _ => trivial))))
        (by omega))
      (liftC_ite_hyb_ok idOf K sampL queryM (Pt_t := fun _ => True) (Pt_f := fun _ => True)
        (liftE_noOpE_hyb_ok idOf K sampL queryM rfl
          (fun ρ hp _ => by
            cases ρ with | cons x _ =>
              dsimp only [ReceiveInP0, envHd] at hp
              have hmul : (maxSkip + 1) * u < 25001 * 2 ^ 32 :=
                Nat.mul_lt_mul_of_le_of_lt (Nat.succ_le_succ hSkip) (lt_trans hu hqR) (by decide)
              have hr1 : x.2.1.1.1.2.2 + 1 < 2 ^ 64 :=
                lt_of_le_of_lt (Nat.add_le_add_right hp.1.2.2.2.1.2.2.1 1)
                  (lt_trans (Nat.add_lt_add_right hmul 1) (by decide : 25001 * 2 ^ 32 + 1 < 2 ^ 64))
              exact ⟨⟨trivial, ⟨trivial, hFit1, fits_of_lt_2pow64 hWin hr1⟩⟩,
                ite_true_left fun _ => ⟨hFitSkip, ⟨⟨trivial, trivial⟩, hFit1⟩⟩⟩)
          (fun _ _ _ => ⟨fun _ => trivial, fun _ => trivial⟩))
        (liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial))
        (liftC_ite_hyb_ok idOf K sampL queryM (Pt_t := fun _ => True) (Pt_f := fun _ => True)
          (liftE_noOpE_hyb_ok idOf K sampL queryM rfl
            (fun _ _ _ => ⟨trivial, ⟨trivial, trivial⟩, exprFitsW_isCompromisedE_local idOf K sampL queryM trivial trivial⟩)
            (fun _ _ _ => ⟨fun _ => trivial, fun _ => trivial⟩))
          (liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial))
          (hybCompOK.weaken_B
            (B := ((maxSkip + 1) * 1300000 + 2 ^ 20) + ((0 + (360 * cap + 4000 * ℓ + 2 ^ 28)) +
              (0 + max 0 ((0 + ((maxSkip + 1) * 512 + 2 ^ 16)) + 0))))
            (B' := 360 * cap + 4000 * ℓ + (2 ^ 35 + 2 ^ 28))
            (liftC_bind_hyb_ok idOf K sampL queryM
              (Qa := fun (ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ))
                  (.prod (.prod (.opt (Ty.base FSort.msg))
                    (.prod (Ty.base FSort.ad) (.prod .nat (Ty.base FSort.ct)))) stTy :: Γ)))
                  (s' : (HybStT ℓ Pt).denote) => s'.1.2.2.2 = (envHd ρ).2.1.2.2.2)
              ((genUpToC_ok idOf K sampL queryM hWin hℓ hW maxSkip jPos hSkip hjPos (N := (maxSkip + 1) * u) hNu
                (.fst (.snd (.snd (.fst .v0)))) rfl (.snd .v0) rfl
                (fun ρ hp _ => by
                  cases ρ with | cons x _ =>
                    dsimp only [ReceiveInP0, envHd] at hp
                    exact ⟨trivial, trivial, hp.1.1.1.2.2.2.1.2.2.2.2.2.2.2.1, hp.1.1.1.2.2.2.2⟩)).conseq
                (fun _ h => h)
                (fun ρ s' _ hs' => by
                  cases ρ with | cons x _ =>
                    dsimp only [envHd, Expr.v0, compilePureExpr, Expr.eval, mapPureVar, Env.get] at hs' ⊢
                    exact hs'.2.2.1)
                (by omega))
              (liftC_bind_hyb_ok idOf K sampL queryM (Qa := fun _ _ => True)
                (liftC_callC_noOpE_ok idOf K sampL queryM rfl
                  (Qa := fun _ (arg : (Option (Plain ℓ) × ℕ × fig8PubAdT.denote × wireSaltCtT.denote) × _) =>
                    arg.1.2.1 < 2 ^ 60 ∧ (BitCodec.encode (fig8PubAdOfV arg.1.2.2.1)).length ≤ cap ∧
                      WireSaltCtBound cap arg.1.2.2.2)
                  (fun ρ1 hp1 _ => by
                    cases ρ1 with | cons s' ρ0 => cases ρ0 with | cons x _ =>
                      simp only [envTl_cons] at hp1; dsimp only [ReceiveInP0, envHd] at hp1
                      exact ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩, trivial⟩,
                        hp1.1.1.1.1.1, hp1.1.1.1.1.2.1, hp1.1.1.1.1.2.2.1⟩)
                  ((decIdxBody_cap_ok idOf K sampL queryM hWin hPtF hℓ hW cap hcap mSlot hmSlot specialDec hsDec).conseq
                    (fun _ h => h.2) (fun _ _ _ _ => trivial) le_rfl))
                (liftC_caseOpt_hyb_ok idOf K sampL queryM (Pn := fun _ => True) (Ps := fun _ _ => True)
                  (liftE_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => trivial)
                    (fun _ _ _ => ⟨fun _ => trivial, fun _ _ => trivial⟩))
                  (liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial))
                  (liftC_bind_hyb_ok idOf K sampL queryM (Qa := fun _ _ => True)
                    (liftC_callC_noOpE_ok idOf K sampL queryM rfl
                      (Qa := fun _ (arg : ℕ × ℕ × (ℕ → Bool)) =>
                        arg.1 ≤ (maxSkip + 1) * u ∧
                          (∀ idx, arg.2.2 idx = true → idx ≤ (maxSkip + 1) * u + (maxSkip + 1)))
                      (fun ρ3 hp3 _ => by
                        cases ρ3 with | cons _ ρ2 => cases ρ2 with | cons _ ρ1 =>
                          cases ρ1 with | cons s' ρ0 => cases ρ0 with | cons x _ =>
                            dsimp only [ReceiveInP0] at hp3; simp only [envHd_cons, envTl_cons] at hp3
                            have hst0 : HybHsOK ℓ maxSkip qR u x.2.1 := hp3.1.1.1.1.1.1.2.2.2.1
                            dsimp only [hsRecvIdx, hsSkipped, Expr.v2, Expr.v3, compilePureExpr,
                              mkHybMacroBundle, Expr.eval, mapPureVar]
                            simp only [env_get_zero, env_get_succ]
                            refine ⟨⟨trivial, ⟨trivial, trivial⟩⟩, hst0.2.2.1, fun idx hidx => ?_⟩
                            rw [hp3.1.1.2] at hidx
                            exact (hst0.2.2.2.2.2.2.2.2 idx hidx).trans (Nat.le_add_right _ _))
                      ((prependNewSkippedBody_ok idOf K sampL queryM hWin maxSkip ((maxSkip + 1) * u) hSkip hBu).conseq
                        (fun _ h => h.2) (fun _ _ _ _ => trivial) (by omega)))
                    (liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl
                      (fun _ _ _ => ⟨⟨trivial, trivial⟩,
                        ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩, trivial⟩⟩)
                      (fun _ _ _ => trivial))))))
            (by omega)))))
    (by
      simp only [Nat.zero_add]
      exact max_le (Nat.add_le_add_left (by decide) _)
        (max_le (Nat.zero_le _) (max_le (Nat.zero_le _) (Nat.add_le_add_left (by decide) _))))

end IrredHybCapOK

private theorem adv2_callRecv_exactXSum_le
    {u v outTy : Ty (HSig0 Pt ℓ)} {Δ : List (Ty (HSig0 Pt ℓ))}
    (argE : Expr (HOps0 C ℓ encT idOf) Δ u)
    (bd : Comp (HOps0 C ℓ encT idOf) (HybI I₀_hyb) (u :: Δ) (.prod (.opt v) stTy))
    (eN : Expr (HOps0 C ℓ encT idOf) (.prod (.opt v) stTy :: Δ) outTy)
    (eS : Expr (HOps0 C ℓ encT idOf) (v :: .prod (.opt v) stTy :: Δ) outTy)
    (hArgNo : noOpE argE = true) (heN : noOpE eN = true)
    (ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ)) {Br Bc : ℕ}
    (hR : exactXSum K.A (T2E ℓ w Pt C encT) K.EC
      (K.liftC (compilePureComp (mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM) bd))
      (.cons ((compilePureExpr (mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM) argE).eval ρ) ρ) ≤ Br)
    (hS : qFree K.tbl (compilePureExpr (mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM) eS) = true ∧
      ∀ res im, exprExtra (T2E ℓ w Pt C encT)
        (compilePureExpr (mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM) eS) (.cons im (.cons res ρ)) ≤ Bc) :
    let MB := mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM
    exactXSum K.A (T2E ℓ w Pt C encT) K.EC
      (K.liftC (compilePureComp MB (.bind (callC argE bd) (.caseOpt (.fst .v0) (.ret eN) (.ret eS))))) ρ ≤ Br + Bc := by
  intro MB; let E := T2E ℓ w Pt C encT; let I_wq := withOpQ K.I₀R K.Emb K.tbl (noStbl K.I₀R)
  have hEx0 : ∀ {Δ' u'} (e : Expr (HOps0 C ℓ encT idOf) Δ' u') (he : noOpE e = true) ρ',
      exprExtra E (compilePureExpr MB e) ρ' = 0 := fun e he ρ' =>
    exprExtra_of_noOpE E ρ' (noOpE_compilePureExpr MB he)
  have hR0 := (exactXSum_inlR_eq I_wq K.Rt K.A _ K.EC _ _).symm.trans_le hR
  refine (exactXSum_inlR_eq I_wq K.Rt K.A _ K.EC _ ρ).trans_le ?_
  dsimp only [callC, compilePureComp, reSampC, liftC, exactXSum]
  rw [liftE_of_qFree _ _ _ _ _ (qFree_of_noOpE_pure MB K.tbl hArgNo)]; dsimp only [exactXSum, wireEval]
  have hgs : gsupp I_wq (fun g x y => K.A (.inl g) x y) (pure ((compilePureExpr MB argE).eval ρ)) =
      {(compilePureExpr MB argE).eval ρ} := by ext z; simp [gsupp, OptionT.run_pure]
  rw [hgs, Set.image_singleton, csSup_singleton, hEx0 argE hArgNo ρ, Nat.zero_add]
  refine Nat.add_le_add hR0 (nat_sSup_le (M := Bc) ?_)
  rintro _ ⟨res, _, rfl⟩; rw [ite_pos_local (qFree_of_noOpE_pure MB K.tbl rfl)]
  dsimp only [exactXSum]; rw [hEx0 _ rfl, Nat.zero_add]
  change (Option.elim res.1 _ _) ≤ Bc; rcases res.1 with _ | im
  · dsimp only [Option.elim]; rw [liftE_of_qFree _ _ _ _ _ (qFree_of_noOpE_pure MB K.tbl heN)]
    exact (hEx0 eN heN (.cons res ρ)).le.trans (Nat.zero_le _)
  · dsimp only [Option.elim]; rw [liftE_of_qFree _ _ _ _ _ hS.1]; exact hS.2 res im

private theorem adv2_caseOpt_qFree_false_le
    {Δ a u} (e : Expr (HOps0 C ℓ encT idOf) Δ (.opt a))
    (cN : Comp (HOps0 C ℓ encT idOf) (HybI I₀_hyb) Δ u)
    (cS : Comp (HOps0 C ℓ encT idOf) (HybI I₀_hyb) (a :: Δ) u)
    (ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ)) {Be Bbr : ℕ}
    (hqf : qFree K.tbl (compilePureExpr (mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM) e) = false)
    (hρ : EnvFitsW w (aEnc ℓ Pt) ρ)
    (hFits : compFitsW w (aEnc ℓ Pt) K.A
      (K.liftE (compilePureExpr (mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM) e)) ρ)
    (hE : exactXSum K.A (T2E ℓ w Pt C encT) K.EC
      (K.liftC (compilePureComp (mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM) (.ret e))) ρ ≤ Be)
    (hN : exactXSum K.A (T2E ℓ w Pt C encT) K.EC
      (K.liftC (compilePureComp (mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM) cN)) ρ ≤ Bbr)
    (hS : ∀ x : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) a).denote,
      ValFitsW w (aEnc ℓ Pt) (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) a) x →
      exactXSum K.A (T2E ℓ w Pt C encT) K.EC
        (K.liftC (compilePureComp (mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM) cS)) (.cons x ρ) ≤ Bbr) :
    let MB := mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM
    exactXSum K.A (T2E ℓ w Pt C encT) K.EC (K.liftC (compilePureComp MB (.caseOpt e cN cS))) ρ ≤ Be + Bbr := by
  intro MB; let E := T2E ℓ w Pt C encT; let I_wq := withOpQ K.I₀R K.Emb K.tbl (noStbl K.I₀R)
  have hE' := (exactXSum_inlR_eq I_wq K.Rt K.A _ K.EC _ ρ).symm.trans_le hE
  have hN' := (exactXSum_inlR_eq I_wq K.Rt K.A _ K.EC _ ρ).symm.trans_le hN
  refine (exactXSum_inlR_eq I_wq K.Rt K.A _ K.EC _ ρ).trans_le ?_
  dsimp only [compilePureComp, reSampC, liftC]; rw [hqf]; simp only [Bool.false_eq_true, ↓reduceIte, exactXSum]
  refine Nat.add_le_add hE' (nat_sSup_le (M := Bbr) ?_)
  rintro _ ⟨ov, hov, rfl⟩; dsimp only [exprExtra]; rw [Nat.zero_add]
  rcases ov with _ | x
  · simp only [Expr.eval, env_get_zero, Option.elim, Comp.wk1]
    exact (exactXSum_renameM_eq (I := I_wq) (fun g x y => K.A (.inl g) x y) _ (unpadEC I_wq K.Rt K.EC)
      (fun ⦃_⦄ v => v.succ) _ (ρ₁ := ρ)
      (ρ₂ := (.cons (none : (Ty.opt (mapTy MB.baseTy a)).denote) ρ : Env (Ty.opt (mapTy MB.baseTy a) :: _)))
      (fun _ _ => rfl)).trans_le hN'
  · simp only [Expr.eval, env_get_zero, Option.elim]
    refine (exactXSum_renameM_eq (I := I_wq) (fun g x y => K.A (.inl g) x y) _ (unpadEC I_wq K.Rt K.EC)
      (liftRen fun ⦃_⦄ v => v.succ) _ (ρ₁ := (.cons x ρ : Env (_ :: _)))
      (ρ₂ := (.cons x (.cons (some x : (Ty.opt (mapTy MB.baseTy a)).denote) ρ) :
        Env (mapTy MB.baseTy a :: Ty.opt (mapTy MB.baseTy a) :: _)))
      (fun _ v => by cases v <;> rfl)).trans_le ?_
    exact (exactXSum_inlR_eq I_wq K.Rt K.A _ K.EC _ (.cons x ρ)).symm.trans_le
      (hS x (compFitsW_val w (aEnc ℓ Pt) K.A (K.liftE (compilePureExpr MB e)) ρ hρ hFits (some x)
        ((gsupp_inlR_eq I_wq K.Rt K.A _ ρ).symm ▸ hov)))

private theorem adv2_ite_qFree_false_le
    {Δ u} (e : Expr (HOps0 C ℓ encT idOf) Δ .bool)
    (cT cF : Comp (HOps0 C ℓ encT idOf) (HybI I₀_hyb) Δ u)
    (ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ)) {Be Bbr : ℕ}
    (hqf : qFree K.tbl (compilePureExpr (mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM) e) = false)
    (hE : exactXSum K.A (T2E ℓ w Pt C encT) K.EC
      (K.liftE (compilePureExpr (mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM) e)) ρ ≤ Be)
    (hT : exactXSum K.A (T2E ℓ w Pt C encT) K.EC
      (K.liftC (compilePureComp (mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM) cT)) ρ ≤ Bbr)
    (hF : exactXSum K.A (T2E ℓ w Pt C encT) K.EC
      (K.liftC (compilePureComp (mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM) cF)) ρ ≤ Bbr) :
    let MB := mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM
    exactXSum K.A (T2E ℓ w Pt C encT) K.EC (K.liftC (compilePureComp MB (.ite e cT cF))) ρ ≤ Be + Bbr := by
  intro MB; let E := T2E ℓ w Pt C encT; let I_wq := withOpQ K.I₀R K.Emb K.tbl (noStbl K.I₀R)
  have hE' := (exactXSum_inlR_eq I_wq K.Rt K.A _ K.EC _ ρ).symm.trans_le hE
  have hT' := (exactXSum_inlR_eq I_wq K.Rt K.A _ K.EC _ ρ).symm.trans_le hT
  have hF' := (exactXSum_inlR_eq I_wq K.Rt K.A _ K.EC _ ρ).symm.trans_le hF
  refine (exactXSum_inlR_eq I_wq K.Rt K.A _ K.EC _ ρ).trans_le ?_
  dsimp only [compilePureComp, reSampC, liftC]; rw [hqf]; simp only [Bool.false_eq_true, ↓reduceIte, exactXSum]
  refine Nat.add_le_add hE' (nat_sSup_le (M := Bbr) ?_)
  rintro _ ⟨bv, _, rfl⟩; dsimp only [exprExtra]; rw [Nat.zero_add]
  cases bv
  · simp only [Expr.eval, env_get_zero, Bool.false_eq_true, ↓reduceIte, Comp.wk1]
    exact (exactXSum_renameM_eq (I := I_wq) (fun g x y => K.A (.inl g) x y) _ (unpadEC I_wq K.Rt K.EC)
      (fun ⦃_⦄ v => v.succ) _ (ρ₁ := ρ) (ρ₂ := (.cons false ρ : Env (Ty.bool :: _))) (fun _ _ => rfl)).trans_le hF'
  · simp only [Expr.eval, env_get_zero, ↓reduceIte, Comp.wk1]
    exact (exactXSum_renameM_eq (I := I_wq) (fun g x y => K.A (.inl g) x y) _ (unpadEC I_wq K.Rt K.EC)
      (fun ⦃_⦄ v => v.succ) _ (ρ₁ := ρ) (ρ₂ := (.cons true ρ : Env (Ty.bool :: _))) (fun _ _ => rfl)).trans_le hT'

private def Adv2QAndX {Ξ u} (e : Expr (HOps0 C ℓ encT idOf) Ξ u) : Prop :=
  let MB := mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM
  qFree K.tbl (compilePureExpr MB e) = true ∧
    ∀ ρ', exprExtra (T2E ℓ w Pt C encT) (compilePureExpr MB e) ρ' ≤ 200 * ℓ + 2 ^ 16

private theorem adv2_qAndX_comb (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red) :
    (∀ {Ξ} (e : Expr (HOps0 C ℓ encT idOf) Ξ (.prod (.base .msg) (.base .msg))), noOpE e = true →
      Adv2QAndX idOf K sampL queryM (eqME (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 e)) ∧
    (∀ {Ξ a b} {x : Expr (HOps0 C ℓ encT idOf) Ξ a} {y : Expr (HOps0 C ℓ encT idOf) Ξ b},
      noOpE y = true → Adv2QAndX idOf K sampL queryM x → Adv2QAndX idOf K sampL queryM (.pair x y)) ∧
    (∀ {Ξ a b} {x : Expr (HOps0 C ℓ encT idOf) Ξ a} {y : Expr (HOps0 C ℓ encT idOf) Ξ b},
      noOpE x = true → Adv2QAndX idOf K sampL queryM y → Adv2QAndX idOf K sampL queryM (.pair x y)) ∧
    (∀ {Ξ a b} {x : Expr (HOps0 C ℓ encT idOf) Ξ a} {y : Expr (HOps0 C ℓ encT idOf) (a :: Ξ) b},
      noOpE y = true → Adv2QAndX idOf K sampL queryM x → Adv2QAndX idOf K sampL queryM (.letE x y)) ∧
    (∀ {Ξ a} {c : Expr (HOps0 C ℓ encT idOf) Ξ .bool} {x y : Expr (HOps0 C ℓ encT idOf) Ξ a},
      noOpE c = true → noOpE x = true → Adv2QAndX idOf K sampL queryM y → Adv2QAndX idOf K sampL queryM (.ite c x y)) ∧
    (∀ {Ξ} {x y : Expr (HOps0 C ℓ encT idOf) Ξ .bool},
      noOpE x = true → Adv2QAndX idOf K sampL queryM y → Adv2QAndX idOf K sampL queryM (.and x y)) := by
  let MB := mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM; let E := T2E ℓ w Pt C encT
  have hEx0 : ∀ {Δ' u'} (e : Expr (HOps0 C ℓ encT idOf) Δ' u'), noOpE e = true →
      ∀ ρ', exprExtra E (compilePureExpr MB e) ρ' = 0 :=
    fun e he ρ' => exprExtra_of_noOpE E ρ' (noOpE_compilePureExpr MB he)
  refine ⟨fun {Ξ} e he => ⟨?_, fun ρ' => ?_⟩,
    fun hy ⟨hq, hx⟩ => ⟨by dsimp only [compilePureExpr, qFree]; rw [hq, qFree_of_noOpE_pure MB K.tbl hy]; rfl,
      fun ρ' => by dsimp only [compilePureExpr, exprExtra]; rw [hEx0 _ hy, Nat.add_zero]; exact hx ρ'⟩,
    fun hx ⟨hq, hy⟩ => ⟨by dsimp only [compilePureExpr, qFree]; rw [qFree_of_noOpE_pure MB K.tbl hx, hq]; rfl,
      fun ρ' => by dsimp only [compilePureExpr, exprExtra]; rw [hEx0 _ hx, Nat.zero_add]; exact hy ρ'⟩,
    fun hy ⟨hq, hx⟩ => ⟨by dsimp only [compilePureExpr, qFree]; rw [hq, qFree_of_noOpE_pure MB K.tbl hy]; rfl,
      fun ρ' => by dsimp only [compilePureExpr, exprExtra]; rw [hEx0 _ hy, Nat.add_zero]; exact hx ρ'⟩,
    fun hc hx ⟨hq, hy⟩ => ⟨by dsimp only [compilePureExpr, qFree]; rw [qFree_of_noOpE_pure MB K.tbl hc, qFree_of_noOpE_pure MB K.tbl hx, hq]; rfl,
      fun ρ' => by dsimp only [compilePureExpr, exprExtra]; rw [hEx0 _ hc, hEx0 _ hx, Nat.zero_add, Nat.max_eq_right (Nat.zero_le _)]; exact hy ρ'⟩,
    fun hx ⟨hq, hy⟩ => ⟨by dsimp only [compilePureExpr, qFree]; rw [qFree_of_noOpE_pure MB K.tbl hx, hq]; rfl,
      fun ρ' => by dsimp only [compilePureExpr, exprExtra]; rw [hEx0 _ hx, Nat.zero_add]; exact hy ρ'⟩⟩
  · dsimp only [eqME, compilePureExpr, qFree, MB, mkHybMacroBundle]
    have h2 : qFree K.tbl (Expr.wkTop1 (Γ := mapPureCtx MB.baseTy Ξ) (hybOpMacro C ℓ encT idOf
        (Sum.inr SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp.eqM))) = true := by
      dsimp only [hybOpMacro, eqPlainExpr, opPure, Expr.wkTop1]; exact (qFree_renameM K.tbl _ _).trans rfl
    exact congrArg₂ (· && ·) (qFree_of_noOpE_pure MB K.tbl he) h2
  · dsimp only [eqME, compilePureExpr, exprExtra]
    have h0 := hEx0 e he ρ'; rcases hzv : (compilePureExpr MB e).eval ρ' with ⟨m1, m2⟩
    have h1 : E.opX (.inl .plainEq) (m1, m2) ≤ fsSiteOpX ℓ Pt C encT w (.inl .plainEq) (m1, m2) := by
      dsimp only [E, T2E]; rw [fsEMF_sigParse_eq_fsEMF0 ℓ Pt C encT w]
      exact fsEMF0_opTableOKSize ℓ Pt C encT w hWin.1 (.inl .plainEq)
        (fsOpB_imp_covers hWin.1 (.inl .plainEq) (show fsPureOpB .plainEq = true from rfl)) _
    have hExEq : exprExtra E (hybOpMacro C ℓ encT idOf
        (Sum.inr SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp.eqM)).wkTop1
        (.cons (m1, m2) ρ') = E.opX (.inl .plainEq) (m1, m2) := by
      dsimp only [hybOpMacro, eqPlainExpr, opPure, Expr.wkTop1, Expr.renameM, exprExtra,
        Expr.eval, Env.get, mapPureVar, hybBaseTy, mapTy, ReductionDsl.PlainT]; simp only [Nat.zero_add]; rfl
    have h2 : exprExtra E (hybOpMacro C ℓ encT idOf
        (Sum.inr SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp.eqM)).wkTop1
        (.cons ((compilePureExpr MB e).eval ρ') ρ') ≤ 200 * ℓ + 2 ^ 16 := by
      rw [hzv]; exact hExEq.le.trans (h1.trans (plainEq_op_ok hWin hℓ hW C encT m1 m2).2)
    exact (Nat.add_le_add h0.le h2).trans (by omega)

end CapOKShared

private theorem pubPairFit_to_advCapPair {ℓ n_red : ℕ} {Pt : Type} [BitCodec Pt]
    {a : CryptoGames.SM.Construction.Header Pt × CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart}
    {c : ℕ × CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32}
    (ha : (BitCodec.encode a).length ≤ sessQueryMaxFs ℓ n_red + 2 ^ 15)
    (hc : (BitCodec.encode c).length ≤ sessQueryMaxFs ℓ n_red) :
    (BitCodec.encode (fig8PubAdOfV (fig8PubAdV (ℓ := ℓ) (Pt := Pt) a))).length ≤ advCapPair ℓ n_red ∧
    WireSaltCtBound (advCapPair ℓ n_red) (lctV (ℓ := ℓ) (Pt := Pt) c).2 := by
  rw [fig8PubAdOfV_fig8PubAdV]
  have hc2 : (BitCodec.encode c.2).length ≤ sessQueryMaxFs ℓ n_red := by
    have : (BitCodec.encode c).length = (BitCodec.encode c.1).length + (BitCodec.encode c.2).length := List.length_append
    omega
  have hlct : (lctV (ℓ := ℓ) (Pt := Pt) c).2 = wireSaltCtV (ℓ := ℓ) (Pt := Pt) c.2 := rfl
  have hlen := encode_wireSaltCtOfV_len (wireSaltCtV (ℓ := ℓ) (Pt := Pt) c.2)
  rw [wireSaltCtOfV_wireSaltCtV] at hlen; refine ⟨ha, ?_⟩; rw [hlct]; dsimp only [WireSaltCtBound, advCapPair]; omega

private theorem adv2_recMatches_qFree {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (hw0 : 0 < w)
    {Ξ : List (Ty (HSig0 Pt ℓ))} :
    let K := slotLiftKit ℓ Pt C encT w hw0 n_red
    let MB := mkHybMacroBundle C encT idOf K _ (slotSampL (n := n_red) hw0) (slotQueryM (n := n_red) hw0)
    qFree K.tbl (compilePureExpr MB (recMatchesE (CK := BitVec 256) (MK := BitVec 256)
      (AD := CryptoGames.SM.Construction.Header Pt × CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart)
      (M := Plain ℓ) (C := CryptoVerification.LibsignalSession.LCt)
      (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 (Γ := Ξ))) = false := by
  have hGen : ∀ (K' : Fs2LiftKit ℓ Pt C encT w hw0 n_red) {I₀_h : Iface (HSig0 Pt ℓ) K'.T} sL qM,
      qFree K'.tbl (compilePureExpr (mkHybMacroBundle C encT idOf K' I₀_h sL qM)
        (recMatchesE (CK := BitVec 256) (MK := BitVec 256)
          (AD := CryptoGames.SM.Construction.Header Pt × CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart)
          (M := Plain ℓ) (C := CryptoVerification.LibsignalSession.LCt)
          (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 (Γ := Ξ))) = false := by
    intro K' _ _ _; dsimp only [recMatchesE, CryptoGames.FSAEAD.Thm5.Costed.eqAdE, CryptoGames.FSAEAD.Thm5.Costed.eqCE,
      HOps0, Ops.sum, CryptoGames.PRG.Costed.prgOps, CryptoGames.OTCCA.Costed.otccaOps, Sum.elim,
      recAd, recCt, Expr.v0, Expr.v1, compilePureExpr, mkHybMacroBundle, hybOpMacro, qFree, Expr.wkTop1, mapPureVar]
    rw [qFree_renameM]; rfl
  exact hGen _ _ _

section Adv2DlIj

variable {ℓ w n_red qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  (hWin : RAMWordWindow w) (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey)

private abbrev adv2SDec (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey) :
    A2SDecTy C encT (idsOf idA idB) (A2IOt0 ℓ Pt C encT) :=
  some (fun {Δ} => otSpecialDecC (Γ := Δ) (lAeadR C clampedProtoSignalCodec ℓ encT (idsOf idA idB))
    (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1)

private abbrev Adv2DlP0 {Γ_dl : List (Ty (HSig0 Pt ℓ))} (q n_red k : ℕ)
    (ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (.prod (HDlQ (ℓ := ℓ) (Pt := Pt)) stTy :: Γ_dl))) : Prop :=
  (envHd ρ).1.2.1 < 2 ^ 60 ∧ (BitCodec.encode (fig8PubAdOfV (envHd ρ).1.1)).length ≤ advCapPair ℓ n_red ∧
  WireSaltCtBound (advCapPair ℓ n_red) (envHd ρ).1.2.2 ∧
  HybHsOK ℓ maxForwardJumps (fsQ q) (fsQ q - (k + 1)) (envHd ρ).2.1 ∧ HybSlotOK (envHd ρ).2.2

local notation "A2K" => slotLiftKit ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red
local notation "A2MB" => mkHybMacroBundle C encT (idsOf idA idB) A2K _
  (slotSampL (n := n_red) (pos_of_ramWordWindow hWin)) (slotQueryM (n := n_red) (pos_of_ramWordWindow hWin))

private theorem adv2_ret_exactXSum_zero {Δ u} (e : Expr (HOps0 C ℓ encT (idsOf idA idB)) Δ u)
    (he : noOpE e = true) (ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ)) :
    exactXSum (A2K).A (T2E ℓ w Pt C encT) (A2K).EC ((A2K).liftC (compilePureComp A2MB (.ret e))) ρ = 0 := by
  let K := A2K; let I_wq := withOpQ K.I₀R K.Emb K.tbl (noStbl K.I₀R)
  refine (exactXSum_inlR_eq I_wq K.Rt K.A _ K.EC _ ρ).trans ?_
  dsimp only [compilePureComp, reSampC, liftC]
  rw [liftE_of_qFree _ _ _ _ _ (qFree_of_noOpE_pure A2MB K.tbl he)]
  exact exprExtra_of_noOpE (T2E ℓ w Pt C encT) ρ (noOpE_compilePureExpr A2MB he)

private theorem adv2_dl_argIn {k : ℕ} {Γ_dl : List (Ty (HSig0 Pt ℓ))} :
    ∀ ρ, Adv2DlP0 (ℓ := ℓ) (Pt := Pt) (Γ_dl := Γ_dl) q n_red k ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) (compilePureExpr A2MB (.fst (.snd (.var .zero)))) ρ ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureExpr A2MB (.fst (.var .zero))) ρ ∧
      (∀ r ∈ ((compilePureExpr A2MB (.fst (.snd (.var .zero)))).eval ρ).2.1.1, HybRecOK ℓ (fsQ q) r) ∧
      Fig8PubAdBound (sessQueryMaxSlot ℓ n_red) ((compilePureExpr A2MB (.fst (.var .zero))).eval ρ).1 ∧
      WireSaltCtBound (sessQueryMaxSlot ℓ n_red) ((compilePureExpr A2MB (.fst (.var .zero))).eval ρ).2.2 := by
  intro ρ hp _
  have hCap : advCapPair ℓ n_red ≤ sessQueryMaxSlot ℓ n_red := by dsimp only [advCapPair, sessQueryMaxFs, sessQueryMaxSlot]; omega
  cases ρ with | cons x _ =>
    dsimp only [Adv2DlP0, envHd] at hp
    exact ⟨trivial, trivial, hp.2.2.2.1.2.2.2.2.1,
      fig8PubAdBound_mono hCap (fig8PubAdBound_of_enc_len _ hp.2.1), wireSaltCtBound_mono hCap hp.2.2.1⟩

private theorem adv2_dl_recv (hPtF : PtFixed Pt) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red) (la : Bool) {k : ℕ} (hk : k < fsQ q)
    {Δ : List (Ty (HSig0 Pt ℓ))} (ρ' : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ))
    (argE : Expr (HOps0 C ℓ encT (idsOf idA idB)) Δ (.prod (.prod (.opt (.base FSort.msg)) HDlQ) stTy))
    (hρ' : EnvFitsW w (aEnc ℓ Pt) ρ') (hfA : exprFitsW w (aEnc ℓ Pt) (compilePureExpr A2MB argE) ρ')
    (hIn : ReceiveInP0 (advCapPair ℓ n_red) maxForwardJumps (fsQ q) (fsQ q - (k + 1))
      (.cons ((compilePureExpr A2MB argE).eval ρ') ρ')) :
    let mSlot := if la then fsQ q + (maxForwardJumps + 1) else fsQ q
    exactXSum (A2K).A (T2E ℓ w Pt C encT) (A2K).EC ((A2K).liftC (compilePureComp A2MB
      (receiveBody (lAeadR C clampedProtoSignalCodec ℓ encT (idsOf idA idB)) (lChainPRG C.F) 1 1
        (I₀ := _) (Γ := Δ) maxForwardJumps mSlot mSlot la (adv2SDec (ℓ := ℓ) C encT idA idB))))
      (.cons ((compilePureExpr A2MB argE).eval ρ') ρ') ≤ 360 * advCapPair ℓ n_red + 4000 * ℓ + (2 ^ 35 + 2 ^ 28) := by
  intro mSlot; let hw0 := pos_of_ramWordWindow hWin
  have hqR32 : fsQ q < 2 ^ 32 := lt_trans (fsQ_lt_pow31 hq32).1 (by decide)
  have hmSlot60 : mSlot < 2 ^ 60 := by have : maxForwardJumps = 25000 := rfl; dsimp only [mSlot]; split_ifs <;> omega
  have hCap : advCapPair ℓ n_red ≤ sessQueryMaxSlot ℓ n_red := by dsimp only [advCapPair, sessQueryMaxFs, sessQueryMaxSlot]; omega
  have hsDecOK : A2SDecOK (idsOf idA idB) A2K (slotSampL hw0) (slotQueryM hw0) (advCapPair ℓ n_red) (adv2SDec C encT idA idB) :=
    fun f hf {Δ'} iae hno _ hiae => by injection hf with hf'; subst hf'; exact otSpecialDecC_cap_ok _ hw0 hWin hℓ hW _ iae hno hiae
  exact fs2Kit_hyb_hOK_le (idsOf idA idB) hWin A2K (slotSampL hw0) (slotQueryM hw0) (slotSampOps hw0) (slotQueryOps hw0) _
    (receiveBody_cap_ok (qep := qep) (q := q) (idsOf idA idB) A2K (slotSampL hw0) (slotQueryM hw0) hWin hPtF hℓ hW
      (advCapPair ℓ n_red) hCap maxForwardJumps (fsQ q) (fsQ q - (k + 1)) mSlot mSlot la le_rfl (by omega) hqR32
      hmSlot60 hmSlot60 (adv2SDec C encT idA idB) hsDecOK (Γ := Δ))
    (.cons ((compilePureExpr A2MB argE).eval ρ') ρ') hIn ⟨exprFitsW_val w (aEnc ℓ Pt) _ ρ' hρ' hfA, hρ'⟩

private theorem adv2_deliver_exactXSum_le (hPtF : PtFixed Pt) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red) (la : Bool) (k : ℕ) (hk : k < fsQ q)
    {Γ_dl : List (Ty (HSig0 Pt ℓ))}
    (ρ0 : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (.prod (HDlQ (ℓ := ℓ) (Pt := Pt)) stTy :: Γ_dl)))
    (hp0 : Adv2DlP0 (ℓ := ℓ) (Pt := Pt) q n_red k ρ0) (hρ0 : EnvFitsW w (aEnc ℓ Pt) ρ0) :
    let mSlot := if la then fsQ q + (maxForwardJumps + 1) else fsQ q
    exactXSum (A2K).A (T2E ℓ w Pt C encT) (A2K).EC ((A2K).liftC (compilePureComp A2MB
      (deliverBody (lAeadR C clampedProtoSignalCodec ℓ encT (idsOf idA idB)) (lChainPRG C.F) 1 1
        (I₀ := _) (Γ := Γ_dl) maxForwardJumps (fsQ q) mSlot mSlot la (adv2SDec (ℓ := ℓ) C encT idA idB)))) ρ0 ≤
      fsQ q * 2 ^ 30 + (360 * advCapPair ℓ n_red + 5000 * ℓ + 2 ^ 36) := by
  intro mSlot; let hw0 := pos_of_ramWordWindow hWin; let idOf := idsOf idA idB; let K := A2K
  let sampL := slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
  let queryM := slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
  let E := T2E ℓ w Pt C encT; let I_wq := withOpQ K.I₀R K.Emb K.tbl (noStbl K.I₀R)
  let inDlTy : Ty (HSig0 Pt ℓ) := .prod HDlQ stTy
  have hqR32 : fsQ q < 2 ^ 32 := lt_trans (fsQ_lt_pow31 hq32).1 (by decide)
  dsimp only [deliverBody]
  have hIte : ∀ {u} (c1 c2 : Comp (HOps0 C ℓ encT idOf) (A2IOt ℓ Pt C encT) (inDlTy :: Γ_dl) u),
      exactXSum K.A E K.EC (K.liftC (compilePureComp A2MB (.ite (hsEnded (.fst (.snd (.var .zero)))) c1 c2))) ρ0 =
        if (compilePureExpr A2MB (hsEnded (.fst (.snd (.var .zero))))).eval ρ0 = true then
          exactXSum K.A E K.EC (K.liftC (compilePureComp A2MB c1)) ρ0
        else exactXSum K.A E K.EC (K.liftC (compilePureComp A2MB c2)) ρ0 := fun c1 c2 => by
    refine (exactXSum_inlR_eq I_wq K.Rt K.A _ K.EC _ ρ0).trans ?_
    dsimp only [compilePureComp, reSampC, liftC]; rw [qFree_of_noOpE_pure A2MB K.tbl rfl]
    simp only [↓reduceIte, exactXSum]; rw [exprExtra_of_noOpE E ρ0 (noOpE_compilePureExpr A2MB rfl), Nat.zero_add]
    split_ifs <;> exact (exactXSum_inlR_eq I_wq K.Rt K.A _ K.EC _ ρ0).symm
  refine (hIte _ _).trans_le ?_; split_ifs
  · rw [adv2_ret_exactXSum_zero hWin C encT idA idB _ rfl ρ0]; exact Nat.zero_le _
  · have hFindOK := findInTransitE_ok (qep := qep) (q := q) (n := n_red) idOf K sampL queryM
      hWin hPtF hℓ hW (fsQ q) (by omega) (Γ := inDlTy :: Γ_dl)
      (.fst (.snd (.var .zero))) (.fst (.var .zero)) rfl rfl (P := Adv2DlP0 q n_red k) (adv2_dl_argIn hWin C encT idA idB)
    let findE : Expr (HOps0 C ℓ encT idOf) (inDlTy :: Γ_dl) _ :=
      findInTransitE (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 (fsQ q)
        (.fst (.snd (.var .zero))) (.fst (.var .zero))
    have hqFind : qFree K.tbl (compilePureExpr A2MB findE) = false := by
      dsimp only [findE, findInTransitE, callE, findInTransitBody, hsInTransit,
        Expr.v0, Expr.v1, compilePureExpr, qFree]
      rw [adv2_recMatches_qFree C encT idOf hw0]; rfl
    refine (adv2_caseOpt_qFree_false_le idOf K sampL queryM (Be := fsQ q * 2 ^ 30)
      (Bbr := 360 * advCapPair ℓ n_red + 5000 * ℓ + 2 ^ 36) findE _ _ ρ0 hqFind hρ0 (hFindOK.fits ρ0 hp0 hρ0)
      (fs2Kit_hyb_hOK_le idOf hWin K sampL queryM (slotSampOps hw0) (slotQueryOps hw0)
        (Comp.ret (I := A2IOt ℓ Pt C encT) findE) hFindOK ρ0 hp0 hρ0) ?_ ?_).trans (by omega)
    · rw [adv2_ret_exactXSum_zero hWin C encT idA idB _ rfl ρ0]; exact Nat.zero_le _
    · intro rRec hoptFit
      let ρ1 : Env (mapPureCtx (S₁ := HSig0 Pt ℓ) (hybBaseTy (Pt := Pt) (ℓ := ℓ))
          (CryptoGames.FSAEAD.Thm5.Costed.recTy :: inDlTy :: Γ_dl)) := .cons rRec ρ0
      have hRecvX := adv2_dl_recv hWin C encT idA idB hPtF hℓ hq32 hW la hk ρ1
        (.pair (.pair (.some (recMsg .v0)) (.fst .v1)) (.snd .v1)) ⟨hoptFit, hρ0⟩ ⟨⟨trivial, trivial⟩, trivial⟩
        (by cases ρ0 with | cons _ _ =>
          dsimp only [ρ1, Adv2DlP0, ReceiveInP0, envHd, compilePureExpr, Expr.eval,
            Expr.v1, mapPureVar, Env.get] at hp0 ⊢
          exact ⟨hp0.1, hp0.2.1, hp0.2.2.1, hp0.2.2.2.1, hp0.2.2.2.2⟩)
      obtain ⟨hEqM, hPl, hPr, hLet, hIteQ, hAnd⟩ := adv2_qAndX_comb idOf K sampL queryM hWin hℓ hW
      refine (adv2_callRecv_exactXSum_le idOf K sampL queryM _ _ _ _ ?_ ?_ ρ1
        (Bc := 200 * ℓ + 2 ^ 16) hRecvX ?_).trans (by clear * - hℓ; omega)
      · rfl
      · rfl
      · suffices hRem : Adv2QAndX idOf K sampL queryM _ from ⟨hRem.1, fun res im => hRem.2 (.cons im (.cons res ρ1))⟩
        dsimp only [removeFromTransitE, callE, mkHS, orE]
        exact hPr rfl (hPl rfl (hLet rfl (hPl rfl (hPl rfl (hPr rfl (hPr rfl (hPl rfl
          (hIteQ rfl rfl (hAnd rfl (hIteQ rfl rfl (hEqM _ rfl)))))))))))

private theorem adv2_inject_exactXSum_le (hPtF : PtFixed Pt) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red) (la : Bool) (k : ℕ) (hk : k < fsQ q)
    {Γ_dl : List (Ty (HSig0 Pt ℓ))}
    (ρ0 : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (.prod (HDlQ (ℓ := ℓ) (Pt := Pt)) stTy :: Γ_dl)))
    (hp0 : Adv2DlP0 (ℓ := ℓ) (Pt := Pt) q n_red k ρ0) (hρ0 : EnvFitsW w (aEnc ℓ Pt) ρ0) :
    let mSlot := if la then fsQ q + (maxForwardJumps + 1) else fsQ q
    exactXSum (A2K).A (T2E ℓ w Pt C encT) (A2K).EC ((A2K).liftC (compilePureComp A2MB
      (injectBody (lAeadR C clampedProtoSignalCodec ℓ encT (idsOf idA idB)) (lChainPRG C.F) 1 1
        (I₀ := _) (Γ := Γ_dl) maxForwardJumps (fsQ q) mSlot mSlot la (adv2SDec (ℓ := ℓ) C encT idA idB)))) ρ0 ≤
      fsQ q * 2 ^ 30 + (360 * advCapPair ℓ n_red + 5000 * ℓ + 2 ^ 36) := by
  intro mSlot; let hw0 := pos_of_ramWordWindow hWin; let idOf := idsOf idA idB; let K := A2K
  let sampL := slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
  let queryM := slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
  let inDlTy : Ty (HSig0 Pt ℓ) := .prod HDlQ stTy
  have hqR32 : fsQ q < 2 ^ 32 := lt_trans (fsQ_lt_pow31 hq32).1 (by decide)
  dsimp only [injectBody]
  have hAnyOK := anyInTransitE_ok (qep := qep) (q := q) (n := n_red) idOf K sampL queryM
    hWin hPtF hℓ hW (fsQ q) (by omega) (Γ := inDlTy :: Γ_dl)
    (.fst (.snd (.var .zero))) (.fst (.var .zero)) rfl rfl (P := Adv2DlP0 q n_red k) (adv2_dl_argIn hWin C encT idA idB)
  let guardE : Expr (HOps0 C ℓ encT idOf) (inDlTy :: Γ_dl) .bool :=
    orE (hsEnded (.fst (.snd (.var .zero))))
      (anyInTransitE (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 (fsQ q)
        (.fst (.snd (.var .zero))) (.fst (.var .zero)))
  have hqGuard : qFree K.tbl (compilePureExpr A2MB guardE) = false := by
    dsimp only [guardE, orE, hsEnded, anyInTransitE, callE, anyInTransitBody, hsInTransit,
      Expr.v0, Expr.v1, compilePureExpr, qFree]
    rw [adv2_recMatches_qFree C encT idOf hw0]; rfl
  have hGuardOK : K.ok (Adv2DlP0 q n_red k) (K.liftE (compilePureExpr A2MB guardE))
      (fun _ _ => True) (0 + (0 + max 0 (fsQ q * 2 ^ 30))) :=
    liftE_ite_hyb_ok idOf K sampL queryM (Pt_t := fun _ => True) (Pt_f := fun _ => True) hqGuard
      (liftE_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => trivial) (fun _ _ _ => ⟨fun _ => trivial, fun _ => trivial⟩))
      (liftE_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial))
      (hAnyOK.conseq (fun _ h => h.1) (fun _ _ _ _ => trivial) le_rfl)
  refine (adv2_ite_qFree_false_le idOf K sampL queryM (Be := fsQ q * 2 ^ 30)
    (Bbr := 360 * advCapPair ℓ n_red + 5000 * ℓ + 2 ^ 36) guardE _ _ ρ0 hqGuard
    ((fs2Kit_hyb_hOK_le idOf hWin K sampL queryM (slotSampOps hw0) (slotQueryOps hw0)
      (Comp.ret (I := A2IOt ℓ Pt C encT) guardE) hGuardOK ρ0 hp0 hρ0).trans (by simp)) ?_ ?_).trans (by omega)
  · rw [adv2_ret_exactXSum_zero hWin C encT idA idB _ rfl ρ0]; exact Nat.zero_le _
  · have hRecvX := adv2_dl_recv hWin C encT idA idB hPtF hℓ hq32 hW la hk ρ0
      (.pair (.pair .none (.fst .v0)) (.snd .v0)) hρ0 ⟨⟨trivial, trivial⟩, trivial⟩
      (by cases ρ0 with | cons _ _ =>
        dsimp only [Adv2DlP0, ReceiveInP0, envHd, compilePureExpr, Expr.eval,
          Expr.v0, mapPureVar, Env.get] at hp0 ⊢
        exact ⟨hp0.1, hp0.2.1, hp0.2.2.1, hp0.2.2.2.1, hp0.2.2.2.2⟩)
    refine (adv2_callRecv_exactXSum_le idOf K sampL queryM _ _ _ _ ?_ ?_ ρ0
      (Br := 360 * advCapPair ℓ n_red + 4000 * ℓ + (2 ^ 35 + 2 ^ 28)) (Bc := 0) hRecvX ?_).trans (by clear * - hℓ; omega)
    · rfl
    · rfl
    · exact ⟨qFree_of_noOpE_pure A2MB K.tbl rfl,
        fun _ _ => (exprExtra_of_noOpE (T2E ℓ w Pt C encT) _ (noOpE_compilePureExpr A2MB rfl)).le⟩

end Adv2DlIj

/-- Unified 6-arm `hybHandlePreC` `exactXSum` bound shared by BOTH Coin (`prgRed*`) and Adv (`multiRed*`). -/
private theorem hyb_static_handlePre_exactXSum_le {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] (hWin : RAMWordWindow w)
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (hPtF : PtFixed Pt)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (K : Fs2LiftKit ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red)
    {I₀_hyb : Iface (HSig0 Pt ℓ) K.T}
    (sampL : HybSL (C := C) (encT := encT) K.I₀ I₀_hyb)
    (queryM : HybQM (C := C) (encT := encT) K.I₀ I₀_hyb)
    (hSampOps : ∀ s, CompOps (fsPreOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) (sampL s))
    (hQueryOps : ∀ g, CompOps (fsPreOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) (queryM g))
    (jPos mSlot : ℕ) (la : Bool) (hjPos : jPos < 2 ^ 60)
    (sampId : ∀ {Δ}, Expr (HOps0 C ℓ encT idOf) Δ (.prod .nat (.base .ad)) →
      Comp (HOps0 C ℓ encT idOf) (HybI I₀_hyb) Δ (.base .ct))
    (sEnc : Option (∀ {Δ}, Expr (HOps0 C ℓ encT idOf) Δ (.prod (.prod .nat (.base .ad)) (.base .msg)) →
      Comp (HOps0 C ℓ encT idOf) (HybI I₀_hyb) Δ (.base .ct)))
    (sDec : A2SDecTy C encT idOf I₀_hyb)
    (hSampSum : ∀ {Δ} (ia : Expr (HOps0 C ℓ encT idOf) Δ (.prod .nat (.base .ad)))
      (_hno : noOpE ia = true)
      (P : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ) → Prop),
      (∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
        exprFitsW w (aEnc ℓ Pt) (compilePureExpr (mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM) ia) ρ ∧
        SlotAdBound (sessSendMaxSlot ℓ)
          ((compilePureExpr (mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM) ia).eval ρ)) →
      ∃ X : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ) → ℕ,
        hybCompXBSum idOf K sampL queryM (sampId ia) X ∧
        ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → X ρ ≤ 1210000 * ℓ + 2 ^ 30)
    (hEncSum : ∀ f, sEnc = some f → ∀ {Δ}
      (iam : Expr (HOps0 C ℓ encT idOf) Δ (.prod (.prod .nat (.base .ad)) (.base .msg)))
      (_hno : noOpE iam = true)
      (P : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ) → Prop),
      (∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
        exprFitsW w (aEnc ℓ Pt) (compilePureExpr (mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM) iam) ρ ∧
        ((compilePureExpr (mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM) iam).eval ρ).1.1 < 2 ^ 60 ∧
        (BitCodec.encode (fig8PubAdOfV ((compilePureExpr (mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM) iam).eval ρ).1.2)).length ≤
          sessSendMaxPub ℓ) →
      ∃ X : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ) → ℕ,
        hybCompXBSum idOf K sampL queryM (f iam) X ∧
        ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → X ρ ≤ 1218000 * ℓ + 2 ^ 32)
    (B_out : ℕ) (hB_tr : fsQ q * 2 ^ 30 + 2 ^ 36 + 1220000 * ℓ ≤ B_out)
    (k : ℕ) (t : (FsPubG Pt ℓ).Domain) (s : (HybStT ℓ Pt).denote)
    (htQ : sessPubQPred ℓ n_red t) (hk : k < fsQ q)
    (hs : HybReach1 ℓ w maxForwardJumps (fsQ q) Pt (k + 1) s)
    (hDl : ∀ a c (_hEq : t = .inl (.inr (a, c))),
      exactXSum K.A (T2E ℓ w Pt C encT) K.EC
        (K.liftC (compilePureComp (mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM)
          (deliverBody (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
            (I₀ := I₀_hyb) (Γ := [HDlQ, HR4, HR3, HR2, HR1, stTy, ratchetQ])
            maxForwardJumps (fsQ q) jPos mSlot la sDec)))
        (.cons ((@fig8PubAdV ℓ Pt a, @lctV ℓ Pt c), s) (dlEnv a c s)) ≤ B_out)
    (hIj : ∀ a c (_hEq : t = .inr (a, c)),
      exactXSum K.A (T2E ℓ w Pt C encT) K.EC
        (K.liftC (compilePureComp (mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM)
          (injectBody (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
            (I₀ := I₀_hyb) (Γ := [HDlQ, HR4, HR3, HR2, HR1, stTy, ratchetQ])
            maxForwardJumps (fsQ q) jPos mSlot la sDec)))
        (.cons ((@fig8PubAdV ℓ Pt a, @lctV ℓ Pt c), s) (ijEnv a c s)) ≤ B_out) :
    let MB := mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM
    exactXSum K.A (T2E ℓ w Pt C encT) K.EC
      (K.liftC (compilePureComp MB (hybHandlePreC (lAeadR C clampedProtoSignalCodec ℓ encT idOf)
        (lChainPRG C.F) 1 1 (I₀ := I₀_hyb) maxForwardJumps (fsQ q) jPos mSlot la sampId sEnc sDec)))
      (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)) ≤ B_out := by
  intro MB; let E := T2E ℓ w Pt C encT
  have ht := sessPubQPred_to_pubQIn hWin htQ
  have hqR32 : fsQ q < 2 ^ 32 := lt_trans (fsQ_lt_pow31 hq32).1 (by decide)
  have hHs1 : HybHsOK ℓ maxForwardJumps (fsQ q) (fsQ q - 1) s.1 := hs.2.1.mono (by omega)
  have hq0 := valFitsW_qenc_of_pubQIn hWin hℓ hW ht
  have hInl := fun {Δ a b u} (v : Var Δ (.sum a b))
      (l : Comp (HOps0 C ℓ encT idOf) (HybI I₀_hyb) (a :: Δ) u)
      (r : Comp (HOps0 C ℓ encT idOf) (HybI I₀_hyb) (b :: Δ) u) ρ {x} (hv : ρ.get (mapPureVar _ v) = Sum.inl x) =>
    (fs2Kit_hyb_caseStep_exactXSum_eq idOf K E sampL queryM v l r ρ).trans ((congrArg (Sum.elim _ _) hv).trans (Sum.elim_inl _ _ x))
  have hInr := fun {Δ a b u} (v : Var Δ (.sum a b))
      (l : Comp (HOps0 C ℓ encT idOf) (HybI I₀_hyb) (a :: Δ) u)
      (r : Comp (HOps0 C ℓ encT idOf) (HybI I₀_hyb) (b :: Δ) u) ρ {y} (hv : ρ.get (mapPureVar _ v) = Sum.inr y) =>
    (fs2Kit_hyb_caseStep_exactXSum_eq idOf K E sampL queryM v l r ρ).trans ((congrArg (Sum.elim _ _) hv).trans (Sum.elim_inr _ _ y))
  have hCP := fun {Δ u v outT} (arg : Expr (HOps0 C ℓ encT idOf) Δ u)
      (body : Comp (HOps0 C ℓ encT idOf) (HybI I₀_hyb) (u :: Δ) v)
      (retE : Expr (HOps0 C ℓ encT idOf) (v :: Δ) outT)
      (hnoA : noOpE arg = true) (hnoR : noOpE retE = true) ρ {B} hB =>
    fs2Kit_hyb_callPair_exactXSum_le idOf K E sampL queryM (Δ := Δ) (u := u) (v := v) (outT := outT) arg body retE
      (qFree_of_noOpE_pure MB K.tbl hnoA) (fun _ => exprExtra_of_noOpE E _ (noOpE_compilePureExpr MB hnoA))
      (qFree_of_noOpE_pure MB K.tbl hnoR) (fun _ => exprExtra_of_noOpE E _ (noOpE_compilePureExpr MB hnoR))
      ρ (B_arm := B) hB
  dsimp only [hybHandlePreC, Expr.v0, Expr.v1]
  rcases t with (((((⟨a, m_pt⟩ | ⟨a, m0, m1⟩) | ⟨⟩) | ⟨⟩) | ⟨a, c⟩) | ⟨a, c⟩)
  · refine (hInl (.succ .zero) _ _ _ rfl).trans_le ?_
    obtain ⟨Xtr, hTrSum, hTrLe⟩ := transmitBody_compXBSum idOf K sampL queryM hWin hPtF hℓ hW
      hSampOps hQueryOps maxForwardJumps (fsQ q) jPos mSlot le_rfl hqR32 hjPos sampId sEnc hSampSum hEncSum
      (Γ := [HTrQ, stTy, ratchetQ])
    let ρ0 : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) [HTrQ, stTy, ratchetQ]) :=
      .cons (fig8PubAdV a, m_pt) (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc (.inl (.inl (.inl (.inl (.inl (a, m_pt))))))) .nil))
    let ρ1 : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) [.prod HTrQ stTy, HTrQ, stTy, ratchetQ]) := .cons ((fig8PubAdV a, m_pt), s) ρ0
    exact (hCP (.pair .v0 .v1) _ _ rfl rfl ρ0 ((exactXSum_le_of_compXBSum hTrSum ρ1).trans
      (hTrLe ρ1 ⟨(pubQIn_transmit ht).1, hHs1, hs.2.2⟩ ⟨⟨hq0, hs.1⟩, hq0, hs.1, hq0, trivial⟩))).trans (by clear * - hB_tr; omega)
  · refine (hInr (.succ .zero) _ _ _ rfl).trans_le ((hInl .zero _ _ _ rfl).trans_le ?_)
    obtain ⟨Xch, hChSum, hChLe⟩ := challengeBody_compXBSum idOf K sampL queryM hWin hPtF hℓ hW
      hSampOps hQueryOps maxForwardJumps (fsQ q) jPos mSlot le_rfl hqR32 hjPos sampId sEnc hSampSum hEncSum
      (Γ := [HChQ, HR1, stTy, ratchetQ])
    let ρ0 : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) [HChQ, HR1, stTy, ratchetQ]) :=
      .cons (fig8PubAdV a, (m0, m1)) (.cons (.inl (fig8PubAdV a, (m0, m1))) (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc (.inl (.inl (.inl (.inl (.inr (a, m0, m1))))))) .nil)))
    let ρ1 : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) [.prod HChQ stTy, HChQ, HR1, stTy, ratchetQ]) := .cons ((fig8PubAdV a, (m0, m1)), s) ρ0
    exact (hCP (.pair .v0 .v2) _ _ rfl rfl ρ0 ((exactXSum_le_of_compXBSum hChSum ρ1).trans
      (hChLe ρ1 ⟨(pubQIn_challenge ht).1, hHs1, hs.2.2⟩ ⟨⟨hq0, hs.1⟩, hq0, hq0, hs.1, hq0, trivial⟩))).trans (by clear * - hB_tr; omega)
  · refine (hInr (.succ .zero) _ _ _ rfl).trans_le ((hInr .zero _ _ _ rfl).trans_le ((hInl .zero _ _ _ rfl).trans_le ?_))
    have hCsOK := corruptSenderBody_ok (qep := qep) (q := q) (n := n_red) idOf K sampL queryM hWin hℓ hW
      maxForwardJumps (fsQ q) (fsQ q - (k + 1)) la (by omega) hqR32 (Γ := [.unit, HR2, HR1, stTy, ratchetQ])
    let ρ0 : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) [.unit, HR2, HR1, stTy, ratchetQ]) :=
      .cons () (.cons (.inl ()) (.cons (.inr (.inl ())) (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc (.inl (.inl (.inl (.inr ()))))) .nil))))
    exact (hCP .v3 _ _ rfl rfl ρ0 (fs2Kit_hyb_hOK_le idOf hWin K sampL queryM hSampOps hQueryOps _ hCsOK (.cons s ρ0)
      ⟨hs.2.1, hs.2.2⟩ ⟨hs.1, trivial, trivial, trivial, hs.1, trivial, trivial⟩)).trans
      ((Nat.add_le_add (Nat.mul_le_mul_left (fsQ q) (by decide : 1300000 ≤ 2 ^ 30))
        (by decide : 2 ^ 20 ≤ 2 ^ 36)).trans (Nat.le_trans (Nat.le_add_right _ (1220000 * ℓ)) hB_tr))
  · refine (hInr (.succ .zero) _ _ _ rfl).trans_le ((hInr .zero _ _ _ rfl).trans_le ((hInr .zero _ _ _ rfl).trans_le ((hInl .zero _ _ _ rfl).trans_le ?_)))
    dsimp only [corruptReceiverDBody, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4]
    let ρ0 : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) [.unit, HR3, HR2, HR1, stTy, ratchetQ]) :=
      .cons () (.cons (.inl ()) (.cons (.inr (.inl ())) (.cons (.inr (.inr (.inl ()))) (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc (.inl (.inl (.inr ())))) .nil)))))
    exact (fs2Kit_hyb_hOK_le idOf hWin K sampL queryM hSampOps hQueryOps _
      (fs2Kit_hyb_cr_hybCompOK idOf hWin K sampL queryM hq32) ρ0 trivial ⟨trivial, trivial, trivial, trivial, hs.1, trivial, trivial⟩).trans (by clear * - hB_tr; omega)
  · refine (hInr (.succ .zero) _ _ _ rfl).trans_le ((hInr .zero _ _ _ rfl).trans_le ((hInr .zero _ _ _ rfl).trans_le
      ((hInr .zero _ _ _ rfl).trans_le ((hInl .zero _ _ _ rfl).trans_le ?_))))
    exact hCP (.pair .v0 .v5) _ _ rfl rfl _ (hDl a c rfl)
  · refine (hInr (.succ .zero) _ _ _ rfl).trans_le ((hInr .zero _ _ _ rfl).trans_le ((hInr .zero _ _ _ rfl).trans_le
      ((hInr .zero _ _ _ rfl).trans_le ((hInr .zero _ _ _ rfl).trans_le ?_))))
    exact hCP (.pair .v0 .v5) _ _ rfl rfl _ (hIj a c rfl)

/-! ## §3. Adv `WireQDom` (`slotQDom2`) Combinators & `handlePre` Query-Domain Proof -/

private theorem queries_wTagGame_liftC_compilePureComp {ℓ w n_red : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] (C : Crypto) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (hw0 : 0 < w)
    {Γ : List (Ty (HSig0 Pt ℓ))} {t : Ty (HSig0 Pt ℓ)}
    (c : Comp (HOps0 C ℓ encT idOf) (A2IOt ℓ Pt C encT) Γ t) :
    let K := slotLiftKit ℓ Pt C encT w hw0 n_red
    let MB := mkHybMacroBundle C encT idOf K _ (slotSampL (n := n_red) hw0) (slotQueryM (n := n_red) hw0)
    (K.liftC (compilePureComp MB c)).queries (wTagGame (hw0 := hw0)) (fun _ => 0) =
      c.queries (fun _ => 1) (fun _ => 0) := by
  intro K MB; dsimp only [Fs2LiftKit.liftC]
  refine (queries_inlR_zero_samp _ K.Rt wTagGame _).trans ?_
  rw [queries_congr_wQ (w₂ := wGameWithOpQ K.I₀R K.Emb K.tbl)
    (by rintro (_ | ⟨_, hs⟩ | _) <;> first | rfl | exact nomatch hs),
    liftC_queries_game_eq K.I₀R K.Emb K.tbl]
  refine (queries_reSampC (f := fsSampFn ℓ Pt w hw0) (fun _ => 1) (fun _ => 0) (compilePureComp MB c)).trans ?_
  induction c with
  | ret _ => rfl
  | sample s _ =>
    dsimp only [compilePureComp, mkHybMacroBundle, Comp.queries, compWkTop1]
    rw [queries_renameM_eq (fun _ => 1) (fun _ => 0)]; rcases s with ⟨⟨⟩⟩ | (_ | _ | (_ | _)) <;> rfl
  | query g₀ _ =>
    dsimp only [compilePureComp, mkHybMacroBundle, Comp.queries, compWkTop1]
    rw [queries_renameM_eq (fun _ => 1) (fun _ => 0)]; cases g₀ <;> rfl
  | bind _ _ ih1 ih2 => exact congrArg₂ (· + ·) ih1 ih2
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 => exact congrArg₂ max ih1 ih2
  | iter n _ _ ih | findM n _ _ ih | anyM n _ _ ih | mapM n _ _ ih
  | consumeFirstM n _ _ _ ih | foldM n _ _ _ ih => exact congrArg (n * ·) ih

private theorem wireQDom_of_wTagGame_zero {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    {Γ t} (cm : Comp (atomicFsOps ℓ Pt C encT) (A2I ℓ Pt C encT w hw0) Γ t) (ρ : Env Γ)
    (hq : cm.queries (wTagGame (hw0 := hw0)) (fun _ => 0) = 0) :
    WireQDom (A2I ℓ Pt C encT w hw0) (fsSlotPadA ℓ Pt C encT w hw0 n_red)
      (slotQDom2 ℓ Pt C encT w hw0 (sessQueryMaxSlot ℓ n_red) (sessSlotQPred ℓ n_red))
      (wireEval cm ρ) := by
  have h0 := hq ▸ wCost_wireEval_queries_tag (fsSlotPadA ℓ Pt C encT w hw0 n_red) (wTagGame (hw0 := hw0)) cm ρ
  generalize wireEval cm ρ = oa at h0 ⊢
  induction oa using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind t mx ih =>
    simp only [WCost, WireQDom, OracleComp.construct_query_bind] at h0 ⊢
    rcases t with u | ⟨g, x⟩
    · exact fun v => ih v (h0 v)
    · rcases g with (_ | ⟨_, hs⟩ | _) | _
      · exact ⟨trivial, fun y hy => ih y (h0.2 y hy)⟩
      · exact nomatch hs
      · exact absurd h0.1 (by dsimp [wTagGame] at h0; omega)
      · exact absurd h0.1 (by dsimp [wTagGame] at h0; omega)

private theorem wireQDom_inlR_iff {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    (I : Iface S T) (Rt : RestQ S T) (A : AnsPred (Iface.addRest I Rt))
    (Q : ∀ g : (Iface.addRest I Rt).Tag, ((Iface.addRest I Rt).dom g).denote → Prop)
    {Γ t} (cm : Comp O I Γ t) (ρ : Env Γ) :
    WireQDom (Iface.addRest I Rt) A Q (wireEval (Comp.inlR I Rt cm) ρ) ↔
      WireQDom I (fun g x y => A (.inl g) x y) (fun g x => Q (.inl g) x) (wireEval cm ρ) := by
  let so : QueryImpl (unifSpec + wireSpec I) (OracleComp (unifSpec + wireSpec (Iface.addRest I Rt)))
    | .inl u => query (spec := unifSpec + wireSpec (Iface.addRest I Rt)) (.inl u)
    | .inr ⟨g, x⟩ => query (spec := unifSpec + wireSpec (Iface.addRest I Rt)) (.inr ⟨.inl g, x⟩)
  have hcoins : ∀ {α : Type} (c : ProbComp α),
      simulateQ so (simulateQ (Computational.Proofs.WordRAM.Compile.Interface.wireCoins I) c) =
        simulateQ (Computational.Proofs.WordRAM.Compile.Interface.wireCoins (Iface.addRest I Rt)) c := by
    intro α c; rw [← QueryImpl.simulateQ_compose]; congr 1
  have hsim : ∀ {Γ' t'} (c : Comp O I Γ' t') (ρ' : Env Γ'), wireEval (Comp.inlR I Rt c) ρ' = simulateQ so (wireEval c ρ') := by
    intro _ _ c; induction c with
    | ret _ => intro _; simp [Comp.inlR, wireEval]
    | sample _ _ => intro _; exact (hcoins _).symm
    | query g e => intro ρ'; simp only [Comp.inlR, wireEval]; exact (simulateQ_HasQuery_query (impl := so) (.inr ⟨g, e.eval ρ'⟩)).symm
    | bind _ _ ih1 ih2 => intro ρ'; simp [Comp.inlR, wireEval, ih1, ih2]
    | ite _ _ _ ih1 ih2 => intro ρ'; dsimp only [Comp.inlR, wireEval]; split_ifs <;> [exact ih1 ρ'; exact ih2 ρ']
    | caseOpt e _ _ ih1 ih2 => intro ρ'; dsimp only [Comp.inlR, wireEval]; cases e.eval ρ' <;> [exact ih1 ρ'; exact ih2 _]
    | caseSum e _ _ ih1 ih2 => intro ρ'; dsimp only [Comp.inlR, wireEval]; cases e.eval ρ' <;> [exact ih1 _; exact ih2 _]
    | iter _ _ _ ih => intro ρ'; simp only [Comp.inlR, wireEval, Computational.Proofs.ReductionDsl.OpQuery.simulateQ_iterM, ih]
    | findM _ _ _ ih => intro ρ'; simp only [Comp.inlR, wireEval, Computational.Proofs.ReductionDsl.OpQuery.simulateQ_findML, ih]
    | anyM _ _ _ ih => intro ρ'; simp only [Comp.inlR, wireEval, Computational.Proofs.ReductionDsl.OpQuery.simulateQ_anyML, ih]
    | mapM _ _ _ ih => intro ρ'; simp only [Comp.inlR, wireEval, Computational.Proofs.ReductionDsl.OpQuery.simulateQ_mapML, ih]
    | consumeFirstM _ _ _ _ ih => intro ρ'; simp only [Comp.inlR, wireEval, Computational.Proofs.ReductionDsl.OpQuery.simulateQ_consumeFirstML, ih]
    | foldM _ _ _ _ ih => intro ρ'; simp only [Comp.inlR, wireEval, Computational.Proofs.ReductionDsl.OpQuery.simulateQ_foldML, ih]
  rw [hsim]; generalize wireEval cm ρ = oa
  induction oa using OracleComp.inductionOn with
  | pure _ => simp [WireQDom]
  | query_bind t mx ih =>
    rcases t with u | ⟨g, x⟩
    · simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, id_eq]
      change WireQDom _ A Q (query (spec := unifSpec + wireSpec (Iface.addRest I Rt)) (Sum.inl u) >>= fun v => simulateQ so (mx v)) ↔ _
      simp only [WireQDom, OracleComp.construct_query_bind] at ih ⊢; exact forall_congr' ih
    · simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, id_eq]
      change WireQDom _ A Q (query (spec := unifSpec + wireSpec (Iface.addRest I Rt)) (Sum.inr ⟨.inl g, x⟩) >>= fun v => simulateQ so (mx v)) ↔ _
      simp only [WireQDom, OracleComp.construct_query_bind] at ih ⊢
      exact and_congr_right' (forall_congr' fun a => imp_congr_right fun _ => ih a)

section Adv2W
variable {ℓ w n_red q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]

private structure Adv2WQC
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (hw0 : 0 < w)
    {Δ u} (c : Comp (HOps0 C ℓ encT idOf) (A2IOt ℓ Pt C encT) Δ u)
    (ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ)) : Prop where
  out :
    let K := slotLiftKit ℓ Pt C encT w hw0 n_red
    let MB := mkHybMacroBundle C encT idOf K _ (slotSampL (n := n_red) hw0) (slotQueryM (n := n_red) hw0)
    WireQDom (A2I ℓ Pt C encT w hw0) K.A
      (slotQDom2 ℓ Pt C encT w hw0 (sessQueryMaxSlot ℓ n_red) (sessSlotQPred ℓ n_red))
      (wireEval (K.liftC (compilePureComp MB c)) ρ)

private theorem adv2_wZero {C : Crypto} {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {hw0 : 0 < w}
    {Δ u} (c : Comp (HOps0 C ℓ encT idOf) (A2IOt ℓ Pt C encT) Δ u)
    (ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ))
    (hq : c.queries (fun _ => 1) (fun _ => 0) = 0) :
    Adv2WQC (n_red := n_red) C encT idOf hw0 c ρ :=
  ⟨wireQDom_of_wTagGame_zero C encT hw0 _ ρ
    ((queries_wTagGame_liftC_compilePureComp (n_red := n_red) C encT idOf hw0 c).trans hq)⟩

omit [DecidableEq Pt] in
private theorem adv2_wLiftE {C : Crypto} {encT : Pt → PublicKey} {hw0 : 0 < w}
    {Δ u} (e : Expr (atomicFsOps ℓ Pt C encT) Δ u) (ρ : Env Δ) :
    let K := slotLiftKit ℓ Pt C encT w hw0 n_red
    WireQDom (A2I ℓ Pt C encT w hw0) K.A
      (slotQDom2 ℓ Pt C encT w hw0 (sessQueryMaxSlot ℓ n_red) (sessSlotQPred ℓ n_red))
      (wireEval (Comp.inlR _ K.Rt (liftE K.I₀R K.Emb K.tbl (noStbl K.I₀R) e)) ρ) := by
  intro K
  exact wireQDom_of_wTagGame_zero C encT hw0 _ ρ ((queries_inlR_zero_samp _ K.Rt wTagGame _).trans (by
    rw [queries_congr_wQ (w₂ := wGameWithOpQ K.I₀R K.Emb K.tbl)
      (by rintro (_ | ⟨_, hs⟩ | _) <;> first | rfl | exact nomatch hs)]
    exact liftE_queries_game_zero K.I₀R K.Emb K.tbl e))

private theorem adv2_wBind {C : Crypto} {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {hw0 : 0 < w}
    {Δ u v} (m : Comp (HOps0 C ℓ encT idOf) (A2IOt ℓ Pt C encT) Δ u)
    (f : Comp (HOps0 C ℓ encT idOf) (A2IOt ℓ Pt C encT) (u :: Δ) v) ρ
    (hm : Adv2WQC (n_red := n_red) C encT idOf hw0 m ρ)
    (hf : ∀ z, Adv2WQC (n_red := n_red) C encT idOf hw0 f (.cons z ρ)) :
    Adv2WQC (n_red := n_red) C encT idOf hw0 (.bind m f) ρ :=
  ⟨(wireQDom_bind_iff _ _ _).mpr ⟨hm.out, fun z _ => (hf z).out⟩⟩

private theorem adv2_wCall {C : Crypto} {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {hw0 : 0 < w}
    {Δ u v} (arg : Expr (HOps0 C ℓ encT idOf) Δ u)
    (body : Comp (HOps0 C ℓ encT idOf) (A2IOt ℓ Pt C encT) (u :: Δ) v) ρ
    (hqf : qFree (slotLiftKit ℓ Pt C encT w hw0 n_red).tbl
      (compilePureExpr (mkHybMacroBundle C encT idOf (slotLiftKit ℓ Pt C encT w hw0 n_red) _
        (slotSampL (n := n_red) hw0) (slotQueryM (n := n_red) hw0)) arg) = true)
    (hb : Adv2WQC (n_red := n_red) C encT idOf hw0 body
      (.cons ((compilePureExpr (mkHybMacroBundle C encT idOf (slotLiftKit ℓ Pt C encT w hw0 n_red) _
        (slotSampL (n := n_red) hw0) (slotQueryM (n := n_red) hw0)) arg).eval ρ) ρ)) :
    Adv2WQC (n_red := n_red) C encT idOf hw0 (callC arg body) ρ := by
  refine ⟨?_⟩; dsimp only [callC, Fs2LiftKit.liftC, compilePureComp, reSampC, liftC]
  rw [liftE_of_qFree _ _ _ _ _ hqf]; simpa [Comp.inlR, wireEval] using hb.out

private theorem adv2_wIte {C : Crypto} {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {hw0 : 0 < w}
    {Δ u} (b : Expr (HOps0 C ℓ encT idOf) Δ .bool)
    (c1 c2 : Comp (HOps0 C ℓ encT idOf) (A2IOt ℓ Pt C encT) Δ u) ρ
    (h1 : Adv2WQC (n_red := n_red) C encT idOf hw0 c1 ρ)
    (h2 : Adv2WQC (n_red := n_red) C encT idOf hw0 c2 ρ) :
    Adv2WQC (n_red := n_red) C encT idOf hw0 (.ite b c1 c2) ρ := by
  refine ⟨?_⟩; dsimp only [Fs2LiftKit.liftC, compilePureComp, reSampC, liftC]
  split_ifs with hqf
  · dsimp only [Comp.inlR, wireEval]; split_ifs <;> [exact h1.out; exact h2.out]
  · dsimp only [Comp.inlR, wireEval]
    refine (wireQDom_bind_iff _ _ _).mpr ⟨adv2_wLiftE (n_red := n_red) (hw0 := hw0) _ ρ, fun bv _ => ?_⟩
    simp only [Expr.eval, env_get_zero]; cases bv <;> (
      simp only [Bool.false_eq_true, ↓reduceIte, Comp.wk1]; rw [inlR_renameM_comm]
      exact (congrArg (WireQDom _ _ _) (wireEval_renameM_eq (fun ⦃_⦄ v => v.succ) _
        (ρ₁ := ρ) (ρ₂ := (.cons _ ρ : Env (Ty.bool :: _))) (fun _ _ => rfl))).mpr (by first | exact h1.out | exact h2.out))

private theorem adv2_wOpt {C : Crypto} {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {hw0 : 0 < w}
    {Δ a u} (e : Expr (HOps0 C ℓ encT idOf) Δ (.opt a))
    (cn : Comp (HOps0 C ℓ encT idOf) (A2IOt ℓ Pt C encT) Δ u)
    (cs : Comp (HOps0 C ℓ encT idOf) (A2IOt ℓ Pt C encT) (a :: Δ) u) ρ
    (hn : Adv2WQC (n_red := n_red) C encT idOf hw0 cn ρ)
    (hsA : ∀ x : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) a).denote,
      Adv2WQC (n_red := n_red) C encT idOf hw0 cs (.cons x ρ)) :
    Adv2WQC (n_red := n_red) C encT idOf hw0 (.caseOpt e cn cs) ρ := by
  refine ⟨?_⟩
  let K := slotLiftKit ℓ Pt C encT w hw0 n_red
  let MB := mkHybMacroBundle C encT idOf K _ (slotSampL (n := n_red) hw0) (slotQueryM (n := n_red) hw0)
  dsimp only [Fs2LiftKit.liftC, compilePureComp, reSampC, liftC]
  split_ifs with hqf
  · dsimp only [Comp.inlR, wireEval]; cases (compilePureExpr MB e).eval ρ <;> [exact hn.out; exact (hsA _).out]
  · dsimp only [Comp.inlR, wireEval]
    refine (wireQDom_bind_iff _ _ _).mpr ⟨adv2_wLiftE (n_red := n_red) (hw0 := hw0) _ ρ, fun ov _ => ?_⟩
    simp only [Expr.eval, env_get_zero]; rcases ov with _ | x
    · dsimp only [Option.elim, Comp.wk1]; rw [inlR_renameM_comm]
      exact (congrArg (WireQDom _ _ _) (wireEval_renameM_eq (fun ⦃_⦄ v => v.succ) _
        (ρ₁ := ρ) (ρ₂ := (.cons (none : (Ty.opt (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) a)).denote) ρ :
          Env (Ty.opt (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) a) :: mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ)))
        (fun _ _ => rfl))).mpr hn.out
    · dsimp only [Option.elim]; rw [inlR_renameM_comm]
      exact (congrArg (WireQDom _ _ _) (wireEval_renameM_eq (liftRen fun ⦃_⦄ v => v.succ) _
        (ρ₁ := (.cons x ρ : Env (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) a :: mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ)))
        (ρ₂ := (.cons x (.cons (some x : (Ty.opt (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) a)).denote) ρ) :
          Env (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) a :: Ty.opt (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) a) ::
            mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ)))
        (fun _ v => by cases v <;> rfl))).mpr (hsA x).out

private theorem adv2_wSum_inl {C : Crypto} {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {hw0 : 0 < w}
    {Δ a b u} (v : Var Δ (.sum a b))
    (l : Comp (HOps0 C ℓ encT idOf) (A2IOt ℓ Pt C encT) (a :: Δ) u)
    (r : Comp (HOps0 C ℓ encT idOf) (A2IOt ℓ Pt C encT) (b :: Δ) u) ρ {x}
    (hv : ρ.get (mapPureVar _ v) = Sum.inl x)
    (hl : Adv2WQC (n_red := n_red) C encT idOf hw0 l (.cons x ρ)) :
    Adv2WQC (n_red := n_red) C encT idOf hw0 (.caseSum (.var v) l r) ρ := by
  refine ⟨?_⟩
  dsimp only [Fs2LiftKit.liftC, compilePureComp, compilePureExpr, reSampC, liftC, qFree]
  simp only [↓reduceIte, Comp.inlR, wireEval, Expr.eval, hv]; exact hl.out

private theorem adv2_wSum_inr {C : Crypto} {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {hw0 : 0 < w}
    {Δ a b u} (v : Var Δ (.sum a b))
    (l : Comp (HOps0 C ℓ encT idOf) (A2IOt ℓ Pt C encT) (a :: Δ) u)
    (r : Comp (HOps0 C ℓ encT idOf) (A2IOt ℓ Pt C encT) (b :: Δ) u) ρ {y}
    (hv : ρ.get (mapPureVar _ v) = Sum.inr y)
    (hr : Adv2WQC (n_red := n_red) C encT idOf hw0 r (.cons y ρ)) :
    Adv2WQC (n_red := n_red) C encT idOf hw0 (.caseSum (.var v) l r) ρ := by
  refine ⟨?_⟩
  dsimp only [Fs2LiftKit.liftC, compilePureComp, compilePureExpr, reSampC, liftC, qFree]
  simp only [↓reduceIte, Comp.inlR, wireEval, Expr.eval, hv]; exact hr.out

private theorem wireEval_inlR_bind_congr {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {R : RestQ S T} {Γ : List (Ty S)} {a b : Ty S} {c₁ c₂ : Comp O I Γ a} (h : c₁ = c₂)
    (k : Comp O I (a :: Γ) b) (ρ : Env Γ) :
    wireEval (Comp.inlR I R (c₁.bind k)) ρ = wireEval (Comp.inlR I R (c₂.bind k)) ρ := by
  rw [h]

omit [DecidableEq Pt] in
private theorem adv2_wQueryTag {C : Crypto} {encT : Pt → PublicKey} {hw0 : 0 < w}
    (g₀ : OTCCATag) (x : ((A2I ℓ Pt C encT w hw0).dom (.inl (.inr (.inr g₀)))).denote)
    (hx : slotQDom2 ℓ Pt C encT w hw0 (sessQueryMaxSlot ℓ n_red) (sessSlotQPred ℓ n_red)
      (.inl (.inr (.inr g₀))) x) :
    let K := slotLiftKit ℓ Pt C encT w hw0 n_red
    WireQDom K.padI K.A (slotQDom2 ℓ Pt C encT w hw0 (sessQueryMaxSlot ℓ n_red) (sessSlotQPred ℓ n_red))
      (query (spec := unifSpec + wireSpec K.padI) (.inr ⟨.inl (.inr (.inr g₀)), x⟩)) := by
  intro K
  have hq : (query (spec := unifSpec + wireSpec K.padI) (.inr ⟨.inl (.inr (.inr g₀)), x⟩) :
      OracleComp (unifSpec + wireSpec K.padI) _) = (liftM ((unifSpec + wireSpec K.padI).query _) >>= pure) := by simp
  rw [hq]; simp only [WireQDom, OracleComp.construct_query_bind]; exact ⟨hx, fun _ _ => trivial⟩

private theorem adv2_wEncIdx {C : Crypto} {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {hw0 : 0 < w}
    (mSlot : ℕ) {Γ'} (idx : ℕ)
    (a : CryptoGames.SM.Construction.Header Pt × CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart)
    (msg : Plain ℓ) (hsV : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) hsTy).denote)
    (ρt : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ'))
    (hidx : idx < 2 ^ 60) (ha60 : a.1.1 < 2 ^ 60)
    (haLen : (BitCodec.encode a).length + 8 * ℓ ≤ sessSendMaxPub ℓ) :
    Adv2WQC (n_red := n_red) C encT idOf hw0
      (encIdxBody (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 (I := A2IOt ℓ Pt C encT) (Γ := Γ') mSlot
        (fun ia => Comp.sample (O := HOps0 C ℓ encT idOf) (I := A2IOt ℓ Pt C encT) (Sum.inl () : Unit ⊕ UniformSamplerTag Bool) ia)
        (some (otSpecialEncC (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1)))
      (.cons ((idx, (fig8PubAdV a, msg)), hsV) ρt) := by
  let K := slotLiftKit ℓ Pt C encT w hw0 n_red
  let MB := mkHybMacroBundle C encT idOf K _ (slotSampL (n := n_red) hw0) (slotQueryM (n := n_red) hw0)
  let Q_dom := slotQDom2 ℓ Pt C encT w hw0 (sessQueryMaxSlot ℓ n_red) (sessSlotQPred ℓ n_red)
  refine adv2_wIte _ _ _ _ (adv2_wZero _ _ rfl) (adv2_wIte _ _ _ _ ?_ (adv2_wZero _ _ rfl))
  have hSend : (BitCodec.encode (.inl ((idx, a), msg) : (SlotG Pt ℓ).Domain)).length ≤ sessSendMaxSlot ℓ := by
    change (false :: ((BitCodec.encode idx ++ BitCodec.encode a) ++ BitCodec.encode msg)).length ≤ _
    rw [List.length_cons, List.length_append, List.length_append, encode_plain_length]
    have := nat_encode_len_le_130 (lt_trans hidx (by decide : 2 ^ 60 < 2 ^ 64))
    dsimp only [sessSendMaxPub, sessSendMaxSlot] at haLen ⊢; omega
  have hSEnc : ∀ {Δ} (iam : Expr (HOps0 C ℓ encT idOf) Δ (.prod (.prod .nat (.base .ad)) (.base .msg)))
      (ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ)),
      qFree K.tbl (compilePureExpr MB iam) = true →
      (compilePureExpr MB iam).eval ρ = ((idx, fig8PubAdV a), msg) →
      Adv2WQC (n_red := n_red) C encT idOf hw0
        (otSpecialEncC (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
          (lIdeal C clampedProtoSignalCodec ℓ encT) 1 iam) ρ := fun {Δ} iam ρ hqf hev => by
    refine ⟨?_⟩
    let cCont : Comp (HOps0 C ℓ encT idOf) (A2IOt ℓ Pt C encT)
        (.opt (.base FSort.ct) :: .prod (.prod .nat (.base FSort.ad)) (.base FSort.msg) :: Δ) (.base FSort.ct) :=
      .caseOpt .v0 (.sample (O := HOps0 C ℓ encT idOf) (I := A2IOt ℓ Pt C encT)
        (Sum.inl () : Unit ⊕ UniformSamplerTag Bool) (.fst .v1)) (.ret .v0)
    have hwe : wireEval (K.liftC (compilePureComp MB (otSpecialEncC (lAeadR C clampedProtoSignalCodec ℓ encT idOf)
          (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1 iam))) ρ =
        (query (spec := unifSpec + wireSpec K.padI) (.inr ⟨.inl (.inr (.inr OTCCATag.enc)), ((idx, fig8PubAdV a), msg)⟩) >>=
          fun oc => wireEval (K.liftC (compilePureComp MB cCont)) (.cons oc (.cons ((idx, fig8PubAdV a), msg) ρ))) := by
      dsimp only [otSpecialEncC, callC, Fs2LiftKit.liftC, compilePureComp, reSampC, liftC]
      refine (wireEval_inlR_bind_congr (liftE_of_qFree K.I₀R K.Emb K.tbl (noStbl K.I₀R) _ hqf) _ ρ).trans ?_
      dsimp only [Comp.inlR, wireEval]; rw [pure_bind, hev]; congr 1
    refine (congrArg (WireQDom K.padI K.A Q_dom) hwe).mpr
      ((wireQDom_bind_iff _ _ _).mpr ⟨adv2_wQueryTag OTCCATag.enc _ ?_, fun oc _ => (adv2_wZero cCont _ rfl).out⟩)
    dsimp only [Q_dom, slotQDom2, slotOtccaWireBij, slotAdOfV]; rw [fig8PubAdOfV_fig8PubAdV]
    exact ⟨⟨hSend, ⟨hidx, ha60⟩, trivial⟩, sessSlotQPred_encode_le ⟨hSend, ⟨hidx, ha60⟩, trivial⟩⟩
  exact hSEnc _ _ rfl rfl

private theorem adv2_wDecIdx {C : Crypto} {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {hw0 : 0 < w}
    (mSlot : ℕ) {Γ''} (om : Option (Plain ℓ))
    (a : CryptoGames.SM.Construction.Header Pt × CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart)
    (c : ℕ × CryptoVerification.LibsignalSession.LCt)
    (hsV : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) hsTy).denote)
    (ρt' : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ''))
    (hc60 : c.1 < 2 ^ 60) (ha60 : a.1.1 < 2 ^ 60)
    (haLen : (BitCodec.encode a).length ≤ sessQueryMaxFs ℓ n_red + 2 ^ 15)
    (hcLen : (BitCodec.encode c).length ≤ sessQueryMaxFs ℓ n_red) :
    Adv2WQC (n_red := n_red) C encT idOf hw0
      (decIdxBody (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 (I := A2IOt ℓ Pt C encT) (Γ := Γ'') mSlot
        (some (otSpecialDecC (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1)))
      (.cons ((om, (c.1, (fig8PubAdV a, (lctV c).2))), hsV) ρt') := by
  let K := slotLiftKit ℓ Pt C encT w hw0 n_red
  let MB := mkHybMacroBundle C encT idOf K _ (slotSampL (n := n_red) hw0) (slotQueryM (n := n_red) hw0)
  let Q_dom := slotQDom2 ℓ Pt C encT w hw0 (sessQueryMaxSlot ℓ n_red) (sessSlotQPred ℓ n_red)
  refine adv2_wOpt _ _ _ _ (adv2_wIte _ _ _ _ (adv2_wZero _ _ rfl) (adv2_wIte _ _ _ _ ?_ (adv2_wZero _ _ rfl)))
    (fun _ => adv2_wZero _ _ rfl)
  have hSDec : ∀ {Δ} (iae : Expr (HOps0 C ℓ encT idOf) Δ (.prod (.prod .nat (.base .ad)) (.base .ct)))
      (ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ)),
      qFree K.tbl (compilePureExpr MB iae) = true →
      (compilePureExpr MB iae).eval ρ = ((c.1, fig8PubAdV a), (lctV c).2) →
      Adv2WQC (n_red := n_red) C encT idOf hw0
        (otSpecialDecC (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
          (lIdeal C clampedProtoSignalCodec ℓ encT) 1 iae) ρ := fun iae ρ hqf hev => by
    refine ⟨?_⟩
    have hwe : wireEval (K.liftC (compilePureComp MB (otSpecialDecC (lAeadR C clampedProtoSignalCodec ℓ encT idOf)
          (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1 iae))) ρ =
        query (spec := unifSpec + wireSpec K.padI) (.inr ⟨.inl (.inr (.inr OTCCATag.dec)), ((c.1, fig8PubAdV a), (lctV c).2)⟩) := by
      dsimp only [otSpecialDecC, callC, Fs2LiftKit.liftC, compilePureComp, reSampC, liftC]
      refine (wireEval_inlR_bind_congr (liftE_of_qFree K.I₀R K.Emb K.tbl (noStbl K.I₀R) _ hqf) _ ρ).trans ?_
      dsimp only [Comp.inlR, wireEval]; rw [pure_bind, hev]; rfl
    refine (congrArg (WireQDom K.padI K.A Q_dom) hwe).mpr (adv2_wQueryTag OTCCATag.dec _ ?_)
    dsimp only [Q_dom, slotQDom2, slotOtccaWireBij, slotAdOfV]
    have hlct : (lctV (ℓ := ℓ) (Pt := Pt) c).2 = wireSaltCtV (ℓ := ℓ) (Pt := Pt) c.2 := rfl
    rw [fig8PubAdOfV_fig8PubAdV, hlct, wireSaltCtOfV_wireSaltCtV]
    have hc1L := nat_encode_len_le_130 (lt_trans hc60 (by decide : 2 ^ 60 < 2 ^ 64))
    have hc2L : (BitCodec.encode c.2).length ≤ sessQueryMaxFs ℓ n_red := by
      have : (BitCodec.encode c).length = (BitCodec.encode c.1).length + (BitCodec.encode c.2).length := List.length_append; omega
    have hPair1 : (BitCodec.encode (c.1, a)).length ≤ sessQueryMaxFs ℓ n_red + 2 ^ 16 := by
      change (BitCodec.encode c.1 ++ BitCodec.encode a).length ≤ _; rw [List.length_append]; omega
    have hSlotL : (BitCodec.encode (.inr ((c.1, a), c.2) : (SlotG Pt ℓ).Domain)).length ≤ sessQueryMaxSlot ℓ n_red := by
      change (true :: (BitCodec.encode (c.1, a) ++ BitCodec.encode c.2)).length ≤ _
      rw [List.length_cons, List.length_append]; dsimp only [sessQueryMaxFs, sessQueryMaxSlot] at hPair1 hc2L ⊢; omega
    exact ⟨⟨hSlotL, ⟨hc60, ha60⟩, hPair1, hc2L⟩, hSlotL⟩
  exact hSDec _ _ rfl rfl

private theorem adv2_wRecv {C : Crypto} {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {hw0 : 0 < w}
    (mSlot : ℕ) (la : Bool) {Γ'} (om : Option (Plain ℓ))
    (a : CryptoGames.SM.Construction.Header Pt × CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart)
    (c : ℕ × CryptoVerification.LibsignalSession.LCt)
    (stV : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) stTy).denote)
    (ρt : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ'))
    (hc60 : c.1 < 2 ^ 60) (ha60 : a.1.1 < 2 ^ 60)
    (haLen : (BitCodec.encode a).length ≤ sessQueryMaxFs ℓ n_red + 2 ^ 15)
    (hcLen : (BitCodec.encode c).length ≤ sessQueryMaxFs ℓ n_red) :
    Adv2WQC (n_red := n_red) C encT idOf hw0
      (receiveBody (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 (I₀ := _) (Γ := Γ')
        maxForwardJumps mSlot mSlot la (some (otSpecialDecC (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1)))
      (.cons ((om, (fig8PubAdV a, (c.1, (lctV c).2))), stV) ρt) :=
  adv2_wIte _ _ _ _
    (adv2_wBind _ _ _ (adv2_wCall _ _ _ rfl (adv2_wDecIdx mSlot om a c stV.1 _ hc60 ha60 haLen hcLen))
      fun _ => adv2_wZero _ _ rfl)
    (adv2_wIte _ _ _ _ (adv2_wZero _ _ rfl)
      (adv2_wIte _ _ _ _ (adv2_wZero _ _ rfl)
        (adv2_wBind _ _ _ (adv2_wZero _ _ rfl) fun s' =>
          adv2_wBind _ _ _ (adv2_wCall _ _ _ rfl (adv2_wDecIdx mSlot om a c s'.1 _ hc60 ha60 haLen hcLen)) fun _ =>
            adv2_wOpt _ _ _ _ (adv2_wZero _ _ rfl) fun _ =>
              adv2_wBind _ _ _ (adv2_wZero _ _ rfl) fun _ => adv2_wZero _ _ rfl)))

private theorem adv2_static_handlePre_wireQDom
    (hWin : RAMWordWindow w) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey) (la : Bool)
    (k : ℕ) (t : (FsPubG Pt ℓ).Domain) (s : (HybStT ℓ Pt).denote)
    (htQ : sessPubQPred ℓ n_red t) (hs : HybReach1 ℓ w maxForwardJumps (fsQ q) Pt (k + 1) s) :
    let hw0 := pos_of_ramWordWindow hWin; let idOf := idsOf idA idB
    let K := slotLiftKit ℓ Pt C encT w hw0 n_red
    let MB := mkHybMacroBundle C encT idOf K _ (slotSampL (n := n_red) hw0) (slotQueryM (n := n_red) hw0)
    let mSlot := if la then fsQ q + (maxForwardJumps + 1) else fsQ q
    let P0 := multiRedProg (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1 (fsQ q) maxForwardJumps mSlot la
    WireQDom (A2I ℓ Pt C encT w hw0) K.A
      (slotQDom2 ℓ Pt C encT w hw0 (sessQueryMaxSlot ℓ n_red) (sessSlotQPred ℓ n_red))
      (wireEval (K.liftC (compilePureComp MB P0.handlePre))
        (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil))) := by
  intro hw0 idOf K MB mSlot P0
  suffices hMain : Adv2WQC (n_red := n_red) C encT idOf hw0 P0.handlePre
      (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)) from hMain.out
  have hqR32 : fsQ q < 2 ^ 32 := lt_trans (fsQ_lt_pow31 hq32).1 (by decide)
  have hls60 : s.1.1.1.1.2 + 1 < 2 ^ 60 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right (hs.2.1.1.trans (Nat.sub_le _ _)) 1)
      (Nat.lt_trans (Nat.add_lt_add_right hqR32 1) (by omega))
  dsimp only [P0, multiRedProg, hybHandlePreC, Expr.v0, Expr.v1]
  rcases t with (((((⟨a, m_pt⟩ | ⟨a, m0, m1⟩) | ⟨⟩) | ⟨⟩) | ⟨a, c⟩) | ⟨a, c⟩)
  · refine adv2_wSum_inl (.succ .zero) _ _ _ rfl (adv2_wBind _ _ _ (adv2_wCall _ _ _ rfl (adv2_wIte _ _ _ _ (adv2_wZero _ _ rfl)
      (adv2_wBind _ _ _ (adv2_wZero _ _ rfl) fun s' =>
        adv2_wBind _ _ _ (adv2_wCall _ _ _ rfl (adv2_wEncIdx mSlot (s.1.1.1.1.2 + 1) a m_pt s'.1 _ hls60 htQ.2.1 ?_))
          fun _ => adv2_wZero _ _ rfl))) fun _ => adv2_wZero _ _ rfl)
    have hfit := htQ.1; change (false :: false :: false :: false :: false :: (BitCodec.encode a ++ BitCodec.encode m_pt)).length ≤ _ at hfit
    simp only [List.length_cons, List.length_append, encode_plain_length] at hfit; omega
  · refine adv2_wSum_inr (.succ .zero) _ _ _ rfl (adv2_wSum_inl .zero _ _ _ rfl
      (adv2_wBind _ _ _ (adv2_wCall _ _ _ rfl (adv2_wIte _ _ _ _ (adv2_wZero _ _ rfl)
        (adv2_wBind _ _ _ (adv2_wZero _ _ rfl) fun s' =>
          adv2_wBind _ _ _ (adv2_wCall _ _ _ rfl (adv2_wEncIdx mSlot (s.1.1.1.1.2 + 1) a (if s.1.1.1.1.1 then m1 else m0) s'.1 _ hls60 htQ.2.1 ?_))
            fun _ => adv2_wZero _ _ rfl))) fun _ => adv2_wZero _ _ rfl))
    have hfit := htQ.1; change (false :: false :: false :: false :: true :: (BitCodec.encode a ++ (BitCodec.encode m0 ++ BitCodec.encode m1))).length ≤ _ at hfit
    simp only [List.length_cons, List.length_append, encode_plain_length] at hfit; omega
  · exact adv2_wSum_inr (.succ .zero) _ _ _ rfl (adv2_wSum_inr .zero _ _ _ rfl (adv2_wSum_inl .zero _ _ _ rfl (adv2_wZero _ _ rfl)))
  · exact adv2_wSum_inr (.succ .zero) _ _ _ rfl (adv2_wSum_inr .zero _ _ _ rfl (adv2_wSum_inr .zero _ _ _ rfl (adv2_wSum_inl .zero _ _ _ rfl (adv2_wZero _ _ rfl))))
  · exact adv2_wSum_inr (.succ .zero) _ _ _ rfl (adv2_wSum_inr .zero _ _ _ rfl (adv2_wSum_inr .zero _ _ _ rfl (adv2_wSum_inr .zero _ _ _ rfl
      (adv2_wSum_inl .zero _ _ _ rfl (adv2_wBind _ _ _ (adv2_wCall _ _ _ rfl (adv2_wIte _ _ _ _ (adv2_wZero _ _ rfl)
        (adv2_wOpt _ _ _ _ (adv2_wZero _ _ rfl) fun rRec =>
          adv2_wBind _ _ _ (adv2_wCall _ _ _ rfl (adv2_wRecv mSlot la (some rRec.2.2.1) a c s _ htQ.2.1.2 htQ.2.1.1 htQ.2.2.1 htQ.2.2.2))
            fun _ => adv2_wZero _ _ rfl))) fun _ => adv2_wZero _ _ rfl)))))
  · exact adv2_wSum_inr (.succ .zero) _ _ _ rfl (adv2_wSum_inr .zero _ _ _ rfl (adv2_wSum_inr .zero _ _ _ rfl (adv2_wSum_inr .zero _ _ _ rfl
      (adv2_wSum_inr .zero _ _ _ rfl (adv2_wBind _ _ _ (adv2_wCall _ _ _ rfl (adv2_wIte _ _ _ _ (adv2_wZero _ _ rfl)
        (adv2_wBind _ _ _ (adv2_wCall _ _ _ rfl (adv2_wRecv mSlot la none a c s _ htQ.2.1.2 htQ.2.1.1 htQ.2.2.1 htQ.2.2.2))
          fun _ => adv2_wZero _ _ rfl))) fun _ => adv2_wZero _ _ rfl)))))

end Adv2W


/-! ## §4. Unified 6-Phase Execution Engine, Core Bridge, & Exported Closers -/

section Sec4

local instance {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {C : Crypto} {encT : Pt → PublicKey} {hw0 : 0 < w} :
    BitCodec (Σ g : (fsCoinPadIfaceR ℓ Pt C encT w hw0).Tag,
      ((fsCoinPadIfaceR ℓ Pt C encT w hw0).dom g).denote) :=
  coinDomCodecR ℓ Pt C encT w hw0

local instance {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {C : Crypto} {encT : Pt → PublicKey} {hw0 : 0 < w} :
    BitCodec (Σ q' : (Σ g : (fsCoinPadIfaceR ℓ Pt C encT w hw0).Tag,
        ((fsCoinPadIfaceR ℓ Pt C encT w hw0).dom g).denote),
      (wireSpec (fsCoinPadIfaceR ℓ Pt C encT w hw0)).Range q') :=
  coinPairCodecR ℓ Pt C encT w hw0

local instance {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] {C : Crypto} {encT : Pt → PublicKey} {hw0 : 0 < w} :
    BitCodec (Σ g : (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)).Tag,
      ((fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)).dom g).denote) :=
  padDomCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) (slotOtccaWireSurjR ℓ Pt w hw0)

local instance {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] {C : Crypto} {encT : Pt → PublicKey} {hw0 : 0 < w} :
    BitCodec (Σ q' : (Σ g : (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)).Tag,
        ((fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)).dom g).denote),
      (wireSpec (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0))).Range q') :=
  padPairCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) (slotOtccaWireSurjR ℓ Pt w hw0)

variable {ℓ w n_red qep q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]

private structure Ts2Params (ℓ w n_red qep q : ℕ) (Pt : Type) [BitCodec Pt] : Prop where
  win : RAMWordWindow w
  law : LawfulBitCodec Pt
  ptF : PtFixed Pt
  hℓ : ℓ < 10 ^ 6
  hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red

private structure Ts2Lifted {C : Crypto} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I_ext : Iface (atomicSig ℓ Pt) T)
    (rIn0 σ₀ : Ty (atomicSig ℓ Pt)) where
  rI : Comp (atomicFsOps ℓ Pt C encT) I_ext [dynInTy rIn0] (.prod .unit (.prod σ₀ (IdsT ℓ Pt)))
  rP : Comp (atomicFsOps ℓ Pt C encT) I_ext [.prod σ₀ (IdsT ℓ Pt), (fsaeadRatchetCodec ℓ Pt).Q]
    (.sum (.prod (fsaeadRatchetCodec ℓ Pt).R (.prod σ₀ (IdsT ℓ Pt)))
      (.prod .unit (.prod .unit (.prod σ₀ (IdsT ℓ Pt)))))
  rC : Comp (atomicFsOps ℓ Pt C encT) I_ext [.prod σ₀ (IdsT ℓ Pt), .bool] .unit
  rR : Comp (atomicFsOps ℓ Pt C encT) I_ext [.prod σ₀ (IdsT ℓ Pt), .unit, .unit]
    (.prod (fsaeadRatchetCodec ℓ Pt).R (.prod σ₀ (IdsT ℓ Pt)))
  rO : Comp (atomicFsOps ℓ Pt C encT) I_ext [.prod σ₀ (IdsT ℓ Pt), (fsaeadRatchetCodec ℓ Pt).Q]
    (.prod (fsaeadRatchetCodec ℓ Pt).R (.prod σ₀ (IdsT ℓ Pt)))
  rF : Comp (atomicFsOps ℓ Pt C encT) I_ext [.prod σ₀ (IdsT ℓ Pt), .bool, .unit] .bool

private abbrev Ts2Lifted.toRed {C : Crypto} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I_ext : Iface (atomicSig ℓ Pt) T}
    {rIn0 σ₀ : Ty (atomicSig ℓ Pt)} (L : Ts2Lifted (C := C) (encT := encT) I_ext rIn0 σ₀) :
    TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I_ext (FsPubG Pt ℓ)
      (fsaeadRatchetCodec ℓ Pt) (dynInTy rIn0) .unit .bool .unit .unit .bool :=
  { σ := .prod σ₀ (IdsT ℓ Pt), π := .unit, init := L.rI, handlePre := L.rP,
    chDone := L.rC, resume := L.rR, handlePost := L.rO, finish := L.rF }

private abbrev MkQB1 {C : Crypto} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I_ext : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I_ext.Tag, (I_ext.dom g).denote)]
    [BitCodec (Σ q' : (Σ g : I_ext.Tag, (I_ext.dom g).denote), (wireSpec I_ext).Range q')]
    (A : AnsPred I_ext) (E : ExtCode (atomicFsOps ℓ Pt C encT))
    (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) I_ext) {Γ t}
    (cm : Comp (atomicFsOps ℓ Pt C encT) I_ext Γ t) (xB : ℕ)
    (QB : RAMProgram numRegs → ℕ → RAMSnapshot numRegs → List Bool → Prop) : Prop :=
  ∀ {β} (p : RAMProgram numRegs) (fuel : ℕ) (snap : RAMSnapshot numRegs) (bs : List Bool)
    (ρ : Env Γ) (mO : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop),
    exactXSum A E EC cm ρ ≤ xB → PhaseOKG w RAMMacros.none (aEnc ℓ Pt) A p fuel snap bs cm ρ mO Rel →
    QB p fuel snap bs

private abbrev Ts2PhaseOK {ιE : Type} (W_ext : OracleSpec ιE)
    [BitCodec W_ext.Domain] [BitCodec (Σ q' : W_ext.Domain, W_ext.Range q')]
    (bAns : W_ext.Domain → ℕ) (qBufOK : ℕ → List Bool → Prop)
    (p : RAMProgram numRegs) (t qT : ℕ) (Post : List Bool → RAMSnapshot numRegs → Prop)
    (snap : RAMSnapshot numRegs) (bs : List Bool)
    (QB : RAMProgram numRegs → ℕ → RAMSnapshot numRegs → List Bool → Prop) : Prop :=
  RAMPhaseHaltsStepAt W_ext w p t qT (bankSz w) bAns (fun s => ∀ a ∈ s, a < bankSz w) Post snap bs ∧
  RAMPhaseCanonQueriesWhere W_ext w qBufOK p t bAns snap bs ∧ QB p t snap bs

private abbrev Ts2Exec6Prop
    {ιE : Type} (W_ext : OracleSpec ιE)
    [BitCodec W_ext.Domain] [BitCodec (Σ q' : W_ext.Domain, W_ext.Range q')]
    (bAns : W_ext.Domain → ℕ) (qBufOK : ℕ → List Bool → Prop)
    (rIn0 : Ty (atomicSig ℓ Pt)) [BitCodec rIn0.denote]
    (qTI qTP qTR qTO qTC qTF : ℕ)
    (pI pP pC pR pO pF : RAMProgram numRegs) (tI tP tC tR tO tF : ℕ)
    (QBI QBP QBR QBO QBC QBF : RAMProgram numRegs → ℕ → RAMSnapshot numRegs → List Bool → Prop) : Prop :=
  ∃ (InvPre InvPost : (IdentityKey × IdentityKey) × rIn0.denote → ℕ → RAMSnapshot numRegs → Prop)
    (InvFin : (IdentityKey × IdentityKey) × rIn0.denote → RAMSnapshot numRegs → Prop),
    ∀ (x : (IdentityKey × IdentityKey) × rIn0.denote), (BitCodec.encode x).length ≤ 4096 →
      Ts2PhaseOK (w := w) W_ext bAns qBufOK pI tI qTI (fun _ snap₀ => InvPre x (fsQ q) snap₀)
        (RAMSnapshot.empty numRegs) (BitCodec.encode x) QBI ∧
      (∀ fuel₁' snap, InvPre x (fuel₁' + 1) snap →
        ∀ gq : (FsPubG Pt ℓ).Domain, sessPubQPred ℓ n_red gq → (BitCodec.encode gq).length ≤ sessQueryMaxPub ℓ n_red →
          Ts2PhaseOK (w := w) W_ext bAns qBufOK pP tP qTP
            (TwoStagePrePost (FsPubG Pt ℓ) (sessPubAnsCap ℓ q) gq (InvPre x fuel₁') fun snap' =>
              Ts2PhaseOK (w := w) W_ext bAns qBufOK pR tR qTR
                (fun respBits snap₁ => GameAnsOK (FsPubG Pt ℓ) (sessPubAnsCap ℓ q) gq respBits (InvPost x (fsQ q) snap₁))
                snap' [] QBR) snap (BitCodec.encode gq) QBP) ∧
      (∀ fuel₂' snap, InvPost x (fuel₂' + 1) snap →
        ∀ gq : (FsPubG Pt ℓ).Domain, sessPubQPred ℓ n_red gq → (BitCodec.encode gq).length ≤ sessQueryMaxPub ℓ n_red →
          Ts2PhaseOK (w := w) W_ext bAns qBufOK pO tO qTO
            (fun outBits snap' => GameAnsOK (FsPubG Pt ℓ) (sessPubAnsCap ℓ q) gq outBits (InvPost x fuel₂' snap'))
            snap (BitCodec.encode gq) QBO) ∧
      (∀ fuel₁ snap, InvPre x fuel₁ snap → ∀ b : Bool,
        Ts2PhaseOK (w := w) W_ext bAns qBufOK pC tC qTC (fun _ snap' => InvFin x snap') snap [b] QBC) ∧
      (∀ fuel₂ snap, InvPost x fuel₂ snap → InvFin x snap) ∧
      (∀ snap, InvFin x snap → ∀ b : Bool,
        Ts2PhaseOK (w := w) W_ext bAns qBufOK pF tF qTF (fun _ _ => True) snap [b] QBF)

private def Ts2Step6Prop {C : Crypto} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I_ext : Iface (atomicSig ℓ Pt) T)
    (A : AnsPred I_ext) (Q_dom : ∀ g : I_ext.Tag, (I_ext.dom g).denote → Prop)
    (E : ExtCode (atomicFsOps ℓ Pt C encT)) (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) I_ext)
    {rIn0 σ₀ : Ty (atomicSig ℓ Pt)} (L : Ts2Lifted (C := C) (encT := encT) I_ext rIn0 σ₀)
    (xI_t xP_t xR_t : ℕ)
    (R1 R2 : (IdentityKey × IdentityKey) × rIn0.denote → ℕ → σ₀.denote → Prop)
    (RP : (IdentityKey × IdentityKey) × rIn0.denote → (FsPubG Pt ℓ).Domain → Unit → σ₀.denote → Prop)
    (RF : (IdentityKey × IdentityKey) × rIn0.denote → σ₀.denote → Prop)
    (idA idB : IdentityKey) (v0 : rIn0.denote) : Prop :=
  let x : (IdentityKey × IdentityKey) × rIn0.denote := ((idA, idB), v0)
  (compFitsW w (aEnc ℓ Pt) A L.rI (.cons x .nil) ∧ exactXSum A E EC L.rI (.cons x .nil) ≤ xI_t ∧
   WireQDom I_ext A Q_dom (wireEval L.rI (.cons x .nil)) ∧
   ∀ z ∈ gsupp I_ext A (wireEval L.rI (.cons x .nil)), ∃ s', z.2 = (s', (idA, idB)) ∧ R1 x (fsQ q) s') ∧
  (∀ fuel₁' s gq, fuel₁' < fsQ q → R1 x (fuel₁' + 1) s → sessPubQPred ℓ n_red gq →
    let ρP := Env.cons (s, (idA, idB)) (.cons ((fsaeadRatchetCodec ℓ Pt).qenc gq) .nil)
    compFitsW w (aEnc ℓ Pt) A L.rP ρP ∧ exactXSum A E EC L.rP ρP ≤ xP_t ∧
    WireQDom I_ext A Q_dom (wireEval L.rP ρP) ∧
    (∀ r sd', .inl (r, sd') ∈ gsupp I_ext A (wireEval L.rP ρP) →
      RatchetTagMatch gq r ∧ RatchetSizeOK ℓ (fsQ q) r ∧ ∃ s', sd' = (s', (idA, idB)) ∧ R1 x fuel₁' s') ∧
    (∀ c pv sd', .inr (c, pv, sd') ∈ gsupp I_ext A (wireEval L.rP ρP) →
      ∃ s', sd' = (s', (idA, idB)) ∧ RP x gq pv s')) ∧
  (∀ gq pv s', PubQIn Pt ℓ w n_red gq → fsQ q ≠ 0 → RP x gq pv s' →
    let ρR := Env.cons (s', (idA, idB)) (.cons pv (.cons () .nil))
    compFitsW w (aEnc ℓ Pt) A L.rR ρR ∧ exactXSum A E EC L.rR ρR ≤ xR_t ∧
    WireQDom I_ext A Q_dom (wireEval L.rR ρR) ∧
    ∀ z ∈ gsupp I_ext A (wireEval L.rR ρR),
      RatchetTagMatch gq z.1 ∧ RatchetSizeOK ℓ (fsQ q) z.1 ∧ ∃ s₁, z.2 = (s₁, (idA, idB)) ∧ R2 x (fsQ q) s₁) ∧
  (∀ fuel₂' s gq, fuel₂' < fsQ q → R2 x (fuel₂' + 1) s → sessPubQPred ℓ n_red gq →
    let ρO := Env.cons (s, (idA, idB)) (.cons ((fsaeadRatchetCodec ℓ Pt).qenc gq) .nil)
    compFitsW w (aEnc ℓ Pt) A L.rO ρO ∧ exactXSum A E EC L.rO ρO ≤ 0 ∧
    WireQDom I_ext A Q_dom (wireEval L.rO ρO) ∧
    ∀ z ∈ gsupp I_ext A (wireEval L.rO ρO), z.1 = .inl none ∧ ∃ s', z.2 = (s', (idA, idB)) ∧ R2 x fuel₂' s') ∧
  (∀ fuel₁ s b, fuel₁ ≤ fsQ q → R1 x fuel₁ s →
    let ρC := Env.cons (s, (idA, idB)) (.cons b .nil)
    compFitsW w (aEnc ℓ Pt) A L.rC ρC ∧ exactXSum A E EC L.rC ρC ≤ 0 ∧ WireQDom I_ext A Q_dom (wireEval L.rC ρC)) ∧
  (∀ s b, RF x s →
    let ρF := Env.cons (s, (idA, idB)) (.cons b (.cons () .nil))
    compFitsW w (aEnc ℓ Pt) A L.rF ρF ∧ exactXSum A E EC L.rF ρF ≤ 0 ∧ WireQDom I_ext A Q_dom (wireEval L.rF ρF))

/-- Interface-parametric 6-phase execution engine shared by Coin dummy, Coin core,
and Adv core (`prgRedZero`, `prgRedAuth`, `multiRed`, `multiRedAuth`). -/
private theorem ts2_exec_6phases [Inhabited Pt] [DecidableEq Pt]
    (hWin : RAMWordWindow w) (hPtF : PtFixed Pt)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey)
    {ιE : Type} (W_ext : OracleSpec ιE)
    [BitCodec W_ext.Domain] [BitCodec (Σ q' : W_ext.Domain, W_ext.Range q')]
    {I_ext : Iface (atomicSig ℓ Pt) (unifSpec + W_ext)}
    [BitCodec (Σ g : I_ext.Tag, (I_ext.dom g).denote)]
    [BitCodec (Σ q' : (Σ g : I_ext.Tag, (I_ext.dom g).denote), (wireSpec I_ext).Range q')]
    (e : WireIso (wireSpec I_ext) W_ext) (bAns : W_ext.Domain → ℕ)
    (A : AnsPred I_ext) (Q_dom : ∀ g : I_ext.Tag, (I_ext.dom g).denote → Prop)
    (qBufOK : ℕ → List Bool → Prop)
    (E : ExtCode (atomicFsOps ℓ Pt C encT)) (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) I_ext)
    {rIn0 : Ty (atomicSig ℓ Pt)} [BitCodec rIn0.denote] (hInAdm : adm ℓ Pt (dynInTy rIn0) = true)
    (hInFlat : tyFlat (dynInTy rIn0) = true) (σ₀ : Ty (atomicSig ℓ Pt))
    (L : Ts2Lifted (C := C) (encT := encT) I_ext rIn0 σ₀)
    (xI_t xP_t xR_t qTI qTP qTR qTO qTC qTF : ℕ)
    (QBI QBP QBR QBO QBC QBF : RAMProgram numRegs → ℕ → RAMSnapshot numRegs → List Bool → Prop)
    (R1 R2 : (IdentityKey × IdentityKey) × rIn0.denote → ℕ → σ₀.denote → Prop)
    (RP : (IdentityKey × IdentityKey) × rIn0.denote → (FsPubG Pt ℓ).Domain → Unit → σ₀.denote → Prop)
    (RF : (IdentityKey × IdentityKey) × rIn0.denote → σ₀.denote → Prop)
    (hR1_fin : ∀ x k s, R1 x k s → RF x s) (hR2_fin : ∀ x k s, R2 x k s → RF x s)
    (hNE : ShortAnsNonemptyAt W_ext bAns)
    (Uq : I_ext.Tag → Bool)
    (hPA : ∀ g x' y', Uq g = true → ShortAnsAt (wireSpec I_ext) (bAns ∘ e.toQ) ⟨g, x'⟩ y' → A g x' y')
    (hU : RedQueriesIn2 (fun g => Uq g = true) L.toRed)
    (hQ1 : L.rI.queries (fun _ => 1) (fun _ => 0) ≤ qTI ∧ L.rP.queries (fun _ => 1) (fun _ => 0) ≤ qTP ∧
      L.rC.queries (fun _ => 1) (fun _ => 0) ≤ qTC ∧ (fsQ q ≠ 0 → L.rR.queries (fun _ => 1) (fun _ => 0) ≤ qTR) ∧
      L.rO.queries (fun _ => 1) (fun _ => 0) ≤ qTO ∧ L.rF.queries (fun _ => 1) (fun _ => 0) ≤ qTF)
    (hLay : PhaseLay6 (n_red := n_red) E EC L.toRed)
    (hΔ : PhaseDelta6 (n_red := n_red) (q := q) (pos_of_ramWordWindow hWin) hInAdm xI_t xP_t xR_t L.toRed)
    (hGen : PhaseGen6 (w := w) (ShortAnsAt (wireSpec I_ext) (bAns ∘ e.toQ)) A E EC L.toRed)
    (hCan : PhaseCan6 (w := w) (ShortAnsAt (wireSpec I_ext) (bAns ∘ e.toQ)) Q_dom qBufOK A E EC L.toRed)
    (hMkQB : MkQB1 (w := w) A E EC L.rI xI_t QBI ∧ MkQB1 (w := w) A E EC L.rP xP_t QBP ∧
      (fsQ q ≠ 0 → MkQB1 (w := w) A E EC L.rR xR_t QBR) ∧
      MkQB1 (w := w) A E EC L.rO 0 QBO ∧ MkQB1 (w := w) A E EC L.rC 0 QBC ∧ MkQB1 (w := w) A E EC L.rF 0 QBF)
    (hStep : ∀ (idA idB : IdentityKey) (v0 : rIn0.denote),
      (BitCodec.encode ((idA, idB), v0)).length ≤ 4096 →
      let x : (IdentityKey × IdentityKey) × rIn0.denote := ((idA, idB), v0)
      (ValFitsW w (aEnc ℓ Pt) (dynInTy rIn0) x ∧
       BitCodec.encode x = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (dynInTy rIn0) (adm_noTbl _ hInAdm)) x ∧
       66 * (BitCodec.encode x).length + flatDesConst (dynInTy rIn0) + w + 16 ≤ 2 ^ 20 - 4 ∧
       InOK w (fsHB ℓ n_red) (BitCodec.encode x)) ∧
      Ts2Step6Prop (w := w) (n_red := n_red) (q := q) I_ext A Q_dom E EC L xI_t xP_t xR_t R1 R2 RP RF idA idB v0) :
    let R_t := Ts2CompiledAt (n_red := n_red) (q := q) (pos_of_ramWordWindow hWin) hInAdm E EC L.toRed xI_t xP_t 0 xR_t 0 0
    Ts2Exec6Prop (w := w) (n_red := n_red) (q := q) W_ext bAns qBufOK rIn0
      qTI qTP qTR qTO qTC qTF R_t.initP R_t.handlePreP R_t.chDoneP R_t.resumeP R_t.handlePostP R_t.finishP
      R_t.tInit R_t.tPre R_t.tCD R_t.tRes R_t.tPost R_t.tFin QBI QBP QBR QBO QBC QBF := by
  intro R_t
  let RL := L.toRed
  let qF := fsQ q; let Δ := fsRatchetDelta ℓ n_red q; let hrIn := adm_noTbl _ hInAdm
  let InvPre (x : (IdentityKey × IdentityKey) × rIn0.denote) (k : ℕ) (snap : RAMSnapshot numRegs) : Prop :=
    k ≤ qF ∧ ∃ s : σ₀.denote, InvN w (aEnc ℓ Pt) (fsHB ℓ n_red) Δ (qF + qF + 1) RL.σ (k + qF + 1) snap (s, x.1) ∧
      R1 x k s ∧ ∀ a ∈ snap.touched, a < Hmax (fsHB ℓ n_red) Δ (qF + qF + 1) + fsOtherTS ℓ q
  let InvPost (x : (IdentityKey × IdentityKey) × rIn0.denote) (k : ℕ) (snap : RAMSnapshot numRegs) : Prop :=
    k ≤ qF ∧ ∃ s : σ₀.denote, InvN w (aEnc ℓ Pt) (fsHB ℓ n_red) Δ (qF + qF + 1) RL.σ k snap (s, x.1) ∧
      R2 x k s ∧ ∀ a ∈ snap.touched, a < Hmax (fsHB ℓ n_red) Δ (qF + qF + 1) + fsOtherTS ℓ q
  let InvFin (x : (IdentityKey × IdentityKey) × rIn0.denote) (snap : RAMSnapshot numRegs) : Prop :=
    ∃ k s, k ≤ qF ∧ InvN w (aEnc ℓ Pt) (fsHB ℓ n_red) Δ (qF + qF + 1) RL.σ k snap (s, x.1) ∧
      RF x s ∧ ∀ a ∈ snap.touched, a < Hmax (fsHB ℓ n_red) Δ (qF + qF + 1) + fsOtherTS ℓ q
  have hQok := ts2_hQok (Pt := Pt) hWin hℓ hW
  refine ⟨InvPre, InvPost, InvFin, ?_⟩
  rintro ⟨⟨idA, idB⟩, v0⟩ hx_len
  obtain ⟨⟨hvf_x, hlay_x, htd_x, hin_x⟩, hSt6⟩ := hStep idA idB v0 hx_len
  dsimp only [Ts2Step6Prop] at hSt6
  obtain ⟨⟨hFI, hXI, hWI, hGI⟩, hStP, hStR, hStO, hStC, hStF⟩ := hSt6
  refine ⟨?_, ?_, ?_, ?_, fun k _ ⟨hk, s, hi, hr, ht⟩ => ⟨k, s, hk, hi, hR2_fin _ k s hr, ht⟩, ?_⟩
  · obtain ⟨hH, hC, _, _, _, hOK⟩ := ts2_phase_init hWin hℓ hW hPtF C encT W_ext e bAns A Q_dom qBufOK E EC
      hInAdm hInFlat RL xI_t xP_t xR_t qTI (BitCodec.encode ((idA, idB), v0)) ((idA, idB), v0)
      (fun _ snap₀ => InvPre ((idA, idB), v0) qF snap₀) hNE (fun g => Uq g = true) hPA hU.init hQ1.1
      hLay.1 hΔ.1 hGen.1 hCan.1 hin_x hlay_x hvf_x htd_x hFI hXI hWI
      (fun _ snap₀ z hz hinv₀ htch₀ => by
        obtain ⟨s', hs', hr1⟩ := hGI z hz; exact ⟨le_rfl, s', hs' ▸ hinv₀, hr1, htch₀⟩)
    exact ⟨hH, hC, hMkQB.1 _ _ _ _ _ _ _ hXI hOK⟩
  · rintro fuel₁' snap ⟨_, s, hinv, hR1, htch⟩ gq htQ _
    have hk_lt : fuel₁' < qF := by omega
    obtain ⟨hFP, hXP, hWP, hGL, hGR⟩ := hStP fuel₁' s gq hk_lt hR1 htQ
    obtain ⟨hH, hC, _, _, _, hOK⟩ := ts2_phase_pre hWin hℓ hW hPtF C encT W_ext e bAns A Q_dom qBufOK E EC
      hrIn RL xI_t xP_t xR_t qTP fuel₁' hk_lt snap (s, (idA, idB)) gq htQ
      (TwoStagePrePost (FsPubG Pt ℓ) (sessPubAnsCap ℓ q) gq (InvPre ((idA, idB), v0) fuel₁') fun snap' =>
        Ts2PhaseOK (w := w) W_ext bAns qBufOK R_t.resumeP R_t.tRes qTR
          (fun respBits snap₁ => GameAnsOK (FsPubG Pt ℓ) (sessPubAnsCap ℓ q) gq respBits (InvPost ((idA, idB), v0) qF snap₁))
          snap' [] QBR)
      hNE (fun g => Uq g = true)
      hPA hU.handlePre hQ1.2.1 hLay.2.1 hΔ.2.1 hGen.2.1 hCan.2.1 hQok hinv htch hFP hXP hWP
      (fun r sd' hz => fsRatchetPreBitTSer_tS_ok (q := q) (v := .inl r) (hGL r sd' hz).2.1)
      (fun resp r sd' snap' hz hresp hinv' htch' => by
        obtain ⟨hm, hsz, s', rfl, hr1'⟩ := hGL r sd' hz; rw [hresp]
        exact ⟨fsRatchetRTSer_bits_len_le_sessPubAnsCap_local hℓ w [true] gq r hm hsz,
          fsRatchetRTSer_encode_sigma_eq_local w [true] gq r hm, by omega, s', hinv', hr1', htch'⟩)
      (fun _ c pv sd' snap' hz hinvR htchR => by
        obtain ⟨s', rfl, hRP⟩ := hGR c pv sd' hz
        have hqF_ne : qF ≠ 0 := by omega
        obtain ⟨hFR, hXR, hWR, hGzR⟩ := hStR gq pv s' (sessPubQPred_to_pubQIn hWin htQ) hqF_ne hRP
        obtain ⟨hHR, hCR, _, _, _, hOKR⟩ := ts2_phase_res hWin hℓ hW hPtF C encT W_ext e bAns A Q_dom qBufOK E EC
          hrIn RL xI_t xP_t xR_t qTR (Nat.pos_of_ne_zero hqF_ne) snap' pv (s', (idA, idB))
          (fun respBits snap₁ => GameAnsOK (FsPubG Pt ℓ) (sessPubAnsCap ℓ q) gq respBits (InvPost ((idA, idB), v0) qF snap₁))
          hNE (fun g => Uq g = true) hPA hU.resume (hQ1.2.2.2.1 hqF_ne) hLay.2.2.2.1 hΔ.2.2.2.1
          hGen.2.2.2.1 hCan.2.2.2.1 hinvR htchR hFR hXR hWR
          (fun z hzR => fsRatchetRTSer_tS_ok (q := q) (hGzR z hzR).2.1)
          (fun respBits snap₁ z hzR hrb hinv₁ htch₁ => by
            obtain ⟨hm, hsz, s₁, hs₁, hr2⟩ := hGzR z hzR; rw [hrb]
            exact ⟨fsRatchetRTSer_bits_len_le_sessPubAnsCap_local hℓ w [] gq z.1 hm hsz,
              fsRatchetRTSer_encode_sigma_eq_local w [] gq z.1 hm, le_rfl, s₁, hs₁ ▸ hinv₁, hr2, htch₁⟩)
        exact ⟨hHR, hCR, hMkQB.2.2.1 hqF_ne _ _ _ _ _ _ _ hXR hOKR⟩)
    exact ⟨hH, hC, hMkQB.2.1 _ _ _ _ _ _ _ hXP hOK⟩
  · rintro fuel₂' snap ⟨_, s, hinv, hR2, htch⟩ gq htQ _
    have hk_lt : fuel₂' < qF := by omega
    obtain ⟨hFO, hXO, hWO, hGO⟩ := hStO fuel₂' s gq hk_lt hR2 htQ
    obtain ⟨hH, hC, _, _, _, hOK⟩ := ts2_phase_post hWin hℓ hW hPtF C encT W_ext e bAns A Q_dom qBufOK E EC
      hrIn RL xI_t xP_t xR_t qTO fuel₂' hk_lt snap (s, (idA, idB)) gq htQ
      (fun outBits snap' => GameAnsOK (FsPubG Pt ℓ) (sessPubAnsCap ℓ q) gq outBits (InvPost ((idA, idB), v0) fuel₂' snap'))
      hNE (fun g => Uq g = true)
      hPA hU.handlePost hQ1.2.2.2.2.1 hLay.2.2.2.2.1 hΔ.2.2.2.2.1 hGen.2.2.2.2.1 hCan.2.2.2.2.1
      hQok hinv htch hFO hXO hWO
      (fun z hz => by rw [(hGO z hz).1]; exact fsRatchetRTSer_tS_ok (q := q) (r := .inl none) trivial)
      (fun outBits snap' z hz hob hinv' htch' => by
        obtain ⟨hz1, s', hs', hr2'⟩ := hGO z hz; rw [hob, hz1]
        exact ⟨fsRatchetRTSer_bits_len_le_sessPubAnsCap_local hℓ w [] gq (.inl none) (Or.inl rfl) trivial,
          fsRatchetRTSer_encode_sigma_eq_local w [] gq (.inl none) (Or.inl rfl), by omega, s', hs' ▸ hinv', hr2', htch'⟩)
    exact ⟨hH, hC, hMkQB.2.2.2.1 _ _ _ _ _ _ _ hXO hOK⟩
  · rintro fuel₁ snap ⟨hfuel1, s, hinv, hR1, htch⟩ b
    obtain ⟨hFC, hXC, hWC⟩ := hStC fuel₁ s b hfuel1 hR1
    obtain ⟨hH, hC, _, _, _, hOK⟩ := ts2_phase_cd hWin hℓ hW hPtF C encT W_ext e bAns A Q_dom qBufOK E EC
      hrIn RL xI_t xP_t xR_t qTC fuel₁ hfuel1 snap (s, (idA, idB)) b
      (fun _ snap' => InvFin ((idA, idB), v0) snap') hNE (fun g => Uq g = true) hPA hU.chDone hQ1.2.2.1
      hLay.2.2.1 hΔ.2.2.1 hGen.2.2.1 hCan.2.2.1 hinv htch hFC hXC hWC
      (fun _ snap' hinv' htch' => ⟨qF, s, le_rfl, hinv', hR1_fin _ fuel₁ s hR1, htch'⟩)
    exact ⟨hH, hC, hMkQB.2.2.2.2.1 _ _ _ _ _ _ _ hXC hOK⟩
  · rintro snap ⟨k, s, hk, hinv, hRF, htch⟩ b
    obtain ⟨hFF, hXF, hWF⟩ := hStF s b hRF
    obtain ⟨hH, hC, _, _, _, hOK⟩ := ts2_phase_fin hWin hℓ hW hPtF C encT W_ext e bAns A Q_dom qBufOK E EC
      hrIn RL xI_t xP_t xR_t qTF k hk snap (s, (idA, idB)) b hNE (fun g => Uq g = true) hPA
      hU.finish hQ1.2.2.2.2.2 hLay.2.2.2.2.2 hΔ.2.2.2.2.2 hGen.2.2.2.2.2 hCan.2.2.2.2.2
      hinv htch hFF hXF hWF
    exact ⟨hH, hC, hMkQB.2.2.2.2.2 _ _ _ _ _ _ _ hXF hOK⟩

private structure Ts2PhasesOf {C : Crypto} {encT : Pt → PublicKey} {ι : Type} {T : OracleSpec ι}
    (I₀ : Iface (atomicSig ℓ Pt) T) (rIn0 σ₀ : Ty (atomicSig ℓ Pt)) where
  cI : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) I₀ [rIn0] (.prod .unit σ₀)
  cP : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) I₀ [σ₀, (fsaeadRatchetCodec ℓ Pt).Q]
    (.sum (.prod (fsaeadRatchetCodec ℓ Pt).R σ₀) (.prod .unit (.prod .unit σ₀)))
  cC : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) I₀ [σ₀, .bool] .unit
  cR : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) I₀ [σ₀, .unit, .unit]
    (.prod (fsaeadRatchetCodec ℓ Pt).R σ₀)
  cO : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) I₀ [σ₀, (fsaeadRatchetCodec ℓ Pt).Q]
    (.prod (fsaeadRatchetCodec ℓ Pt).R σ₀)
  cF : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) I₀ [σ₀, .bool, .unit] .bool

private abbrev Ts2Phases {C : Crypto} {encT : Pt → PublicKey} {ι : Type} {T : OracleSpec ι}
    (I₀ : Iface (atomicSig ℓ Pt) T) (rIn0 : Ty (atomicSig ℓ Pt)) :=
  Ts2PhasesOf (C := C) (encT := encT) I₀ rIn0 (HybStT ℓ Pt)

private abbrev Ts2PhasesOf.toRed {C : Crypto} {encT : Pt → PublicKey} {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface (atomicSig ℓ Pt) T} {rIn0 σ₀ : Ty (atomicSig ℓ Pt)}
    (P : Ts2PhasesOf (C := C) (encT := encT) I₀ rIn0 σ₀) :
    TwoStageCostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) I₀
      (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) rIn0 .unit .bool .unit .unit .bool :=
  { σ := σ₀, π := .unit, init := P.cI, handlePre := P.cP, chDone := P.cC,
    resume := P.cR, handlePost := P.cO, finish := P.cF }

private abbrev Ts2CoreStepsProp
    {C : Crypto} {encT : Pt → PublicKey} (hw0 : 0 < w)
    (K : Fs2LiftKit ℓ Pt C encT w hw0 n_red)
    (Q_dom : ∀ g : K.padI.Tag, (K.padI.dom g).denote → Prop)
    {rIn0 : Ty (atomicSig ℓ Pt)} (idA idB : IdentityKey) (v0 : rIn0.denote)
    (xI_t xP_t xR_t : ℕ) (P : Ts2Phases (C := C) (encT := encT) K.I₀ rIn0) : Prop :=
  let RL := liftRestRed2 K.I₀R K.Emb K.tbl (noStbl K.I₀R) K.Rt
    (reSampR2 (fsSampFn ℓ Pt w hw0) (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) P.toRed))
  let L : Ts2Lifted (C := C) (encT := encT) K.padI rIn0 (HybStT ℓ Pt) :=
    ⟨RL.init, RL.handlePre, RL.chDone, RL.resume, RL.handlePost, RL.finish⟩
  Ts2Step6Prop (w := w) (n_red := n_red) (q := q) K.padI K.A Q_dom (T2E ℓ w Pt C encT) K.EC L xI_t xP_t xR_t
    (fun _ k s => HybReach1 ℓ w maxForwardJumps (fsQ q) Pt k s) (fun _ k s => HybReach2 ℓ w Pt k s)
    (fun _ t pv s => HybReachP ℓ w maxForwardJumps (fsQ q) Pt t pv s)
    (fun _ s => ValFitsW w (aEnc ℓ Pt) (HybStT ℓ Pt) s) idA idB v0

private abbrev Ts2StEq6 [DecidableEq Pt] {C : Crypto} {encT : Pt → PublicKey} {hw0 : 0 < w}
    (K : Fs2LiftKit ℓ Pt C encT w hw0 n_red) {rInH : Ty (HSig0 Pt ℓ)} (idA idB : IdentityKey)
    (P : Ts2Phases (C := C) (encT := encT) K.I₀ (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) rInH))
    {I₀_hyb : Iface (HSig0 Pt ℓ) K.T}
    (sL : HybSL (C := C) (encT := encT) K.I₀ I₀_hyb) (qM : HybQM (C := C) (encT := encT) K.I₀ I₀_hyb)
    (cI : Comp (HOps0 C ℓ encT (idsOf idA idB)) (HybI I₀_hyb) [rInH] (.prod .unit stTy))
    (cP : Comp (HOps0 C ℓ encT (idsOf idA idB)) (HybI I₀_hyb)
      [stTy, ratchetQ] (.sum (.prod ratchetR stTy) (.prod .unit (.prod .unit stTy))))
    (cC : Comp (HOps0 C ℓ encT (idsOf idA idB)) (HybI I₀_hyb) [stTy, .bool] .unit)
    (cR : Comp (HOps0 C ℓ encT (idsOf idA idB)) (HybI I₀_hyb) [stTy, .unit, .unit] (.prod ratchetR stTy))
    (cO : Comp (HOps0 C ℓ encT (idsOf idA idB)) (HybI I₀_hyb) [stTy, ratchetQ] (.prod ratchetR stTy))
    (cF : Comp (HOps0 C ℓ encT (idsOf idA idB)) (HybI I₀_hyb) [stTy, .bool, .unit] .bool) : Prop :=
  let MB := mkHybMacroBundle C encT (idsOf idA idB) K I₀_hyb sL qM
  K.liftC (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB P.cI) = K.liftC (compilePureComp MB cI) ∧
  K.liftC (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB P.cP) = K.liftC (compilePureComp MB cP) ∧
  K.liftC (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB P.cC) = K.liftC (compilePureComp MB cC) ∧
  K.liftC (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB P.cR) = K.liftC (compilePureComp MB cR) ∧
  K.liftC (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB P.cO) = K.liftC (compilePureComp MB cO) ∧
  K.liftC (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB P.cF) = K.liftC (compilePureComp MB cF)

section
attribute [local irreducible] exactXSum wireEval gsupp

/-- Unified `Fs2LiftKit` transfer from static `K.ok` + `exactXSum` + `WireQDom` witnesses
to all 6 wrapped `elimDynRed2` runtime step obligations (shared by Coin core and Adv core). -/
private theorem ts2_core_steps_of_bridge [DecidableEq Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    {C : Crypto} {encT : Pt → PublicKey}
    (K : Fs2LiftKit ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red)
    (Q_dom : ∀ g : K.padI.Tag, (K.padI.dom g).denote → Prop)
    {rInH : Ty (HSig0 Pt ℓ)} (idA idB : IdentityKey)
    (v0 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) rInH).denote)
    (hvIds : ValFitsW w (aEnc ℓ Pt) (IdsT ℓ Pt) (idA, idB))
    (hv0 : ValFitsW w (aEnc ℓ Pt) (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) rInH) v0)
    (xI_t xP_t xR_t : ℕ)
    (P : Ts2Phases (C := C) (encT := encT) K.I₀ (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) rInH))
    (hNo : PhaseNoLIds P.toRed)
    {I₀_hyb : Iface (HSig0 Pt ℓ) K.T}
    (sL : HybSL (C := C) (encT := encT) K.I₀ I₀_hyb) (qM : HybQM (C := C) (encT := encT) K.I₀ I₀_hyb)
    (hSOps : ∀ s, CompOps (fsPreOpB C encT) (sL s))
    (hQOps : ∀ g, CompOps (fsPreOpB C encT) (qM g))
    (cI : Comp (HOps0 C ℓ encT (idsOf idA idB)) (HybI I₀_hyb) [rInH] (.prod .unit stTy))
    (cP : Comp (HOps0 C ℓ encT (idsOf idA idB)) (HybI I₀_hyb)
      [stTy, ratchetQ] (.sum (.prod ratchetR stTy) (.prod .unit (.prod .unit stTy))))
    (cC : Comp (HOps0 C ℓ encT (idsOf idA idB)) (HybI I₀_hyb) [stTy, .bool] .unit)
    (cR : Comp (HOps0 C ℓ encT (idsOf idA idB)) (HybI I₀_hyb) [stTy, .unit, .unit] (.prod ratchetR stTy))
    (cO : Comp (HOps0 C ℓ encT (idsOf idA idB)) (HybI I₀_hyb) [stTy, ratchetQ] (.prod ratchetR stTy))
    (cF : Comp (HOps0 C ℓ encT (idsOf idA idB)) (HybI I₀_hyb) [stTy, .bool, .unit] .bool)
    (hSt : Ts2StEq6 K idA idB P sL qM cI cP cC cR cO cF)
    (hInitOK : hybCompOK (Γ := [rInH]) (idsOf idA idB) K sL qM (fun ρ => ρ = .cons v0 .nil) cI
      (fun _ y => HybHsOK ℓ maxForwardJumps (fsQ q) 0 y.2.1 ∧ HybSlotOK y.2.2) (fsOtherXMax ℓ n_red q))
    (hPreOK : ∀ k t s, PubQIn Pt ℓ w n_red t → k < fsQ q → HybReach1 ℓ w maxForwardJumps (fsQ q) Pt (k + 1) s →
      hybCompOK (Γ := [stTy, ratchetQ]) (idsOf idA idB) K sL qM
        (fun ρ => ρ = .cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)) cP
        (fun _ y => HybPrePost maxForwardJumps (fsQ q) k t y)
        (fsQ q * 2 ^ 30 + (360 * sessQueryMaxPub ℓ n_red + 5000 * ℓ + 2 ^ 47)))
    (hCDOK : ∀ s b, hybCompOK (Γ := [stTy, .bool]) (idsOf idA idB) K sL qM (fun ρ => ρ = .cons s (.cons b .nil)) cC (fun _ _ => True) 0)
    (hResOK : ∀ t pv s y, PubQIn Pt ℓ w n_red t → HybReachP ℓ w maxForwardJumps (fsQ q) Pt t pv s →
      hybCompOK (Γ := [stTy, .unit, .unit]) (idsOf idA idB) K sL qM (fun ρ => ρ = .cons s (.cons pv (.cons y .nil))) cR
        (fun _ v => RatchetTagMatch t v.1 ∧ RatchetSizeOK ℓ (fsQ q) v.1) (fsOtherXMax ℓ n_red q))
    (hPostOK : ∀ s t, hybCompOK (Γ := [stTy, ratchetQ]) (idsOf idA idB) K sL qM
      (fun ρ => ρ = .cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)) cO
      (fun _ v => v.1 = .inl none) 0)
    (hFinOK : ∀ s b y, hybCompOK (Γ := [stTy, .bool, .unit]) (idsOf idA idB) K sL qM
      (fun ρ => ρ = .cons s (.cons b (.cons y .nil))) cF (fun _ _ => True) 0)
    (hXI : exactXSum K.A (T2E ℓ w Pt C encT) K.EC
      (K.liftC (compilePureComp (mkHybMacroBundle C encT (idsOf idA idB) K I₀_hyb sL qM) cI))
      (.cons v0 .nil) ≤ xI_t)
    (hXP : ∀ k gq s, sessPubQPred ℓ n_red gq → k < fsQ q → HybReach1 ℓ w maxForwardJumps (fsQ q) Pt (k + 1) s →
      exactXSum K.A (T2E ℓ w Pt C encT) K.EC
        (K.liftC (compilePureComp (mkHybMacroBundle C encT (idsOf idA idB) K I₀_hyb sL qM) cP))
        (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc gq) .nil)) ≤ xP_t)
    (hXR : ∀ gq pv s, HybReachP ℓ w maxForwardJumps (fsQ q) Pt gq pv s →
      exactXSum K.A (T2E ℓ w Pt C encT) K.EC
        (K.liftC (compilePureComp (mkHybMacroBundle C encT (idsOf idA idB) K I₀_hyb sL qM) cR))
        (.cons s (.cons pv (.cons () .nil))) ≤ xR_t)
    (hWire :
      let RL := liftRestRed2 K.I₀R K.Emb K.tbl (noStbl K.I₀R) K.Rt
        (reSampR2 (fsSampFn ℓ Pt w (pos_of_ramWordWindow hWin)) (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) P.toRed))
      WireQDom K.padI K.A Q_dom (wireEval RL.init (.cons ((idA, idB), v0) .nil)) ∧
      (∀ k gq s, sessPubQPred ℓ n_red gq → k < fsQ q → HybReach1 ℓ w maxForwardJumps (fsQ q) Pt (k + 1) s →
        WireQDom K.padI K.A Q_dom (wireEval RL.handlePre
          (.cons (s, (idA, idB)) (.cons ((fsaeadRatchetCodec ℓ Pt).qenc gq) .nil)))) ∧
      (∀ s' pv, WireQDom K.padI K.A Q_dom (wireEval RL.resume
        (.cons (s', (idA, idB)) (.cons pv (.cons () .nil))))) ∧
      (∀ s gq, WireQDom K.padI K.A Q_dom (wireEval RL.handlePost
        (.cons (s, (idA, idB)) (.cons ((fsaeadRatchetCodec ℓ Pt).qenc gq) .nil)))) ∧
      (∀ s b, WireQDom K.padI K.A Q_dom (wireEval RL.chDone (.cons (s, (idA, idB)) (.cons b .nil)))) ∧
      (∀ s b, WireQDom K.padI K.A Q_dom (wireEval RL.finish
        (.cons (s, (idA, idB)) (.cons b (.cons () .nil)))))) :
    Ts2CoreStepsProp (q := q) (pos_of_ramWordWindow hWin) K Q_dom idA idB v0 xI_t xP_t xR_t P := by
  let E := T2E ℓ w Pt C encT
  let MB := mkHybMacroBundle C encT (idsOf idA idB) K I₀_hyb sL qM
  let sI := K.liftC (compilePureComp MB cI); let sP := K.liftC (compilePureComp MB cP)
  let sC := K.liftC (compilePureComp MB cC); let sR := K.liftC (compilePureComp MB cR)
  let sO := K.liftC (compilePureComp MB cO); let sF := K.liftC (compilePureComp MB cF)
  have hOKx := fun {Δ' u' P' Q' B'} c (hok : hybCompOK (idsOf idA idB) K sL qM P' c Q' B') ρ hP hρ =>
    fs2Kit_hyb_hOK_le (idsOf idA idB) hWin K sL qM hSOps hQOps (Δ := Δ') (u := u') c hok ρ hP hρ
  have hXO := fun s gq hs ht => hOKx cO (hPostOK s gq) _ rfl ⟨hs, valFitsW_qenc_of_pubQIn hWin hℓ hW ht, trivial⟩
  have hXC := fun s b hs => hOKx cC (hCDOK s b) _ rfl ⟨hs, trivial, trivial⟩
  have hXF := fun s b hs => hOKx cF (hFinOK s b ()) _ rfl ⟨hs, trivial, trivial, trivial⟩
  have hWrap := fs2Kit_elimDynRed2_phase_eqs K P.toRed
  dsimp only [liftRestRed2] at hWrap hWire
  have hReach := hyb_reachOK2QYT (qep := qep) (q := q) K hWin hℓ hW hv0 sI sP sC sR sO sF _
    hInitOK hPreOK hResOK (fun _ t s _ _ _ => hPostOK s t)
  dsimp only [Ts2CoreStepsProp, Ts2Step6Prop]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · let ρI : Env [dynInTy (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) rInH)] := .cons ((idA, idB), v0) .nil
    have hTr := fs2Kit_elimDyn_transfer K E hWin idA idB ren2 P.cI hNo.1 (.cons v0 .nil) (.cons v0 (.cons (idA, idB) ρI))
      (fun _ v => by rcases v with _ | _ | v <;> first | rfl | nomatch v)
    dsimp only at hTr; rw [hSt.1] at hTr
    have hWr := wrap2_init (w := w) (A := K.A) (E := E) (EC := K.EC) _ idA idB v0 hvIds hv0 (hTr.1 (hInitOK.fits _ rfl ⟨hv0, trivial⟩))
    have hEq := hWrap.1
    exact ⟨hEq ▸ hWr.1, (hEq ▸ hWr.2.1).trans_le (hTr.2.2.trans hXI), hWire.1, fun z hz => by
      rw [hEq] at hz; obtain ⟨v, hv, rfl⟩ := hWr.2.2 z hz; rw [hTr.2.1] at hv; exact ⟨v.2, rfl, hReach.rInit v hv⟩⟩
  · intro fuel₁' s gq hk_lt hR1 htQ
    have htP := sessPubQPred_to_pubQIn hWin htQ; let qv := (fsaeadRatchetCodec ℓ Pt).qenc gq
    have hqv := valFitsW_qenc_of_pubQIn hWin hℓ hW htP; have hPreAt := hPreOK fuel₁' gq s htP hk_lt hR1
    let ρP : Env [.prod (HybStT ℓ Pt) (IdsT ℓ Pt), (fsaeadRatchetCodec ℓ Pt).Q] := .cons (s, (idA, idB)) (.cons qv .nil)
    have hTr := fs2Kit_elimDyn_transfer K E hWin idA idB ren3 P.cP hNo.2.1 (.cons s (.cons qv .nil)) (.cons s (.cons qv (.cons (idA, idB) ρP)))
      (fun _ v => by rcases v with _ | _ | _ | v <;> first | rfl | nomatch v)
    dsimp only at hTr; rw [hSt.2.1] at hTr
    have hWr := wrap2_handlePre (w := w) (A := K.A) (E := E) (EC := K.EC) _ idA idB s qv hvIds hR1.1 hqv (hTr.1 (hPreAt.fits _ rfl ⟨hR1.1, hqv, trivial⟩))
    have hEq := hWrap.2.1
    exact ⟨hEq ▸ hWr.1, (hEq ▸ hWr.2.1).trans_le (hTr.2.2.trans (hXP fuel₁' gq s htQ hk_lt hR1)), hWire.2.1 fuel₁' gq s htQ hk_lt hR1,
      fun r sd' hz => by
        rw [hEq] at hz; obtain ⟨s', rfl, hv⟩ := hWr.2.2.1 r sd' hz; rw [hTr.2.1] at hv
        have hp := hPreAt.post _ rfl ⟨hR1.1, hqv, trivial⟩ (.inl (r, s')) hv
        exact ⟨hp.1.1, hp.1.2, s', rfl, hReach.rPre fuel₁' s hk_lt hR1 gq htP (.inl (r, s')) hv⟩,
      fun c pv sd' hz => by
        rw [hEq] at hz; obtain ⟨s', rfl, hv⟩ := hWr.2.2.2 c pv sd' hz; rw [hTr.2.1] at hv
        exact ⟨s', rfl, hReach.rPre fuel₁' s hk_lt hR1 gq htP (.inr (c, pv, s')) hv⟩⟩
  · intro gq pv s' htP _ hRP
    have hResAt := hResOK gq pv s' () htP hRP
    let ρR : Env [.prod (HybStT ℓ Pt) (IdsT ℓ Pt), .unit, .unit] := .cons (s', (idA, idB)) (.cons pv (.cons () .nil))
    have hTr := fs2Kit_elimDyn_transfer K E hWin idA idB ren4 P.cR hNo.2.2.2.1 (.cons s' (.cons pv (.cons () .nil)))
      (.cons s' (.cons pv (.cons () (.cons (idA, idB) ρR)))) (fun _ v => by rcases v with _ | _ | _ | _ | v <;> first | rfl | nomatch v)
    dsimp only at hTr; rw [hSt.2.2.2.1] at hTr
    have hWr := wrap2_resume (w := w) (A := K.A) (E := E) (EC := K.EC) _ idA idB s' pv hvIds hRP.2.1 (hTr.1 (hResAt.fits _ rfl ⟨hRP.2.1, trivial, trivial, trivial⟩))
    have hEq := hWrap.2.2.2.1
    exact ⟨hEq ▸ hWr.1, (hEq ▸ hWr.2.1).trans_le (hTr.2.2.trans (hXR gq pv s' hRP)), hWire.2.2.1 s' pv, fun z hz => by
      rw [hEq] at hz; obtain ⟨v, hv, rfl⟩ := hWr.2.2 z hz; rw [hTr.2.1] at hv
      have hp := hResAt.post _ rfl ⟨hRP.2.1, trivial, trivial, trivial⟩ v hv
      exact ⟨hp.1, hp.2, v.2, rfl, hReach.rRes gq pv s' htP hRP () trivial v hv⟩⟩
  · intro fuel₂' s gq hk_lt hR2 htQ
    have htP := sessPubQPred_to_pubQIn hWin htQ; let qv := (fsaeadRatchetCodec ℓ Pt).qenc gq
    have hqv := valFitsW_qenc_of_pubQIn hWin hℓ hW htP; have hPostAt := hPostOK s gq
    let ρO : Env [.prod (HybStT ℓ Pt) (IdsT ℓ Pt), (fsaeadRatchetCodec ℓ Pt).Q] := .cons (s, (idA, idB)) (.cons qv .nil)
    have hTr := fs2Kit_elimDyn_transfer K E hWin idA idB ren3 P.cO hNo.2.2.2.2.1 (.cons s (.cons qv .nil)) (.cons s (.cons qv (.cons (idA, idB) ρO)))
      (fun _ v => by rcases v with _ | _ | _ | v <;> first | rfl | nomatch v)
    dsimp only at hTr; rw [hSt.2.2.2.2.1] at hTr
    have hWr := wrap2_handlePost (w := w) (A := K.A) (E := E) (EC := K.EC) _ idA idB s qv hvIds hR2 hqv (hTr.1 (hPostAt.fits _ rfl ⟨hR2, hqv, trivial⟩))
    have hEq := hWrap.2.2.2.2.1
    exact ⟨hEq ▸ hWr.1, (hEq ▸ hWr.2.1).trans_le (hTr.2.2.trans (hXO s gq hR2 htP)), hWire.2.2.2.1 s gq, fun z hz => by
      rw [hEq] at hz; obtain ⟨v, hv, rfl⟩ := hWr.2.2 z hz; rw [hTr.2.1] at hv
      exact ⟨hPostAt.post _ rfl ⟨hR2, hqv, trivial⟩ v hv, v.2, rfl, hReach.rPost fuel₂' s hk_lt hR2 gq htP v hv⟩⟩
  · intro _ s b _ hR1
    let ρC : Env [.prod (HybStT ℓ Pt) (IdsT ℓ Pt), .bool] := .cons (s, (idA, idB)) (.cons b .nil)
    have hTr := fs2Kit_elimDyn_transfer K E hWin idA idB ren3 P.cC hNo.2.2.1 (.cons s (.cons b .nil)) (.cons s (.cons b (.cons (idA, idB) ρC)))
      (fun _ v => by rcases v with _ | _ | _ | v <;> first | rfl | nomatch v)
    dsimp only at hTr; rw [hSt.2.2.1] at hTr
    have hWr := wrap2_chDone (w := w) (A := K.A) (E := E) (EC := K.EC) _ idA idB s b hvIds hR1.1 (hTr.1 ((hCDOK s b).fits _ rfl ⟨hR1.1, trivial, trivial⟩))
    have hEq := hWrap.2.2.1
    exact ⟨hEq ▸ hWr.1, (hEq ▸ hWr.2).trans_le (hTr.2.2.trans (hXC s b hR1.1)), hWire.2.2.2.2.1 s b⟩
  · intro s b hs_fit
    let ρF : Env [.prod (HybStT ℓ Pt) (IdsT ℓ Pt), .bool, .unit] := .cons (s, (idA, idB)) (.cons b (.cons () .nil))
    have hTr := fs2Kit_elimDyn_transfer K E hWin idA idB ren4 P.cF hNo.2.2.2.2.2 (.cons s (.cons b (.cons () .nil)))
      (.cons s (.cons b (.cons () (.cons (idA, idB) ρF)))) (fun _ v => by rcases v with _ | _ | _ | _ | v <;> first | rfl | nomatch v)
    dsimp only at hTr; rw [hSt.2.2.2.2.2] at hTr
    have hWr := wrap2_finish (w := w) (A := K.A) (E := E) (EC := K.EC) _ idA idB s b hvIds hs_fit (hTr.1 ((hFinOK s b ()).fits _ rfl ⟨hs_fit, trivial, trivial, trivial⟩))
    have hEq := hWrap.2.2.2.2.2
    exact ⟨hEq ▸ hWr.1, (hEq ▸ hWr.2).trans_le (hTr.2.2.trans (hXF s b hs_fit)), hWire.2.2.2.2.2 s b⟩

end

private theorem coin2_mkQBound [Inhabited Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
    (hbCap : ∀ o x, fsCov o = true → bPrim ⟨o, x⟩ ≤ fsPrimAnsCap ℓ n_red o) :
    let I_coin := fsCoinPadIfaceR ℓ Pt C encT w hw0; let A := fsCoinPadA ℓ Pt C encT w hw0 n_red
    let e := WireIso.ofBij (fsCoinBijR ℓ Pt C encT w hw0)
    ∀ ⦃Γ t β⦄ (p : RAMProgram numRegs) (fuel : ℕ) (snap : RAMSnapshot numRegs) (bs : List Bool)
      (cm : Comp (atomicFsOps ℓ Pt C encT) I_coin Γ t) (ρ : Env Γ)
      (mO : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop) (qs : CoinPhaseQSpec),
      qs.bPrimWords = 512 → QueriesIn (fun g : I_coin.Tag => g.isLeft = true) cm →
      PhaseOKG w RAMMacros.none (aEnc ℓ Pt) A p fuel snap bs cm ρ mO Rel →
      WCost (fun qy y => A qy.1 qy.2 y) (fun _ => 1) (wireEval cm ρ) qs.qPrim →
      WCost (fun qy y => A qy.1 qy.2 y) (fun qy => primCallWords w bPrim (e.toQ qy) - 512) (wireEval cm ρ) qs.wPrimExtra →
      CoinPhaseQBound (sessPrimSpec ℓ Pt) w bPrim p fuel qs snap bs := by
  intro I_coin A e _ _ _ p fuel snap bs cm ρ mO Rel qs hbw hU hOKG hW1 hWEx
  let P_short := ShortAnsAt (wireSpec I_coin) (bPrim ∘ e.toQ)
  have hPA := coinShortAns_to_fsCoinPadA (n_red := n_red) C encT hw0 hbCap
  unfold CoinPhaseQBound; rw [hbw]
  change Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ.PrimQWithin w bPrim 512 _ _ _
  rw [primQWithin_restrictAnsAt_iff_wCost2]
  have hQfit := compQFit_of_queriesIn (A := A) I_coin cm ρ hU
  exact ⟨wCost_evalRAMPhase_wireIso e bPrim (fun _ => 1) w p fuel snap bs (fun _ => 1) (fun _ _ => le_rfl) qs.qPrim
      (phaseOKG_wCost_ramRunPhase_q w (aEnc ℓ Pt) A (fun g _ => g.isLeft = true) p fuel snap bs cm ρ mO Rel hOKG P_short hPA hQfit _ qs.qPrim hW1),
    wCost_evalRAMPhase_wireIso e bPrim (fun pq => primCallWords w bPrim pq - 512) w p fuel snap bs
      (fun qy => primCallWords w bPrim (e.toQ qy) - 512) (fun _ _ => le_rfl) qs.wPrimExtra
      (phaseOKG_wCost_ramRunPhase_q w (aEnc ℓ Pt) A (fun g _ => g.isLeft = true) p fuel snap bs cm ρ mO Rel hOKG P_short hPA hQfit _ qs.wPrimExtra hWEx)⟩

private theorem adv2_mkQBound [Inhabited Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    (ansSlot : (SlotG Pt ℓ).Domain → ℕ)
    (hSlotCap : ∀ g₀ x, ansSlot ((slotOtccaWireBij ℓ Pt).toQ g₀ x) ≤ fsSlotAnsCap ℓ g₀)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
    (hbCap : ∀ pq, bPrim pq ≤ sessAllPrimCap ℓ pq.1) :
    let hI := slotOtccaWireSurjR ℓ Pt w hw0
    let I_slot := A2I ℓ Pt C encT w hw0; let e := WireIso.ofSurj (fsPadSurj ℓ Pt C encT (SlotG Pt ℓ) (A2I0 ℓ Pt w hw0) hI)
    let A := fsSlotPadA ℓ Pt C encT w hw0 n_red
    let wP := wTagPrim (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (hw0 := hw0)
    let wG := wTagGame (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (hw0 := hw0)
    ∀ ⦃Γ t β⦄ (p : RAMProgram numRegs) (fuel : ℕ) (snap : RAMSnapshot numRegs) (bs : List Bool)
      (cm : Comp (atomicFsOps ℓ Pt C encT) I_slot Γ t) (ρ : Env Γ)
      (mO : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop) (qs : PhaseQSpec),
      qs.bPrimWords = 512 → QueriesIn (fun g : I_slot.Tag => g.isLeft = true) cm →
      PhaseOKG w RAMMacros.none (aEnc ℓ Pt) A p fuel snap bs cm ρ mO Rel →
      WCost (fun qy y => A qy.1 qy.2 y) (fun qy => wP qy.1) (wireEval cm ρ) qs.qPrim →
      WCost (fun qy y => A qy.1 qy.2 y) (fun qy => wtStageExtra (G := SlotG Pt ℓ) w bPrim 512 (e.toQ qy)) (wireEval cm ρ) qs.wPrimExtra →
      WCost (fun qy y => A qy.1 qy.2 y) (fun qy => wG qy.1) (wireEval cm ρ) qs.qGame →
      StagePhaseQBound (sessPrimSpec ℓ Pt) (SlotG Pt ℓ) w bPrim ansSlot p fuel qs snap bs := by
  intro hI I_slot e A wP wG _ _ _ p fuel snap bs cm ρ mO Rel qs hbw hU hOKG hWP hWEx hWG
  let bSum := ansBudgetSum bPrim ansSlot; let P_short := ShortAnsAt (wireSpec I_slot) (bSum ∘ e.toQ)
  have hPA := shortAnsAt_to_fsSlotPadA (n := n_red) C encT hw0
    (fun pq => by
      have h := hbCap pq
      rcases pq with ⟨symOp | _ | spqrOp | _ | _ | _ | _, _⟩ <;>
        (try cases symOp) <;> (try cases spqrOp) <;> exact h) hSlotCap
  have hQfit := compQFit_of_queriesIn (A := A) I_slot cm ρ hU
  have hWC_mono : ∀ {α : Type} {f1 f2 : (wireSpec I_slot).Domain → ℕ} {oa : OracleComp (unifSpec + wireSpec I_slot) α} (B0 : ℕ),
      (∀ qy, f1 qy ≤ f2 qy) → WCost (fun qy y => A qy.1 qy.2 y) f2 oa B0 → WCost (fun qy y => A qy.1 qy.2 y) f1 oa B0 := by
    intro _ f1 f2 oa B0 hle hW; induction oa using OracleComp.inductionOn generalizing B0 with
    | pure _ => simp [WCost]
    | query_bind t mx ih =>
      simp only [WCost, OracleComp.construct_query_bind] at hW ⊢
      rcases t with u | qy; · exact fun v => ih v B0 (hW v)
      · have := hle qy; exact ⟨by omega, fun y hy => wCost_mono (ih y (B0 - f2 qy) (hW.2 y hy)) (by omega)⟩
  have hW_ram := fun (wtOut : (sessPrimSpec ℓ Pt + SlotG Pt ℓ).Domain → ℕ) (wtIn : (wireSpec I_slot).Domain → ℕ)
      (hle : ∀ qy, wtOut (e.toQ qy) ≤ wtIn qy) {B0} hW =>
    wCost_evalRAMPhase_wireIso e bSum wtOut w p fuel snap bs (fun qy => wtOut (e.toQ qy)) (fun _ _ => le_rfl) B0
      (phaseOKG_wCost_ramRunPhase_q w (aEnc ℓ Pt) A (fun g _ => g.isLeft = true) p fuel snap bs cm ρ mO Rel hOKG
        P_short hPA hQfit _ B0 (hWC_mono B0 hle hW))
  unfold StagePhaseQBound; rw [hbw, splitQWithin_restrictAnsAt_iff_wCost3]
  refine ⟨hW_ram wtStagePrim (fun qy => wP qy.1) ?_ hWP,
    hW_ram (wtStageExtra w bPrim 512) (fun qy => wtStageExtra w bPrim 512 (e.toQ qy)) (fun _ => le_rfl) hWEx,
    hW_ram wtStageGame (fun qy => wG qy.1) ?_ hWG⟩
  · rintro ⟨(⟨_ | ⟨⟩ | symOp, ho⟩ | ⟨_, hs⟩ | _) | _, _⟩
    · exact nomatch ho
    · exact le_rfl
    · cases symOp <;> exact le_rfl
    · exact nomatch hs
    · exact Nat.zero_le _
    · dsimp only [wP, wTagPrim]
      rcases e.toQ ⟨.inr _, _⟩ with _ | _ <;> (dsimp only [wtStagePrim]; omega)
  · rintro ⟨(⟨_ | ⟨⟩ | symOp, ho⟩ | ⟨_, hs⟩ | _) | _, _⟩
    · exact nomatch ho
    · exact Nat.zero_le _
    · cases symOp <;> exact Nat.zero_le _
    · exact nomatch hs
    · exact le_rfl
    · exact Nat.zero_le _

private theorem ts2_cd_post_fin_ok [DecidableEq Pt]
    {C : Crypto} {encT : Pt → PublicKey} (idOf : Party → IdentityKey) {hw0 : 0 < w}
    (K : Fs2LiftKit ℓ Pt C encT w hw0 n_red) {I₀_hyb : Iface (HSig0 Pt ℓ) K.T}
    (sL : HybSL (C := C) (encT := encT) K.I₀ I₀_hyb) (qM : HybQM (C := C) (encT := encT) K.I₀ I₀_hyb)
    (isAuth la : Bool) :
    (∀ s b, hybCompOK (Γ := [stTy, .bool]) idOf K sL qM
      (fun ρ => ρ = .cons s (.cons b .nil))
      (hybChDoneC (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1)
      (fun _ _ => True) 0) ∧
    (∀ s t, hybCompOK (Γ := [stTy, ratchetQ]) idOf K sL qM
      (fun ρ => ρ = .cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil))
      (hybHandlePostC (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1)
      (fun _ v => v.1 = .inl none) 0) ∧
    (∀ s b y, hybCompOK (Γ := [stTy, .bool, .unit]) idOf K sL qM
      (fun ρ => ρ = .cons s (.cons b (.cons y .nil)))
      (if isAuth
        then hybFinishAuthC (ae := lAeadR C clampedProtoSignalCodec ℓ encT idOf)
          (G := lChainPRG C.F) (kPRG := 1) (kAEAD := 1)
        else hybFinishC (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 la)
      (fun _ _ => True) 0) :=
  ⟨fun _ _ => liftC_ret_noOpE_hyb_ok idOf K sL qM rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial),
   fun _ _ => liftC_ret_noOpE_hyb_ok idOf K sL qM rfl
     (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => rfl),
   fun _ _ _ => by
     cases isAuth
     · exact liftC_ret_noOpE_hyb_ok idOf K sL qM rfl
         (fun _ _ _ => by
           dsimp only [orE, beqBoolE, hsLf, hsB, hsWin, Expr.v0, Expr.v1,
             compilePureExpr, mkHybMacroBundle, exprFitsW]
           repeat' first | exact trivial | refine ⟨?_, ?_⟩ | split)
         (fun _ _ _ => trivial)
     · exact liftC_ret_noOpE_hyb_ok idOf K sL qM rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial)⟩

private theorem ts2_hStEq_of [DecidableEq Pt]
    {C : Crypto} {encT : Pt → PublicKey} {hw0 : 0 < w}
    (K : Fs2LiftKit ℓ Pt C encT w hw0 n_red) {rInH : Ty (HSig0 Pt ℓ)} (idA idB : IdentityKey) (isAuth la : Bool)
    (P : Ts2Phases (C := C) (encT := encT) K.I₀ (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) rInH))
    {I₀_hyb : Iface (HSig0 Pt ℓ) K.T}
    (sL : HybSL (C := C) (encT := encT) K.I₀ I₀_hyb) (qM : HybQM (C := C) (encT := encT) K.I₀ I₀_hyb)
    (sMac : ∀ s, Comp (atomicFsOps ℓ Pt C encT) K.I₀ [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) ((HybI I₀_hyb).smp.sDom s)]
      (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) ((HybI I₀_hyb).smp.sTy s)))
    (qMac : ∀ g, Comp (atomicFsOps ℓ Pt C encT) K.I₀ [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) ((HybI I₀_hyb).dom g)]
      (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) ((HybI I₀_hyb).cod g)))
    (hS : ∀ s, sMac s = (mkHybMacroBundle C encT (idsOf idA idB) K I₀_hyb sL qM).sampMacro s)
    (hQ : ∀ g, qMac g = (mkHybMacroBundle C encT (idsOf idA idB) K I₀_hyb sL qM).queryMacro g)
    (cI : Comp (HOps0 C ℓ encT (idsOf idA idB)) (HybI I₀_hyb) [rInH] (.prod .unit stTy))
    (cP : Comp (HOps0 C ℓ encT (idsOf idA idB)) (HybI I₀_hyb)
      [stTy, ratchetQ] (.sum (.prod ratchetR stTy) (.prod .unit (.prod .unit stTy))))
    (hInst : let ae := lAeadR C clampedProtoSignalCodec ℓ encT (idsOf idA idB); let G := lChainPRG C.F
      let M : PureMacroBundle (HOps0 C ℓ encT (idsOf idA idB)) (atomicFsOps ℓ Pt C encT) (HybI I₀_hyb) K.I₀ :=
        { baseTy := hybBaseTy, toDen := hybToDen, opMacro := hybOpMacro C ℓ encT (idsOf idA idB),
          sampMacro := sMac, queryMacro := qMac }
      instDynRed2 (pureOpLiftFs ℓ Pt C encT) idA idB P.toRed =
        compilePureTwoStageRed (C₁ := ratchetCodec) (rIn₁ := rInH) (fsaeadRatchetCodec ℓ Pt) M
          { σ := stTy, π := .unit, init := cI, handlePre := cP,
            chDone := hybChDoneC (I := HybI I₀_hyb) ae G 1 1,
            resume := hybResumeC (I₀ := I₀_hyb) ae G 1 1 maxForwardJumps (fsQ q) la,
            handlePost := hybHandlePostC (I := HybI I₀_hyb) ae G 1 1,
            finish := if isAuth then hybFinishAuthC (I := HybI I₀_hyb) (ae := ae) (G := G) (kPRG := 1) (kAEAD := 1)
              else hybFinishC (I := HybI I₀_hyb) ae G 1 1 la }) :
    let ae := lAeadR C clampedProtoSignalCodec ℓ encT (idsOf idA idB); let G := lChainPRG C.F
    Ts2StEq6 K idA idB P sL qM cI cP (hybChDoneC (I := HybI I₀_hyb) ae G 1 1)
      (hybResumeC (I₀ := I₀_hyb) ae G 1 1 maxForwardJumps (fsQ q) la)
      (hybHandlePostC (I := HybI I₀_hyb) ae G 1 1)
      (if isAuth then hybFinishAuthC (I := HybI I₀_hyb) (ae := ae) (G := G) (kPRG := 1) (kAEAD := 1)
        else hybFinishC (I := HybI I₀_hyb) ae G 1 1 la) := by
  have hL := fs2Kit_lift_twoStage_phases (idsOf idA idB) K sL qM sMac qMac hS hQ cI cP
    (hybChDoneC (I := HybI I₀_hyb) (lAeadR C clampedProtoSignalCodec ℓ encT (idsOf idA idB)) (lChainPRG C.F) 1 1)
    (hybResumeC (I₀ := I₀_hyb) (lAeadR C clampedProtoSignalCodec ℓ encT (idsOf idA idB)) (lChainPRG C.F) 1 1 maxForwardJumps (fsQ q) la)
    (hybHandlePostC (I := HybI I₀_hyb) (lAeadR C clampedProtoSignalCodec ℓ encT (idsOf idA idB)) (lChainPRG C.F) 1 1)
    (if isAuth then hybFinishAuthC (I := HybI I₀_hyb) (ae := lAeadR C clampedProtoSignalCodec ℓ encT (idsOf idA idB)) (G := lChainPRG C.F) (kPRG := 1) (kAEAD := 1)
      else hybFinishC (I := HybI I₀_hyb) (lAeadR C clampedProtoSignalCodec ℓ encT (idsOf idA idB)) (lChainPRG C.F) 1 1 la)
  obtain ⟨hI, hP, hC, hR, hO, hF⟩ := twoStageRed_mk_eq_phases hInst
  exact ⟨(congrArg K.liftC hI).trans hL.1, (congrArg K.liftC hP).trans hL.2.1,
    (congrArg K.liftC hC).trans hL.2.2.1, (congrArg K.liftC hR).trans hL.2.2.2.1,
    (congrArg K.liftC hO).trans hL.2.2.2.2.1, (congrArg K.liftC hF).trans hL.2.2.2.2.2⟩

private abbrev C2ShortAns (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ) :=
  ShortAnsAt (wireSpec (fsCoinPadIfaceR ℓ Pt C encT w hw0))
    (bPrim ∘ (WireIso.ofBij (fsCoinBijR ℓ Pt C encT w hw0)).toQ)

private abbrev Coin2QBound (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (qs : CoinPhaseQSpec)
    (p : RAMProgram numRegs) (fuel : ℕ) :=
  CoinPhaseQBound (sessPrimSpec ℓ Pt) w (fun pq => sessAllPrimCap ℓ pq.1) p fuel qs

private abbrev Coin2SpecAt (ℓ w n_red qep q : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (R : TwoStageRAMTransducer) :=
  SessCoin2Spec ℓ Pt (FsPubG Pt ℓ) (sessPubAnsCap ℓ q) (sessQueryMaxPub ℓ n_red)
    ((IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256))
    w n_red (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1))
    (sessPhaseTimePrg2 ℓ q (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1)) n_red)
    R (sessPubQPred ℓ n_red) (fun pq => sessAllPrimCap ℓ pq.1)

private theorem ts2_static_zRet [DecidableEq Pt]
    {C : Crypto} {encT : Pt → PublicKey} {hw0 : 0 < w}
    (K : Fs2LiftKit ℓ Pt C encT w hw0 n_red)
    {idOf : Party → IdentityKey} {I₀_hyb : Iface (HSig0 Pt ℓ) K.T}
    (MB : PureMacroBundle (HOps0 C ℓ encT idOf) (atomicFsOps ℓ Pt C encT) (HybI I₀_hyb) K.I₀)
    {Γ' t'} (e0 : Expr (HOps0 C ℓ encT idOf) Γ' t') (hno : noOpE e0 = true) :
    (K.liftC (compilePureComp MB (.ret e0))).queries (fun _ => 1) (fun _ => 0) = 0 := by
  dsimp only [Fs2LiftKit.liftC, compilePureComp, reSampC, liftC]
  rw [liftE_of_qFree _ _ _ _ _ (qFree_of_noOpE_pure MB K.tbl hno)]; rfl

private theorem coin2_dyn_costs_and_zeros [DecidableEq Pt] {m : ℕ}
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (hℓ : ℓ < 10 ^ 6)
    (hm_le : m ≤ 2 * (fsQ q + maxForwardJumps + 1)) (isAuth : Bool)
    (R_ext : C2ExtRed ℓ Pt C encT)
    (hEqExt : (if isAuth then dynFsPrgRedAuthExt (Pt := Pt) ℓ C encT (fsQ q) m
      else dynFsPrgRedZeroExt (Pt := Pt) ℓ C encT (fsQ q) m) = R_ext)
    (hNo : PhaseNoLIds R_ext) :
    let RL := C2RL C encT hw0 R_ext
    PhaseCost6 (fsQ q) 50 RL ∧ PhaseQ0 RL := by
  intro RL; let K := coinLiftKit ℓ Pt C encT w hw0 0; let idOf0 := idsOf defaultIdKey defaultIdKey
  have hStC := coin2_static_phase_costs (n_red := 0) (q := q) C encT idOf0 hw0 hℓ hm_le
  have hZRet := fun {Γ' t'} e0 hno =>
    ts2_static_zRet K (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf0) (Γ' := Γ') (t' := t') e0 hno
  have hZInit : (K.liftC (fsPrgRedZeroAtomic (Pt := Pt) C ℓ encT idOf0 (fsQ q) m).init).queries
      (fun _ => 1) (fun _ => 0) = 0 := by
    dsimp only [Fs2LiftKit.liftC, fsPrgRedZeroAtomic, compilePureTwoStageRed, prgRedZeroProg,
      initHSE, mkHS, compilePureComp, prgZeroMacroBundle, reSampC, liftC, noStbl, guardQ,
      qFree, ↓reduceIte, Comp.inlR, Comp.queries]; rfl
  have hZCh : (K.liftC (fsPrgRedZeroAtomic (Pt := Pt) C ℓ encT idOf0 (fsQ q) m).chDone).queries
      (fun _ => 1) (fun _ => 0) = 0 := hZRet _ rfl
  have hZPost : (K.liftC (fsPrgRedZeroAtomic (Pt := Pt) C ℓ encT idOf0 (fsQ q) m).handlePost).queries
      (fun _ => 1) (fun _ => 0) = 0 := hZRet _ rfl
  cases isAuth
  · simp only [Bool.false_eq_true, ↓reduceIte] at hEqExt
    have h := ts2_dyn_wrap_comb (qF := fsQ q) K R_ext (fsPrgRedZeroAtomic C ℓ encT idOf0 (fsQ q) m)
      (by rw [← hEqExt]; exact (dynFsPrgRedZeroExt_inst_fs ℓ C encT defaultIdKey defaultIdKey
        (fsQ q) m).trans (ite_pos_local ⟨hℓ, hm_le⟩ _ _))
      hNo hStC.1 ⟨hZInit, hZCh, hZPost, by
        dsimp only [fsPrgRedZeroAtomic, compilePureTwoStageRed, prgRedZeroProg, hybFinishC]
        cases isLookaheadHop m <;> exact hZRet _ rfl⟩
    exact ⟨h.1, h.2.1⟩
  · simp only [↓reduceIte] at hEqExt
    have h := ts2_dyn_wrap_comb (qF := fsQ q) K R_ext (fsPrgRedAuthAtomic C ℓ encT idOf0 (fsQ q) m)
      (by rw [← hEqExt]; exact (dynFsPrgRedAuthExt_inst_fs ℓ C encT defaultIdKey defaultIdKey
        (fsQ q) m).trans (ite_pos_local ⟨hℓ, hm_le⟩ _ _))
      hNo hStC.2 ⟨hZInit, hZCh, hZPost, hZRet _ rfl⟩
    exact ⟨h.1, h.2.1⟩

private theorem coin2_dummy_phase_eqs
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) :
    let R_ext : C2ExtRed ℓ Pt C encT :=
      dummyTwoStageRed .unit (.inl .none) .unit (.bool false)
    let RL := C2RL C encT hw0 R_ext
    (RL.init = .bind (.ret (.fst .v0)) (.bind (.ret (.snd .v1))
        (.bind (.ret (.pair .unit .unit))
          (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v2))))) ∧
     RL.handlePre = .bind (.ret (.snd .v0)) (.bind (.ret .v2) (.bind (.ret (.fst .v2))
        (.bind (.ret (.inl (.pair (.inl .none) .unit)))
          (.caseSum (.var .zero)
            (.ret (.inl (.pair (.fst .v0) (.pair (.snd .v0) .v4))))
            (.ret (.inr (.pair (.fst .v0)
              (.pair (.fst (.snd .v0)) (.pair (.snd (.snd .v0)) .v4))))))))) ∧
     RL.chDone = .bind (.ret (.snd .v0)) (.bind (.ret .v2)
        (.bind (.ret (.fst .v2)) (.ret .unit))) ∧
     RL.resume = .bind (.ret (.snd .v0)) (.bind (.ret .v3) (.bind (.ret .v3)
        (.bind (.ret (.fst .v3)) (.bind (.ret (.pair (.inl .none) .unit))
          (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v4))))))) ∧
     RL.handlePost = .bind (.ret (.snd .v0)) (.bind (.ret .v2) (.bind (.ret (.fst .v2))
        (.bind (.ret (.pair (.inl .none) .unit))
          (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v3)))))) ∧
     RL.finish = .bind (.ret (.snd .v0)) (.bind (.ret .v3) (.bind (.ret .v3)
        (.bind (.ret (.fst .v3)) (.ret (.bool false)))))) ∧
    PhaseQ0 RL ∧ PhaseCost6 (fsQ q) 50 RL := by
  intro R_ext RL
  let K := coinLiftKit ℓ Pt C encT w hw0 0
  have hPh := fs2Kit_elimDynRed2_phase_eqs K R_ext
  have hDR : ∀ {Γ' t'} (ex : Expr (atomicFsOps ℓ Pt C encT) Γ' t'),
      qFree (fsTblCoin ℓ Pt C encT) ex = true → K.liftC (.ret ex) = .ret ex := fun ex hq => by
    dsimp only [Fs2LiftKit.liftC, reSampC, liftC]; rw [liftE_of_qFree _ _ _ _ _ hq]; rfl
  have hEqs : RL.init = _ ∧ RL.handlePre = _ ∧ RL.chDone = _ ∧
      RL.resume = _ ∧ RL.handlePost = _ ∧ RL.finish = _ :=
    ⟨hPh.1.trans (by dsimp only [R_ext, dummyTwoStageRed, Expr.wkClosed, Expr.renameM, Comp.renameM, elimDynComp, elimDynExpr]; erw [hDR _ rfl]; rfl),
     hPh.2.1.trans (by dsimp only [R_ext, dummyTwoStageRed, Expr.wkClosed, Expr.renameM, Comp.renameM, elimDynComp, elimDynExpr]; erw [hDR _ rfl]; rfl),
     hPh.2.2.1.trans (by dsimp only [R_ext, dummyTwoStageRed, Expr.wkClosed, Expr.renameM, Comp.renameM, elimDynComp, elimDynExpr]; erw [hDR _ rfl]; rfl),
     hPh.2.2.2.1.trans (by dsimp only [R_ext, dummyTwoStageRed, Expr.wkClosed, Expr.renameM, Comp.renameM, elimDynComp, elimDynExpr]; erw [hDR _ rfl]; rfl),
     hPh.2.2.2.2.1.trans (by dsimp only [R_ext, dummyTwoStageRed, Expr.wkClosed, Expr.renameM, Comp.renameM, elimDynComp, elimDynExpr]; erw [hDR _ rfl]; rfl),
     hPh.2.2.2.2.2.trans (by dsimp only [R_ext, dummyTwoStageRed, Expr.wkClosed, Expr.renameM, Comp.renameM, elimDynComp, elimDynExpr]; erw [hDR _ rfl]; rfl)⟩
  refine ⟨hEqs, ?_, ?_⟩
  · dsimp only [PhaseQ0]; rw [hEqs.1, hEqs.2.2.1, hEqs.2.2.2.2.1, hEqs.2.2.2.2.2]; simp [Comp.queries]
  · have hE1 : ∀ {S : Sig} {O : Ops S} {Γ} {t1 t2 t3} (a : Var Γ (.prod t1 t2)) (b : Var Γ t3),
        (Expr.pair (O := O) (.fst (.var a)) (.pair (.snd (.var a)) (.var b))).cost = 7 := fun _ _ => rfl
    have hE2 : ∀ {S : Sig} {O : Ops S} {Γ} {t1 t2 t3 t4} (a : Var Γ (.prod t1 t2)) (b : Var Γ t3),
        (Expr.inl (O := O) (u := t4) (.pair (.fst (.var a)) (.pair (.snd (.var a)) (.var b)))).cost = 8 := fun _ _ => rfl
    have hE3 : ∀ {S : Sig} {O : Ops S} {Γ} {t1 t2 t3 t4 t5} (a : Var Γ (.prod t1 (.prod t2 t3))) (b : Var Γ t4),
        (Expr.inr (O := O) (t := t5) (.pair (.fst (.var a))
          (.pair (.fst (.snd (.var a))) (.pair (.snd (.snd (.var a))) (.var b))))).cost = 13 := fun _ _ => rfl
    dsimp only [PhaseCost6]; rw [hEqs.1, hEqs.2.1, hEqs.2.2.1, hEqs.2.2.2.1, hEqs.2.2.2.2.1, hEqs.2.2.2.2.2]
    simp only [Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4]; dsimp only [Comp.cost, Expr.cost]
    erw [hE1, hE2, hE3]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem coin2_base_certs [Inhabited Pt]
    (hp : Ts2Params ℓ w n_red qep q Pt) (C : Crypto) (encT : Pt → PublicKey) :
    let hw0 := pos_of_ramWordWindow hp.win
    let bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ := fun pq => sessAllPrimCap ℓ pq.1
    let A := fsCoinPadA ℓ Pt C encT w hw0 n_red
    ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) bPrim ∧
    (∀ g x y, g.isLeft = true → C2ShortAns C encT hw0 bPrim ⟨g, x⟩ y → A g x y) ∧
    SampCodeOK (O := atomicFsOps ℓ Pt C encT) w RAMMacros.none (aEnc ℓ Pt) A 35
      (fsCoinSampCode ℓ Pt C encT w hw0) ∧
    QueryCodeCanonOn (O := atomicFsOps ℓ Pt C encT) (C2ShortAns C encT hw0 bPrim)
      (fun _ _ => True) (coinQBufOK ℓ Pt) w (aEnc ℓ Pt) A 35 (fun g => g.isLeft = true)
      (fsCoinQC ℓ Pt C encT w hw0 n_red) ∧
    (∀ g, (fsCoinQC ℓ Pt C encT w hw0 n_red).rQ g ≤ 5) ∧
    (∀ idA idB (rc : BitVec 256 × BitVec 256), (BitCodec.encode ((idA, idB), rc)).length ≤ 4096 →
      ValFitsW w (aEnc ℓ Pt) (IdsT ℓ Pt) (idA, idB) ∧
      ValFitsW w (aEnc ℓ Pt) (.prod BV256 BV256) rc ∧
      ValFitsW w (aEnc ℓ Pt) (C2RIn ℓ Pt) ((idA, idB), rc) ∧
      BitCodec.encode ((idA, idB), rc) =
        layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (C2RIn ℓ Pt) (adm_noTbl _ rfl)) ((idA, idB), rc) ∧
      66 * (BitCodec.encode ((idA, idB), rc)).length + flatDesConst (C2RIn ℓ Pt) + w + 16 ≤ 2 ^ 20 - 4 ∧
      InOK w (fsHB ℓ n_red) (BitCodec.encode ((idA, idB), rc))) := by
  intro hw0 bPrim A
  obtain ⟨_, hPtEq⟩ := ptBitsOf_spec hp.ptF
  have hbMin : ∀ pq, 1024 ≤ bPrim pq := fun pq => sessAllPrimCap_ge_1024 ℓ pq.1
  have hbCap : ∀ o x, fsCov o = true → bPrim ⟨o, x⟩ ≤ fsPrimAnsCap ℓ n_red o :=
    fun o _ ho => sessAllPrimCap_le_fsPrimAnsCap ℓ n_red o ho
  refine ⟨shortAnsNonemptyAt_sessPrim_of_ge_1024
      (by obtain ⟨k, hk, h⟩ := hp.ptF; exact fun p => (h p).le.trans hk) hbMin,
    coinShortAns_to_fsCoinPadA (n_red := n_red) C encT hw0 hbCap,
    fsCoinSampCode_ok35 ℓ Pt C encT (qc := coinDomCodecR _ _ _ _ _ _)
      (ac := coinPairCodecR _ _ _ _ _ _) (M := RAMMacros.none) hp.win.1 A,
    fsCoinQC_canonOn (n := n_red) C encT hw0 hp.win.2 hp.law hPtEq
      (fits_fsPrimAnsCap hp.win hp.hℓ hp.hW) (C2ShortAns C encT hw0 bPrim),
    by rintro ((_ | ⟨_, hs⟩ | g₀) | _) <;>
        first | exact nomatch hs | exact nomatch g₀ | exact show 1 ≤ 5 by decide,
    fun idA idB rc hL => by
      have hrc : ValFitsW w (aEnc ℓ Pt) (.prod BV256 BV256) rc :=
        ⟨valFitsW_bv256 hp.win rc.1, valFitsW_bv256 hp.win rc.2⟩
      have hSp : (BitCodec.encode idA).length + (BitCodec.encode idB).length ≤
          (BitCodec.encode ((idA, idB), rc)).length := by
        have : BitCodec.encode ((idA, idB), rc) =
            (BitCodec.encode idA ++ BitCodec.encode idB) ++ BitCodec.encode rc := rfl
        rw [this, List.length_append, List.length_append]; omega
      have hV := ts2_val_rIn hp.win hp.hℓ hp.hW (.prod BV256 BV256) rfl
        (Nat.le_of_ble_eq_true rfl) idA idB rc hrc hL hSp rfl
      exact ⟨hV.1, hrc, hV.2⟩⟩

private theorem coin2_gen_ops_eq [DecidableEq Pt] {m : ℕ}
    (hp : Ts2Params ℓ w n_red qep q Pt) (C : Crypto) (encT : Pt → PublicKey) (isAuth : Bool)
    (R_ext : C2ExtRed ℓ Pt C encT)
    (hEqExt : (if isAuth then dynFsPrgRedAuthExt (Pt := Pt) ℓ C encT (fsQ q) m
      else dynFsPrgRedZeroExt (Pt := Pt) ℓ C encT (fsQ q) m) = R_ext) :
    let hw0 := pos_of_ramWordWindow hp.win
    let bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ := fun pq => sessAllPrimCap ℓ pq.1
    let I_coin := fsCoinPadIfaceR ℓ Pt C encT w hw0; let A := fsCoinPadA ℓ Pt C encT w hw0 n_red
    let E := T2E ℓ w Pt C encT; let EC := C2EC ℓ w n_red Pt C encT hw0
    let RL := C2RL C encT hw0 R_ext; let xM := fsOtherXMax ℓ n_red q
    ((if isAuth then (dynFsCompiledReds ℓ Pt C encT w hw0 n_red q).prgRedAuth m
      else (dynFsCompiledReds ℓ Pt C encT w hw0 n_red q).prgRedZero m) =
      Ts2CompiledAt (n_red := n_red) (q := q) hw0 (rIn := C2RIn ℓ Pt) rfl E EC RL xM xM xM xM xM xM) ∧
    RedGenOK2HTSum (C2ShortAns C encT hw0 bPrim) 35 w RAMMacros.none (aEnc ℓ Pt) A E EC RL ∧
    Red2Ops (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) RL ∧
    RedQueriesIn2 (fun g : I_coin.Tag => g.isLeft = true) RL := by
  intro hw0 bPrim I_coin A E EC RL xM
  obtain ⟨_, hPtEq⟩ := ptBitsOf_spec hp.ptF
  have hPA := coinShortAns_to_fsCoinPadA (n_red := n_red) C encT hw0
    (bPrim := bPrim) (fun o _ ho => sessAllPrimCap_le_fsPrimAnsCap ℓ n_red o ho)
  have hEq' : RL = C2RL C encT hw0 (if isAuth then dynFsPrgRedAuthExt (Pt := Pt) ℓ C encT (fsQ q) m
      else dynFsPrgRedZeroExt (Pt := Pt) ℓ C encT (fsQ q) m) := congrArg (C2RL C encT hw0) hEqExt.symm
  refine ⟨by rw [hEq']; cases isAuth <;> rfl, ?_, ?_, redQueriesIn2_liftRestRed2_isLeft _ _ _ _ _⟩
  · rw [hEq']; cases isAuth
    · simpa only [Bool.false_eq_true, ↓reduceIte, E, T2E, EC, C2EC, C2RL, dynFsCompileCodeInst] using
        dynPrgRedZero_genHTSum (q := q) C encT hw0 hp.win.1 hp.win.2 hp.law hPtEq
          (fits_fsPrimAnsCap hp.win hp.hℓ hp.hW) m _ (fun o x' y' h => hPA (.inl (.inl o)) x' y' rfl h)
    · simpa only [↓reduceIte, E, T2E, EC, C2EC, C2RL, dynFsCompileCodeInst] using
        dynPrgRedAuth_genHTSum (q := q) C encT hw0 hp.win.1 hp.win.2 hp.law hPtEq
          (fits_fsPrimAnsCap hp.win hp.hℓ hp.hW) m _ (fun o x' y' h => hPA (.inl (.inl o)) x' y' rfl h)
  · rw [hEq']; cases isAuth
    · exact dynFsPrgRedZeroR_ops (Pt := Pt) ℓ C encT hw0 (fsQ q) m
    · exact dynFsPrgRedAuthR_ops (Pt := Pt) ℓ C encT hw0 (fsQ q) m

private theorem coin2_closed_of_phases [Inhabited Pt] [DecidableEq Pt]
    (hp : Ts2Params ℓ w n_red qep q Pt) (C : Crypto) (encT : Pt → PublicKey) (isAuth : Bool)
    {m : ℕ} (hm : m < 2 * (fsQ q + maxForwardJumps + 2))
    (σ₀ : Ty (atomicSig ℓ Pt))
    (P : Ts2PhasesOf (C := C) (encT := encT) (coinOnlyBaseIface ℓ Pt) (.prod BV256 BV256) σ₀)
    (hEqExt : (if isAuth then dynFsPrgRedAuthExt (Pt := Pt) ℓ C encT (fsQ q) m
      else dynFsPrgRedZeroExt (Pt := Pt) ℓ C encT (fsQ q) m) = P.toRed)
    (xI xP xR : ℕ) (hxI : xI ≤ fsOtherXMax ℓ 0 q) (hxP : xP ≤ coinXP_tight ℓ n_red q)
    (hxR : xR ≤ fsOtherXMax ℓ 0 q)
    (hDynC : PhaseCost6 (fsQ q) 50 (C2RL C encT (pos_of_ramWordWindow hp.win) P.toRed))
    (hZ1 : PhaseQ0 (C2RL C encT (pos_of_ramWordWindow hp.win) P.toRed))
    (R1 R2 : (IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256) → ℕ → σ₀.denote → Prop)
    (RP : (IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256) → (FsPubG Pt ℓ).Domain → Unit → σ₀.denote → Prop)
    (RF : (IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256) → σ₀.denote → Prop)
    (hR1_fin : ∀ x k s, R1 x k s → RF x s) (hR2_fin : ∀ x k s, R2 x k s → RF x s)
    (hStep :
      let hw0 := pos_of_ramWordWindow hp.win; let RL := C2RL C encT hw0 P.toRed
      ∀ (idA idB : IdentityKey) (rc : BitVec 256 × BitVec 256),
        ValFitsW w (aEnc ℓ Pt) (IdsT ℓ Pt) (idA, idB) → ValFitsW w (aEnc ℓ Pt) (.prod BV256 BV256) rc →
        Ts2Step6Prop (w := w) (n_red := n_red) (q := q) (fsCoinPadIfaceR ℓ Pt C encT w hw0) (fsCoinPadA ℓ Pt C encT w hw0 n_red)
          (fun _ _ => True) (T2E ℓ w Pt C encT) (C2EC ℓ w n_red Pt C encT hw0)
          ⟨RL.init, RL.handlePre, RL.chDone, RL.resume, RL.handlePost, RL.finish⟩
          xI xP xR R1 R2 RP RF idA idB rc) :
    Coin2SpecAt ℓ w n_red qep q Pt
      (if isAuth then (dynFsCompiledReds ℓ Pt C encT w (pos_of_ramWordWindow hp.win) n_red q).prgRedAuth m
       else (dynFsCompiledReds ℓ Pt C encT w (pos_of_ramWordWindow hp.win) n_red q).prgRedZero m) := by
  let hw0 := pos_of_ramWordWindow hp.win; let bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ := fun pq => sessAllPrimCap ℓ pq.1
  let I_coin := fsCoinPadIfaceR ℓ Pt C encT w hw0; let A := fsCoinPadA ℓ Pt C encT w hw0 n_red
  let e := WireIso.ofBij (fsCoinBijR ℓ Pt C encT w hw0); let E := T2E ℓ w Pt C encT
  let EC := C2EC ℓ w n_red Pt C encT hw0; let K := coinLiftKit ℓ Pt C encT w hw0 n_red
  let RL := C2RL C encT hw0 P.toRed; let qF := fsQ q; let xM := fsOtherXMax ℓ n_red q
  let L : Ts2Lifted (C := C) (encT := encT) I_coin (.prod BV256 BV256) σ₀ :=
    ⟨RL.init, RL.handlePre, RL.chDone, RL.resume, RL.handlePost, RL.finish⟩
  have hbCap : ∀ o x, fsCov o = true → bPrim ⟨o, x⟩ ≤ fsPrimAnsCap ℓ n_red o :=
    fun o _ ho => sessAllPrimCap_le_fsPrimAnsCap ℓ n_red o ho
  obtain ⟨hNE, hPA, hscOK, hqcC, hqcR, hValIn⟩ := coin2_base_certs hp C encT
  have hStat := dynFsCompiledReds_static C encT w hw0 n_red qep q hp.win hp.hℓ hp.hW (ptBitsOf_le_of_fixed hp.ptF)
  obtain ⟨hR_eq, hGen, hOps, hU⟩ := coin2_gen_ops_eq hp C encT isAuth P.toRed hEqExt
  have hStr : ExtTs2Structural P.toRed := hEqExt ▸ extCoin2Structural_prgRed C encT qF m isAuth
  have hLay := layoutOK_of_extTs2Structural hp.win.1 K _ _ rfl (fun _ => show 1 ≤ 5 by decide) hqcR P.toRed hStr
  have hBud := ts2_q_and_delta_budgets (n_red := n_red) (qep := qep) (q := q)
    (xI := xI) (xP := xP) (xR := xR) hw0 hp.hℓ (C2RIn ℓ Pt) (adm_noTbl _ rfl) hDynC
    ((comp_queries_one_le_cost RL.handlePre).trans hDynC.2.1)
    ((comp_queries_one_le_cost RL.resume).trans hDynC.2.2.2.1) hxI hxP hxR
  have hRC := nativeRC2_compilePhase_and_fuel (w := w) E EC RL
    (fsRatchetCCI ℓ Pt (C2RIn ℓ Pt) (adm_noTbl _ rfl) w hw0) (fsRatchetCCP ℓ Pt w hw0 n_red q)
    (fsRatchetCCC ℓ Pt w hw0) (fsRatchetCCR ℓ Pt w hw0 q) (fsRatchetCCO ℓ Pt w hw0 n_red q) (fsRatchetCCF ℓ Pt w hw0)
    (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst xI xP 0 xR 0 0 xM xM xM xM xM xM
    (hxI.trans (by dsimp only [xM, fsOtherXMax]; omega))
    (hxP.trans (by dsimp only [xM, coinXP_tight, fsOtherXMax, sessQueryMaxPub]; omega)) (Nat.zero_le _)
    (hxR.trans (by dsimp only [xM, fsOtherXMax]; omega)) (Nat.zero_le _) (Nat.zero_le _)
  have hFuel := ts2_fuel_tot_prg2 (qep := qep) (q := q) hRC.2.2 hDynC hxI hxP hxR
  let Q_zero : CoinPhaseQSpec := ⟨0, 512, 0⟩
  let Q_pre : CoinPhaseQSpec := ⟨RL.handlePre.queries (fun _ => 1) (fun _ => 0), 512, xP / 1024⟩
  let Q_res : CoinPhaseQSpec := if qF = 0 then ⟨0, 512, 0⟩ else ⟨RL.resume.queries (fun _ => 1) (fun _ => 0), 512, xR / 1024⟩
  let R_t := Ts2CompiledAt (n_red := n_red) (q := q) hw0 (rIn := C2RIn ℓ Pt) rfl E EC L.toRed xI xP 0 xR 0 0
  have hX := fun {Γ' t'} (c : Comp (atomicFsOps ℓ Pt C encT) I_coin Γ' t') => compXBSum_exactXSum K.hfin E EC c
  have hCan := fun {Γ' t'} (c : Comp (atomicFsOps ℓ Pt C encT) I_coin Γ' t') hO hUc =>
    compileComp_fsEMF_canonSum hp.win.1 hp.win.2 _ _ hscOK hqcC (hX c) hO hUc
  have hMkQB0 : ∀ {Γ' t' β} (p : RAMProgram numRegs) (fuel : ℕ) (snap : RAMSnapshot numRegs) (bs : List Bool)
      (cm : Comp (atomicFsOps ℓ Pt C encT) I_coin Γ' t') (ρ : Env Γ') (mO : _ → β) (Rel : _ → β → Prop),
      QueriesIn (fun g : I_coin.Tag => g.isLeft = true) cm → cm.queries (fun _ => 1) (fun _ => 0) = 0 →
      PhaseOKG w RAMMacros.none (aEnc ℓ Pt) A p fuel snap bs cm ρ mO Rel →
      Coin2QBound ℓ w Pt Q_zero p fuel snap bs := fun p f sn bs cm ρ mO Rel hUc hZ hOK => by
    have hW1 := hZ ▸ wCost_wireEval_queries_tag A (fun _ => 1) cm ρ
    exact coin2_mkQBound (n_red := n_red) C encT hw0 bPrim hbCap p f sn bs cm ρ mO Rel Q_zero rfl hUc hOK
      hW1 (wCost_zero_of_one_zero _ _ hW1)
  have hMkQBx : ∀ {Γ' t' β} (p : RAMProgram numRegs) (fuel : ℕ) (snap : RAMSnapshot numRegs) (bs : List Bool)
      (cm : Comp (atomicFsOps ℓ Pt C encT) I_coin Γ' t') (ρ : Env Γ') (mO : _ → β) (Rel : _ → β → Prop) (xB : ℕ),
      QueriesIn (fun g : I_coin.Tag => g.isLeft = true) cm → exactXSum A E EC cm ρ ≤ xB →
      PhaseOKG w RAMMacros.none (aEnc ℓ Pt) A p fuel snap bs cm ρ mO Rel →
      Coin2QBound ℓ w Pt ⟨cm.queries (fun _ => 1) (fun _ => 0), 512, xB / 1024⟩ p fuel snap bs :=
    fun p f sn bs cm ρ mO Rel xB hUc hLe hOK =>
      coin2_mkQBound (n_red := n_red) C encT hw0 bPrim hbCap p f sn bs cm ρ mO Rel _ rfl hUc hOK
        (wCost_wireEval_queries_tag A (fun _ => 1) cm ρ)
        (wCost_mono (wCost_of_compXBSum_div (I := I_coin) (A := A) (E := E)
          (sc := fsCoinSampCode ℓ Pt C encT w hw0) (qc := fsCoinQC ℓ Pt C encT w hw0 n_red)
          (mc := concreteCompMapCfmCode) (Uq := fun g => g.isLeft = true)
          (wt := fun qy => primCallWords w bPrim (e.toQ qy) - 512) (by decide : 0 < 1024)
          (mul_1024_wtExtra_le_fsCoinQC_XQ C encT hw0 hp.win.1 hbCap) (hX cm) hUc ρ) (Nat.div_le_div_right hLe))
  obtain ⟨InvPre, InvPost, InvFin, hEx⟩ := ts2_exec_6phases hp.win hp.ptF hp.hℓ hp.hW C encT (sessPrimSpec ℓ Pt)
    e bPrim A (fun _ _ => True) (coinQBufOK ℓ Pt) E EC (rIn0 := .prod BV256 BV256) rfl rfl σ₀ L
    xI xP xR 0 Q_pre.qPrim Q_res.qPrim 0 0 0
    (Coin2QBound ℓ w Pt Q_zero) (Coin2QBound ℓ w Pt Q_pre) (Coin2QBound ℓ w Pt Q_res)
    (Coin2QBound ℓ w Pt Q_zero) (Coin2QBound ℓ w Pt Q_zero) (Coin2QBound ℓ w Pt Q_zero)
    R1 R2 RP RF hR1_fin hR2_fin hNE (fun g => g.isLeft) hPA hU
    ⟨hZ1.1.le, le_rfl, hZ1.2.1.le, fun hne => by dsimp only [Q_res]; rw [ite_neg_local hne]; exact le_rfl,
     hZ1.2.2.1.le, hZ1.2.2.2.le⟩ hLay hBud.2.2
    ⟨hGen.init (hX RL.init), hGen.handlePre (hX RL.handlePre), hGen.chDone (hX RL.chDone),
     hGen.resume (hX RL.resume), hGen.handlePost (hX RL.handlePost), hGen.finish (hX RL.finish)⟩
    ⟨hCan RL.init hOps.1 hU.init, hCan RL.handlePre hOps.2.1 hU.handlePre, hCan RL.chDone hOps.2.2.1 hU.chDone,
     hCan RL.resume hOps.2.2.2.1 hU.resume, hCan RL.handlePost hOps.2.2.2.2.1 hU.handlePost,
     hCan RL.finish hOps.2.2.2.2.2 hU.finish⟩
    ⟨fun p f sn bs ρ mO Rel _ hOK => hMkQB0 p f sn bs RL.init ρ mO Rel hU.init hZ1.1 hOK,
     fun p f sn bs ρ mO Rel hLe hOK => hMkQBx p f sn bs RL.handlePre ρ mO Rel xP hU.handlePre hLe hOK,
     fun hne => fun p f sn bs ρ mO Rel hLe hOK => by
       have hQr : Q_res = ⟨RL.resume.queries (fun _ => 1) (fun _ => 0), 512, xR / 1024⟩ := ite_neg_local hne _ _
       dsimp only [Coin2QBound]; rw [hQr]; exact hMkQBx p f sn bs RL.resume ρ mO Rel xR hU.resume hLe hOK,
     fun p f sn bs ρ mO Rel _ hOK => hMkQB0 p f sn bs RL.handlePost ρ mO Rel hU.handlePost hZ1.2.2.1 hOK,
     fun p f sn bs ρ mO Rel _ hOK => hMkQB0 p f sn bs RL.chDone ρ mO Rel hU.chDone hZ1.2.1 hOK,
     fun p f sn bs ρ mO Rel _ hOK => hMkQB0 p f sn bs RL.finish ρ mO Rel hU.finish hZ1.2.2.2 hOK⟩
    (fun idA idB rc hx_len => let ⟨hvIds, hrc, hVal⟩ := hValIn idA idB rc hx_len; ⟨hVal, hStep idA idB rc hvIds hrc⟩)
  refine
    { hr_lo := by cases isAuth <;> (change 6 ≤ 16; decide)
      hr_hi := by cases isAuth <;> (change 16 ≤ 256; decide)
      hProgBits := by cases isAuth <;> [exact (hStat.2.1 m hm).1; exact (hStat.2.2.2.2.2.2.2.1 m hm).1]
      hProgLen := by cases isAuth <;> [exact (hStat.2.1 m hm).2; exact (hStat.2.2.2.2.2.2.2.1 m hm).2]
      hPhases := ?_ }
  rw [hR_eq]; dsimp only [Ts2CompiledAt]
  rw [compileRed2B_nativeRC2_eq_mk w E EC RL _ _ _ _ _ _ (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst
    xM xM xM xM xM xM xI xP 0 xR 0 0]
  exact ⟨R_t.tInit, R_t.tPre, R_t.tRes, R_t.tPost, R_t.tCD, R_t.tFin,
    Q_zero, Q_pre, Q_res, Q_zero, Q_zero, Q_zero, InvPre, InvPost, InvFin,
    hRC.2.1.1, fun gq _ _ => hRC.2.1.2.1 gq, hRC.2.1.2.2.1,
    fun gq _ _ => hRC.2.1.2.2.2.1 gq, hRC.2.1.2.2.2.2.1, hRC.2.1.2.2.2.2.2,
    hFuel, by dsimp only [Q_zero, Q_pre, Q_res, qF]; split_ifs with h0; simp [h0]; simpa [h0] using hBud.1,
    le_rfl, le_rfl, by dsimp only [Q_res]; split_ifs <;> exact le_rfl, le_rfl, le_rfl, le_rfl,
    by dsimp only [Q_zero, Q_pre, Q_res, qF]; split_ifs with h0; simp [h0]; simpa [h0] using hBud.2.1, hEx⟩

private theorem coin2_closed_dummy [Inhabited Pt] [DecidableEq Pt]
    (hp : Ts2Params ℓ w n_red qep q Pt) (C : Crypto) (encT : Pt → PublicKey) (isAuth : Bool)
    {m : ℕ} (hm : m < 2 * (fsQ q + maxForwardJumps + 2))
    (hm_gt : ¬ m ≤ 2 * (fsQ q + maxForwardJumps + 1)) :
    Coin2SpecAt ℓ w n_red qep q Pt
      (if isAuth then (dynFsCompiledReds ℓ Pt C encT w (pos_of_ramWordWindow hp.win) n_red q).prgRedAuth m
       else (dynFsCompiledReds ℓ Pt C encT w (pos_of_ramWordWindow hp.win) n_red q).prgRedZero m) := by
  let hw0 := pos_of_ramWordWindow hp.win; let I_coin := fsCoinPadIfaceR ℓ Pt C encT w hw0
  let A := fsCoinPadA ℓ Pt C encT w hw0 n_red; let E := T2E ℓ w Pt C encT; let EC := C2EC ℓ w n_red Pt C encT hw0
  let R_d : C2ExtRed ℓ Pt C encT := dummyTwoStageRed .unit (.inl .none) .unit (.bool false)
  let P_d : Ts2PhasesOf (C := C) (encT := encT) (coinOnlyBaseIface ℓ Pt) (.prod BV256 BV256) .unit :=
    ⟨R_d.init, R_d.handlePre, R_d.chDone, R_d.resume, R_d.handlePost, R_d.finish⟩
  have hEqExt : (if isAuth then dynFsPrgRedAuthExt (Pt := Pt) ℓ C encT (fsQ q) m
      else dynFsPrgRedZeroExt (Pt := Pt) ℓ C encT (fsQ q) m) = P_d.toRed := by
    cases isAuth <;> (simp only [Bool.false_eq_true, ↓reduceIte, P_d, R_d]; exact ite_neg_local (fun hc => hm_gt hc.2) _ _)
  have hWireTr : ∀ {Γ' t'} (cm : Comp (atomicFsOps ℓ Pt C encT) I_coin Γ' t') (ρ : Env Γ'),
      WireQDom I_coin A (fun _ _ => True) (wireEval cm ρ) := fun cm ρ =>
    wireQDom_of_compQFit _ cm ρ (compQFit_of_queriesIn _ cm ρ (queriesIn_true cm))
  obtain ⟨⟨hI, hP, hC, _, hO, hF⟩, hQ0, hDynC⟩ := coin2_dummy_phase_eqs (ℓ := ℓ) (Pt := Pt) (q := q) C encT hw0
  have hEqD : (C2RL C encT hw0 P_d.toRed).init = _ ∧ (C2RL C encT hw0 P_d.toRed).handlePre = _ ∧
      (C2RL C encT hw0 P_d.toRed).chDone = _ ∧ (C2RL C encT hw0 P_d.toRed).handlePost = _ ∧
      (C2RL C encT hw0 P_d.toRed).finish = _ := ⟨hI, hP, hC, hO, hF⟩
  dsimp only [C2RL, fsLiftCoin2R, liftRestRed2] at hEqD
  exact coin2_closed_of_phases hp C encT isAuth hm .unit P_d hEqExt
    0 0 0 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) hDynC hQ0
    (fun _ _ _ => True) (fun _ _ _ => True) (fun _ _ _ _ => False) (fun _ _ => True)
    (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) (fun idA idB rc hvIds hrc => by
      dsimp only [Ts2Step6Prop]
      refine ⟨?_, ?_, fun _ _ _ _ _ h => False.elim h, ?_, ?_, ?_⟩
      · have hw := wrap2_init (w := w) (A := A) (E := E) (EC := EC) (inTy := .prod BV256 BV256)
          (stTy := .unit) (.ret (.pair .unit .unit)) idA idB rc hvIds hrc ⟨trivial, trivial⟩
        rw [hEqD.1]; exact ⟨hw.1, hw.2.1.le, hWireTr _ _, fun z hz => by
          obtain ⟨v, hv, rfl⟩ := hw.2.2 z hz; rw [mem_gsupp_pure hv]; exact ⟨(), rfl, trivial⟩⟩
      · intro _ _ gq _ _ htQ
        have hw := wrap2_handlePre (w := w) (A := A) (E := E) (EC := EC) (stTy := .unit)
          (.ret (.inl (.pair (.inl .none) .unit))) idA idB () _ hvIds trivial
          (valFitsW_qenc_of_pubQIn hp.win hp.hℓ hp.hW (sessPubQPred_to_pubQIn hp.win htQ)) ⟨trivial, trivial⟩
        rw [hEqD.2.1]; exact ⟨hw.1, hw.2.1.le, hWireTr _ _,
          fun r sd' hz => by
            obtain ⟨s', rfl, hv⟩ := hw.2.2.1 r sd' hz
            have hr : r = .inl none := congrArg Prod.fst (Sum.inl.inj (mem_gsupp_pure hv))
            exact ⟨Or.inl hr, by rw [hr]; trivial, s', rfl, trivial⟩,
          fun c pv sd' hz => by obtain ⟨_, _, hv⟩ := hw.2.2.2 c pv sd' hz; exact nomatch mem_gsupp_pure hv⟩
      · intro _ _ gq _ _ htQ
        have hw := wrap2_handlePost (w := w) (A := A) (E := E) (EC := EC) (stTy := .unit)
          (.ret (.pair (.inl .none) .unit)) idA idB () _ hvIds trivial
          (valFitsW_qenc_of_pubQIn hp.win hp.hℓ hp.hW (sessPubQPred_to_pubQIn hp.win htQ)) ⟨trivial, trivial⟩
        rw [hEqD.2.2.2.1]; exact ⟨hw.1, hw.2.1.le, hWireTr _ _, fun z hz => by
          obtain ⟨v, hv, rfl⟩ := hw.2.2 z hz; rw [mem_gsupp_pure hv]; exact ⟨rfl, (), rfl, trivial⟩⟩
      · intro _ _ b _ _
        have hw := wrap2_chDone (w := w) (A := A) (E := E) (EC := EC) (stTy := .unit)
          (.ret .unit) idA idB () b hvIds trivial trivial
        rw [hEqD.2.2.1]; exact ⟨hw.1, hw.2.le, hWireTr _ _⟩
      · intro _ b _
        have hw := wrap2_finish (w := w) (A := A) (E := E) (EC := EC) (stTy := .unit)
          (.ret (.bool false)) idA idB () b hvIds trivial trivial
        rw [hEqD.2.2.2.2]; exact ⟨hw.1, hw.2.le, hWireTr _ _⟩)

private abbrev coin2_cPre [DecidableEq Pt] (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (m : ℕ) :=
  hybHandlePreC (I₀ := C2I0 ℓ Pt C encT) (lAeadR C clampedProtoSignalCodec ℓ encT idOf)
    (lChainPRG C.F) 1 1 maxForwardJumps (fsQ q) (m / 2) 0 (isLookaheadHop m)
    (fun ia => Comp.sample (O := HOps0 C ℓ encT idOf) (I := C2I ℓ Pt C encT)
      (Sum.inl (Sum.inr ()) : (Empty ⊕ Unit) ⊕ UniformSamplerTag Bool) ia) none none

private theorem coin2_handlePre_exactXSum_le [DecidableEq Pt]
    (hWin : RAMWordWindow w) (hPtF : PtFixed Pt)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey)
    {m : ℕ} (hm_le : m ≤ 2 * (fsQ q + maxForwardJumps + 1)) :
    let hw0 := pos_of_ramWordWindow hWin; let K := coinLiftKit ℓ Pt C encT w hw0 n_red
    let idOf := idsOf idA idB
    let sL := prgSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let qM := prgQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let MB := mkHybMacroBundle C encT idOf K (C2I0 ℓ Pt C encT) sL qM
    ∀ k t s, sessPubQPred ℓ n_red t → k < fsQ q →
      HybReach1 ℓ w maxForwardJumps (fsQ q) Pt (k + 1) s →
      exactXSum K.A (T2E ℓ w Pt C encT) K.EC
        (K.liftC (compilePureComp MB (coin2_cPre (q := q) C encT idOf m)))
        (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)) ≤ coinXP_tight ℓ n_red q := by
  intro hw0 K idOf sL qM MB k t s htQ hk hs
  let qF := fsQ q; let xP_t := coinXP_tight ℓ n_red q
  have hmfj : maxForwardJumps = 25000 := rfl
  have hqR32 : qF < 2 ^ 32 := lt_trans (fsQ_lt_pow31 hq32).1 (by decide)
  have hm60 : m / 2 < 2 ^ 60 := by dsimp only [qF] at hqR32; omega
  have ht := sessPubQPred_to_pubQIn hWin htQ
  have hq0 := valFitsW_qenc_of_pubQIn hWin hℓ hW ht
  have hOKx := fun {Δ' u' P' Q' B'} c (hok : hybCompOK idOf K sL qM P' c Q' B') ρ hP hρ =>
    fs2Kit_hyb_hOK_le idOf hWin K sL qM (prgSampOps hw0) (prgQueryOps hw0) (Δ := Δ') (u := u') c hok ρ hP hρ
  exact hyb_static_handlePre_exactXSum_le hWin C encT idOf hPtF hℓ hq32 hW K sL qM
    (prgSampOps hw0) (prgQueryOps hw0) (m / 2) 0 (isLookaheadHop m) hm60
    (fun ia => Comp.sample (O := HOps0 C ℓ encT idOf) (I := C2I ℓ Pt C encT)
      (Sum.inl (Sum.inr ()) : (Empty ⊕ Unit) ⊕ UniformSamplerTag Bool) ia) none none
    (fun ia hno P hia => coinSampleIdeal_sum idOf hw0 hWin hPtF hℓ hW ia hno P hia)
    (fun _ h => by cases h) xP_t (by dsimp only [xP_t, coinXP_tight]; omega) k t s htQ hk hs
    (fun a c hEq => by
      subst hEq; have hq := pubQIn_deliver ht
      exact (hOKx _ (deliverBody_ok (qep := qep) (q := q) idOf K sL qM hWin hPtF hℓ hW
        maxForwardJumps qF (qF - (k + 1)) (m / 2) 0 (isLookaheadHop m) le_rfl (by omega)
        hqR32 hm60 (by decide) none (fun _ h => by cases h)
        (Γ := [HDlQ, HR4, HR3, HR2, HR1, stTy, ratchetQ]))
        (.cons ((@fig8PubAdV ℓ Pt a, @lctV ℓ Pt c), s) (dlEnv a c s))
        ⟨hq.1, by change (BitCodec.encode (fig8PubAdOfV (fig8PubAdV a))).length ≤ _; have := hq.2.2.1; omega,
          by change 9 * (lctV c).2.1.1.length + 1 ≤ _; have := hq.2.2.1; omega, hs.2.1, hs.2.2⟩
        ⟨⟨hq0, hs.1⟩, hq0, hq0, hq0, hq0, hq0, hs.1, hq0, trivial⟩).trans
        (by clear * - hℓ; dsimp only [xP_t, qF, coinXP_tight, sessQueryMaxPub,
              Computational.Proofs.WordRAM.Session.LinkSlices.sessQueryMaxPub]; omega))
    (fun a c hEq => by
      subst hEq; have hq := pubQIn_inject ht
      exact (hOKx _ (injectBody_ok (qep := qep) (q := q) idOf K sL qM hWin hPtF hℓ hW
        maxForwardJumps qF (qF - (k + 1)) (m / 2) 0 (isLookaheadHop m) le_rfl (by omega)
        hqR32 hm60 (by decide) none (fun _ h => by cases h)
        (Γ := [HDlQ, HR4, HR3, HR2, HR1, stTy, ratchetQ]))
        (.cons ((@fig8PubAdV ℓ Pt a, @lctV ℓ Pt c), s) (ijEnv a c s))
        ⟨hq.1, by change (BitCodec.encode (fig8PubAdOfV (fig8PubAdV a))).length ≤ _; have := hq.2.2.1; omega,
          by change 9 * (lctV c).2.1.1.length + 1 ≤ _; have := hq.2.2.1; omega, hs.2.1, hs.2.2⟩
        ⟨⟨hq0, hs.1⟩, hq0, hq0, hq0, hq0, hq0, hs.1, hq0, trivial⟩).trans
        (by clear * - hℓ; dsimp only [xP_t, qF, coinXP_tight, sessQueryMaxPub,
              Computational.Proofs.WordRAM.Session.LinkSlices.sessQueryMaxPub]; omega))

private theorem coin2_hStEq [DecidableEq Pt]
    (hw0 : 0 < w) (hℓ : ℓ < 10 ^ 6) (C : Crypto) (encT : Pt → PublicKey) (isAuth : Bool)
    {m : ℕ} (hm_le : m ≤ 2 * (fsQ q + maxForwardJumps + 1))
    (P : Ts2Phases (C := C) (encT := encT) (coinOnlyBaseIface ℓ Pt) (.prod BV256 BV256))
    (hEqExt : (if isAuth then dynFsPrgRedAuthExt (Pt := Pt) ℓ C encT (fsQ q) m
        else dynFsPrgRedZeroExt (Pt := Pt) ℓ C encT (fsQ q) m) = P.toRed)
    (idA idB : IdentityKey) :
    let K := coinLiftKit ℓ Pt C encT w hw0 n_red; let idOf := idsOf idA idB
    let ae := lAeadR C clampedProtoSignalCodec ℓ encT idOf; let G := lChainPRG C.F
    let P0 := prgRedZeroProg ae G 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1 (fsQ q) maxForwardJumps m
    Ts2StEq6 K (rInH := .prod (.base FSort.ss) (.base FSort.rs)) idA idB P
      (prgSampL (n := n_red) hw0) (prgQueryM (n := n_red) hw0)
      P0.init (coin2_cPre (q := q) C encT idOf m) (hybChDoneC (I := C2I ℓ Pt C encT) ae G 1 1)
      (hybResumeC (I₀ := C2I0 ℓ Pt C encT) ae G 1 1 maxForwardJumps (fsQ q) (isLookaheadHop m))
      (hybHandlePostC (I := C2I ℓ Pt C encT) ae G 1 1)
      (if isAuth then hybFinishAuthC (I := C2I ℓ Pt C encT) (ae := ae) (G := G) (kPRG := 1) (kAEAD := 1)
        else hybFinishC (I := C2I ℓ Pt C encT) ae G 1 1 (isLookaheadHop m)) := by
  intro K idOf ae G P0
  exact ts2_hStEq_of K (rInH := .prod (.base FSort.ss) (.base FSort.rs)) idA idB isAuth (isLookaheadHop m) P
    (prgSampL (n := n_red) hw0) (prgQueryM (n := n_red) hw0)
    (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf).queryMacro
    (fun s => by rcases s with (e | ⟨⟩) | (_ | _ | (_ | _)) <;> first | exact nomatch e | rfl) (fun g => nomatch g)
    P0.init (coin2_cPre (q := q) C encT idOf m)
    (by
      cases isAuth <;> simp only [Bool.false_eq_true, ↓reduceIte] at hEqExt ⊢
      · exact (congrArg (instDynRed2 (pureOpLiftFs ℓ Pt C encT) idA idB) hEqExt.symm).trans
          ((dynFsPrgRedZeroExt_inst_fs ℓ C encT idA idB (fsQ q) m).trans (ite_pos_local (And.intro hℓ hm_le) _ _))
      · exact (congrArg (instDynRed2 (pureOpLiftFs ℓ Pt C encT) idA idB) hEqExt.symm).trans
          ((dynFsPrgRedAuthExt_inst_fs ℓ C encT idA idB (fsQ q) m).trans (ite_pos_local (And.intro hℓ hm_le) _ _)))

private theorem coin2_init_ok [DecidableEq Pt]
    (hWin : RAMWordWindow w) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (C : Crypto) (encT : Pt → PublicKey) {m : ℕ} (hm_le : m ≤ 2 * (fsQ q + maxForwardJumps + 1))
    (idA idB : IdentityKey) (rc : BitVec 256 × BitVec 256) :
    let hw0 := pos_of_ramWordWindow hWin; let K := coinLiftKit ℓ Pt C encT w hw0 n_red
    let idOf := idsOf idA idB; let ae := lAeadR C clampedProtoSignalCodec ℓ encT idOf
    let G := lChainPRG C.F
    let sL := prgSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let qM := prgQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let P0 := prgRedZeroProg ae G 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1 (fsQ q) maxForwardJumps m
    hybCompOK (Γ := [.prod (.base FSort.ss) (.base FSort.rs)]) idOf K sL qM
      (fun ρ => ρ = .cons rc .nil) P0.init
      (fun _ y => HybHsOK ℓ maxForwardJumps (fsQ q) 0 y.2.1 ∧ HybSlotOK y.2.2) (fsOtherXMax ℓ 0 q) := by
  intro hw0 K idOf ae G sL qM P0
  have hmfj : maxForwardJumps = 25000 := rfl
  have hqR32 : fsQ q < 2 ^ 32 := lt_trans (fsQ_lt_pow31 hq32).1 (by decide)
  have hm60 : m / 2 < 2 ^ 60 := by omega
  have hFit0 : Fits w 0 := fits_of_lt_2pow64 hWin (by decide)
  have hFitJ : Fits w (m / 2) := fits_of_lt_2pow64 hWin (by omega)
  exact hybCompOK.weaken_B (liftC_bind_hyb_ok idOf K sL qM (Qa := fun _ _ => True)
    (liftC_sampleBool_hyb_ok idOf K sL qM _)
    (liftC_ret_noOpE_hyb_ok idOf K sL qM
      (e := .pair .unit (.pair (initHSE .v0) (.inr (.inr (.pair (.nat (m / 2)) .v1))))) rfl
      (fun _ _ _ => ⟨trivial, ⟨⟨⟨⟨⟨trivial, hFit0⟩, ⟨trivial, hFit0⟩⟩,
        ⟨trivial, ⟨trivial, trivial⟩⟩⟩, ⟨⟨trivial, trivial⟩,
        ⟨⟨hFit0, trivial⟩, ⟨trivial, trivial⟩⟩⟩⟩, ⟨hFitJ, trivial⟩⟩⟩)
      (fun ρ1 _ _ => by
        cases ρ1 with | cons b ρ0 => cases ρ0 with | cons mt _ =>
          dsimp only [HybHsOK, HybSlotOK, initHSE, mkHS, Expr.v0, Expr.v1,
            compilePureExpr, mkHybMacroBundle, Expr.eval, mapPureVar, Env.get]
          refine ⟨⟨le_rfl, (fun _ h => by cases h), le_rfl, le_rfl,
            (fun _ h => by cases h), le_rfl, (fun _ h => by cases h), le_rfl,
            (fun _ h => Bool.noConfusion h)⟩,
            fun pm hpm => by injection hpm with h1; injection h1 with h2; subst h2; exact hm60⟩)))
    (by dsimp only [fsOtherXMax]; omega)

private theorem coin2_active_steps [DecidableEq Pt]
    (hWin : RAMWordWindow w) (hPtF : PtFixed Pt)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey) (isAuth : Bool)
    {m : ℕ} (hm_le : m ≤ 2 * (fsQ q + maxForwardJumps + 1))
    (P : Ts2Phases (C := C) (encT := encT) (coinOnlyBaseIface ℓ Pt) (.prod BV256 BV256))
    (hEqExt : (if isAuth then dynFsPrgRedAuthExt (Pt := Pt) ℓ C encT (fsQ q) m
        else dynFsPrgRedZeroExt (Pt := Pt) ℓ C encT (fsQ q) m) = P.toRed)
    (hNo : PhaseNoLIds P.toRed) (idA idB : IdentityKey) (rc : BitVec 256 × BitVec 256)
    (hvIds : ValFitsW w (aEnc ℓ Pt) (IdsT ℓ Pt) (idA, idB))
    (hrc : ValFitsW w (aEnc ℓ Pt) (.prod BV256 BV256) rc) :
    Ts2CoreStepsProp (q := q) (pos_of_ramWordWindow hWin)
      (coinLiftKit ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red)
      (fun _ _ => True) idA idB rc (fsOtherXMax ℓ 0 q) (coinXP_tight ℓ n_red q)
      (fsOtherXMax ℓ 0 q) P := by
  let hw0 := pos_of_ramWordWindow hWin; let K := coinLiftKit ℓ Pt C encT w hw0 n_red
  let x0 := fsOtherXMax ℓ 0 q; let xP_t := coinXP_tight ℓ n_red q
  let qF := fsQ q; let idOf := idsOf idA idB
  let sL := prgSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
  let qM := prgQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
  let ae := lAeadR C clampedProtoSignalCodec ℓ encT idOf; let G := lChainPRG C.F
  have hmfj : maxForwardJumps = 25000 := rfl
  have hqR32 : qF < 2 ^ 32 := lt_trans (fsQ_lt_pow31 hq32).1 (by decide)
  have hm60 : m / 2 < 2 ^ 60 := by dsimp only [qF] at hqR32; omega
  have hWireTr : ∀ {Γ' t'} (cm : Comp (atomicFsOps ℓ Pt C encT) K.padI Γ' t') (ρ : Env Γ'),
      WireQDom K.padI K.A (fun _ _ => True) (wireEval cm ρ) := fun cm ρ =>
    wireQDom_of_compQFit _ cm ρ (compQFit_of_queriesIn _ cm ρ (queriesIn_true cm))
  have hStEq := coin2_hStEq (n_red := n_red) hw0 hℓ C encT isAuth hm_le P hEqExt idA idB
  have hOKx := fun {Δ' u' P' Q' B'} c (hok : hybCompOK idOf K sL qM P' c Q' B') ρ hP hρ =>
    fs2Kit_hyb_hOK_le idOf hWin K sL qM (prgSampOps hw0) (prgQueryOps hw0) (Δ := Δ') (u := u') c hok ρ hP hρ
  have hInitOK := coin2_init_ok (ℓ := ℓ) (n_red := n_red) (q := q) hWin hq32 C encT hm_le idA idB rc
  have hPreOK : ∀ k t s, PubQIn Pt ℓ w n_red t → k < qF → HybReach1 ℓ w maxForwardJumps qF Pt (k + 1) s →
      hybCompOK (Γ := [stTy, ratchetQ]) idOf K sL qM
        (fun ρ => ρ = .cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil))
        (coin2_cPre (q := q) C encT idOf m) (fun _ y => HybPrePost maxForwardJumps qF k t y)
        (qF * 2 ^ 30 + (360 * sessQueryMaxPub ℓ n_red + 5000 * ℓ + 2 ^ 47)) :=
    fun k t s ht hk hs => hybHandlePreC_ok (qep := qep) (q := q) idOf K sL qM
      hWin hPtF hℓ hW maxForwardJumps qF k (m / 2) 0 (isLookaheadHop m) le_rfl hk hqR32 hm60 (by decide)
      (fun ia => Comp.sample (O := HOps0 C ℓ encT idOf) (I := C2I ℓ Pt C encT)
        (Sum.inl (Sum.inr ()) : (Empty ⊕ Unit) ⊕ UniformSamplerTag Bool) ia)
      none none (fun ia hno _ hia => coinSampleIdeal_ok idOf hw0 hWin hPtF hℓ hW ia hno hia)
      (fun _ h => by cases h) (fun _ h => by cases h) t ht s ⟨hs.2.1, hs.2.2⟩
  obtain ⟨hCDOK, hPostOK, hFinOK⟩ := ts2_cd_post_fin_ok idOf K sL qM isAuth (isLookaheadHop m)
  have hResDef : hybResumeC (I₀ := C2I0 ℓ Pt C encT) ae G 1 1 maxForwardJumps qF (isLookaheadHop m) =
      corruptReceiverResumeBody (I₀ := C2I0 ℓ Pt C encT) ae G 1 1 maxForwardJumps qF (isLookaheadHop m) := rfl
  exact ts2_core_steps_of_bridge (rInH := .prod (.base FSort.ss) (.base FSort.rs))
    hWin hℓ hW K (fun _ _ => True) idA idB rc hvIds hrc x0 xP_t x0 P hNo (I₀_hyb := C2I0 ℓ Pt C encT) sL qM
    (prgSampOps hw0) (prgQueryOps hw0)
    (prgRedZeroProg ae G 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1 qF maxForwardJumps m).init
    (coin2_cPre (q := q) C encT idOf m) (hybChDoneC (I := C2I ℓ Pt C encT) ae G 1 1)
    (hybResumeC (I₀ := C2I0 ℓ Pt C encT) ae G 1 1 maxForwardJumps qF (isLookaheadHop m))
    (hybHandlePostC (I := C2I ℓ Pt C encT) ae G 1 1)
    (if isAuth then hybFinishAuthC (I := C2I ℓ Pt C encT) (ae := ae) (G := G) (kPRG := 1) (kAEAD := 1)
      else hybFinishC (I := C2I ℓ Pt C encT) ae G 1 1 (isLookaheadHop m))
    hStEq (hInitOK.weaken_B (by dsimp only [x0, fsOtherXMax]; omega)) hPreOK hCDOK
    (fun t pv s y _ hp => hybResumeC_ok (n := n_red) (qep := qep) (q := q) idOf K sL qM hWin hℓ hq32 hW (isLookaheadHop m) t pv y s hp)
    hPostOK hFinOK (hOKx _ hInitOK _ rfl ⟨hrc, trivial⟩)
    (coin2_handlePre_exactXSum_le hWin hPtF hℓ hq32 hW C encT idA idB hm_le)
    (fun gq pv s hRP => by
      obtain ⟨⟨_, rfl⟩, hs_fit, hHs, hSl⟩ := hRP; rw [hResDef]
      exact (hOKx _ (corruptReceiverResumeBody_ok (qep := qep) (q := q) idOf K sL qM
        hWin hℓ hW maxForwardJumps qF (isLookaheadHop m) le_rfl hqR32 (Γ := [.unit, .unit]))
        (.cons s (.cons pv (.cons () .nil))) ⟨hHs, hSl⟩ ⟨hs_fit, trivial, trivial, trivial⟩).trans
        (by rw [hmfj]; dsimp only [x0, fsOtherXMax]; omega))
    ⟨hWireTr _ _, fun _ _ _ _ _ _ => hWireTr _ _, fun _ _ => hWireTr _ _,
     fun _ _ => hWireTr _ _, fun _ _ => hWireTr _ _, fun _ _ => hWireTr _ _⟩

private theorem coin2_closed_unified [Inhabited Pt] [DecidableEq Pt]
    (hp : Ts2Params ℓ w n_red qep q Pt) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (C : Crypto) (encT : Pt → PublicKey) (isAuth : Bool)
    {m : ℕ} (hm : m < 2 * (fsQ q + maxForwardJumps + 2)) :
    Coin2SpecAt ℓ w n_red qep q Pt
      (if isAuth then (dynFsCompiledReds ℓ Pt C encT w (pos_of_ramWordWindow hp.win) n_red q).prgRedAuth m
       else (dynFsCompiledReds ℓ Pt C encT w (pos_of_ramWordWindow hp.win) n_red q).prgRedZero m) := by
  let hw0 := pos_of_ramWordWindow hp.win; let qF := fsQ q
  by_cases hm_le : m ≤ 2 * (qF + maxForwardJumps + 1)
  · suffices hAct : ∀ (P : Ts2Phases (C := C) (encT := encT) (coinOnlyBaseIface ℓ Pt) (.prod BV256 BV256)),
        (if isAuth then dynFsPrgRedAuthExt (Pt := Pt) ℓ C encT qF m
         else dynFsPrgRedZeroExt (Pt := Pt) ℓ C encT qF m) = P.toRed →
        Coin2SpecAt ℓ w n_red qep q Pt
          (if isAuth then (dynFsCompiledReds ℓ Pt C encT w hw0 n_red q).prgRedAuth m
           else (dynFsCompiledReds ℓ Pt C encT w hw0 n_red q).prgRedZero m) by
      cases isAuth
      · exact hAct ⟨_, _, _, _, _, _⟩ (by
          simp only [Bool.false_eq_true, ↓reduceIte, dynFsPrgRedZeroExt, guardTwoStageRed]
          exact ite_pos_local ⟨hp.hℓ, hm_le⟩ _ _)
      · exact hAct ⟨_, _, _, _, _, _⟩ (by
          simp only [↓reduceIte, dynFsPrgRedAuthExt, guardTwoStageRed]
          exact ite_pos_local ⟨hp.hℓ, hm_le⟩ _ _)
    intro P hEqExt
    have hStr : ExtTs2Structural P.toRed := hEqExt ▸ extCoin2Structural_prgRed C encT qF m isAuth
    obtain ⟨hDynC, hZ1⟩ := coin2_dyn_costs_and_zeros (q := q) C encT hw0 hp.hℓ hm_le isAuth P.toRed hEqExt hStr.1
    exact coin2_closed_of_phases hp C encT isAuth hm (HybStT ℓ Pt) P hEqExt
      (fsOtherXMax ℓ 0 q) (coinXP_tight ℓ n_red q) (fsOtherXMax ℓ 0 q) le_rfl le_rfl le_rfl hDynC hZ1
      (fun _ k s => HybReach1 ℓ w maxForwardJumps qF Pt k s) (fun _ k s => HybReach2 ℓ w Pt k s)
      (fun _ t pv s => HybReachP ℓ w maxForwardJumps qF Pt t pv s) (fun _ s => ValFitsW w (aEnc ℓ Pt) (HybStT ℓ Pt) s)
      (fun _ _ _ h => h.1) (fun _ _ _ h => h)
      (fun idA idB rc hvIds hrc => coin2_active_steps hp.win hp.ptF hp.hℓ hq32 hp.hW C encT isAuth hm_le P hEqExt hStr.1 idA idB rc hvIds hrc)
  · exact coin2_closed_dummy hp C encT isAuth hm hm_le

private abbrev A2ShortAns [Inhabited Pt] (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ) (ansSlot : (SlotG Pt ℓ).Domain → ℕ) :=
  let e := WireIso.ofSurj (fsPadSurj ℓ Pt C encT (SlotG Pt ℓ) (A2I0 ℓ Pt w hw0) (slotOtccaWireSurjR ℓ Pt w hw0))
  ShortAnsAt (wireSpec (A2I ℓ Pt C encT w hw0)) (ansBudgetSum bPrim ansSlot ∘ e.toQ)

private abbrev A2QDom (ℓ : ℕ) (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) :=
  slotQDom2 ℓ Pt C encT w hw0 (sessQueryMaxSlot ℓ n_red) (sessSlotQPred ℓ n_red)

private abbrev A2QBufOK :=
  stageQBufOKWhere (sessPrimSpec ℓ Pt) (SlotG Pt ℓ) (sessQueryMaxSlot ℓ n_red) (sessSlotQPred ℓ n_red)

private abbrev Adv2QBound (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (qs : PhaseQSpec)
    (p : RAMProgram numRegs) (fuel : ℕ) :=
  StagePhaseQBound (sessPrimSpec ℓ Pt) (SlotG Pt ℓ) w
    (fun pq => sessAllPrimCap ℓ pq.1) (sessSlotAnsCap ℓ) p fuel qs

private abbrev Adv2SpecAt (ℓ w n_red qep q : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp) (R : TwoStageRAMTransducer) :=
  SessAdv2Spec ℓ Pt (FsPubG Pt ℓ) (SlotG Pt ℓ) (sessPubAnsCap ℓ q) (sessQueryMaxPub ℓ n_red)
    (sessSlotAnsCap ℓ) (sessQueryMaxSlot ℓ n_red) ((IdentityKey × IdentityKey) × Unit)
    w n_red (fsQ q) (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1))
    (sessPhaseTimeMulti ℓ q (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1)) n_red) primImpl
    R (sessPubQPred ℓ n_red) (sessSlotQPred ℓ n_red) (fun pq => sessAllPrimCap ℓ pq.1)

omit [BitCodec Pt] [Zero Pt] in
private theorem multiRedProg_queries_bounds [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf0 : Party → IdentityKey) (la : Bool) :
    let qF := fsQ q
    let mS := if la then qF + (maxForwardJumps + 1) else qF
    let P0 := multiRedProg (lAeadR C clampedProtoSignalCodec ℓ encT idOf0) (lChainPRG C.F) 1 1
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1 qF maxForwardJumps mS la
    P0.handlePre.queries (fun _ => 1) (fun _ => 0) ≤ 1 ∧
    P0.resume.queries (fun _ => 1) (fun _ => 0) = 0 := by
  intro qF mS P0
  constructor
  · dsimp only [P0, multiRedProg, hybHandlePreC, transmitBody, challengeBody, corruptSenderBody,
      corruptReceiverDBody, deliverBody, injectBody, receiveBody, encIdxBody, decIdxBody,
      otSpecialEncC, otSpecialDecC, genUpToC, genUpToBody, genStepKcBody, chainFromC,
      chainFromBody, prependNewSkippedBody, senderKeyBody, revealBody, callC, Comp.queries]
    clear * -; simp
  · dsimp only [P0, multiRedProg, hybResumeC, corruptReceiverResumeBody, corruptReceiverDBody,
      senderKeyBody, revealBody, genUpToC, genUpToBody, genStepKcBody, chainFromC, chainFromBody,
      callC, Comp.queries]
    clear * -; simp

private theorem adv2_static_zeros_qgame [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (la : Bool) :
    let K := slotLiftKit ℓ Pt C encT w hw0 n_red; let idOf0 := idsOf defaultIdKey defaultIdKey
    let wG := wTagGame (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (hw0 := hw0)
    let RL0 := liftRestRed2 K.I₀R K.Emb K.tbl (noStbl K.I₀R) K.Rt
      (reSampR2 (fsSampFn ℓ Pt w hw0) (fsMultiRedAtomic (Pt := Pt) C ℓ encT idOf0 (fsQ q) la))
    let RLa := liftRestRed2 K.I₀R K.Emb K.tbl (noStbl K.I₀R) K.Rt
      (reSampR2 (fsSampFn ℓ Pt w hw0) (fsMultiRedAuthAtomic (Pt := Pt) C ℓ encT idOf0 (fsQ q) la))
    (PhaseQ0 RL0 ∧ PhaseQG wG RL0) ∧ (PhaseQ0 RLa ∧ PhaseQG wG RLa) := by
  intro K idOf0 wG RL0 RLa
  let R0 := fsMultiRedAtomic (Pt := Pt) C ℓ encT idOf0 (fsQ q) la
  let Ra := fsMultiRedAuthAtomic (Pt := Pt) C ℓ encT idOf0 (fsQ q) la
  let qF := fsQ q; let mS := if la then qF + (maxForwardJumps + 1) else qF
  let P0 := multiRedProg (lAeadR C clampedProtoSignalCodec ℓ encT idOf0) (lChainPRG C.F) 1 1
    (lIdeal C clampedProtoSignalCodec ℓ encT) 1 qF maxForwardJumps mS la
  have hZRet := fun {Γ' t'} e0 hno =>
    ts2_static_zRet K (multiMacroBundle (Pt := Pt) C ℓ encT idOf0) (Γ' := Γ') (t' := t') e0 hno
  have hGof1 : ∀ {Γ' t'} (c : Comp (atomicFsOps ℓ Pt C encT) K.padI Γ' t'),
      c.queries (fun _ => 1) (fun _ => 0) = 0 → c.queries wG (fun _ => 0) = 0 := fun c h =>
    Nat.eq_zero_of_le_zero ((comp_queries_mono_tags (fun g => by
      rcases g with ((_ | ⟨_, hs⟩ | _) | _) <;> first | exact nomatch hs | (dsimp only [wG, wTagGame]; decide)) c).trans h.le)
  obtain ⟨hP1, hR0⟩ := multiRedProg_queries_bounds (ℓ := ℓ) (Pt := Pt) (q := q) C encT idOf0 la
  have hQ := fun {Δ u} c => queries_wTagGame_liftC_compilePureComp (ℓ := ℓ) (n_red := n_red)
    C encT idOf0 hw0 (Γ := Δ) (t := u) c
  have hPh := fs2Kit_lift_twoStage_phases idOf0 K (slotSampL (n := n_red) hw0) (slotQueryM (n := n_red) hw0)
    (multiMacroBundle (Pt := Pt) C ℓ encT idOf0).sampMacro (multiMacroBundle (Pt := Pt) C ℓ encT idOf0).queryMacro
    (fun s => by rcases s with ⟨⟩ | (_ | _ | (_ | _)) <;> rfl) (fun g => by cases g <;> rfl)
    P0.init P0.handlePre P0.chDone P0.resume P0.handlePost P0.finish
  have hZI : (K.liftC R0.init).queries (fun _ => 1) (fun _ => 0) = 0 := by
    dsimp only [R0, Fs2LiftKit.liftC, fsMultiRedAtomic, compilePureTwoStageRed, multiRedProg, initHSE, mkHS,
      compilePureComp, multiMacroBundle, reSampC, liftC, noStbl, guardQ, qFree, ↓reduceIte, Comp.inlR, Comp.queries]; rfl
  have hZC : (K.liftC R0.chDone).queries (fun _ => 1) (fun _ => 0) = 0 := by
    dsimp only [R0, fsMultiRedAtomic, compilePureTwoStageRed, multiRedProg, hybChDoneC]; exact hZRet _ rfl
  have hZO : (K.liftC R0.handlePost).queries (fun _ => 1) (fun _ => 0) = 0 := by
    dsimp only [R0, fsMultiRedAtomic, compilePureTwoStageRed, multiRedProg, hybHandlePostC]; exact hZRet _ rfl
  have hZF : (K.liftC R0.finish).queries (fun _ => 1) (fun _ => 0) = 0 := by
    dsimp only [R0, fsMultiRedAtomic, compilePureTwoStageRed, multiRedProg, hybFinishC]; cases la <;> exact hZRet _ rfl
  have hZFa : (K.liftC Ra.finish).queries (fun _ => 1) (fun _ => 0) = 0 := by
    dsimp only [Ra, fsMultiRedAuthAtomic, compilePureTwoStageRed, multiRedAuthProg, hybFinishAuthC]; exact hZRet _ rfl
  have hGP : (K.liftC R0.handlePre).queries wG (fun _ => 0) ≤ 1 :=
    (congrArg (Comp.queries wG (fun _ => 0)) hPh.2.1).trans_le ((hQ _).trans_le hP1)
  have hGR : (K.liftC R0.resume).queries wG (fun _ => 0) = 0 :=
    (congrArg (Comp.queries wG (fun _ => 0)) hPh.2.2.2.1).trans ((hQ _).trans hR0)
  dsimp only [Fs2LiftKit.liftC] at hZI hZC hZO hZF hZFa hGP hGR
  dsimp only [PhaseQ0, PhaseQG, RL0, RLa, liftRestRed2, reSampR2]
  exact ⟨⟨⟨hZI, hZC, hZO, hZF⟩, hGof1 _ hZI, hGP, hGof1 _ hZC, hGR, hGof1 _ hZO, hGof1 _ hZF⟩,
    ⟨⟨hZI, hZC, hZO, hZFa⟩,
     hGof1 _ hZI, hGP, hGof1 _ hZC, hGR, hGof1 _ hZO, hGof1 _ hZFa⟩⟩

private theorem adv2_dyn_costs_zeros_qgame [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (hℓ : ℓ < 10 ^ 6) (isAuth la : Bool)
    (R_ext : A2ExtRed ℓ Pt C encT)
    (hEqExt : (if isAuth then (dynFsMultiRedAuthExt (Pt := Pt) ℓ C encT (fsQ q) la : A2ExtRed ℓ Pt C encT)
      else dynFsMultiRedExt (Pt := Pt) ℓ C encT (fsQ q) la) = R_ext)
    (hNo : PhaseNoLIds R_ext) :
    let RL := A2RL C encT hw0 R_ext
    let wG := wTagGame (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (hw0 := hw0)
    PhaseCost6 (fsQ q) 50 RL ∧ PhaseQ0 RL ∧ PhaseQG wG RL := by
  intro RL wG; let K := slotLiftKit ℓ Pt C encT w hw0 0
  let idOf0 := idsOf defaultIdKey defaultIdKey; let qF := fsQ q
  have hStC := adv2_static_phase_costs (n_red := 0) (q := q) C encT idOf0 hw0 hℓ la
  have hStZG := adv2_static_zeros_qgame (ℓ := ℓ) (n_red := 0) (q := q) C encT hw0 la
  cases isAuth
  · simp only [Bool.false_eq_true, ↓reduceIte] at hEqExt
    have h := ts2_dyn_wrap_comb (qF := qF) K R_ext (fsMultiRedAtomic C ℓ encT idOf0 qF la)
      (by rw [← hEqExt]; exact (dynFsMultiRedExt_inst_fs ℓ C encT defaultIdKey defaultIdKey qF la).trans (ite_pos_local hℓ _ _))
      hNo hStC.1 hStZG.1.1
    exact ⟨h.1, h.2.1, h.2.2 wG hStZG.1.2⟩
  · simp only [↓reduceIte] at hEqExt
    have h := ts2_dyn_wrap_comb (qF := qF) K R_ext (fsMultiRedAuthAtomic C ℓ encT idOf0 qF la)
      (by rw [← hEqExt]; exact (dynFsMultiRedAuthExt_inst_fs ℓ C encT defaultIdKey defaultIdKey qF la).trans (ite_pos_local hℓ _ _))
      hNo hStC.2 hStZG.2.1
    exact ⟨h.1, h.2.1, h.2.2 wG hStZG.2.2⟩

private theorem adv2_mkQBound_of_exactXSum [Inhabited Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (hw : 64 ≤ w)
    (ansSlot : (SlotG Pt ℓ).Domain → ℕ)
    (hSlotCap : ∀ g₀ x, ansSlot ((slotOtccaWireBij ℓ Pt).toQ g₀ x) ≤ fsSlotAnsCap ℓ g₀)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
    (hbCap : ∀ o x, fsCov o = true → bPrim ⟨o, x⟩ ≤ fsPrimAnsCap ℓ n_red o)
    (hbAll : ∀ pq, bPrim pq ≤ sessAllPrimCap ℓ pq.1) :
    let I_slot := A2I ℓ Pt C encT w hw0; let A := fsSlotPadA ℓ Pt C encT w hw0 n_red
    let E := T2E ℓ w Pt C encT; let EC := A2EC ℓ w n_red Pt C encT hw0
    let wP := wTagPrim (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (hw0 := hw0)
    let wG := wTagGame (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (hw0 := hw0)
    ∀ ⦃Γ t β⦄ (p : RAMProgram numRegs) (fuel : ℕ) (snap : RAMSnapshot numRegs) (bs : List Bool)
      (cm : Comp (atomicFsOps ℓ Pt C encT) I_slot Γ t) (ρ : Env Γ)
      (mO : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop) (qG xB : ℕ),
      QueriesIn (fun g : I_slot.Tag => g.isLeft = true) cm →
      cm.queries wG (fun _ => 0) ≤ qG → exactXSum A E EC cm ρ ≤ xB →
      PhaseOKG w RAMMacros.none (aEnc ℓ Pt) A p fuel snap bs cm ρ mO Rel →
      StagePhaseQBound (sessPrimSpec ℓ Pt) (SlotG Pt ℓ) w bPrim ansSlot p fuel
        ⟨cm.queries wP (fun _ => 0), qG, 512, xB / 1024⟩ snap bs := by
  intro I_slot A E EC wP wG Γ t β p fuel snap bs cm ρ mO Rel qG xB hUc hQG hLe hOK
  let e := WireIso.ofSurj (fsPadSurj ℓ Pt C encT (SlotG Pt ℓ) (A2I0 ℓ Pt w hw0) (slotOtccaWireSurjR ℓ Pt w hw0))
  let K := slotLiftKit ℓ Pt C encT w hw0 n_red
  exact adv2_mkQBound (n_red := n_red) C encT hw0 ansSlot hSlotCap bPrim hbAll
    p fuel snap bs cm ρ mO Rel ⟨cm.queries wP (fun _ => 0), qG, 512, xB / 1024⟩ rfl hUc hOK
    (wCost_wireEval_queries_tag A wP cm ρ)
    (wCost_mono (wCost_of_compXBSum_div (I := I_slot) (A := A) (E := E)
      (sc := fsAdvSampCode ℓ Pt C encT (SlotG Pt ℓ) (J := A2I0 ℓ Pt w hw0) w hw0)
      (qc := slotOtccaQC ℓ Pt C encT w hw0 n_red) (mc := concreteCompMapCfmCode)
      (Uq := fun g => g.isLeft = true)
      (wt := fun qy => wtStageExtra (G := SlotG Pt ℓ) w bPrim 512 (e.toQ qy)) (by decide : 0 < 1024)
      (mul_1024_wtExtra_le_slotOtccaQC_XQ C encT hw0 hw hbCap)
      (compXBSum_exactXSum K.hfin E EC cm) hUc ρ) (Nat.div_le_div_right hLe))
    (wCost_mono (wCost_wireEval_queries_tag A wG cm ρ) hQG)

private abbrev adv2_cInit [DecidableEq Pt] (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    Comp (HOps0 C ℓ encT idOf) (A2IOt ℓ Pt C encT) [.unit] (.prod .unit stTy) :=
  .bind (Comp.sample (O := HOps0 C ℓ encT idOf) (I := A2IOt ℓ Pt C encT) (Sum.inr .bool) .unit)
    (.ret (.pair .unit (.pair (initHSE .v0) (.inl .unit))))

private abbrev adv2_cPre [DecidableEq Pt] (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (la : Bool) :=
  let mSlot := if la then fsQ q + (maxForwardJumps + 1) else fsQ q
  hybHandlePreC (I₀ := A2IOt0 ℓ Pt C encT) (lAeadR C clampedProtoSignalCodec ℓ encT idOf)
    (lChainPRG C.F) 1 1 maxForwardJumps (fsQ q) mSlot mSlot la
    (fun ia => Comp.sample (O := HOps0 C ℓ encT idOf) (I := A2IOt ℓ Pt C encT)
      (Sum.inl () : Unit ⊕ UniformSamplerTag Bool) ia)
    (some (fun {Δ} => otSpecialEncC (Γ := Δ) (lAeadR C clampedProtoSignalCodec ℓ encT idOf)
      (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1))
    (some (fun {Δ} => otSpecialDecC (Γ := Δ) (lAeadR C clampedProtoSignalCodec ℓ encT idOf)
      (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1))

private theorem adv2_hStEq [DecidableEq Pt]
    (hw0 : 0 < w) (hℓ : ℓ < 10 ^ 6) (C : Crypto) (encT : Pt → PublicKey) (isAuth la : Bool)
    (P : Ts2Phases (C := C) (encT := encT) (slotOtccaTargetIface ℓ Pt) .unit)
    (hEqExt : (if isAuth then (dynFsMultiRedAuthExt (Pt := Pt) ℓ C encT (fsQ q) la : A2ExtRed ℓ Pt C encT)
        else dynFsMultiRedExt (Pt := Pt) ℓ C encT (fsQ q) la) = P.toRed)
    (idA idB : IdentityKey) :
    let K := slotLiftKit ℓ Pt C encT w hw0 n_red; let idOf := idsOf idA idB
    let ae := lAeadR C clampedProtoSignalCodec ℓ encT idOf; let G := lChainPRG C.F
    Ts2StEq6 K (rInH := .unit) idA idB P (slotSampL (n := n_red) hw0) (slotQueryM (n := n_red) hw0)
      (adv2_cInit C encT idOf) (adv2_cPre (q := q) C encT idOf la)
      (hybChDoneC (I := A2IOt ℓ Pt C encT) ae G 1 1)
      (hybResumeC (I₀ := A2IOt0 ℓ Pt C encT) ae G 1 1 maxForwardJumps (fsQ q) la)
      (hybHandlePostC (I := A2IOt ℓ Pt C encT) ae G 1 1)
      (if isAuth then hybFinishAuthC (I := A2IOt ℓ Pt C encT) (ae := ae) (G := G) (kPRG := 1) (kAEAD := 1)
        else hybFinishC (I := A2IOt ℓ Pt C encT) ae G 1 1 la) := by
  intro K idOf ae G
  exact ts2_hStEq_of K (rInH := .unit) idA idB isAuth la P (slotSampL (n := n_red) hw0) (slotQueryM (n := n_red) hw0)
    (multiMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro (multiMacroBundle (Pt := Pt) C ℓ encT idOf).queryMacro
    (fun s => by rcases s with u | (_ | _ | (_ | _)) <;> first | (cases u; rfl) | rfl) (fun g => by cases g <;> rfl)
    (adv2_cInit C encT idOf) (adv2_cPre (q := q) C encT idOf la)
    (by
      cases isAuth <;> simp only [Bool.false_eq_true, ↓reduceIte] at hEqExt ⊢
      · exact (congrArg (instDynRed2 (pureOpLiftFs ℓ Pt C encT) idA idB) hEqExt.symm).trans
          ((dynFsMultiRedExt_inst_fs ℓ C encT idA idB (fsQ q) la).trans (ite_pos_local hℓ _ _))
      · exact (congrArg (instDynRed2 (pureOpLiftFs ℓ Pt C encT) idA idB) hEqExt.symm).trans
          ((dynFsMultiRedAuthExt_inst_fs ℓ C encT idA idB (fsQ q) la).trans (ite_pos_local hℓ _ _)))

private theorem adv2_handlePre_exactXSum_le [DecidableEq Pt]
    (hWin : RAMWordWindow w) (hPtF : PtFixed Pt)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey) (la : Bool) :
    let hw0 := pos_of_ramWordWindow hWin; let K := slotLiftKit ℓ Pt C encT w hw0 n_red
    let idOf := idsOf idA idB
    let MB := mkHybMacroBundle C encT idOf K (A2IOt0 ℓ Pt C encT)
      (slotSampL (n := n_red) hw0) (slotQueryM (n := n_red) hw0)
    ∀ k t s, sessPubQPred ℓ n_red t → k < fsQ q →
      HybReach1 ℓ w maxForwardJumps (fsQ q) Pt (k + 1) s →
      exactXSum K.A (T2E ℓ w Pt C encT) K.EC
        (K.liftC (compilePureComp MB (adv2_cPre (q := q) C encT idOf la)))
        (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)) ≤ advXP_tight ℓ n_red q := by
  intro hw0 K idOf MB k t s htQ hk hs
  let ae := lAeadR C clampedProtoSignalCodec ℓ encT idOf; let G := lChainPRG C.F
  let mSlot := if la then fsQ q + (maxForwardJumps + 1) else fsQ q
  have hmfj : maxForwardJumps = 25000 := rfl
  have hqR32 : fsQ q < 2 ^ 32 := lt_trans (fsQ_lt_pow31 hq32).1 (by decide)
  have hmSlot60 : mSlot < 2 ^ 60 := by dsimp only [mSlot]; split_ifs <;> omega
  have hq0 := valFitsW_qenc_of_pubQIn hWin hℓ hW (sessPubQPred_to_pubQIn hWin htQ)
  exact hyb_static_handlePre_exactXSum_le hWin C encT idOf hPtF hℓ hq32 hW K
    (slotSampL (n := n_red) hw0) (slotQueryM (n := n_red) hw0)
    (slotSampOps hw0) (slotQueryOps hw0) mSlot mSlot la hmSlot60
    (fun ia => Comp.sample (O := HOps0 C ℓ encT idOf) (I := A2IOt ℓ Pt C encT)
      (Sum.inl () : Unit ⊕ UniformSamplerTag Bool) ia)
    (some (fun {Δ} => otSpecialEncC (Γ := Δ) ae G 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1))
    (some (fun {Δ} => otSpecialDecC (Γ := Δ) ae G 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1))
    (fun ia hno P hia => slotSampleIdeal_sum idOf hw0 hWin hPtF hℓ hW ia hno P hia)
    (fun f hf {Δ} iam hno P hiam => by
      injection hf with hf'; subst hf'; exact otSpecialEncC_sum idOf hw0 hWin hPtF hℓ hW iam hno P hiam)
    (advXP_tight ℓ n_red q) (by dsimp only [advXP_tight]; omega) k t s htQ hk hs
    (fun a c hEq => by
      subst hEq; have hp := pubPairFit_to_advCapPair htQ.2.2.1 htQ.2.2.2
      exact (adv2_deliver_exactXSum_le hWin C encT idA idB hPtF hℓ hq32 hW la k hk
        (.cons ((@fig8PubAdV ℓ Pt a, @lctV ℓ Pt c), s) (dlEnv a c s)) ⟨htQ.2.1.2, hp.1, hp.2, hs.2.1, hs.2.2⟩
        ⟨⟨hq0, hs.1⟩, hq0, hq0, hq0, hq0, hq0, hs.1, hq0, trivial⟩).trans (by dsimp only [advXP_tight]; omega))
    (fun a c hEq => by
      subst hEq; have hp := pubPairFit_to_advCapPair htQ.2.2.1 htQ.2.2.2
      exact (adv2_inject_exactXSum_le hWin C encT idA idB hPtF hℓ hq32 hW la k hk
        (.cons ((@fig8PubAdV ℓ Pt a, @lctV ℓ Pt c), s) (ijEnv a c s)) ⟨htQ.2.1.2, hp.1, hp.2, hs.2.1, hs.2.2⟩
        ⟨⟨hq0, hs.1⟩, hq0, hq0, hq0, hq0, hq0, hs.1, hq0, trivial⟩).trans (by dsimp only [advXP_tight]; omega))

private theorem adv2_wireP [DecidableEq Pt]
    (hWin : RAMWordWindow w) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (C : Crypto) (encT : Pt → PublicKey) (la : Bool) (idA idB : IdentityKey)
    (P : Ts2Phases (C := C) (encT := encT) (slotOtccaTargetIface ℓ Pt) .unit)
    (hStP : let hw0 := pos_of_ramWordWindow hWin; let K := slotLiftKit ℓ Pt C encT w hw0 n_red
      let idOf := idsOf idA idB
      let MB := mkHybMacroBundle C encT idOf K (A2IOt0 ℓ Pt C encT) (slotSampL (n := n_red) hw0) (slotQueryM (n := n_red) hw0)
      K.liftC (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB P.cP) =
        K.liftC (compilePureComp MB (adv2_cPre (q := q) C encT idOf la))) :
    let hw0 := pos_of_ramWordWindow hWin; let RL := A2RL C encT hw0 P.toRed
    ∀ k gq s, sessPubQPred ℓ n_red gq → k < fsQ q → HybReach1 ℓ w maxForwardJumps (fsQ q) Pt (k + 1) s →
      WireQDom (A2I ℓ Pt C encT w hw0) (fsSlotPadA ℓ Pt C encT w hw0 n_red) (A2QDom (n_red := n_red) ℓ C encT hw0)
        (wireEval RL.handlePre (.cons (s, (idA, idB)) (.cons ((fsaeadRatchetCodec ℓ Pt).qenc gq) .nil))) := by
  intro hw0 RL k gq s htQ _ hs
  let K := slotLiftKit ℓ Pt C encT w hw0 n_red; let I_slot := A2I ℓ Pt C encT w hw0
  let A := fsSlotPadA ℓ Pt C encT w hw0 n_red; let Q_dom := A2QDom (n_red := n_red) ℓ C encT hw0
  let qv := (fsaeadRatchetCodec ℓ Pt).qenc gq
  let ρP : Env [.prod (HybStT ℓ Pt) (IdsT ℓ Pt), (fsaeadRatchetCodec ℓ Pt).Q] := .cons (s, (idA, idB)) (.cons qv .nil)
  let ρP_st : Env [HybStT ℓ Pt, (fsaeadRatchetCodec ℓ Pt).Q] := .cons s (.cons qv .nil)
  let ρP_dyn : Env (HybStT ℓ Pt :: (fsaeadRatchetCodec ℓ Pt).Q :: IdsT ℓ Pt ::
      [.prod (HybStT ℓ Pt) (IdsT ℓ Pt), (fsaeadRatchetCodec ℓ Pt).Q]) := .cons s (.cons qv (.cons (idA, idB) ρP))
  have hStQD : WireQDom I_slot A Q_dom
      (wireEval (K.liftC (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB P.cP)) ρP_st) :=
    (congrArg (fun c => WireQDom I_slot A Q_dom (wireEval c ρP_st)) hStP.symm).mp
      (adv2_static_handlePre_wireQDom hWin hq32 C encT idA idB la k gq s htQ hs)
  let coreP := K.liftC (Comp.renameM (ren3 (Γ := [.prod (HybStT ℓ Pt) (IdsT ℓ Pt), (fsaeadRatchetCodec ℓ Pt).Q]))
    (elimDynComp (pureOpLiftFs ℓ Pt C encT) P.cP))
  have hDynQD : WireQDom I_slot A Q_dom (wireEval coreP ρP_dyn) := by
    dsimp only [coreP, Fs2LiftKit.liftC] at hStQD ⊢
    refine (wireQDom_inlR_iff _ K.Rt A Q_dom _ ρP_dyn).mpr ?_
    rw [reSampC_renameM, reSampC_elimDynComp, liftC_noStbl_renameM _ _ _ K.tbl_postE_renameM ren3 _,
      wireEval_renameM_eq ren3 _ (ρ₁ := appendEnv ρP_st (.cons (idA, idB) .nil))
        (fun _ v => by rcases v with _ | _ | _ | v <;> first | rfl | nomatch v),
      wireEval_liftC_elimDynComp_eq (pureOpEmbFs ℓ Pt C encT) _ _ _ _ (fun _ => rfl) idA idB, ← reSampC_instDynComp]
    exact (wireQDom_inlR_iff _ K.Rt A Q_dom _ ρP_st).mp hStQD
  let epiP : Comp (atomicFsOps ℓ Pt C encT) I_slot
      ((.sum (.prod (fsaeadRatchetCodec ℓ Pt).R (HybStT ℓ Pt)) (.prod .unit (.prod .unit (HybStT ℓ Pt)))) ::
      HybStT ℓ Pt :: (fsaeadRatchetCodec ℓ Pt).Q :: IdsT ℓ Pt :: [.prod (HybStT ℓ Pt) (IdsT ℓ Pt), (fsaeadRatchetCodec ℓ Pt).Q]) _ :=
    .caseSum (.var .zero) (.ret (.inl (.pair (.fst .v0) (.pair (.snd .v0) .v4))))
      (.ret (.inr (.pair (.fst .v0) (.pair (.fst (.snd .v0)) (.pair (.snd (.snd .v0)) .v4)))))
  have hWrapP := (fs2Kit_elimDynRed2_phase_eqs K P.toRed).2.1
  have hWE : wireEval RL.handlePre ρP = wireEval coreP ρP_dyn >>= fun z => wireEval epiP (.cons z ρP_dyn) := by
    dsimp only [RL, A2RL] at hWrapP ⊢; rw [hWrapP]
    change (pure (idA, idB) >>= fun x1 => pure qv >>= fun x2 => pure s >>= fun x3 =>
      wireEval coreP (.cons x3 (.cons x2 (.cons x1 ρP))) >>= fun z =>
        wireEval epiP (.cons z (.cons x3 (.cons x2 (.cons x1 ρP))))) = _
    simp only [pure_bind]; rfl
  exact (congrArg (WireQDom I_slot A Q_dom) hWE).mpr ((wireQDom_bind_iff _ _ _).mpr
    ⟨hDynQD, fun z _ => wireQDom_of_wTagGame_zero C encT hw0 epiP (.cons z ρP_dyn) rfl⟩)

private theorem adv2_active_steps [DecidableEq Pt]
    (hWin : RAMWordWindow w) (hPtF : PtFixed Pt)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey) (isAuth la : Bool)
    (P : Ts2Phases (C := C) (encT := encT) (slotOtccaTargetIface ℓ Pt) .unit)
    (hEqExt : (if isAuth then (dynFsMultiRedAuthExt (Pt := Pt) ℓ C encT (fsQ q) la : A2ExtRed ℓ Pt C encT)
        else dynFsMultiRedExt (Pt := Pt) ℓ C encT (fsQ q) la) = P.toRed)
    (hNo : PhaseNoLIds P.toRed)
    (hQG : PhaseQG (wTagGame (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (hw0 := pos_of_ramWordWindow hWin))
      (A2RL C encT (pos_of_ramWordWindow hWin) P.toRed))
    (idA idB : IdentityKey) (hvIds : ValFitsW w (aEnc ℓ Pt) (IdsT ℓ Pt) (idA, idB)) :
    Ts2CoreStepsProp (q := q) (pos_of_ramWordWindow hWin)
      (slotLiftKit ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red)
      (A2QDom (n_red := n_red) ℓ C encT (pos_of_ramWordWindow hWin))
      idA idB () (2 ^ 20) (advXP_tight ℓ n_red q) (advXR_tight q) P := by
  let hw0 := pos_of_ramWordWindow hWin; let K := slotLiftKit ℓ Pt C encT w hw0 n_red
  let Q_dom := A2QDom (n_red := n_red) ℓ C encT hw0
  let qF := fsQ q; let xP_t := advXP_tight ℓ n_red q; let xR_t := advXR_tight q
  let idOf := idsOf idA idB; let ae := lAeadR C clampedProtoSignalCodec ℓ encT idOf; let G := lChainPRG C.F
  let sL := slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
  let qM := slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
  let mSlot := if la then qF + (maxForwardJumps + 1) else qF
  have hmfj : maxForwardJumps = 25000 := rfl
  have hqR32 : qF < 2 ^ 32 := lt_trans (fsQ_lt_pow31 hq32).1 (by decide)
  have hmSlot60 : mSlot < 2 ^ 60 := by dsimp only [mSlot]; split_ifs <;> omega
  have hStEq := adv2_hStEq (n_red := n_red) (q := q) hw0 hℓ C encT isAuth la P hEqExt idA idB
  have hOKx := fun {Δ' u' P' Q' B'} c (hok : hybCompOK idOf K sL qM P' c Q' B') ρ hP hρ =>
    fs2Kit_hyb_hOK_le idOf hWin K sL qM (slotSampOps hw0) (slotQueryOps hw0) (Δ := Δ') (u := u') c hok ρ hP hρ
  have hFit0 : Fits w 0 := fits_of_lt_2pow64 hWin (by decide)
  have hInitX : hybCompOK (Γ := [.unit]) idOf K sL qM (fun ρ => ρ = .cons () .nil)
      (adv2_cInit C encT idOf) (fun _ _ => True) (2 ^ 20) :=
    hybCompOK.weaken_B (liftC_bind_hyb_ok idOf K sL qM (Qa := fun _ _ => True)
      (liftC_sampleBool_hyb_ok idOf K sL qM _)
      (liftC_ret_noOpE_hyb_ok idOf K sL qM rfl
        (fun _ _ _ => ⟨trivial, ⟨⟨⟨⟨⟨trivial, hFit0⟩, ⟨trivial, hFit0⟩⟩, ⟨trivial, ⟨trivial, trivial⟩⟩⟩,
          ⟨⟨trivial, trivial⟩, ⟨⟨hFit0, trivial⟩, ⟨trivial, trivial⟩⟩⟩⟩, trivial⟩⟩) (fun _ _ _ => trivial))) (by decide)
  have hPreOK : ∀ k t s, PubQIn Pt ℓ w n_red t → k < qF → HybReach1 ℓ w maxForwardJumps qF Pt (k + 1) s →
      hybCompOK (Γ := [stTy, ratchetQ]) idOf K sL qM
        (fun ρ => ρ = .cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil))
        (adv2_cPre (q := q) C encT idOf la) (fun _ y => HybPrePost maxForwardJumps qF k t y)
        (qF * 2 ^ 30 + (360 * sessQueryMaxPub ℓ n_red + 5000 * ℓ + 2 ^ 47)) :=
    fun k t s ht hk hs => hybHandlePreC_ok (qep := qep) (q := q) idOf K sL qM
      hWin hPtF hℓ hW maxForwardJumps qF k mSlot mSlot la le_rfl hk hqR32 hmSlot60 hmSlot60
      (fun ia => Comp.sample (O := HOps0 C ℓ encT idOf) (I := A2IOt ℓ Pt C encT)
        (Sum.inl () : Unit ⊕ UniformSamplerTag Bool) ia)
      (some (fun {Δ} => otSpecialEncC (Γ := Δ) ae G 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1))
      (some (fun {Δ} => otSpecialDecC (Γ := Δ) ae G 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1))
      (fun ia hno _ hia => slotSampleIdeal_ok idOf hw0 hWin hPtF hℓ hW ia hno hia)
      (fun f hf {Δ} iam hno _ hiam => by injection hf with hf'; subst hf'; exact otSpecialEncC_ok idOf hw0 hWin hPtF hℓ hW iam hno hiam)
      (fun f hf {Δ} iae hno _ hiae => by injection hf with hf'; subst hf'; exact otSpecialDecC_ok idOf hw0 hWin hℓ hW iae hno hiae)
      t ht s ⟨hs.2.1, hs.2.2⟩
  obtain ⟨hCDOK, hPostOK, hFinOK⟩ := ts2_cd_post_fin_ok idOf K sL qM isAuth la
  have hResDef : hybResumeC (I₀ := A2IOt0 ℓ Pt C encT) ae G 1 1 maxForwardJumps qF la =
      corruptReceiverResumeBody (I₀ := A2IOt0 ℓ Pt C encT) ae G 1 1 maxForwardJumps qF la := rfl
  exact ts2_core_steps_of_bridge (rInH := .unit) hWin hℓ hW K Q_dom idA idB () hvIds trivial
    (2 ^ 20) xP_t xR_t P hNo (I₀_hyb := A2IOt0 ℓ Pt C encT) sL qM (slotSampOps hw0) (slotQueryOps hw0)
    (adv2_cInit C encT idOf) (adv2_cPre (q := q) C encT idOf la) (hybChDoneC (I := A2IOt ℓ Pt C encT) ae G 1 1)
    (hybResumeC (I₀ := A2IOt0 ℓ Pt C encT) ae G 1 1 maxForwardJumps qF la)
    (hybHandlePostC (I := A2IOt ℓ Pt C encT) ae G 1 1)
    (if isAuth then hybFinishAuthC (I := A2IOt ℓ Pt C encT) (ae := ae) (G := G) (kPRG := 1) (kAEAD := 1)
      else hybFinishC (I := A2IOt ℓ Pt C encT) ae G 1 1 la)
    hStEq (multiInit_ok (n := n_red) (q := q) idOf K sL qM hWin maxForwardJumps qF) hPreOK hCDOK
    (fun t pv s y _ hp => hybResumeC_ok (n := n_red) (qep := qep) (q := q) idOf K sL qM hWin hℓ hq32 hW la t pv y s hp)
    hPostOK hFinOK (hOKx _ hInitX _ rfl ⟨trivial, trivial⟩)
    (adv2_handlePre_exactXSum_le hWin hPtF hℓ hq32 hW C encT idA idB la)
    (fun gq pv s hRP => by
      obtain ⟨⟨_, rfl⟩, hs_fit, hHs, hSl⟩ := hRP; rw [hResDef]
      exact (hOKx _ (corruptReceiverResumeBody_ok (qep := qep) (q := q) idOf K sL qM
        hWin hℓ hW maxForwardJumps qF la le_rfl hqR32 (Γ := [.unit, .unit]))
        (.cons s (.cons pv (.cons () .nil))) ⟨hHs, hSl⟩ ⟨hs_fit, trivial, trivial, trivial⟩).trans
        (by rw [hmfj]; dsimp only [xR_t, advXR_tight, qF]; omega))
    ⟨wireQDom_of_wTagGame_zero C encT hw0 _ _ hQG.1, adv2_wireP hWin hq32 C encT la idA idB P hStEq.2.1,
     fun _ _ => wireQDom_of_wTagGame_zero C encT hw0 _ _ hQG.2.2.2.1,
     fun _ _ => wireQDom_of_wTagGame_zero C encT hw0 _ _ hQG.2.2.2.2.1,
     fun _ _ => wireQDom_of_wTagGame_zero C encT hw0 _ _ hQG.2.2.1,
     fun _ _ => wireQDom_of_wTagGame_zero C encT hw0 _ _ hQG.2.2.2.2.2⟩

private theorem adv2_gen_ops_eq [Inhabited Pt] [DecidableEq Pt]
    (hp : Ts2Params ℓ w n_red qep q Pt) (C : Crypto) (encT : Pt → PublicKey) (isAuth la : Bool)
    (R_ext : A2ExtRed ℓ Pt C encT)
    (hEqExt : (if isAuth then (dynFsMultiRedAuthExt (Pt := Pt) ℓ C encT (fsQ q) la : A2ExtRed ℓ Pt C encT)
      else dynFsMultiRedExt (Pt := Pt) ℓ C encT (fsQ q) la) = R_ext) :
    let hw0 := pos_of_ramWordWindow hp.win
    let bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ := fun pq => sessAllPrimCap ℓ pq.1
    let A := fsSlotPadA ℓ Pt C encT w hw0 n_red; let E := T2E ℓ w Pt C encT
    let EC := A2EC ℓ w n_red Pt C encT hw0; let RL := A2RL C encT hw0 R_ext; let xM := fsOtherXMax ℓ n_red q
    ((if isAuth then (dynFsCompiledReds ℓ Pt C encT w hw0 n_red q).multiRedAuth la
      else (dynFsCompiledReds ℓ Pt C encT w hw0 n_red q).multiRed la) =
      Ts2CompiledAt (n_red := n_red) (q := q) hw0 (rIn := A2RIn ℓ Pt) rfl E EC RL xM xM xM xM xM xM) ∧
    RedGenOK2HTSum (A2ShortAns C encT hw0 bPrim (sessSlotAnsCap ℓ)) 35 w RAMMacros.none (aEnc ℓ Pt) A E EC RL ∧
    Red2Ops (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) RL := by
  intro hw0 bPrim A E EC RL xM
  obtain ⟨_, hPtEq⟩ := ptBitsOf_spec hp.ptF
  have hPA := shortAnsAt_to_fsSlotPadA (n := n_red) C encT hw0 (bPrim := bPrim) (ansG_out := sessSlotAnsCap ℓ)
    (fun pq => by rcases pq with ⟨symOp | _ | spqrOp | _ | _ | _ | _, _⟩ <;> (try cases symOp) <;> (try cases spqrOp) <;> exact le_rfl)
    (fun g₀ x => by rcases g₀ with _ | _ <;> rcases x with ⟨_, _⟩ <;> exact le_rfl)
  have hEq' : RL = A2RL C encT hw0 (if isAuth then dynFsMultiRedAuthExt (Pt := Pt) ℓ C encT (fsQ q) la
      else dynFsMultiRedExt (Pt := Pt) ℓ C encT (fsQ q) la) := congrArg (A2RL C encT hw0) hEqExt.symm
  refine ⟨by rw [hEq']; cases isAuth <;> rfl, ?_, ?_⟩
  · rw [hEq']; cases isAuth
    · simpa only [Bool.false_eq_true, ↓reduceIte, E, T2E, EC, A2EC, A2RL, dynFsCompileCodeInst, dynFsMultiRed] using
        dynMultiRed_genHTSum (q := q) C encT hw0 hp.win.1 hp.win.2 hp.law hPtEq
          (fits_fsPrimAnsCap hp.win hp.hℓ hp.hW) (fits_fsSlotAnsCap hp.win hp.hℓ hp.hW) la _
          (fun o x' y' h => hPA (.inl (.inl o)) x' y' rfl h)
          (fun g₀ x' y' h => hPA (.inl (.inr (.inr g₀))) x' y' rfl h)
    · simpa only [↓reduceIte, E, T2E, EC, A2EC, A2RL, dynFsCompileCodeInst, dynFsMultiRedAuth] using
        dynMultiRedAuth_genHTSum (q := q) C encT hw0 hp.win.1 hp.win.2 hp.law hPtEq
          (fits_fsPrimAnsCap hp.win hp.hℓ hp.hW) (fits_fsSlotAnsCap hp.win hp.hℓ hp.hW) la _
          (fun o x' y' h => hPA (.inl (.inl o)) x' y' rfl h)
          (fun g₀ x' y' h => hPA (.inl (.inr (.inr g₀))) x' y' rfl h)
  · rw [hEq']; cases isAuth
    · exact dynFsMultiRedR_ops (Pt := Pt) ℓ C encT hw0 (fsQ q) la
    · exact dynFsMultiRedAuthR_ops (Pt := Pt) ℓ C encT hw0 (fsQ q) la

private theorem adv2_base_certs [Inhabited Pt]
    (hp : Ts2Params ℓ w n_red qep q Pt) (C : Crypto) (encT : Pt → PublicKey) :
    let hw0 := pos_of_ramWordWindow hp.win
    let bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ := fun pq => sessAllPrimCap ℓ pq.1
    let A := fsSlotPadA ℓ Pt C encT w hw0 n_red
    let P_short := A2ShortAns C encT hw0 bPrim (sessSlotAnsCap ℓ)
    ShortAnsNonemptyAt (sessPrimSpec ℓ Pt + SlotG Pt ℓ) (ansBudgetSum bPrim (sessSlotAnsCap ℓ)) ∧
    (∀ g x y, g.isLeft = true → P_short ⟨g, x⟩ y → A g x y) ∧
    SampCodeOK (O := atomicFsOps ℓ Pt C encT) w RAMMacros.none (aEnc ℓ Pt) A 35
      (fsAdvSampCode ℓ Pt C encT (SlotG Pt ℓ) (J := A2I0 ℓ Pt w hw0) w hw0) ∧
    QueryCodeCanonOn (O := atomicFsOps ℓ Pt C encT) P_short (A2QDom (n_red := n_red) ℓ C encT hw0)
      (A2QBufOK (ℓ := ℓ) (Pt := Pt) (n_red := n_red)) w (aEnc ℓ Pt) A 35 (fun g => g.isLeft = true)
      (slotOtccaQC ℓ Pt C encT w hw0 n_red) ∧
    (∀ g, (slotOtccaQC ℓ Pt C encT w hw0 n_red).rQ g ≤ 5) := by
  intro hw0 bPrim A P_short
  obtain ⟨_, hPtEq⟩ := ptBitsOf_spec hp.ptF
  have hbMin : ∀ pq, 1024 ≤ bPrim pq := fun pq => sessAllPrimCap_ge_1024 ℓ pq.1
  have hSlotCap : ∀ g₀ x, sessSlotAnsCap ℓ ((slotOtccaWireBij ℓ Pt).toQ g₀ x) ≤ fsSlotAnsCap ℓ g₀ :=
    fun g₀ x => by rcases g₀ with _ | _ <;> rcases x with ⟨_, _⟩ <;> exact le_rfl
  let hI := slotOtccaWireSurjR ℓ Pt w hw0
  refine ⟨shortAnsNonemptyAt_slotSum (shortAnsNonemptyAt_sessPrim_of_ge_1024
        (by obtain ⟨k, hk, h⟩ := hp.ptF; exact fun p => (h p).le.trans hk) hbMin),
    shortAnsAt_to_fsSlotPadA (n := n_red) C encT hw0 (bPrim := bPrim) (ansG_out := sessSlotAnsCap ℓ)
      (fun pq => by rcases pq with ⟨symOp | _ | spqrOp | _ | _ | _ | _, _⟩ <;> (try cases symOp) <;> (try cases spqrOp) <;> exact le_rfl)
      hSlotCap,
    fsAdvSampCode_ok35 ℓ Pt C encT (SlotG Pt ℓ) (J := A2I0 ℓ Pt w hw0)
      (qc := padDomCodec _ _ _ _ _ _ hI) (ac := padPairCodec _ _ _ _ _ _ hI) (M := RAMMacros.none) hp.win.1 A,
    slotOtccaQC_canonOn (n := n_red) C encT hw0 hp.win.1 hp.win.2 hp.law hPtEq
      (fits_fsPrimAnsCap hp.win hp.hℓ hp.hW) (fits_fsSlotAnsCap hp.win hp.hℓ hp.hW) P_short
      (A2QDom (n_red := n_red) ℓ C encT hw0) (A2QBufOK (ℓ := ℓ) (Pt := Pt) (n_red := n_red))
      (fun g x hU hQ => stageQBufOKWhereLocal_eq _ _ _ _ _ _ (stageQBufOKWhere_of_fsPad (SlotG Pt ℓ) hI
        (sessSlotQPred ℓ n_red) g x hU (by rcases g with ((_ | ⟨_, hs⟩ | g₀) | _) <;> first | exact nomatch hs | exact hQ))),
    by rintro ((_ | ⟨_, hs⟩ | _) | _) <;> first | exact nomatch hs | exact show 1 ≤ 5 by decide⟩

private theorem adv2_budgets_and_fuel
    (hw0 : 0 < w) (hℓ : ℓ < 10 ^ 6) (C : Crypto) (encT : Pt → PublicKey)
    (R_ext : A2ExtRed ℓ Pt C encT) (hDynC : PhaseCost6 (fsQ q) 50 (A2RL C encT hw0 R_ext)) :
    let E := T2E ℓ w Pt C encT; let EC := A2EC ℓ w n_red Pt C encT hw0; let RL := A2RL C encT hw0 R_ext
    let wP := wTagPrim (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (hw0 := hw0)
    let xM := fsOtherXMax ℓ n_red q; let xP_t := advXP_tight ℓ n_red q; let xR_t := advXR_tight q
    let R_t := Ts2CompiledAt (n_red := n_red) (q := q) hw0 (rIn := A2RIn ℓ Pt) rfl E EC RL (2 ^ 20) xP_t 0 xR_t 0 0
    let R_m := Ts2CompiledAt (n_red := n_red) (q := q) hw0 (rIn := A2RIn ℓ Pt) rfl E EC RL xM xM xM xM xM xM
    (fsQ q * RL.handlePre.queries wP (fun _ => 0) +
        (if fsQ q = 0 then 0 else RL.resume.queries wP (fun _ => 0)) ≤ fsRatchetCostBudgetN (fsQ q) (qep + 1)) ∧
    (fsQ q * (xP_t / 1024) + (if fsQ q = 0 then 0 else xR_t / 1024) ≤
        64 * fsRatchetCostBudgetN (fsQ q) (qep + 1) + 4 * (fsQ q + 1) * (n_red + 1)) ∧
    PhaseDelta6 (n_red := n_red) (q := q) hw0 (rIn := A2RIn ℓ Pt) rfl (2 ^ 20) xP_t xR_t RL ∧
    (R_t.tInit ≤ R_m.tInit ∧
      (∀ gq : (FsPubG Pt ℓ).Domain, R_t.tPre ≤ stepFuel w R_m.tPre R_m.tPreK (gameOf (FsPubG Pt ℓ)) gq) ∧
      R_t.tRes ≤ R_m.tRes ∧
      (∀ gq : (FsPubG Pt ℓ).Domain, R_t.tPost ≤ stepFuel w R_m.tPost R_m.tPostK (gameOf (FsPubG Pt ℓ)) gq) ∧
      R_t.tCD ≤ R_m.tCD ∧ R_t.tFin ≤ R_m.tFin) ∧
    (R_t.tInit + fsQ q * max R_t.tPre R_t.tPost + R_t.tRes + R_t.tCD + R_t.tFin ≤
      sessPhaseTimeMulti ℓ q (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1)) n_red) := by
  intro E EC RL wP xM xP_t xR_t R_t R_m
  let I_slot := A2I ℓ Pt C encT w hw0
  have hle1 : ∀ g : I_slot.Tag, wP g ≤ 1 := by
    rintro ((_ | ⟨_, hs⟩ | _) | _) <;> first | exact nomatch hs | (dsimp only [wP, wTagPrim]; omega)
  have hxI : ∀ m, 2 ^ 20 ≤ fsOtherXMax ℓ m q := fun m => by
    dsimp only [fsOtherXMax]; clear * -; generalize fsQ q = q0; omega
  have hxR : ∀ m, xR_t ≤ fsOtherXMax ℓ m q := fun m =>
    (Nat.add_le_add (Nat.mul_le_mul_right (fsQ q) (by decide : 33000000000 ≤ 2 ^ 37))
      (by decide : 2 ^ 20 ≤ 2 ^ 37)).trans
      (by dsimp only [fsOtherXMax]; rw [Nat.mul_add, Nat.mul_one]; exact Nat.le_add_left _ _)
  have hBud := ts2_q_and_delta_budgets (n_red := n_red) (qep := qep) (q := q)
    (xI := 2 ^ 20) (xP := xP_t) (xR := xR_t) hw0 hℓ (A2RIn ℓ Pt) (adm_noTbl _ rfl) hDynC
    (((comp_queries_mono_tags hle1 RL.handlePre).trans (comp_queries_one_le_cost RL.handlePre)).trans hDynC.2.1)
    (((comp_queries_mono_tags hle1 RL.resume).trans (comp_queries_one_le_cost RL.resume)).trans hDynC.2.2.2.1)
    (hxI 0) (by dsimp only [xP_t, advXP_tight, advCapPair, coinXP_tight, sessQueryMaxFs, sessQueryMaxPub]; clear * -; generalize fsQ q = q0; omega) (hxR 0)
  have hRC := nativeRC2_compilePhase_and_fuel (w := w) E EC RL
    (fsRatchetCCI ℓ Pt (A2RIn ℓ Pt) (adm_noTbl _ rfl) w hw0) (fsRatchetCCP ℓ Pt w hw0 n_red q)
    (fsRatchetCCC ℓ Pt w hw0) (fsRatchetCCR ℓ Pt w hw0 q) (fsRatchetCCO ℓ Pt w hw0 n_red q) (fsRatchetCCF ℓ Pt w hw0)
    (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (2 ^ 20) xP_t 0 xR_t 0 0 xM xM xM xM xM xM (hxI n_red)
    (by dsimp only [xP_t, xM, advXP_tight, advCapPair, fsOtherXMax, sessQueryMaxFs]; clear * -; generalize fsQ q = q0; omega)
    (Nat.zero_le _) (hxR n_red) (Nat.zero_le _) (Nat.zero_le _)
  have hFuel := ts2_fuel_tot_multi (qep := qep) (q := q) hRC.2.2 hDynC
  exact ⟨hBud.1, hBud.2.1, hBud.2.2, hRC.2.1, hFuel⟩

private theorem adv2_can_all [Inhabited Pt]
    (hp : Ts2Params ℓ w n_red qep q Pt) (C : Crypto) (encT : Pt → PublicKey)
    (R_ext : A2ExtRed ℓ Pt C encT) (hStr : ExtTs2Structural R_ext)
    (hOps : Red2Ops (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      (A2RL C encT (pos_of_ramWordWindow hp.win) R_ext)) :
    let hw0 := pos_of_ramWordWindow hp.win
    let I_slot := A2I ℓ Pt C encT w hw0; let A := fsSlotPadA ℓ Pt C encT w hw0 n_red
    let E := T2E ℓ w Pt C encT; let EC := A2EC ℓ w n_red Pt C encT hw0
    let RL0 := A2RL C encT hw0 R_ext
    let P_s := A2ShortAns C encT hw0 (fun pq => sessAllPrimCap ℓ pq.1) (sessSlotAnsCap ℓ)
    let Q_d := A2QDom (n_red := n_red) ℓ C encT hw0; let qB := A2QBufOK (ℓ := ℓ) (Pt := Pt) (n_red := n_red)
    RedQueriesIn2 (fun g : I_slot.Tag => g.isLeft = true) RL0 ∧
    PhaseLay6 (n_red := n_red) E EC RL0 ∧ PhaseCan6 (w := w) P_s Q_d qB A E EC RL0 := by
  intro hw0 I_slot A E EC RL0 P_s Q_d qB
  let K := slotLiftKit ℓ Pt C encT w hw0 n_red
  obtain ⟨_, _, hscOK, hqcC, hqcR⟩ := adv2_base_certs hp C encT
  have hU := redQueriesIn2_liftRestRed2_isLeft (I := A2I0 ℓ Pt w hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
    (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl _) (padRestL ℓ Pt (SlotG Pt ℓ) fsCov)
    (reSampR2 (fsSampFn ℓ Pt w hw0) (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext))
  have hCan := fun {Γ' t'} (c : Comp (atomicFsOps ℓ Pt C encT) I_slot Γ' t') hO hUc =>
    compileComp_fsEMF_canonSum hp.win.1 hp.win.2 _ _ hscOK hqcC (compXBSum_exactXSum K.hfin E EC c) hO hUc
  exact ⟨hU, layoutOK_of_extTs2Structural hp.win.1 K _ _ rfl (fun _ => show 1 ≤ 5 by decide) hqcR R_ext hStr,
    ⟨hCan RL0.init hOps.1 hU.init, hCan RL0.handlePre hOps.2.1 hU.handlePre, hCan RL0.chDone hOps.2.2.1 hU.chDone,
     hCan RL0.resume hOps.2.2.2.1 hU.resume, hCan RL0.handlePost hOps.2.2.2.2.1 hU.handlePost,
     hCan RL0.finish hOps.2.2.2.2.2 hU.finish⟩⟩

private theorem adv2_exec_phases [Inhabited Pt] [DecidableEq Pt]
    (hp : Ts2Params ℓ w n_red qep q Pt) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (C : Crypto) (encT : Pt → PublicKey) (isAuth la : Bool)
    (P : Ts2Phases (C := C) (encT := encT) (slotOtccaTargetIface ℓ Pt) .unit)
    (hEqExt : (if isAuth then (dynFsMultiRedAuthExt (Pt := Pt) ℓ C encT (fsQ q) la : A2ExtRed ℓ Pt C encT)
      else dynFsMultiRedExt (Pt := Pt) ℓ C encT (fsQ q) la) = P.toRed)
    (hStr : ExtTs2Structural P.toRed)
    (hGen : let hw0 := pos_of_ramWordWindow hp.win
      RedGenOK2HTSum (A2ShortAns C encT hw0 (fun pq => sessAllPrimCap ℓ pq.1) (sessSlotAnsCap ℓ))
        35 w RAMMacros.none (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n_red)
        (T2E ℓ w Pt C encT) (A2EC ℓ w n_red Pt C encT hw0) (A2RL C encT hw0 P.toRed))
    (hOps : Red2Ops (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      (A2RL C encT (pos_of_ramWordWindow hp.win) P.toRed))
    (hZ1 : PhaseQ0 (A2RL C encT (pos_of_ramWordWindow hp.win) P.toRed))
    (hQG : PhaseQG (wTagGame (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (hw0 := pos_of_ramWordWindow hp.win))
      (A2RL C encT (pos_of_ramWordWindow hp.win) P.toRed))
    (hBudD : PhaseDelta6 (n_red := n_red) (q := q) (pos_of_ramWordWindow hp.win) (rIn := A2RIn ℓ Pt) rfl
      (2 ^ 20) (advXP_tight ℓ n_red q) (advXR_tight q) (A2RL C encT (pos_of_ramWordWindow hp.win) P.toRed)) :
    let hw0 := pos_of_ramWordWindow hp.win
    let E := T2E ℓ w Pt C encT; let EC := A2EC ℓ w n_red Pt C encT hw0; let RL0 := A2RL C encT hw0 P.toRed
    let wP := wTagPrim (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (hw0 := hw0)
    let xP_t := advXP_tight ℓ n_red q; let xR_t := advXR_tight q
    let Q_zero : PhaseQSpec := ⟨0, 0, 512, 0⟩
    let Q_pre : PhaseQSpec := ⟨RL0.handlePre.queries wP (fun _ => 0), 1, 512, xP_t / 1024⟩
    let Q_res : PhaseQSpec := if fsQ q = 0 then ⟨0, 0, 512, 0⟩ else ⟨RL0.resume.queries wP (fun _ => 0), 0, 512, xR_t / 1024⟩
    let R_t := Ts2CompiledAt (n_red := n_red) (q := q) hw0 (rIn := A2RIn ℓ Pt) rfl E EC RL0 (2 ^ 20) xP_t 0 xR_t 0 0
    Ts2Exec6Prop (w := w) (n_red := n_red) (q := q) (sessPrimSpec ℓ Pt + SlotG Pt ℓ)
      (ansBudgetSum (fun pq => sessAllPrimCap ℓ pq.1) (sessSlotAnsCap ℓ))
      (A2QBufOK (ℓ := ℓ) (Pt := Pt) (n_red := n_red)) (Ty.unit : Ty (atomicSig ℓ Pt))
      Q_zero.qTotal Q_pre.qTotal Q_res.qTotal Q_zero.qTotal Q_zero.qTotal Q_zero.qTotal
      R_t.initP R_t.handlePreP R_t.chDoneP R_t.resumeP R_t.handlePostP R_t.finishP
      R_t.tInit R_t.tPre R_t.tCD R_t.tRes R_t.tPost R_t.tFin
      (Adv2QBound ℓ w Pt Q_zero) (Adv2QBound ℓ w Pt Q_pre) (Adv2QBound ℓ w Pt Q_res)
      (Adv2QBound ℓ w Pt Q_zero) (Adv2QBound ℓ w Pt Q_zero) (Adv2QBound ℓ w Pt Q_zero) := by
  intro hw0 E EC RL0 wP xP_t xR_t Q_zero Q_pre Q_res R_t
  let bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ := fun pq => sessAllPrimCap ℓ pq.1
  let ansSlot : (SlotG Pt ℓ).Domain → ℕ := sessSlotAnsCap ℓ
  let I_slot := A2I ℓ Pt C encT w hw0
  let e := WireIso.ofSurj (fsPadSurj ℓ Pt C encT (SlotG Pt ℓ) (A2I0 ℓ Pt w hw0) (slotOtccaWireSurjR ℓ Pt w hw0))
  let A := fsSlotPadA ℓ Pt C encT w hw0 n_red; let K := slotLiftKit ℓ Pt C encT w hw0 n_red
  let wG := wTagGame (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (hw0 := hw0)
  let L : Ts2Lifted (C := C) (encT := encT) I_slot .unit (HybStT ℓ Pt) :=
    ⟨RL0.init, RL0.handlePre, RL0.chDone, RL0.resume, RL0.handlePost, RL0.finish⟩
  have hbCap : ∀ o x, fsCov o = true → bPrim ⟨o, x⟩ ≤ fsPrimAnsCap ℓ n_red o := fun o _ ho => sessAllPrimCap_le_fsPrimAnsCap ℓ n_red o ho
  have hSlotCap : ∀ g₀ x, ansSlot ((slotOtccaWireBij ℓ Pt).toQ g₀ x) ≤ fsSlotAnsCap ℓ g₀ := fun g₀ x => by
    rcases g₀ with _ | _ <;> rcases x with ⟨_, _⟩ <;> exact le_rfl
  obtain ⟨hNE, hPA, _, _, _⟩ := adv2_base_certs hp C encT
  obtain ⟨hU, hLay, hCanAll⟩ := adv2_can_all hp C encT P.toRed hStr hOps
  have hX := fun {Γ' t'} (c : Comp (atomicFsOps ℓ Pt C encT) I_slot Γ' t') => compXBSum_exactXSum K.hfin E EC c
  have hMkQB_zero : ∀ {Γ' t' β} (p : RAMProgram numRegs) (fuel : ℕ) (snap : RAMSnapshot numRegs) (bs : List Bool)
      (cm : Comp (atomicFsOps ℓ Pt C encT) I_slot Γ' t') (ρ : Env Γ') (mO : _ → β) (Rel : _ → β → Prop),
      QueriesIn (fun g : I_slot.Tag => g.isLeft = true) cm → cm.queries (fun _ => 1) (fun _ => 0) = 0 →
      PhaseOKG w RAMMacros.none (aEnc ℓ Pt) A p fuel snap bs cm ρ mO Rel →
      Adv2QBound ℓ w Pt Q_zero p fuel snap bs := fun p f sn bs cm ρ mO Rel hUc hZ hOK => by
    have hW1 : WCost (fun qy y => A qy.1 qy.2 y) (fun _ => 1) (wireEval cm ρ) 0 := hZ ▸ wCost_wireEval_queries_tag A (fun _ => 1) cm ρ
    exact adv2_mkQBound (n_red := n_red) C encT hw0 ansSlot hSlotCap bPrim (fun _ => le_rfl) p f sn bs cm ρ mO Rel Q_zero rfl hUc hOK
      (wCost_zero_of_one_zero _ _ hW1) (wCost_zero_of_one_zero _ _ hW1) (wCost_zero_of_one_zero _ _ hW1)
  exact ts2_exec_6phases hp.win hp.ptF hp.hℓ hp.hW C encT (sessPrimSpec ℓ Pt + SlotG Pt ℓ)
    e (ansBudgetSum bPrim ansSlot) A (A2QDom (n_red := n_red) ℓ C encT hw0) (A2QBufOK (ℓ := ℓ) (Pt := Pt) (n_red := n_red))
    E EC (rIn0 := .unit) rfl rfl (HybStT ℓ Pt) L
    (2 ^ 20) xP_t xR_t Q_zero.qTotal Q_pre.qTotal Q_res.qTotal Q_zero.qTotal Q_zero.qTotal Q_zero.qTotal
    (Adv2QBound ℓ w Pt Q_zero) (Adv2QBound ℓ w Pt Q_pre) (Adv2QBound ℓ w Pt Q_res)
    (Adv2QBound ℓ w Pt Q_zero) (Adv2QBound ℓ w Pt Q_zero) (Adv2QBound ℓ w Pt Q_zero)
    (fun _ k s => HybReach1 ℓ w maxForwardJumps (fsQ q) Pt k s) (fun _ k s => HybReach2 ℓ w Pt k s)
    (fun _ t pv s => HybReachP ℓ w maxForwardJumps (fsQ q) Pt t pv s) (fun _ s => ValFitsW w (aEnc ℓ Pt) (HybStT ℓ Pt) s)
    (fun _ _ _ h => h.1) (fun _ _ _ h => h) hNE (fun g => g.isLeft) hPA hU
    ⟨hZ1.1.le,
     (comp_queries_le_add_tags (w₀ := fun _ => 1) (w₁ := wP) (w₂ := wG) (fun g => wTag_one_le_add g) _).trans (Nat.add_le_add_left hQG.2.1 _),
     hZ1.2.1.le,
     fun hne => by
       have hqt : Q_res.qTotal = RL0.resume.queries wP (fun _ => 0) := by
         dsimp only [Q_res, PhaseQSpec.qTotal]; rw [ite_neg_local hne]; exact Nat.add_zero _
       rw [hqt]
       exact ((comp_queries_le_add_tags (w₀ := fun _ => 1) (w₁ := wP) (w₂ := wG)
         (fun g => wTag_one_le_add g) _).trans (Nat.add_le_add_left hQG.2.2.2.1.le _)).trans (Nat.le_of_eq (Nat.add_zero _)),
     hZ1.2.2.1.le, hZ1.2.2.2.le⟩
    hLay hBudD
    ⟨hGen.init (hX RL0.init), hGen.handlePre (hX RL0.handlePre), hGen.chDone (hX RL0.chDone),
     hGen.resume (hX RL0.resume), hGen.handlePost (hX RL0.handlePost), hGen.finish (hX RL0.finish)⟩
    hCanAll
    ⟨fun p f sn bs ρ mO Rel _ hOK => hMkQB_zero p f sn bs RL0.init ρ mO Rel hU.init hZ1.1 hOK,
     fun p f sn bs ρ mO Rel hLe hOK => adv2_mkQBound_of_exactXSum (n_red := n_red) C encT hw0
       hp.win.1 ansSlot hSlotCap bPrim hbCap (fun _ => le_rfl) p f sn bs RL0.handlePre ρ mO Rel 1 xP_t hU.handlePre hQG.2.1 hLe hOK,
     fun hne => fun p f sn bs ρ mO Rel hLe hOK => by
       have hQr : Q_res = ⟨RL0.resume.queries wP (fun _ => 0), 0, 512, xR_t / 1024⟩ := ite_neg_local hne _ _
       dsimp only [Adv2QBound]; rw [hQr]
       exact adv2_mkQBound_of_exactXSum (n_red := n_red) C encT hw0 hp.win.1 ansSlot hSlotCap
         bPrim hbCap (fun _ => le_rfl) p f sn bs RL0.resume ρ mO Rel 0 xR_t hU.resume hQG.2.2.2.1.le hLe hOK,
     fun p f sn bs ρ mO Rel _ hOK => hMkQB_zero p f sn bs RL0.handlePost ρ mO Rel hU.handlePost hZ1.2.2.1 hOK,
     fun p f sn bs ρ mO Rel _ hOK => hMkQB_zero p f sn bs RL0.chDone ρ mO Rel hU.chDone hZ1.2.1 hOK,
     fun p f sn bs ρ mO Rel _ hOK => hMkQB_zero p f sn bs RL0.finish ρ mO Rel hU.finish hZ1.2.2.2 hOK⟩
    (fun idA idB u hx_len => by
      cases u
      have hSp : (BitCodec.encode idA).length + (BitCodec.encode idB).length ≤
          (BitCodec.encode ((idA, idB), ())).length := by
        have : BitCodec.encode ((idA, idB), ()) = (BitCodec.encode idA ++ BitCodec.encode idB) ++ BitCodec.encode () := rfl
        rw [this, List.length_append, List.length_append]; omega
      obtain ⟨hvIds, hVal⟩ := ts2_val_rIn hp.win hp.hℓ hp.hW .unit rfl (Nat.le_of_ble_eq_true rfl) idA idB () trivial hx_len hSp rfl
      exact ⟨hVal, adv2_active_steps hp.win hp.ptF hp.hℓ hq32 hp.hW C encT isAuth la P hEqExt hStr.1 hQG idA idB hvIds⟩)

private theorem adv2_closed_of_phases [Inhabited Pt] [DecidableEq Pt]
    (hp : Ts2Params ℓ w n_red qep q Pt) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (C : Crypto) (encT : Pt → PublicKey) (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (isAuth la : Bool) (P : Ts2Phases (C := C) (encT := encT) (slotOtccaTargetIface ℓ Pt) .unit)
    (hEqExt : (if isAuth then (dynFsMultiRedAuthExt (Pt := Pt) ℓ C encT (fsQ q) la : A2ExtRed ℓ Pt C encT)
      else dynFsMultiRedExt (Pt := Pt) ℓ C encT (fsQ q) la) = P.toRed) :
    Adv2SpecAt ℓ w n_red qep q Pt primImpl
      (if isAuth then (dynFsCompiledReds ℓ Pt C encT w (pos_of_ramWordWindow hp.win) n_red q).multiRedAuth la
       else (dynFsCompiledReds ℓ Pt C encT w (pos_of_ramWordWindow hp.win) n_red q).multiRed la) := by
  let hw0 := pos_of_ramWordWindow hp.win; let E := T2E ℓ w Pt C encT; let EC := A2EC ℓ w n_red Pt C encT hw0
  let wP := wTagPrim (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (hw0 := hw0)
  let qF := fsQ q; let xM := fsOtherXMax ℓ n_red q; let xP_t := advXP_tight ℓ n_red q; let xR_t := advXR_tight q
  have hStat := dynFsCompiledReds_static C encT w hw0 n_red qep q hp.win hp.hℓ hp.hW (ptBitsOf_le_of_fixed hp.ptF)
  let RL := A2RL C encT hw0 P.toRed
  obtain ⟨hR_eq, hGen, hOps⟩ := adv2_gen_ops_eq hp C encT isAuth la P.toRed hEqExt
  have hStr : ExtTs2Structural P.toRed := hEqExt ▸ extAdv2Structural_multiRed C encT qF la isAuth
  obtain ⟨hDynC, hZ1, hQG⟩ := adv2_dyn_costs_zeros_qgame (q := q) C encT hw0 hp.hℓ isAuth la P.toRed hEqExt hStr.1
  obtain ⟨hBudQ, hBudW, hBudD, hRC21, hFuel⟩ := adv2_budgets_and_fuel (n_red := n_red) (qep := qep) (q := q) hw0 hp.hℓ C encT P.toRed hDynC
  let Q_zero : PhaseQSpec := ⟨0, 0, 512, 0⟩
  let Q_pre : PhaseQSpec := ⟨RL.handlePre.queries wP (fun _ => 0), 1, 512, xP_t / 1024⟩
  let Q_res : PhaseQSpec := if qF = 0 then ⟨0, 0, 512, 0⟩ else ⟨RL.resume.queries wP (fun _ => 0), 0, 512, xR_t / 1024⟩
  let R_t := Ts2CompiledAt (n_red := n_red) (q := q) hw0 (rIn := A2RIn ℓ Pt) rfl E EC RL (2 ^ 20) xP_t 0 xR_t 0 0
  have hEqMk := compileRed2B_nativeRC2_eq_mk w E EC RL
    (fsRatchetCCI ℓ Pt (A2RIn ℓ Pt) (adm_noTbl _ rfl) w hw0) (fsRatchetCCP ℓ Pt w hw0 n_red q)
    (fsRatchetCCC ℓ Pt w hw0) (fsRatchetCCR ℓ Pt w hw0 q) (fsRatchetCCO ℓ Pt w hw0 n_red q) (fsRatchetCCF ℓ Pt w hw0)
    (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst xM xM xM xM xM xM (2 ^ 20) xP_t 0 xR_t 0 0
  obtain ⟨InvPre, InvPost, InvFin, hExec⟩ :=
    adv2_exec_phases hp hq32 C encT isAuth la P hEqExt hStr hGen hOps hZ1 hQG hBudD
  refine
    { hr_lo := by cases isAuth <;> (change 6 ≤ 16; decide)
      hr_hi := by cases isAuth <;> (change 16 ≤ 256; decide)
      hProgBits := by cases isAuth <;> [exact (hStat.2.2.1 la).1; exact (hStat.2.2.2.2.2.2.2.2 la).1]
      hProgLen := by cases isAuth <;> [exact (hStat.2.2.1 la).2; exact (hStat.2.2.2.2.2.2.2.2 la).2]
      hQOutSem := ?_
      hPhases := ?_ }
  all_goals (rw [hR_eq]; dsimp only [Ts2CompiledAt]; rw [hEqMk])
  · exact sessAdv2Spec_hQOutSem_of_qGame_le
      (Q_init := Q_zero) (Q_pre := Q_pre) (Q_res := Q_res) (Q_post := Q_zero) (Q_cd := Q_zero) (Q_fin := Q_zero)
      hRC21.1 (fun gq _ _ => hRC21.2.1 gq) hRC21.2.2.1 (fun gq _ _ => hRC21.2.2.2.1 gq)
      hRC21.2.2.2.2.1 hRC21.2.2.2.2.2 (by dsimp only [Q_zero, Q_pre, Q_res]; split_ifs <;> simp)
      (fun x hx4 => by
        obtain ⟨hI, hPr, hPo, hCD, hPF, hFn⟩ := hExec x hx4
        exact ⟨⟨hI.1, hI.2.2⟩,
          fun f1 sn hinv gq hp hlen => ⟨ramPhaseHaltsStepAt_mono_post_sess (sessPrimSpec ℓ Pt + SlotG Pt ℓ)
            (fun outBits snap' hout => by cases outBits with | nil => exact hout | cons b _ => cases b; exact hout; exact ⟨hout.1, hout.2.2⟩)
            (hPr f1 sn hinv gq hp hlen).1, (hPr f1 sn hinv gq hp hlen).2.2⟩,
          fun f2 sn hinv gq hp hlen => ⟨(hPo f2 sn hinv gq hp hlen).1, (hPo f2 sn hinv gq hp hlen).2.2⟩,
          fun f1 sn hinv b => ⟨(hCD f1 sn hinv b).1, (hCD f1 sn hinv b).2.2⟩, hPF,
          fun sn hinv b => ⟨(hFn sn hinv b).1, (hFn sn hinv b).2.2⟩⟩)
  · exact ⟨R_t.tInit, R_t.tPre, R_t.tRes, R_t.tPost, R_t.tCD, R_t.tFin,
      Q_zero, Q_pre, Q_res, Q_zero, Q_zero, Q_zero, InvPre, InvPost, InvFin,
      hRC21.1, fun gq _ _ => hRC21.2.1 gq, hRC21.2.2.1, fun gq _ _ => hRC21.2.2.2.1 gq,
      hRC21.2.2.2.2.1, hRC21.2.2.2.2.2,
      hFuel, by dsimp only [Q_zero, Q_pre, Q_res, qF]; split_ifs with h0; simp [h0]; simpa [h0] using hBudQ,
      Nat.zero_le 4, Nat.le_succ 1, by dsimp only [Q_res]; split_ifs <;> exact Nat.zero_le 2,
      Nat.zero_le 2, Nat.zero_le 4, Nat.zero_le 4, le_rfl, le_rfl,
      by dsimp only [Q_res]; split_ifs <;> exact le_rfl, le_rfl, le_rfl, le_rfl,
      by dsimp only [Q_zero, Q_pre, Q_res, qF]; split_ifs with h0; simp [h0]; simpa [h0] using hBudW, hExec⟩

private theorem adv2_closed_unified [Inhabited Pt] [DecidableEq Pt]
    (hp : Ts2Params ℓ w n_red qep q Pt) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (C : Crypto) (encT : Pt → PublicKey) (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (isAuth la : Bool) :
    Adv2SpecAt ℓ w n_red qep q Pt primImpl
      (if isAuth then (dynFsCompiledReds ℓ Pt C encT w (pos_of_ramWordWindow hp.win) n_red q).multiRedAuth la
       else (dynFsCompiledReds ℓ Pt C encT w (pos_of_ramWordWindow hp.win) n_red q).multiRed la) := by
  cases isAuth
  · exact adv2_closed_of_phases hp hq32 C encT primImpl false la ⟨_, _, _, _, _, _⟩ (by
      simp only [Bool.false_eq_true, ↓reduceIte, dynFsMultiRedExt, guardTwoStageRed]; exact ite_pos_local hp.hℓ _ _)
  · exact adv2_closed_of_phases hp hq32 C encT primImpl true la ⟨_, _, _, _, _, _⟩ (by
      simp only [↓reduceIte, dynFsMultiRedAuthExt, guardTwoStageRed]; exact ite_pos_local hp.hℓ _ _)

end Sec4

public section

/-- **Closed `SessCoin2Spec` for `(dynFsCompiledReds …).prgRedZero m`** at default
`bPrim := fun pq => sessAllPrimCap ℓ pq.1`. -/
theorem s2TwoStage_prgRedZero_closed {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey)
    {m : ℕ} (hm : m < 2 * (fsQ q + maxForwardJumps + 2)) :
    SessCoin2Spec ℓ Pt (FsPubG Pt ℓ) (sessPubAnsCap ℓ q) (sessQueryMaxPub ℓ n_red)
      ((IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256))
      w n_red (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1))
      (sessPhaseTimePrg2 ℓ q (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1)) n_red)
      ((dynFsCompiledReds ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red q).prgRedZero m)
      (sessPubQPred ℓ n_red) (fun pq => sessAllPrimCap ℓ pq.1) :=
  coin2_closed_unified ⟨hWin, hLaw, hPtF, hℓ, hW⟩ hq32 C encT false hm

/-- **Closed `SessCoin2Spec` for `(dynFsCompiledReds …).prgRedAuth m`** at default
`bPrim := fun pq => sessAllPrimCap ℓ pq.1`. -/
theorem s2TwoStage_prgRedAuth_closed {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey)
    {m : ℕ} (hm : m < 2 * (fsQ q + maxForwardJumps + 2)) :
    SessCoin2Spec ℓ Pt (FsPubG Pt ℓ) (sessPubAnsCap ℓ q) (sessQueryMaxPub ℓ n_red)
      ((IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256))
      w n_red (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1))
      (sessPhaseTimePrg2 ℓ q (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1)) n_red)
      ((dynFsCompiledReds ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red q).prgRedAuth m)
      (sessPubQPred ℓ n_red) (fun pq => sessAllPrimCap ℓ pq.1) :=
  coin2_closed_unified ⟨hWin, hLaw, hPtF, hℓ, hW⟩ hq32 C encT true hm

/-- **Closed `SessAdv2Spec` for `(dynFsCompiledReds …).multiRed la`** at `sessSlotAnsCap ℓ` and
`sessAllPrimCap ℓ`. -/
theorem s2TwoStage_multiRed_closed {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp) (la : Bool) :
    SessAdv2Spec ℓ Pt (FsPubG Pt ℓ) (SlotG Pt ℓ) (sessPubAnsCap ℓ q) (sessQueryMaxPub ℓ n_red)
      (sessSlotAnsCap ℓ) (sessQueryMaxSlot ℓ n_red) ((IdentityKey × IdentityKey) × Unit)
      w n_red (fsQ q) (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1))
      (sessPhaseTimeMulti ℓ q (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1)) n_red) primImpl
      ((dynFsCompiledReds ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red q).multiRed la)
      (sessPubQPred ℓ n_red) (sessSlotQPred ℓ n_red) (fun pq => sessAllPrimCap ℓ pq.1) :=
  adv2_closed_unified ⟨hWin, hLaw, hPtF, hℓ, hW⟩ hq32 C encT primImpl false la

/-- **Closed `SessAdv2Spec` for `(dynFsCompiledReds …).multiRedAuth la`** at `sessSlotAnsCap ℓ` and
`sessAllPrimCap ℓ`. -/
theorem s2TwoStage_multiRedAuth_closed {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp) (la : Bool) :
    SessAdv2Spec ℓ Pt (FsPubG Pt ℓ) (SlotG Pt ℓ) (sessPubAnsCap ℓ q) (sessQueryMaxPub ℓ n_red)
      (sessSlotAnsCap ℓ) (sessQueryMaxSlot ℓ n_red) ((IdentityKey × IdentityKey) × Unit)
      w n_red (fsQ q) (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1))
      (sessPhaseTimeMulti ℓ q (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1)) n_red) primImpl
      ((dynFsCompiledReds ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red q).multiRedAuth la)
      (sessPubQPred ℓ n_red) (sessSlotQPred ℓ n_red) (fun pq => sessAllPrimCap ℓ pq.1) :=
  adv2_closed_unified ⟨hWin, hLaw, hPtF, hℓ, hW⟩ hq32 C encT primImpl true la

end

end Computational.Proofs.WordRAM.Session.BankedRegimeS2TwoStage
